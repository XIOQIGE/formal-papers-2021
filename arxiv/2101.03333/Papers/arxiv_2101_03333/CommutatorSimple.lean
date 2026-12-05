module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Imed Basdouri, Sami Chouaibi, Abdenacer Makhlouf, Esmael Peyghan, "Free Hom-groups, Hom-rings
and Semisimple modules", arXiv:2101.03333 (arXiv:2101.03333v1),
https://arxiv.org/abs/2101.03333. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Subgroup.Simple
public import Papers.arxiv_2101_03333.QuotientHomGroup

import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Tactic.Ring

/-!
# Commutator Hom-subgroups, Abelianization, and Simple Hom-groups

Formalization of Sections 3.3 and 4 of Basdouri, Chouaibi, Makhlouf, and Peyghan,
*Free Hom-groups, Hom-rings and Semisimple modules* (`arXiv:2101.03333v1`,
`main.tex`, lines 2097–2202), covering Hom-commutators,
abelianization and its universal property, simple Hom-groups, maximal normal Hom-subgroups,
and counterexamples and sharp repairs under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2101_03333

open Function

open scoped commutatorElement

universe u v

namespace HomGroup

variable {G : Type u} [HomGroup G]

/-- The Hom-group commutator `[g, h] = (g⁻¹ * h⁻¹) * (g * h)`. -/
@[expose] def commutator (g h : G) : G := (g⁻¹ * h⁻¹) * (g * h)

theorem commutator_def (g h : G) : commutator g h = (g⁻¹ * h⁻¹) * (g * h) := rfl

@[simp] theorem commutator_self [IsRegularHomGroup G] (g : G) : commutator g g = 1 := by
  rw [commutator_def, ← HomGroup.mul_inv_rev_eq, HomGroup.inv_mul_self]

@[simp] theorem commutator_one_left [IsRegularHomGroup G] (g : G) : commutator (1 : G) g = 1 := by
  rw [commutator_def, HomGroup.inv_one, HomGroup.one_mul_eq, HomGroup.one_mul_eq,
    ← HomGroup.map_mul_twist, HomGroup.inv_mul_self, HomGroup.map_one_twist]

@[simp] theorem commutator_one_right [IsRegularHomGroup G] (g : G) : commutator g (1 : G) = 1 := by
  rw [commutator_def, HomGroup.inv_one, HomGroup.mul_one_eq, HomGroup.mul_one_eq,
    ← HomGroup.map_mul_twist, HomGroup.inv_mul_self, HomGroup.map_one_twist]

theorem map_commutator_twist (g h : G) (h1 : (1 : G)⁻¹ = 1) :
    twist (commutator g h) = commutator (twist g) (twist h) := by
  simp only [commutator_def, map_mul_twist, twist_inv_of_inv_one h1]

end HomGroup

theorem HomGroupHom.map_commutator {G : Type u} {H : Type v}
    [HomGroup G] [HomGroup H] [IsRegularHomGroup H] (f : G →ₕ H) (g h : G) :
    f (HomGroup.commutator g h) = HomGroup.commutator (f g) (f h) := by
  simp [HomGroup.commutator_def]

section PluckerCounterexample

/-- Free 2-step nilpotent group of rank 4 on `ℤ⁴ × ℤ⁶` with `twist = id`. -/
@[ext]
structure PluckerNilpotentGroup where
  /-- Degree-1 `v₀`. -/ v0 : ℤ
  /-- Degree-1 `v₁`. -/ v1 : ℤ
  /-- Degree-1 `v₂`. -/ v2 : ℤ
  /-- Degree-1 `v₃`. -/ v3 : ℤ
  /-- Degree-2 `u₀₁`. -/ u01 : ℤ
  /-- Degree-2 `u₀₂`. -/ u02 : ℤ
  /-- Degree-2 `u₀₃`. -/ u03 : ℤ
  /-- Degree-2 `u₁₂`. -/ u12 : ℤ
  /-- Degree-2 `u₁₃`. -/ u13 : ℤ
  /-- Degree-2 `u₂₃`. -/ u23 : ℤ
  deriving DecidableEq

namespace PluckerNilpotentGroup

/-- Multiplication on `PluckerNilpotentGroup`. -/
@[expose] def mulFn (x y : PluckerNilpotentGroup) : PluckerNilpotentGroup :=
  ⟨x.v0 + y.v0, x.v1 + y.v1, x.v2 + y.v2, x.v3 + y.v3,
    x.u01 + y.u01 + x.v0 * y.v1, x.u02 + y.u02 + x.v0 * y.v2, x.u03 + y.u03 + x.v0 * y.v3,
    x.u12 + y.u12 + x.v1 * y.v2, x.u13 + y.u13 + x.v1 * y.v3, x.u23 + y.u23 + x.v2 * y.v3⟩

/-- Identity on `PluckerNilpotentGroup`. -/
@[expose] def oneFn : PluckerNilpotentGroup := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Inversion on `PluckerNilpotentGroup`. -/
@[expose] def invFn (x : PluckerNilpotentGroup) : PluckerNilpotentGroup :=
  ⟨-x.v0, -x.v1, -x.v2, -x.v3,
    -x.u01 + x.v0 * x.v1, -x.u02 + x.v0 * x.v2, -x.u03 + x.v0 * x.v3,
    -x.u12 + x.v1 * x.v2, -x.u13 + x.v1 * x.v3, -x.u23 + x.v2 * x.v3⟩

instance : Mul PluckerNilpotentGroup := ⟨mulFn⟩
instance : One PluckerNilpotentGroup := ⟨oneFn⟩
instance : Inv PluckerNilpotentGroup := ⟨invFn⟩

instance : HomGroup PluckerNilpotentGroup :=
  HomGroup.ofMulInv _root_.id
    (fun _ _ _ => by
      change mulFn _ (mulFn _ _) = mulFn (mulFn _ _) _
      ext <;> dsimp [mulFn] <;> ring)
    (fun _ _ => rfl)
    (fun _ => by change mulFn _ oneFn = _; ext <;> dsimp [mulFn, oneFn] <;> ring)
    (fun _ => by change mulFn oneFn _ = _; ext <;> dsimp [mulFn, oneFn] <;> ring) rfl
    (fun _ _ => by
      change invFn (mulFn _ _) = mulFn (invFn _) (invFn _)
      ext <;> dsimp [mulFn, invFn] <;> ring)
    (fun _ => by change mulFn _ (invFn _) = oneFn; ext <;> dsimp [mulFn, invFn, oneFn] <;> ring)
    (fun _ => by change mulFn (invFn _) _ = oneFn; ext <;> dsimp [mulFn, invFn, oneFn] <;> ring)

instance : IsRegularHomGroup PluckerNilpotentGroup := ⟨bijective_id⟩

private lemma commutator_eq (g h : PluckerNilpotentGroup) :
    HomGroup.commutator g h = mulFn (mulFn (invFn g) (invFn h)) (mulFn g h) := rfl

end PluckerNilpotentGroup

/-- Every `[g, h]` in `PluckerNilpotentGroup` satisfies `u₀₁ u₂₃ - u₀₂ u₁₃ + u₀₃ u₁₂ = 0`. -/
theorem plucker_commutator_relation (g h : PluckerNilpotentGroup) :
    let c := HomGroup.commutator g h
    c.u01 * c.u23 - c.u02 * c.u13 + c.u03 * c.u12 = 0 := by
  dsimp only; rw [PluckerNilpotentGroup.commutator_eq]
  dsimp [PluckerNilpotentGroup.mulFn, PluckerNilpotentGroup.invFn]; ring

/-- Erratum `\label{AB3}` (lines 2098–2103): raw commutators `{[g, h]}` in
`PluckerNilpotentGroup` (`α = id`) are not closed under multiplication. -/
theorem plucker_commutatorSet_not_closed :
    let S : Set PluckerNilpotentGroup :=
      {x | ∃ g h : PluckerNilpotentGroup, HomGroup.commutator g h = x}
    (∃ a ∈ S, ∃ b ∈ S, a * b ∉ S) ∧
      ¬ ∃ H : HomSubgroup PluckerNilpotentGroup, (H : Set PluckerNilpotentGroup) = S := by
  intro S
  let e0 : PluckerNilpotentGroup := ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  let e1 : PluckerNilpotentGroup := ⟨0, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩
  let e2 : PluckerNilpotentGroup := ⟨0, 0, 1, 0, 0, 0, 0, 0, 0, 0⟩
  let e3 : PluckerNilpotentGroup := ⟨0, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩
  let a := HomGroup.commutator e0 e1
  let b := HomGroup.commutator e2 e3
  have hab : a * b ∉ S := by
    rintro ⟨g, h, heq⟩
    have hrel := plucker_commutator_relation g h; rw [heq] at hrel
    have hval : (a * b).u01 * (a * b).u23 - (a * b).u02 * (a * b).u13 +
        (a * b).u03 * (a * b).u12 = 1 := by
      rw [show a * b = PluckerNilpotentGroup.mulFn
          (PluckerNilpotentGroup.mulFn (PluckerNilpotentGroup.mulFn
            (PluckerNilpotentGroup.invFn e0) (PluckerNilpotentGroup.invFn e1))
            (PluckerNilpotentGroup.mulFn e0 e1))
          (PluckerNilpotentGroup.mulFn (PluckerNilpotentGroup.mulFn
            (PluckerNilpotentGroup.invFn e2) (PluckerNilpotentGroup.invFn e3))
            (PluckerNilpotentGroup.mulFn e2 e3)) from rfl]
      decide
    dsimp only at hrel; omega
  refine ⟨⟨a, ⟨e0, e1, rfl⟩, b, ⟨e2, e3, rfl⟩, hab⟩, ?_⟩
  rintro ⟨H, hH⟩
  have habH : a * b ∈ (H : Set PluckerNilpotentGroup) :=
    H.mul_mem (by rw [← SetLike.mem_coe, hH]; exact ⟨e0, e1, rfl⟩)
      (by rw [← SetLike.mem_coe, hH]; exact ⟨e2, e3, rfl⟩)
  rw [hH] at habH; exact hab habH

end PluckerCounterexample

namespace HomGroup

/-- Repaired commutator Hom-subgroup `[G, G]` generated by all `[g, h]`. -/
@[expose] def commutatorSubgroup (G : Type u) [HomGroup G] : HomSubgroup G :=
  sInf {H : HomSubgroup G | ∀ g h : G, commutator g h ∈ H}

theorem commutatorSubgroup_def (G : Type u) [HomGroup G] :
    commutatorSubgroup G = sInf {H : HomSubgroup G | ∀ g h : G, commutator g h ∈ H} := rfl

theorem commutator_mem_commutatorSubgroup {G : Type u} [HomGroup G] (g h : G) :
    commutator g h ∈ commutatorSubgroup G :=
  HomSubgroup.mem_sInf.mpr fun _ hH => hH g h

theorem commutatorSubgroup_le_iff {G : Type u} [HomGroup G] (H : HomSubgroup G) :
    commutatorSubgroup G ≤ H ↔ ∀ g h : G, commutator g h ∈ H :=
  ⟨fun hle g h => hle (commutator_mem_commutatorSubgroup g h),
    fun hH _ hx => HomSubgroup.mem_sInf.mp hx H hH⟩

section Regular

variable {G : Type u} [HomGroup G] [IsRegularHomGroup G]

private lemma compat_mul_eq_twistMulEquiv {a b : G} :
    (⟨a * b⟩ : RegularCompatGroup G) = RegularCompatGroup.twistMulEquiv G (⟨a⟩ * ⟨b⟩) := by
  ext; exact RegularCompatGroup.hom_mul_eq ⟨a⟩ ⟨b⟩

/-- Express `[g, h]` in terms of `RegularCompatGroup G`. -/
theorem commutator_eq_twist_sq_compat (g h : G) :
    (⟨commutator g h⟩ : RegularCompatGroup G) =
      (RegularCompatGroup.twistMulEquiv G)^[2]
        ⁅(⟨g⟩ : RegularCompatGroup G)⁻¹, (⟨h⟩ : RegularCompatGroup G)⁻¹⁆ := by
  let T := RegularCompatGroup.twistMulEquiv G
  have h1 : (⟨g⁻¹ * h⁻¹⟩ : RegularCompatGroup G) =
      T ((⟨g⟩ : RegularCompatGroup G)⁻¹ * (⟨h⟩ : RegularCompatGroup G)⁻¹) :=
    compat_mul_eq_twistMulEquiv
  have h2 : (⟨g * h⟩ : RegularCompatGroup G) = T ((⟨g⟩ : RegularCompatGroup G) * ⟨h⟩) :=
    compat_mul_eq_twistMulEquiv
  rw [commutator_def, compat_mul_eq_twistMulEquiv, h1, h2]
  change T (T _ * T _) = T (T _); rw [← _root_.map_mul T]; simp [commutatorElement_def, mul_assoc]

@[simp] theorem commutator_eq_one_iff {g h : G} : commutator g h = 1 ↔ g * h = h * g := by
  refine ⟨comm_of_inv_mul_mul_eq_one, fun heq => ?_⟩
  have hcompat : (⟨g⟩ : RegularCompatGroup G) * ⟨h⟩ = ⟨h⟩ * ⟨g⟩ := by
    ext; apply twist_injective; simpa [RegularCompatGroup.hom_mul_eq] using heq
  have hcomm : ⁅(⟨g⟩ : RegularCompatGroup G)⁻¹, (⟨h⟩ : RegularCompatGroup G)⁻¹⁆ = 1 := by
    rw [commutatorElement_eq_one_iff_mul_comm]
    simpa [_root_.mul_inv_rev] using (congrArg Inv.inv hcompat).symm
  have h1 := commutator_eq_twist_sq_compat g h
  rw [hcomm, Function.iterate_succ_apply', Function.iterate_one, _root_.map_one,
    _root_.map_one] at h1
  exact congrArg RegularCompatGroup.val h1

theorem twistEquiv_symm_commutator (g h : G) :
    (twistEquiv G).symm (commutator g h) =
      commutator ((twistEquiv G).symm g) ((twistEquiv G).symm h) :=
  twist_injective (by
    rw [twist_twistEquiv_symm, map_commutator_twist _ _ inv_one, twist_twistEquiv_symm,
      twist_twistEquiv_symm])

/-- Paper conjugation identity (lines 2108–2136):
`[(s * g) * α(s⁻¹), (s * h) * α(s⁻¹)] = (α²(s) * [g, h]) * α³(s⁻¹)`. -/
theorem commutator_conj (s g h : G) :
    commutator ((s * g) * twist s⁻¹) ((s * h) * twist s⁻¹) =
      (twist^[2] s * commutator g h) * twist^[3] s⁻¹ := by
  let T := RegularCompatGroup.twistMulEquiv G
  have hsg : (⟨(s * g) * twist s⁻¹⟩ : RegularCompatGroup G) =
      T^[2] ((⟨s⟩ : RegularCompatGroup G) * ⟨g⟩ * (⟨s⟩ : RegularCompatGroup G)⁻¹) := by
    ext; exact HomSubgroup.homConj_eq_twist_sq_compatConj s g
  have hsh : (⟨(s * h) * twist s⁻¹⟩ : RegularCompatGroup G) =
      T^[2] ((⟨s⟩ : RegularCompatGroup G) * ⟨h⟩ * (⟨s⟩ : RegularCompatGroup G)⁻¹) := by
    ext; exact HomSubgroup.homConj_eq_twist_sq_compatConj s h
  apply RegularCompatGroup.equiv.symm.injective
  have hL : (⟨commutator ((s * g) * twist s⁻¹) ((s * h) * twist s⁻¹)⟩ :
      RegularCompatGroup G) = T^[4] (⟨s⟩ *
        ⁅(⟨g⟩ : RegularCompatGroup G)⁻¹, (⟨h⟩ : RegularCompatGroup G)⁻¹⁆ *
        (⟨s⟩ : RegularCompatGroup G)⁻¹) := by
    rw [commutator_eq_twist_sq_compat, hsg, hsh]
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, ← _root_.map_inv,
      ← map_commutatorElement, T]
    congr 4; simp only [commutatorElement_def]; group
  have hR : (⟨(twist^[2] s * commutator g h) * twist^[3] s⁻¹⟩ : RegularCompatGroup G) =
      T^[4] (⟨s⟩ * ⁅(⟨g⟩ : RegularCompatGroup G)⁻¹, (⟨h⟩ : RegularCompatGroup G)⁻¹⁆ *
        (⟨s⟩ : RegularCompatGroup G)⁻¹) := by
    rw [compat_mul_eq_twistMulEquiv, compat_mul_eq_twistMulEquiv, commutator_eq_twist_sq_compat]
    change T (T (T (T ⟨s⟩) * T (T _)) * T (T (T (⟨s⟩ : RegularCompatGroup G)⁻¹))) =
      T (T (T (T _)))
    simp only [← _root_.map_mul T, mul_assoc]
  exact hL.trans hR.symm

/-- Paper inverse conjugation identity (line 2138):
`(s * [g, h]) * α(s⁻¹) = [(α⁻²(s) * g) * α⁻¹(s⁻¹), (α⁻²(s) * h) * α⁻¹(s⁻¹)]`. -/
theorem conj_commutator (s g h : G) :
    (s * commutator g h) * twist s⁻¹ =
      commutator (((twistEquiv G).symm^[2] s * g) * (twistEquiv G).symm s⁻¹)
        (((twistEquiv G).symm^[2] s * h) * (twistEquiv G).symm s⁻¹) := by
  let s₀ := (twistEquiv G).symm^[2] s
  have hs : twist^[2] s₀ = s := by simp [s₀, Function.iterate_succ_apply']
  have hs2inv : twist^[2] s₀⁻¹ = s⁻¹ := by
    change twist (twist s₀⁻¹) = s⁻¹; rw [twist_inv, twist_inv]; exact congrArg Inv.inv hs
  have hs3 : twist^[3] s₀⁻¹ = twist s⁻¹ := by
    change twist (twist^[2] s₀⁻¹) = twist s⁻¹; rw [hs2inv]
  have hsinv : twist s₀⁻¹ = (twistEquiv G).symm s⁻¹ :=
    twist_injective (by rw [twist_twistEquiv_symm]; exact hs2inv)
  have hc := (commutator_conj s₀ g h).symm; rwa [hs, hs3, hsinv] at hc

end Regular

private noncomputable def twistEquivSymmHom (G : Type u) [HomGroup G] [IsRegularHomGroup G] :
    G →ₕ G where
  toFun := (twistEquiv G).symm; map_mul' := twistEquiv_symm_mul; map_twist' _ := by simp

theorem commutatorSubgroup_isTwistSurjective (G : Type u) [HomGroup G] [IsRegularHomGroup G] :
    (commutatorSubgroup G).IsTwistSurjective := by
  rw [HomSubgroup.isTwistSurjective_iff_twistEquiv_symm_mem]
  have hle : commutatorSubgroup G ≤ (commutatorSubgroup G).comap (twistEquivSymmHom G) := by
    rw [commutatorSubgroup_le_iff]; intro g h
    change (twistEquiv G).symm (commutator g h) ∈ commutatorSubgroup G
    rw [twistEquiv_symm_commutator]; exact commutator_mem_commutatorSubgroup _ _
  exact fun _ hx => hle hx

instance (G : Type u) [HomGroup G] [IsRegularHomGroup G] :
    IsTwistSurjectiveHomSubgroup (commutatorSubgroup G) :=
  ⟨commutatorSubgroup_isTwistSurjective G⟩

section RegularMem

variable {G : Type u} [HomGroup G] [IsRegularHomGroup G]

private lemma compat_mul_eq_twistMulEquiv' {a b : G} :
    (⟨a * b⟩ : RegularCompatGroup G) = RegularCompatGroup.twistMulEquiv G (⟨a⟩ * ⟨b⟩) := by
  ext; exact RegularCompatGroup.hom_mul_eq ⟨a⟩ ⟨b⟩

/-- Characterization of `[G, G]` via `_root_.commutator (RegularCompatGroup G)`. -/
theorem mem_commutatorSubgroup_iff_mem_compat_commutator (g : G) :
    g ∈ commutatorSubgroup G ↔
      (⟨g⟩ : RegularCompatGroup G) ∈ _root_.commutator (RegularCompatGroup G) := by
  let C : Subgroup (RegularCompatGroup G) := _root_.commutator (RegularCompatGroup G)
  let T := RegularCompatGroup.twistMulEquiv G
  have hT_mem : ∀ x : RegularCompatGroup G, T x ∈ C ↔ x ∈ C := fun x => by
    have hc := (Subgroup.characteristic_iff_comap_eq.mp (inferInstance : C.Characteristic)) T
    change x ∈ C.comap T.toMonoidHom ↔ x ∈ C; rw [hc]
  let H : HomSubgroup G :=
    { carrier := {x : G | (⟨x⟩ : RegularCompatGroup G) ∈ C}
      one_mem' := C.one_mem
      mul_mem' := fun {a b} ha hb => by
        change (⟨a * b⟩ : RegularCompatGroup G) ∈ C
        rw [compat_mul_eq_twistMulEquiv', hT_mem]; exact C.mul_mem ha hb
      inv_mem' := fun ha => C.inv_mem ha }
  refine ⟨fun hx => ((commutatorSubgroup_le_iff H).mpr fun a b => ?_) hx, fun hx => ?_⟩
  · change (⟨commutator a b⟩ : RegularCompatGroup G) ∈ C
    rw [commutator_eq_twist_sq_compat, Function.iterate_succ_apply', Function.iterate_one,
      hT_mem, hT_mem]
    exact Subgroup.commutator_mem_commutator trivial trivial
  · let hsurj := commutatorSubgroup_isTwistSurjective G
    have hCK : C ≤ (commutatorSubgroup G).toCompatSubgroup hsurj := by
      dsimp [C]; rw [_root_.commutator_def, Subgroup.commutator_le]; rintro x - y -
      have htw2 : twist^[2] (⁅x, y⁆ : RegularCompatGroup G).val ∈ commutatorSubgroup G := by
        have hc := commutator_eq_twist_sq_compat x.val⁻¹ y.val⁻¹
        have hx' : (⟨x.val⁻¹⟩ : RegularCompatGroup G)⁻¹ = x := by ext; simp
        have hy' : (⟨y.val⁻¹⟩ : RegularCompatGroup G)⁻¹ = y := by ext; simp
        rw [hx', hy'] at hc; change (T^[2] ⁅x, y⁆).val ∈ commutatorSubgroup G
        rw [← hc]; exact commutator_mem_commutatorSubgroup _ _
      simpa [Function.iterate_succ_apply'] using hsurj.iterate_twistEquiv_symm_mem htw2 2
    exact hCK hx

end RegularMem

/-- Proposition (line 2104): `[G, G]` is a normal Hom-subgroup of any regular Hom-group `G`. -/
theorem commutatorSubgroup_isNormal (G : Type u) [HomGroup G] [IsRegularHomGroup G] :
    (commutatorSubgroup G).IsNormal := by
  let hsurj := commutatorSubgroup_isTwistSurjective G
  rw [(commutatorSubgroup G).isNormal_iff_toCompatSubgroup_normal hsurj]
  have hEq : (commutatorSubgroup G).toCompatSubgroup hsurj =
      _root_.commutator (RegularCompatGroup G) := by
    ext x; exact mem_commutatorSubgroup_iff_mem_compat_commutator x.val
  rw [hEq]; infer_instance

instance (G : Type u) [HomGroup G] [IsRegularHomGroup G] :
    IsNormalHomSubgroup (commutatorSubgroup G) := ⟨commutatorSubgroup_isNormal G⟩

theorem isCommHomGroup_iff_commutatorSubgroup_eq_bot
    {G : Type u} [HomGroup G] [IsRegularHomGroup G] :
    IsCommHomGroup G ↔ commutatorSubgroup G = ⊥ := by
  refine ⟨fun _ => le_antisymm ?_ fun x hx => ?_, fun hbot => ⟨fun g h => ?_⟩⟩
  · rw [commutatorSubgroup_le_iff]; intro g h
    rw [HomSubgroup.mem_bot, commutator_eq_one_iff]; exact mul_comm_eq g h
  · rw [HomSubgroup.mem_bot.mp hx]; exact (commutatorSubgroup G).one_mem
  · rw [← commutator_eq_one_iff, ← HomSubgroup.mem_bot, ← hbot]
    exact commutator_mem_commutatorSubgroup g h

end HomGroup

section AbelianizationSection

/-- The abelianization `G^{ab} = G / [G, G]` of a regular Hom-group `G` (lines 2141–2148). -/
@[expose] def Group.Abelianization (G : Type u) [HomGroup G] : Type u :=
  QuotientHomGroup G (HomGroup.commutatorSubgroup G)

namespace Group.Abelianization

instance (G : Type u) [HomGroup G] [IsRegularHomGroup G] : HomGroup (Group.Abelianization G) :=
  inferInstanceAs (HomGroup (QuotientHomGroup G (HomGroup.commutatorSubgroup G)))

instance (G : Type u) [HomGroup G] [IsRegularHomGroup G] :
    IsRegularHomGroup (Group.Abelianization G) :=
  inferInstanceAs (IsRegularHomGroup (QuotientHomGroup G (HomGroup.commutatorSubgroup G)))

/-- Canonical Hom-group projection `π : G →ₕ G^{ab}` (Lemma, lines 2156–2158). -/
@[expose] def mk (G : Type u) [HomGroup G] [IsRegularHomGroup G] : G →ₕ Group.Abelianization G :=
  QuotientHomGroup.mk (HomGroup.commutatorSubgroup G)

theorem mk_apply {G : Type u} [HomGroup G] [IsRegularHomGroup G] (g : G) :
    mk G g = (QuotientHomGroup.mk (HomGroup.commutatorSubgroup G) g : Group.Abelianization G) := rfl

theorem mk_surjective (G : Type u) [HomGroup G] [IsRegularHomGroup G] : Surjective (mk G) :=
  QuotientHomGroup.mk_surjective G (HomGroup.commutatorSubgroup G)

@[simp] theorem mk_eq_one_iff {G : Type u} [HomGroup G] [IsRegularHomGroup G] {g : G} :
    mk G g = 1 ↔ g ∈ HomGroup.commutatorSubgroup G :=
  QuotientHomGroup.mk_eq_one_iff

@[simp] theorem ker_mk (G : Type u) [HomGroup G] [IsRegularHomGroup G] :
    (mk G).ker = HomGroup.commutatorSubgroup G := QuotientHomGroup.ker_mk

/-- Induction principle for `Abelianization G`. -/
theorem inductionOn {G : Type u} [HomGroup G] [IsRegularHomGroup G]
    {motive : Group.Abelianization G → Prop} (q : Group.Abelianization G)
    (h : ∀ g : G, motive (mk G g)) : motive q :=
  QuotientHomGroup.inductionOn (HomGroup.commutatorSubgroup G) q h

/-- Lemma (lines 2149–2151, part 1): `G^{ab}` is abelian (via `\label{RRR1}`). -/
instance {G : Type u} [HomGroup G] [IsRegularHomGroup G]
    : IsCommHomGroup (Group.Abelianization G) where
  mul_comm a b := by
    obtain ⟨g, rfl⟩ := mk_surjective G a
    obtain ⟨h, rfl⟩ := mk_surjective G b
    apply HomGroup.comm_of_inv_mul_mul_eq_one
    have hc : ((mk G g)⁻¹ * (mk G h)⁻¹) * (mk G g * mk G h) =
        mk G (HomGroup.commutator g h) := by simp [HomGroup.commutator_def]
    rw [hc, mk_eq_one_iff]; exact HomGroup.commutator_mem_commutatorSubgroup g h

end Group.Abelianization

/-- Lemma (lines 2149–2151, part 2): if `G / H` is abelian, then `[G, G] ≤ H`. -/
theorem commutatorSubgroup_le_of_quotient_isComm {G : Type u} [HomGroup G] [IsRegularHomGroup G]
    (H : HomSubgroup G) [IsNormalHomSubgroup H] [IsTwistSurjectiveHomSubgroup H]
    [IsCommHomGroup (QuotientHomGroup G H)] :
    HomGroup.commutatorSubgroup G ≤ H := by
  rw [HomGroup.commutatorSubgroup_le_iff]; intro g h
  rw [← QuotientHomGroup.mk_eq_one_iff (H := H)]
  change QuotientHomGroup.mk H ((g⁻¹ * h⁻¹) * (g * h)) = 1
  simp only [HomGroupHom.map_mul, HomGroupHom.map_inv]
  change HomGroup.commutator (QuotientHomGroup.mk H g) (QuotientHomGroup.mk H h) = 1
  rw [HomGroup.commutator_eq_one_iff]; exact HomGroup.mul_comm_eq _ _

theorem isCommHomGroup_quotient_iff {G : Type u} [HomGroup G] [IsRegularHomGroup G]
    (H : HomSubgroup G) [IsNormalHomSubgroup H] [IsTwistSurjectiveHomSubgroup H] :
    IsCommHomGroup (QuotientHomGroup G H) ↔ HomGroup.commutatorSubgroup G ≤ H := by
  refine ⟨fun _ => commutatorSubgroup_le_of_quotient_isComm H, fun hle => ⟨fun a b => ?_⟩⟩
  obtain ⟨g, rfl⟩ := QuotientHomGroup.mk_surjective G H a
  obtain ⟨h, rfl⟩ := QuotientHomGroup.mk_surjective G H b
  apply HomGroup.comm_of_inv_mul_mul_eq_one
  let π := QuotientHomGroup.mk H
  change (π g)⁻¹ * (π h)⁻¹ * (π g * π h) = 1
  have hc : (π g)⁻¹ * (π h)⁻¹ * (π g * π h) = π (HomGroup.commutator g h) := by
    simp [HomGroup.commutator_def]
  rw [hc, QuotientHomGroup.mk_eq_one_iff]
  exact hle (HomGroup.commutator_mem_commutatorSubgroup g h)

namespace Group.Abelianization

variable {G : Type u} [HomGroup G] [IsRegularHomGroup G]

/-- Universal lift of `f : G →ₕ H` into a regular abelian Hom-group `H`. -/
@[expose] def lift {H : Type v} [HomGroup H] [IsRegularHomGroup H] [IsCommHomGroup H]
    (f : G →ₕ H) : Group.Abelianization G →ₕ H :=
  QuotientHomGroup.lift (HomGroup.commutatorSubgroup G) f <| by
    rw [HomGroup.commutatorSubgroup_le_iff]; intro g h
    rw [HomGroupHom.mem_ker, f.map_commutator, HomGroup.commutator_eq_one_iff]
    exact HomGroup.mul_comm_eq _ _

@[simp] theorem lift_mk {H : Type v} [HomGroup H] [IsRegularHomGroup H] [IsCommHomGroup H]
    (f : G →ₕ H) (g : G) : lift f (mk G g) = f g := rfl

@[simp] theorem lift_comp_mk {H : Type v} [HomGroup H] [IsRegularHomGroup H] [IsCommHomGroup H]
    (f : G →ₕ H) : (lift f).comp (mk G) = f := rfl

theorem hom_ext {H : Type v} [HomGroup H] {φ ψ : Group.Abelianization G →ₕ H}
    (h : φ.comp (mk G) = ψ.comp (mk G)) : φ = ψ := QuotientHomGroup.hom_ext h

/-- Proposition (lines 2162–2164): universal property of `Abelianization G`. -/
theorem existsUnique_lift {H : Type v} [HomGroup H] [IsRegularHomGroup H] [IsCommHomGroup H]
    (f : G →ₕ H) : ∃! φ : Group.Abelianization G →ₕ H, φ.comp (mk G) = f :=
  ⟨lift f, lift_comp_mk f, fun _ hψ => hom_ext (hψ.trans (lift_comp_mk f).symm)⟩

end Group.Abelianization

end AbelianizationSection

section SimpleHomGroups

/-- A Hom-group `G` is simple if it is nontrivial and has no proper nontrivial normal
Hom-subgroups (Definition, lines 2178–2181). -/
@[expose] def IsSimpleHomGroup (G : Type u) [HomGroup G] : Prop :=
  Nontrivial G ∧ ∀ H : HomSubgroup G, H.IsNormal → (H : Set G) = {(1 : G)} ∨ H = ⊤

theorem isSimpleHomGroup_def (G : Type u) [HomGroup G] :
    IsSimpleHomGroup G =
      (Nontrivial G ∧ ∀ H : HomSubgroup G, H.IsNormal → (H : Set G) = {(1 : G)} ∨ H = ⊤) := rfl

theorem isSimpleHomGroup_iff (G : Type u) [HomGroup G] :
    IsSimpleHomGroup G ↔
      Nontrivial G ∧ ∀ H : HomSubgroup G, H.IsNormal → (H : Set G) = {(1 : G)} ∨ H = ⊤ := Iff.rfl

theorem isSimpleHomGroup_iff_bot_or_top (G : Type u) [HomGroup G] [IsRegularHomGroup G] :
    IsSimpleHomGroup G ↔
      Nontrivial G ∧ ∀ H : HomSubgroup G, H.IsNormal → H = ⊥ ∨ H = ⊤ := by
  refine and_congr_right fun _ => forall₂_congr fun H _ => or_congr ?_ Iff.rfl
  rw [Set.ext_iff, HomSubgroup.ext_iff]
  simp only [SetLike.mem_coe, Set.mem_singleton_iff, HomSubgroup.mem_bot]

theorem isSimpleHomGroup_twistId_iff (A : Type u) [Group A] :
    IsSimpleHomGroup (TwistHomGroup (MonoidHom.id A)) ↔ IsSimpleGroup A := by
  constructor
  · rintro ⟨hnt, hS⟩
    have : Nontrivial A := by
      obtain ⟨⟨x⟩, ⟨y⟩, hxy⟩ := hnt; exact ⟨⟨x, y, fun h => hxy (congrArg TwistHomGroup.mk h)⟩⟩
    refine ⟨fun N hN => ?_⟩
    let H := HomSubgroup.twistHomGroupSubgroup (MonoidHom.id A) N fun _ hx => hx
    have hHN : H.IsNormal := fun ⟨g⟩ => by
      ext ⟨x⟩; simp only [HomSubgroup.mem_leftCoset_iff, HomSubgroup.mem_rightCoset_iff]
      refine ⟨fun ⟨⟨n⟩, hn, hgn⟩ => ⟨⟨g * n * g⁻¹⟩, hN.conj_mem n hn g, TwistHomGroup.ext ?_⟩,
        fun ⟨⟨n⟩, hn, hng⟩ =>
          ⟨⟨g⁻¹ * n * g⟩, by simpa [H] using hN.conj_mem n hn g⁻¹, TwistHomGroup.ext ?_⟩⟩
      · change (g * n * g⁻¹) * g = x
        rw [inv_mul_cancel_right]; exact congrArg TwistHomGroup.val hgn
      · change g * (g⁻¹ * n * g) = x
        rw [← mul_assoc, mul_inv_cancel_left]; exact congrArg TwistHomGroup.val hng
    rcases hS H hHN with hbot | htop
    · left; ext a
      simpa [H, Set.mem_singleton_iff, TwistHomGroup.ext_iff] using Set.ext_iff.mp hbot ⟨a⟩
    · right; ext a; change (⟨a⟩ : TwistHomGroup (MonoidHom.id A)) ∈ H ↔ True; rw [htop]; simp
  · intro hSA
    have hnt : Nontrivial (TwistHomGroup (MonoidHom.id A)) := by
      obtain ⟨x, y, hxy⟩ := hSA.exists_pair_ne
      exact ⟨⟨⟨x⟩, ⟨y⟩, fun h => hxy (congrArg TwistHomGroup.val h)⟩⟩
    refine ⟨hnt, fun H hHN => ?_⟩
    let N : Subgroup A :=
      { carrier := {a : A | (⟨a⟩ : TwistHomGroup (MonoidHom.id A)) ∈ H}
        one_mem' := H.one_mem, mul_mem' := H.mul_mem, inv_mem' := H.inv_mem }
    have hNN : N.Normal := ⟨fun n hn g => by
      obtain ⟨⟨k⟩, hk, hkg⟩ := (hHN ⟨g⟩) ▸ H.mul_mem_leftCoset ⟨g⟩ hn
      have hc : g * n * g⁻¹ = k := mul_inv_eq_iff_eq_mul.mpr (congrArg TwistHomGroup.val hkg).symm
      change (⟨g * n * g⁻¹⟩ : TwistHomGroup (MonoidHom.id A)) ∈ H; rwa [hc]⟩
    rcases hSA.eq_bot_or_eq_top_of_normal N with hbot | htop
    · left; ext ⟨a⟩
      simp only [SetLike.mem_coe, Set.mem_singleton_iff, TwistHomGroup.ext_iff,
        TwistHomGroup.val_one]
      change a ∈ N ↔ a = 1; rw [hbot, Subgroup.mem_bot]
    · right; ext ⟨a⟩; simp only [HomSubgroup.mem_top, iff_true]; change a ∈ N; rw [htop]; trivial

section SimpleCounterexamples

private lemma kerTwist_isNormal_of_eq_singleton {G : Type u} [HomGroup G] (h1 : (1 : G)⁻¹ = 1)
    (hker : (HomGroup.kerTwist G h1 : Set G) = {(1 : G)}) :
    (HomGroup.kerTwist G h1).IsNormal := fun g => by
  ext x; simp only [HomSubgroup.mem_leftCoset_iff, HomSubgroup.mem_rightCoset_iff]
  have hmem : ∀ y : G, y ∈ HomGroup.kerTwist G h1 → y = 1 := fun y hy => by
    change y ∈ (HomGroup.kerTwist G h1 : Set G) at hy; rwa [hker, Set.mem_singleton_iff] at hy
  constructor
  · rintro ⟨y, hy, rfl⟩; obtain rfl := hmem y hy
    exact ⟨1, (HomGroup.kerTwist G h1).one_mem, by rw [HomGroup.mul_one_eq, HomGroup.one_mul_eq]⟩
  · rintro ⟨y, hy, rfl⟩; obtain rfl := hmem y hy
    exact ⟨1, (HomGroup.kerTwist G h1).one_mem, by rw [HomGroup.mul_one_eq, HomGroup.one_mul_eq]⟩

/-- Counterexample 1 (Theorem, lines 2183–2185): `TwistHomGroup 1` on `ℤ/2ℤ` is simple with
`1⁻¹ = 1` and `Ker(α) = G`, hence not regular. -/
theorem simpleTrivialTwist_isSimple_not_regular :
    let φ : Multiplicative (ZMod 2) →* Multiplicative (ZMod 2) := 1
    IsSimpleHomGroup (TwistHomGroup φ) ∧ (1 : TwistHomGroup φ)⁻¹ = 1 ∧
      HomGroup.kerTwist (TwistHomGroup φ) (by ext; simp) = ⊤ ∧
      ¬ IsRegularHomGroup (TwistHomGroup φ) := by
  intro φ
  have hnt : Nontrivial (TwistHomGroup φ) :=
    ⟨⟨⟨1⟩, ⟨Multiplicative.ofAdd 1⟩, fun h =>
      (by decide : (1 : Multiplicative (ZMod 2)) ≠ Multiplicative.ofAdd 1)
        (congrArg TwistHomGroup.val h)⟩⟩
  have hS : IsSimpleHomGroup (TwistHomGroup φ) := ⟨hnt, fun H _ => by
    by_cases h1 : (⟨Multiplicative.ofAdd 1⟩ : TwistHomGroup φ) ∈ H
    · right; ext ⟨x⟩; simp only [HomSubgroup.mem_top, iff_true]
      rcases (by revert x; decide : x = 1 ∨ x = Multiplicative.ofAdd 1) with rfl | rfl
      exacts [H.one_mem, h1]
    · left; ext ⟨x⟩
      simp only [SetLike.mem_coe, Set.mem_singleton_iff, TwistHomGroup.ext_iff,
        TwistHomGroup.val_one]
      rcases (by revert x; decide : x = 1 ∨ x = Multiplicative.ofAdd 1) with rfl | rfl
      · exact ⟨fun _ => rfl, fun _ => H.one_mem⟩
      · exact ⟨fun h => absurd h h1, fun h =>
          False.elim ((by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1) h)⟩⟩
  have hker : HomGroup.kerTwist (TwistHomGroup φ) (by ext; simp) = ⊤ := by
    ext ⟨x⟩; simp [φ, TwistHomGroup.ext_iff]
  have hnotreg : ¬ IsRegularHomGroup (TwistHomGroup φ) := fun hreg =>
    (by decide : (1 : Multiplicative (ZMod 2)) ≠ Multiplicative.ofAdd 1)
      (congrArg TwistHomGroup.val (hreg.bijective_twist.injective (by ext; simp [φ])))
  exact ⟨hS, by ext; simp, hker, hnotreg⟩

section InfiniteAlternating

private def finLtEquiv (n : ℕ) : Fin n ≃ {k : ℕ // k < n} :=
  ⟨fun i => ⟨i.1, i.2⟩, fun k => ⟨k.1, k.2⟩, fun _ => rfl, fun _ => rfl⟩

private def finLtFinEquiv {m n : ℕ} (h : m ≤ n) : Fin m ≃ {i : Fin n // (i : ℕ) < m} :=
  ⟨fun i => ⟨i.castLE h, i.2⟩, fun i => ⟨i.1.1, i.2⟩, fun _ => rfl, fun _ => rfl⟩

private def finSuccEquiv (n : ℕ) : Fin n ≃ {i : Fin (n + 1) // i ≠ 0} :=
  ⟨fun i => ⟨i.succ, Fin.succ_ne_zero _⟩, fun i => i.1.pred i.2,
    fun _ => Fin.pred_succ _, fun i => Subtype.ext (Fin.succ_pred i.1 i.2)⟩

private def embedFinPerm (n : ℕ) : Equiv.Perm (Fin n) →* Equiv.Perm ℕ :=
  Equiv.Perm.extendDomainHom (finLtEquiv n)

private lemma embedFinPerm_apply_lt {n k : ℕ} (σ : Equiv.Perm (Fin n)) (hk : k < n) :
    embedFinPerm n σ k = (σ ⟨k, hk⟩ : ℕ) := by
  change (Equiv.Perm.extendDomain σ (finLtEquiv n) : ℕ → ℕ) k = _
  rw [Equiv.Perm.extendDomain_apply_subtype σ (finLtEquiv n) hk]; rfl

private lemma embedFinPerm_apply_ge {n k : ℕ} (σ : Equiv.Perm (Fin n)) (hk : ¬ k < n) :
    embedFinPerm n σ k = k :=
  Equiv.Perm.extendDomain_apply_not_subtype σ (finLtEquiv n) hk

private def liftAlt {m n : ℕ} (h : m ≤ n) :
    alternatingGroup (Fin m) →* alternatingGroup (Fin n) where
  toFun σ := ⟨Equiv.Perm.extendDomain σ.1 (finLtFinEquiv h), by
    rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_extendDomain,
      ← Equiv.Perm.mem_alternatingGroup]; exact σ.2⟩
  map_one' := Subtype.ext (Equiv.Perm.extendDomain_one _)
  map_mul' _ _ := Subtype.ext (Equiv.Perm.extendDomain_mul _ _ _).symm

private lemma embedFinPerm_liftAlt {m n : ℕ} (h : m ≤ n) (σ : alternatingGroup (Fin m)) :
    embedFinPerm n (liftAlt h σ).1 = embedFinPerm m σ.1 := by
  ext k; by_cases hkm : k < m
  · have hkn : k < n := lt_of_lt_of_le hkm h
    rw [embedFinPerm_apply_lt _ hkn, embedFinPerm_apply_lt _ hkm]
    have hk' : (⟨k, hkn⟩ : Fin n) = (finLtFinEquiv h) ⟨k, hkm⟩ := rfl
    change ((σ.1.extendDomain (finLtFinEquiv h) ⟨k, hkn⟩ : Fin n) : ℕ) = _
    rw [hk', Equiv.Perm.extendDomain_apply_image]; rfl
  · by_cases hkn : k < n
    · rw [embedFinPerm_apply_lt _ hkn, embedFinPerm_apply_ge _ hkm]
      change ((σ.1.extendDomain (finLtFinEquiv h) ⟨k, hkn⟩ : Fin n) : ℕ) = k
      exact congrArg Fin.val
        (Equiv.Perm.extendDomain_apply_not_subtype σ.1 (finLtFinEquiv h) (by simpa using hkm))
    · rw [embedFinPerm_apply_ge _ hkn, embedFinPerm_apply_ge _ hkm]

/-- The infinite alternating group `A_∞ = ⋃_n A_n ≤ Equiv.Perm ℕ`. -/
def altInfSubgroup : Subgroup (Equiv.Perm ℕ) where
  carrier := {σ : Equiv.Perm ℕ | ∃ n : ℕ, ∃ y : alternatingGroup (Fin n), embedFinPerm n y.1 = σ}
  one_mem' := ⟨0, 1, map_one _⟩
  mul_mem' := by
    rintro _ _ ⟨n₁, y₁, rfl⟩ ⟨n₂, y₂, rfl⟩
    refine ⟨max n₁ n₂, liftAlt (le_max_left _ _) y₁ * liftAlt (le_max_right _ _) y₂, ?_⟩
    rw [Subgroup.coe_mul, map_mul, embedFinPerm_liftAlt, embedFinPerm_liftAlt]
  inv_mem' := by rintro _ ⟨n, y, rfl⟩; exact ⟨n, y⁻¹, by rw [Subgroup.coe_inv, map_inv]⟩

private def embedAlt (n : ℕ) : alternatingGroup (Fin n) →* altInfSubgroup where
  toFun σ := ⟨embedFinPerm n σ.1, ⟨n, σ, rfl⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

private def shiftPerm : Equiv.Perm ℕ →* Equiv.Perm ℕ where
  toFun σ :=
    { toFun := fun n => match n with | 0 => 0 | k + 1 => σ k + 1
      invFun := fun n => match n with | 0 => 0 | k + 1 => σ⁻¹ k + 1
      left_inv := fun n => by cases n <;> simp
      right_inv := fun n => by cases n <;> simp }
  map_one' := by ext n; cases n <;> rfl
  map_mul' _ _ := by ext n; cases n <;> rfl

private lemma shiftPerm_injective : Injective shiftPerm := fun _ _ h =>
  Equiv.Perm.ext fun k => Nat.succ.inj (congrArg (fun p : Equiv.Perm ℕ => p (k + 1)) h)

private lemma shiftPerm_mem_altInfSubgroup {σ : Equiv.Perm ℕ} (hσ : σ ∈ altInfSubgroup) :
    shiftPerm σ ∈ altInfSubgroup := by
  obtain ⟨n, y, rfl⟩ := hσ
  let y' : alternatingGroup (Fin (n + 1)) := ⟨y.1.extendDomain (finSuccEquiv n), by
    rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_extendDomain,
      ← Equiv.Perm.mem_alternatingGroup]; exact y.2⟩
  refine ⟨n + 1, y', ?_⟩; ext k; cases k with
  | zero =>
    rw [embedFinPerm_apply_lt _ (Nat.succ_pos n)]
    change ((y.1.extendDomain (finSuccEquiv n) 0 : Fin (n + 1)) : ℕ) = 0
    rw [Equiv.Perm.extendDomain_apply_not_subtype y.1 (finSuccEquiv n) (by simp)]; rfl
  | succ j =>
    by_cases hj : j < n
    · rw [embedFinPerm_apply_lt _ (Nat.succ_lt_succ hj)]
      have hsucc : (⟨j + 1, Nat.succ_lt_succ hj⟩ : Fin (n + 1)) =
          ((finSuccEquiv n) ⟨j, hj⟩).1 := Fin.ext rfl
      change ((y.1.extendDomain (finSuccEquiv n) ⟨j + 1, Nat.succ_lt_succ hj⟩ :
        Fin (n + 1)) : ℕ) = _
      rw [hsucc, Equiv.Perm.extendDomain_apply_image]
      change (y.1 ⟨j, hj⟩ : ℕ) + 1 = embedFinPerm n y.1 j + 1; rw [embedFinPerm_apply_lt _ hj]
    · rw [embedFinPerm_apply_ge _ (by omega)]
      change j + 1 = embedFinPerm n y.1 j + 1; rw [embedFinPerm_apply_ge _ hj]

/-- Shift endomorphism `σ ↦ (0 ↦ 0, k + 1 ↦ σ k + 1)` on `altInfSubgroup`. -/
def altShiftHom : altInfSubgroup →* altInfSubgroup where
  toFun x := ⟨shiftPerm x.1, shiftPerm_mem_altInfSubgroup x.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

/-- Twisted Hom-group on `A_∞` along `altShiftHom`. -/
abbrev AltInfShiftHomGroup : Type := TwistHomGroup altShiftHom

private lemma conj_altShiftHom_eq (u : altInfSubgroup) :
    ∃ τ : altInfSubgroup, τ * u * τ⁻¹ = altShiftHom u := by
  obtain ⟨n, y, hy⟩ := u.2
  let y2 : alternatingGroup (Fin (2 * n)) := liftAlt (by omega) y
  have hy2 : embedFinPerm (2 * n) y2.1 = u.1 := (embedFinPerm_liftAlt (by omega) y).trans hy
  let τ : altInfSubgroup :=
    embedAlt (2 * n + 1) ⟨finRotate (2 * n + 1), Equiv.Perm.finRotate_bit1_mem_alternatingGroup⟩
  refine ⟨τ, mul_inv_eq_iff_eq_mul.mpr (Subtype.ext ?_)⟩
  ext k; change τ.1 (u.1 k) = shiftPerm u.1 (τ.1 k)
  by_cases hklt : k < 2 * n
  · have huk : u.1 k < 2 * n := by
      rw [← hy2, embedFinPerm_apply_lt _ hklt]; exact (y2.1 ⟨k, hklt⟩).isLt
    have h1 : τ.1 (u.1 k) = u.1 k + 1 := by
      change embedFinPerm (2 * n + 1) (finRotate (2 * n + 1)) (u.1 k) = u.1 k + 1
      rw [embedFinPerm_apply_lt _ (by omega), finRotate_of_lt huk]
    have h2 : τ.1 k = k + 1 := by
      change embedFinPerm (2 * n + 1) (finRotate (2 * n + 1)) k = k + 1
      rw [embedFinPerm_apply_lt _ (by omega), finRotate_of_lt hklt]
    rw [h1, h2]; rfl
  · by_cases hkeq : k = 2 * n
    · subst hkeq
      have huk : u.1 (2 * n) = 2 * n := by rw [← hy2, embedFinPerm_apply_ge _ (by omega)]
      have h1 : τ.1 (2 * n) = 0 := by
        change embedFinPerm (2 * n + 1) (finRotate (2 * n + 1)) (2 * n) = 0
        rw [embedFinPerm_apply_lt _ (by omega), finRotate_last']
      rw [huk, h1]; rfl
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j + 1 := ⟨k - 1, by omega⟩
      have huk : u.1 (j + 1) = j + 1 := by rw [← hy2, embedFinPerm_apply_ge _ (by omega)]
      have huj : u.1 j = j := by rw [← hy2, embedFinPerm_apply_ge _ (by omega)]
      have hτ : τ.1 (j + 1) = j + 1 := by
        change embedFinPerm (2 * n + 1) (finRotate (2 * n + 1)) (j + 1) = j + 1
        rw [embedFinPerm_apply_ge _ (by omega)]
      rw [huk, hτ]; change j + 1 = u.1 j + 1; rw [huj]

/-- Counterexample 2 (Theorem, lines 2183–2185): `AltInfShiftHomGroup` is an infinite simple
Hom-group with `1⁻¹ = 1`, `Ker(α) = {1}`, and injective `twist`, yet `twist` is not surjective.
-/
theorem altInfShift_isSimple_ker_bot_not_surjective :
    IsSimpleHomGroup AltInfShiftHomGroup ∧ (1 : AltInfShiftHomGroup)⁻¹ = 1 ∧
      (HomGroup.kerTwist AltInfShiftHomGroup (by ext; rfl) : Set AltInfShiftHomGroup) =
        {(1 : AltInfShiftHomGroup)} ∧
      Injective (HomGroup.twist (G := AltInfShiftHomGroup)) ∧
      ¬ Surjective (HomGroup.twist (G := AltInfShiftHomGroup)) ∧
      ¬ IsRegularHomGroup AltInfShiftHomGroup := by
  have hinj_shift : Injective altShiftHom := fun _ _ h =>
    Subtype.ext (shiftPerm_injective (congrArg Subtype.val h))
  have hinj_tw : Injective (HomGroup.twist (G := AltInfShiftHomGroup)) := fun ⟨_⟩ ⟨_⟩ h =>
    congrArg TwistHomGroup.mk (hinj_shift (congrArg TwistHomGroup.val h))
  let g0 : altInfSubgroup :=
    embedAlt 3 ⟨finRotate 3, Equiv.Perm.finRotate_bit1_mem_alternatingGroup (n := 1)⟩
  have hg0_at0 : g0.1 0 = 1 := by
    change embedFinPerm 3 (finRotate 3) 0 = 1
    rw [embedFinPerm_apply_lt _ (by decide), finRotate_of_lt (by decide)]
  have hg0_ne : g0 ≠ 1 := fun h => by
    have h0 : g0.1 0 = 0 := congrArg (fun u : altInfSubgroup => u.1 0) h; omega
  have hnt : Nontrivial AltInfShiftHomGroup :=
    ⟨⟨⟨g0⟩, 1, fun h => hg0_ne (congrArg TwistHomGroup.val h)⟩⟩
  have hS : IsSimpleHomGroup AltInfShiftHomGroup := ⟨hnt, fun H hHN => by
    by_cases htriv : ∀ x : AltInfShiftHomGroup, x ∈ H → x = 1
    · left; ext x
      exact ⟨htriv x, fun hx => by rw [Set.mem_singleton_iff.mp hx]; exact H.one_mem⟩
    · push Not at htriv; obtain ⟨⟨h0⟩, hh0H, hh0ne⟩ := htriv
      have h0ne : h0 ≠ 1 := fun h => hh0ne (congrArg TwistHomGroup.mk h)
      have hconj_mem : ∀ g x : altInfSubgroup,
          (⟨x⟩ : AltInfShiftHomGroup) ∈ H → (⟨g * x * g⁻¹⟩ : AltInfShiftHomGroup) ∈ H := by
        intro g x hx
        obtain ⟨⟨y⟩, hyH, heq⟩ := (hHN ⟨g⟩) ▸ H.mul_mem_leftCoset ⟨g⟩ hx
        have heq' : y * g = g * x := hinj_shift (congrArg TwistHomGroup.val heq)
        rwa [mul_inv_eq_iff_eq_mul.mpr heq'.symm]
      let S : Subgroup altInfSubgroup :=
        { carrier := {x : altInfSubgroup | (⟨x⟩ : AltInfShiftHomGroup) ∈ H}
          one_mem' := H.one_mem
          mul_mem' := fun {a b} ha hb => by
            obtain ⟨τ, hτ⟩ := conj_altShiftHom_eq (a * b)
            have hc := hconj_mem τ⁻¹ (altShiftHom (a * b)) (H.mul_mem ha hb)
            have heq : τ⁻¹ * altShiftHom (a * b) * (τ⁻¹)⁻¹ = a * b := by
              rw [← hτ, inv_inv]; group
            rwa [heq] at hc
          inv_mem' := H.inv_mem }
      have hSN : S.Normal := ⟨fun n hn g => hconj_mem g n hn⟩
      have hStop : S = ⊤ := (Subgroup.eq_top_iff' S).mpr fun u => by
        obtain ⟨n₀, y₀, hy₀⟩ := h0.2; obtain ⟨n₁, y₁, hy₁⟩ := u.2
        let N := max 5 (max n₀ n₁)
        let y₀' := liftAlt (m := n₀) (n := N) (by omega) y₀
        let y₁' := liftAlt (m := n₁) (n := N) (by omega) y₁
        have hy₀' : embedAlt N y₀' = h0 := Subtype.ext ((embedFinPerm_liftAlt _ y₀).trans hy₀)
        have hy₁' : embedAlt N y₁' = u := Subtype.ext ((embedFinPerm_liftAlt _ y₁).trans hy₁)
        let K : Subgroup (alternatingGroup (Fin N)) := S.comap (embedAlt N)
        have hKN : K.Normal := Subgroup.Normal.comap hSN (embedAlt N)
        have hKbot : K ≠ ⊥ := fun hbot => by
          have hy0K : y₀' ∈ K := by change embedAlt N y₀' ∈ S; rw [hy₀']; exact hh0H
          rw [hbot, Subgroup.mem_bot] at hy0K; exact h0ne (by rw [← hy₀', hy0K, map_one])
        have hKtop : K = ⊤ :=
          (alternatingGroup.normal_subgroup_eq_bot_or_eq_top (by simp [N])).resolve_left hKbot
        have hy1K : y₁' ∈ K := hKtop.symm ▸ trivial
        change embedAlt N y₁' ∈ S at hy1K; rwa [hy₁'] at hy1K
      right; ext ⟨x⟩; simp only [HomSubgroup.mem_top, iff_true]
      exact show x ∈ S from hStop.symm ▸ trivial⟩
  have hker : (HomGroup.kerTwist AltInfShiftHomGroup (by ext; rfl) : Set AltInfShiftHomGroup) =
      {(1 : AltInfShiftHomGroup)} := by
    ext ⟨x⟩; simp only [SetLike.mem_coe, HomGroup.mem_kerTwist, Set.mem_singleton_iff]
    exact ⟨fun hx => hinj_tw (hx.trans HomGroup.map_one_twist.symm),
      fun hx => by rw [hx, HomGroup.map_one_twist]⟩
  have hnotsurj : ¬ Surjective (HomGroup.twist (G := AltInfShiftHomGroup)) := fun hsurj => by
    obtain ⟨⟨x⟩, hx⟩ := hsurj ⟨g0⟩
    have hx0 := congrArg (fun z : AltInfShiftHomGroup => z.val.1 0) hx
    change shiftPerm x.1 0 = g0.1 0 at hx0; have h0 : (0 : ℕ) = g0.1 0 := hx0; omega
  exact ⟨hS, by ext; rfl, hker, hinj_tw, hnotsurj, fun hreg => hnotsurj hreg.bijective_twist.2⟩

end InfiniteAlternating

/-- A 3-element non-regular Hom-group on `Fin 3` with `1 = ⟨0⟩`, `α = (0, 1, 1)`, `1⁻¹ = 1`, and
`Ker(α) = {0}` normal, witnessing that `Ker(α) = {1}` does not imply injectivity of `α`. -/
@[ext]
structure ThreeElemKerTrivialHomGroup where
  /-- Underlying `Fin 3` value. -/ val : Fin 3
  deriving DecidableEq

namespace ThreeElemKerTrivialHomGroup

/-- Twist map `(0, 1, 1)` on `Fin 3`. -/
@[expose] def twistVal (x : Fin 3) : Fin 3 := if x = 0 then 0 else 1

/-- Multiplication table on `Fin 3` via `ZMod 2`. -/
@[expose] def mulVal (x y : Fin 3) : Fin 3 := if twistVal x = twistVal y then 0 else 1

instance : Mul ThreeElemKerTrivialHomGroup := ⟨fun x y => ⟨mulVal x.val y.val⟩⟩
instance : One ThreeElemKerTrivialHomGroup := ⟨⟨0⟩⟩
instance : Inv ThreeElemKerTrivialHomGroup := ⟨fun x => ⟨twistVal x.val⟩⟩

/-- Verified Hom-group axioms for `ThreeElemKerTrivialHomGroup`. -/
theorem axioms_ok :
    (∀ x y z : Fin 3, mulVal (twistVal x) (mulVal y z) = mulVal (mulVal x y) (twistVal z)) ∧
    (∀ x y : Fin 3, twistVal (mulVal x y) = mulVal (twistVal x) (twistVal y)) ∧
    (∀ x : Fin 3, mulVal x 0 = twistVal x) ∧ (∀ x : Fin 3, mulVal 0 x = twistVal x) ∧
    (∀ x y : Fin 3, twistVal (mulVal x y) = mulVal (twistVal y) (twistVal x)) ∧
    (∀ x : Fin 3, mulVal x (twistVal x) = 0) ∧
    (∀ x : Fin 3, mulVal (twistVal x) x = 0) := by decide

instance : HomGroup ThreeElemKerTrivialHomGroup :=
  HomGroup.ofMulInv (fun x => ⟨twistVal x.val⟩)
    (fun ⟨a⟩ ⟨b⟩ ⟨c⟩ => congrArg mk (axioms_ok.1 a b c))
    (fun ⟨a⟩ ⟨b⟩ => congrArg mk (axioms_ok.2.1 a b))
    (fun ⟨a⟩ => congrArg mk (axioms_ok.2.2.1 a))
    (fun ⟨a⟩ => congrArg mk (axioms_ok.2.2.2.1 a)) rfl
    (fun ⟨a⟩ ⟨b⟩ => congrArg mk (axioms_ok.2.2.2.2.1 a b))
    (fun ⟨a⟩ => congrArg mk (axioms_ok.2.2.2.2.2.1 a))
    (fun ⟨a⟩ => congrArg mk (axioms_ok.2.2.2.2.2.2 a))

end ThreeElemKerTrivialHomGroup

/-- Counterexample 3 (Theorem, lines 2183–2185): `1⁻¹ = 1` and `Ker(α) = {1} ⊴ G`, yet `α` is
not injective. -/
theorem threeElemKerTrivial_ker_bot_not_injective :
    (1 : ThreeElemKerTrivialHomGroup)⁻¹ = 1 ∧
      (HomGroup.kerTwist ThreeElemKerTrivialHomGroup rfl : Set ThreeElemKerTrivialHomGroup) =
        {(1 : ThreeElemKerTrivialHomGroup)} ∧
      (HomGroup.kerTwist ThreeElemKerTrivialHomGroup rfl).IsNormal ∧
      ¬ Injective (HomGroup.twist (G := ThreeElemKerTrivialHomGroup)) ∧
      ¬ IsRegularHomGroup ThreeElemKerTrivialHomGroup := by
  have hker :
      (HomGroup.kerTwist ThreeElemKerTrivialHomGroup rfl : Set ThreeElemKerTrivialHomGroup) =
        {(1 : ThreeElemKerTrivialHomGroup)} := by
    ext ⟨x⟩
    change (⟨ThreeElemKerTrivialHomGroup.twistVal x⟩ : ThreeElemKerTrivialHomGroup) = ⟨0⟩ ↔
      (⟨x⟩ : ThreeElemKerTrivialHomGroup) = ⟨0⟩
    rw [ThreeElemKerTrivialHomGroup.ext_iff, ThreeElemKerTrivialHomGroup.ext_iff]
    revert x; decide
  have hnotinj : ¬ Injective (HomGroup.twist (G := ThreeElemKerTrivialHomGroup)) := fun hinj =>
    (by decide : (1 : Fin 3) ≠ 2) (congrArg ThreeElemKerTrivialHomGroup.val
      (hinj (rfl : HomGroup.twist (⟨1⟩ : ThreeElemKerTrivialHomGroup) = HomGroup.twist ⟨2⟩)))
  exact ⟨rfl, hker, kerTwist_isNormal_of_eq_singleton rfl hker, hnotinj,
    fun hreg => hnotinj hreg.bijective_twist.1⟩

/-- A 5-element simple non-regular Hom-group on `Fin 5` with `1 = ⟨0⟩`,
`twist = (0, 1, 2, 1, 2)`, `inv = (0, 2, 1, 2, 1)`, and multiplication table
`[[0,1,2,1,2],[1,2,0,2,0],[2,0,1,0,1],[1,4,0,4,0],[2,0,1,0,1]]`. -/
@[ext]
structure FiveElemSimpleNonReg where
  /-- Underlying `Fin 5` value. -/ val : Fin 5
  deriving DecidableEq

namespace FiveElemSimpleNonReg

/-- Multiplication table on `Fin 5`. -/
@[expose] def mulVal (x y : Fin 5) : Fin 5 :=
  match x.1, y.1 with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 1 | 0, 4 => 2
  | 1, 0 => 1 | 1, 1 => 2 | 1, 2 => 0 | 1, 3 => 2 | 1, 4 => 0
  | 2, 0 => 2 | 2, 1 => 0 | 2, 2 => 1 | 2, 3 => 0 | 2, 4 => 1
  | 3, 0 => 1 | 3, 1 => 4 | 3, 2 => 0 | 3, 3 => 4 | 3, 4 => 0
  | _, 0 => 2 | _, 1 => 0 | _, 2 => 1 | _, 3 => 0 | _, _ => 1

/-- Twist map `(0, 1, 2, 1, 2)` on `Fin 5`. -/
@[expose] def twistVal (x : Fin 5) : Fin 5 :=
  match x.1 with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | _ => 2

/-- Inversion map `(0, 2, 1, 2, 1)` on `Fin 5`. -/
@[expose] def invVal (x : Fin 5) : Fin 5 :=
  match x.1 with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 2 | _ => 1

instance : Mul FiveElemSimpleNonReg := ⟨fun x y => ⟨mulVal x.val y.val⟩⟩
instance : One FiveElemSimpleNonReg := ⟨⟨0⟩⟩
instance : Inv FiveElemSimpleNonReg := ⟨fun x => ⟨invVal x.val⟩⟩

/-- Verified Hom-group axioms for `FiveElemSimpleNonReg`. -/
theorem axioms_ok :
    (∀ x y z : Fin 5, mulVal (twistVal x) (mulVal y z) = mulVal (mulVal x y) (twistVal z)) ∧
    (∀ x y : Fin 5, twistVal (mulVal x y) = mulVal (twistVal x) (twistVal y)) ∧
    (∀ x : Fin 5, mulVal x 0 = twistVal x) ∧ (∀ x : Fin 5, mulVal 0 x = twistVal x) ∧
    (∀ x y : Fin 5, invVal (mulVal x y) = mulVal (invVal y) (invVal x)) ∧
    (∀ x : Fin 5, mulVal x (invVal x) = 0) ∧
    (∀ x : Fin 5, mulVal (invVal x) x = 0) := by decide

instance : HomGroup FiveElemSimpleNonReg :=
  HomGroup.ofMulInv (fun x => ⟨twistVal x.val⟩)
    (fun ⟨a⟩ ⟨b⟩ ⟨c⟩ => congrArg mk (axioms_ok.1 a b c))
    (fun ⟨a⟩ ⟨b⟩ => congrArg mk (axioms_ok.2.1 a b))
    (fun ⟨a⟩ => congrArg mk (axioms_ok.2.2.1 a))
    (fun ⟨a⟩ => congrArg mk (axioms_ok.2.2.2.1 a)) rfl
    (fun ⟨a⟩ ⟨b⟩ => congrArg mk (axioms_ok.2.2.2.2.1 a b))
    (fun ⟨a⟩ => congrArg mk (axioms_ok.2.2.2.2.2.1 a))
    (fun ⟨a⟩ => congrArg mk (axioms_ok.2.2.2.2.2.2 a))

end FiveElemSimpleNonReg

/-- Counterexample 4 (Theorem, lines 2183–2185): `FiveElemSimpleNonReg` is finite simple with
`1⁻¹ = 1`, `Ker(α) = {1} ⊴ G`, and `∃ g, α(g) ≠ 1`, yet `α` is not injective. -/
theorem fiveElemSimpleNonReg_isSimple_kerNormal_not_regular :
    IsSimpleHomGroup FiveElemSimpleNonReg ∧ (1 : FiveElemSimpleNonReg)⁻¹ = 1 ∧
      (HomGroup.kerTwist FiveElemSimpleNonReg rfl).IsNormal ∧
      (HomGroup.kerTwist FiveElemSimpleNonReg rfl : Set FiveElemSimpleNonReg) =
        {(1 : FiveElemSimpleNonReg)} ∧
      (∃ g : FiveElemSimpleNonReg, HomGroup.twist g ≠ 1) ∧
      ¬ Injective (HomGroup.twist (G := FiveElemSimpleNonReg)) ∧
      ¬ IsRegularHomGroup FiveElemSimpleNonReg := by
  have hnt : Nontrivial FiveElemSimpleNonReg := ⟨⟨⟨0⟩, ⟨1⟩, by decide⟩⟩
  have hS : IsSimpleHomGroup FiveElemSimpleNonReg := ⟨hnt, fun H hHN => by
    have h012 : (⟨1⟩ : FiveElemSimpleNonReg) ∈ H → H = ⊤ := fun h1m => by
      have h2 : (⟨2⟩ : FiveElemSimpleNonReg) ∈ H := H.inv_mem h1m
      obtain ⟨⟨k⟩, hkH, hkeq⟩ := (hHN ⟨3⟩) ▸ H.mul_mem_leftCoset ⟨3⟩ h1m
      have hk3 : k = 3 := (by decide : ∀ u : Fin 5,
        FiveElemSimpleNonReg.mulVal u 3 = FiveElemSimpleNonReg.mulVal 3 1 → u = 3)
          k (congrArg FiveElemSimpleNonReg.val hkeq)
      have h3 : (⟨3⟩ : FiveElemSimpleNonReg) ∈ H := hk3 ▸ hkH
      have h4 : (⟨4⟩ : FiveElemSimpleNonReg) ∈ H := H.mul_mem h3 h1m
      ext ⟨x⟩; simp only [HomSubgroup.mem_top, iff_true]
      match x with
      | 0 => exact H.one_mem | 1 => exact h1m | 2 => exact h2 | 3 => exact h3 | 4 => exact h4
    by_cases htriv : ∀ x : FiveElemSimpleNonReg, x ∈ H → x = 1
    · left; ext x
      exact ⟨htriv x, fun hx => by rw [Set.mem_singleton_iff.mp hx]; exact H.one_mem⟩
    · push Not at htriv; obtain ⟨⟨⟨x, hx⟩⟩, hxH, hxne⟩ := htriv; right
      have hx0 : x ≠ 0 := fun h => hxne (FiveElemSimpleNonReg.ext (by subst h; rfl))
      match x, hx, hx0 with
      | 0, _, h => exact absurd rfl h
      | 1, _, _ => exact h012 hxH | 2, _, _ => exact h012 (H.inv_mem hxH)
      | 3, _, _ => exact h012 (H.twist_mem hxH)
      | 4, _, _ => exact h012 (H.inv_mem (H.twist_mem hxH))⟩
  have hker :
      (HomGroup.kerTwist FiveElemSimpleNonReg rfl : Set FiveElemSimpleNonReg) =
        {(1 : FiveElemSimpleNonReg)} := by
    ext ⟨x⟩
    change (⟨FiveElemSimpleNonReg.twistVal x⟩ : FiveElemSimpleNonReg) = ⟨0⟩ ↔
      (⟨x⟩ : FiveElemSimpleNonReg) = ⟨0⟩
    rw [FiveElemSimpleNonReg.ext_iff, FiveElemSimpleNonReg.ext_iff]; revert x; decide
  have hnotinj : ¬ Injective (HomGroup.twist (G := FiveElemSimpleNonReg)) := fun hinj =>
    (by decide : (1 : Fin 5) ≠ 3) (congrArg FiveElemSimpleNonReg.val
      (hinj (rfl : HomGroup.twist (⟨1⟩ : FiveElemSimpleNonReg) = HomGroup.twist ⟨3⟩)))
  exact ⟨hS, rfl, kerTwist_isNormal_of_eq_singleton rfl hker, hker, ⟨⟨1⟩, by decide⟩, hnotinj,
    fun hreg => hnotinj hreg.bijective_twist.1⟩

end SimpleCounterexamples

section SharpRepairs

private lemma twistHomGroup_injective_of_isSimple {A : Type u} [Group A] (φ : A →* A)
    (hS : IsSimpleHomGroup (TwistHomGroup φ)) (hφ : φ ≠ 1) : Injective φ := by
  have h1 : (1 : TwistHomGroup φ)⁻¹ = 1 := by ext; simp
  have hne : HomGroup.kerTwist (TwistHomGroup φ) h1 ≠ ⊤ := fun htop => hφ <| by
    ext a
    have ha : (⟨a⟩ : TwistHomGroup φ) ∈ HomGroup.kerTwist (TwistHomGroup φ) h1 :=
      htop.symm ▸ trivial
    simpa [HomGroup.mem_kerTwist] using congrArg TwistHomGroup.val ha
  have hbot := (hS.2 _ (TwistHomGroup.kerTwist_isNormal φ)).resolve_right hne
  rw [← φ.ker_eq_bot_iff, eq_bot_iff]; intro a ha
  have haK : (⟨a⟩ : TwistHomGroup φ) ∈
      (HomGroup.kerTwist (TwistHomGroup φ) h1 : Set (TwistHomGroup φ)) := by
    simpa [HomGroup.mem_kerTwist, TwistHomGroup.ext_iff] using ha
  rw [hbot, Set.mem_singleton_iff] at haK; exact congrArg TwistHomGroup.val haK

/-- Sharp repair 1a: a simple `TwistHomGroup φ` with nontrivial surjective `φ` is regular. -/
theorem TwistHomGroup.isRegular_of_isSimple_of_surjective {A : Type u} [Group A] (φ : A →* A)
    (hS : IsSimpleHomGroup (TwistHomGroup φ)) (hφ : φ ≠ 1) (hsurj : Surjective φ) :
    IsRegularHomGroup (TwistHomGroup φ) :=
  TwistHomGroup.isRegular_iff.mpr ⟨twistHomGroup_injective_of_isSimple φ hS hφ, hsurj⟩

/-- Sharp repair 1b: a finite simple `TwistHomGroup φ` with `φ ≠ 1` is regular. -/
theorem TwistHomGroup.isRegular_of_isSimple_of_finite {A : Type u} [Group A] [Finite A]
    (φ : A →* A) (hS : IsSimpleHomGroup (TwistHomGroup φ)) (hφ : φ ≠ 1) :
    IsRegularHomGroup (TwistHomGroup φ) :=
  let hinj := twistHomGroup_injective_of_isSimple φ hS hφ
  TwistHomGroup.isRegular_iff.mpr ⟨hinj, Finite.surjective_of_injective hinj⟩

private lemma twist_injective_of_isSimple {G : Type u} [HomGroup G]
    (hS : IsSimpleHomGroup G) (h1 : (1 : G)⁻¹ = 1) (hkerN : (HomGroup.kerTwist G h1).IsNormal)
    (hnt : ∃ g : G, HomGroup.twist g ≠ 1) (hcancel : ∀ a b : G, a * b⁻¹ = 1 → a = b) :
    Injective (HomGroup.twist (G := G)) := by
  have hne : HomGroup.kerTwist G h1 ≠ ⊤ := fun htop => by
    obtain ⟨g, hg⟩ := hnt
    exact hg ((HomGroup.mem_kerTwist h1 g).mp (htop.symm ▸ (trivial : g ∈ ⊤)))
  have hbot := (hS.2 _ hkerN).resolve_right hne
  have hker_triv : ∀ x : G, HomGroup.twist x = 1 → x = 1 := fun x hx => by
    have hx' : x ∈ (HomGroup.kerTwist G h1 : Set G) := hx; rwa [hbot, Set.mem_singleton_iff] at hx'
  have hiter_triv : ∀ n : ℕ, ∀ x : G, HomGroup.twist^[n] x = 1 → x = 1 := fun n => by
    induction n with
    | zero => exact fun _ hx => hx
    | succ n ih => intro x hx; rw [Function.iterate_succ_apply'] at hx; exact ih _ (hker_triv _ hx)
  intro a b hab; apply hcancel; apply hker_triv
  rw [HomGroup.map_mul_twist, HomGroup.twist_inv_of_inv_one h1, hab, HomGroup.twist_mul_inv_twist,
    hiter_triv (HomGroup.invIndex b) _ (HomGroup.twist_invIndex_mul_inv b), HomGroup.map_one_twist]

/-- Sharp repair 2a: a simple Hom-group `G` with `1⁻¹ = 1`, normal `Ker(α)`, `∃ g, α g ≠ 1`,
`a * b⁻¹ = 1 → a = b`, and surjective `α` is regular. -/
theorem HomGroup.isRegular_of_isSimple_of_eq_of_mul_inv_eq_one {G : Type u} [HomGroup G]
    (hS : IsSimpleHomGroup G) (h1 : (1 : G)⁻¹ = 1) (hkerN : (HomGroup.kerTwist G h1).IsNormal)
    (hnt : ∃ g : G, HomGroup.twist g ≠ 1) (hcancel : ∀ a b : G, a * b⁻¹ = 1 → a = b)
    (hsurj : Surjective (HomGroup.twist (G := G))) : IsRegularHomGroup G :=
  ⟨⟨twist_injective_of_isSimple hS h1 hkerN hnt hcancel, hsurj⟩⟩

/-- Sharp repair 2b (finite version) for Theorem (lines 2183–2185). -/
theorem HomGroup.isRegular_of_isSimple_of_eq_of_mul_inv_eq_one_of_finite {G : Type u}
    [HomGroup G] [Finite G] (hS : IsSimpleHomGroup G) (h1 : (1 : G)⁻¹ = 1)
    (hkerN : (HomGroup.kerTwist G h1).IsNormal) (hnt : ∃ g : G, HomGroup.twist g ≠ 1)
    (hcancel : ∀ a b : G, a * b⁻¹ = 1 → a = b) : IsRegularHomGroup G :=
  let hinj := twist_injective_of_isSimple hS h1 hkerN hnt hcancel
  ⟨⟨hinj, Finite.surjective_of_injective hinj⟩⟩

/-- Sharp repair 3: any finite Hom-group with injective twist map is regular. -/
theorem HomGroup.isRegular_of_injective_of_finite {G : Type u} [HomGroup G] [Finite G]
    (hinj : Injective (HomGroup.twist (G := G))) : IsRegularHomGroup G :=
  ⟨⟨hinj, Finite.surjective_of_injective hinj⟩⟩

end SharpRepairs

section MaximalNormal

/-- A Hom-subgroup `H` of `G` is maximal normal if `H` is normal, `H ≠ ⊤`, and every normal
Hom-subgroup `K` containing `H` equals `H` or `⊤` (Definition, lines 2189–2195). -/
@[expose] def HomSubgroup.IsMaximalNormal {G : Type u} [HomGroup G] (H : HomSubgroup G) : Prop :=
  H.IsNormal ∧ H ≠ ⊤ ∧ ∀ K : HomSubgroup G, K.IsNormal → H ≤ K → K = H ∨ K = ⊤

theorem HomSubgroup.isMaximalNormal_def {G : Type u} [HomGroup G] (H : HomSubgroup G) :
    H.IsMaximalNormal =
      (H.IsNormal ∧ H ≠ ⊤ ∧ ∀ K : HomSubgroup G, K.IsNormal → H ≤ K → K = H ∨ K = ⊤) := rfl

theorem HomSubgroup.isMaximalNormal_iff {G : Type u} [HomGroup G] (H : HomSubgroup G) :
    H.IsMaximalNormal ↔
      H.IsNormal ∧ H ≠ ⊤ ∧ ∀ K : HomSubgroup G, K.IsNormal → H ≤ K → K = H ∨ K = ⊤ := Iff.rfl

/-- Proposition (lines 2196–2202): for normal twist-surjective `H ≤ G`,
`H.IsMaximalNormal ↔ IsSimpleHomGroup (QuotientHomGroup G H)`. -/
theorem HomSubgroup.isMaximalNormal_iff_quotient_isSimple {G : Type u}
    [HomGroup G] [IsRegularHomGroup G] (H : HomSubgroup G)
    [hN : IsNormalHomSubgroup H] [hH : IsTwistSurjectiveHomSubgroup H] :
    H.IsMaximalNormal ↔ IsSimpleHomGroup (QuotientHomGroup G H) := by
  have hnt_iff : H ≠ ⊤ ↔ Nontrivial (QuotientHomGroup G H) := by
    constructor
    · intro hne
      have hnot : ¬ ∀ g : G, g ∈ H := fun h =>
        hne (by ext g; exact ⟨fun _ => trivial, fun _ => h g⟩)
      push Not at hnot; obtain ⟨g, hg⟩ := hnot
      exact ⟨⟨QuotientHomGroup.mk H g, 1, fun heq => hg (QuotientHomGroup.mk_eq_one_iff.mp heq)⟩⟩
    · intro ⟨⟨q₁, q₂, hne⟩⟩ htop; apply hne
      obtain ⟨g₁, rfl⟩ := QuotientHomGroup.mk_surjective G H q₁
      obtain ⟨g₂, rfl⟩ := QuotientHomGroup.mk_surjective G H q₂
      rw [QuotientHomGroup.mk_eq_mk_iff, htop]; trivial
  constructor
  · rintro ⟨_, hne, hmax⟩
    refine ⟨hnt_iff.mp hne, fun M hMN => ?_⟩
    let K := M.comap (QuotientHomGroup.mk H)
    have hHK : H ≤ K := fun h hh => by
      change QuotientHomGroup.mk H h ∈ M
      rw [QuotientHomGroup.mk_eq_one_iff.mpr hh]; exact M.one_mem
    rcases hmax K (HomSubgroup.comap_isNormal (QuotientHomGroup.mk H) hMN) hHK with hKH | hKtop
    · left; ext q; obtain ⟨g, rfl⟩ := QuotientHomGroup.mk_surjective G H q
      simp only [SetLike.mem_coe, Set.mem_singleton_iff]
      refine ⟨fun hgM => QuotientHomGroup.mk_eq_one_iff.mpr ?_, fun heq => heq ▸ M.one_mem⟩
      have hgK : g ∈ K := hgM; rwa [hKH] at hgK
    · right; ext q; obtain ⟨g, rfl⟩ := QuotientHomGroup.mk_surjective G H q
      simp only [HomSubgroup.mem_top, iff_true]; change g ∈ K; rw [hKtop]; trivial
  · rintro ⟨hnt, hSimp⟩
    refine ⟨hN.isNormal, hnt_iff.mpr hnt, fun K hKN hHK => ?_⟩
    let M := K.map (QuotientHomGroup.mk H)
    rcases hSimp M (HomSubgroup.map_isNormal_of_surjective
        (QuotientHomGroup.mk_surjective G H) hKN) with hMbot | hMtop
    · left; refine le_antisymm (fun k hk => ?_) hHK
      have hmk : QuotientHomGroup.mk H k ∈ (M : Set (QuotientHomGroup G H)) := ⟨k, hk, rfl⟩
      rwa [hMbot, Set.mem_singleton_iff, QuotientHomGroup.mk_eq_one_iff] at hmk
    · right; ext g; simp only [HomSubgroup.mem_top, iff_true]
      let g' := ((HomGroup.twistEquiv G).symm)^[2] g
      obtain ⟨k, hkK, hkeq⟩ := (hMtop.symm ▸ trivial : QuotientHomGroup.mk H g' ∈ M)
      have hprod : HomGroup.twist k * (k⁻¹ * g') ∈ K :=
        K.mul_mem (K.twist_mem hkK) (hHK (QuotientHomGroup.mk_eq_mk_iff.mp hkeq))
      have heq : HomGroup.twist k * (k⁻¹ * g') = g := by
        rw [HomGroup.mul_hom_assoc_eq, HomGroup.mul_inv_self, HomGroup.one_mul_eq]
        change HomGroup.twist^[2] (((HomGroup.twistEquiv G).symm)^[2] g) = g
        simp [Function.iterate_succ_apply']
      rwa [heq] at hprod

end MaximalNormal

end SimpleHomGroups

end Papers.arxiv_2101_03333

end
