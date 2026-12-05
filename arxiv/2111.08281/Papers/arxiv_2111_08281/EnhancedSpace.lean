module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Bin Liu,
"Invariants and dualities of a certain parabolic group",
arXiv:2111.08281 (v1), https://arxiv.org/abs/2111.08281.
Original paper copyright (c) 2021 Bin Liu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import PaperLib.GroupTheory.SemidirectProduct.AffineSemidirect
public import PaperLib.LinearAlgebra.GeneralLinearGroup.ParabolicSubgroup
public import Mathlib.RepresentationTheory.Irreducible

import Mathlib.RingTheory.Finiteness.Prod
import TauCeti.RepresentationTheory.AsAlgebraHom

/-!
# Enhanced Groups, Enhanced Spaces, and Parabolic Subgroups

Formalization of Section 1.1 (`\label{def of group}`, `\label{def of module}`, eqs. `(1.1)`–`(1.4)`)
of Bin Liu, *Invariants and dualities of a certain parabolic group*
(`arXiv:2111.08281v1`, `main.tex`, lines 162–218), developed over
commutative rings and fields.

## Main declarations

- `Papers.arxiv_2111_08281.EnhancedGroup`, `expVec`, `unipotentSubgroup`, `inlHom`,
  `fstHom`, `isIrreducible_comp_fstHom_iff`, `naturalGLRep`, `enhancedGLAffineEquiv`: enhanced
  group $\underline{G} = G \times_\rho V$ with multiplication
  $(g_1, v_1) \cdot (g_2, v_2) = (g_1 g_2, \rho(g_1)(v_2) + v_1)$, unipotent subgroup, Levi
  homomorphisms, inflation irreducibility, and isomorphism with `AffineSemidirectGroup`.
- `Papers.arxiv_2111_08281.EnhancedSpace`, `ofVec`, `eta`, `projVec`, `projEta`,
  `EnhancedSpace.finBasis`, `enhancedRep`, `glEmbed`, `gmEmbed`, `enhancedGLEmbed`, `expGL`,
  `leviSubgroup`, `parabolicSubgroup`: enhanced module $\underline{V} = V \oplus k\eta$, basis
  extension, embeddings into $\mathrm{GL}(\underline{V})$, and stabilizer characterization
  `parabolicSubgroup = submoduleStabilizer (range (ofVec k V))`.

## Source correspondence

- `main.tex`:
  - Section 1.1 (`\label{def of group}`, `\label{def of module}`, eqs. `(1.1)`–`(1.4)`):
    `EnhancedGroup`, `expVec`, `unipotentSubgroup`, `inlHom`, `fstHom`,
    `isIrreducible_comp_fstHom_iff`, `naturalGLRep`, `enhancedGLAffineEquiv`, `EnhancedSpace`,
    `ofVec`, `eta`, `projVec`, `projEta`, `EnhancedSpace.finBasis`, `enhancedRep`, `glEmbed`,
    `gmEmbed`, `enhancedGLEmbed`, `expGL`, `leviSubgroup`, `parabolicSubgroup`,
    `leviSubgroupMulEquiv`, `parabolicSubgroupMulEquiv`,
    `parabolicSubgroup_eq_submoduleStabilizer`,
    `leviSubgroup_sup_closure_expGL_eq_parabolicSubgroup`.
-/

@[expose] public section

namespace Papers.arxiv_2111_08281

/-! ### 1. Enhanced Group $\underline{G} = G \times_\rho V$ -/

/-- The enhanced group $\underline{G} = G \times_\rho V$ associated to a representation $\rho$ of
$G$ on $V$, with group law $(g_1, v_1) \cdot (g_2, v_2) = (g_1 g_2, \rho(g_1)(v_2) + v_1)$. -/
@[ext] structure EnhancedGroup {k G V : Type*} [Semiring k] [Monoid G] [AddCommMonoid V]
    [Module k V] (ρ : Representation k G V) where
  /-- The underlying group component in $G$. -/
  grp : G
  /-- The vector translation component in $V$. -/
  vec : V

namespace EnhancedGroup

section Monoid
variable {k G V : Type*} [Semiring k] [Monoid G] [AddCommMonoid V] [Module k V]
  {ρ : Representation k G V}
instance instOne : One (EnhancedGroup ρ) := ⟨⟨1, 0⟩⟩
/-- Definitional unfolding of `1` in `EnhancedGroup ρ`. -/
lemma one_def : (1 : EnhancedGroup ρ) = ⟨1, 0⟩ := rfl
@[simp, grind =] lemma one_grp : (1 : EnhancedGroup ρ).grp = 1 := rfl
@[simp, grind =] lemma one_vec : (1 : EnhancedGroup ρ).vec = 0 := rfl
instance instMul : Mul (EnhancedGroup ρ) := ⟨fun x y ↦ ⟨x.grp * y.grp, ρ x.grp y.vec + x.vec⟩⟩
/-- Definitional unfolding of multiplication in `EnhancedGroup ρ`. -/
lemma mul_def (x y : EnhancedGroup ρ) : x * y = ⟨x.grp * y.grp, ρ x.grp y.vec + x.vec⟩ := rfl
@[simp, grind =] lemma mul_grp (x y : EnhancedGroup ρ) : (x * y).grp = x.grp * y.grp := rfl
@[simp, grind =] lemma mul_vec (x y : EnhancedGroup ρ) : (x * y).vec = ρ x.grp y.vec + x.vec := rfl
instance instMonoid : Monoid (EnhancedGroup ρ) where
  mul_assoc a b c := by
    ext <;> [exact mul_assoc a.grp b.grp c.grp;
      simp only [mul_vec, mul_grp, map_mul, mul_apply_eq_comp, map_add, add_assoc]]
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
instance instNontrivialLeft [Nontrivial G] : Nontrivial (EnhancedGroup ρ) :=
  let ⟨g₁, g₂, hg⟩ := exists_pair_ne G; ⟨⟨g₁, 0⟩, ⟨g₂, 0⟩, fun h ↦ hg (congrArg grp h)⟩
instance instNontrivialRight [Nontrivial V] : Nontrivial (EnhancedGroup ρ) :=
  let ⟨v₁, v₂, hv⟩ := exists_pair_ne V; ⟨⟨1, v₁⟩, ⟨1, v₂⟩, fun h ↦ hv (congrArg vec h)⟩
end Monoid

section Group
variable {k G V : Type*} [Ring k] [Group G] [AddCommGroup V] [Module k V] {ρ : Representation k G V}
instance instInv : Inv (EnhancedGroup ρ) := ⟨fun x ↦ ⟨x.grp⁻¹, -(ρ x.grp⁻¹ x.vec)⟩⟩
/-- Definitional unfolding of inversion in `EnhancedGroup ρ`. -/
lemma inv_def (x : EnhancedGroup ρ) : x⁻¹ = ⟨x.grp⁻¹, -(ρ x.grp⁻¹ x.vec)⟩ := rfl
@[simp, grind =] lemma inv_grp (x : EnhancedGroup ρ) : x⁻¹.grp = x.grp⁻¹ := rfl
@[simp, grind =] lemma inv_vec (x : EnhancedGroup ρ) : x⁻¹.vec = -(ρ x.grp⁻¹ x.vec) := rfl
instance instGroup : Group (EnhancedGroup ρ) where inv_mul_cancel _ := by ext <;> simp
end Group
end EnhancedGroup

section EnhancedGroupAPI
section Monoid
variable {k G V : Type*} [Semiring k] [Monoid G] [AddCommMonoid V] [Module k V]
  (ρ : Representation k G V)
/-- The unipotent inclusion $v \mapsto (1, v)$ from `Multiplicative V` into `EnhancedGroup ρ`. -/
def expVec : Multiplicative V →* EnhancedGroup ρ :=
  ⟨⟨fun v ↦ ⟨1, Multiplicative.toAdd v⟩, rfl⟩, fun _ _ ↦ by ext <;> simp [add_comm]⟩
lemma expVec_def (v : Multiplicative V) : expVec ρ v = ⟨1, Multiplicative.toAdd v⟩ := rfl
@[simp, grind =] lemma expVec_grp (v : Multiplicative V) : (expVec ρ v).grp = 1 := rfl
@[simp, grind =] lemma expVec_vec (v : Multiplicative V) :
    (expVec ρ v).vec = Multiplicative.toAdd v := rfl
/-- The unipotent inclusion `expVec ρ` is injective. -/
theorem injective_expVec : Function.Injective (expVec ρ) :=
  fun _ _ h ↦ Multiplicative.toAdd.injective (congrArg EnhancedGroup.vec h)
/-- The canonical Levi inclusion $g \mapsto (g, 0)$ from $G$ into `EnhancedGroup ρ`. -/
def inlHom : G →* EnhancedGroup ρ := ⟨⟨fun g ↦ ⟨g, 0⟩, rfl⟩, fun _ _ ↦ by ext <;> simp⟩
lemma inlHom_def (g : G) : inlHom ρ g = ⟨g, 0⟩ := rfl
@[simp, grind =] lemma inlHom_grp (g : G) : (inlHom ρ g).grp = g := rfl
@[simp, grind =] lemma inlHom_vec (g : G) : (inlHom ρ g).vec = 0 := rfl
/-- The Levi inclusion `inlHom ρ` is injective. -/
theorem injective_inlHom : Function.Injective (inlHom ρ) :=
  fun _ _ h ↦ congrArg EnhancedGroup.grp h
/-- The canonical Levi projection $(g, v) \mapsto g$ from `EnhancedGroup ρ` onto $G$. -/
def fstHom : EnhancedGroup ρ →* G := ⟨⟨fun x ↦ x.grp, rfl⟩, fun _ _ ↦ rfl⟩
lemma fstHom_def (x : EnhancedGroup ρ) : fstHom ρ x = x.grp := rfl
@[simp, grind =] lemma fstHom_apply (x : EnhancedGroup ρ) : fstHom ρ x = x.grp := rfl
@[simp, grind =] lemma fstHom_inlHom (g : G) : fstHom ρ (inlHom ρ g) = g := rfl
@[simp, grind =] lemma fstHom_expVec (v : Multiplicative V) : fstHom ρ (expVec ρ v) = 1 := rfl
/-- The Levi projection `fstHom ρ` is surjective. -/
theorem surjective_fstHom : Function.Surjective (fstHom ρ) := fun g ↦ ⟨inlHom ρ g, rfl⟩
lemma eq_expVec_mul_inlHom {ρ : Representation k G V} (x : EnhancedGroup ρ) :
    x = expVec ρ (Multiplicative.ofAdd x.vec) * inlHom ρ x.grp := by ext <;> simp
/-- A representation of $G$ inflated along `fstHom ρ` acts trivially on `expVec ρ`. -/
@[simp, grind =] theorem comp_fstHom_expVec {W : Type*} [AddCommMonoid W] [Module k W]
    (σ : Representation k G W) (v : Multiplicative V) :
    (σ.comp (fstHom ρ)) (expVec ρ v) = 1 := by simp
end Monoid

section Group
variable {k G V : Type*} [Ring k] [Group G] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V)
/-- The unipotent subgroup $V \le \underline{G}$ defined as the range of `expVec ρ`. -/
def unipotentSubgroup : Subgroup (EnhancedGroup ρ) := (expVec ρ).range
lemma unipotentSubgroup_def : unipotentSubgroup ρ = (expVec ρ).range := rfl
@[simp, grind =] lemma mem_unipotentSubgroup_iff {x : EnhancedGroup ρ} :
    x ∈ unipotentSubgroup ρ ↔ x.grp = 1 :=
  ⟨by rintro ⟨v, rfl⟩; rfl, fun hx ↦ ⟨Multiplicative.ofAdd x.vec, by ext <;> simp [hx]⟩⟩
/-- `unipotentSubgroup ρ` equals the kernel of `fstHom ρ`. -/
theorem unipotentSubgroup_eq_ker_fstHom : unipotentSubgroup ρ = (fstHom ρ).ker := by ext x; simp
instance instNormalUnipotentSubgroup : (unipotentSubgroup ρ).Normal := by
  rw [unipotentSubgroup_eq_ker_fstHom]; exact (fstHom ρ).normal_ker
@[simp] lemma inlHom_mul_expVec_mul_inlHom_inv (g : G) (v : Multiplicative V) :
    inlHom ρ g * expVec ρ v * (inlHom ρ g)⁻¹ =
      expVec ρ (Multiplicative.ofAdd (ρ g (Multiplicative.toAdd v))) := by ext <;> simp

/-- Inflation along `fstHom ρ` preserves simplicity of the underlying group-algebra module. -/
theorem isSimpleModule_comp_fstHom_iff {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]
    (σ : Representation R G W) :
    IsSimpleModule (MonoidAlgebra R (EnhancedGroup ρ))
        (Representation.asModule (σ.comp (fstHom ρ))) ↔
      IsSimpleModule (MonoidAlgebra R G) (Representation.asModule σ) := by
  let e : Representation.asModule (σ.comp (fstHom ρ)) ≃ₗ[R] Representation.asModule σ :=
    Representation.asModuleEquiv (σ.comp (fstHom ρ)) ≪≫ₗ (Representation.asModuleEquiv σ).symm
  have he_inl : ∀ (a : MonoidAlgebra R G) (x : Representation.asModule (σ.comp (fstHom ρ))),
      e (MonoidAlgebra.mapDomainRingHom R (inlHom ρ) a • x) = a • e x := fun a x ↦ by
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ ha hb => simp only [map_add, add_smul, ha, hb]
    | single g r =>
      have hd : MonoidAlgebra.mapDomainRingHom R (inlHom ρ) (MonoidAlgebra.single g r) =
          MonoidAlgebra.single (inlHom ρ g) r := MonoidAlgebra.mapDomain_single
      rw [hd, Representation.single_smul, Representation.single_smul]; rfl
  have he_fst : ∀ (a : MonoidAlgebra R (EnhancedGroup ρ)) (y : Representation.asModule σ),
      e.symm (MonoidAlgebra.mapDomainRingHom R (fstHom ρ) a • y) = a • e.symm y := fun a y ↦ by
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ ha hb => simp only [map_add, add_smul, ha, hb]
    | single x r =>
      have hd : MonoidAlgebra.mapDomainRingHom R (fstHom ρ) (MonoidAlgebra.single x r) =
          MonoidAlgebra.single (fstHom ρ x) r := MonoidAlgebra.mapDomain_single
      rw [hd, Representation.single_smul, Representation.single_smul]; rfl
  let iso : Submodule (MonoidAlgebra R (EnhancedGroup ρ))
      (Representation.asModule (σ.comp (fstHom ρ))) ≃o
      Submodule (MonoidAlgebra R G) (Representation.asModule σ) :=
    { toFun := fun N ↦
        { carrier := e '' (N : Set _), zero_mem' := ⟨0, N.zero_mem, map_zero e⟩
          add_mem' := fun ⟨x, hx, hxe⟩ ⟨y, hy, hye⟩ ↦
            ⟨x + y, N.add_mem hx hy, by rw [map_add, hxe, hye]⟩
          smul_mem' := fun a _ ⟨x, hx, hxe⟩ ↦
            ⟨MonoidAlgebra.mapDomainRingHom R (inlHom ρ) a • x, N.smul_mem _ hx, hxe ▸ he_inl a x⟩ }
      invFun := fun M ↦
        { carrier := e.symm '' (M : Set _), zero_mem' := ⟨0, M.zero_mem, map_zero e.symm⟩
          add_mem' := fun ⟨x, hx, hxe⟩ ⟨y, hy, hye⟩ ↦
            ⟨x + y, M.add_mem hx hy, by rw [map_add, hxe, hye]⟩
          smul_mem' := fun a _ ⟨x, hx, hxe⟩ ↦
            ⟨MonoidAlgebra.mapDomainRingHom R (fstHom ρ) a • x, M.smul_mem _ hx, hxe ▸ he_fst a x⟩ }
      left_inv := fun N ↦ by
        ext x; exact ⟨by rintro ⟨_, ⟨z, hz, rfl⟩, hzx⟩; simpa using hzx ▸ hz,
          fun hx ↦ ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩
      right_inv := fun M ↦ by
        ext y; exact ⟨by rintro ⟨_, ⟨z, hz, rfl⟩, hzy⟩; simpa using hzy ▸ hz,
          fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩
      map_rel_iff' := fun {N₁ N₂} ↦ by
        change (e '' (N₁ : Set _)) ⊆ (e '' (N₂ : Set _)) ↔ N₁ ≤ N₂
        rw [Set.image_subset_image_iff e.injective]; rfl }
  rw [isSimpleModule_iff, isSimpleModule_iff]; exact iso.isSimpleOrder_iff

/-- Over a field, inflation along `fstHom ρ` preserves irreducibility of representations. -/
theorem isIrreducible_comp_fstHom_iff {k' : Type*} [Field k'] {W : Type*} [AddCommGroup W]
    [Module k' W] (σ : Representation k' G W) :
    Representation.IsIrreducible (σ.comp (fstHom ρ)) ↔ Representation.IsIrreducible σ := by
  rw [Representation.irreducible_iff_isSimpleModule_asModule,
    Representation.irreducible_iff_isSimpleModule_asModule]
  exact isSimpleModule_comp_fstHom_iff ρ σ
end Group

/-- The tautological representation of `LinearMap.GeneralLinearGroup k V` on $V$. -/
def naturalGLRep (k V : Type*) [Semiring k] [AddCommMonoid V] [Module k V] :
    Representation k (LinearMap.GeneralLinearGroup k V) V :=
  ⟨⟨fun g ↦ (g : V →ₗ[k] V), rfl⟩, fun _ _ ↦ rfl⟩
lemma naturalGLRep_def (k V : Type*) [Semiring k] [AddCommMonoid V] [Module k V] :
    naturalGLRep k V = ⟨⟨fun g ↦ (g : V →ₗ[k] V), rfl⟩, fun _ _ ↦ rfl⟩ := rfl
@[simp, grind =] lemma naturalGLRep_apply (k V : Type*) [Semiring k] [AddCommMonoid V] [Module k V]
    (g : LinearMap.GeneralLinearGroup k V) (v : V) :
    naturalGLRep k V g v = (g : V →ₗ[k] V) v := rfl
/-- Canonical isomorphism between `EnhancedGroup (naturalGLRep k V)` and `AffineSemidirectGroup`. -/
def enhancedGLAffineEquiv (k V : Type*) [Ring k] [AddCommGroup V] [Module k V] :
    EnhancedGroup (naturalGLRep k V) ≃*
      AffineSemidirectGroup (LinearMap.GeneralLinearGroup k V) V :=
  ⟨⟨fun x ↦ ⟨x.grp, x.vec⟩, fun y ↦ ⟨y.levi, y.rad⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    fun _ _ ↦ by ext <;> [rfl; exact add_comm _ _]⟩
@[simp, grind =] lemma enhancedGLAffineEquiv_apply (k V : Type*) [Ring k] [AddCommGroup V]
    [Module k V] (x : EnhancedGroup (naturalGLRep k V)) :
    enhancedGLAffineEquiv k V x = ⟨x.grp, x.vec⟩ := rfl
@[simp, grind =] lemma enhancedGLAffineEquiv_symm_apply (k V : Type*) [Ring k] [AddCommGroup V]
    [Module k V] (y : AffineSemidirectGroup (LinearMap.GeneralLinearGroup k V) V) :
    (enhancedGLAffineEquiv k V).symm y = ⟨y.levi, y.rad⟩ := rfl
end EnhancedGroupAPI

/-! ### 2. Enhanced Space $\underline{V} = V \oplus k\eta$ and Parabolic Subgroups -/

/-- The enhanced vector space $\underline{V} = V \oplus k\eta$ with components `vec : V` and
`etaCoeff : k`. -/
@[ext] structure EnhancedSpace (k V : Type*) where
  /-- The component in $V$. -/
  vec : V
  /-- The scalar coefficient of the distinguished basis vector $\eta$. -/
  etaCoeff : k

namespace EnhancedSpace
variable {k V : Type*}
instance instZero [Zero k] [Zero V] : Zero (EnhancedSpace k V) := ⟨⟨0, 0⟩⟩
@[simp, grind =] lemma zero_vec [Zero k] [Zero V] : (0 : EnhancedSpace k V).vec = 0 := rfl
@[simp, grind =] lemma zero_etaCoeff [Zero k] [Zero V] : (0 : EnhancedSpace k V).etaCoeff = 0 := rfl
instance instAdd [Add k] [Add V] : Add (EnhancedSpace k V) :=
  ⟨fun x y ↦ ⟨x.vec + y.vec, x.etaCoeff + y.etaCoeff⟩⟩
@[simp, grind =] lemma add_vec [Add k] [Add V] (x y : EnhancedSpace k V) :
    (x + y).vec = x.vec + y.vec := rfl
@[simp, grind =] lemma add_etaCoeff [Add k] [Add V] (x y : EnhancedSpace k V) :
    (x + y).etaCoeff = x.etaCoeff + y.etaCoeff := rfl
instance instNeg [Neg k] [Neg V] : Neg (EnhancedSpace k V) := ⟨fun x ↦ ⟨-x.vec, -x.etaCoeff⟩⟩
@[simp, grind =] lemma neg_vec [Neg k] [Neg V] (x : EnhancedSpace k V) : (-x).vec = -x.vec := rfl
@[simp, grind =] lemma neg_etaCoeff [Neg k] [Neg V] (x : EnhancedSpace k V) :
    (-x).etaCoeff = -x.etaCoeff := rfl
instance instSub [Sub k] [Sub V] : Sub (EnhancedSpace k V) :=
  ⟨fun x y ↦ ⟨x.vec - y.vec, x.etaCoeff - y.etaCoeff⟩⟩
@[simp, grind =] lemma sub_vec [Sub k] [Sub V] (x y : EnhancedSpace k V) :
    (x - y).vec = x.vec - y.vec := rfl
@[simp, grind =] lemma sub_etaCoeff [Sub k] [Sub V] (x y : EnhancedSpace k V) :
    (x - y).etaCoeff = x.etaCoeff - y.etaCoeff := rfl
instance instSMul {R : Type*} [SMul R k] [SMul R V] : SMul R (EnhancedSpace k V) :=
  ⟨fun r x ↦ ⟨r • x.vec, r • x.etaCoeff⟩⟩
@[simp, grind =] lemma smul_vec {R : Type*} [SMul R k] [SMul R V] (r : R)
    (x : EnhancedSpace k V) : (r • x).vec = r • x.vec := rfl
@[simp, grind =] lemma smul_etaCoeff {R : Type*} [SMul R k] [SMul R V] (r : R)
    (x : EnhancedSpace k V) : (r • x).etaCoeff = r • x.etaCoeff := rfl
instance instAddCommMonoid [AddCommMonoid k] [AddCommMonoid V] :
    AddCommMonoid (EnhancedSpace k V) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul := nsmulRec
  add_comm _ _ := by ext <;> exact add_comm _ _
instance instAddCommGroup [AddCommGroup k] [AddCommGroup V] :
    AddCommGroup (EnhancedSpace k V) where
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  zsmul := zsmulRec
instance instModule [Semiring k] [AddCommMonoid V] [Module k V] :
    Module k (EnhancedSpace k V) where
  one_smul _ := by ext <;> exact one_smul _ _
  mul_smul _ _ _ := by ext <;> exact mul_smul _ _ _
  smul_zero _ := by ext <;> exact smul_zero _
  smul_add _ _ _ := by ext <;> exact smul_add _ _ _
  add_smul _ _ _ := by ext <;> exact add_smul _ _ _
  zero_smul _ := by ext <;> exact zero_smul _ _
instance instNontrivial [Nontrivial k] [Nonempty V] : Nontrivial (EnhancedSpace k V) :=
  let ⟨v⟩ := ‹Nonempty V›; let ⟨a, b, hab⟩ := exists_pair_ne k
  ⟨⟨v, a⟩, ⟨v, b⟩, fun h ↦ hab (congrArg etaCoeff h)⟩
end EnhancedSpace

section EnhancedSpaceLinear
section EtaOnly
variable (k V : Type*) [One k] [Zero V]
/-- The distinguished basis element $\eta = (0, 1) \in \underline{V}$. -/
def eta : EnhancedSpace k V := ⟨0, 1⟩
lemma eta_def : eta k V = ⟨0, 1⟩ := rfl
@[simp, grind =] lemma eta_vec : (eta k V).vec = 0 := rfl
@[simp, grind =] lemma eta_etaCoeff : (eta k V).etaCoeff = 1 := rfl
end EtaOnly

variable (k V : Type*) [Semiring k] [AddCommMonoid V] [Module k V]
/-- Canonical $k$-linear inclusion $V \hookrightarrow \underline{V}$, $u \mapsto (u, 0)$. -/
def ofVec : V →ₗ[k] EnhancedSpace k V :=
  ⟨⟨fun u ↦ ⟨u, 0⟩, fun _ _ ↦ by ext <;> simp⟩, fun _ _ ↦ by ext <;> simp⟩
lemma ofVec_def (u : V) : ofVec k V u = ⟨u, 0⟩ := rfl
@[simp, grind =] lemma ofVec_vec (u : V) : (ofVec k V u).vec = u := rfl
@[simp, grind =] lemma ofVec_etaCoeff (u : V) : (ofVec k V u).etaCoeff = 0 := rfl
lemma ofVec_apply (u : V) : ofVec k V u = ⟨u, 0⟩ := rfl
/-- The inclusion `ofVec k V` is injective. -/
theorem injective_ofVec : Function.Injective (ofVec k V) := fun _ _ h ↦ by
  simpa using congrArg EnhancedSpace.vec h
@[simp, grind =] lemma ofVec_add_smul_eta (u : V) (a : k) :
    ofVec k V u + a • eta k V = ⟨u, a⟩ := by ext <;> simp
lemma eq_ofVec_add_smul_eta (y : EnhancedSpace k V) :
    y = ofVec k V y.vec + y.etaCoeff • eta k V := by ext <;> simp
/-- The $k$-linear projection $\underline{V} \to V$, $(u, a) \mapsto u$. -/
def vecLinear : EnhancedSpace k V →ₗ[k] V := ⟨⟨fun x ↦ x.vec, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
@[simp, grind =] lemma vecLinear_apply (x : EnhancedSpace k V) : vecLinear k V x = x.vec := rfl
/-- The $k$-linear projection $\underline{V} \to k$, $(u, a) \mapsto a$. -/
def etaCoeffLinear : EnhancedSpace k V →ₗ[k] k :=
  ⟨⟨fun x ↦ x.etaCoeff, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
@[simp, grind =] lemma etaCoeffLinear_apply (x : EnhancedSpace k V) :
    etaCoeffLinear k V x = x.etaCoeff := rfl
/-- Canonical $k$-linear equivalence $\underline{V} \simeq_k V \times k$. -/
def prodLinearEquiv : EnhancedSpace k V ≃ₗ[k] V × k :=
  ⟨⟨⟨fun x ↦ (x.vec, x.etaCoeff), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
    fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
@[simp, grind =] lemma prodLinearEquiv_apply (x : EnhancedSpace k V) :
    prodLinearEquiv k V x = (x.vec, x.etaCoeff) := rfl
@[simp, grind =] lemma prodLinearEquiv_symm_apply (p : V × k) :
    (prodLinearEquiv k V).symm p = ⟨p.1, p.2⟩ := rfl
/-- The idempotent endomorphism $\underline{V} \to \underline{V}$ projecting onto $V$. -/
def projVec : Module.End k (EnhancedSpace k V) :=
  ⟨⟨fun x ↦ ⟨x.vec, 0⟩, fun _ _ ↦ by ext <;> simp⟩, fun _ _ ↦ by ext <;> simp⟩
lemma projVec_def (x : EnhancedSpace k V) : projVec k V x = ⟨x.vec, 0⟩ := rfl
@[simp, grind =] lemma projVec_vec (x : EnhancedSpace k V) : (projVec k V x).vec = x.vec := rfl
@[simp, grind =] lemma projVec_etaCoeff (x : EnhancedSpace k V) :
    (projVec k V x).etaCoeff = 0 := rfl
@[simp, grind =] lemma projVec_ofVec (u : V) : projVec k V (ofVec k V u) = ofVec k V u := by
  ext <;> simp
@[simp, grind =] lemma projVec_eta : projVec k V (eta k V) = 0 := by ext <;> simp
/-- The idempotent endomorphism $\underline{V} \to \underline{V}$ projecting onto $k\eta$. -/
def projEta : Module.End k (EnhancedSpace k V) :=
  ⟨⟨fun x ↦ ⟨0, x.etaCoeff⟩, fun _ _ ↦ by ext <;> simp⟩, fun _ _ ↦ by ext <;> simp⟩
lemma projEta_def (x : EnhancedSpace k V) : projEta k V x = ⟨0, x.etaCoeff⟩ := rfl
@[simp, grind =] lemma projEta_vec (x : EnhancedSpace k V) : (projEta k V x).vec = 0 := rfl
@[simp, grind =] lemma projEta_etaCoeff (x : EnhancedSpace k V) :
    (projEta k V x).etaCoeff = x.etaCoeff := rfl
@[simp, grind =] lemma projEta_ofVec (u : V) : projEta k V (ofVec k V u) = 0 := by ext <;> simp
@[simp, grind =] lemma projEta_eta : projEta k V (eta k V) = eta k V := by ext <;> simp
@[simp] lemma projVec_add_projEta : projVec k V + projEta k V = 1 := by ext x <;> simp
@[simp] lemma projEta_add_projVec : projEta k V + projVec k V = 1 := by
  rw [add_comm, projVec_add_projEta]
@[simp] lemma projVec_mul_self : projVec k V * projVec k V = projVec k V := by ext x <;> simp
@[simp] lemma projEta_mul_self : projEta k V * projEta k V = projEta k V := by ext x <;> simp
@[simp] lemma projVec_mul_projEta : projVec k V * projEta k V = 0 := by ext x <;> simp
@[simp] lemma projEta_mul_projVec : projEta k V * projVec k V = 0 := by ext x <;> simp
/-- The range of `projVec k V` equals the range of `ofVec k V`. -/
theorem range_projVec_eq_range_ofVec :
    LinearMap.range (projVec k V) = LinearMap.range (ofVec k V) := by
  ext x; exact ⟨fun ⟨y, hy⟩ ↦ ⟨y.vec, by ext <;> simp [← hy]⟩,
    fun ⟨u, hu⟩ ↦ ⟨ofVec k V u, by ext <;> simp [← hu]⟩⟩
/-- The range of `projEta k V` equals the $k$-span of `eta k V`. -/
theorem range_projEta_eq_span_eta :
    LinearMap.range (projEta k V) = Submodule.span k {eta k V} := by
  ext x; rw [LinearMap.mem_range, Submodule.mem_span_singleton]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨y.etaCoeff, by ext <;> simp [← hy]⟩,
    fun ⟨a, ha⟩ ↦ ⟨⟨0, a⟩, by ext <;> simp [← ha]⟩⟩
end EnhancedSpaceLinear

namespace EnhancedSpace
instance instModuleFinite {k V : Type*} [Semiring k] [AddCommMonoid V] [Module k V]
    [Module.Finite k V] : Module.Finite k (EnhancedSpace k V) :=
  Module.Finite.equiv (prodLinearEquiv k V).symm
instance instModuleFree {k V : Type*} [Semiring k] [AddCommMonoid V] [Module k V]
    [Module.Free k V] : Module.Free k (EnhancedSpace k V) :=
  Module.Free.of_equiv (prodLinearEquiv k V).symm
/-- Extending a basis $\{v_0, \dots, v_{n-1}\}$ of $V$ by $\eta$ to a basis of $\underline{V}$. -/
noncomputable def finBasis {k V : Type*} [Semiring k] [AddCommMonoid V] [Module k V] {n : ℕ}
    (b : Module.Basis (Fin n) k V) : Module.Basis (Fin (n + 1)) k (EnhancedSpace k V) :=
  ((b.prod (Module.Basis.singleton (Fin 1) k)).reindex
    ((_root_.Equiv.sumCongr (_root_.Equiv.refl (Fin n)) (_root_.Equiv.refl (Fin 1))).trans
      finSumFinEquiv)).map (prodLinearEquiv k V).symm
@[simp] theorem finBasis_castSucc {k V : Type*} [Semiring k] [AddCommMonoid V] [Module k V] {n : ℕ}
    (b : Module.Basis (Fin n) k V) (i : Fin n) :
    finBasis b (Fin.castSucc i) = ofVec k V (b i) := by
  simp only [finBasis, Module.Basis.map_apply, Module.Basis.reindex_apply, Equiv.symm_trans_apply,
    finSumFinEquiv_symm_apply_castSucc, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
    Equiv.refl_symm, Sum.map_inl, Module.Basis.prod_apply, Sum.elim_inl, Function.comp_apply,
    LinearMap.inl_apply]; ext <;> simp
@[simp] theorem finBasis_last {k V : Type*} [Semiring k] [AddCommMonoid V] [Module k V] {n : ℕ}
    (b : Module.Basis (Fin n) k V) : finBasis b (Fin.last n) = eta k V := by
  simp only [finBasis, Module.Basis.map_apply, Module.Basis.reindex_apply, Equiv.symm_trans_apply,
    finSumFinEquiv_symm_last, Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inr,
    Module.Basis.prod_apply, Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply,
    Module.Basis.singleton_apply]; ext <;> simp
@[simp] theorem finBasis_repr_castSucc {k V : Type*} [Semiring k] [AddCommMonoid V] [Module k V]
    {n : ℕ} (b : Module.Basis (Fin n) k V) (x : EnhancedSpace k V) (i : Fin n) :
    (finBasis b).repr x (Fin.castSucc i) = b.repr x.vec i := by
  simp [finBasis, finSumFinEquiv_symm_apply_castSucc]
@[simp] theorem finBasis_repr_last {k V : Type*} [Semiring k] [AddCommMonoid V] [Module k V] {n : ℕ}
    (b : Module.Basis (Fin n) k V) (x : EnhancedSpace k V) :
    (finBasis b).repr x (Fin.last n) = x.etaCoeff := by
  simp [finBasis, finSumFinEquiv_symm_last, Module.Basis.singleton_repr]
@[simp] theorem finBasis_repr_ofVec {k V : Type*} [Semiring k] [AddCommMonoid V] [Module k V]
    {n : ℕ} (b : Module.Basis (Fin n) k V) (u : V) (j : Fin (n + 1)) :
    (finBasis b).repr (ofVec k V u) j =
      if h : j.1 < n then b.repr u ⟨j.1, h⟩ else 0 := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> [simp [Fin.val_last]; simp [Fin.val_castSucc, i.isLt]]
@[simp] theorem finBasis_repr_eta {k V : Type*} [Semiring k] [AddCommMonoid V] [Module k V] {n : ℕ}
    (b : Module.Basis (Fin n) k V) (j : Fin (n + 1)) :
    (finBasis b).repr (eta k V) j = if j = Fin.last n then 1 else 0 := by
  refine Fin.lastCases ?_ (fun _ ↦ ?_) j <;> simp [Fin.castSucc_ne_last]
end EnhancedSpace

/-- Dimension identity $\dim_k \underline{V} = \dim_k V + 1$. -/
@[simp] theorem finrank_enhancedSpace {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] :
    Module.finrank k (EnhancedSpace k V) = Module.finrank k V + 1 := by
  rw [(prodLinearEquiv k V).finrank_eq, Module.finrank_prod, Module.finrank_self]

section EnhancedRep
variable {k G V : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid V] [Module k V]
/-- The enhanced representation of `EnhancedGroup ρ` on `EnhancedSpace k V`. -/
def enhancedRep (ρ : Representation k G V) :
    Representation k (EnhancedGroup ρ) (EnhancedSpace k V) where
  toFun x :=
    { toFun := fun y ↦ ⟨ρ x.grp y.vec + y.etaCoeff • x.vec, y.etaCoeff⟩
      map_add' := fun _ _ ↦ by ext <;> simp [map_add, add_smul]; abel
      map_smul' := fun _ _ ↦ by ext <;> [simp [map_smul, smul_smul]; simp] }
  map_one' := by ext y <;> simp
  map_mul' x₁ x₂ := by
    ext y
    · simp only [mul_apply_eq_comp, LinearMap.coe_mk, AddHom.coe_mk, EnhancedGroup.mul_grp,
        EnhancedGroup.mul_vec, map_mul, map_add, map_smul, add_assoc]
      congr 1; rw [smul_add, add_comm (y.etaCoeff • (ρ x₁.grp) x₂.vec)]
    · simp
lemma enhancedRep_def (ρ : Representation k G V) (x : EnhancedGroup ρ) (y : EnhancedSpace k V) :
    enhancedRep ρ x y = ⟨ρ x.grp y.vec + y.etaCoeff • x.vec, y.etaCoeff⟩ := rfl
@[simp, grind =] lemma enhancedRep_apply_vec (ρ : Representation k G V) (x : EnhancedGroup ρ)
    (y : EnhancedSpace k V) :
    (enhancedRep ρ x y).vec = ρ x.grp y.vec + y.etaCoeff • x.vec := rfl
@[simp, grind =] lemma enhancedRep_apply_etaCoeff (ρ : Representation k G V) (x : EnhancedGroup ρ)
    (y : EnhancedSpace k V) : (enhancedRep ρ x y).etaCoeff = y.etaCoeff := rfl
@[simp] lemma enhancedRep_ofVec (ρ : Representation k G V) (x : EnhancedGroup ρ) (u : V) :
    enhancedRep ρ x (ofVec k V u) = ofVec k V (ρ x.grp u) := by ext <;> simp
@[simp] lemma enhancedRep_eta (ρ : Representation k G V) (x : EnhancedGroup ρ) :
    enhancedRep ρ x (eta k V) = ofVec k V x.vec + eta k V := by ext <;> simp
end EnhancedRep

section Embeddings
variable (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V]
/-- Linear automorphism of `EnhancedSpace k V` induced by `(g, 0)`. -/
def glLinearEquiv (g : LinearMap.GeneralLinearGroup k V) :
    EnhancedSpace k V ≃ₗ[k] EnhancedSpace k V where
  toFun y := ⟨(g : V →ₗ[k] V) y.vec, y.etaCoeff⟩
  invFun y := ⟨(↑g⁻¹ : V →ₗ[k] V) y.vec, y.etaCoeff⟩
  left_inv y := by ext <;> [exact LinearMap.congr_fun g.inv_val y.vec; rfl]
  right_inv y := by ext <;> [exact LinearMap.congr_fun g.val_inv y.vec; rfl]
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp
/-- Canonical embedding `GL(V) →* GL(V ⊕ kη)`, `g ↦ diag(g, 1)`. -/
def glEmbed :
    LinearMap.GeneralLinearGroup k V →* LinearMap.GeneralLinearGroup k (EnhancedSpace k V) :=
  ⟨⟨fun g ↦ LinearMap.GeneralLinearGroup.ofLinearEquiv (glLinearEquiv k V g), by ext y <;> rfl⟩,
    fun _ _ ↦ by ext y <;> rfl⟩
@[simp, grind =] lemma glEmbed_apply_vec (g : LinearMap.GeneralLinearGroup k V)
    (y : EnhancedSpace k V) :
    ((glEmbed k V g : EnhancedSpace k V →ₗ[k] EnhancedSpace k V) y).vec = (g : V →ₗ[k] V) y.vec :=
  by change (glLinearEquiv k V g y).vec = _; rfl
@[simp, grind =] lemma glEmbed_apply_etaCoeff (g : LinearMap.GeneralLinearGroup k V)
    (y : EnhancedSpace k V) :
    ((glEmbed k V g : EnhancedSpace k V →ₗ[k] EnhancedSpace k V) y).etaCoeff = y.etaCoeff := by
  change (glLinearEquiv k V g y).etaCoeff = _; rfl
@[simp] lemma glEmbed_inv_apply_vec (g : LinearMap.GeneralLinearGroup k V)
    (y : EnhancedSpace k V) :
    ((↑(glEmbed k V g)⁻¹ : EnhancedSpace k V →ₗ[k] EnhancedSpace k V) y).vec =
      (↑g⁻¹ : V →ₗ[k] V) y.vec := by rw [← map_inv, glEmbed_apply_vec]
@[simp] lemma glEmbed_inv_apply_etaCoeff (g : LinearMap.GeneralLinearGroup k V)
    (y : EnhancedSpace k V) :
    ((↑(glEmbed k V g)⁻¹ : EnhancedSpace k V →ₗ[k] EnhancedSpace k V) y).etaCoeff = y.etaCoeff := by
  rw [← map_inv, glEmbed_apply_etaCoeff]
@[simp] lemma glEmbed_ofVec (g : LinearMap.GeneralLinearGroup k V) (u : V) :
    (glEmbed k V g : EnhancedSpace k V →ₗ[k] EnhancedSpace k V) (ofVec k V u) =
      ofVec k V ((g : V →ₗ[k] V) u) := by ext <;> simp
@[simp] lemma glEmbed_eta (g : LinearMap.GeneralLinearGroup k V) :
    (glEmbed k V g : EnhancedSpace k V →ₗ[k] EnhancedSpace k V) (eta k V) = eta k V := by
  ext <;> simp
/-- `glEmbed k V` is injective. -/
theorem injective_glEmbed : Function.Injective (glEmbed k V) := fun _ _ h ↦ by
  ext u; simpa using congrArg (fun (ψ : LinearMap.GeneralLinearGroup k (EnhancedSpace k V)) ↦
    ((ψ : EnhancedSpace k V →ₗ[k] EnhancedSpace k V) (ofVec k V u)).vec) h

/-- Linear automorphism of `EnhancedSpace k V` induced by `c ∈ kˣ`. -/
def gmLinearEquiv (c : kˣ) : EnhancedSpace k V ≃ₗ[k] EnhancedSpace k V where
  toFun y := ⟨y.vec, (c : k) * y.etaCoeff⟩
  invFun y := ⟨y.vec, ((c⁻¹ : kˣ) : k) * y.etaCoeff⟩
  left_inv y := by ext <;> [rfl; simp [← mul_assoc]]
  right_inv y := by ext <;> [rfl; simp [← mul_assoc]]
  map_add' _ _ := by ext <;> simp [mul_add]
  map_smul' _ _ := by ext <;> [rfl; simp [mul_left_comm]]
/-- Canonical embedding `G_m = kˣ →* GL(V ⊕ kη)`, `c ↦ diag(1, c)`. -/
def gmEmbed : kˣ →* LinearMap.GeneralLinearGroup k (EnhancedSpace k V) where
  toFun c := LinearMap.GeneralLinearGroup.ofLinearEquiv (gmLinearEquiv k V c)
  map_one' := by
    ext y <;> [rfl; (change (gmLinearEquiv k V 1 y).etaCoeff = y.etaCoeff; simp [gmLinearEquiv])]
  map_mul' c₁ c₂ := by
    ext y <;> [rfl; (change (gmLinearEquiv k V (c₁ * c₂) y).etaCoeff =
      (gmLinearEquiv k V c₁ (gmLinearEquiv k V c₂ y)).etaCoeff; simp [gmLinearEquiv, mul_assoc])]
@[simp, grind =] lemma gmEmbed_apply_vec (c : kˣ) (y : EnhancedSpace k V) :
    ((gmEmbed k V c : EnhancedSpace k V →ₗ[k] EnhancedSpace k V) y).vec = y.vec := by
  change (gmLinearEquiv k V c y).vec = _; rfl
@[simp, grind =] lemma gmEmbed_apply_etaCoeff (c : kˣ) (y : EnhancedSpace k V) :
    ((gmEmbed k V c : EnhancedSpace k V →ₗ[k] EnhancedSpace k V) y).etaCoeff =
      (c : k) * y.etaCoeff := by change (gmLinearEquiv k V c y).etaCoeff = _; rfl
@[simp] lemma gmEmbed_inv_apply_vec (c : kˣ) (y : EnhancedSpace k V) :
    ((↑(gmEmbed k V c)⁻¹ : EnhancedSpace k V →ₗ[k] EnhancedSpace k V) y).vec = y.vec := by
  rw [← map_inv, gmEmbed_apply_vec]
@[simp] lemma gmEmbed_inv_apply_etaCoeff (c : kˣ) (y : EnhancedSpace k V) :
    ((↑(gmEmbed k V c)⁻¹ : EnhancedSpace k V →ₗ[k] EnhancedSpace k V) y).etaCoeff =
      ((c⁻¹ : kˣ) : k) * y.etaCoeff := by rw [← map_inv, gmEmbed_apply_etaCoeff]
@[simp] lemma gmEmbed_ofVec (c : kˣ) (u : V) :
    (gmEmbed k V c : EnhancedSpace k V →ₗ[k] EnhancedSpace k V) (ofVec k V u) =
      ofVec k V u := by ext <;> simp
@[simp] lemma gmEmbed_eta (c : kˣ) :
    (gmEmbed k V c : EnhancedSpace k V →ₗ[k] EnhancedSpace k V) (eta k V) =
      (c : k) • eta k V := by ext <;> simp
/-- `gmEmbed k V` is injective. -/
theorem injective_gmEmbed : Function.Injective (gmEmbed k V) := fun _ _ h ↦ Units.ext <| by
  simpa using congrArg (fun (ψ : LinearMap.GeneralLinearGroup k (EnhancedSpace k V)) ↦
    ((ψ : EnhancedSpace k V →ₗ[k] EnhancedSpace k V) (eta k V)).etaCoeff) h
/-- Images of `glEmbed k V` and `gmEmbed k V` commute. -/
theorem commute_glEmbed_gmEmbed (g : LinearMap.GeneralLinearGroup k V) (c : kˣ) :
    Commute (glEmbed k V g) (gmEmbed k V c) := by ext y <;> simp

/-- Linear automorphism of `EnhancedSpace k V` induced by
`x ∈ EnhancedGroup (naturalGLRep k V)`. -/
def enhancedGLLinearEquiv (x : EnhancedGroup (naturalGLRep k V)) :
    EnhancedSpace k V ≃ₗ[k] EnhancedSpace k V where
  toFun y := enhancedRep (naturalGLRep k V) x y
  invFun y := enhancedRep (naturalGLRep k V) x⁻¹ y
  left_inv y := by
    change (enhancedRep (naturalGLRep k V) x⁻¹ * enhancedRep (naturalGLRep k V) x) y = y
    rw [← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
  right_inv y := by
    change (enhancedRep (naturalGLRep k V) x * enhancedRep (naturalGLRep k V) x⁻¹) y = y
    rw [← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  map_add' := (enhancedRep (naturalGLRep k V) x).map_add
  map_smul' := (enhancedRep (naturalGLRep k V) x).map_smul
/-- Canonical embedding `EnhancedGroup (naturalGLRep k V) →* GL(V ⊕ kη)`. -/
def enhancedGLEmbed :
    EnhancedGroup (naturalGLRep k V) →* LinearMap.GeneralLinearGroup k (EnhancedSpace k V) where
  toFun x := LinearMap.GeneralLinearGroup.ofLinearEquiv (enhancedGLLinearEquiv k V x)
  map_one' := by
    ext y <;> [change (enhancedGLLinearEquiv k V 1 y).vec = y.vec;
      change (enhancedGLLinearEquiv k V 1 y).etaCoeff = y.etaCoeff]
    · simp [enhancedGLLinearEquiv]
    · rfl
  map_mul' x₁ x₂ := by
    ext y <;> [
      (change (enhancedRep (naturalGLRep k V) (x₁ * x₂) y).vec =
        (enhancedRep (naturalGLRep k V) x₁ (enhancedRep (naturalGLRep k V) x₂ y)).vec;
       rw [map_mul, mul_apply_eq_comp]); rfl]
@[simp, grind =] lemma enhancedGLEmbed_apply_vec (x : EnhancedGroup (naturalGLRep k V))
    (y : EnhancedSpace k V) :
    ((enhancedGLEmbed k V x : EnhancedSpace k V →ₗ[k] EnhancedSpace k V) y).vec =
      (x.grp : V →ₗ[k] V) y.vec + y.etaCoeff • x.vec := by
  change (enhancedGLLinearEquiv k V x y).vec = _; rfl
@[simp, grind =] lemma enhancedGLEmbed_apply_etaCoeff (x : EnhancedGroup (naturalGLRep k V))
    (y : EnhancedSpace k V) :
    ((enhancedGLEmbed k V x : EnhancedSpace k V →ₗ[k] EnhancedSpace k V) y).etaCoeff =
      y.etaCoeff := by change (enhancedGLLinearEquiv k V x y).etaCoeff = _; rfl
@[simp] lemma enhancedGLEmbed_inv_apply_vec (x : EnhancedGroup (naturalGLRep k V))
    (y : EnhancedSpace k V) :
    ((↑(enhancedGLEmbed k V x)⁻¹ : EnhancedSpace k V →ₗ[k] EnhancedSpace k V) y).vec =
      (↑x.grp⁻¹ : V →ₗ[k] V) y.vec - y.etaCoeff • ((↑x.grp⁻¹ : V →ₗ[k] V) x.vec) := by
  rw [← map_inv, enhancedGLEmbed_apply_vec]; simp [sub_eq_add_neg]
@[simp] lemma enhancedGLEmbed_inv_apply_etaCoeff (x : EnhancedGroup (naturalGLRep k V))
    (y : EnhancedSpace k V) :
    ((↑(enhancedGLEmbed k V x)⁻¹ : EnhancedSpace k V →ₗ[k] EnhancedSpace k V) y).etaCoeff =
      y.etaCoeff := by rw [← map_inv, enhancedGLEmbed_apply_etaCoeff]
@[simp] lemma enhancedGLEmbed_inlHom (g : LinearMap.GeneralLinearGroup k V) :
    enhancedGLEmbed k V (inlHom (naturalGLRep k V) g) = glEmbed k V g := by ext y <;> simp
/-- `enhancedGLEmbed k V` is injective. -/
theorem injective_enhancedGLEmbed : Function.Injective (enhancedGLEmbed k V) := fun x₁ x₂ h ↦ by
  have hg : x₁.grp = x₂.grp := by
    ext u; simpa using congrArg (fun (ψ : LinearMap.GeneralLinearGroup k (EnhancedSpace k V)) ↦
      ((ψ : EnhancedSpace k V →ₗ[k] EnhancedSpace k V) (ofVec k V u)).vec) h
  refine EnhancedGroup.ext hg ?_
  simpa using congrArg (fun (ψ : LinearMap.GeneralLinearGroup k (EnhancedSpace k V)) ↦
    ((ψ : EnhancedSpace k V →ₗ[k] EnhancedSpace k V) (eta k V)).vec) h
/-- Compatibility of `naturalGLRep` restricted along `enhancedGLEmbed` with `enhancedRep`. -/
theorem naturalGLRep_comp_enhancedGLEmbed_eq :
    (naturalGLRep k (EnhancedSpace k V)).comp (enhancedGLEmbed k V) =
      enhancedRep (naturalGLRep k V) := by ext x y <;> simp

/-- The unipotent shear $e^v \in \mathrm{GL}(\underline{V})$ associated to $v \in V$. -/
def expGL (v : V) : LinearMap.GeneralLinearGroup k (EnhancedSpace k V) :=
  enhancedGLEmbed k V (expVec (naturalGLRep k V) (Multiplicative.ofAdd v))
lemma expGL_def (v : V) :
    expGL k V v = enhancedGLEmbed k V (expVec (naturalGLRep k V) (Multiplicative.ofAdd v)) := rfl
@[simp, grind =] lemma expGL_apply_vec (v : V) (y : EnhancedSpace k V) :
    ((expGL k V v : EnhancedSpace k V →ₗ[k] EnhancedSpace k V) y).vec =
      y.vec + y.etaCoeff • v := by simp [expGL_def]
@[simp, grind =] lemma expGL_apply_etaCoeff (v : V) (y : EnhancedSpace k V) :
    ((expGL k V v : EnhancedSpace k V →ₗ[k] EnhancedSpace k V) y).etaCoeff = y.etaCoeff := by
  simp [expGL_def]
@[simp] lemma expGL_ofVec (v u : V) :
    (expGL k V v : EnhancedSpace k V →ₗ[k] EnhancedSpace k V) (ofVec k V u) =
      ofVec k V u := by ext <;> simp
@[simp] lemma expGL_eta (v : V) :
    (expGL k V v : EnhancedSpace k V →ₗ[k] EnhancedSpace k V) (eta k V) =
      ofVec k V v + eta k V := by ext <;> simp
@[simp] lemma expGL_zero : expGL k V 0 = 1 := by ext y <;> simp
@[simp] lemma expGL_add (v₁ v₂ : V) : expGL k V (v₁ + v₂) = expGL k V v₁ * expGL k V v₂ := by
  rw [expGL_def, ofAdd_add, map_mul, map_mul]; rfl
@[simp] lemma expGL_neg (v : V) : expGL k V (-v) = (expGL k V v)⁻¹ := by
  rw [expGL_def, ofAdd_neg, map_inv, map_inv]; rfl
@[simp] lemma gmEmbed_mul_expGL_mul_gmEmbed_inv (c : kˣ) (v : V) :
    gmEmbed k V c * expGL k V v * (gmEmbed k V c)⁻¹ = expGL k V (((c⁻¹ : kˣ) : k) • v) := by
  ext y <;> [simp [smul_smul, mul_comm]; simp [mul_assoc]]
@[simp] lemma glEmbed_mul_expGL_mul_glEmbed_inv (g : LinearMap.GeneralLinearGroup k V) (v : V) :
    glEmbed k V g * expGL k V v * (glEmbed k V g)⁻¹ = expGL k V ((g : V →ₗ[k] V) v) := by
  ext y
  · simp only [Units.val_mul, mul_apply_eq_comp, glEmbed_apply_vec, expGL_apply_vec,
      glEmbed_inv_apply_vec, glEmbed_inv_apply_etaCoeff, map_add, map_smul]
    congr 1; exact LinearMap.congr_fun g.val_inv y.vec
  · simp

/-- Action of `G_m = kˣ` by group automorphisms on `EnhancedGroup (naturalGLRep k V)`. -/
def gmMulAut : kˣ →* MulAut (EnhancedGroup (naturalGLRep k V)) where
  toFun c :=
    { toFun := fun x ↦ ⟨x.grp, ((c⁻¹ : kˣ) : k) • x.vec⟩
      invFun := fun x ↦ ⟨x.grp, (c : k) • x.vec⟩
      left_inv := fun x ↦ by ext <;> simp [smul_smul]
      right_inv := fun x ↦ by ext <;> simp [smul_smul]
      map_mul' := fun _ _ ↦ by ext <;> [rfl; simp [smul_add, map_smul]] }
  map_one' := by ext x <;> simp
  map_mul' _ _ := by ext x <;> [rfl; simp [mul_inv_rev, smul_smul, mul_comm]]
@[simp, grind =] lemma gmMulAut_apply_grp (c : kˣ) (x : EnhancedGroup (naturalGLRep k V)) :
    (gmMulAut k V c x).grp = x.grp := rfl
@[simp, grind =] lemma gmMulAut_apply_vec (c : kˣ) (x : EnhancedGroup (naturalGLRep k V)) :
    (gmMulAut k V c x).vec = ((c⁻¹ : kˣ) : k) • x.vec := rfl

/-- The Levi subgroup
$\langle \mathrm{GL}(V), \mathbf{G}_m \rangle \le \mathrm{GL}(\underline{V})$. -/
def leviSubgroup : Subgroup (LinearMap.GeneralLinearGroup k (EnhancedSpace k V)) :=
  (glEmbed k V).range ⊔ (gmEmbed k V).range
lemma leviSubgroup_def : leviSubgroup k V = (glEmbed k V).range ⊔ (gmEmbed k V).range := rfl
/-- The parabolic subgroup
$\langle \underline{\mathrm{GL}(V)}, \mathbf{G}_m \rangle \le \mathrm{GL}(\underline{V})$. -/
def parabolicSubgroup : Subgroup (LinearMap.GeneralLinearGroup k (EnhancedSpace k V)) :=
  (enhancedGLEmbed k V).range ⊔ (gmEmbed k V).range
lemma parabolicSubgroup_def :
    parabolicSubgroup k V = (enhancedGLEmbed k V).range ⊔ (gmEmbed k V).range := rfl

/-- Membership criterion for `leviSubgroup k V`. -/
theorem mem_leviSubgroup_iff {ψ : LinearMap.GeneralLinearGroup k (EnhancedSpace k V)} :
    ψ ∈ leviSubgroup k V ↔
      ∃ (g : LinearMap.GeneralLinearGroup k V) (c : kˣ),
        ψ = glEmbed k V g * gmEmbed k V c := by
  refine ⟨fun hψ ↦ ?_, ?_⟩
  · let S : Subgroup (LinearMap.GeneralLinearGroup k (EnhancedSpace k V)) :=
      { carrier := {f | ∃ g c, f = glEmbed k V g * gmEmbed k V c}, one_mem' := ⟨1, 1, by simp⟩
        mul_mem' := by
          rintro _ _ ⟨g₁, c₁, rfl⟩ ⟨g₂, c₂, rfl⟩; refine ⟨g₁ * g₂, c₁ * c₂, ?_⟩
          simp only [map_mul, mul_assoc]
          rw [← mul_assoc (gmEmbed k V c₁), (commute_glEmbed_gmEmbed k V g₂ c₁).symm.eq, mul_assoc]
        inv_mem' := by
          rintro _ ⟨g, c, rfl⟩; refine ⟨g⁻¹, c⁻¹, ?_⟩
          rw [mul_inv_rev, ← map_inv, ← map_inv]
          exact (commute_glEmbed_gmEmbed k V g⁻¹ c⁻¹).symm.eq }
    exact (sup_le (by rintro _ ⟨g, rfl⟩; exact ⟨g, 1, by simp⟩)
      (by rintro _ ⟨c, rfl⟩; exact ⟨1, c, by simp⟩) : leviSubgroup k V ≤ S) hψ
  · rintro ⟨g, c, rfl⟩
    exact (leviSubgroup k V).mul_mem
      (Subgroup.mem_sup_left ⟨g, rfl⟩) (Subgroup.mem_sup_right ⟨c, rfl⟩)

private lemma gmEmbed_mul_enhancedGLEmbed (c : kˣ) (x : EnhancedGroup (naturalGLRep k V)) :
    gmEmbed k V c * enhancedGLEmbed k V x =
      enhancedGLEmbed k V (gmMulAut k V c x) * gmEmbed k V c := by
  ext y
  · simp only [Units.val_mul, mul_apply_eq_comp, gmEmbed_apply_vec, enhancedGLEmbed_apply_vec,
      gmEmbed_apply_etaCoeff, gmMulAut_apply_grp, gmMulAut_apply_vec, smul_smul]
    congr 2
    calc y.etaCoeff
        = y.etaCoeff * ((c : k) * ((c⁻¹ : kˣ) : k)) := by rw [c.mul_inv, mul_one]
      _ = (c : k) * y.etaCoeff * ((c⁻¹ : kˣ) : k) := by ring
  · simp

/-- Membership criterion for `parabolicSubgroup k V`. -/
theorem mem_parabolicSubgroup_iff {ψ : LinearMap.GeneralLinearGroup k (EnhancedSpace k V)} :
    ψ ∈ parabolicSubgroup k V ↔
      ∃ (x : EnhancedGroup (naturalGLRep k V)) (c : kˣ),
        ψ = enhancedGLEmbed k V x * gmEmbed k V c := by
  refine ⟨fun hψ ↦ ?_, ?_⟩
  · let S : Subgroup (LinearMap.GeneralLinearGroup k (EnhancedSpace k V)) :=
      { carrier := {f | ∃ x c, f = enhancedGLEmbed k V x * gmEmbed k V c}
        one_mem' := ⟨1, 1, by simp⟩
        mul_mem' := by
          rintro _ _ ⟨x₁, c₁, rfl⟩ ⟨x₂, c₂, rfl⟩; refine ⟨x₁ * gmMulAut k V c₁ x₂, c₁ * c₂, ?_⟩
          simp only [map_mul, mul_assoc]
          rw [← mul_assoc (gmEmbed k V c₁), gmEmbed_mul_enhancedGLEmbed k V c₁ x₂, mul_assoc]
        inv_mem' := by
          rintro _ ⟨x, c, rfl⟩; refine ⟨gmMulAut k V c⁻¹ x⁻¹, c⁻¹, ?_⟩
          rw [mul_inv_rev, ← map_inv, ← map_inv]; exact gmEmbed_mul_enhancedGLEmbed k V c⁻¹ x⁻¹ }
    exact (sup_le (by rintro _ ⟨x, rfl⟩; exact ⟨x, 1, by simp⟩)
      (by rintro _ ⟨c, rfl⟩; exact ⟨1, c, by simp⟩) : parabolicSubgroup k V ≤ S) hψ
  · rintro ⟨x, c, rfl⟩
    exact (parabolicSubgroup k V).mul_mem
      (Subgroup.mem_sup_left ⟨x, rfl⟩) (Subgroup.mem_sup_right ⟨c, rfl⟩)

/-- Underlying monoid homomorphism `GL(V) × G_m →* leviSubgroup k V`. -/
def leviSubgroupHom : (LinearMap.GeneralLinearGroup k V × kˣ) →* leviSubgroup k V where
  toFun p := ⟨glEmbed k V p.1 * gmEmbed k V p.2,
    (mem_leviSubgroup_iff k V).mpr ⟨p.1, p.2, rfl⟩⟩
  map_one' := by ext y <;> simp
  map_mul' _ _ := by ext y <;> [simp; simp [mul_assoc]]

/-- Canonical isomorphism `GL(V) × G_m ≃* leviSubgroup k V`. -/
noncomputable def leviSubgroupMulEquiv :
    (LinearMap.GeneralLinearGroup k V × kˣ) ≃* leviSubgroup k V :=
  MulEquiv.ofBijective (leviSubgroupHom k V)
    ⟨fun p₁ p₂ hp ↦ by
      have hcoe : glEmbed k V p₁.1 * gmEmbed k V p₁.2 =
          glEmbed k V p₂.1 * gmEmbed k V p₂.2 := congrArg Subtype.val hp
      have h1 : p₁.1 = p₂.1 := by
        ext u
        simpa using congrArg (fun (ψ : LinearMap.GeneralLinearGroup k (EnhancedSpace k V)) ↦
          ((ψ : EnhancedSpace k V →ₗ[k] EnhancedSpace k V) (ofVec k V u)).vec) hcoe
      refine Prod.ext h1 (Units.ext ?_)
      simpa using congrArg (fun (ψ : LinearMap.GeneralLinearGroup k (EnhancedSpace k V)) ↦
        ((ψ : EnhancedSpace k V →ₗ[k] EnhancedSpace k V) (eta k V)).etaCoeff) hcoe,
     fun ψ ↦ let ⟨g, c, hgc⟩ := (mem_leviSubgroup_iff k V).mp ψ.2; ⟨(g, c), Subtype.ext hgc.symm⟩⟩

@[simp, grind =] lemma coe_leviSubgroupMulEquiv_apply (p : LinearMap.GeneralLinearGroup k V × kˣ) :
    (leviSubgroupMulEquiv k V p : LinearMap.GeneralLinearGroup k (EnhancedSpace k V)) =
      glEmbed k V p.1 * gmEmbed k V p.2 := rfl

/-- Underlying monoid homomorphism
`EnhancedGroup (naturalGLRep k V) ⋊ G_m →* parabolicSubgroup k V`. -/
def parabolicSubgroupHom :
    (EnhancedGroup (naturalGLRep k V) ⋊[gmMulAut k V] kˣ) →* parabolicSubgroup k V where
  toFun p := ⟨enhancedGLEmbed k V p.left * gmEmbed k V p.right,
    (mem_parabolicSubgroup_iff k V).mpr ⟨p.left, p.right, rfl⟩⟩
  map_one' := by ext y <;> simp
  map_mul' p₁ p₂ := by
    apply Subtype.ext
    change enhancedGLEmbed k V (p₁.left * gmMulAut k V p₁.right p₂.left) *
        gmEmbed k V (p₁.right * p₂.right) =
      (enhancedGLEmbed k V p₁.left * gmEmbed k V p₁.right) *
        (enhancedGLEmbed k V p₂.left * gmEmbed k V p₂.right)
    simp only [map_mul, mul_assoc]
    rw [← mul_assoc (gmEmbed k V p₁.right), gmEmbed_mul_enhancedGLEmbed k V p₁.right p₂.left,
      mul_assoc]

/-- Canonical isomorphism `EnhancedGroup (naturalGLRep k V) ⋊ G_m ≃* parabolicSubgroup k V`. -/
noncomputable def parabolicSubgroupMulEquiv :
    (EnhancedGroup (naturalGLRep k V) ⋊[gmMulAut k V] kˣ) ≃* parabolicSubgroup k V :=
  MulEquiv.ofBijective (parabolicSubgroupHom k V)
    ⟨fun p₁ p₂ hp ↦ by
      have hcoe : enhancedGLEmbed k V p₁.left * gmEmbed k V p₁.right =
          enhancedGLEmbed k V p₂.left * gmEmbed k V p₂.right := congrArg Subtype.val hp
      have hr : p₁.right = p₂.right := Units.ext <| by
        simpa using congrArg (fun (ψ : LinearMap.GeneralLinearGroup k (EnhancedSpace k V)) ↦
          ((ψ : EnhancedSpace k V →ₗ[k] EnhancedSpace k V) (eta k V)).etaCoeff) hcoe
      have hl : p₁.left = p₂.left := injective_enhancedGLEmbed k V <| by
        calc enhancedGLEmbed k V p₁.left
            = enhancedGLEmbed k V p₁.left * gmEmbed k V p₁.right *
                (gmEmbed k V p₁.right)⁻¹ := by simp
          _ = enhancedGLEmbed k V p₂.left * gmEmbed k V p₂.right *
                (gmEmbed k V p₂.right)⁻¹ := by rw [hcoe, hr]
          _ = enhancedGLEmbed k V p₂.left := by simp
      exact SemidirectProduct.ext hl hr,
     fun ψ ↦ let ⟨x, c, hxc⟩ := (mem_parabolicSubgroup_iff k V).mp ψ.2
       ⟨⟨x, c⟩, Subtype.ext hxc.symm⟩⟩

@[simp, grind =] lemma coe_parabolicSubgroupMulEquiv_apply
    (p : EnhancedGroup (naturalGLRep k V) ⋊[gmMulAut k V] kˣ) :
    (parabolicSubgroupMulEquiv k V p : LinearMap.GeneralLinearGroup k (EnhancedSpace k V)) =
      enhancedGLEmbed k V p.left * gmEmbed k V p.right := rfl

/-- `parabolicSubgroup k V` equals the stabilizer of `range (ofVec k V)` in `GL(V ⊕ kη)`. -/
theorem parabolicSubgroup_eq_submoduleStabilizer :
    parabolicSubgroup k V =
      LinearMap.GeneralLinearGroup.submoduleStabilizer (LinearMap.range (ofVec k V)) := by
  ext ψ; rw [mem_parabolicSubgroup_iff,
    LinearMap.GeneralLinearGroup.mem_submoduleStabilizer_iff_mapsTo_and_inv_mapsTo]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, c, rfl⟩
    exact ⟨by rintro _ ⟨u, rfl⟩; exact ⟨(x.grp : V →ₗ[k] V) u, by ext <;> simp⟩,
      by rintro _ ⟨u, rfl⟩; exact ⟨(↑x.grp⁻¹ : V →ₗ[k] V) u, by ext <;> simp⟩⟩
  · rintro ⟨hmaps, hinv_maps⟩
    have hmc : ∀ u, ((ψ : EnhancedSpace k V →ₗ[k] EnhancedSpace k V) (ofVec k V u)).etaCoeff = 0 :=
      fun u ↦ let ⟨_, hw⟩ := hmaps (ofVec k V u) ⟨u, rfl⟩
        by simpa using (congrArg EnhancedSpace.etaCoeff hw).symm
    have hic : ∀ u,
        ((↑ψ⁻¹ : EnhancedSpace k V →ₗ[k] EnhancedSpace k V) (ofVec k V u)).etaCoeff = 0 :=
      fun u ↦ let ⟨_, hw⟩ := hinv_maps (ofVec k V u) ⟨u, rfl⟩
        by simpa using (congrArg EnhancedSpace.etaCoeff hw).symm
    let gEnd := (vecLinear k V).comp ((ψ : EnhancedSpace k V →ₗ[k] EnhancedSpace k V).comp
      (ofVec k V))
    let gInv := (vecLinear k V).comp ((↑ψ⁻¹ : EnhancedSpace k V →ₗ[k] EnhancedSpace k V).comp
      (ofVec k V))
    have hψ_u : ∀ u, (ψ : EnhancedSpace k V →ₗ[k] EnhancedSpace k V) (ofVec k V u) =
        ofVec k V (gEnd u) := fun u ↦ by ext <;> [rfl; exact hmc u]
    have hψi_u : ∀ u, (↑ψ⁻¹ : EnhancedSpace k V →ₗ[k] EnhancedSpace k V) (ofVec k V u) =
        ofVec k V (gInv u) := fun u ↦ by ext <;> [rfl; exact hic u]
    let g : LinearMap.GeneralLinearGroup k V :=
      { val := gEnd, inv := gInv
        val_inv := LinearMap.ext fun u ↦ by
          have h : (ψ : EnhancedSpace k V →ₗ[k] EnhancedSpace k V)
              ((↑ψ⁻¹ : EnhancedSpace k V →ₗ[k] EnhancedSpace k V) (ofVec k V u)) =
              ofVec k V u := LinearMap.congr_fun ψ.val_inv (ofVec k V u)
          rw [hψi_u, hψ_u] at h; exact congrArg EnhancedSpace.vec h
        inv_val := LinearMap.ext fun u ↦ by
          have h : (↑ψ⁻¹ : EnhancedSpace k V →ₗ[k] EnhancedSpace k V)
              ((ψ : EnhancedSpace k V →ₗ[k] EnhancedSpace k V) (ofVec k V u)) =
              ofVec k V u := LinearMap.congr_fun ψ.inv_val (ofVec k V u)
          rw [hψ_u, hψi_u] at h; exact congrArg EnhancedSpace.vec h }
    let cVal := ((ψ : EnhancedSpace k V →ₗ[k] EnhancedSpace k V) (eta k V)).etaCoeff
    let cInv := ((↑ψ⁻¹ : EnhancedSpace k V →ₗ[k] EnhancedSpace k V) (eta k V)).etaCoeff
    have hη_mul : ∀ (τ : LinearMap.GeneralLinearGroup k (EnhancedSpace k V)),
        (∀ u, ((τ : EnhancedSpace k V →ₗ[k] EnhancedSpace k V) (ofVec k V u)).etaCoeff = 0) →
        ∀ y, ((τ : EnhancedSpace k V →ₗ[k] EnhancedSpace k V) y).etaCoeff =
          y.etaCoeff * ((τ : EnhancedSpace k V →ₗ[k] EnhancedSpace k V) (eta k V)).etaCoeff := by
      intro τ hτ y
      conv_lhs => rw [eq_ofVec_add_smul_eta k V y, map_add, map_smul,
        EnhancedSpace.add_etaCoeff, hτ y.vec, zero_add, EnhancedSpace.smul_etaCoeff, smul_eq_mul]
    have hc_vi : cVal * cInv = 1 := by
      have h1 : ((ψ : EnhancedSpace k V →ₗ[k] EnhancedSpace k V)
          ((↑ψ⁻¹ : EnhancedSpace k V →ₗ[k] EnhancedSpace k V) (eta k V))).etaCoeff = 1 :=
        congrArg EnhancedSpace.etaCoeff (LinearMap.congr_fun ψ.val_inv (eta k V))
      rw [hη_mul ψ hmc] at h1; simpa [cVal, cInv, mul_comm] using h1
    let c : kˣ := ⟨cVal, cInv, hc_vi, mul_comm cVal cInv ▸ hc_vi⟩
    let v : V := ((ψ : EnhancedSpace k V →ₗ[k] EnhancedSpace k V) (eta k V)).vec
    refine ⟨⟨g, ((c⁻¹ : kˣ) : k) • v⟩, c, ?_⟩
    ext y
    · conv_lhs => rw [eq_ofVec_add_smul_eta k V y, map_add, map_smul, EnhancedSpace.add_vec,
        hψ_u y.vec]
      simp only [Units.val_mul, mul_apply_eq_comp, enhancedGLEmbed_apply_vec, gmEmbed_apply_vec,
        gmEmbed_apply_etaCoeff, ofVec_vec, EnhancedSpace.smul_vec, g, gEnd, v, smul_smul]
      congr 2
      calc y.etaCoeff
          = y.etaCoeff * ((c : k) * ((c⁻¹ : kˣ) : k)) := by rw [c.mul_inv, mul_one]
        _ = (c : k) * y.etaCoeff * ((c⁻¹ : kˣ) : k) := by ring
    · simp only [Units.val_mul, mul_apply_eq_comp, enhancedGLEmbed_apply_etaCoeff,
        gmEmbed_apply_etaCoeff, c, cVal]
      rw [hη_mul ψ hmc y, mul_comm]

/-- Generation of `parabolicSubgroup k V` by `leviSubgroup k V` and `expGL k V`. -/
theorem leviSubgroup_sup_closure_expGL_eq_parabolicSubgroup :
    leviSubgroup k V ⊔ Subgroup.closure (Set.range (expGL k V)) = parabolicSubgroup k V := by
  refine le_antisymm (sup_le ?_ ?_) fun ψ hψ ↦ ?_
  · rw [leviSubgroup_def, parabolicSubgroup_def]; refine sup_le ?_ le_sup_right
    rintro _ ⟨g, rfl⟩
    exact Subgroup.mem_sup_left ⟨inlHom (naturalGLRep k V) g, enhancedGLEmbed_inlHom k V g⟩
  · rw [Subgroup.closure_le]; rintro _ ⟨v, rfl⟩
    exact Subgroup.mem_sup_left ⟨expVec (naturalGLRep k V) (Multiplicative.ofAdd v), rfl⟩
  · obtain ⟨x, c, rfl⟩ := (mem_parabolicSubgroup_iff k V).mp hψ
    have hdec : enhancedGLEmbed k V x = expGL k V x.vec * glEmbed k V x.grp := by
      conv_lhs => rw [eq_expVec_mul_inlHom x]
      rw [map_mul, expGL_def, enhancedGLEmbed_inlHom]
    rw [hdec, mul_assoc]
    exact Subgroup.mul_mem _
      (Subgroup.mem_sup_right (Subgroup.subset_closure ⟨x.vec, rfl⟩))
      (Subgroup.mem_sup_left ((mem_leviSubgroup_iff k V).mpr ⟨x.grp, c, rfl⟩))
end Embeddings

end Papers.arxiv_2111_08281
