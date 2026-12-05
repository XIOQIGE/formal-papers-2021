module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pravin Bhandari, Miguel Córdoba, Jamie
   Henderson, Scott Warrander, "On the extraordinary construction of cycle sets by Wolfgang
   Rump", arXiv:2106.05149 (v1), https://arxiv.org/abs/2106.05149. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.YangBaxter.Dual
public import PaperLib.Algebra.YangBaxter.LinearCycleSet

/-!
# Cycle Groups, Retractions, and Linearity

Formalization of Section 3.3 ("Cycle Groups, Retractions and Linearity") of Bhandari, Córdoba
Esteve, Henderson, and Warrander, *On the extraordinary construction of cycle sets by Wolfgang
Rump* (`arXiv:2106.05149v1`, `main.tex`, lines 736–996), plus
the retractability and multipermutational-level predicates used in Section 5, on canonical
`Mathlib` and `PaperLib` carriers (`Finsupp`, `YangBaxter.CycleSet`,
`YangBaxter.LinearCycleSet`). Proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_05149.closure_range_leftPerm_eq_permGroup`,
  `Papers.arxiv_2106_05149.not_forall_closure_range_leftPerm_eq_closure_range_rightPerm`:
  permutation group comparisons and finite `Fin 4` separation witness.
- `Papers.arxiv_2106_05149.CycleGroup`, `Papers.arxiv_2106_05149.CycleGroup.toCycleSet`,
  `Papers.arxiv_2106_05149.instCycleGroupPermGroup`,
  `Papers.arxiv_2106_05149.CycleGroup.finsuppNat`, `Papers.arxiv_2106_05149.natExtCycleSet`,
  `Papers.arxiv_2106_05149.CycleGroupIntExtension`,
  `Papers.arxiv_2106_05149.cycleGroup_nonempty_intExtension_iff_isNondegenerate`: cycle groups and
  their `ℕ` and `ℤ` extensions.
- `Papers.arxiv_2106_05149.linearExtPerm`, `Papers.arxiv_2106_05149.linearExtLinearCycleSet`,
  `Papers.arxiv_2106_05149.linearExtEmb`,
  `Papers.arxiv_2106_05149.linearCycleSet_basic_identities`,
  `Papers.arxiv_2106_05149.linearCycleSet_isNondegenerate_and_sigma_surjective`: linear extension
  $\mathbb{Z}^{(X)}$ and linear cycle set properties.
- `Papers.arxiv_2106_05149.SigmaImage`, `Papers.arxiv_2106_05149.IterRet`,
  `Papers.arxiv_2106_05149.IsFullyRetractable`, `Papers.arxiv_2106_05149.IsIrretractable`,
  `Papers.arxiv_2106_05149.IsRetractable`,
  `Papers.arxiv_2106_05149.IsMultipermutationalOfLevel`,
  `Papers.arxiv_2106_05149.LinearRetraction`, `Papers.arxiv_2106_05149.rhoHom`,
  `Papers.arxiv_2106_05149.injective_rhoHom_iff_isIrretractable`: retractions, multipermutational
  level, and the linear retraction $A(X)$.

## Source correspondence (`main.tex`, lines 736–996)

- Remark (lines 740–742): `closure_range_leftPerm_eq_permGroup`, `ybeRight_swap_comp_toQYBE`,
  `closure_range_sigma_inv_eq_permGroup`,
  `not_forall_closure_range_leftPerm_eq_closure_range_rightPerm`.
- Def 3.3.1–Lem 3.3.2 (lines 760–788): `CycleGroup`, `CycleGroup.toCycleSet`,
  `instCycleGroupPermGroup`, `toCycleSet_permGroup_eq`.
- Prop 3.3.3 & line 816 (lines 792–816): `CycleGroup.finsuppNat`, `natExtCycleSet`,
  `natExtEmb`, `natExtPermGroupMulEquiv`.
- Thm 3.3.4 (lines 818–860): `CycleGroupIntExtension`, `CycleGroupIntExtension.isNondegenerate`,
  `CycleGroup.intExtensionOfNondegenerate`,
  `cycleGroup_nonempty_intExtension_iff_isNondegenerate`,
  `permGroup_intExtension_sub_single_apply`.
- Def 3.3.5–Prop 3.3.8 (lines 864–934): `linearExtLinearCycleSet`, `linearExtEmb`,
  `linearCycleSet_basic_identities`, `linearCycleSet_isNondegenerate_and_sigma_surjective`.
- Lem 3.3.9–Def 3.3.13 (lines 939–994): `SigmaImage`, `retEquivSigmaImage`, `IterRet`,
  `IsFullyRetractable`, `IsIrretractable`, `IsRetractable`, `IsMultipermutationalOfLevel`,
  `isNondegenerate_iff_isNondegenerateCycleSetMul_sigmaImage`,
  `finite_cycleSet_isNondegenerate`, `retEquivQuotientSigmaKer`, `LinearRetraction`, `rhoHom`,
  `injective_rhoHom_iff_sigma_injective`, `injective_rhoHom_iff_isIrretractable`.

## Formalization notes

- Remark (lines 741–742) states that for any involutive solution $r(x,y) = (\lambda_x(y),
  \tau_y(x))$ of the braid YBE, $\langle \lambda_x \rangle = \langle \tau_x \rangle$ (this holds
  after twisting a QYBE solution by `Prod.swap`, since $\tau_x = \sigma_x^{-1}$ generates the same
  subgroup as $\sigma_x$, `closure_range_sigma_inv_eq_permGroup`, whereas in general
  $\tau_x(y) = \lambda_{\lambda_y(x)}^{-1}(y)$ need not preserve the subgroup $\langle \lambda_x
  \rangle$). On `Fin 4`, `not_forall_closure_range_leftPerm_eq_closure_range_rightPerm` exhibits
  an involutive non-degenerate YBE solution where $\langle \lambda_x \rangle \ne
  \langle \tau_x \rangle$.
-/

public section

namespace Papers.arxiv_2106_05149

universe u
open YangBaxter

/-! ### Permutation Group of a Cycle Set and YBE Solutions -/

/-- For an involutive non-degenerate YBE solution `r` on `X`, `⟨r.leftPerm⟩` equals the
cycle-set permutation group of `r.toNondegenerateCycleSet`. -/
theorem closure_range_leftPerm_eq_permGroup {X : Type*}
    (r : InvolutiveNondegenerateYBESolution X) :
    Subgroup.closure (Set.range r.leftPerm) =
      @CycleSet.permGroup X r.toNondegenerateCycleSet.toCycleSet := by
  rw [@CycleSet.permGroup_def X r.toNondegenerateCycleSet.toCycleSet]
  have hle : ∀ x, r.toNondegenerateCycleSet.sigma x = (r.leftPerm x)⁻¹ := fun x ↦ by
    ext y; simp [InvolutiveNondegenerateYBESolution.toNondegenerateCycleSet_sigma,
      InvolutiveNondegenerateYBESolution.sigmaPerm_def]
  apply le_antisymm <;> (rw [Subgroup.closure_le]; rintro _ ⟨x, rfl⟩)
  · have hm : (r.leftPerm x)⁻¹ ∈
        Subgroup.closure (Set.range r.toNondegenerateCycleSet.sigma) :=
      hle x ▸ Subgroup.subset_closure ⟨x, rfl⟩
    simpa using Subgroup.inv_mem _ hm
  · exact hle x ▸ Subgroup.inv_mem _ (Subgroup.subset_closure ⟨x, rfl⟩)

/-- Under `Prod.swap ∘ CycleSet.toQYBE X`, `ybeRight` at `x` is `(CycleSet.sigma x).symm`. -/
theorem ybeRight_swap_comp_toQYBE {X : Type*} [CycleSet X] (x y : X) :
    ybeRight (Prod.swap ∘ CycleSet.toQYBE X) x y = (CycleSet.sigma x).symm y := by
  rw [ybeRight_apply, Function.comp_apply, CycleSet.toQYBE_apply]; rfl

/-- The subgroup generated by `(CycleSet.sigma x)⁻¹` equals `CycleSet.permGroup X`. -/
theorem closure_range_sigma_inv_eq_permGroup (X : Type*) [CycleSet X] :
    Subgroup.closure (Set.range fun x : X ↦ (CycleSet.sigma x)⁻¹) = CycleSet.permGroup X := by
  rw [CycleSet.permGroup_def]; apply le_antisymm <;> (rw [Subgroup.closure_le]; rintro _ ⟨x, rfl⟩)
  · exact Subgroup.inv_mem _ (Subgroup.subset_closure ⟨x, rfl⟩)
  · exact (inv_inv (CycleSet.sigma x)) ▸ Subgroup.inv_mem _
      (Subgroup.subset_closure (k := Set.range fun y : X ↦ (CycleSet.sigma y)⁻¹) ⟨x, rfl⟩)

private def fin4Fun : Fin 4 → Fin 4 → Fin 4
  | 0 => ![0, 1, 3, 2] | 1 => ![2, 3, 1, 0] | 2 => ![1, 0, 2, 3] | 3 => ![3, 2, 0, 1]
private def fin4Inv : Fin 4 → Fin 4 → Fin 4
  | 0 => ![0, 1, 3, 2] | 1 => ![3, 2, 0, 1] | 2 => ![1, 0, 2, 3] | 3 => ![2, 3, 1, 0]
private def fin4CounterCS : NondegenerateCycleSet (Fin 4) where
  sigma x := ⟨fin4Fun x, fin4Inv x, fun y ↦ by revert x y; decide, fun y ↦ by revert x y; decide⟩
  cycle_eq := by decide
  bijective_sqMap := Function.bijective_iff_has_inverse.mpr
    ⟨![0, 3, 2, 1], fun x ↦ by revert x; decide, fun x ↦ by revert x; decide⟩

/-- Finite counterexample on `Fin 4` showing that for an involutive non-degenerate YBE solution
`r`, `⟨r.leftPerm⟩` and `⟨r.rightPerm⟩` need not coincide (unlike `Prod.swap ∘ QYBE`). -/
theorem not_forall_closure_range_leftPerm_eq_closure_range_rightPerm :
    ¬ ∀ r : InvolutiveNondegenerateYBESolution (Fin 4),
        Subgroup.closure (Set.range r.leftPerm) = Subgroup.closure (Set.range r.rightPerm) := by
  intro hall; let r := fin4CounterCS.toInvolutiveNondegenerateYBESolution
  let P : Subgroup (Equiv.Perm (Fin 4)) :=
    { carrier := {g | ∀ u v : Fin 4, u.val / 2 = v.val / 2 ↔ (g u).val / 2 = (g v).val / 2}
      one_mem' := fun _ _ ↦ Iff.rfl, mul_mem' := fun h₁ h₂ u v ↦ (h₂ u v).trans (h₁ _ _)
      inv_mem' := fun {g} hg u v ↦ by simpa using (hg (g⁻¹ u) (g⁻¹ v)).symm }
  have hle : Subgroup.closure (Set.range r.leftPerm) ≤ P := by
    rw [Subgroup.closure_le]; rintro _ ⟨x, rfl⟩ u v
    change u.val / 2 = v.val / 2 ↔ (fin4Inv x u).val / 2 = (fin4Inv x v).val / 2
    revert x u v; decide
  have h01 := (hle (hall r ▸ Subgroup.subset_closure (k := Set.range r.rightPerm) ⟨0, rfl⟩)) 0 1
  change (0 : Fin 4).val / 2 = (1 : Fin 4).val / 2 ↔
    (fin4Fun (fin4Inv 0 0) 0).val / 2 = (fin4Fun (fin4Inv 1 0) 1).val / 2 at h01
  revert h01; decide

/-! ### Cycle Groups and Associated Cycle Sets -/

/-- A **cycle group** `(G, X)` consists of a group `G` acting on `X` with `cadd : G → X → G`
satisfying `cadd (π * ρ) x = cadd π (ρ • x) * ρ` and `cadd (cadd π x) y = cadd (cadd π y) x`. -/
class CycleGroup (G X : Type*) [Group G] [MulAction G X] where
  /-- The cycle-group addition map `G → X → G`. -/
  cadd : G → X → G
  /-- Right-equivariance law `cadd (π * ρ) x = cadd π (ρ • x) * ρ`. -/
  mul_cadd : ∀ (π ρ : G) (x : X), cadd (π * ρ) x = cadd π (ρ • x) * ρ
  /-- Right commutativity `cadd (cadd π x) y = cadd (cadd π y) x`. -/
  cadd_comm : ∀ (π : G) (x y : X), cadd (cadd π x) y = cadd (cadd π y) x

namespace CycleGroup
/-- In any cycle group `(G, X)`, `cadd π x = cadd 1 (π • x) * π`. -/
theorem cadd_eq_cadd_one_mul {G X : Type*} [Group G] [MulAction G X] [CycleGroup G X]
    (π : G) (x : X) : cadd π x = cadd (1 : G) (π • x) * π := by simpa using mul_cadd (1 : G) π x
/-- Every cycle group `(G, X)` induces a cycle set on `X` via `x · y := (cadd 1 x) • y`. -/
@[instance_reducible]
def toCycleSet (G X : Type*) [Group G] [MulAction G X] [CycleGroup G X] : CycleSet X where
  sigma x := MulAction.toPerm (cadd (1 : G) x)
  cycle_eq x y z := by
    simp only [MulAction.toPerm_apply, ← mul_smul, ← mul_cadd, one_mul, cadd_comm]
theorem toCycleSet_sigma_apply {G X : Type*} [Group G] [MulAction G X] [CycleGroup G X]
    (x y : X) : @CycleSet.sigma X (toCycleSet G X) x y = (cadd (1 : G) x) • y := by rfl
theorem toCycleSet_sigma_symm_apply {G X : Type*} [Group G] [MulAction G X] [CycleGroup G X]
    (x y : X) : (@CycleSet.sigma X (toCycleSet G X) x).symm y = (cadd (1 : G) x)⁻¹ • y := by rfl
end CycleGroup

/-- Canonical cycle-group addition on `(CycleSet.permGroup X, X)`. -/
def permGroupCadd {X : Type*} [CycleSet X] (π : CycleSet.permGroup X) (x : X) :
    CycleSet.permGroup X := ⟨CycleSet.sigma (π • x), CycleSet.sigma_mem_permGroup (π • x)⟩ * π
theorem permGroupCadd_def {X : Type*} [CycleSet X] (π : CycleSet.permGroup X) (x : X) :
    permGroupCadd π x = ⟨CycleSet.sigma (π • x), CycleSet.sigma_mem_permGroup (π • x)⟩ * π := by
  rfl
@[simp] theorem permGroupCadd_apply {X : Type*} [CycleSet X] (π : CycleSet.permGroup X)
    (x y : X) : ((permGroupCadd π x : CycleSet.permGroup X) : Equiv.Perm X) y =
      CycleSet.sigma (π • x) (π • y) := by rfl

/-- Every cycle set `X` naturally defines a cycle group `(CycleSet.permGroup X, X)`. -/
instance instCycleGroupPermGroup (X : Type*) [CycleSet X] :
    CycleGroup (CycleSet.permGroup X) X where
  cadd := permGroupCadd
  mul_cadd π ρ x := by
    ext y; change CycleSet.sigma ((π * ρ) • x) ((π * ρ) • y) = _; rw [mul_smul, mul_smul]; rfl
  cadd_comm π x y := by ext z; exact CycleSet.cycle_eq (π • x) (π • y) (π • z)

@[simp] theorem permGroup_cadd_apply {X : Type*} [CycleSet X] (π : CycleSet.permGroup X)
    (x y : X) : ((CycleGroup.cadd π x : CycleSet.permGroup X) : Equiv.Perm X) y =
      CycleSet.sigma (π • x) (π • y) := by rfl
/-- Passing from `X` to `(CycleSet.permGroup X, X)` and back recovers the cycle set on `X`. -/
@[simp] theorem toCycleSet_permGroup_eq (X : Type*) [cs : CycleSet X] :
    CycleGroup.toCycleSet (CycleSet.permGroup X) X = cs := by cases cs; congr

/-! ### Group Action on `X →₀ M` and Natural Extension to `X →₀ ℕ` -/

section FinsuppAction
variable {G X : Type*} [Group G] [MulAction G X]
/-- Coordinatewise action of `g : G` on `X →₀ M` via `Finsupp.domCongr (MulAction.toPerm g)`. -/
def finsuppAct {M : Type*} [AddCommMonoid M] (g : G) (f : X →₀ M) : X →₀ M :=
  Finsupp.domCongr (MulAction.toPerm g) f
theorem finsuppAct_def {M : Type*} [AddCommMonoid M] (g : G) :
    (finsuppAct g : (X →₀ M) → X →₀ M) = Finsupp.domCongr (MulAction.toPerm g) := by rfl
theorem finsuppAct_eq_mapDomain {M : Type*} [AddCommMonoid M] (g : G) (f : X →₀ M) :
    finsuppAct g f = Finsupp.mapDomain (g • ·) f := by
  rw [finsuppAct_def]; simp [Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain]
@[simp] theorem finsuppAct_zero {M : Type*} [AddCommMonoid M] (g : G) :
    finsuppAct g (0 : X →₀ M) = 0 := map_zero (Finsupp.domCongr (MulAction.toPerm g))
@[simp] theorem finsuppAct_add {M : Type*} [AddCommMonoid M] (g : G) (a b : X →₀ M) :
    finsuppAct g (a + b) = finsuppAct g a + finsuppAct g b :=
  map_add (Finsupp.domCongr (MulAction.toPerm g)) a b
@[simp] theorem finsuppAct_neg {M : Type*} [AddCommGroup M] (g : G) (a : X →₀ M) :
    finsuppAct g (-a) = -finsuppAct g a := map_neg (Finsupp.domCongr (MulAction.toPerm g)) a
@[simp] theorem finsuppAct_sub {M : Type*} [AddCommGroup M] (g : G) (a b : X →₀ M) :
    finsuppAct g (a - b) = finsuppAct g a - finsuppAct g b :=
  map_sub (Finsupp.domCongr (MulAction.toPerm g)) a b
@[simp] theorem finsuppAct_single {M : Type*} [AddCommMonoid M] (g : G) (x : X) (m : M) :
    finsuppAct g (Finsupp.single x m) = Finsupp.single (g • x) m := by simp [finsuppAct_def]
@[simp] theorem finsuppAct_one {M : Type*} [AddCommMonoid M] (f : X →₀ M) :
    finsuppAct (1 : G) f = f := by
  have h1 : (MulAction.toPerm (1 : G) : Equiv.Perm X) = Equiv.refl X := by ext x; simp
  rw [finsuppAct_def, h1, Finsupp.domCongr_refl, AddEquiv.refl_apply]
theorem finsuppAct_mul {M : Type*} [AddCommMonoid M] (g₁ g₂ : G) (f : X →₀ M) :
    finsuppAct (g₁ * g₂) f = finsuppAct g₁ (finsuppAct g₂ f) := by
  have hm : (MulAction.toPerm (g₁ * g₂) : Equiv.Perm X) =
      (MulAction.toPerm g₂).trans (MulAction.toPerm g₁) := by ext x; exact mul_smul g₁ g₂ x
  rw [finsuppAct_def, finsuppAct_def, finsuppAct_def, hm, ← Finsupp.domCongr_trans,
    AddEquiv.trans_apply]
end FinsuppAction

/-- Explicit `MulAction` structure on `X →₀ M` induced by `finsuppAct`. -/
@[instance_reducible]
def finsuppMulAction (G X M : Type*) [Group G] [MulAction G X] [AddCommMonoid M] :
    MulAction G (X →₀ M) where
  smul := finsuppAct; one_smul := finsuppAct_one; mul_smul := finsuppAct_mul
@[simp] theorem finsuppMulAction_smul {G X M : Type*} [Group G] [MulAction G X] [AddCommMonoid M]
    (g : G) (f : X →₀ M) : @SMul.smul G (X →₀ M) (finsuppMulAction G X M).toSMul g f =
      finsuppAct g f := by rfl

private def caddEndOp {G X : Type*} [Group G] [MulAction G X] [CycleGroup G X] (x : X) :
    (Function.End G)ᵐᵒᵖ := MulOpposite.op (fun π ↦ CycleGroup.cadd π x)
private def caddEndSubmonoid (G X : Type*) [Group G] [MulAction G X] [CycleGroup G X] :
    Submonoid (Function.End G)ᵐᵒᵖ := Submonoid.closure (Set.range (caddEndOp (G := G) (X := X)))
private instance instCommMonoidCaddEnd (G X : Type*) [Group G] [MulAction G X] [CycleGroup G X] :
    CommMonoid (caddEndSubmonoid G X) where
  toMonoid := inferInstance
  mul_comm a b := Subtype.ext <| Submonoid.closure_induction₂ (motive := fun x y _ _ ↦ Commute x y)
    (fun _ _ hx hy ↦ by
      rcases hx with ⟨x, rfl⟩; rcases hy with ⟨y, rfl⟩
      exact MulOpposite.unop_injective (funext fun π ↦ CycleGroup.cadd_comm π x y))
    (fun x _ ↦ Commute.one_left x) (fun x _ ↦ Commute.one_right x)
    (fun _ _ _ _ _ _ h₁ h₂ ↦ h₁.mul_left h₂) (fun _ _ _ _ _ _ h₁ h₂ ↦ h₁.mul_right h₂) a.2 b.2
private noncomputable def caddNatHom (G X : Type*) [Group G] [MulAction G X] [CycleGroup G X] :
    (X →₀ ℕ) →+ Additive (caddEndSubmonoid G X) :=
  Finsupp.liftAddHom fun x : X ↦
    { toFun := fun n : ℕ ↦ Additive.ofMul
        ((⟨caddEndOp x, Submonoid.subset_closure ⟨x, rfl⟩⟩ :
          Submonoid.closure (Set.range (caddEndOp (G := G) (X := X)))) ^ n)
      map_zero' := by rfl, map_add' := fun m n ↦ by rw [pow_add]; rfl }

/-- Extension of `CycleGroup.cadd` from `X` to the free commutative monoid `X →₀ ℕ`. -/
noncomputable def caddNat (G : Type*) {X : Type*} [Group G] [MulAction G X] [CycleGroup G X]
    (π : G) (a : X →₀ ℕ) : G := ((Additive.toMul (caddNatHom G X a)).1).unop π
@[simp] theorem caddNat_zero (G : Type*) {X : Type*} [Group G] [MulAction G X] [CycleGroup G X]
    (π : G) : caddNat G (X := X) π 0 = π := by simp [caddNat]; rfl
@[simp] theorem caddNat_add (G : Type*) {X : Type*} [Group G] [MulAction G X] [CycleGroup G X]
    (π : G) (a b : X →₀ ℕ) : caddNat G π (a + b) = caddNat G (caddNat G π a) b := by
  simp only [caddNat, map_add, toMul_add, Submonoid.coe_mul, MulOpposite.unop_mul]; rfl
@[simp] theorem caddNat_single_one (G : Type*) {X : Type*} [Group G] [MulAction G X]
    [CycleGroup G X] (π : G) (x : X) :
    caddNat G π (Finsupp.single x 1) = CycleGroup.cadd π x := by
  change ((Additive.toMul (caddNatHom G X (Finsupp.single x 1))).1).unop π = _
  dsimp only [caddNatHom]; erw [Finsupp.liftAddHom_apply_single]
  change (((⟨caddEndOp x, Submonoid.subset_closure ⟨x, rfl⟩⟩ :
    caddEndSubmonoid G X) ^ (1 : ℕ)).1).unop π = _; rw [pow_one]; rfl
theorem caddNat_comm (G : Type*) {X : Type*} [Group G] [MulAction G X] [CycleGroup G X]
    (π : G) (a b : X →₀ ℕ) : caddNat G (caddNat G π a) b = caddNat G (caddNat G π b) a := by
  rw [← caddNat_add, add_comm, caddNat_add]
theorem mul_caddNat (G : Type*) {X : Type*} [Group G] [MulAction G X] [CycleGroup G X]
    (π ρ : G) (a : X →₀ ℕ) : caddNat G (π * ρ) a = caddNat G π (finsuppAct ρ a) * ρ := by
  revert π; refine Finsupp.induction_linear a (fun π ↦ by simp)
    (fun u v hu hv π ↦ by rw [caddNat_add, hu, hv, finsuppAct_add, caddNat_add]) fun x n ↦ ?_
  induction n with
  | zero => intro π; simp
  | succ n ih =>
    intro π; rw [Finsupp.single_add, caddNat_add, ih, caddNat_single_one, CycleGroup.mul_cadd,
      ← caddNat_single_one, ← caddNat_add, ← finsuppAct_single, ← finsuppAct_add,
      ← Finsupp.single_add]

/-- Every cycle group `(G, X)` naturally extends to a cycle group `(G, X →₀ ℕ)`. -/
@[instance_reducible]
noncomputable def CycleGroup.finsuppNat (G X : Type*) [Group G] [MulAction G X] [CycleGroup G X] :
    @CycleGroup G (X →₀ ℕ) _ (finsuppMulAction G X ℕ) :=
  let _ : MulAction G (X →₀ ℕ) := finsuppMulAction G X ℕ
  { cadd := caddNat G, mul_cadd := mul_caddNat G, cadd_comm := caddNat_comm G }
/-- Cycle set structure on the free commutative monoid `X →₀ ℕ` extending any cycle set `X`. -/
@[instance_reducible]
noncomputable def natExtCycleSet (X : Type*) [CycleSet X] : CycleSet (X →₀ ℕ) :=
  let _ : MulAction (CycleSet.permGroup X) (X →₀ ℕ) := finsuppMulAction (CycleSet.permGroup X) X ℕ
  let _ : CycleGroup (CycleSet.permGroup X) (X →₀ ℕ) :=
    CycleGroup.finsuppNat (CycleSet.permGroup X) X
  CycleGroup.toCycleSet (CycleSet.permGroup X) (X →₀ ℕ)
@[simp] theorem natExtCycleSet_sigma_apply {X : Type*} [CycleSet X] (a b : X →₀ ℕ) :
    @CycleSet.sigma (X →₀ ℕ) (natExtCycleSet X) a b =
      finsuppAct (caddNat (CycleSet.permGroup X) 1 a) b := by rfl

/-- Canonical injective cycle-set homomorphism `X → (X →₀ ℕ)` sending `x ↦ Finsupp.single x 1`. -/
noncomputable def natExtEmb (X : Type*) [CycleSet X] :
    @CycleSetHom X (X →₀ ℕ) _ (natExtCycleSet X) :=
  let _ : CycleSet (X →₀ ℕ) := natExtCycleSet X
  ⟨fun x ↦ Finsupp.single x 1, fun x y ↦ by
    change Finsupp.single (CycleSet.sigma x y) 1 =
      finsuppAct (caddNat (CycleSet.permGroup X) 1 (Finsupp.single x 1)) (Finsupp.single y 1)
    rw [caddNat_single_one, finsuppAct_single]; rfl⟩
@[simp] theorem natExtEmb_apply {X : Type*} [CycleSet X] (x : X) :
    natExtEmb X x = Finsupp.single x 1 := by rfl
theorem injective_natExtEmb (X : Type*) [CycleSet X] : Function.Injective (natExtEmb X) :=
  fun _ _ h ↦ (Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)).mp h

/-- Extending a cycle set `X` to `X →₀ ℕ` preserves the permutation group
(`G(X) ≃* G(X →₀ ℕ)`). -/
noncomputable def natExtPermGroupMulEquiv (X : Type*) [CycleSet X] :
    CycleSet.permGroup X ≃* @CycleSet.permGroup (X →₀ ℕ) (natExtCycleSet X) := by
  let _ : CycleSet (X →₀ ℕ) := natExtCycleSet X
  let Ψ : Equiv.Perm X →* Equiv.Perm (X →₀ ℕ) :=
    { toFun := fun g ↦ (Finsupp.domCongr g).toEquiv
      map_one' := Equiv.ext fun f ↦
        by change Finsupp.domCongr (Equiv.refl X) f = f; rw [Finsupp.domCongr_refl]; rfl
      map_mul' := fun g₁ g₂ ↦ Equiv.ext fun f ↦
        by change Finsupp.domCongr (g₂.trans g₁) f = _; rw [← Finsupp.domCongr_trans]; rfl }
  have hinj : Function.Injective Ψ := fun g₁ g₂ h ↦ Equiv.ext fun x ↦ by
    have hx := Equiv.congr_fun h (Finsupp.single x 1)
    simp only [Ψ, MonoidHom.coe_mk, OneHom.coe_mk, AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe,
      Finsupp.domCongr_apply, Finsupp.equivMapDomain_single] at hx
    exact (Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)).mp hx
  have hmap : (CycleSet.permGroup X).map Ψ = @CycleSet.permGroup (X →₀ ℕ) (natExtCycleSet X) := by
    rw [CycleSet.permGroup_def, MonoidHom.map_closure,
      @CycleSet.permGroup_def (X →₀ ℕ) (natExtCycleSet X)]
    apply le_antisymm <;> rw [Subgroup.closure_le]
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      have hsig : Ψ (CycleSet.sigma x) =
          @CycleSet.sigma (X →₀ ℕ) (natExtCycleSet X) (Finsupp.single x 1) := Equiv.ext fun f ↦ by
        change Finsupp.domCongr (CycleSet.sigma x) f =
          finsuppAct (caddNat (CycleSet.permGroup X) 1 (Finsupp.single x 1)) f
        rw [caddNat_single_one]; rfl
      exact hsig ▸ Subgroup.subset_closure ⟨Finsupp.single x 1, rfl⟩
    · rintro _ ⟨a, rfl⟩
      have ha : @CycleSet.sigma (X →₀ ℕ) (natExtCycleSet X) a =
          Ψ (caddNat (CycleSet.permGroup X) 1 a) := Equiv.ext fun _ ↦ rfl
      rw [ha, ← MonoidHom.map_closure]; exact ⟨_, (caddNat (CycleSet.permGroup X) 1 a).2, rfl⟩
  exact ((CycleSet.permGroup X).equivMapOfInjective Ψ hinj).trans (MulEquiv.subgroupCongr hmap)

/-! ### Extension to `X →₀ ℤ` and Non-Degeneracy -/

private lemma finsupp_int_induction {X : Type*} {P : (X →₀ ℤ) → Prop} (h0 : P 0)
    (hadd : ∀ a b, P a → P b → P (a + b)) (hpos : ∀ x, P (Finsupp.single x 1))
    (hneg : ∀ x, P (-Finsupp.single x 1)) (a : X →₀ ℤ) : P a := by
  refine Finsupp.induction_linear a h0 hadd fun x n ↦ ?_
  induction n using Int.induction_on with
  | zero => simpa using h0
  | succ k ih => rw [Finsupp.single_add]; exact hadd _ _ ih (hpos x)
  | pred k ih =>
    have hd : Finsupp.single x (-(k : ℤ) - 1) =
        Finsupp.single x (-(k : ℤ)) + (-Finsupp.single x 1) := by
      rw [← Finsupp.single_neg, ← Finsupp.single_add]; ring_nf
    rw [hd]; exact hadd _ _ ih (hneg x)

/-- An extension of a cycle group `(G, X)` to `X →₀ ℤ` with respect to `finsuppAct`. -/
structure CycleGroupIntExtension (G X : Type*) [Group G] [MulAction G X] [CycleGroup G X] where
  /-- Extended addition map `G → (X →₀ ℤ) → G`. -/
  caddInt : G → (X →₀ ℤ) → G
  /-- Right-equivariance `caddInt (π * ρ) a = caddInt π (finsuppAct ρ a) * ρ`. -/
  mul_caddInt : ∀ (π ρ : G) (a : X →₀ ℤ), caddInt (π * ρ) a = caddInt π (finsuppAct ρ a) * ρ
  /-- Right commutativity `caddInt (caddInt π a) b = caddInt (caddInt π b) a`. -/
  caddInt_comm : ∀ (π : G) (a b : X →₀ ℤ), caddInt (caddInt π a) b = caddInt (caddInt π b) a
  /-- Zero law `caddInt π 0 = π`. -/
  caddInt_zero : ∀ π : G, caddInt π 0 = π
  /-- Additivity law `caddInt π (a + b) = caddInt (caddInt π a) b`. -/
  caddInt_add : ∀ (π : G) (a b : X →₀ ℤ), caddInt π (a + b) = caddInt (caddInt π a) b
  /-- Compatibility with `CycleGroup.cadd` on basis elements `Finsupp.single x 1`. -/
  caddInt_single_one : ∀ (π : G) (x : X), caddInt π (Finsupp.single x 1) = CycleGroup.cadd π x

namespace CycleGroupIntExtension
variable {G X : Type*} [Group G] [MulAction G X] [CycleGroup G X]
/-- Reinterpret a `CycleGroupIntExtension G X` as a `CycleGroup G (X →₀ ℤ)`. -/
@[instance_reducible]
def toCycleGroup (E : CycleGroupIntExtension G X) :
    @CycleGroup G (X →₀ ℤ) _ (finsuppMulAction G X ℤ) :=
  let _ : MulAction G (X →₀ ℤ) := finsuppMulAction G X ℤ
  { cadd := E.caddInt, mul_cadd := E.mul_caddInt, cadd_comm := E.caddInt_comm }
@[simp] theorem caddInt_add_neg_cancel (E : CycleGroupIntExtension G X) (π : G) (a : X →₀ ℤ) :
    E.caddInt (E.caddInt π a) (-a) = π := by rw [← E.caddInt_add, add_neg_cancel, E.caddInt_zero]
@[simp] theorem caddInt_neg_add_cancel (E : CycleGroupIntExtension G X) (π : G) (a : X →₀ ℤ) :
    E.caddInt (E.caddInt π (-a)) a = π := by rw [← E.caddInt_add, neg_add_cancel, E.caddInt_zero]
/-- Uniqueness of `CycleGroupIntExtension G X`. -/
@[ext] theorem ext (E₁ E₂ : CycleGroupIntExtension G X) : E₁ = E₂ := by
  suffices h : ∀ a : X →₀ ℤ, ∀ π : G, E₁.caddInt π a = E₂.caddInt π a by
    cases E₁; cases E₂; congr; ext π a; exact h a π
  refine finsupp_int_induction (P := fun a ↦ ∀ π : G, E₁.caddInt π a = E₂.caddInt π a)
    (fun π ↦ by rw [E₁.caddInt_zero, E₂.caddInt_zero])
    (fun u v hu hv π ↦ by rw [E₁.caddInt_add, E₂.caddInt_add, hu, hv])
    (fun x π ↦ by rw [E₁.caddInt_single_one, E₂.caddInt_single_one]) fun x π ↦ ?_
  have h1 := (E₁.caddInt_neg_add_cancel π (Finsupp.single x 1)).trans
    (E₂.caddInt_neg_add_cancel π (Finsupp.single x 1)).symm
  rw [E₁.caddInt_single_one, E₂.caddInt_single_one] at h1
  simpa [← E₁.caddInt_single_one] using congrArg (fun g ↦ E₁.caddInt g (-Finsupp.single x 1)) h1
/-- If `(G, X)` admits an extension to `(G, X →₀ ℤ)`, then `X` is non-degenerate. -/
theorem isNondegenerate (E : CycleGroupIntExtension G X) :
    @CycleSet.IsNondegenerate X (CycleGroup.toCycleSet G X) := by
  let _ : CycleSet X := CycleGroup.toCycleSet G X
  refine ⟨Function.bijective_iff_has_inverse.mpr
    ⟨fun x ↦ (E.caddInt 1 (-Finsupp.single x 1)) • x, fun x ↦ ?_, fun x ↦ ?_⟩⟩
  · let g := E.caddInt 1 (Finsupp.single x 1)
    have hmul : E.caddInt 1 (-Finsupp.single (g • x) 1) * g = 1 := by
      have h := E.mul_caddInt 1 g (-Finsupp.single x 1)
      rw [one_mul, finsuppAct_neg, finsuppAct_single] at h
      exact h.symm.trans (E.caddInt_add_neg_cancel 1 (Finsupp.single x 1))
    dsimp only; rw [CycleSet.sqMap_apply, CycleGroup.toCycleSet_sigma_apply,
      ← E.caddInt_single_one 1 x, ← mul_smul, hmul, one_smul]
  · have hx : x = (E.caddInt 1 (-Finsupp.single x 1 + Finsupp.single x 1)) • x := by
      rw [neg_add_cancel, E.caddInt_zero, one_smul]
    rw [E.caddInt_add, ← one_mul (E.caddInt 1 (-Finsupp.single x 1)), E.mul_caddInt,
      finsuppAct_single, mul_smul, E.caddInt_single_one] at hx; exact hx.symm
end CycleGroupIntExtension

/-- Inverse cycle-group operation `(1 + S(π • x))⁻¹ * π` when `X` is non-degenerate. -/
noncomputable def csubOfNondegenerate (G : Type*) {X : Type*} [Group G] [MulAction G X]
    [CycleGroup G X] (hnd : @CycleSet.IsNondegenerate X (CycleGroup.toCycleSet G X))
    (π : G) (x : X) : G :=
  (CycleGroup.cadd (1 : G)
    ((@CycleSet.sqEquiv X (CycleGroup.toCycleSet G X) hnd).symm (π • x)))⁻¹ * π
theorem csubOfNondegenerate_def (G : Type*) {X : Type*} [Group G] [MulAction G X]
    [CycleGroup G X] (hnd : @CycleSet.IsNondegenerate X (CycleGroup.toCycleSet G X))
    (π : G) (x : X) : csubOfNondegenerate G hnd π x =
      (CycleGroup.cadd (1 : G)
        ((@CycleSet.sqEquiv X (CycleGroup.toCycleSet G X) hnd).symm (π • x)))⁻¹ * π := by rfl
@[simp] theorem csubOfNondegenerate_cadd (G : Type*) {X : Type*} [Group G] [MulAction G X]
    [CycleGroup G X] (hnd : @CycleSet.IsNondegenerate X (CycleGroup.toCycleSet G X))
    (π : G) (x : X) : csubOfNondegenerate G hnd (CycleGroup.cadd π x) x = π := by
  have hsq : CycleGroup.cadd π x • x = @CycleSet.sqEquiv X (CycleGroup.toCycleSet G X) hnd
      (π • x) := by rw [CycleGroup.cadd_eq_cadd_one_mul, mul_smul]; rfl
  rw [csubOfNondegenerate_def, hsq, Equiv.symm_apply_apply]
  conv_lhs => rw [CycleGroup.cadd_eq_cadd_one_mul π x]
  exact inv_mul_cancel_left _ _
@[simp] theorem cadd_csubOfNondegenerate (G : Type*) {X : Type*} [Group G] [MulAction G X]
    [CycleGroup G X] (hnd : @CycleSet.IsNondegenerate X (CycleGroup.toCycleSet G X))
    (h : G) (x : X) : CycleGroup.cadd (csubOfNondegenerate G hnd h x) x = h := by
  set w := (@CycleSet.sqEquiv X (CycleGroup.toCycleSet G X) hnd).symm (h • x)
  have hw : CycleGroup.cadd (1 : G) w • w = h • x :=
    (@CycleSet.sqEquiv_apply X (CycleGroup.toCycleSet G X) hnd w).symm.trans
      (Equiv.apply_symm_apply _ (h • x))
  have hsmul : csubOfNondegenerate G hnd h x • x = w := by
    rw [csubOfNondegenerate_def]; change ((CycleGroup.cadd (1 : G) w)⁻¹ * h) • x = w
    rw [mul_smul, ← hw, inv_smul_smul]
  rw [CycleGroup.cadd_eq_cadd_one_mul, hsmul, csubOfNondegenerate_def]
  exact mul_inv_cancel_left _ _

private noncomputable def caddPermOp {G X : Type*} [Group G] [MulAction G X] [CycleGroup G X]
    (hnd : @CycleSet.IsNondegenerate X (CycleGroup.toCycleSet G X)) (x : X) : (Equiv.Perm G)ᵐᵒᵖ :=
  MulOpposite.op ⟨fun π ↦ CycleGroup.cadd π x, fun h ↦ csubOfNondegenerate G hnd h x,
    fun π ↦ csubOfNondegenerate_cadd G hnd π x, fun h ↦ cadd_csubOfNondegenerate G hnd h x⟩
private noncomputable def caddPermSubgroup (G X : Type*) [Group G] [MulAction G X]
    [CycleGroup G X] (hnd : @CycleSet.IsNondegenerate X (CycleGroup.toCycleSet G X)) :
    Subgroup (Equiv.Perm G)ᵐᵒᵖ :=
  Subgroup.closure (Set.range (caddPermOp (G := G) (X := X) hnd))
private noncomputable instance instCommGroupCaddPerm (G X : Type*) [Group G] [MulAction G X]
    [CycleGroup G X] (hnd : @CycleSet.IsNondegenerate X (CycleGroup.toCycleSet G X)) :
    CommGroup (caddPermSubgroup G X hnd) where
  toGroup := inferInstance
  mul_comm a b := Subtype.ext <| Subgroup.closure_induction₂ (p := fun x y _ _ ↦ Commute x y)
    (fun _ _ hx hy ↦ by
      rcases hx with ⟨x, rfl⟩; rcases hy with ⟨y, rfl⟩
      exact MulOpposite.unop_injective (Equiv.ext fun π ↦ CycleGroup.cadd_comm π x y))
    (fun x _ ↦ Commute.one_left x) (fun x _ ↦ Commute.one_right x)
    (fun _ _ _ _ _ _ h₁ h₂ ↦ h₁.mul_left h₂) (fun _ _ _ _ _ _ h₁ h₂ ↦ h₁.mul_right h₂)
    (fun _ _ _ _ h ↦ h.inv_left) (fun _ _ _ _ h ↦ h.inv_right) a.2 b.2

/-- If the underlying cycle set of `(G, X)` is non-degenerate, `(G, X)` extends to `(G, X →₀ ℤ)`.
-/
noncomputable def CycleGroup.intExtensionOfNondegenerate (G X : Type*) [Group G] [MulAction G X]
    [CycleGroup G X] (hnd : @CycleSet.IsNondegenerate X (CycleGroup.toCycleSet G X)) :
    CycleGroupIntExtension G X := by
  let ψ : (X →₀ ℤ) →+ Additive (caddPermSubgroup G X hnd) :=
    Finsupp.liftAddHom fun x : X ↦
      { toFun := fun n : ℤ ↦ Additive.ofMul
          ((⟨caddPermOp hnd x, Subgroup.subset_closure ⟨x, rfl⟩⟩ :
            Subgroup.closure (Set.range (caddPermOp (G := G) (X := X) hnd))) ^ n)
        map_zero' := by rfl, map_add' := fun m n ↦ by rw [zpow_add]; rfl }
  let caddZ : G → (X →₀ ℤ) → G := fun π a ↦ ((Additive.toMul (ψ a)).1).unop π
  have hzero : ∀ π : G, caddZ π 0 = π := fun π ↦ by simp [caddZ]
  have hadd : ∀ (π : G) (a b : X →₀ ℤ), caddZ π (a + b) = caddZ (caddZ π a) b := fun π a b ↦ by
    simp only [caddZ, map_add, toMul_add, Subgroup.coe_mul, MulOpposite.unop_mul]; rfl
  have hsingle : ∀ (π : G) (x : X), caddZ π (Finsupp.single x 1) = CycleGroup.cadd π x :=
    fun π x ↦ by
      change ((Additive.toMul (ψ (Finsupp.single x 1))).1).unop π = _
      dsimp only [ψ]; erw [Finsupp.liftAddHom_apply_single]
      change (((⟨caddPermOp hnd x, Subgroup.subset_closure ⟨x, rfl⟩⟩ :
        caddPermSubgroup G X hnd) ^ (1 : ℤ)).1).unop π = _; rw [zpow_one]; rfl
  refine ⟨caddZ, ?_, fun π a b ↦ by rw [← hadd, add_comm, hadd], hzero, hadd, hsingle⟩
  intro π ρ a; revert π; refine finsupp_int_induction
    (P := fun t ↦ ∀ π : G, caddZ (π * ρ) t = caddZ π (finsuppAct ρ t) * ρ)
    (fun π ↦ by rw [hzero, finsuppAct_zero, hzero])
    (fun u v hu hv π ↦ by rw [hadd, hu, hv, finsuppAct_add, hadd])
    (fun x π ↦ by rw [hsingle, CycleGroup.mul_cadd, finsuppAct_single, hsingle]) (fun x π ↦ ?_) a
  have hc := congrArg (fun u ↦ caddZ u (-Finsupp.single x 1)) <| show
      caddZ (caddZ π (finsuppAct ρ (-Finsupp.single x 1)) * ρ) (Finsupp.single x 1) = π * ρ by
    rw [hsingle, CycleGroup.mul_cadd, ← hsingle, ← finsuppAct_single, ← hadd, ← finsuppAct_add,
      neg_add_cancel, finsuppAct_zero, hzero]
  rw [← hadd, add_neg_cancel, hzero] at hc; exact hc.symm

@[simp] theorem intExtensionOfNondegenerate_sub_single_one (G X : Type*) [Group G] [MulAction G X]
    [CycleGroup G X] (hnd : @CycleSet.IsNondegenerate X (CycleGroup.toCycleSet G X))
    (π : G) (x : X) :
    (CycleGroup.intExtensionOfNondegenerate G X hnd).caddInt π (-Finsupp.single x 1) =
      csubOfNondegenerate G hnd π x := by
  let E := CycleGroup.intExtensionOfNondegenerate G X hnd
  have h :=
    congrArg (fun g ↦ E.caddInt g (-Finsupp.single x 1)) (cadd_csubOfNondegenerate G hnd π x)
  rw [← E.caddInt_single_one, E.caddInt_add_neg_cancel] at h; exact h.symm

/-- A cycle group `(G, X)` extends to `(G, X →₀ ℤ)` iff its underlying cycle set is
non-degenerate. -/
theorem cycleGroup_nonempty_intExtension_iff_isNondegenerate (G X : Type*) [Group G]
    [MulAction G X] [CycleGroup G X] :
    Nonempty (CycleGroupIntExtension G X) ↔
      @CycleSet.IsNondegenerate X (CycleGroup.toCycleSet G X) :=
  ⟨fun ⟨E⟩ ↦ E.isNondegenerate, fun hnd ↦ ⟨CycleGroup.intExtensionOfNondegenerate G X hnd⟩⟩

/-- On `(CycleSet.permGroup X, X)` for non-degenerate `X`, `π - single x 1` acts on `y` as
`(σ_{π(x) ⊙ π(x)})⁻¹ (π(y))`. -/
theorem permGroup_intExtension_sub_single_apply (X : Type*) [cs : CycleSet X]
    [hnd : CycleSet.IsNondegenerate X] (π : CycleSet.permGroup X) (x y : X) :
    let hnd' : @CycleSet.IsNondegenerate X (CycleGroup.toCycleSet (CycleSet.permGroup X) X) := by
      rwa [toCycleSet_permGroup_eq]
    (((CycleGroup.intExtensionOfNondegenerate (CycleSet.permGroup X) X hnd').caddInt π
        (-Finsupp.single x 1) : CycleSet.permGroup X) : Equiv.Perm X) y =
      (CycleSet.sigma (CycleSet.dualOp X (π • x) (π • x))).symm (π • y) := by
  intro hnd'; rw [intExtensionOfNondegenerate_sub_single_one, csubOfNondegenerate_def]
  have hsq : (@CycleSet.sqEquiv X (CycleGroup.toCycleSet (CycleSet.permGroup X) X) hnd').symm
      (π • x) = CycleSet.dualOp X (π • x) (π • x) := by rw [CycleSet.dualOp_sqMap]; congr 1
  rw [hsq]; let u := CycleSet.dualOp X (π • x) (π • x)
  have hc1 : (CycleGroup.cadd (1 : CycleSet.permGroup X) u : CycleSet.permGroup X) =
      ⟨CycleSet.sigma u, CycleSet.sigma_mem_permGroup u⟩ := by ext z; simp [permGroup_cadd_apply]
  change (((CycleGroup.cadd (1 : CycleSet.permGroup X) u)⁻¹ * π : CycleSet.permGroup X) :
      Equiv.Perm X) y = _; rw [hc1]; rfl

/-! ### Linear Extension `X →₀ ℤ` and Linear Cycle Set Properties -/

/-- Canonical `CycleGroupIntExtension` of `(CycleSet.permGroup X, X)` for non-degenerate `X`. -/
noncomputable def permGroupIntExtension (X : Type*) [CycleSet X] [CycleSet.IsNondegenerate X] :
    CycleGroupIntExtension (CycleSet.permGroup X) X :=
  CycleGroup.intExtensionOfNondegenerate (CycleSet.permGroup X) X
    (by rwa [toCycleSet_permGroup_eq])

/-- Permutation `1 + a ∈ CycleSet.permGroup X` associated to `a : X →₀ ℤ`. -/
noncomputable def linearExtPerm (X : Type*) [CycleSet X] [CycleSet.IsNondegenerate X]
    (a : X →₀ ℤ) : CycleSet.permGroup X := (permGroupIntExtension X).caddInt 1 a
theorem linearExtPerm_def (X : Type*) [CycleSet X] [CycleSet.IsNondegenerate X] (a : X →₀ ℤ) :
    linearExtPerm X a = (permGroupIntExtension X).caddInt 1 a := by rfl
@[simp] theorem linearExtPerm_zero (X : Type*) [CycleSet X] [CycleSet.IsNondegenerate X] :
    linearExtPerm X 0 = 1 := (permGroupIntExtension X).caddInt_zero 1
@[simp] theorem linearExtPerm_single_one (X : Type*) [CycleSet X] [CycleSet.IsNondegenerate X]
    (x : X) : ((linearExtPerm X (Finsupp.single x 1) : CycleSet.permGroup X) : Equiv.Perm X) =
      CycleSet.sigma x := by
  ext y; simp [linearExtPerm_def, permGroupIntExtension,
    CycleGroupIntExtension.caddInt_single_one]
theorem linearExtPerm_add (X : Type*) [CycleSet X] [CycleSet.IsNondegenerate X]
    (a b : X →₀ ℤ) : linearExtPerm X (a + b) =
      linearExtPerm X (finsuppAct (linearExtPerm X a) b) * linearExtPerm X a := by
  rw [linearExtPerm_def, (permGroupIntExtension X).caddInt_add, ← linearExtPerm_def,
    ← one_mul (linearExtPerm X a), (permGroupIntExtension X).mul_caddInt, one_mul,
    ← linearExtPerm_def]

/-- The linear extension `X →₀ ℤ` of a non-degenerate cycle set `X` is a `LinearCycleSet`. -/
@[instance_reducible]
noncomputable def linearExtLinearCycleSet (X : Type*) [CycleSet X] [CycleSet.IsNondegenerate X] :
    LinearCycleSet (X →₀ ℤ) where
  toAddCommGroup := Finsupp.instAddCommGroup
  sigma a :=
    (Finsupp.domCongr ((linearExtPerm X a : CycleSet.permGroup X) : Equiv.Perm X)).toEquiv
  sigma_add a b c := map_add (Finsupp.domCongr _) b c
  add_sigma a b c := by
    change Finsupp.domCongr ((linearExtPerm X (a + b) : CycleSet.permGroup X) : Equiv.Perm X) c =
      Finsupp.domCongr ((linearExtPerm X (finsuppAct (linearExtPerm X a) b) :
        CycleSet.permGroup X) : Equiv.Perm X)
        (Finsupp.domCongr ((linearExtPerm X a : CycleSet.permGroup X) : Equiv.Perm X) c)
    rw [linearExtPerm_add, Subgroup.coe_mul, Equiv.Perm.mul_def, ← Finsupp.domCongr_trans,
      AddEquiv.trans_apply]

/-- The additive group underlying `linearExtLinearCycleSet X` is `Finsupp.instAddCommGroup`. -/
theorem linearExtLinearCycleSet_toAddCommGroup (X : Type*) [CycleSet X]
    [CycleSet.IsNondegenerate X] :
    (linearExtLinearCycleSet X).toAddCommGroup = Finsupp.instAddCommGroup := by rfl

section LinearExtAPI
variable {X : Type*} [CycleSet X] [CycleSet.IsNondegenerate X]
theorem linearExt_sigma_apply (a b : X →₀ ℤ) :
    @LinearCycleSet.sigma (X →₀ ℤ) (linearExtLinearCycleSet X) a b =
      finsuppAct (linearExtPerm X a) b := by rfl
theorem linearExt_sigma_symm_apply (a b : X →₀ ℤ) :
    (@LinearCycleSet.sigma (X →₀ ℤ) (linearExtLinearCycleSet X) a).symm b =
      finsuppAct (linearExtPerm X a)⁻¹ b := by
  change (Finsupp.domCongr ((linearExtPerm X a : CycleSet.permGroup X) :
      Equiv.Perm X)).symm b = _
  rw [Finsupp.domCongr_symm]; rfl
theorem linearExt_sigma_single (a : X →₀ ℤ) (y : X) (n : ℤ) :
    @LinearCycleSet.sigma (X →₀ ℤ) (linearExtLinearCycleSet X) a (Finsupp.single y n) =
      Finsupp.single (linearExtPerm X a • y) n := finsuppAct_single (linearExtPerm X a) y n
theorem linearExt_sigma_symm_single (a : X →₀ ℤ) (y : X) (n : ℤ) :
    (@LinearCycleSet.sigma (X →₀ ℤ) (linearExtLinearCycleSet X) a).symm (Finsupp.single y n) =
      Finsupp.single ((linearExtPerm X a)⁻¹ • y) n := by
  rw [linearExt_sigma_symm_apply, finsuppAct_single]
@[simp] theorem linearExt_sigma_single_one_single (x y : X) (n : ℤ) :
    @LinearCycleSet.sigma (X →₀ ℤ) (linearExtLinearCycleSet X) (Finsupp.single x 1)
        (Finsupp.single y n) = Finsupp.single (CycleSet.sigma x y) n := by
  rw [linearExt_sigma_single]
  change Finsupp.single (((linearExtPerm X (Finsupp.single x 1) : CycleSet.permGroup X) :
    Equiv.Perm X) y) n = _; rw [linearExtPerm_single_one]
@[simp] theorem linearExt_sigma_symm_single_one_single (x y : X) (n : ℤ) :
    (@LinearCycleSet.sigma (X →₀ ℤ) (linearExtLinearCycleSet X) (Finsupp.single x 1)).symm
        (Finsupp.single y n) = Finsupp.single ((CycleSet.sigma x).symm y) n := by
  apply
    (@LinearCycleSet.sigma (X →₀ ℤ) (linearExtLinearCycleSet X) (Finsupp.single x 1)).injective
  rw [Equiv.apply_symm_apply, linearExt_sigma_single_one_single, Equiv.apply_symm_apply]
end LinearExtAPI

/-- Canonical injective cycle-set embedding `X ↪ (X →₀ ℤ)` (`x ↦ Finsupp.single x 1`). -/
noncomputable def linearExtEmb (X : Type*) [CycleSet X] [CycleSet.IsNondegenerate X] :
    @CycleSetHom X (X →₀ ℤ) _
      (@LinearCycleSet.instCycleSet (X →₀ ℤ) (linearExtLinearCycleSet X)) :=
  let _ : LinearCycleSet (X →₀ ℤ) := linearExtLinearCycleSet X
  ⟨fun x ↦ Finsupp.single x 1, fun x y ↦ (linearExt_sigma_single_one_single x y 1).symm⟩
@[simp] theorem linearExtEmb_apply {X : Type*} [CycleSet X] [CycleSet.IsNondegenerate X] (x : X) :
    linearExtEmb X x = Finsupp.single x 1 := by rfl
theorem injective_linearExtEmb (X : Type*) [CycleSet X] [CycleSet.IsNondegenerate X] :
    Function.Injective (linearExtEmb X) :=
  fun _ _ h ↦ (Finsupp.single_left_inj (one_ne_zero : (1 : ℤ) ≠ 0)).mp h

/-- In any linear cycle set `A`, `a · (-b) = -(a · b)`, `a · 0 = 0`, and `0 · a = a`. -/
theorem linearCycleSet_basic_identities {A : Type*} [LinearCycleSet A] (a b : A) :
    LinearCycleSet.sigma a (-b) = -LinearCycleSet.sigma a b ∧
      LinearCycleSet.sigma a 0 = 0 ∧ LinearCycleSet.sigma 0 a = a :=
  ⟨LinearCycleSet.sigma_neg_right a b, LinearCycleSet.sigma_zero_right a,
    LinearCycleSet.sigma_zero_left a⟩

/-- Every linear cycle set `A` is non-degenerate and `σ : A → G(A)` is surjective. -/
theorem linearCycleSet_isNondegenerate_and_sigma_surjective (A : Type*) [LinearCycleSet A] :
    CycleSet.IsNondegenerate A ∧
      ∀ g ∈ CycleSet.permGroup A, ∃ a : A, LinearCycleSet.sigma a = g :=
  ⟨LinearCycleSet.instIsNondegenerate, LinearCycleSet.sigma_surjective_permGroup⟩

/-! ### Retractions, Iterated Retractions, and the Linear Retraction `A(X)` -/

/-- The retraction image `σ(X) := Set.range (CycleSet.sigma : X → Equiv.Perm X)`. -/
abbrev SigmaImage (X : Type*) [CycleSet X] : Type _ :=
  Set.range (CycleSet.sigma : X → Equiv.Perm X)

/-- Canonical bijection between the quotient retraction `CycleSet.Ret X` and `SigmaImage X`. -/
noncomputable def retEquivSigmaImageType (X : Type*) [CycleSet X] :
    CycleSet.Ret X ≃ SigmaImage X :=
  Equiv.ofBijective
    (Quotient.lift (fun x : X ↦ (⟨CycleSet.sigma x, x, rfl⟩ : SigmaImage X))
      fun _ _ h ↦ Subtype.ext h)
    ⟨Quotient.ind₂ fun _ _ h ↦ Quotient.sound (congrArg Subtype.val h),
      fun ⟨_, x, rfl⟩ ↦ ⟨CycleSet.retMk x, rfl⟩⟩
@[simp] theorem retEquivSigmaImageType_retMk {X : Type*} [CycleSet X] (x : X) :
    (retEquivSigmaImageType X (CycleSet.retMk x) : Equiv.Perm X) = CycleSet.sigma x := by rfl

/-- Induced binary operation `σ_x · σ_y := σ_{x · y}` on `SigmaImage X`. -/
noncomputable def sigmaImageMul {X : Type*} [CycleSet X] (u v : SigmaImage X) : SigmaImage X :=
  retEquivSigmaImageType X
    (CycleSet.retMul X ((retEquivSigmaImageType X).symm u) ((retEquivSigmaImageType X).symm v))
@[simp] theorem sigmaImageMul_sigma {X : Type*} [CycleSet X] (x y : X) :
    (sigmaImageMul (⟨CycleSet.sigma x, x, rfl⟩ : SigmaImage X)
        ⟨CycleSet.sigma y, y, rfl⟩ : Equiv.Perm X) = CycleSet.sigma (CycleSet.sigma x y) := by
  have hmk : ∀ z : X, (retEquivSigmaImageType X).symm ⟨CycleSet.sigma z, z, rfl⟩ =
      CycleSet.retMk z := fun z ↦
    (retEquivSigmaImageType X).injective (Subtype.ext (by rw [Equiv.apply_symm_apply]; rfl))
  rw [sigmaImageMul, hmk x, hmk y, CycleSet.retMul_mk, retEquivSigmaImageType_retMk]

/-- Cycle set structure on `SigmaImage X` when `retractSetoid X` is a congruence. -/
noncomputable instance instCycleSetSigmaImage (X : Type*) [CycleSet X]
    [CycleSet.IsCongruence X (CycleSet.retractSetoid X)] : CycleSet (SigmaImage X) where
  sigma u := (retEquivSigmaImageType X).symm.trans
    ((CycleSet.sigma ((retEquivSigmaImageType X).symm u)).trans (retEquivSigmaImageType X))
  cycle_eq u v w := by
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]; rw [CycleSet.cycle_eq]

/-- Cycle-set isomorphism `CycleSet.Ret X ≃ SigmaImage X` when `retractSetoid X` is a
congruence. -/
noncomputable def retEquivSigmaImage (X : Type*) [CycleSet X]
    [CycleSet.IsCongruence X (CycleSet.retractSetoid X)] :
    CycleSetEquiv (CycleSet.Ret X) (SigmaImage X) where
  toEquiv := retEquivSigmaImageType X
  map_sigma' p q := by
    change retEquivSigmaImageType X (CycleSet.sigma p q) =
      retEquivSigmaImageType X
        (CycleSet.sigma ((retEquivSigmaImageType X).symm (retEquivSigmaImageType X p))
          ((retEquivSigmaImageType X).symm (retEquivSigmaImageType X q)))
    simp

private lemma retractSetoid_map_of_equiv {X Y : Type*} [CycleSet X] [CycleSet Y]
    (e : CycleSetEquiv X Y) {x₁ x₂ : X} (h : CycleSet.retractSetoid X x₁ x₂) :
    CycleSet.retractSetoid Y (e x₁) (e x₂) := by
  rw [CycleSet.retractSetoid_rel] at h ⊢; ext y; obtain ⟨x, rfl⟩ := e.surjective y
  simp only [CycleSetEquiv.toEquiv_apply, ← e.map_sigma, Equiv.congr_fun h x]

/-- Functoriality of `CycleSet.Ret` on cycle-set isomorphisms. -/
def retCongr {X Y : Type*} [CycleSet X] [CycleSet Y]
    [CycleSet.IsCongruence X (CycleSet.retractSetoid X)]
    [CycleSet.IsCongruence Y (CycleSet.retractSetoid Y)] (e : CycleSetEquiv X Y) :
    CycleSetEquiv (CycleSet.Ret X) (CycleSet.Ret Y) where
  toFun := Quotient.map e fun _ _ ↦ retractSetoid_map_of_equiv e
  invFun := Quotient.map e.symm fun _ _ ↦ retractSetoid_map_of_equiv e.symm
  left_inv := Quotient.ind fun x ↦ congrArg CycleSet.retMk (e.symm_apply_apply x)
  right_inv := Quotient.ind fun y ↦ congrArg CycleSet.retMk (e.apply_symm_apply y)
  map_sigma' := Quotient.ind₂ fun x₁ x₂ ↦ by
    change CycleSet.retMk (e (CycleSet.sigma x₁ x₂)) =
      CycleSet.sigma (CycleSet.retMk (e x₁)) (CycleSet.retMk (e x₂))
    rw [CycleSet.sigma_retMk, e.map_sigma]
@[simp] theorem retCongr_retMk {X Y : Type*} [CycleSet X] [CycleSet Y]
    [CycleSet.IsCongruence X (CycleSet.retractSetoid X)]
    [CycleSet.IsCongruence Y (CycleSet.retractSetoid Y)] (e : CycleSetEquiv X Y) (x : X) :
    retCongr e (CycleSet.retMk x) = CycleSet.retMk (e x) := by rfl

/-- Recursive sigma-pair construction for iterated retractions along `n : ℕ`. -/
@[expose] def iterRetPair (X : Type u) [CycleSet X] [CycleSet.IsNondegenerate X] :
    ℕ → Σ Y : Type u, { cs : CycleSet Y // @CycleSet.IsNondegenerate Y cs }
  | 0 => ⟨X, inferInstance, inferInstance⟩
  | n + 1 =>
    let P := iterRetPair X n; let _ : CycleSet P.1 := P.2.1
    let _ : CycleSet.IsNondegenerate P.1 := P.2.2
    ⟨CycleSet.Ret P.1, inferInstance, CycleSet.instIsNondegenerateRet_of_isNondegenerate _⟩
/-- The `n`-th iterated retraction `σⁿ(X)` of a non-degenerate cycle set `X`. -/
@[expose] def IterRet (X : Type u) [CycleSet X] [CycleSet.IsNondegenerate X] (n : ℕ) : Type u :=
  (iterRetPair X n).1

instance instCycleSetIterRet (X : Type u) [CycleSet X] [CycleSet.IsNondegenerate X] (n : ℕ) :
    CycleSet (IterRet X n) := (iterRetPair X n).2.1
instance instIsNondegenerateIterRet (X : Type u) [CycleSet X] [CycleSet.IsNondegenerate X]
    (n : ℕ) : CycleSet.IsNondegenerate (IterRet X n) := (iterRetPair X n).2.2
instance instFiniteIterRet (X : Type u) [CycleSet X] [CycleSet.IsNondegenerate X] [Finite X] :
    ∀ n : ℕ, Finite (IterRet X n)
  | 0 => inferInstanceAs (Finite X)
  | n + 1 => let _ := instFiniteIterRet X n; inferInstanceAs (Finite (CycleSet.Ret (IterRet X n)))
instance instNonemptyIterRet (X : Type u) [CycleSet X] [CycleSet.IsNondegenerate X] [Nonempty X] :
    ∀ n : ℕ, Nonempty (IterRet X n)
  | 0 => inferInstanceAs (Nonempty X)
  | n + 1 => let ⟨x⟩ := instNonemptyIterRet X n; ⟨@CycleSet.retMk (IterRet X n) _ x⟩

/-- Base-case identification `IterRet X 0 ≃ X`. -/
def iterRetZeroEquiv (X : Type u) [CycleSet X] [CycleSet.IsNondegenerate X] :
    CycleSetEquiv (IterRet X 0) X := CycleSetEquiv.refl X
/-- Step identification `IterRet X (n + 1) ≃ CycleSet.Ret (IterRet X n)`. -/
def iterRetSuccEquiv (X : Type u) [CycleSet X] [CycleSet.IsNondegenerate X] (n : ℕ) :
    CycleSetEquiv (IterRet X (n + 1)) (CycleSet.Ret (IterRet X n)) := CycleSetEquiv.refl _
/-- Shift identification `IterRet (CycleSet.Ret X) n ≃ IterRet X (n + 1)`. -/
def iterRetRetEquiv (X : Type u) [CycleSet X] [CycleSet.IsNondegenerate X] :
    ∀ n : ℕ, CycleSetEquiv (IterRet (CycleSet.Ret X) n) (IterRet X (n + 1))
  | 0 => CycleSetEquiv.refl _
  | n + 1 => @retCongr (IterRet (CycleSet.Ret X) n) (IterRet X (n + 1))
      (instCycleSetIterRet (CycleSet.Ret X) n) (instCycleSetIterRet X (n + 1))
      (@CycleSet.instIsCongruenceRetractOfNondegenerate _ _
        (instIsNondegenerateIterRet (CycleSet.Ret X) n))
      (@CycleSet.instIsCongruenceRetractOfNondegenerate _ _
        (instIsNondegenerateIterRet X (n + 1))) (iterRetRetEquiv X n)

/-- A non-degenerate cycle set `X` is **fully retractable** if `IterRet X m` is a subsingleton. -/
def IsFullyRetractable (X : Type*) [CycleSet X] [CycleSet.IsNondegenerate X] : Prop :=
  ∃ m : ℕ, Subsingleton (IterRet X m)
@[simp] theorem isFullyRetractable_iff (X : Type*) [CycleSet X] [CycleSet.IsNondegenerate X] :
    IsFullyRetractable X ↔ ∃ m : ℕ, Subsingleton (IterRet X m) := Iff.rfl

/-- A cycle set `X` is **irretractable** if `Nontrivial X` and `σ : X → Equiv.Perm X` is
injective. -/
def IsIrretractable (X : Type*) [CycleSet X] : Prop :=
  Nontrivial X ∧ Function.Injective (CycleSet.sigma : X → Equiv.Perm X)
@[simp] theorem isIrretractable_iff (X : Type*) [CycleSet X] :
    IsIrretractable X ↔ Nontrivial X ∧ Function.Injective (CycleSet.sigma : X → Equiv.Perm X) :=
  Iff.rfl
/-- An irretractable cycle set `X` with congruence retraction setoid satisfies
`X ≅ CycleSet.Ret X`. -/
noncomputable def retEquivOfIsIrretractable {X : Type*} [CycleSet X]
    [CycleSet.IsCongruence X (CycleSet.retractSetoid X)] (h : IsIrretractable X) :
    CycleSetEquiv X (CycleSet.Ret X) where
  toEquiv := Equiv.ofBijective (CycleSet.retHom X)
    ⟨fun _ _ hxy ↦ h.2 (CycleSet.retMk_eq_iff.mp hxy), Quotient.exists_rep⟩
  map_sigma' := (CycleSet.retHom X).map_sigma

/-- A cycle set `X` is **retractable** if `Subsingleton X` or there exist `x ≠ y` with
`σ_x = σ_y`. -/
def IsRetractable (X : Type*) [CycleSet X] : Prop :=
  Subsingleton X ∨ ∃ x y : X, x ≠ y ∧ CycleSet.sigma x = CycleSet.sigma y
theorem isRetractable_def (X : Type*) [CycleSet X] :
    IsRetractable X = (Subsingleton X ∨ ∃ x y : X, x ≠ y ∧ CycleSet.sigma x = CycleSet.sigma y) :=
  by rfl
@[simp] theorem isRetractable_iff (X : Type*) [CycleSet X] :
    IsRetractable X ↔ Subsingleton X ∨ ∃ x y : X, x ≠ y ∧ CycleSet.sigma x = CycleSet.sigma y :=
  Iff.rfl
/-- A cycle set `X` is retractable if and only if it is not irretractable. -/
theorem isRetractable_iff_not_isIrretractable (X : Type*) [CycleSet X] :
    IsRetractable X ↔ ¬ IsIrretractable X := by
  rw [isRetractable_iff, isIrretractable_iff, not_and_or, not_nontrivial_iff_subsingleton]
  refine or_congr_right ⟨fun ⟨x, y, hne, hsig⟩ hinj ↦ hne (hinj hsig), fun h ↦ ?_⟩
  simp only [Function.Injective, not_forall] at h; rcases h with ⟨x, y, hsig, hne⟩
  exact ⟨x, y, hne, hsig⟩
private lemma subsingleton_iff_natCard_eq_one (Y : Type*) [Nonempty Y] :
    Subsingleton Y ↔ Nat.card Y = 1 := by
  rw [Nat.card_eq_one_iff_exists]
  exact ⟨fun _ ↦ let ⟨x⟩ := ‹Nonempty Y›; ⟨x, fun y ↦ Subsingleton.elim y x⟩,
    fun ⟨x, hx⟩ ↦ ⟨fun a b ↦ (hx a).trans (hx b).symm⟩⟩
theorem isRetractable_iff_natCard_eq_one_or (X : Type*) [CycleSet X] [Nonempty X] :
    IsRetractable X ↔
      Nat.card X = 1 ∨ ∃ x y : X, x ≠ y ∧ CycleSet.sigma x = CycleSet.sigma y :=
  or_congr_left (subsingleton_iff_natCard_eq_one X)

/-- A non-degenerate cycle set `X` is **multipermutational of level `m`** if `m` is minimal with
`Nat.card (IterRet X m) = 1`. -/
def IsMultipermutationalOfLevel (X : Type*) [CycleSet X] [CycleSet.IsNondegenerate X]
    (m : ℕ) : Prop := Nat.card (IterRet X m) = 1 ∧ ∀ k < m, Nat.card (IterRet X k) ≠ 1
@[simp] theorem isMultipermutationalOfLevel_iff (X : Type*) [CycleSet X]
    [CycleSet.IsNondegenerate X] (m : ℕ) : IsMultipermutationalOfLevel X m ↔
      Nat.card (IterRet X m) = 1 ∧ ∀ k < m, Nat.card (IterRet X k) ≠ 1 := Iff.rfl
theorem isFullyRetractable_iff_exists_multipermutationalOfLevel (X : Type*) [CycleSet X]
    [CycleSet.IsNondegenerate X] [Nonempty X] :
    IsFullyRetractable X ↔ ∃ m : ℕ, IsMultipermutationalOfLevel X m := by
  classical
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨m, hm, _⟩ ↦
    ⟨m, (subsingleton_iff_natCard_eq_one (IterRet X m)).mpr hm⟩⟩
  have hex : ∃ k : ℕ, Nat.card (IterRet X k) = 1 :=
    ⟨m, (subsingleton_iff_natCard_eq_one (IterRet X m)).mp hm⟩
  exact ⟨Nat.find hex, Nat.find_spec hex, fun k hk ↦ Nat.find_min hex hk⟩

/-- A cycle set `X` is non-degenerate if and only if `(SigmaImage X, sigmaImageMul)` is. -/
theorem isNondegenerate_iff_isNondegenerateCycleSetMul_sigmaImage (X : Type*) [CycleSet X] :
    CycleSet.IsNondegenerate X ↔ IsNondegenerateCycleSetMul (sigmaImageMul (X := X)) := by
  refine (CycleSet.isNondegenerate_iff_isNondegenerateCycleSetMul_ret X).trans ?_
  let e := retEquivSigmaImageType X
  have hop : ∀ x y, sigmaImageMul (e x) (e y) = e (CycleSet.retMul X x y) := fun x y ↦ by
    change e (CycleSet.retMul X (e.symm (e x)) (e.symm (e y))) = _; simp
  rw [isNondegenerateCycleSetMul_iff, isNondegenerateCycleSetMul_iff, isCycleSetMul_iff,
    isCycleSetMul_iff]
  refine and_congr ⟨fun ⟨hb, hc⟩ ↦ ⟨fun u ↦ ?_, fun u v w ↦ ?_⟩,
    fun ⟨hb, hc⟩ ↦ ⟨fun x ↦ ?_, fun x y z ↦ e.injective ?_⟩⟩ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hfn : sigmaImageMul u = e ∘ CycleSet.retMul X (e.symm u) ∘ e.symm := funext fun _ ↦ rfl
    exact hfn ▸ e.bijective.comp ((hb (e.symm u)).comp e.symm.bijective)
  · simp only [sigmaImageMul, Equiv.symm_apply_apply, hc]
  · have hfn : CycleSet.retMul X x = e.symm ∘ sigmaImageMul (e x) ∘ e :=
      funext fun y ↦ by simp [hop]
    exact hfn ▸ e.symm.bijective.comp ((hb (e x)).comp e.bijective)
  · calc e (CycleSet.retMul X (CycleSet.retMul X x y) (CycleSet.retMul X x z))
      _ = sigmaImageMul (sigmaImageMul (e x) (e y)) (sigmaImageMul (e x) (e z)) := by
        rw [hop, hop, hop]
      _ = sigmaImageMul (sigmaImageMul (e y) (e x)) (sigmaImageMul (e y) (e z)) := hc _ _ _
      _ = e (CycleSet.retMul X (CycleSet.retMul X y x) (CycleSet.retMul X y z)) := by
        rw [hop, hop, hop]
  · have hfn : (fun u ↦ sigmaImageMul u u) = e ∘ (fun x ↦ CycleSet.retMul X x x) ∘ e.symm :=
      funext fun _ ↦ rfl
    exact hfn ▸ e.bijective.comp (h.comp e.symm.bijective)
  · have hfn : (fun x ↦ CycleSet.retMul X x x) = e.symm ∘ (fun u ↦ sigmaImageMul u u) ∘ e :=
      funext fun x ↦ by simp [hop]
    exact hfn ▸ e.symm.bijective.comp (h.comp e.bijective)

/-- Every finite cycle set is non-degenerate. -/
theorem finite_cycleSet_isNondegenerate (X : Type*) [CycleSet X] [Finite X] :
    CycleSet.IsNondegenerate X := CycleSet.isNondegenerate_of_finite X

/-- Kernel additive subgroup `σ⁻¹(1) = {a : A | LinearCycleSet.sigma a = 1}` of a linear cycle
set `A`. -/
def sigmaKerAddSubgroup (A : Type*) [LinearCycleSet A] : AddSubgroup A where
  carrier := {a | LinearCycleSet.sigma a = 1}
  zero_mem' := LinearCycleSet.sigma_zero
  add_mem' {a b} ha hb := Equiv.ext fun z ↦ by
    rw [LinearCycleSet.add_sigma, ha, Equiv.Perm.one_apply, hb, Equiv.Perm.one_apply,
      Equiv.Perm.one_apply]
  neg_mem' {a} ha := Equiv.ext fun z ↦ by
    have h0 : z = LinearCycleSet.sigma (a + -a) z := by
      rw [add_neg_cancel, LinearCycleSet.sigma_zero_left]
    rw [LinearCycleSet.add_sigma, ha, Equiv.Perm.one_apply, Equiv.Perm.one_apply] at h0
    exact h0.symm
@[simp] theorem mem_sigmaKerAddSubgroup_iff {A : Type*} [LinearCycleSet A] (a : A) :
    a ∈ sigmaKerAddSubgroup A ↔ LinearCycleSet.sigma a = 1 := Iff.rfl

/-- In any linear cycle set `A`, `σ_a = σ_b` if and only if `a - b ∈ sigmaKerAddSubgroup A`. -/
theorem sigma_eq_iff_sub_mem_sigmaKerAddSubgroup {A : Type*} [LinearCycleSet A] (a b : A) :
    LinearCycleSet.sigma a = LinearCycleSet.sigma b ↔ a - b ∈ sigmaKerAddSubgroup A := by
  rw [mem_sigmaKerAddSubgroup_iff]
  refine ⟨fun h ↦ Equiv.ext fun z ↦ ?_, fun h ↦ Equiv.ext fun z ↦ ?_⟩
  · rw [sub_eq_add_neg, LinearCycleSet.add_sigma, h, ← LinearCycleSet.add_sigma, add_neg_cancel,
      LinearCycleSet.sigma_zero_left, Equiv.Perm.one_apply]
  · have hz : LinearCycleSet.sigma ((a - b) + b) z = LinearCycleSet.sigma b z := by
      rw [LinearCycleSet.add_sigma, h, Equiv.Perm.one_apply, Equiv.Perm.one_apply]
    rwa [sub_add_cancel] at hz

/-- Canonical identification of `CycleSet.Ret A` with `A ⧸ sigmaKerAddSubgroup A`. -/
noncomputable def retEquivQuotientSigmaKer (A : Type*) [LinearCycleSet A] :
    CycleSet.Ret A ≃ A ⧸ sigmaKerAddSubgroup A :=
  Quotient.congr (Equiv.refl A) fun a b ↦ by
    change CycleSet.retractSetoid A a b ↔ (QuotientAddGroup.leftRel (sigmaKerAddSubgroup A)) a b
    rw [CycleSet.retractSetoid_rel, QuotientAddGroup.leftRel_apply]
    have hcomm : -a + b = b - a := by abel
    rw [hcomm, ← sigma_eq_iff_sub_mem_sigmaKerAddSubgroup]; exact eq_comm

/-- The **linear retraction** `A(X) := CycleSet.Ret (X →₀ ℤ)` of a non-degenerate cycle set `X`.
-/
abbrev LinearRetraction (X : Type*) [CycleSet X] [CycleSet.IsNondegenerate X] : Type _ :=
  @CycleSet.Ret (X →₀ ℤ) (@LinearCycleSet.instCycleSet (X →₀ ℤ) (linearExtLinearCycleSet X))
/-- Quotient presentation `LinearRetraction X ≃ (X →₀ ℤ) ⧸ σ⁻¹(1)`. -/
noncomputable def linearRetractionEquivQuotient (X : Type*) [CycleSet X]
    [CycleSet.IsNondegenerate X] : LinearRetraction X ≃
      (X →₀ ℤ) ⧸ @sigmaKerAddSubgroup (X →₀ ℤ) (linearExtLinearCycleSet X) :=
  @retEquivQuotientSigmaKer (X →₀ ℤ) (linearExtLinearCycleSet X)

/-- Natural cycle-set morphism `ρ : X → LinearRetraction X` (`X ↪ (X →₀ ℤ) → A(X)`). -/
noncomputable def rhoHom (X : Type*) [CycleSet X] [CycleSet.IsNondegenerate X] :
    @CycleSetHom X (LinearRetraction X) _
      (@CycleSet.instCycleSetRet (X →₀ ℤ)
        (@LinearCycleSet.instCycleSet (X →₀ ℤ) (linearExtLinearCycleSet X))
        (@CycleSet.instIsCongruenceRetractOfNondegenerate (X →₀ ℤ)
          (@LinearCycleSet.instCycleSet (X →₀ ℤ) (linearExtLinearCycleSet X))
          (@LinearCycleSet.instIsNondegenerate (X →₀ ℤ) (linearExtLinearCycleSet X)))) :=
  let _ : LinearCycleSet (X →₀ ℤ) := linearExtLinearCycleSet X
  (CycleSet.retHom (X →₀ ℤ)).comp (linearExtEmb X)
@[simp] theorem rhoHom_apply {X : Type*} [CycleSet X] [CycleSet.IsNondegenerate X] (x : X) :
    rhoHom X x =
      @CycleSet.retMk (X →₀ ℤ) (@LinearCycleSet.instCycleSet (X →₀ ℤ) (linearExtLinearCycleSet X))
        (Finsupp.single x 1) := by rfl

theorem rhoHom_eq_iff {X : Type*} [CycleSet X] [CycleSet.IsNondegenerate X] (x y : X) :
    rhoHom X x = rhoHom X y ↔ CycleSet.sigma x = CycleSet.sigma y := by
  let _ : LinearCycleSet (X →₀ ℤ) := linearExtLinearCycleSet X
  rw [rhoHom_apply, rhoHom_apply, CycleSet.retMk_eq_iff]
  refine ⟨fun h ↦ Equiv.ext fun z ↦ ?_, fun h ↦ Equiv.ext fun f ↦ ?_⟩
  · have hz := Equiv.congr_fun h (Finsupp.single z 1)
    change @LinearCycleSet.sigma (X →₀ ℤ) (linearExtLinearCycleSet X) (Finsupp.single x 1)
        (Finsupp.single z 1) =
      @LinearCycleSet.sigma (X →₀ ℤ) (linearExtLinearCycleSet X) (Finsupp.single y 1)
        (Finsupp.single z 1) at hz
    rw [linearExt_sigma_single_one_single, linearExt_sigma_single_one_single] at hz
    exact (Finsupp.single_left_inj (one_ne_zero : (1 : ℤ) ≠ 0)).mp hz
  · have hp : linearExtPerm X (Finsupp.single x 1) = linearExtPerm X (Finsupp.single y 1) :=
      Subtype.ext (by rw [linearExtPerm_single_one, linearExtPerm_single_one, h])
    change finsuppAct (linearExtPerm X (Finsupp.single x 1)) f =
      finsuppAct (linearExtPerm X (Finsupp.single y 1)) f; rw [hp]

/-- Unconditional injectivity characterization: `ρ : X → A(X)` is injective iff `σ : X → Sym(X)`
is injective. -/
theorem injective_rhoHom_iff_sigma_injective (X : Type*) [CycleSet X]
    [CycleSet.IsNondegenerate X] :
    Function.Injective (rhoHom X) ↔ Function.Injective (CycleSet.sigma : X → Equiv.Perm X) := by
  simp only [Function.Injective, rhoHom_eq_iff]
/-- For a nontrivial non-degenerate cycle set `X`, `ρ : X → A(X)` is injective if and only if `X`
is irretractable. -/
theorem injective_rhoHom_iff_isIrretractable (X : Type*) [CycleSet X]
    [CycleSet.IsNondegenerate X] [Nontrivial X] :
    Function.Injective (rhoHom X) ↔ IsIrretractable X := by
  rw [injective_rhoHom_iff_sigma_injective, isIrretractable_iff]
  exact ⟨fun h ↦ ⟨‹Nontrivial X›, h⟩, And.right⟩

/-- Non-vacuity witnesses: `CycleSet.zmod 2` is fully retractable of multipermutational level `1`,
and there is an irretractable finite cycle set of order `4` with a `CycleGroupIntExtension`. -/
theorem cycleGroup_and_retractability_witnesses :
    (@IsFullyRetractable (ZMod 2) (CycleSet.zmod 2) (CycleSet.isNondegenerate_zmod 2) ∧
      @IsMultipermutationalOfLevel (ZMod 2) (CycleSet.zmod 2)
        (CycleSet.isNondegenerate_zmod 2) 1) ∧
    ∃ (cs : CycleSet (Fin 4)) (_ : @CycleSet.IsNondegenerate (Fin 4) cs),
      @IsIrretractable (Fin 4) cs ∧
        @Nonempty (@CycleGroupIntExtension (CycleSet.permGroup (Fin 4)) (Fin 4) _ _
          (@instCycleGroupPermGroup (Fin 4) cs)) := by
  let _ : CycleSet (ZMod 2) := CycleSet.zmod 2
  let _ : CycleSet.IsNondegenerate (ZMod 2) := CycleSet.isNondegenerate_zmod 2
  have h1 : Subsingleton (IterRet (ZMod 2) 1) := ⟨fun a b ↦
    (iterRetSuccEquiv (ZMod 2) 0).injective <| Quotient.inductionOn₂
      (iterRetSuccEquiv (ZMod 2) 0 a) (iterRetSuccEquiv (ZMod 2) 0 b) fun x y ↦ by
      change @CycleSet.retMk (IterRet (ZMod 2) 0) _ x = @CycleSet.retMk (IterRet (ZMod 2) 0) _ y
      rw [CycleSet.retMk_eq_iff]; ext z; rfl⟩
  refine ⟨⟨⟨1, h1⟩, (subsingleton_iff_natCard_eq_one _).mp h1, fun k hk ↦ ?_⟩,
      ⟨fin4CounterCS.toCycleSet, fin4CounterCS.instIsNondegenerate, ⟨inferInstance, ?_⟩, ?_⟩⟩
  · obtain rfl : k = 0 := Nat.lt_one_iff.mp hk; change Nat.card (ZMod 2) ≠ 1; simp
  · intro x y hxy; have h0 := Equiv.congr_fun hxy 0; have h1' := Equiv.congr_fun hxy 1
    revert x y h0 h1'; decide
  · let _ : CycleSet (Fin 4) := fin4CounterCS.toCycleSet
    exact (cycleGroup_nonempty_intExtension_iff_isNondegenerate (CycleSet.permGroup (Fin 4))
      (Fin 4)).mpr (by rw [toCycleSet_permGroup_eq]; exact fin4CounterCS.instIsNondegenerate)

end Papers.arxiv_2106_05149
