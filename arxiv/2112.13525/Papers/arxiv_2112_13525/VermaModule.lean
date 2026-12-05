module

public import Papers.arxiv_2112_13525.LoopVirasoro
public import TauCeti.Algebra.Lie.UniversalEnveloping.Module
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Character

/-!
# Verma Modules and Irreducible Highest Weight Modules for the Loop-Virasoro Algebra

Constructs the Verma module $M(\phi)$ and its unique irreducible quotient
$V(\phi) = M(\phi) / N(\phi)$ over `Papers.arxiv_2112_13525.LoopVirasoro B` for any commutative
associative unital $\mathbb{C}$-algebra `B` and any one-dimensional representation (equivalently
linear functional) $\phi : \mathrm{Vir}_B^0 \to \mathbb{C}$.

## Main declarations

* `Papers.arxiv_2112_13525.borelProjZero`, `Papers.arxiv_2112_13525.borelCharacter`,
  `Papers.arxiv_2112_13525.phiD0`: extension of $\phi$ to a character of the Borel subalgebra.
* `Papers.arxiv_2112_13525.vermaIdeal`, `Papers.arxiv_2112_13525.VermaModule`,
  `Papers.arxiv_2112_13525.vermaMk`, `Papers.arxiv_2112_13525.vermaGenerator`,
  `Papers.arxiv_2112_13525.lie_d_zero_vermaGenerator`,
  `Papers.arxiv_2112_13525.lie_c_vermaGenerator`,
  `Papers.arxiv_2112_13525.lie_pos_vermaGenerator`,
  `Papers.arxiv_2112_13525.existsUnique_lieModuleHom_apply_vermaGenerator`,
  `Papers.arxiv_2112_13525.vermaIdeal_ne_top`,
  `Papers.arxiv_2112_13525.vermaGenerator_ne_zero`,
  `Papers.arxiv_2112_13525.universalEnvelopingEquivVermaModule`: construction, universal property,
  nonvanishing, and $U(\mathrm{Vir}_B^-)$-freeness of $M(\phi)$.
* `Papers.arxiv_2112_13525.iSup_weightSpace_vermaModule`,
  `Papers.arxiv_2112_13525.isWeightModule_vermaModule`,
  `Papers.arxiv_2112_13525.weightSpace_vermaModule_eq_bot_of_not_sub_nat`,
  `Papers.arxiv_2112_13525.weightSpace_vermaModule_top`: weight-space decomposition of $M(\phi)$.
* `Papers.arxiv_2112_13525.maximalSubmodule`,
  `Papers.arxiv_2112_13525.vermaGenerator_notMem_maximalSubmodule`,
  `Papers.arxiv_2112_13525.isGreatest_maximalSubmodule`,
  `Papers.arxiv_2112_13525.IrreducibleHighestWeight`, `Papers.arxiv_2112_13525.irreducibleMk`,
  `Papers.arxiv_2112_13525.highestWeightVec`,
  `Papers.arxiv_2112_13525.isIrreducible_irreducibleHighestWeight`,
  `Papers.arxiv_2112_13525.exists_u_neg_smul_highestWeightVec`,
  `Papers.arxiv_2112_13525.iSup_weightSpace_irreducibleHighestWeight`,
  `Papers.arxiv_2112_13525.weightSpace_irreducibleHighestWeight_zero`,
  `Papers.arxiv_2112_13525.eq_zero_of_mem_weightSpace_of_pos_eq_zero`,
  `Papers.arxiv_2112_13525.lie_d_eq_zero_of_gt_level`: maximal proper submodule $N(\phi)$ and
  irreducible highest weight module $V(\phi)$.

## Source correspondence

In `main.tex` (`arXiv:2112.13525`, Section 2(5)):
* Borel character and Verma module $M(\phi)$: `borelCharacter`, `VermaModule`, `vermaGenerator`,
  `universalEnvelopingEquivVermaModule`, `iSup_weightSpace_vermaModule`.
* Maximal proper submodule $N(\phi)$ and irreducible quotient $V(\phi) = M(\phi) / N(\phi)$:
  `maximalSubmodule`, `isGreatest_maximalSubmodule`, `IrreducibleHighestWeight`,
  `highestWeightVec`, `isIrreducible_irreducibleHighestWeight`,
  `iSup_weightSpace_irreducibleHighestWeight`, `eq_zero_of_mem_weightSpace_of_pos_eq_zero`,
  `lie_d_eq_zero_of_gt_level`.

## Formalization Notes

None.
-/

public section

open UniversalEnvelopingAlgebra

namespace Papers.arxiv_2112_13525

section Verma

variable {B : Type*} [CommRing B] [Algebra ℂ B]

local notation "U" => UniversalEnvelopingAlgebra ℂ (LoopVirasoro B)

/-! ### 1. The Borel Character -/

section BorelCharacter

attribute [local instance 100] LieRing.ofAssociativeRing

variable (B) in
/-- Projection from `borelSubalgebra B` onto `zeroSubalgebra B` killing `posSubalgebra B`, as a
`ℂ`-Lie algebra homomorphism. -/
noncomputable def borelProjZero : borelSubalgebra B →ₗ⁅ℂ⁆ zeroSubalgebra B where
  toFun x := ⟨d 0 (modeCoeff 0 x.1) + c (centralCoeff x.1),
    add_mem (d_zero_mem_zeroSubalgebra _) (c_mem_zeroSubalgebra _)⟩
  map_add' x y := Subtype.ext (by simp [d_add, c_add]; abel)
  map_smul' r x := Subtype.ext (by simp [d_smul, c_smul, smul_add])
  map_lie' {x y} := by
    refine Subtype.ext ?_
    have hpos := mem_posSubalgebra.mp (bracket_borel_mem_pos x.2 y.2)
    have h0 : modeCoeff 0 ⁅x.1, y.1⁆ = 0 := hpos.1 0 le_rfl
    have hc : centralCoeff ⁅x.1, y.1⁆ = 0 := hpos.2
    have hzero :
        ⁅(⟨d 0 (modeCoeff 0 x.1) + c (centralCoeff x.1),
            add_mem (d_zero_mem_zeroSubalgebra _) (c_mem_zeroSubalgebra _)⟩ : zeroSubalgebra B),
          (⟨d 0 (modeCoeff 0 y.1) + c (centralCoeff y.1),
            add_mem (d_zero_mem_zeroSubalgebra _) (c_mem_zeroSubalgebra _)⟩ :
            zeroSubalgebra B)⁆ = 0 :=
      (instIsLieAbelianZeroSubalgebra B).trivial _ _
    rw [congrArg Subtype.val hzero]
    simp [LieSubalgebra.coe_bracket, h0, hc]

private lemma borelProjZero_of_mem_zero (x : zeroSubalgebra B) :
    borelProjZero B ⟨x.1, zeroSubalgebra_le_borelSubalgebra B x.2⟩ = x := by
  refine Subtype.ext (ext (fun n ↦ ?_) (by simp [borelProjZero]))
  by_cases hn : n = 0
  · subst hn; simp [borelProjZero]
  · simp [borelProjZero, hn, mem_zeroSubalgebra.mp x.2 n hn]

private lemma borelProjZero_of_mem_pos {x : LoopVirasoro B} (hx : x ∈ posSubalgebra B) :
    borelProjZero B ⟨x, posSubalgebra_le_borelSubalgebra B hx⟩ = 0 := by
  refine Subtype.ext ?_
  change d 0 (modeCoeff 0 x) + c (centralCoeff x) = 0
  have hx' := mem_posSubalgebra.mp hx
  rw [hx'.1 0 le_rfl, hx'.2, d_zero, c_zero, add_zero]

/-- Extension of a linear functional `φ : Module.Dual ℂ (zeroSubalgebra B)` to a character of
`borelSubalgebra B` acting trivially on `posSubalgebra B`. -/
noncomputable def borelCharacter (φ : Module.Dual ℂ (zeroSubalgebra B)) :
    LieAlgebra.LieCharacter ℂ (borelSubalgebra B) :=
  ((LieAlgebra.lieCharacterEquivLinearDual (R := ℂ) (L := zeroSubalgebra B)).symm φ).comp
    (borelProjZero B)

/-- Evaluation of `borelCharacter φ` on an element of `zeroSubalgebra B`. -/
theorem borelCharacter_of_mem_zero (φ : Module.Dual ℂ (zeroSubalgebra B))
    (x : zeroSubalgebra B) :
    borelCharacter φ ⟨x.1, zeroSubalgebra_le_borelSubalgebra B x.2⟩ = φ x := by
  rw [borelCharacter]
  change ((LieAlgebra.lieCharacterEquivLinearDual (R := ℂ) (L := zeroSubalgebra B)).symm φ)
    (borelProjZero B ⟨x.1, zeroSubalgebra_le_borelSubalgebra B x.2⟩) = φ x
  rw [borelProjZero_of_mem_zero]
  rfl

@[simp] theorem borelCharacter_d_zero (φ : Module.Dual ℂ (zeroSubalgebra B)) (b : B) :
    borelCharacter φ ⟨d 0 b, d_mem_borelSubalgebra le_rfl b⟩ =
      φ ⟨d 0 b, d_zero_mem_zeroSubalgebra b⟩ :=
  borelCharacter_of_mem_zero φ ⟨d 0 b, d_zero_mem_zeroSubalgebra b⟩

@[simp] theorem borelCharacter_c (φ : Module.Dual ℂ (zeroSubalgebra B)) (b : B) :
    borelCharacter φ ⟨c b, c_mem_borelSubalgebra b⟩ = φ ⟨c b, c_mem_zeroSubalgebra b⟩ :=
  borelCharacter_of_mem_zero φ ⟨c b, c_mem_zeroSubalgebra b⟩

@[simp] theorem borelCharacter_of_mem_pos (φ : Module.Dual ℂ (zeroSubalgebra B))
    {x : LoopVirasoro B} (hx : x ∈ posSubalgebra B) :
    borelCharacter φ ⟨x, posSubalgebra_le_borelSubalgebra B hx⟩ = 0 := by
  rw [borelCharacter]
  change ((LieAlgebra.lieCharacterEquivLinearDual (R := ℂ) (L := zeroSubalgebra B)).symm φ)
    (borelProjZero B ⟨x, posSubalgebra_le_borelSubalgebra B hx⟩) = 0
  rw [borelProjZero_of_mem_pos hx, map_zero]

end BorelCharacter

/-- The highest weight `φ(d_0 ⊗ 1)` associated to `φ : Module.Dual ℂ (zeroSubalgebra B)`. -/
noncomputable def phiD0 (φ : Module.Dual ℂ (zeroSubalgebra B)) : ℂ :=
  φ ⟨d₁ B 0, d₁_zero_mem_zeroSubalgebra B⟩

/-- Definitional formula for `phiD0 φ`. -/
theorem phiD0_def (φ : Module.Dual ℂ (zeroSubalgebra B)) :
    phiD0 φ = φ ⟨d₁ B 0, d₁_zero_mem_zeroSubalgebra B⟩ := by rfl

/-! ### 2. The Verma Module M(φ) -/

variable (φ : Module.Dual ℂ (zeroSubalgebra B))

/-- The left ideal of `UniversalEnvelopingAlgebra ℂ (LoopVirasoro B)` generated by
`{ι x - borelCharacter φ x | x ∈ borelSubalgebra B}`. -/
noncomputable def vermaIdeal : Submodule U U :=
  Submodule.span U (Set.range fun x : borelSubalgebra B ↦
    (ι ℂ (x : LoopVirasoro B) : U) - algebraMap ℂ U (borelCharacter φ x))

/-- Every Borel relation `ι x - borelCharacter φ x` belongs to `vermaIdeal φ`. -/
theorem ι_sub_algebraMap_mem_vermaIdeal (x : borelSubalgebra B) :
    (ι ℂ (x : LoopVirasoro B) : U) - algebraMap ℂ U (borelCharacter φ x) ∈ vermaIdeal φ :=
  Submodule.subset_span ⟨x, rfl⟩

/-- The Verma module `M(φ) = U(Vir_B) ⧸ vermaIdeal φ` attached to
`φ : Module.Dual ℂ (zeroSubalgebra B)`. -/
def VermaModule : Type _ :=
  U ⧸ vermaIdeal φ

noncomputable instance : AddCommGroup (VermaModule φ) :=
  inferInstanceAs (AddCommGroup (U ⧸ vermaIdeal φ))
noncomputable instance : Module U (VermaModule φ) :=
  inferInstanceAs (Module U (U ⧸ vermaIdeal φ))
noncomputable instance : Module ℂ (VermaModule φ) :=
  inferInstanceAs (Module ℂ (U ⧸ vermaIdeal φ))
instance : IsScalarTower ℂ U (VermaModule φ) :=
  inferInstanceAs (IsScalarTower ℂ U (U ⧸ vermaIdeal φ))
noncomputable instance : LieRingModule (LoopVirasoro B) (VermaModule φ) :=
  TauCeti.UniversalEnvelopingAlgebra.asLieRingModule ℂ (LoopVirasoro B) (VermaModule φ)
noncomputable instance : LieModule ℂ (LoopVirasoro B) (VermaModule φ) :=
  TauCeti.UniversalEnvelopingAlgebra.asLieModule ℂ (LoopVirasoro B) (VermaModule φ)

/-- The Lie action on `VermaModule φ` agrees with multiplication by `ι ℂ x`. -/
theorem vermaModule_ι_smul (x : LoopVirasoro B) (m : VermaModule φ) :
    (ι ℂ x : U) • m = ⁅x, m⁆ :=
  (TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket
    ℂ (LoopVirasoro B) (VermaModule φ) x m).symm

/-- The enveloping representation of `VermaModule φ` agrees with its `U`-module structure. -/
theorem representation_vermaModule_apply (u : U) (m : VermaModule φ) :
    TauCeti.UniversalEnvelopingAlgebra.representation ℂ (LoopVirasoro B) (VermaModule φ) u m =
      u • m := by
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing m with
  | ι x => rw [TauCeti.UniversalEnvelopingAlgebra.representation_ι_apply, vermaModule_ι_smul]
  | algebraMap r => rw [AlgHom.commutes, Module.algebraMap_end_apply, algebraMap_smul]
  | add u w hu hw => rw [map_add, LinearMap.add_apply, hu, hw, add_smul]
  | mul u w hu hw => rw [map_mul, mul_apply_eq_comp, hw, hu, mul_smul]

/-- The canonical `U`-linear quotient projection `U →ₗ[U] VermaModule φ`. -/
noncomputable def vermaMk : U →ₗ[U] VermaModule φ := Submodule.mkQ (vermaIdeal φ)
theorem vermaMk_surjective : Function.Surjective (vermaMk φ) := Submodule.mkQ_surjective _
theorem vermaMk_eq_iff {u w : U} : vermaMk φ u = vermaMk φ w ↔ u - w ∈ vermaIdeal φ :=
  Submodule.Quotient.eq _
@[simp] theorem vermaMk_eq_zero_iff {u : U} : vermaMk φ u = 0 ↔ u ∈ vermaIdeal φ :=
  Submodule.Quotient.mk_eq_zero _
@[simp] theorem smul_vermaMk (u w : U) : u • vermaMk φ w = vermaMk φ (u * w) :=
  (Submodule.Quotient.mk_smul _ u w).symm

/-- The canonical highest weight generator `ṽ_φ = vermaMk φ 1` of `VermaModule φ`. -/
noncomputable def vermaGenerator : VermaModule φ := vermaMk φ 1
@[simp] theorem smul_vermaGenerator (u : U) : u • vermaGenerator φ = vermaMk φ u := by
  rw [vermaGenerator, smul_vermaMk, mul_one]

/-- Elements of `borelSubalgebra B` act on `vermaGenerator φ` via `borelCharacter φ`. -/
theorem lie_borel_vermaGenerator (x : borelSubalgebra B) :
    ⁅(x : LoopVirasoro B), vermaGenerator φ⁆ = borelCharacter φ x • vermaGenerator φ := by
  rw [← vermaModule_ι_smul φ, smul_vermaGenerator, vermaGenerator, ← algebraMap_smul U,
    smul_vermaMk, mul_one, vermaMk_eq_iff]
  exact ι_sub_algebraMap_mem_vermaIdeal φ x

/-- Action of `d 0 b` on `vermaGenerator φ`. -/
@[simp] theorem lie_d_zero_vermaGenerator (b : B) :
    ⁅d 0 b, vermaGenerator φ⁆ = φ ⟨d 0 b, d_zero_mem_zeroSubalgebra b⟩ • vermaGenerator φ := by
  have h := lie_borel_vermaGenerator φ ⟨d 0 b, d_mem_borelSubalgebra le_rfl b⟩
  simpa using h

/-- Action of `c b` on `vermaGenerator φ`. -/
@[simp] theorem lie_c_vermaGenerator (b : B) :
    ⁅c b, vermaGenerator φ⁆ = φ ⟨c b, c_mem_zeroSubalgebra b⟩ • vermaGenerator φ := by
  have h := lie_borel_vermaGenerator φ ⟨c b, c_mem_borelSubalgebra b⟩
  simpa using h

/-- `posSubalgebra B` annihilates `vermaGenerator φ`. -/
theorem lie_pos_vermaGenerator {x : LoopVirasoro B} (hx : x ∈ posSubalgebra B) :
    ⁅x, vermaGenerator φ⁆ = 0 := by
  have h := lie_borel_vermaGenerator φ ⟨x, posSubalgebra_le_borelSubalgebra B hx⟩
  rwa [borelCharacter_of_mem_pos φ hx, zero_smul] at h

/-- `vermaGenerator φ` lies in the `phiD0 φ`-weight space of `VermaModule φ`. -/
theorem vermaGenerator_mem_weightSpace :
    vermaGenerator φ ∈ weightSpace B (VermaModule φ) (phiD0 φ) := by
  rw [mem_weightSpace_iff, phiD0_def]
  simp only [d₁_def, lie_d_zero_vermaGenerator]

/-- `vermaGenerator φ` spans `VermaModule φ` over `U`. -/
theorem span_vermaGenerator_eq_top : Submodule.span U {vermaGenerator φ} = ⊤ := by
  refine top_le_iff.mp fun m _ ↦ ?_
  obtain ⟨u, rfl⟩ := vermaMk_surjective φ m
  rw [← smul_vermaGenerator]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- `vermaGenerator φ` generates `VermaModule φ` as a Lie module. -/
theorem lieSpan_vermaGenerator_eq_top :
    LieSubmodule.lieSpan ℂ (LoopVirasoro B) {vermaGenerator φ} = ⊤ := by
  refine (TauCeti.UniversalEnvelopingAlgebra.lieSubmoduleOrderIso
    (vermaModule_ι_smul φ)).injective ?_
  rw [TauCeti.UniversalEnvelopingAlgebra.lieSubmoduleOrderIso_lieSpan,
    span_vermaGenerator_eq_top, OrderIso.map_top]

/-- Universal property of `VermaModule φ`: any vector `v` of weight `φ` annihilated by
`posSubalgebra B` receives a unique Lie module homomorphism from `VermaModule φ`. -/
theorem existsUnique_lieModuleHom_apply_vermaGenerator {N : Type*} [AddCommGroup N] [Module ℂ N]
    [LieRingModule (LoopVirasoro B) N] [LieModule ℂ (LoopVirasoro B) N] (v : N)
    (hzero : ∀ x : zeroSubalgebra B, ⁅(x : LoopVirasoro B), v⁆ = φ x • v)
    (hpos : ∀ x ∈ posSubalgebra B, ⁅x, v⁆ = 0) :
    ∃! f : VermaModule φ →ₗ⁅ℂ,LoopVirasoro B⁆ N, f (vermaGenerator φ) = v := by
  let _ : Module U N := TauCeti.UniversalEnvelopingAlgebra.asModule ℂ (LoopVirasoro B) N
  have _ : IsScalarTower ℂ U N :=
    TauCeti.UniversalEnvelopingAlgebra.isScalarTower_asModule ℂ (LoopVirasoro B) N
  have hN : ∀ (x : LoopVirasoro B) (n : N), (ι ℂ x : U) • n = ⁅x, n⁆ :=
    TauCeti.UniversalEnvelopingAlgebra.asModule_ι_smul ℂ (LoopVirasoro B) N
  have hM := vermaModule_ι_smul φ
  set f : U →ₗ[U] N := LinearMap.toSpanSingleton U N v
  have hf : ∀ u : U, f u = u • v := fun u ↦ by simp only [f, LinearMap.toSpanSingleton_apply]
  have hbor : ∀ x : borelSubalgebra B, ⁅(x : LoopVirasoro B), v⁆ = borelCharacter φ x • v := by
    intro x
    have hx : x.1 ∈ (zeroSubalgebra B : Submodule ℂ (LoopVirasoro B)) ⊔
        (posSubalgebra B : Submodule ℂ (LoopVirasoro B)) := by
      rw [← borelSubalgebra_toSubmodule]
      exact x.2
    obtain ⟨z, hz, p, hp, hzp⟩ := Submodule.mem_sup.mp hx
    have hxs : x = ⟨z, zeroSubalgebra_le_borelSubalgebra B hz⟩ +
        ⟨p, posSubalgebra_le_borelSubalgebra B hp⟩ := Subtype.ext hzp.symm
    have hchar : borelCharacter φ x = φ ⟨z, hz⟩ := by
      rw [hxs, map_add, borelCharacter_of_mem_zero φ ⟨z, hz⟩,
        borelCharacter_of_mem_pos φ hp, add_zero]
    rw [← hzp, add_lie, hzero ⟨z, hz⟩, hpos p hp, add_zero, hchar]
  have hker : vermaIdeal φ ≤ LinearMap.ker f := by
    rw [vermaIdeal, Submodule.span_le]
    rintro u ⟨x, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, hf, sub_smul, hN, hbor x, algebraMap_smul,
      sub_self]
  set g : VermaModule φ →ₗ[U] N := Submodule.liftQ (vermaIdeal φ) f hker
  have hg : ∀ u : U, g (vermaMk φ u) = u • v := fun u ↦ (Submodule.liftQ_apply _ _ _).trans (hf u)
  have hcoe : ⇑((TauCeti.UniversalEnvelopingAlgebra.lieModuleHomEquiv hM hN).symm g) = ⇑g :=
    TauCeti.UniversalEnvelopingAlgebra.coe_lieModuleHomEquiv_symm hM hN g
  have hval : ((TauCeti.UniversalEnvelopingAlgebra.lieModuleHomEquiv hM hN).symm g)
      (vermaGenerator φ) = v := by
    rw [hcoe, vermaGenerator, hg, one_smul]
  refine ⟨(TauCeti.UniversalEnvelopingAlgebra.lieModuleHomEquiv hM hN).symm g, hval, fun ψ hψ ↦ ?_⟩
  refine (TauCeti.UniversalEnvelopingAlgebra.lieModuleHomEquiv hM hN).injective ?_
  rw [LinearEquiv.apply_symm_apply]
  refine LinearMap.ext_on (span_vermaGenerator_eq_top φ) ?_
  rintro x rfl
  rw [TauCeti.UniversalEnvelopingAlgebra.coe_lieModuleHomEquiv, hψ, vermaGenerator, hg, one_smul]

/-- The Verma ideal `vermaIdeal φ` is proper. -/
@[simp] theorem vermaIdeal_ne_top : vermaIdeal φ ≠ ⊤ :=
  TauCeti.UniversalEnvelopingAlgebra.span_range_ι_sub_algebraMap_ne_top
    (borelSubalgebra B) (borelCharacter φ)

/-- The canonical generator `vermaGenerator φ` is nonzero. -/
@[simp] theorem vermaGenerator_ne_zero : vermaGenerator φ ≠ 0 := by
  intro h
  rw [vermaGenerator, vermaMk_eq_zero_iff] at h
  exact vermaIdeal_ne_top φ (eq_top_iff.mpr fun u _ ↦ by
    simpa using Submodule.smul_mem (vermaIdeal φ) u h)

instance : Nontrivial (VermaModule φ) :=
  ⟨⟨vermaGenerator φ, 0, vermaGenerator_ne_zero φ⟩⟩

/-- `vermaGenerator φ` is a highest weight vector of `VermaModule φ`. -/
theorem isHighestWeightVector_vermaGenerator : IsHighestWeightVector B (vermaGenerator φ) :=
  isHighestWeightVector_iff.mpr ⟨vermaGenerator_ne_zero φ,
    ⟨phiD0 φ, vermaGenerator_mem_weightSpace φ⟩, fun _ hx ↦ lie_pos_vermaGenerator φ hx⟩

/-- `VermaModule φ` is a highest weight module. -/
theorem isHighestWeightModule_vermaModule : IsHighestWeightModule B (VermaModule φ) :=
  isHighestWeightModule_iff.mpr ⟨vermaGenerator φ, isHighestWeightVector_vermaGenerator φ⟩

/-- `VermaModule φ` is a free rank-one `U(Vir_B^-)`-module via `y ↦ y • vermaGenerator φ`. -/
noncomputable def universalEnvelopingEquivVermaModule :
    UniversalEnvelopingAlgebra ℂ (negSubalgebra B) ≃ₗ[ℂ] VermaModule φ :=
  LinearEquiv.ofBijective
    (((vermaMk φ).restrictScalars ℂ).comp
      (TauCeti.UniversalEnvelopingAlgebra.map ℂ (negSubalgebra B).incl).toLinearMap)
    ⟨(injective_iff_map_eq_zero _).mpr fun y hy ↦ by
      rw [LinearMap.comp_apply, LinearMap.restrictScalars_apply, AlgHom.toLinearMap_apply,
        vermaMk_eq_zero_iff, vermaIdeal] at hy
      exact (TauCeti.UniversalEnvelopingAlgebra.map_mem_span_range_ι_sub_algebraMap_iff_of_isCompl
        (borelCharacter φ) (isCompl_negSubalgebra_borelSubalgebra B)).mp hy,
    fun m ↦ by
      obtain ⟨u, rfl⟩ := vermaMk_surjective φ m
      obtain ⟨y, hy⟩ :=
        TauCeti.UniversalEnvelopingAlgebra.exists_sub_map_mem_span_range_ι_sub_algebraMap
          (borelCharacter φ) (negSubalgebra_sup_borelSubalgebra_eq_top B) u
      rw [← vermaIdeal, ← vermaMk_eq_iff] at hy
      exact ⟨y, hy.symm⟩⟩

@[simp] theorem universalEnvelopingEquivVermaModule_apply
    (y : UniversalEnvelopingAlgebra ℂ (negSubalgebra B)) :
    universalEnvelopingEquivVermaModule φ y =
      TauCeti.UniversalEnvelopingAlgebra.map ℂ (negSubalgebra B).incl y • vermaGenerator φ := by
  rw [smul_vermaGenerator]
  exact LinearEquiv.ofBijective_apply _ _

/-- `universalEnvelopingEquivVermaModule φ` sends `1` to `vermaGenerator φ`. -/
theorem universalEnvelopingEquivVermaModule_one :
    universalEnvelopingEquivVermaModule φ 1 = vermaGenerator φ := by
  simp

/-- `universalEnvelopingEquivVermaModule φ` intertwines multiplication in `U(Vir_B^-)` with the
action on `VermaModule φ`. -/
theorem universalEnvelopingEquivVermaModule_mul
    (y z : UniversalEnvelopingAlgebra ℂ (negSubalgebra B)) :
    universalEnvelopingEquivVermaModule φ (y * z) =
      TauCeti.UniversalEnvelopingAlgebra.map ℂ (negSubalgebra B).incl y •
        universalEnvelopingEquivVermaModule φ z := by
  simp [mul_smul]

/-- Every vector in `VermaModule φ` is obtained by acting on `vermaGenerator φ` with an element
of `U(Vir_B^-)`. -/
theorem exists_u_neg_smul_vermaModule (m : VermaModule φ) :
    ∃ u : UniversalEnvelopingAlgebra ℂ (negSubalgebra B),
      TauCeti.UniversalEnvelopingAlgebra.representation ℂ (LoopVirasoro B) (VermaModule φ)
        (TauCeti.UniversalEnvelopingAlgebra.map ℂ (negSubalgebra B).incl u)
        (vermaGenerator φ) = m := by
  obtain ⟨u, rfl⟩ := (universalEnvelopingEquivVermaModule φ).surjective m
  exact ⟨u, by rw [representation_vermaModule_apply, universalEnvelopingEquivVermaModule_apply]⟩

/-! ### 3. Weight-Space Grading for Modules Generated over `U(Vir_B^-)` -/

section WeightGrading

private lemma lie_negSubalgebra_mem_weightSpace_ge {V : Type*} [AddCommGroup V] [Module ℂ V]
    [LieRingModule (LoopVirasoro B) V] [LieModule ℂ (LoopVirasoro B) V]
    {μ : ℂ} {x : LoopVirasoro B} (hx : x ∈ negSubalgebra B) {i : ℕ} {v : V}
    (hv : v ∈ weightSpace B V (μ - (i : ℂ))) :
    ⁅x, v⁆ ∈ ⨆ j : ℕ, weightSpace B V (μ - ((i + j + 1 : ℕ) : ℂ)) := by
  have hx' := mem_negSubalgebra.mp hx
  have hxsum : x = (toFinsupp x).1.sum d := by
    conv_lhs => rw [eq_sum_d_add_c x, hx'.2, c_zero, add_zero]
  rw [hxsum, Finsupp.sum, _root_.sum_lie]
  refine Submodule.sum_mem _ fun m hm ↦ ?_
  have hm_neg : m < 0 := by_contra fun h ↦
    (Finsupp.mem_support_iff.mp hm) (by rw [← modeCoeff_eq_toFinsupp]; exact hx'.1 m (by omega))
  set k : ℕ := (-m - 1).toNat
  have hmk : m = -((k + 1 : ℕ) : ℤ) := by omega
  have hmem : ⁅d m ((toFinsupp x).1 m), v⁆ ∈
      weightSpace B V (μ - ((i + k + 1 : ℕ) : ℂ)) := by
    have hwt := lie_d_mem_weightSpace (n := m) (b := (toFinsupp x).1 m) hv
    have heq : μ - (i : ℂ) + (m : ℂ) = μ - ((i + k + 1 : ℕ) : ℂ) := by
      rw [hmk]; push_cast; ring
    rwa [heq] at hwt
  exact Submodule.mem_iSup_of_mem k hmem

private lemma sub_nat_inj {μ : ℂ} {i j : ℕ} (h : μ - (i : ℂ) = μ - j) : i = j :=
  Nat.cast_injective (sub_right_inj.mp h)

private lemma lie_negSubalgebra_mem_iSup_ge {V : Type*} [AddCommGroup V] [Module ℂ V]
    [LieRingModule (LoopVirasoro B) V] [LieModule ℂ (LoopVirasoro B) V]
    (μ : ℂ) (i₀ : ℕ) {x : LoopVirasoro B} (hx : x ∈ negSubalgebra B)
    {m : V} (hm : m ∈ ⨆ j : ℕ, weightSpace B V (μ - ((i₀ + j : ℕ) : ℂ))) :
    ⁅x, m⁆ ∈ ⨆ j : ℕ, weightSpace B V (μ - ((i₀ + j : ℕ) : ℂ)) := by
  set S := ⨆ j : ℕ, weightSpace B V (μ - ((i₀ + j : ℕ) : ℂ))
  have hle : S ≤ Submodule.comap (LieModule.toEnd ℂ (LoopVirasoro B) V x) S := by
    refine iSup_le fun j w hw ↦ Submodule.mem_comap.mpr ?_
    have hmem := lie_negSubalgebra_mem_weightSpace_ge (μ := μ) hx hw
    have hle' : (⨆ k : ℕ, weightSpace B V (μ - ((i₀ + j + k + 1 : ℕ) : ℂ))) ≤ S := by
      refine iSup_le fun k ↦ ?_
      have heq : μ - ((i₀ + j + k + 1 : ℕ) : ℂ) = μ - ((i₀ + (j + k + 1) : ℕ) : ℂ) := by
        push_cast; ring
      rw [heq]
      exact le_iSup (fun r : ℕ ↦ weightSpace B V (μ - ((i₀ + r : ℕ) : ℂ))) (j + k + 1)
    exact hle' hmem
  exact Submodule.mem_comap.mp (hle hm)

private lemma weight_grading_of_exists_u_neg_smul {V : Type*} [AddCommGroup V] [Module ℂ V]
    [LieRingModule (LoopVirasoro B) V] [LieModule ℂ (LoopVirasoro B) V]
    {μ : ℂ} {v : V} (hv : v ∈ weightSpace B V μ)
    (hgen : ∀ w : V, ∃ u : UniversalEnvelopingAlgebra ℂ (negSubalgebra B),
      TauCeti.UniversalEnvelopingAlgebra.representation ℂ (LoopVirasoro B) V
        (TauCeti.UniversalEnvelopingAlgebra.map ℂ (negSubalgebra B).incl u) v = w) :
    (⨆ i : ℕ, weightSpace B V (μ - i) = ⊤) ∧
      (∀ ν : ℂ, (∀ i : ℕ, ν ≠ μ - i) → weightSpace B V ν = ⊥) ∧
      (weightSpace B V μ = Submodule.span ℂ {v}) := by
  set S₀ : Submodule ℂ V := Submodule.span ℂ {v}
  set Spos : Submodule ℂ V := ⨆ j : ℕ, weightSpace B V (μ - ((1 + j : ℕ) : ℂ))
  set S : Submodule ℂ V := S₀ ⊔ Spos
  have hS₀_le : S₀ ≤ weightSpace B V μ := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv)
  have hS_stab : ∀ x ∈ negSubalgebra B, ∀ m ∈ S, ⁅x, m⁆ ∈ S := by
    intro x hx m hm
    obtain ⟨m₀, hm₀, mpos, hmpos, rfl⟩ := Submodule.mem_sup.mp hm
    rw [lie_add]
    refine add_mem (Submodule.mem_sup_right ?_)
      (Submodule.mem_sup_right (lie_negSubalgebra_mem_iSup_ge μ 1 hx hmpos))
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hm₀
    rw [lie_smul]
    refine Submodule.smul_mem _ r ?_
    have hv0 : v ∈ weightSpace B V (μ - ((0 : ℕ) : ℂ)) := by simpa using hv
    have hmem := lie_negSubalgebra_mem_weightSpace_ge (μ := μ) hx hv0
    have hle' : (⨆ j : ℕ, weightSpace B V (μ - ((0 + j + 1 : ℕ) : ℂ))) ≤ Spos := by
      refine iSup_le fun j ↦ ?_
      rw [zero_add, add_comm j 1]
      exact le_iSup (fun k : ℕ ↦ weightSpace B V (μ - ((1 + k : ℕ) : ℂ))) j
    exact hle' hmem
  have hS_rep : ∀ u : UniversalEnvelopingAlgebra ℂ (negSubalgebra B), ∀ m ∈ S,
      TauCeti.UniversalEnvelopingAlgebra.representation ℂ (LoopVirasoro B) V
        (TauCeti.UniversalEnvelopingAlgebra.map ℂ (negSubalgebra B).incl u) m ∈ S := by
    intro u
    induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
    | ι x =>
      intro m hm
      rw [TauCeti.UniversalEnvelopingAlgebra.map_ι,
        TauCeti.UniversalEnvelopingAlgebra.representation_ι_apply]
      exact hS_stab x.1 x.2 m hm
    | algebraMap r =>
      intro m hm
      rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply]
      exact S.smul_mem r hm
    | add a b ha hb =>
      intro m hm; rw [map_add, map_add, LinearMap.add_apply]; exact S.add_mem (ha m hm) (hb m hm)
    | mul a b ha hb =>
      intro m hm; rw [map_mul, map_mul, mul_apply_eq_comp]; exact ha _ (hb m hm)
  have hS_top : S = ⊤ := by
    rw [eq_top_iff]; intro w _; obtain ⟨u, rfl⟩ := hgen w
    exact hS_rep u v (Submodule.mem_sup_left (Submodule.mem_span_singleton_self v))
  have hiSup_top : ⨆ i : ℕ, weightSpace B V (μ - i) = ⊤ := by
    refine eq_top_iff.mpr (hS_top ▸ sup_le ?_ (iSup_le fun i ↦ ?_))
    · exact hS₀_le.trans (le_iSup (fun i : ℕ ↦ weightSpace B V (μ - i)) 0 |>.trans' (by simp))
    · rw [add_comm 1 i]; exact le_iSup (fun k : ℕ ↦ weightSpace B V (μ - k)) (i + 1)
  have hbot : ∀ ν : ℂ, (∀ i : ℕ, ν ≠ μ - i) → weightSpace B V ν = ⊥ := by
    intro ν hν
    have hle : (⨆ i : ℕ, weightSpace B V (μ - i)) ≤ ⨆ ρ ≠ ν, weightSpace B V ρ :=
      iSup_le fun i ↦ le_iSup₂ (f := fun ρ (_ : ρ ≠ ν) ↦ weightSpace B V ρ) (μ - i) (hν i).symm
    have htop : (⊤ : Submodule ℂ V) ≤ ⨆ ρ ≠ ν, weightSpace B V ρ := hiSup_top ▸ hle
    have hdisj : Disjoint (weightSpace B V ν) (⨆ ρ ≠ ν, weightSpace B V ρ) :=
      iSupIndep_weightSpace B V ν
    rw [eq_bot_iff]
    exact le_trans (le_inf le_rfl (le_top.trans htop)) (disjoint_iff.mp hdisj).le
  have htop_line : weightSpace B V μ = S₀ := by
    refine le_antisymm (fun w hw ↦ ?_) hS₀_le
    obtain ⟨w₀, hw₀, wpos, hwpos, rfl⟩ := Submodule.mem_sup.mp (hS_top ▸ Submodule.mem_top (x := w))
    have hwpos_wt : wpos ∈ weightSpace B V μ := by simpa using sub_mem hw (hS₀_le hw₀)
    have hSpos_le : Spos ≤ ⨆ ρ ≠ μ, weightSpace B V ρ := by
      refine iSup_le fun i ↦ le_iSup₂ (f := fun ρ (_ : ρ ≠ μ) ↦ weightSpace B V ρ)
        (μ - ((1 + i : ℕ) : ℂ)) ?_
      intro heq; rw [sub_eq_self] at heq; exact Nat.cast_ne_zero.mpr (by omega) heq
    have hwpos0 : wpos = 0 := (Submodule.mem_bot ℂ).mp
      ((disjoint_iff.mp (iSupIndep_weightSpace B V μ)).le ⟨hwpos_wt, hSpos_le hwpos⟩)
    simpa [hwpos0] using hw₀
  exact ⟨hiSup_top, hbot, htop_line⟩

end WeightGrading

/-- The weight spaces `phiD0 φ - i` (`i : ℕ`) span `VermaModule φ`. -/
theorem iSup_weightSpace_vermaModule :
    ⨆ i : ℕ, weightSpace B (VermaModule φ) (phiD0 φ - i) = ⊤ :=
  (weight_grading_of_exists_u_neg_smul (vermaGenerator_mem_weightSpace φ)
    (exists_u_neg_smul_vermaModule φ)).1

/-- `VermaModule φ` is a weight module. -/
theorem isWeightModule_vermaModule : IsWeightModule B (VermaModule φ) :=
  isWeightModule_iff.mpr <| eq_top_iff.mpr ((iSup_weightSpace_vermaModule φ).ge.trans
    (iSup_le fun i ↦ le_iSup (weightSpace B (VermaModule φ)) (phiD0 φ - i)))

/-- `VermaModule φ` decomposes internally as the `ℕ`-indexed direct sum of its weight spaces
`phiD0 φ - i`. -/
theorem isInternal_weightSpace_vermaModule_nat :
    DirectSum.IsInternal (fun i : ℕ ↦ weightSpace B (VermaModule φ) (phiD0 φ - i)) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_
    (iSup_weightSpace_vermaModule φ)
  exact (iSupIndep_weightSpace B (VermaModule φ)).comp fun _ _ h ↦ sub_nat_inj h

/-- Any weight space of `VermaModule φ` at a scalar not of the form `phiD0 φ - i` (`i : ℕ`) is
trivial. -/
theorem weightSpace_vermaModule_eq_bot_of_not_sub_nat {μ : ℂ} (h : ∀ i : ℕ, μ ≠ phiD0 φ - i) :
    weightSpace B (VermaModule φ) μ = ⊥ :=
  (weight_grading_of_exists_u_neg_smul (vermaGenerator_mem_weightSpace φ)
    (exists_u_neg_smul_vermaModule φ)).2.1 μ h

/-- The top weight space `phiD0 φ` of `VermaModule φ` is the `ℂ`-line spanned by
`vermaGenerator φ`. -/
theorem weightSpace_vermaModule_top :
    weightSpace B (VermaModule φ) (phiD0 φ) = Submodule.span ℂ {vermaGenerator φ} :=
  (weight_grading_of_exists_u_neg_smul (vermaGenerator_mem_weightSpace φ)
    (exists_u_neg_smul_vermaModule φ)).2.2

/-! ### 4. Maximal Proper Submodule N(φ) and Irreducible Quotient V(φ) -/

/-- The maximal proper Lie submodule `N(φ)` of `VermaModule φ`, defined as the supremum of all
proper Lie submodules. -/
noncomputable def maximalSubmodule : LieSubmodule ℂ (LoopVirasoro B) (VermaModule φ) :=
  sSup {N : LieSubmodule ℂ (LoopVirasoro B) (VermaModule φ) | N ≠ ⊤}

private lemma le_iSup_weightSpace_succ_of_ne_top
    {N : LieSubmodule ℂ (LoopVirasoro B) (VermaModule φ)} (hN : N ≠ ⊤) :
    (N : Submodule ℂ (VermaModule φ)) ≤
      ⨆ i : ℕ, weightSpace B (VermaModule φ) (phiD0 φ - ((i + 1 : ℕ) : ℂ)) := by
  classical
  have hvN : vermaGenerator φ ∉ N :=
    (TauCeti.notMem_iff_ne_top_of_lieSpan_eq_top (lieSpan_vermaGenerator_eq_top φ)).mpr hN
  intro m hmN
  have hm_sum : m ∈ ⨆ i : ℕ, weightSpace B (VermaModule φ) (phiD0 φ - i) := by
    rw [iSup_weightSpace_vermaModule]; trivial
  obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.mp hm_sum
  obtain ⟨g, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).mp hs
  let f : ℂ → VermaModule φ := fun μ ↦
    ∑ i ∈ s, if phiD0 φ - (i : ℂ) = μ then (g i : VermaModule φ) else 0
  have hf_at : ∀ i ∈ s, f (phiD0 φ - (i : ℂ)) = (g i : VermaModule φ) := by
    intro i hi
    dsimp only [f]
    refine (Finset.sum_eq_single i (fun j _ hj ↦ ?_) (fun hni ↦ absurd hi hni)).trans (by simp)
    have hne : phiD0 φ - (j : ℂ) ≠ phiD0 φ - (i : ℂ) := fun h ↦ hj (sub_nat_inj h)
    simp [hne]
  have hf_wt : ∀ μ ∈ s.image (fun i : ℕ ↦ phiD0 φ - (i : ℂ)),
      f μ ∈ weightSpace B (VermaModule φ) μ := by
    intro μ hμ; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hμ; rw [hf_at i hi]; exact (g i).2
  have hf_sum : ∑ μ ∈ s.image (fun i : ℕ ↦ phiD0 φ - (i : ℂ)), f μ =
      ∑ i ∈ s, (g i : VermaModule φ) := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ sub_nat_inj h)]
    exact Finset.sum_congr rfl fun i hi ↦ hf_at i hi
  rw [← hf_sum] at hmN
  have hcomp := mem_weightSpace_component_of_mem_lieSubmodule N hf_wt hmN
  rw [← hf_sum]
  refine Submodule.sum_mem _ fun μ hμ ↦ ?_
  rcases eq_or_ne μ (phiD0 φ) with rfl | hne
  · have htop_mem : f (phiD0 φ) ∈ weightSpace B (VermaModule φ) (phiD0 φ) := hf_wt _ hμ
    rw [weightSpace_vermaModule_top, Submodule.mem_span_singleton] at htop_mem
    obtain ⟨c, hc⟩ := htop_mem
    have hc0 : c = 0 := by
      by_contra hne0
      have hmemN := hcomp (phiD0 φ) hμ
      rw [← hc] at hmemN
      exact hvN (by simpa [hne0, smul_smul] using N.smul_mem c⁻¹ hmemN)
    simp [← hc, hc0]
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hμ
    have hi0 : i ≠ 0 := by rintro rfl; exact hne (by simp)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
    exact Submodule.mem_iSup_of_mem j (hf_wt _ hμ)

/-- `vermaGenerator φ` does not belong to `maximalSubmodule φ`. -/
theorem vermaGenerator_notMem_maximalSubmodule : vermaGenerator φ ∉ maximalSubmodule φ := by
  intro hmem
  have hle : (maximalSubmodule φ : Submodule ℂ (VermaModule φ)) ≤
      ⨆ i : ℕ, weightSpace B (VermaModule φ) (phiD0 φ - ((i + 1 : ℕ) : ℂ)) := by
    rw [maximalSubmodule, LieSubmodule.sSup_toSubmodule]
    refine sSup_le ?_
    rintro _ ⟨N, hN, rfl⟩
    exact le_iSup_weightSpace_succ_of_ne_top φ hN
  have hle_ne : (⨆ i : ℕ, weightSpace B (VermaModule φ) (phiD0 φ - ((i + 1 : ℕ) : ℂ))) ≤
      ⨆ μ ≠ phiD0 φ, weightSpace B (VermaModule φ) μ := by
    refine iSup_le fun i ↦ le_iSup₂ (f := fun μ (_ : μ ≠ phiD0 φ) ↦
      weightSpace B (VermaModule φ) μ) (phiD0 φ - ((i + 1 : ℕ) : ℂ)) ?_
    intro heq
    rw [sub_eq_self] at heq
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i) heq
  have hdisj : Disjoint (weightSpace B (VermaModule φ) (phiD0 φ))
      (⨆ μ ≠ phiD0 φ, weightSpace B (VermaModule φ) μ) :=
    iSupIndep_weightSpace B (VermaModule φ) (phiD0 φ)
  have hv0 : vermaGenerator φ = 0 := (Submodule.mem_bot ℂ).mp
    ((disjoint_iff.mp hdisj).le ⟨vermaGenerator_mem_weightSpace φ, hle_ne (hle hmem)⟩)
  exact vermaGenerator_ne_zero φ hv0

/-- `maximalSubmodule φ` is proper. -/
theorem maximalSubmodule_ne_top : maximalSubmodule φ ≠ ⊤ :=
  fun h ↦ vermaGenerator_notMem_maximalSubmodule φ (h ▸ LieSubmodule.mem_top _)

/-- `maximalSubmodule φ` is the greatest proper Lie submodule of `VermaModule φ`. -/
theorem isGreatest_maximalSubmodule :
    IsGreatest {N : LieSubmodule ℂ (LoopVirasoro B) (VermaModule φ) | N ≠ ⊤}
      (maximalSubmodule φ) :=
  ⟨maximalSubmodule_ne_top φ, fun _ hN ↦ le_sSup hN⟩

/-- An element of `VermaModule φ` belongs to `maximalSubmodule φ` if and only if the Lie
submodule it generates is proper. -/
theorem mem_maximalSubmodule_iff {m : VermaModule φ} :
    m ∈ maximalSubmodule φ ↔ LieSubmodule.lieSpan ℂ (LoopVirasoro B) {m} ≠ ⊤ := by
  refine ⟨fun hm htop ↦ maximalSubmodule_ne_top φ ?_, fun hne ↦ ?_⟩
  · rw [eq_top_iff, ← htop, LieSubmodule.lieSpan_le]
    exact Set.singleton_subset_iff.mpr hm
  · have hle : LieSubmodule.lieSpan ℂ (LoopVirasoro B) {m} ≤ maximalSubmodule φ := le_sSup hne
    exact hle (LieSubmodule.subset_lieSpan rfl)

/-- A Lie submodule of `VermaModule φ` is contained in `maximalSubmodule φ` if and only if it is
proper. -/
theorem le_maximalSubmodule_iff {N : LieSubmodule ℂ (LoopVirasoro B) (VermaModule φ)} :
    N ≤ maximalSubmodule φ ↔ N ≠ ⊤ :=
  ⟨fun hle htop ↦ maximalSubmodule_ne_top φ (top_le_iff.mp (htop ▸ hle)),
    fun hN ↦ (isGreatest_maximalSubmodule φ).2 hN⟩

/-- `maximalSubmodule φ` is a coatom of the lattice of Lie submodules of `VermaModule φ`. -/
theorem isCoatom_maximalSubmodule : IsCoatom (maximalSubmodule φ) :=
  ⟨maximalSubmodule_ne_top φ, fun _ hlt ↦
    by_contra fun hne ↦ absurd ((isGreatest_maximalSubmodule φ).2 hne) (not_le_of_gt hlt)⟩

/-- The unique irreducible highest weight module `V(φ) = M(φ) ⧸ N(φ)`. -/
def IrreducibleHighestWeight : Type _ :=
  VermaModule φ ⧸ maximalSubmodule φ

noncomputable instance : AddCommGroup (IrreducibleHighestWeight φ) :=
  inferInstanceAs (AddCommGroup (VermaModule φ ⧸ maximalSubmodule φ))
noncomputable instance : Module ℂ (IrreducibleHighestWeight φ) :=
  inferInstanceAs (Module ℂ (VermaModule φ ⧸ maximalSubmodule φ))
noncomputable instance : LieRingModule (LoopVirasoro B) (IrreducibleHighestWeight φ) :=
  inferInstanceAs (LieRingModule (LoopVirasoro B) (VermaModule φ ⧸ maximalSubmodule φ))
noncomputable instance : LieModule ℂ (LoopVirasoro B) (IrreducibleHighestWeight φ) :=
  inferInstanceAs (LieModule ℂ (LoopVirasoro B) (VermaModule φ ⧸ maximalSubmodule φ))

/-- The canonical Lie module quotient projection `M(φ) →ₗ⁅ℂ,LoopVirasoro B⁆ V(φ)`. -/
noncomputable def irreducibleMk :
    VermaModule φ →ₗ⁅ℂ,LoopVirasoro B⁆ IrreducibleHighestWeight φ :=
  LieSubmodule.Quotient.mk' (maximalSubmodule φ)
theorem irreducibleMk_surjective : Function.Surjective (irreducibleMk φ) :=
  fun q ↦ LieSubmodule.Quotient.surjective_mk' _ q

/-- The canonical highest weight vector `v_φ = irreducibleMk φ (vermaGenerator φ)` of `V(φ)`. -/
noncomputable def highestWeightVec : IrreducibleHighestWeight φ :=
  irreducibleMk φ (vermaGenerator φ)
@[simp] theorem irreducibleMk_vermaGenerator :
    irreducibleMk φ (vermaGenerator φ) = highestWeightVec φ := by rfl

/-- `IrreducibleHighestWeight φ` is an irreducible `LoopVirasoro B`-module. -/
theorem isIrreducible_irreducibleHighestWeight :
    LieModule.IsIrreducible ℂ (LoopVirasoro B) (IrreducibleHighestWeight φ) :=
  TauCeti.isIrreducible_quotient_iff_isCoatom.mpr (isCoatom_maximalSubmodule φ)
instance : LieModule.IsIrreducible ℂ (LoopVirasoro B) (IrreducibleHighestWeight φ) :=
  isIrreducible_irreducibleHighestWeight φ

@[simp] theorem highestWeightVec_ne_zero : highestWeightVec φ ≠ 0 := by
  rw [← irreducibleMk_vermaGenerator, irreducibleMk]
  change LieSubmodule.Quotient.mk' (maximalSubmodule φ) (vermaGenerator φ) ≠ 0
  rw [Ne, LieSubmodule.Quotient.mk_eq_zero]
  exact vermaGenerator_notMem_maximalSubmodule φ
instance : Nontrivial (IrreducibleHighestWeight φ) :=
  ⟨⟨highestWeightVec φ, 0, highestWeightVec_ne_zero φ⟩⟩

@[simp] theorem lie_d_zero_highestWeightVec (b : B) :
    ⁅d 0 b, highestWeightVec φ⁆ = φ ⟨d 0 b, d_zero_mem_zeroSubalgebra b⟩ • highestWeightVec φ := by
  rw [← irreducibleMk_vermaGenerator, ← (irreducibleMk φ).map_lie, lie_d_zero_vermaGenerator,
    map_smul]

@[simp] theorem lie_c_highestWeightVec (b : B) :
    ⁅c b, highestWeightVec φ⁆ = φ ⟨c b, c_mem_zeroSubalgebra b⟩ • highestWeightVec φ := by
  rw [← irreducibleMk_vermaGenerator, ← (irreducibleMk φ).map_lie, lie_c_vermaGenerator, map_smul]

/-- `posSubalgebra B` annihilates `highestWeightVec φ`. -/
theorem lie_pos_highestWeightVec {x : LoopVirasoro B} (hx : x ∈ posSubalgebra B) :
    ⁅x, highestWeightVec φ⁆ = 0 := by
  rw [← irreducibleMk_vermaGenerator, ← (irreducibleMk φ).map_lie,
    lie_pos_vermaGenerator φ hx, map_zero]

/-- `highestWeightVec φ` lies in the `phiD0 φ`-weight space of `IrreducibleHighestWeight φ`. -/
theorem highestWeightVec_mem_weightSpace :
    highestWeightVec φ ∈ weightSpace B (IrreducibleHighestWeight φ) (phiD0 φ) :=
  lieModuleHom_map_mem_weightSpace (irreducibleMk φ) (vermaGenerator_mem_weightSpace φ)

/-- `highestWeightVec φ` generates `IrreducibleHighestWeight φ`. -/
theorem lieSpan_highestWeightVec_eq_top :
    LieSubmodule.lieSpan ℂ (LoopVirasoro B) {highestWeightVec φ} = ⊤ :=
  TauCeti.lieSpan_singleton_eq_top_of_ne_zero (highestWeightVec_ne_zero φ)

/-- `highestWeightVec φ` is a highest weight vector of `IrreducibleHighestWeight φ`. -/
theorem isHighestWeightVector_highestWeightVec :
    IsHighestWeightVector B (highestWeightVec φ) :=
  isHighestWeightVector_iff.mpr ⟨highestWeightVec_ne_zero φ,
    ⟨phiD0 φ, highestWeightVec_mem_weightSpace φ⟩, fun _ hx ↦ lie_pos_highestWeightVec φ hx⟩

/-- `IrreducibleHighestWeight φ` is a highest weight module. -/
theorem isHighestWeightModule_irreducibleHighestWeight :
    IsHighestWeightModule B (IrreducibleHighestWeight φ) :=
  isHighestWeightModule_iff.mpr ⟨highestWeightVec φ, isHighestWeightVector_highestWeightVec φ⟩

/-- Every element of `IrreducibleHighestWeight φ` has the form `u • highestWeightVec φ` for
some `u : U(Vir_B^-)`. -/
theorem exists_u_neg_smul_highestWeightVec (x : IrreducibleHighestWeight φ) :
    ∃ u : UniversalEnvelopingAlgebra ℂ (negSubalgebra B),
      TauCeti.UniversalEnvelopingAlgebra.representation ℂ (LoopVirasoro B)
        (IrreducibleHighestWeight φ)
        (TauCeti.UniversalEnvelopingAlgebra.map ℂ (negSubalgebra B).incl u)
        (highestWeightVec φ) = x := by
  obtain ⟨m, rfl⟩ := irreducibleMk_surjective φ x
  obtain ⟨u, rfl⟩ := exists_u_neg_smul_vermaModule φ m
  exact ⟨u, (TauCeti.UniversalEnvelopingAlgebra.map_representation ℂ (LoopVirasoro B)
    (VermaModule φ) (IrreducibleHighestWeight φ) (irreducibleMk φ) _ _).symm⟩

/-- The weight spaces `phiD0 φ - i` (`i : ℕ`) span `IrreducibleHighestWeight φ`. -/
theorem iSup_weightSpace_irreducibleHighestWeight :
    ⨆ i : ℕ, weightSpace B (IrreducibleHighestWeight φ) (phiD0 φ - i) = ⊤ :=
  (weight_grading_of_exists_u_neg_smul (highestWeightVec_mem_weightSpace φ)
    (exists_u_neg_smul_highestWeightVec φ)).1

/-- `IrreducibleHighestWeight φ` is a weight module. -/
theorem isWeightModule_irreducibleHighestWeight :
    IsWeightModule B (IrreducibleHighestWeight φ) :=
  isWeightModule_iff.mpr <| eq_top_iff.mpr
    ((iSup_weightSpace_irreducibleHighestWeight φ).ge.trans
      (iSup_le fun i ↦ le_iSup (weightSpace B (IrreducibleHighestWeight φ)) (phiD0 φ - i)))

/-- `IrreducibleHighestWeight φ` decomposes internally as the `ℕ`-indexed direct sum of its
weight spaces `phiD0 φ - i`. -/
theorem isInternal_weightSpace_irreducibleHighestWeight_nat :
    DirectSum.IsInternal
      (fun i : ℕ ↦ weightSpace B (IrreducibleHighestWeight φ) (phiD0 φ - i)) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_
    (iSup_weightSpace_irreducibleHighestWeight φ)
  exact (iSupIndep_weightSpace B (IrreducibleHighestWeight φ)).comp fun _ _ h ↦ sub_nat_inj h

/-- Any weight space of `IrreducibleHighestWeight φ` at a scalar not of the form `phiD0 φ - i`
(`i : ℕ`) is trivial. -/
theorem weightSpace_irreducibleHighestWeight_eq_bot_of_not_sub_nat {μ : ℂ}
    (h : ∀ i : ℕ, μ ≠ phiD0 φ - i) :
    weightSpace B (IrreducibleHighestWeight φ) μ = ⊥ :=
  (weight_grading_of_exists_u_neg_smul (highestWeightVec_mem_weightSpace φ)
    (exists_u_neg_smul_highestWeightVec φ)).2.1 μ h

/-- The top weight space `phiD0 φ` of `IrreducibleHighestWeight φ` is the `ℂ`-line spanned by
`highestWeightVec φ`. -/
theorem weightSpace_irreducibleHighestWeight_zero :
    weightSpace B (IrreducibleHighestWeight φ) (phiD0 φ) =
      Submodule.span ℂ {highestWeightVec φ} :=
  (weight_grading_of_exists_u_neg_smul (highestWeightVec_mem_weightSpace φ)
    (exists_u_neg_smul_highestWeightVec φ)).2.2

/-- In `IrreducibleHighestWeight φ`, no nonzero weight vector of strictly lower level `i > 0`
can be annihilated by all `d 1 b` and `d 2 b`. -/
theorem eq_zero_of_mem_weightSpace_of_pos_eq_zero {i : ℕ} (hi : i ≠ 0)
    {x : IrreducibleHighestWeight φ}
    (hx : x ∈ weightSpace B (IrreducibleHighestWeight φ) (phiD0 φ - i))
    (hpos : ∀ b : B, ⁅d 1 b, x⁆ = 0 ∧ ⁅d 2 b, x⁆ = 0) : x = 0 := by
  by_contra hx0
  have hpos_all : ∀ y ∈ posSubalgebra B, ⁅y, x⁆ = 0 :=
    (isHighestWeightVector_iff.mp
      (isHighestWeightVector_iff_d_one_two.mpr ⟨hx0, ⟨phiD0 φ - i, hx⟩, hpos⟩)).2.2
  let P : Submodule ℂ (IrreducibleHighestWeight φ) :=
    { carrier := {m ∈ weightSpace B (IrreducibleHighestWeight φ) (phiD0 φ - i) |
        ∀ y ∈ posSubalgebra B, ⁅y, m⁆ = 0}
      zero_mem' := ⟨zero_mem _, fun _ _ ↦ lie_zero _⟩
      add_mem' := fun ha hb ↦ ⟨add_mem ha.1 hb.1, fun y hy ↦ by
        rw [lie_add, ha.2 y hy, hb.2 y hy, add_zero]⟩
      smul_mem' := fun r a ha ↦ ⟨Submodule.smul_mem _ r ha.1, fun y hy ↦ by
        rw [lie_smul, ha.2 y hy, smul_zero]⟩ }
  have hP_bor : ∀ z ∈ borelSubalgebra B, ∀ m ∈ P, ⁅z, m⁆ ∈ P := by
    intro z hz m hm
    have hz' : z ∈ (zeroSubalgebra B : Submodule ℂ (LoopVirasoro B)) ⊔
        (posSubalgebra B : Submodule ℂ (LoopVirasoro B)) := by
      rw [← borelSubalgebra_toSubmodule]; exact hz
    obtain ⟨z₀, hz₀, zPos, hzPos, rfl⟩ := Submodule.mem_sup.mp hz'
    rw [add_lie, hm.2 zPos hzPos, add_zero]
    refine ⟨lie_zeroSubalgebra_mem_weightSpace hz₀ hm.1, fun y hy ↦ ?_⟩
    rw [LieRingModule.leibniz_lie, hm.2 y hy, lie_zero, add_zero]
    exact hm.2 _ (bracket_borel_mem_pos (posSubalgebra_le_borelSubalgebra B hy)
      (zeroSubalgebra_le_borelSubalgebra B hz₀))
  let W₀ : LieSubmodule ℂ (negSubalgebra B) (IrreducibleHighestWeight φ) :=
    LieSubmodule.lieSpan ℂ (negSubalgebra B) (P : Set (IrreducibleHighestWeight φ))
  have hW₀_bor : ∀ m ∈ W₀, ∀ z ∈ borelSubalgebra B, ⁅z, m⁆ ∈ W₀ := by
    intro m hm
    induction hm using LieSubmodule.lieSpan_induction with
    | mem y hy => exact fun z hz ↦ LieSubmodule.subset_lieSpan (hP_bor z hz y hy)
    | zero => intro _ _; rw [lie_zero]; exact zero_mem _
    | add _ _ _ _ ha hb => intro z hz; rw [lie_add]; exact add_mem (ha z hz) (hb z hz)
    | smul r _ _ ha => intro z hz; rw [lie_smul]; exact Submodule.smul_mem _ r (ha z hz)
    | lie f y hy ih =>
      intro z hz
      rw [LieSubalgebra.coe_bracket_of_module, LieRingModule.leibniz_lie]
      refine add_mem ?_ (LieSubmodule.lie_mem _ (x := f) (ih z hz))
      have hsplit : ⁅z, (f : LoopVirasoro B)⁆ ∈
          (negSubalgebra B : Submodule ℂ (LoopVirasoro B)) ⊔
            (borelSubalgebra B : Submodule ℂ (LoopVirasoro B)) := by
        rw [negSubalgebra_sup_borelSubalgebra_eq_top]; trivial
      obtain ⟨g, hg, w, hw, hgw⟩ := Submodule.mem_sup.mp hsplit
      rw [← hgw, add_lie]
      exact add_mem (LieSubmodule.lie_mem _ (x := (⟨g, hg⟩ : negSubalgebra B)) hy) (ih w hw)
  let W : LieSubmodule ℂ (LoopVirasoro B) (IrreducibleHighestWeight φ) :=
    { toSubmodule := (W₀ : Submodule ℂ (IrreducibleHighestWeight φ))
      lie_mem := fun {z m} hm ↦ by
        have hsplit : z ∈ (negSubalgebra B : Submodule ℂ (LoopVirasoro B)) ⊔
            (borelSubalgebra B : Submodule ℂ (LoopVirasoro B)) := by
          rw [negSubalgebra_sup_borelSubalgebra_eq_top]; trivial
        obtain ⟨g, hg, w, hw, rfl⟩ := Submodule.mem_sup.mp hsplit
        rw [add_lie]
        exact add_mem (W₀.lie_mem (x := (⟨g, hg⟩ : negSubalgebra B)) hm) (hW₀_bor m hm w hw) }
  let S_ge : Submodule ℂ (IrreducibleHighestWeight φ) :=
    ⨆ j : ℕ, weightSpace B (IrreducibleHighestWeight φ) (phiD0 φ - ((i + j : ℕ) : ℂ))
  have hW_le : (W : Submodule ℂ (IrreducibleHighestWeight φ)) ≤ S_ge := by
    let S_neg : LieSubmodule ℂ (negSubalgebra B) (IrreducibleHighestWeight φ) :=
      { toSubmodule := S_ge
        lie_mem := fun {f m} hm ↦ lie_negSubalgebra_mem_iSup_ge (phiD0 φ) i f.2 hm }
    refine (LieSubmodule.lieSpan_le (N := S_neg)).mpr ?_
    intro m hm
    exact Submodule.mem_iSup_of_mem 0 (by simpa using hm.1)
  have hW_ne_bot : W ≠ ⊥ := by
    intro hbot
    have hxW : x ∈ W := LieSubmodule.subset_lieSpan ⟨hx, hpos_all⟩
    rw [hbot] at hxW
    exact hx0 hxW
  have : Nontrivial W := (LieSubmodule.nontrivial_iff_ne_bot _ _ _).mpr hW_ne_bot
  have hW_top : W = ⊤ :=
    LieSubmodule.eq_top_of_isIrreducible ℂ (LoopVirasoro B) (IrreducibleHighestWeight φ) W
  have hv_S : highestWeightVec φ ∈ S_ge := hW_le (hW_top ▸ LieSubmodule.mem_top _)
  have hS_le_ne : S_ge ≤ ⨆ μ ≠ phiD0 φ, weightSpace B (IrreducibleHighestWeight φ) μ := by
    refine iSup_le fun j ↦ le_iSup₂ (f := fun μ (_ : μ ≠ phiD0 φ) ↦
      weightSpace B (IrreducibleHighestWeight φ) μ) (phiD0 φ - ((i + j : ℕ) : ℂ)) ?_
    intro heq; rw [sub_eq_self] at heq; have hij0 : i + j = 0 := Nat.cast_eq_zero.mp heq; omega
  have hdisj : Disjoint (weightSpace B (IrreducibleHighestWeight φ) (phiD0 φ))
      (⨆ μ ≠ phiD0 φ, weightSpace B (IrreducibleHighestWeight φ) μ) :=
    iSupIndep_weightSpace B (IrreducibleHighestWeight φ) (phiD0 φ)
  have hv0 : highestWeightVec φ = 0 := (Submodule.mem_bot ℂ).mp
    ((disjoint_iff.mp hdisj).le ⟨highestWeightVec_mem_weightSpace φ, hS_le_ne hv_S⟩)
  exact highestWeightVec_ne_zero φ hv0

/-- Acting on a level-`i` weight vector of `IrreducibleHighestWeight φ` by `d n b` with `n > i`
yields `0`. -/
theorem lie_d_eq_zero_of_gt_level {i : ℕ} {n : ℤ} (hn : (i : ℤ) < n) (b : B)
    {x : IrreducibleHighestWeight φ}
    (hx : x ∈ weightSpace B (IrreducibleHighestWeight φ) (phiD0 φ - i)) :
    ⁅d n b, x⁆ = 0 := by
  have hwt : ⁅d n b, x⁆ ∈ weightSpace B (IrreducibleHighestWeight φ) (phiD0 φ - i + n) :=
    lie_d_mem_weightSpace hx
  have hbot : weightSpace B (IrreducibleHighestWeight φ) (phiD0 φ - i + n) = ⊥ := by
    refine weightSpace_irreducibleHighestWeight_eq_bot_of_not_sub_nat φ fun j heq ↦ ?_
    have hC : ((n - i + j : ℤ) : ℂ) = 0 := by
      push_cast
      have h1 : (n : ℂ) - i + j = (phiD0 φ - i + n) - (phiD0 φ - j) := by ring
      rw [h1, heq, sub_self]
    have h0 : n - i + j = 0 := Int.cast_eq_zero.mp hC
    omega
  rw [hbot] at hwt
  exact (Submodule.mem_bot ℂ).mp hwt

end Verma

end Papers.arxiv_2112_13525
