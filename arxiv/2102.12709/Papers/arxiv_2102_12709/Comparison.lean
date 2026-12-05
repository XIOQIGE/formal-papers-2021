module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valeriy Bardakov, Mahender Singh, "A Wells
   type exact sequence for non-degenerate unitary solutions of the Yang--Baxter equation",
   arXiv:2102.12709, https://arxiv.org/abs/2102.12709. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12709.WellsSequence
public import Papers.arxiv_2102_12709.GroupWells

import Mathlib.Tactic.Abel

/-!
# Comparison of Wells Exact Sequences, Dynamical Extension Specialization, and Counterexamples

Formalization of Theorem 6.1 (comparison of the linear cycle set Wells exact sequence with the
abelian-group Wells exact sequence via the forgetful functor $\mathcal{F} : \mathcal{L} \to
\mathcal{A}$), the Section 7 remark recovering $X \oplus_{f, g} A$ as a dynamical extension,
counterexamples to the literal decoupled stabilizer notation in Corollary 4.7, and concrete
non-split nontrivial extension witnesses over `ZMod4LinearCycleSet` from Bardakov--Singh,
*A Wells type exact sequence for non-degenerate unitary solutions of the Yang--Baxter equation*,
under standard Lean axioms.

## Main declarations

- `cocycleExtToAddCocycleExt`, `forgetfulCocycleExtIso`: additive isomorphism between the
  underlying abelian group of $X \oplus_{f, g} A$ and $X \times_g A$.
- `z1nToAddMonoidHom`, `autAToAddAutA`, `autProdToAddGroupAutProd`: the three vertical inclusion
  homomorphisms in Theorem 6.1, each proved injective.
- `lambdaHom_smul`: equivariance of $\Lambda : \mathrm{H}_N^2(X; A) \to
  \mathbf{H}_{\mathrm{sym}}^2((X, +); A)$ under the automorphism actions.
- `wells_comparison_square_one`, `wells_comparison_square_two`,
  `wells_comparison_square_three`, `comparison_wells_diagram`: Theorem 6.1 showing commutativity
  of the comparison diagram between the linear cycle set and abelian-group Wells exact sequences.
- `dynamicalAlphaOfZ2N`, `dynamicalAlphaPrimeOfZ2N`, `isLinearCycleSetDynamicalCocycle_of_z2n`,
  `cocycleExtEquivDynamicalLinearCycleSet`: Section 7 specialization recovering
  $X \oplus_{f, g} A$ as a dynamical extension of $X$ by $A$.
- `not_mem_range_wellsPsi_of_stabilizing_g_only`,
  `not_mem_range_wellsPsi_of_stabilizing_f_only`: counterexamples showing why Corollary 4.7
  requires stabilizers of the joint class $[f, g] \in \mathrm{H}_N^2(X; A)$ rather than decoupled
  stabilizers of $[f]$ or $[g]$ alone.
- `zmod4SplitGroupNonSplitCycleZ2N`, `zmod4NonSplitGroupZ2N`,
  `exists_nonsplit_comparison_witness_zmod4`: concrete non-split normalized 2-cocycles and
  Theorem 6.1 witnesses on the nontrivial linear cycle set `ZMod4LinearCycleSet`.

## Source correspondence

- `cohomology-extensions-cycle-sets-12July2021.tex`, Section 6 (``,
  lines 629--637): Theorem 6.1 ↔ `z1nToAddMonoidHom`, `autAToAddAutA`,
  `autProdToAddGroupAutProd`, `wells_comparison_square_one`, `wells_comparison_square_two`,
  `wells_comparison_square_three`, `comparison_wells_diagram`.
- `cohomology-extensions-cycle-sets-12July2021.tex`, Section 7 (line 727): dynamical extension
  specialization of $X \oplus_{f, g} A$ ↔ `dynamicalAlphaOfZ2N`, `dynamicalAlphaPrimeOfZ2N`,
  `isLinearCycleSetDynamicalCocycle_of_z2n`, `cocycleExtEquivDynamicalLinearCycleSet`.
- `cohomology-extensions-cycle-sets-12July2021.tex`, Section 4 (lines 533--535): Corollary 4.7
  counterexamples ↔ `not_mem_range_wellsPsi_of_stabilizing_g_only`,
  `not_mem_range_wellsPsi_of_stabilizing_f_only`.

## Formalization Notes

- Corollary 4.7 (`cohomology-extensions-cycle-sets-12July2021.tex:533-535`) writes
  $\mathrm{Aut}(X)_{[f]}$ and $\mathbf{Aut}(A)_{[g]}$; the counterexamples
  `not_mem_range_wellsPsi_of_stabilizing_g_only` and
  `not_mem_range_wellsPsi_of_stabilizing_f_only` show that stabilizing only $[g]$ or only $f$
  does not suffice for extensibility. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2102_12709

open YangBaxter.CycleSet (sigma)

attribute [local instance] BundledCentralExtension.instLinearCycleSet
section WellsComparison

variable {X A : Type*} [LinearCycleSet X] [AddCommGroup A]

/-- Canonical additive group isomorphism between the underlying abelian group of the linear cycle
set extension $X \oplus_{f, g} A$ and the abelian-group cocycle extension $X \times_g A$. -/
def cocycleExtToAddCocycleExt (c : Z2N X A) :
    CocycleExt X A c.f c.g ≃+ AddCocycleExt X A (Z2N.toSymGroupZ2N X A c) where
  toFun p := ⟨p.fst, p.snd⟩
  invFun p := ⟨p.fst, p.snd⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := AddCocycleExt.ext rfl (by simp [Z2N.toSymGroupZ2N_apply])

@[simp, grind =]
theorem cocycleExtToAddCocycleExt_apply (c : Z2N X A) (p : CocycleExt X A c.f c.g) :
    cocycleExtToAddCocycleExt c p = ⟨p.fst, p.snd⟩ := by rfl

@[simp, grind =]
theorem cocycleExtToAddCocycleExt_symm_apply (c : Z2N X A)
    (p : AddCocycleExt X A (Z2N.toSymGroupZ2N X A c)) :
    (cocycleExtToAddCocycleExt c).symm p = ⟨p.fst, p.snd⟩ := by rfl

end WellsComparison

section ForgetfulCocycleExtIso

/-- In `AddCommGrpCat`, the forgetful functor $\mathcal{F}$ sends `CocycleExt X A c.f c.g` to an
object canonically isomorphic to `AddCocycleExt X A (Z2N.toSymGroupZ2N X A c)`. -/
def forgetfulCocycleExtIso.{u} {X A : Type u} [LinearCycleSet X] [AddCommGroup A] (c : Z2N X A) :
    forgetfulFunctor.obj (LinearCycleSetCat.of (CocycleExt X A c.f c.g)) ≅
      AddCommGrpCat.of (AddCocycleExt X A (Z2N.toSymGroupZ2N X A c)) :=
  (cocycleExtToAddCocycleExt c).toAddCommGrpIso

end ForgetfulCocycleExtIso

section WellsComparison

variable (X A : Type*) [LinearCycleSet X] [AddCommGroup A]

/-- First vertical inclusion $\mathrm{Z}_N^1(X; A) \hookrightarrow \mathbf{Z}^1((X, +); A)$
forgetting invariance under $\sigma$. -/
def z1nToAddMonoidHom : Multiplicative (Z1N X A) →* Multiplicative (X →+ A) where
  toFun lam := Multiplicative.ofAdd lam.toAdd.toAddMonoidHom
  map_one' := congrArg Multiplicative.ofAdd (AddMonoidHom.ext fun _ ↦ rfl)
  map_mul' _ _ := congrArg Multiplicative.ofAdd (AddMonoidHom.ext fun _ ↦ rfl)

@[simp, grind =]
theorem z1nToAddMonoidHom_apply (lam : Multiplicative (Z1N X A)) (x : X) :
    (z1nToAddMonoidHom X A lam).toAdd x = lam.toAdd x := by rfl

/-- The inclusion $\mathrm{Z}_N^1(X; A) \hookrightarrow \mathbf{Z}^1((X, +); A)$ is injective. -/
theorem z1nToAddMonoidHom_injective : Function.Injective (z1nToAddMonoidHom X A) := by
  intro l₁ l₂ h
  apply Multiplicative.toAdd.injective
  exact Z1N.ext fun x ↦ by
    simpa only [z1nToAddMonoidHom_apply] using congrArg (fun f ↦ f.toAdd x) h

/-- Third vertical inclusion $\mathrm{Aut}(X) \times \mathbf{Aut}(A) \hookrightarrow
\mathbf{Aut}((X, +)) \times \mathbf{Aut}(A)$. -/
def autProdToAddGroupAutProd :
    Aut X × AddGroupAut A →* AddGroupAut X × AddGroupAut A :=
  (Aut.toAddAutHom X).prodMap (MonoidHom.id (AddGroupAut A))

@[simp, grind =]
theorem autProdToAddGroupAutProd_apply (p : Aut X × AddGroupAut A) :
    autProdToAddGroupAutProd X A p = (Aut.toAddAutHom X p.1, p.2) := by rfl

/-- The inclusion $\mathrm{Aut}(X) \times \mathbf{Aut}(A) \hookrightarrow
\mathbf{Aut}((X, +)) \times \mathbf{Aut}(A)$ is injective. -/
theorem autProdToAddGroupAutProd_injective :
    Function.Injective (autProdToAddGroupAutProd X A) := by
  intro p₁ p₂ h
  simp only [autProdToAddGroupAutProd_apply] at h
  rcases Prod.mk.inj h with ⟨h1, h2⟩
  exact Prod.ext (Aut.toAddAutHom_injective h1) h2

variable {X A}

/-- Second vertical inclusion $\mathrm{Aut}_A(E) \hookrightarrow \mathbf{Aut}_A((E, +))$ induced
by the forgetful functor $\mathcal{F} : \mathcal{L} \to \mathcal{A}$ and the additive
identification $E \simeq_+ X \times_g A$. -/
def autAToAddAutA (c : Z2N X A) : AutA c →* AddAutA (Z2N.toSymGroupZ2N X A c) where
  toFun ψ :=
    ⟨Multiplicative.ofAdd
      (((cocycleExtToAddCocycleExt c).symm.trans ψ.1.toAddEquiv).trans
        (cocycleExtToAddCocycleExt c)),
      by
        rcases (mem_autA_iff c ψ.1).mp ψ.2 with ⟨φ, θ, lam, hψ⟩
        refine (mem_addAutA_iff (g := Z2N.toSymGroupZ2N X A c)).mpr
          ⟨Aut.toAddAutHom X φ, θ, lam, fun x a ↦ ?_⟩
        change cocycleExtToAddCocycleExt c (ψ.1 ((cocycleExtToAddCocycleExt c).symm ⟨x, a⟩)) =
          ⟨(Aut.toAddAutHom X φ).toAdd x, lam x + θ.toAdd a⟩
        rw [cocycleExtToAddCocycleExt_symm_apply, hψ x a, cocycleExtToAddCocycleExt_apply,
          Aut.toAddAutHom_apply]⟩
  map_one' := Subtype.ext <| Multiplicative.toAdd.injective <| AddEquiv.ext fun p ↦ by
    change cocycleExtToAddCocycleExt c ((1 : Aut (CocycleExt X A c.f c.g))
      ((cocycleExtToAddCocycleExt c).symm p)) = p
    rw [Aut.one_apply, AddEquiv.apply_symm_apply]
  map_mul' ψ₁ ψ₂ := Subtype.ext <| Multiplicative.toAdd.injective <| AddEquiv.ext fun p ↦ by
    change cocycleExtToAddCocycleExt c ((ψ₁.1 * ψ₂.1) ((cocycleExtToAddCocycleExt c).symm p)) =
      cocycleExtToAddCocycleExt c (ψ₁.1 ((cocycleExtToAddCocycleExt c).symm
        (cocycleExtToAddCocycleExt c (ψ₂.1 ((cocycleExtToAddCocycleExt c).symm p)))))
    rw [AddEquiv.symm_apply_apply, Aut.mul_apply]

@[simp, grind =]
theorem autAToAddAutA_apply (c : Z2N X A) (ψ : AutA c)
    (p : AddCocycleExt X A (Z2N.toSymGroupZ2N X A c)) :
    (autAToAddAutA c ψ).1.toAdd p =
      cocycleExtToAddCocycleExt c (ψ.1 ((cocycleExtToAddCocycleExt c).symm p)) := by rfl

/-- The inclusion $\mathrm{Aut}_A(E) \hookrightarrow \mathbf{Aut}_A((E, +))$ is injective. -/
theorem autAToAddAutA_injective (c : Z2N X A) : Function.Injective (autAToAddAutA c) := by
  intro ψ₁ ψ₂ h
  apply Subtype.ext
  apply LinearCycleSetEquiv.ext
  intro p
  have hp := congrArg (fun f : AddAutA (Z2N.toSymGroupZ2N X A c) ↦
    f.1.toAdd (cocycleExtToAddCocycleExt c p)) h
  simp only [autAToAddAutA_apply, AddEquiv.symm_apply_apply] at hp
  exact (cocycleExtToAddCocycleExt c).injective hp

/-- The homomorphism $\Lambda : \mathrm{H}_N^2(X; A) \to \mathbf{H}_{\mathrm{sym}}^2((X, +); A)$
is equivariant with respect to the automorphism actions. -/
@[simp, grind =]
theorem lambdaHom_smul (p : Aut X × AddGroupAut A) (α : H2N X A) :
    lambdaHom X A (p • α) = autProdToAddGroupAutProd X A p • lambdaHom X A α :=
  QuotientAddGroup.induction_on α fun c ↦ by
    rw [smul_mk_h2n, lambdaHom_mk, lambdaHom_mk, smul_mk_symGroupH2]
    exact congrArg QuotientAddGroup.mk <| SymGroupZ2N.ext fun x y ↦ by
      rw [Z2N.toSymGroupZ2N_apply, smul_z2n_g, smul_symGroupZ2N_apply, Z2N.toSymGroupZ2N_apply,
        autProdToAddGroupAutProd_apply]
      rfl

/-- First commuting square of Theorem 6.1:
$\mathrm{incl}_{\mathrm{Aut}_A} \circ \iota = j \circ \mathrm{incl}_{\mathrm{Z}^1}$. -/
theorem wells_comparison_square_one (c : Z2N X A) :
    (autAToAddAutA c).comp (wellsIota c) =
      (groupWellsJ (Z2N.toSymGroupZ2N X A c)).comp (z1nToAddMonoidHom X A) := by
  apply MonoidHom.ext
  intro lam
  apply Subtype.ext
  apply Multiplicative.toAdd.injective
  apply AddEquiv.ext
  rintro ⟨x, a⟩
  simp only [MonoidHom.comp_apply, autAToAddAutA_apply, cocycleExtToAddCocycleExt_symm_apply,
    wellsIota_apply, cocycleExtToAddCocycleExt_apply, groupWellsJ_apply, z1nToAddMonoidHom_apply]

/-- Second commuting square of Theorem 6.1:
$\mathrm{incl}_{\mathrm{Aut}\times\mathbf{Aut}} \circ \Psi = \Phi \circ
\mathrm{incl}_{\mathrm{Aut}_A}$. -/
theorem wells_comparison_square_two (c : Z2N X A) :
    (autProdToAddGroupAutProd X A).comp (wellsPsi c) =
      (groupWellsPhi (Z2N.toSymGroupZ2N X A c)).comp (autAToAddAutA c) := by
  apply MonoidHom.ext
  intro ψ
  apply Prod.ext
  · apply Multiplicative.toAdd.injective
    apply AddEquiv.ext
    intro x
    simp only [MonoidHom.comp_apply, autProdToAddGroupAutProd_apply, Aut.toAddAutHom_apply,
      wellsPsi_fst_apply, groupWellsPhi_fst_apply, autAToAddAutA_apply,
      cocycleExtToAddCocycleExt_symm_apply, cocycleExtToAddCocycleExt_apply]
  · apply Multiplicative.toAdd.injective
    apply AddEquiv.ext
    intro a
    simp only [MonoidHom.comp_apply, autProdToAddGroupAutProd_apply, wellsPsi_snd_apply,
      groupWellsPhi_snd_apply, autAToAddAutA_apply, cocycleExtToAddCocycleExt_symm_apply,
      cocycleExtToAddCocycleExt_apply]

/-- Third commuting square of Theorem 6.1:
$\Lambda \circ \Theta = \Omega \circ \mathrm{incl}_{\mathrm{Aut}\times\mathbf{Aut}}$. -/
theorem wells_comparison_square_three (c : Z2N X A) (p : Aut X × AddGroupAut A) :
    lambdaHom X A (wellsMap (QuotientAddGroup.mk c) p) =
      groupWellsMap (QuotientAddGroup.mk (Z2N.toSymGroupZ2N X A c))
        (autProdToAddGroupAutProd X A p) := by
  rw [wellsMap_def, map_sub, lambdaHom_mk, lambdaHom_smul, lambdaHom_mk, groupWellsMap_def]

/-- Theorem 6.1 (``): the forgetful functor induces a morphism from the
linear cycle set Wells exact sequence to the abelian-group Wells exact sequence whose first three
vertical arrows are injective group homomorphisms and whose three squares commute. -/
theorem comparison_wells_diagram (c : Z2N X A) :
    Function.Injective (z1nToAddMonoidHom X A) ∧
    Function.Injective (autAToAddAutA c) ∧
    Function.Injective (autProdToAddGroupAutProd X A) ∧
    (Function.Injective (wellsIota c) ∧
      (wellsIota c).range = (wellsPsi c).ker ∧
      Set.range (wellsPsi c) = wellsMap (QuotientAddGroup.mk c) ⁻¹' {0}) ∧
    (Function.Injective (groupWellsJ (Z2N.toSymGroupZ2N X A c)) ∧
      (groupWellsJ (Z2N.toSymGroupZ2N X A c)).range =
        (groupWellsPhi (Z2N.toSymGroupZ2N X A c)).ker ∧
      Set.range (groupWellsPhi (Z2N.toSymGroupZ2N X A c)) =
        groupWellsMap (QuotientAddGroup.mk (Z2N.toSymGroupZ2N X A c) : SymGroupH2 X A) ⁻¹'
          {0}) ∧
    (autAToAddAutA c).comp (wellsIota c) =
      (groupWellsJ (Z2N.toSymGroupZ2N X A c)).comp (z1nToAddMonoidHom X A) ∧
    (autProdToAddGroupAutProd X A).comp (wellsPsi c) =
      (groupWellsPhi (Z2N.toSymGroupZ2N X A c)).comp (autAToAddAutA c) ∧
    ∀ p : Aut X × AddGroupAut A,
      lambdaHom X A (wellsMap (QuotientAddGroup.mk c) p) =
        groupWellsMap (QuotientAddGroup.mk (Z2N.toSymGroupZ2N X A c))
          (autProdToAddGroupAutProd X A p) :=
  ⟨z1nToAddMonoidHom_injective X A, autAToAddAutA_injective c,
    autProdToAddGroupAutProd_injective X A, wells_exact_sequence c,
    group_wells_exact_sequence (Z2N.toSymGroupZ2N X A c), wells_comparison_square_one c,
    wells_comparison_square_two c, wells_comparison_square_three c⟩

end WellsComparison

section DynamicalSpecialization

variable {X A : Type*} [LinearCycleSet X] [AddCommGroup A]

/-- Dynamical cocycle map $\alpha_{x, y}(s, t) = t + f(x, y)$ attached to a normalized 2-cocycle
$(f, g) \in \mathrm{Z}_N^2(X; A)$. -/
def dynamicalAlphaOfZ2N (c : Z2N X A) (p : X × X) (q : A × A) : A :=
  q.2 + c.f p

/-- Additive dynamical cocycle map $\alpha'_{x, y}(s, t) = s + t + g(x, y)$ attached to a
normalized 2-cocycle $(f, g) \in \mathrm{Z}_N^2(X; A)$. -/
def dynamicalAlphaPrimeOfZ2N (c : Z2N X A) (p : X × X) (q : A × A) : A :=
  q.1 + q.2 + c.g p

@[simp, grind =]
theorem dynamicalAlphaOfZ2N_apply (c : Z2N X A) (x y : X) (s t : A) :
    dynamicalAlphaOfZ2N c (x, y) (s, t) = t + c.f (x, y) := by rfl

@[simp, grind =]
theorem dynamicalAlphaPrimeOfZ2N_apply (c : Z2N X A) (x y : X) (s t : A) :
    dynamicalAlphaPrimeOfZ2N c (x, y) (s, t) = s + t + c.g (x, y) := by rfl

/-- Left translations of the dynamical extension attached to $c \in \mathrm{Z}_N^2(X; A)$ are
bijective. -/
theorem bijective_dynamicalOfZ2N (c : Z2N X A) (x : X) (s : A) :
    Function.Bijective
      (fun p : X × A ↦ (sigma x p.1, dynamicalAlphaOfZ2N c (x, p.1) (s, p.2))) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun p ↦ ((sigma x).symm p.1, p.2 - c.f (x, (sigma x).symm p.1)), ?_, ?_⟩
  · rintro ⟨y, t⟩
    exact Prod.ext ((sigma x).symm_apply_apply y) <| by
      dsimp only
      rw [dynamicalAlphaOfZ2N_apply, (sigma x).symm_apply_apply y, add_sub_cancel_right]
  · rintro ⟨y, t⟩
    exact Prod.ext ((sigma x).apply_symm_apply y) <| by
      dsimp only
      rw [dynamicalAlphaOfZ2N_apply, sub_add_cancel]

/-- Section 7 specialization: for any $c = (f, g) \in \mathrm{Z}_N^2(X; A)$, the maps
$\alpha_{x, y}(s, t) = t + f(x, y)$ and $\alpha'_{x, y}(s, t) = s + t + g(x, y)$ satisfy the
linear cycle set dynamical cocycle identities of Corollary 7.4. -/
theorem isLinearCycleSetDynamicalCocycle_of_z2n (c : Z2N X A) :
    IsLinearCycleSetDynamicalCocycle (dynamicalAlphaOfZ2N c) (dynamicalAlphaPrimeOfZ2N c) := by
  refine ⟨fun x y z s t q ↦ ?_, fun x y z s t q ↦ ?_⟩
  · simp only [dynamicalAlphaOfZ2N_apply, dynamicalAlphaPrimeOfZ2N_apply]
    have h := c.isNormalized.f_add_right x y z
    calc
      t + q + c.g (y, z) + c.f (x, y + z)
          = t + q + c.g (y, z) + (c.f (x, y + z) - c.f (x, y) - c.f (x, z)) +
              c.f (x, y) + c.f (x, z) := by abel
      _ = t + q + c.g (y, z) + (c.g (sigma x y, sigma x z) - c.g (y, z)) +
              c.f (x, y) + c.f (x, z) := by rw [h]
      _ = t + c.f (x, y) + (q + c.f (x, z)) + c.g (sigma x y, sigma x z) := by abel
  · simp only [dynamicalAlphaOfZ2N_apply, dynamicalAlphaPrimeOfZ2N_apply]
    rw [c.isNormalized.f_add_left x y z]; abel

/-- Abelian group structure on $X \times A$ transported from `CocycleExt X A c.f c.g`, matching
`dynamicalAlphaPrimeOfZ2N c`. -/
@[expose, instance_reducible]
def addCommGroupProdOfZ2N (c : Z2N X A) : AddCommGroup (X × A) :=
  let e : X × A ≃ CocycleExt X A c.f c.g :=
    ⟨fun p ↦ ⟨p.1, p.2⟩, fun p ↦ (p.fst, p.snd), fun _ ↦ rfl, fun _ ↦ rfl⟩
  e.addCommGroup

/-- The addition of `addCommGroupProdOfZ2N c` coincides with the dynamical addition induced by
`dynamicalAlphaPrimeOfZ2N c`. -/
theorem addCommGroupProdOfZ2N_add (c : Z2N X A) (p q : X × A) :
    @HAdd.hAdd (X × A) (X × A) (X × A) (@instHAdd (X × A) (addCommGroupProdOfZ2N c).toAdd) p q =
      biGroupoidProdOp (dynamicalAlphaPrimeOfZ2N c) (fun _ p' ↦ p'.1 + p'.2) p q := by
  rcases p with ⟨x, s⟩
  rcases q with ⟨y, t⟩
  exact Prod.ext rfl (by
    change s + t + c.g (x, y) = dynamicalAlphaPrimeOfZ2N c (x, y) (s, t)
    rw [dynamicalAlphaPrimeOfZ2N_apply])

/-- Explicit isomorphism of linear cycle sets between $X \oplus_{f, g} A$ and the dynamical
extension of $X$ by $(\alpha, \alpha')$ attached to $c = (f, g) \in \mathrm{Z}_N^2(X; A)$. -/
noncomputable def cocycleExtEquivDynamicalLinearCycleSet (c : Z2N X A) :
    @LinearCycleSetEquiv (CocycleExt X A c.f c.g) (X × A)
      (instLinearCycleSetCocycleExtZ2N c)
      (dynamicalLinearCycleSet (dynamicalAlphaOfZ2N c) (dynamicalAlphaPrimeOfZ2N c)
        (addCommGroupProdOfZ2N c) (addCommGroupProdOfZ2N_add c)
        (bijective_dynamicalOfZ2N c) (isLinearCycleSetDynamicalCocycle_of_z2n c)) := by
  let _ := dynamicalLinearCycleSet (dynamicalAlphaOfZ2N c) (dynamicalAlphaPrimeOfZ2N c)
    (addCommGroupProdOfZ2N c) (addCommGroupProdOfZ2N_add c)
    (bijective_dynamicalOfZ2N c) (isLinearCycleSetDynamicalCocycle_of_z2n c)
  exact
    { toFun := fun p ↦ (p.fst, p.snd)
      invFun := fun p ↦ ⟨p.1, p.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_sigma' := fun p q ↦ Prod.ext rfl (by
        change q.snd + c.f (p.fst, q.fst) = dynamicalAlphaOfZ2N c (p.fst, q.fst) (p.snd, q.snd)
        rw [dynamicalAlphaOfZ2N_apply]) }

end DynamicalSpecialization

section Corollary47Counterexamples

private def zmod3NegAut : AddGroupAut (ZMod 3) :=
  Multiplicative.ofAdd (AddEquiv.neg (ZMod 3))

private def zmod3TrivNegAut : Aut (TrivialLinearCycleSet (ZMod 3)) :=
  { toFun := fun x ↦ -x
    invFun := fun x ↦ -x
    left_inv := fun x ↦ neg_neg x
    right_inv := fun x ↦ neg_neg x
    map_add' := fun x y ↦ neg_add x y
    map_sigma' := fun _ _ ↦ rfl }

private def zmod3MulCocycle : Z2N (TrivialLinearCycleSet (ZMod 3)) (ZMod 3) where
  f p := p.1.toAdd * p.2.toAdd
  g _ := 0
  isNormalized :=
    { g_symm := fun _ _ ↦ rfl
      g_cocycle := fun _ _ _ ↦ rfl
      f_add_left := fun x y z ↦ by
        change (x.toAdd + y.toAdd) * z.toAdd = y.toAdd * z.toAdd + x.toAdd * z.toAdd
        ring
      f_add_right := fun x y z ↦ by
        change x.toAdd * (y.toAdd + z.toAdd) - x.toAdd * y.toAdd - x.toAdd * z.toAdd = 0 - 0
        ring
      g_zero_zero := rfl }

private def zmod3CarryG (p : TrivialLinearCycleSet (ZMod 3) × TrivialLinearCycleSet (ZMod 3)) :
    ZMod 3 :=
  if 3 ≤ p.1.toAdd.val + p.2.toAdd.val then 1 else 0

private def zmod3CarryCocycle : Z2N (TrivialLinearCycleSet (ZMod 3)) (ZMod 3) where
  f _ := 0
  g := zmod3CarryG
  isNormalized :=
    { g_symm := by
        intro x y
        simp only [zmod3CarryG, add_comm]
      g_cocycle := by
        intro x y z
        have h : ∀ a b c : ZMod 3,
            (if 3 ≤ a.val + b.val then (1 : ZMod 3) else 0) +
              (if 3 ≤ (a + b).val + c.val then 1 else 0) =
            (if 3 ≤ b.val + c.val then 1 else 0) +
              (if 3 ≤ a.val + (b + c).val then 1 else 0) := by decide
        exact h x.toAdd y.toAdd z.toAdd
      f_add_left := fun _ _ _ ↦ by simp
      f_add_right := fun _ _ _ ↦ by simp
      g_zero_zero := by decide }

/-- Counterexample to the literal $\mathbf{Aut}(A)_{[g]}$ clause of Corollary 4.7: on
$X = \mathrm{TrivialLinearCycleSet}(\mathbb{Z}/3\mathbb{Z})$ and $A = \mathbb{Z}/3\mathbb{Z}$,
taking $c = (f, 0)$ with $f(x, y) = xy$ and $\theta = -\mathrm{id}_A \in \mathbf{Aut}(A)$, the
pair $(1, \theta)$ fixes $[g] = 0$ in $\mathbf{H}_{\mathrm{sym}}^2(X; A)$ (and fixes $g$
pointwise), yet $\theta$ cannot be extended to any automorphism in $\mathrm{Aut}_A(E)$ (even
paired with an arbitrary $\phi \in \mathrm{Aut}(X)$). -/
theorem not_mem_range_wellsPsi_of_stabilizing_g_only :
    ∃ (X A : Type) (_ : LinearCycleSet X) (_ : AddCommGroup A) (c : Z2N X A)
      (θ : AddGroupAut A),
      Nontrivial X ∧ Nontrivial A ∧
      autProdToAddGroupAutProd X A (1, θ) • lambdaHom X A (QuotientAddGroup.mk c) =
        lambdaHom X A (QuotientAddGroup.mk c) ∧
      ∀ ψ : AutA c, (wellsPsi c ψ).2 ≠ θ := by
  refine ⟨TrivialLinearCycleSet (ZMod 3), ZMod 3, inferInstance, inferInstance,
    zmod3MulCocycle, zmod3NegAut, inferInstance, inferInstance, ?_, ?_⟩
  · rw [lambdaHom_mk, smul_mk_symGroupH2]
    exact congrArg QuotientAddGroup.mk <| SymGroupZ2N.ext fun x y ↦ by
      rw [smul_symGroupZ2N_apply, Z2N.toSymGroupZ2N_apply, Z2N.toSymGroupZ2N_apply]
      change -(0 : ZMod 3) = 0
      simp
  · intro ψ hθ
    have hmem : wellsPsi zmod3MulCocycle ψ ∈ Set.range (wellsPsi zmod3MulCocycle) := ⟨ψ, rfl⟩
    rw [range_wellsPsi_eq_preimage_zero, Set.mem_preimage, Set.mem_singleton_iff,
      wellsMap_eq_zero_iff, smul_mk_h2n, QuotientAddGroup.eq] at hmem
    rcases hmem with ⟨lam, _, hcob⟩
    have hf := congrFun (congrArg Z2N.f hcob)
      (TrivialLinearCycleSet.ofAdd (1 : ZMod 3), TrivialLinearCycleSet.ofAdd (1 : ZMod 3))
    simp only [coboundaryZ2N_f, coboundaryF_apply, TrivialLinearCycleSet.sigma_apply, sub_self,
      Z2N.add_f, Z2N.neg_f, Pi.add_apply, Pi.neg_apply, smul_z2n_f, hθ] at hf
    change (0 : ZMod 3) =
      -(-(((wellsPsi zmod3MulCocycle ψ).1⁻¹ (TrivialLinearCycleSet.ofAdd (1 : ZMod 3))).toAdd *
          ((wellsPsi zmod3MulCocycle ψ).1⁻¹ (TrivialLinearCycleSet.ofAdd (1 : ZMod 3))).toAdd)) +
        (1 : ZMod 3) * 1 at hf
    have hsq : ∀ u : ZMod 3, u ≠ 0 → u * u = 1 := by decide
    have hne : ((wellsPsi zmod3MulCocycle ψ).1⁻¹
        (TrivialLinearCycleSet.ofAdd (1 : ZMod 3))).toAdd ≠ 0 := by
      intro h0
      have h1 : (wellsPsi zmod3MulCocycle ψ).1⁻¹ (TrivialLinearCycleSet.ofAdd (1 : ZMod 3)) =
          (wellsPsi zmod3MulCocycle ψ).1⁻¹ (0 : TrivialLinearCycleSet (ZMod 3)) := by
        rw [map_zero]; exact TrivialLinearCycleSet.ext h0
      have h2 := ((wellsPsi zmod3MulCocycle ψ).1⁻¹).toEquiv.injective h1
      have h3 : (1 : ZMod 3) = 0 := congrArg TrivialLinearCycleSet.toAdd h2
      exact absurd h3 (by decide)
    rw [hsq _ hne, neg_neg] at hf
    exact absurd hf (by decide)

/-- Counterexample to the literal $\mathrm{Aut}(X)_{[f]}$ clause of Corollary 4.7: on
$X = \mathrm{TrivialLinearCycleSet}(\mathbb{Z}/3\mathbb{Z})$ and $A = \mathbb{Z}/3\mathbb{Z}$,
taking $c = (0, g)$ where $g$ is the carry cocycle for
$0 \to \mathbb{Z}/3\mathbb{Z} \to \mathbb{Z}/9\mathbb{Z} \to \mathbb{Z}/3\mathbb{Z} \to 0$ and
$\phi = -\mathrm{id}_X \in \mathrm{Aut}(X)$, the pair $(\phi, 1)$ fixes $f = 0$ identically,
yet $(\phi, 1) \notin \mathrm{im}(\Psi)$ because $(\phi, 1)$ does not stabilize $[g]$. -/
theorem not_mem_range_wellsPsi_of_stabilizing_f_only :
    ∃ (X A : Type) (_ : LinearCycleSet X) (_ : AddCommGroup A) (c : Z2N X A) (φ : Aut X),
      Nontrivial X ∧ Nontrivial A ∧
      actZ2NF (φ, (1 : AddGroupAut A)) c.f = c.f ∧
      ¬ ∃ ψ : AutA c, wellsPsi c ψ = (φ, 1) := by
  refine ⟨TrivialLinearCycleSet (ZMod 3), ZMod 3, inferInstance, inferInstance,
    zmod3CarryCocycle, zmod3TrivNegAut, inferInstance, inferInstance, rfl, ?_⟩
  intro hmem
  have hmem' : (zmod3TrivNegAut, (1 : AddGroupAut (ZMod 3))) ∈
      Set.range (wellsPsi zmod3CarryCocycle) := hmem
  rw [range_wellsPsi_eq_preimage_zero, Set.mem_preimage, Set.mem_singleton_iff,
    wellsMap_eq_zero_iff, smul_mk_h2n, QuotientAddGroup.eq] at hmem'
  rcases hmem' with ⟨lam, hlam0, hcob⟩
  have h11 := congrFun (congrArg Z2N.g hcob)
    (TrivialLinearCycleSet.ofAdd (1 : ZMod 3), TrivialLinearCycleSet.ofAdd (1 : ZMod 3))
  have h12 := congrFun (congrArg Z2N.g hcob)
    (TrivialLinearCycleSet.ofAdd (1 : ZMod 3), TrivialLinearCycleSet.ofAdd (2 : ZMod 3))
  simp only [coboundaryZ2N_g, coboundaryG_apply, Z2N.add_g, Z2N.neg_g, Pi.add_apply, Pi.neg_apply,
    smul_z2n_g] at h11 h12
  change lam (TrivialLinearCycleSet.ofAdd 2) - lam (TrivialLinearCycleSet.ofAdd 1) -
      lam (TrivialLinearCycleSet.ofAdd 1) = (2 : ZMod 3) at h11
  change lam 0 - lam (TrivialLinearCycleSet.ofAdd 1) -
      lam (TrivialLinearCycleSet.ofAdd 2) = (0 : ZMod 3) at h12
  rw [hlam0] at h12
  have hsum : (lam (TrivialLinearCycleSet.ofAdd 2) - lam (TrivialLinearCycleSet.ofAdd 1) -
      lam (TrivialLinearCycleSet.ofAdd 1)) +
      (0 - lam (TrivialLinearCycleSet.ofAdd 1) - lam (TrivialLinearCycleSet.ofAdd 2)) =
      (2 : ZMod 3) + 0 := by rw [h11, h12]
  have hzero : ∀ a b : ZMod 3, (b - a - a) + (0 - a - b) = 0 := by decide
  rw [hzero (lam (TrivialLinearCycleSet.ofAdd 1)) (lam (TrivialLinearCycleSet.ofAdd 2))] at hsum
  exact absurd hsum (by decide)

end Corollary47Counterexamples

section ZMod4NonSplitWitnesses

private def zmod4ParityF (p : ZMod4LinearCycleSet × ZMod4LinearCycleSet) : ZMod 2 :=
  if p.1.val.val % 2 = 1 ∧ p.2.val.val % 2 = 1 then 1 else 0

/-- Concrete normalized 2-cocycle $(f, 0)$ on `ZMod4LinearCycleSet` with coefficients in `ZMod 2`
representing a non-split linear cycle set extension whose underlying abelian group extension is
split. -/
def zmod4SplitGroupNonSplitCycleZ2N : Z2N ZMod4LinearCycleSet (ZMod 2) where
  f := zmod4ParityF
  g _ := 0
  isNormalized :=
    { g_symm := fun _ _ ↦ rfl
      g_cocycle := fun _ _ _ ↦ rfl
      f_add_left := by decide
      f_add_right := by decide
      g_zero_zero := rfl }

/-- The cocycle `zmod4SplitGroupNonSplitCycleZ2N` represents a nonzero class in
$\ker(\Lambda) \le \mathrm{H}_N^2(\mathrm{ZMod4LinearCycleSet}; \mathbb{Z}/2\mathbb{Z})$. -/
theorem zmod4SplitGroupNonSplitCycleZ2N_ne_zero_and_mem_ker :
    (QuotientAddGroup.mk zmod4SplitGroupNonSplitCycleZ2N :
      H2N ZMod4LinearCycleSet (ZMod 2)) ≠ 0 ∧
    lambdaHom ZMod4LinearCycleSet (ZMod 2)
      (QuotientAddGroup.mk zmod4SplitGroupNonSplitCycleZ2N) = 0 := by
  refine ⟨?_, ?_⟩
  · intro h0
    rw [QuotientAddGroup.eq_zero_iff] at h0
    rcases h0 with ⟨lam, _, hcob⟩
    have hf11 := congrFun (congrArg Z2N.f hcob)
      (ZMod4LinearCycleSet.mk 1, ZMod4LinearCycleSet.mk 1)
    have hg11 := congrFun (congrArg Z2N.g hcob)
      (ZMod4LinearCycleSet.mk 1, ZMod4LinearCycleSet.mk 1)
    have hg12 := congrFun (congrArg Z2N.g hcob)
      (ZMod4LinearCycleSet.mk 1, ZMod4LinearCycleSet.mk 2)
    simp only [coboundaryZ2N_f, coboundaryF_apply, coboundaryZ2N_g, coboundaryG_apply]
      at hf11 hg11 hg12
    change lam (ZMod4LinearCycleSet.mk 3) - lam (ZMod4LinearCycleSet.mk 1) = (1 : ZMod 2) at hf11
    change lam (ZMod4LinearCycleSet.mk 2) - lam (ZMod4LinearCycleSet.mk 1) -
        lam (ZMod4LinearCycleSet.mk 1) = (0 : ZMod 2) at hg11
    change lam (ZMod4LinearCycleSet.mk 3) - lam (ZMod4LinearCycleSet.mk 1) -
        lam (ZMod4LinearCycleSet.mk 2) = (0 : ZMod 2) at hg12
    have hcontra : ∀ a b c : ZMod 2,
        c - a = 1 → b - a - a = 0 → c - a - b = 0 → False := by decide
    exact hcontra (lam (ZMod4LinearCycleSet.mk 1)) (lam (ZMod4LinearCycleSet.mk 2))
      (lam (ZMod4LinearCycleSet.mk 3)) hf11 hg11 hg12
  · rw [lambdaHom_mk, QuotientAddGroup.eq_zero_iff]
    refine (mem_SymGroupB2N_iff ZMod4LinearCycleSet (ZMod 2)).mpr ⟨0, rfl, ?_⟩
    exact SymGroupZ2N.ext fun _ _ ↦ by
      rw [symGroupCoboundaryZ2N_apply, Z2N.toSymGroupZ2N_apply]
      simp [zmod4SplitGroupNonSplitCycleZ2N]

private def zmod4NonSplitF (p : ZMod4LinearCycleSet × ZMod4LinearCycleSet) : ZMod 2 :=
  if p.1.val.val % 2 = 1 ∧ p.2.val.val = 2 then 1 else 0

private def zmod4NonSplitG (p : ZMod4LinearCycleSet × ZMod4LinearCycleSet) : ZMod 2 :=
  if 4 ≤ p.1.val.val + p.2.val.val then 1 else 0

/-- Concrete normalized 2-cocycle $(f_0, g)$ on `ZMod4LinearCycleSet` with coefficients in
`ZMod 2` whose underlying abelian group extension is the non-split extension
$0 \to \mathbb{Z}/2\mathbb{Z} \to \mathbb{Z}/8\mathbb{Z} \to \mathbb{Z}/4\mathbb{Z} \to 0$. -/
def zmod4NonSplitGroupZ2N : Z2N ZMod4LinearCycleSet (ZMod 2) where
  f := zmod4NonSplitF
  g := zmod4NonSplitG
  isNormalized :=
    { g_symm := by decide
      g_cocycle := by decide
      f_add_left := by decide
      f_add_right := by decide
      g_zero_zero := by decide }

/-- Both $[f_0, g] \in \mathrm{H}_N^2(\mathrm{ZMod4LinearCycleSet}; \mathbb{Z}/2\mathbb{Z})$ and
its image $\Lambda([f_0, g]) \in \mathbf{H}_{\mathrm{sym}}^2(\mathbb{Z}/4\mathbb{Z};
\mathbb{Z}/2\mathbb{Z})$ are nonzero. -/
theorem zmod4NonSplitGroupZ2N_lambda_ne_zero :
    lambdaHom ZMod4LinearCycleSet (ZMod 2) (QuotientAddGroup.mk zmod4NonSplitGroupZ2N) ≠ 0 ∧
    (QuotientAddGroup.mk zmod4NonSplitGroupZ2N : H2N ZMod4LinearCycleSet (ZMod 2)) ≠ 0 := by
  have hlam : lambdaHom ZMod4LinearCycleSet (ZMod 2)
      (QuotientAddGroup.mk zmod4NonSplitGroupZ2N) ≠ 0 := by
    intro h0
    rw [lambdaHom_mk, QuotientAddGroup.eq_zero_iff, mem_SymGroupB2N_iff] at h0
    rcases h0 with ⟨lam, hlam0, hcob⟩
    have h11 := congrArg (fun k : SymGroupZ2N ZMod4LinearCycleSet (ZMod 2) ↦
      k (ZMod4LinearCycleSet.mk 1, ZMod4LinearCycleSet.mk 1)) hcob
    have h12 := congrArg (fun k : SymGroupZ2N ZMod4LinearCycleSet (ZMod 2) ↦
      k (ZMod4LinearCycleSet.mk 1, ZMod4LinearCycleSet.mk 2)) hcob
    have h13 := congrArg (fun k : SymGroupZ2N ZMod4LinearCycleSet (ZMod 2) ↦
      k (ZMod4LinearCycleSet.mk 1, ZMod4LinearCycleSet.mk 3)) hcob
    simp only [symGroupCoboundaryZ2N_apply, Z2N.toSymGroupZ2N_apply] at h11 h12 h13
    change lam (ZMod4LinearCycleSet.mk 2) - lam (ZMod4LinearCycleSet.mk 1) -
        lam (ZMod4LinearCycleSet.mk 1) = (0 : ZMod 2) at h11
    change lam (ZMod4LinearCycleSet.mk 3) - lam (ZMod4LinearCycleSet.mk 1) -
        lam (ZMod4LinearCycleSet.mk 2) = (0 : ZMod 2) at h12
    change lam 0 - lam (ZMod4LinearCycleSet.mk 1) -
        lam (ZMod4LinearCycleSet.mk 3) = (1 : ZMod 2) at h13
    rw [hlam0] at h13
    have hcontra : ∀ a b c : ZMod 2,
        b - a - a = 0 → c - a - b = 0 → 0 - a - c = 1 → False := by decide
    exact hcontra (lam (ZMod4LinearCycleSet.mk 1)) (lam (ZMod4LinearCycleSet.mk 2))
      (lam (ZMod4LinearCycleSet.mk 3)) h11 h12 h13
  exact ⟨hlam, fun h0 ↦ hlam (by rw [h0, map_zero])⟩

/-- Non-vacuity witness for Theorem 6.1 on the nontrivial, non-trivial-action linear cycle set
`ZMod4LinearCycleSet` with a non-split cocycle whose image under $\Lambda$ is also non-split. -/
theorem exists_nonsplit_comparison_witness_zmod4 :
    ∃ (X A : Type) (_ : LinearCycleSet X) (_ : AddCommGroup A) (c : Z2N X A),
      Nontrivial X ∧ Nontrivial A ∧ ¬ LinearCycleSet.IsTrivial X ∧
      (QuotientAddGroup.mk c : H2N X A) ≠ 0 ∧
      lambdaHom X A (QuotientAddGroup.mk c) ≠ 0 ∧
      (autAToAddAutA c).comp (wellsIota c) =
        (groupWellsJ (Z2N.toSymGroupZ2N X A c)).comp (z1nToAddMonoidHom X A) ∧
      (autProdToAddGroupAutProd X A).comp (wellsPsi c) =
        (groupWellsPhi (Z2N.toSymGroupZ2N X A c)).comp (autAToAddAutA c) ∧
      ∀ p : Aut X × AddGroupAut A,
        lambdaHom X A (wellsMap (QuotientAddGroup.mk c) p) =
          groupWellsMap (QuotientAddGroup.mk (Z2N.toSymGroupZ2N X A c))
            (autProdToAddGroupAutProd X A p) :=
  ⟨ZMod4LinearCycleSet, ZMod 2, inferInstance, inferInstance, zmod4NonSplitGroupZ2N,
    inferInstance, inferInstance, ZMod4LinearCycleSet.not_isTrivial,
    zmod4NonSplitGroupZ2N_lambda_ne_zero.2, zmod4NonSplitGroupZ2N_lambda_ne_zero.1,
    wells_comparison_square_one zmod4NonSplitGroupZ2N,
    wells_comparison_square_two zmod4NonSplitGroupZ2N,
    wells_comparison_square_three zmod4NonSplitGroupZ2N⟩

end ZMod4NonSplitWitnesses

end Papers.arxiv_2102_12709
