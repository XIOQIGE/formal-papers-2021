module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nelson Martins-Ferreira, "Semi-biproducts
   of monoids", arXiv:2109.06278, https://arxiv.org/abs/2109.06278. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Category.MonCat.Limits
import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Papers.arxiv_2109_06278.SemiBiproduct

/-!
# Extensions, Kernels, Cokernels, and Pullback Stability of Semi-Biproducts

This module formalizes Section 4 (``) of Nelson Martins-Ferreira's
*Semi-biproducts of monoids* (`arXiv:2109.06278`), establishing:

- Joint epimorphicity and joint extremal-epimorphicity of `(k, s)`, and joint monomorphicity of
  `(q, p)`.
- Proposition ``: in any semi-biproduct `(X, A, B, p, k, q, s)`, `k` is
  the categorical kernel of `p` in `AddMonCat`.
- Proposition ``: in any semi-biproduct `(X, A, B, p, k, q, s)`, `p`
  is the categorical cokernel of `k` in `AddMonCat`.
- Proposition ``: semi-biproducts are stable under pullback
  along any monoid homomorphism `h : C →+ B` in `AddMonCat`.

## Main declarations

- `Papers.arxiv_2109_06278.SemiBiproduct.hom_ext_of_comp_k_s`, `hom_ext_of_q_p_comp`,
  `bijective_of_injective_of_factor_k_s`, `isIso_of_mono_of_factor_k_s`: joint epimorphic,
  monomorphic, and extremal-epimorphic properties.
- `Papers.arxiv_2109_06278.SemiBiproduct.isLimitKernelFork`: `k` is the kernel of `p` in
  `AddMonCat`.
- `Papers.arxiv_2109_06278.SemiBiproduct.isColimitCokernelCofork`: `p` is the cokernel of
  `k` in `AddMonCat`.
- `Papers.arxiv_2109_06278.SemiBiproduct.pullbackAddEquiv`,
  `Papers.arxiv_2109_06278.SemiBiproduct.pullbackSemiBiproduct`,
  `Papers.arxiv_2109_06278.SemiBiproduct.pullbackSubmonoidSemiBiproduct`: pullback stability
  in `AddMonCat`.

## Source correspondence

- Section 4 prose (jointly epimorphic `(k, s)`, jointly monomorphic `(q, p)`, jointly
  extremal-epimorphic `(k, s)`): `SemiBiproduct.hom_ext_of_comp_k_s`,
  `SemiBiproduct.hom_ext_of_q_p_comp`, `SemiBiproduct.bijective_of_injective_of_factor_k_s`,
  `SemiBiproduct.isIso_of_mono_of_factor_k_s`.
- Proposition ``: `SemiBiproduct.isLimitKernelFork`.
- Proposition ``: `SemiBiproduct.isColimitCokernelCofork`.
- Proposition ``: `SemiBiproduct.pullbackSemiBiproduct`,
  `SemiBiproduct.pullbackSubmonoidSemiBiproduct`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2109_06278

open CategoryTheory CategoryTheory.Limits

universe u

section AddMonCatZero

/-- Every subsingleton additive monoid is a zero object in `AddMonCat`. -/
private theorem addMonCat_isZero_of_subsingleton (M : AddMonCat.{u}) [Subsingleton M] :
    IsZero M := by
  refine ⟨fun X ↦ ⟨⟨⟨0⟩, fun f ↦ ?_⟩⟩, fun X ↦ ⟨⟨⟨0⟩, fun f ↦ ?_⟩⟩⟩
  · ext x
    have hx : x = 0 := Subsingleton.elim _ _
    rw [hx, map_zero, map_zero]
  · ext
    subsingleton

/-- Choice of zero object `AddMonCat.of PUnit` in `AddMonCat`. -/
scoped instance instHasZeroObjectAddMonCat : HasZeroObject AddMonCat.{u} :=
  ⟨⟨AddMonCat.of PUnit, addMonCat_isZero_of_subsingleton _⟩⟩

/-- Canonical zero morphisms in `AddMonCat` induced by `HasZeroObject`. -/
scoped instance instHasZeroMorphismsAddMonCat : HasZeroMorphisms AddMonCat.{u} where
  comp_zero := by intros; ext x; simp
  zero_comp := by intros; ext x; simp

end AddMonCatZero

namespace SemiBiproduct

section JointProperties

variable {X A B : Type u} [AddMonoid X] [AddMonoid A] [AddMonoid B]
variable (S : SemiBiproduct X A B)

/-- Every homomorphism `g : A →+ Y` satisfies `g a = g (k (q a)) + g (s (p a))`. -/
theorem map_eq_comp_k_add_comp_s {Y : Type*} [AddMonoid Y] (g : A →+ Y) (a : A) :
    g a = g (S.k (S.q a)) + g (S.s (S.p a)) := by
  conv_lhs => rw [← S.k_q_add_s_p a, map_add]

/-- The pair `(k, s)` is jointly epimorphic: a monoid homomorphism `g : A →+ Y` is uniquely
determined by `g ∘ k` and `g ∘ s`. -/
theorem hom_ext_of_comp_k_s {Y : Type*} [AddMonoid Y] {g₁ g₂ : A →+ Y}
    (hk : g₁.comp S.k = g₂.comp S.k) (hs : ∀ b : B, g₁ (S.s b) = g₂ (S.s b)) :
    g₁ = g₂ := by
  ext a
  rw [S.map_eq_comp_k_add_comp_s g₁ a, S.map_eq_comp_k_add_comp_s g₂ a]
  have hka : g₁ (S.k (S.q a)) = g₂ (S.k (S.q a)) :=
    DFunLike.congr_fun hk (S.q a)
  rw [hka, hs (S.p a)]

/-- Every homomorphism `f : Z →+ A` satisfies `f z = k (q (f z)) + s (p (f z))`. -/
theorem eq_k_q_comp_add_s_p_comp {Z : Type*} [AddMonoid Z] (f : Z →+ A) (z : Z) :
    f z = S.k (S.q (f z)) + S.s (S.p (f z)) :=
  (S.k_q_add_s_p (f z)).symm

/-- The pair `(q, p)` is jointly monomorphic: a monoid homomorphism `f : Z →+ A` is uniquely
determined by `q ∘ f` and `p ∘ f`. -/
theorem hom_ext_of_q_p_comp {Z : Type*} [AddMonoid Z] {f₁ f₂ : Z →+ A}
    (hq : ∀ z : Z, S.q (f₁ z) = S.q (f₂ z)) (hp : S.p.comp f₁ = S.p.comp f₂) :
    f₁ = f₂ := by
  ext z
  rw [S.eq_k_q_comp_add_s_p_comp f₁ z, S.eq_k_q_comp_add_s_p_comp f₂ z]
  have hpz : S.p (f₁ z) = S.p (f₂ z) := DFunLike.congr_fun hp z
  rw [hq z, hpz]

/-- If `m : M →+ A` is injective and both `k` and `s` factor through `m` via a homomorphism
`l : X →+ M` and a map `t : B → M`, then `m` is bijective. -/
theorem bijective_of_injective_of_factor_k_s {M : Type*} [AddMonoid M]
    (m : M →+ A) (hm : Function.Injective m) (l : X →+ M) (t : B → M)
    (hl : ∀ x : X, m (l x) = S.k x) (ht : ∀ b : B, m (t b) = S.s b) :
    Function.Bijective m := by
  refine ⟨hm, fun a ↦ ⟨l (S.q a) + t (S.p a), ?_⟩⟩
  rw [map_add, hl, ht, S.k_q_add_s_p]

/-- In `AddMonCat`, `(k, s)` is jointly extremal-epimorphic: any monomorphism `m : M ⟶ of A`
through which `k` (via a morphism) and `s` (via a map) factor is an isomorphism. -/
theorem isIso_of_mono_of_factor_k_s {M : AddMonCat.{u}} (m : M ⟶ AddMonCat.of A)
    [Mono m] (l : AddMonCat.of X ⟶ M) (t : B → M)
    (hl : l ≫ m = AddMonCat.ofHom S.k) (ht : ∀ b : B, m (t b) = S.s b) :
    IsIso m := by
  have hm_inj : Function.Injective m := by
    intro y₁ y₂ hy
    let g₁ : AddMonCat.of (FreeAddMonoid PUnit.{u + 1}) ⟶ M :=
      AddMonCat.ofHom (FreeAddMonoid.lift fun _ ↦ y₁)
    let g₂ : AddMonCat.of (FreeAddMonoid PUnit.{u + 1}) ⟶ M :=
      AddMonCat.ofHom (FreeAddMonoid.lift fun _ ↦ y₂)
    have hcomp : g₁ ≫ m = g₂ ≫ m := by
      apply ConcreteCategory.hom_ext
      intro ⟨l⟩
      induction l with
      | nil => simp [g₁, g₂]
      | cons a t ih =>
        change m (FreeAddMonoid.lift (fun _ ↦ y₁) (FreeAddMonoid.of a + ⟨t⟩)) =
          m (FreeAddMonoid.lift (fun _ ↦ y₂) (FreeAddMonoid.of a + ⟨t⟩))
        simp only [map_add, FreeAddMonoid.lift_eval_of]
        exact congrArg₂ (· + ·) hy ih
    have heq : g₁ = g₂ := (cancel_mono m).mp hcomp
    exact ConcreteCategory.congr_hom heq (FreeAddMonoid.of PUnit.unit)
  have hbij := S.bijective_of_injective_of_factor_k_s m.hom hm_inj l.hom t
    (fun x ↦ ConcreteCategory.congr_hom hl x) ht
  let e : M ≃+ A := AddEquiv.ofBijective m.hom hbij
  have he : e.toAddMonCatIso.hom = m := by
    ext x
    rfl
  rw [← he]
  infer_instance

end JointProperties

section KernelAndCokernel

variable {X A B : Type u} [AddMonoid X] [AddMonoid A] [AddMonoid B]
variable (S : SemiBiproduct X A B)

/-- `k ≫ p = 0` in `AddMonCat`. -/
@[simp]
theorem k_comp_p_eq_zero :
    (AddMonCat.ofHom S.k : AddMonCat.of X ⟶ AddMonCat.of A) ≫ AddMonCat.ofHom S.p = 0 := by
  ext x
  simp

/-- In `AddMonCat`, `k` is the kernel of `p`. -/
noncomputable def isLimitKernelFork :
    IsLimit (KernelFork.ofι (AddMonCat.ofHom S.k) S.k_comp_p_eq_zero) := by
  refine KernelFork.IsLimit.ofι _ _ (fun {Z} f hf ↦ AddMonCat.ofHom ?_) ?_ ?_
  · refine
      { toFun := fun z ↦ S.q (f z)
        map_zero' := by simp
        map_add' := fun z z' ↦ ?_ }
    have hfz : S.p (f z) = 0 := ConcreteCategory.congr_hom hf z
    have hfz' : S.p (f z') = 0 := ConcreteCategory.congr_hom hf z'
    calc
      S.q (f (z + z')) = S.q (f z + f z') := by rw [map_add]
      _ = S.q (S.k (S.q (f z)) + S.s (S.p (f z)) +
            (S.k (S.q (f z')) + S.s (S.p (f z')))) := by
            rw [S.k_q_add_s_p, S.k_q_add_s_p]
      _ = S.q (S.k (S.q (f z)) + S.k (S.q (f z'))) := by
            simp [hfz, hfz']
      _ = S.q (S.k (S.q (f z) + S.q (f z'))) := by rw [← map_add S.k]
      _ = S.q (f z) + S.q (f z') := S.q_k _
  · intro Z f hf
    ext z
    have hfz : S.p (f z) = 0 := ConcreteCategory.congr_hom hf z
    change S.k (S.q (f z)) = f z
    simpa [hfz] using S.k_q_add_s_p (f z)
  · intro Z f hf m hm
    ext z
    have hmz : S.k (m z) = f z := ConcreteCategory.congr_hom hm z
    change m z = S.q (f z)
    rw [← hmz, S.q_k]

/-- In `AddMonCat`, `p` is the cokernel of `k`. -/
noncomputable def isColimitCokernelCofork :
    IsColimit (CokernelCofork.ofπ (AddMonCat.ofHom S.p) S.k_comp_p_eq_zero) := by
  refine CokernelCofork.IsColimit.ofπ _ _ (fun {Y} g hg ↦ AddMonCat.ofHom ?_) ?_ ?_
  · have hg_sp : ∀ a : A, g (S.s (S.p a)) = g a := fun a ↦ by
      have hga := S.map_eq_comp_k_add_comp_s g.hom a
      have hgk : g (S.k (S.q a)) = 0 := ConcreteCategory.congr_hom hg (S.q a)
      change g a = g (S.k (S.q a)) + g (S.s (S.p a)) at hga
      rw [hgk, zero_add] at hga
      exact hga.symm
    refine
      { toFun := fun b ↦ g (S.s b)
        map_zero' := by simp
        map_add' := fun b b' ↦ ?_ }
    calc
      g (S.s (b + b')) = g (S.s (S.p (S.s b) + S.p (S.s b'))) := by simp
      _ = g (S.s (S.p (S.s b + S.s b'))) := by rw [← map_add S.p]
      _ = g (S.s b + S.s b') := hg_sp (S.s b + S.s b')
      _ = g (S.s b) + g (S.s b') := map_add g.hom _ _
  · intro Y g hg
    ext a
    have hga := S.map_eq_comp_k_add_comp_s g.hom a
    have hgk : g (S.k (S.q a)) = 0 := ConcreteCategory.congr_hom hg (S.q a)
    change g a = g (S.k (S.q a)) + g (S.s (S.p a)) at hga
    rw [hgk, zero_add] at hga
    exact hga.symm
  · intro Y g hg m hm
    ext b
    have hmb : m (S.p (S.s b)) = g (S.s b) := ConcreteCategory.congr_hom hm (S.s b)
    simpa using hmb

end KernelAndCokernel

section PullbackStability

variable {X A B C : Type u} [AddMonoid X] [AddMonoid A] [AddMonoid B] [AddMonoid C]

/-- The explicit fiber product submonoid `{(a, c) ∈ A × C | p a = h c}`. -/
def pullbackSubmonoid (p : A →+ B) (h : C →+ B) : AddSubmonoid (A × C) where
  carrier := {ac | p ac.1 = h ac.2}
  zero_mem' := by simp
  add_mem' {u v} hu hv := by simp_all

/-- Membership characterization for `pullbackSubmonoid p h`. -/
@[simp, grind =]
theorem mem_pullbackSubmonoid_iff (p : A →+ B) (h : C →+ B) (ac : A × C) :
    ac ∈ pullbackSubmonoid p h ↔ p ac.1 = h ac.2 := Iff.rfl

/-- Pullback stability on the explicit fiber product `pullbackSubmonoid S.p h`. -/
def pullbackSubmonoidSemiBiproduct (S : SemiBiproduct X A B) (h : C →+ B) :
    SemiBiproduct X (pullbackSubmonoid S.p h) C where
  k :=
    { toFun := fun x ↦ ⟨(S.k x, 0), by simp⟩
      map_zero' := by ext <;> simp
      map_add' := fun x x' ↦ by ext <;> simp }
  p :=
    { toFun := fun ac ↦ ac.1.2
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  q :=
    { toFun := fun ac ↦ S.q ac.1.1
      map_zero' := by simp }
  s :=
    { toFun := fun c ↦ ⟨(S.s (h c), c), by simp⟩
      map_zero' := by ext <;> simp }
  p_s _ := rfl
  q_k _ := by simp
  k_q_add_s_p ac := by
    ext
    · have hac : S.p ac.1.1 = h ac.1.2 := ac.2
      change S.k (S.q ac.1.1) + S.s (h ac.1.2) = ac.1.1
      rw [← hac, S.k_q_add_s_p]
    · simp
  p_k _ := rfl
  q_s _ := by simp

/-- Inclusion `k` of `pullbackSubmonoidSemiBiproduct S h` sends `x` to `(S.k x, 0)`. -/
@[simp, grind =]
theorem pullbackSubmonoidSemiBiproduct_k_coe (S : SemiBiproduct X A B) (h : C →+ B) (x : X) :
    ((pullbackSubmonoidSemiBiproduct S h).k x : A × C) = (S.k x, 0) := rfl

/-- Projection `p` of `pullbackSubmonoidSemiBiproduct S h` is `Prod.snd`. -/
@[simp, grind =]
theorem pullbackSubmonoidSemiBiproduct_p_apply (S : SemiBiproduct X A B) (h : C →+ B)
    (ac : pullbackSubmonoid S.p h) :
    (pullbackSubmonoidSemiBiproduct S h).p ac = ac.1.2 := rfl

/-- Retraction `q` of `pullbackSubmonoidSemiBiproduct S h` is `S.q ∘ Prod.fst`. -/
@[simp, grind =]
theorem pullbackSubmonoidSemiBiproduct_q_apply (S : SemiBiproduct X A B) (h : C →+ B)
    (ac : pullbackSubmonoid S.p h) :
    (pullbackSubmonoidSemiBiproduct S h).q ac = S.q ac.1.1 := rfl

/-- Section `s` of `pullbackSubmonoidSemiBiproduct S h` sends `c` to `(S.s (h c), c)`. -/
@[simp, grind =]
theorem pullbackSubmonoidSemiBiproduct_s_coe (S : SemiBiproduct X A B) (h : C →+ B) (c : C) :
    ((pullbackSubmonoidSemiBiproduct S h).s c : A × C) = (S.s (h c), c) := rfl

/-- Equivalence between the categorical pullback in `AddMonCat` and `pullbackSubmonoid p h`. -/
noncomputable def pullbackAddEquiv (p : A →+ B) (h : C →+ B) :
    ↥(Limits.pullback (AddMonCat.ofHom p) (AddMonCat.ofHom h)) ≃+ pullbackSubmonoid p h :=
  let fst := pullback.fst (AddMonCat.ofHom p) (AddMonCat.ofHom h)
  let snd := pullback.snd (AddMonCat.ofHom p) (AddMonCat.ofHom h)
  let toPB : ↥(Limits.pullback (AddMonCat.ofHom p) (AddMonCat.ofHom h)) →+
      pullbackSubmonoid p h :=
    { toFun := fun w ↦ ⟨(fst w, snd w), ConcreteCategory.congr_hom pullback.condition w⟩
      map_zero' := by ext <;> simp
      map_add' := fun w₁ w₂ ↦ by ext <;> simp }
  let fstPB : pullbackSubmonoid p h →+ A :=
    { toFun := fun ac ↦ ac.1.1
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  let sndPB : pullbackSubmonoid p h →+ C :=
    { toFun := fun ac ↦ ac.1.2
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hcond :
      AddMonCat.ofHom fstPB ≫ AddMonCat.ofHom p = AddMonCat.ofHom sndPB ≫ AddMonCat.ofHom h := by
    apply AddMonCat.hom_ext
    ext ac
    exact ac.2
  let ofPBHom : AddMonCat.of (pullbackSubmonoid p h) ⟶
      Limits.pullback (AddMonCat.ofHom p) (AddMonCat.ofHom h) :=
    pullback.lift (AddMonCat.ofHom fstPB) (AddMonCat.ofHom sndPB) hcond
  have hleft : AddMonCat.ofHom toPB ≫ ofPBHom = 𝟙 _ := by
    apply pullback.hom_ext
    · simp only [Category.assoc, ofPBHom, pullback.lift_fst, Category.id_comp]
      ext w
      rfl
    · simp only [Category.assoc, ofPBHom, pullback.lift_snd, Category.id_comp]
      ext w
      rfl
  AddMonoidHom.toAddEquiv toPB ofPBHom.hom
    (by
      ext w
      exact ConcreteCategory.congr_hom hleft w)
    (by
      ext ac
      · exact ConcreteCategory.congr_hom
          (pullback.lift_fst (AddMonCat.ofHom fstPB) (AddMonCat.ofHom sndPB) hcond) ac
      · exact ConcreteCategory.congr_hom
          (pullback.lift_snd (AddMonCat.ofHom fstPB) (AddMonCat.ofHom sndPB) hcond) ac)

/-- Inclusion into `pullbackSubmonoid p h` applied to `pullbackAddEquiv`. -/
@[simp, grind =]
theorem pullbackAddEquiv_apply_fst (p : A →+ B) (h : C →+ B)
    (w : ↥(Limits.pullback (AddMonCat.ofHom p) (AddMonCat.ofHom h))) :
    (pullbackAddEquiv p h w).1.1 =
      (pullback.fst (AddMonCat.ofHom p) (AddMonCat.ofHom h)) w :=
  rfl

/-- Second coordinate of `pullbackAddEquiv p h w` equals `pullback.snd w`. -/
@[simp, grind =]
theorem pullbackAddEquiv_apply_snd (p : A →+ B) (h : C →+ B)
    (w : ↥(Limits.pullback (AddMonCat.ofHom p) (AddMonCat.ofHom h))) :
    (pullbackAddEquiv p h w).1.2 =
      (pullback.snd (AddMonCat.ofHom p) (AddMonCat.ofHom h)) w :=
  rfl

/-- Applying `pullback.fst` to `(pullbackAddEquiv p h).symm ac` recovers `ac.1.1`. -/
@[simp, grind =]
theorem fst_pullbackAddEquiv_symm (p : A →+ B) (h : C →+ B) (ac : pullbackSubmonoid p h) :
    (pullback.fst (AddMonCat.ofHom p) (AddMonCat.ofHom h)) ((pullbackAddEquiv p h).symm ac) =
      ac.1.1 := by
  rw [← pullbackAddEquiv_apply_fst, AddEquiv.apply_symm_apply]

/-- Applying `pullback.snd` to `(pullbackAddEquiv p h).symm ac` recovers `ac.1.2`. -/
@[simp, grind =]
theorem snd_pullbackAddEquiv_symm (p : A →+ B) (h : C →+ B) (ac : pullbackSubmonoid p h) :
    (pullback.snd (AddMonCat.ofHom p) (AddMonCat.ofHom h)) ((pullbackAddEquiv p h).symm ac) =
      ac.1.2 := by
  rw [← pullbackAddEquiv_apply_snd, AddEquiv.apply_symm_apply]

/-- Stability under pullback in `AddMonCat`: given a semi-biproduct `(X, A, B, p, k, q, s)` and
any monoid homomorphism `h : C →+ B`, the categorical pullback `A ×_B C` carries a
semi-biproduct `(X, A ×_B C, C, π₂, ⟨k, 0⟩, q ∘ π₁, ⟨s ∘ h, 1⟩)`. -/
noncomputable def pullbackSemiBiproduct (S : SemiBiproduct X A B) (h : C →+ B) :
    SemiBiproduct X ↥(Limits.pullback (AddMonCat.ofHom S.p) (AddMonCat.ofHom h)) C :=
  let e := pullbackAddEquiv S.p h
  let pb := pullbackSubmonoidSemiBiproduct S h
  { k := e.symm.toAddMonoidHom.comp pb.k
    p := pb.p.comp e.toAddMonoidHom
    q :=
      { toFun := fun w ↦ pb.q (e w)
        map_zero' := by simp }
    s :=
      { toFun := fun c ↦ e.symm (pb.s c)
        map_zero' := by simp }
    p_s := fun c ↦ by simp [pb.p_s]
    q_k := fun x ↦ by simp [pb.q_k]
    k_q_add_s_p := fun w ↦ by
      have hw := pb.k_q_add_s_p (e w)
      change e.symm (pb.k (pb.q (e w))) + e.symm (pb.s (pb.p (e w))) = w
      rw [← map_add e.symm, hw, e.symm_apply_apply]
    p_k := fun x ↦ by simp [pb.p_k]
    q_s := fun c ↦ by simp [pb.q_s] }

/-- On `pullbackSemiBiproduct S h`, the projection `p` equals `pullback.snd`. -/
@[simp, grind =]
theorem pullbackSemiBiproduct_p (S : SemiBiproduct X A B) (h : C →+ B)
    (w : ↥(Limits.pullback (AddMonCat.ofHom S.p) (AddMonCat.ofHom h))) :
    (S.pullbackSemiBiproduct h).p w =
      (pullback.snd (AddMonCat.ofHom S.p) (AddMonCat.ofHom h)) w :=
  rfl

/-- On `pullbackSemiBiproduct S h`, the retraction `q` equals `S.q ∘ pullback.fst`. -/
@[simp, grind =]
theorem pullbackSemiBiproduct_q (S : SemiBiproduct X A B) (h : C →+ B)
    (w : ↥(Limits.pullback (AddMonCat.ofHom S.p) (AddMonCat.ofHom h))) :
    (S.pullbackSemiBiproduct h).q w =
      S.q ((pullback.fst (AddMonCat.ofHom S.p) (AddMonCat.ofHom h)) w) :=
  rfl

/-- First pullback projection on `(S.pullbackSemiBiproduct h).k x` equals `S.k x`. -/
@[simp, grind =]
theorem pullbackSemiBiproduct_fst_k (S : SemiBiproduct X A B) (h : C →+ B) (x : X) :
    (pullback.fst (AddMonCat.ofHom S.p) (AddMonCat.ofHom h))
      ((S.pullbackSemiBiproduct h).k x) = S.k x :=
  fst_pullbackAddEquiv_symm S.p h _

/-- Second pullback projection on `(S.pullbackSemiBiproduct h).k x` is `0`. -/
@[simp, grind =]
theorem pullbackSemiBiproduct_snd_k (S : SemiBiproduct X A B) (h : C →+ B) (x : X) :
    (pullback.snd (AddMonCat.ofHom S.p) (AddMonCat.ofHom h))
      ((S.pullbackSemiBiproduct h).k x) = 0 :=
  snd_pullbackAddEquiv_symm S.p h _

/-- First pullback projection on `(S.pullbackSemiBiproduct h).s c` equals `S.s (h c)`. -/
@[simp, grind =]
theorem pullbackSemiBiproduct_fst_s (S : SemiBiproduct X A B) (h : C →+ B) (c : C) :
    (pullback.fst (AddMonCat.ofHom S.p) (AddMonCat.ofHom h))
      ((S.pullbackSemiBiproduct h).s c) = S.s (h c) :=
  fst_pullbackAddEquiv_symm S.p h _

/-- Second pullback projection on `(S.pullbackSemiBiproduct h).s c` equals `c`. -/
@[simp, grind =]
theorem pullbackSemiBiproduct_snd_s (S : SemiBiproduct X A B) (h : C →+ B) (c : C) :
    (pullback.snd (AddMonCat.ofHom S.p) (AddMonCat.ofHom h))
      ((S.pullbackSemiBiproduct h).s c) = c :=
  snd_pullbackAddEquiv_symm S.p h _

/-- The pullback projection induces a morphism `(id_X, π₁, h)` of semi-biproducts from
`S.pullbackSemiBiproduct h` to `S`. -/
noncomputable def pullbackSemiBiproductHom (S : SemiBiproduct X A B) (h : C →+ B) :
    SemiBiproductHom (S.pullbackSemiBiproduct h) S where
  f₁ := AddMonoidHom.id X
  f₂ := (pullback.fst (AddMonCat.ofHom S.p) (AddMonCat.ofHom h)).hom
  f₃ := h
  comm_k x := S.pullbackSemiBiproduct_fst_k h x
  comm_p w := by
    simpa [pullbackSemiBiproduct_p] using ConcreteCategory.congr_hom pullback.condition w
  comm_s c := S.pullbackSemiBiproduct_fst_s h c
  comm_q _ := rfl

end PullbackStability

end SemiBiproduct

end Papers.arxiv_2109_06278
