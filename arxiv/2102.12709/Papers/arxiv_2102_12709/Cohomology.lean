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

public import Papers.arxiv_2102_12709.Cocycle
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import Mathlib.LinearAlgebra.BilinearMap

import Mathlib.Tactic.Abel

/-!
# Central Extensions, Cohomological Classification, and Group Cohomology Comparison

Formalization of the end of Section 2.1 (central extensions built from 2-cocycles, Lemma 2.5,
and the bijective correspondence (2.11) between $\mathrm{Ext}(X, A)$ and $\mathrm{H}_N^2(X; A)$)
and Section 2.2 (the homomorphism
$\Lambda : \mathrm{H}_N^2(X; A) \to \mathrm{H}_{\mathrm{sym}}^2((X, +); A)$ of Proposition 2.6,
comparison with Mathlib's `groupCohomology.H2`, and the decomposition for trivial linear cycle
sets of Proposition 2.7) of Bardakov--Singh, *A Wells type exact sequence for non-degenerate
unitary solutions of the Yang--Baxter equation*.

## Main declarations

- `Papers.arxiv_2102_12709.CocycleExt.centralExtensionOfTwoCocycle`,
  `Papers.arxiv_2102_12709.CocycleExt.centralExtension`,
  `Papers.arxiv_2102_12709.CocycleExt.equivOfCoboundary`: central extension structure on
  $X \oplus_{f, g} A$ and equivalence induced by a normalized 2-coboundary.
- `Papers.arxiv_2102_12709.sectionF`, `Papers.arxiv_2102_12709.sectionG`,
  `Papers.arxiv_2102_12709.isTwoCocycle_section`,
  `Papers.arxiv_2102_12709.isNormalizedTwoCocycle_section_iff`,
  `Papers.arxiv_2102_12709.sectionCocycleExtEquiv`,
  `Papers.arxiv_2102_12709.sectionNormalizedCocycleExtEquiv`,
  `Papers.arxiv_2102_12709.section_sub_isTwoCoboundary`,
  `Papers.arxiv_2102_12709.sectionZ2N_sub_mem_B2N`: Lemma 2.5.
- `Papers.arxiv_2102_12709.extEquivH2N`: bijective correspondence
  $\mathrm{Ext}(X, A) \simeq \mathrm{H}_N^2(X; A)$ (equation (2.11)).
- `Papers.arxiv_2102_12709.GroupZ2N`, `Papers.arxiv_2102_12709.GroupH2`,
  `Papers.arxiv_2102_12709.SymGroupZ2N`, `Papers.arxiv_2102_12709.SymGroupH2`,
  `Papers.arxiv_2102_12709.groupCohomologySymH2`,
  `Papers.arxiv_2102_12709.groupH2AddEquivGroupCohomology`,
  `Papers.arxiv_2102_12709.symGroupH2AddEquivGroupCohomology`: normalized group cohomology,
  symmetric group cohomology, and explicit additive isomorphisms to `groupCohomology.H2`.
- `Papers.arxiv_2102_12709.lambdaHom`,
  `Papers.arxiv_2102_12709.lambdaGroupCohomologyHom`: homomorphism $\Lambda$ of Proposition 2.6.
- `Papers.arxiv_2102_12709.trivialH2NEquiv`,
  `Papers.arxiv_2102_12709.snd_trivialH2NEquiv`,
  `Papers.arxiv_2102_12709.lambdaHom_surjective_of_isTrivial`,
  `Papers.arxiv_2102_12709.trivialH2NEquivGroupCohomology`: Proposition 2.7.

## Source correspondence

- `cohomology-extensions-cycle-sets-12July2021.tex`, Sections 2.1--2.2 (lines 252--324):
  - Central extension $0 \to A \to X \oplus_{f, g} A \to X \to 0$ ↔
    `CocycleExt.centralExtensionOfTwoCocycle`, `CocycleExt.centralExtension`.
  - Lemma 2.5 (``) ↔ `isTwoCocycle_section`,
    `isNormalizedTwoCocycle_section_iff`, `sectionCocycleExtEquiv`,
    `sectionNormalizedCocycleExtEquiv`, `section_sub_isTwoCoboundary`, `sectionZ2N_sub_mem_B2N`.
  - Equation (2.11) (``) ↔ `extEquivH2N`.
  - Proposition 2.6 (``) ↔ `lambdaHom`,
    `lambdaGroupCohomologyHom`.
  - Proposition 2.7 (``) ↔ `trivialH2NEquiv`,
    `snd_trivialH2NEquiv`, `lambdaHom_surjective_of_isTrivial`,
    `trivialH2NEquivGroupCohomology`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_12709

open YangBaxter.CycleSet (sigma)
open TrivialLinearCycleSet (ofAdd)

attribute [local instance] BundledCentralExtension.instLinearCycleSet
universe u v

section CocycleExtCentralExtension

variable {X A : Type*} [LinearCycleSet X] [AddCommGroup A]

namespace CocycleExt

/-- Inclusion $a \mapsto (0, a - g(0, 0))$ of `TrivialLinearCycleSet` $A$ into
$X \oplus_{f, g} A$ for any 2-cocycle $(f, g)$. -/
def inlOfTwoCocycle {f g : X × X → A} (hcoc : IsTwoCocycle X A f g) :
    @LinearCycleSetHom (TrivialLinearCycleSet A) (CocycleExt X A f g) _
      (CocycleExt.instLinearCycleSet hcoc) :=
  let _ := CocycleExt.instLinearCycleSet hcoc
  { toFun := fun a ↦ ⟨0, a.toAdd - g (0, 0)⟩
    map_zero' := by
      ext
      · rfl
      · change (0 : A) - g (0, 0) = -g (0, 0); abel
    map_add' := fun a b ↦ by
      ext
      · exact (add_zero (0 : X)).symm
      · change a.toAdd + b.toAdd - g (0, 0) =
          (a.toAdd - g (0, 0)) + (b.toAdd - g (0, 0)) + g (0, 0)
        abel
    map_sigma' := fun a b ↦ by
      ext
      · exact (LinearCycleSet.sigma_zero_left (0 : X)).symm
      · change b.toAdd - g (0, 0) = (b.toAdd - g (0, 0)) + f (0, 0)
        rw [hcoc.f_zero_left 0, add_zero] }

@[simp, grind =]
theorem inlOfTwoCocycle_apply {f g : X × X → A} (hcoc : IsTwoCocycle X A f g)
    (a : TrivialLinearCycleSet A) :
    inlOfTwoCocycle hcoc a = ⟨0, a.toAdd - g (0, 0)⟩ := by rfl

/-- Projection $(x, a) \mapsto x$ from $X \oplus_{f, g} A$ to $X$ for any 2-cocycle $(f, g)$. -/
def rightHomOfTwoCocycle {f g : X × X → A} (hcoc : IsTwoCocycle X A f g) :
    @LinearCycleSetHom (CocycleExt X A f g) X (CocycleExt.instLinearCycleSet hcoc) _ :=
  let _ := CocycleExt.instLinearCycleSet hcoc
  { toFun := fun p ↦ p.fst, map_zero' := rfl, map_add' := fun _ _ ↦ rfl,
    map_sigma' := fun _ _ ↦ rfl }

@[simp, grind =]
theorem rightHomOfTwoCocycle_apply {f g : X × X → A} (hcoc : IsTwoCocycle X A f g)
    (p : CocycleExt X A f g) : rightHomOfTwoCocycle hcoc p = p.fst := by rfl

/-- Central extension $0 \to A \to X \oplus_{f, g} A \to X \to 0$ associated to an arbitrary
2-cocycle $(f, g)$. -/
def centralExtensionOfTwoCocycle {f g : X × X → A} (hcoc : IsTwoCocycle X A f g) :
    @CentralExtension X A (CocycleExt X A f g) _ _ (CocycleExt.instLinearCycleSet hcoc) :=
  let _ := CocycleExt.instLinearCycleSet hcoc
  { inl := inlOfTwoCocycle hcoc
    rightHom := rightHomOfTwoCocycle hcoc
    inl_injective := fun _ _ h ↦
      TrivialLinearCycleSet.ext (sub_left_inj.mp (congrArg CocycleExt.snd h))
    range_inl_eq_ker_rightHom := by
      ext p
      change (∃ a : TrivialLinearCycleSet A, inlOfTwoCocycle hcoc a = p) ↔ p.fst = 0
      refine ⟨fun ⟨_, ha⟩ ↦ by rw [← ha]; rfl, fun hp ↦ ⟨ofAdd (p.snd + g (0, 0)), ?_⟩⟩
      ext
      · exact hp.symm
      · change p.snd + g (0, 0) - g (0, 0) = p.snd; abel
    rightHom_surjective := fun x ↦ ⟨⟨x, 0⟩, rfl⟩
    inl_central := by
      rintro p _ ⟨a, rfl⟩
      refine ⟨?_, ?_⟩
      · ext
        · exact LinearCycleSet.sigma_zero_right p.fst
        · change (a.toAdd - g (0, 0)) + f (p.fst, 0) = a.toAdd - g (0, 0)
          rw [hcoc.f_zero_right p.fst, add_zero]
      · ext
        · exact LinearCycleSet.sigma_zero_left p.fst
        · change p.snd + f (0, p.fst) = p.snd; rw [hcoc.f_zero_left p.fst, add_zero] }

@[simp, grind =]
theorem centralExtensionOfTwoCocycle_inl {f g : X × X → A} (hcoc : IsTwoCocycle X A f g) :
    @CentralExtension.inl _ _ _ _ _ (CocycleExt.instLinearCycleSet hcoc)
      (centralExtensionOfTwoCocycle hcoc) = inlOfTwoCocycle hcoc := by rfl

@[simp, grind =]
theorem centralExtensionOfTwoCocycle_rightHom {f g : X × X → A} (hcoc : IsTwoCocycle X A f g) :
    @CentralExtension.rightHom _ _ _ _ _ (CocycleExt.instLinearCycleSet hcoc)
      (centralExtensionOfTwoCocycle hcoc) = rightHomOfTwoCocycle hcoc := by rfl

/-- Inclusion $a \mapsto (0, a)$ of `TrivialLinearCycleSet` $A$ into $X \oplus_{f, g} A$
for a normalized 2-cocycle $c = (f, g) \in \mathrm{Z}_N^2(X; A)$. -/
def inl (c : Z2N X A) :
    @LinearCycleSetHom (TrivialLinearCycleSet A) (CocycleExt X A c.f c.g) _
      (CocycleExt.instLinearCycleSet c.isNormalized.toIsTwoCocycle) :=
  let _ := CocycleExt.instLinearCycleSet c.isNormalized.toIsTwoCocycle
  { toFun := fun a ↦ ⟨0, a.toAdd⟩
    map_zero' := by
      ext
      · rfl
      · change (0 : A) = -c.g (0, 0); rw [c.isNormalized.g_zero_zero, neg_zero]
    map_add' := fun a b ↦ by
      ext
      · exact (add_zero (0 : X)).symm
      · change a.toAdd + b.toAdd = a.toAdd + b.toAdd + c.g (0, 0)
        rw [c.isNormalized.g_zero_zero, add_zero]
    map_sigma' := fun a b ↦ by
      ext
      · exact (LinearCycleSet.sigma_zero_left (0 : X)).symm
      · change b.toAdd = b.toAdd + c.f (0, 0)
        rw [c.isNormalized.toIsTwoCocycle.f_zero_left 0, add_zero] }

@[simp, grind =]
theorem inl_apply (c : Z2N X A) (a : TrivialLinearCycleSet A) : inl c a = ⟨0, a.toAdd⟩ := by rfl

theorem inlOfTwoCocycle_eq_inl (c : Z2N X A) :
    inlOfTwoCocycle c.isNormalized.toIsTwoCocycle = inl c := by
  let _ := CocycleExt.instLinearCycleSet c.isNormalized.toIsTwoCocycle
  ext a
  · rfl
  · change a.toAdd - c.g (0, 0) = a.toAdd; rw [c.isNormalized.g_zero_zero, sub_zero]

/-- Projection $(x, a) \mapsto x$ from $X \oplus_{f, g} A$ to $X$ for a normalized 2-cocycle
$c = (f, g) \in \mathrm{Z}_N^2(X; A)$. -/
def rightHom (c : Z2N X A) :
    @LinearCycleSetHom (CocycleExt X A c.f c.g) X
      (CocycleExt.instLinearCycleSet c.isNormalized.toIsTwoCocycle) _ :=
  rightHomOfTwoCocycle c.isNormalized.toIsTwoCocycle

@[simp, grind =]
theorem rightHom_apply (c : Z2N X A) (p : CocycleExt X A c.f c.g) : rightHom c p = p.fst := by rfl

/-- Central extension $0 \to A \xrightarrow{i} X \oplus_{f, g} A \xrightarrow{\pi} X \to 0$ with
$i(a) = (0, a)$ and $\pi(x, a) = x$ for a normalized 2-cocycle
$c = (f, g) \in \mathrm{Z}_N^2(X; A)$. -/
def centralExtension (c : Z2N X A) :
    @CentralExtension X A (CocycleExt X A c.f c.g) _ _
      (CocycleExt.instLinearCycleSet c.isNormalized.toIsTwoCocycle) :=
  let _ := CocycleExt.instLinearCycleSet c.isNormalized.toIsTwoCocycle
  { inl := inl c
    rightHom := rightHom c
    inl_injective := fun _ _ h ↦ TrivialLinearCycleSet.ext (congrArg CocycleExt.snd h)
    range_inl_eq_ker_rightHom := by
      ext p
      change (∃ a : TrivialLinearCycleSet A, inl c a = p) ↔ p.fst = 0
      refine ⟨fun ⟨_, ha⟩ ↦ by rw [← ha]; rfl, fun hp ↦ ⟨ofAdd p.snd, ?_⟩⟩
      ext
      · exact hp.symm
      · rfl
    rightHom_surjective := fun x ↦ ⟨⟨x, 0⟩, rfl⟩
    inl_central := by
      rintro p _ ⟨a, rfl⟩
      refine ⟨?_, ?_⟩
      · ext
        · exact LinearCycleSet.sigma_zero_right p.fst
        · change a.toAdd + c.f (p.fst, 0) = a.toAdd
          rw [c.isNormalized.toIsTwoCocycle.f_zero_right p.fst, add_zero]
      · ext
        · exact LinearCycleSet.sigma_zero_left p.fst
        · change p.snd + c.f (0, p.fst) = p.snd
          rw [c.isNormalized.toIsTwoCocycle.f_zero_left p.fst, add_zero] }

@[simp, grind =]
theorem centralExtension_inl (c : Z2N X A) :
    @CentralExtension.inl _ _ _ _ _
      (CocycleExt.instLinearCycleSet c.isNormalized.toIsTwoCocycle)
      (centralExtension c) = inl c := by rfl

@[simp, grind =]
theorem centralExtension_rightHom (c : Z2N X A) :
    @CentralExtension.rightHom _ _ _ _ _
      (CocycleExt.instLinearCycleSet c.isNormalized.toIsTwoCocycle)
      (centralExtension c) = rightHom c := by rfl

/-- Canonical normalized section $x \mapsto (x, 0)$ of `CocycleExt.centralExtension` $c$. -/
def canonicalSection (c : Z2N X A) (x : X) : CocycleExt X A c.f c.g := ⟨x, 0⟩

@[simp, grind =]
theorem canonicalSection_apply (c : Z2N X A) (x : X) : canonicalSection c x = ⟨x, 0⟩ := by rfl

theorem canonicalSection_rightInverse (c : Z2N X A) :
    Function.RightInverse (canonicalSection c)
      (@CentralExtension.rightHom _ _ _ _ _
        (CocycleExt.instLinearCycleSet c.isNormalized.toIsTwoCocycle)
        (centralExtension c)) := fun _ ↦ rfl

theorem canonicalSection_zero (c : Z2N X A) :
    canonicalSection c 0 =
      @Zero.zero (CocycleExt X A c.f c.g)
        (CocycleExt.instLinearCycleSet c.isNormalized.toIsTwoCocycle).toAddCommGroup.toZero := by
  ext
  · rfl
  · change (0 : A) = -c.g (0, 0); rw [c.isNormalized.g_zero_zero, neg_zero]

/-- Equivalence between `CocycleExt.centralExtension` $c_1$ and `CocycleExt.centralExtension`
$c_2$ induced by a normalized 1-cochain $\lambda : X \to A$ with $\lambda(0) = 0$ and
$c_2 - c_1 = \delta^1 \lambda$. -/
def equivOfCoboundary {c₁ c₂ : Z2N X A} (lam : X → A) (h0 : lam 0 = 0)
    (hdiff : c₂ - c₁ = coboundaryZ2N lam h0) :
    @CentralExtension.Equiv _ _ _ _ _
      (CocycleExt.instLinearCycleSet c₁.isNormalized.toIsTwoCocycle)
      (centralExtension c₁) _
      (CocycleExt.instLinearCycleSet c₂.isNormalized.toIsTwoCocycle)
      (centralExtension c₂) :=
  let _ := CocycleExt.instLinearCycleSet c₁.isNormalized.toIsTwoCocycle
  let _ := CocycleExt.instLinearCycleSet c₂.isNormalized.toIsTwoCocycle
  have hf : ∀ x y : X, c₂.f (x, y) - c₁.f (x, y) = lam (sigma x y) - lam y :=
    fun x y ↦ congrFun (congrArg Z2N.f hdiff) (x, y)
  have hg : ∀ x y : X, c₂.g (x, y) - c₁.g (x, y) = lam (x + y) - lam x - lam y :=
    fun x y ↦ congrFun (congrArg Z2N.g hdiff) (x, y)
  { toFun := fun p ↦ ⟨p.fst, p.snd + lam p.fst⟩
    invFun := fun q ↦ ⟨q.fst, q.snd - lam q.fst⟩
    left_inv := fun p ↦ by ext <;> simp
    right_inv := fun q ↦ by ext <;> simp
    map_add' := fun p q ↦ by
      ext
      · rfl
      · change p.snd + q.snd + c₁.g (p.fst, q.fst) + lam (p.fst + q.fst) =
          (p.snd + lam p.fst) + (q.snd + lam q.fst) + c₂.g (p.fst, q.fst)
        rw [← sub_eq_zero]
        calc
          _ = (lam (p.fst + q.fst) - lam p.fst - lam q.fst) -
                (c₂.g (p.fst, q.fst) - c₁.g (p.fst, q.fst)) := by abel
          _ = 0 := by rw [hg p.fst q.fst, sub_self]
    map_sigma' := fun p q ↦ by
      ext
      · rfl
      · change q.snd + c₁.f (p.fst, q.fst) + lam (sigma p.fst q.fst) =
          (q.snd + lam q.fst) + c₂.f (p.fst, q.fst)
        rw [← sub_eq_zero]
        calc
          _ = (lam (sigma p.fst q.fst) - lam q.fst) -
                (c₂.f (p.fst, q.fst) - c₁.f (p.fst, q.fst)) := by abel
          _ = 0 := by rw [hf p.fst q.fst, sub_self]
    inl_comm := fun a ↦ by
      ext
      · rfl
      · change a.toAdd + lam 0 = a.toAdd; rw [h0, add_zero]
    rightHom_comm := fun _ ↦ rfl }

@[simp, grind =]
theorem equivOfCoboundary_apply {c₁ c₂ : Z2N X A} (lam : X → A) (h0 : lam 0 = 0)
    (hdiff : c₂ - c₁ = coboundaryZ2N lam h0) (p : CocycleExt X A c₁.f c₁.g) :
    equivOfCoboundary lam h0 hdiff p = ⟨p.fst, p.snd + lam p.fst⟩ := by rfl

end CocycleExt

end CocycleExtCentralExtension

section ExtensionToCocycle

variable {X A E : Type*} [LinearCycleSet X] [AddCommGroup A] [LinearCycleSet E]

/-- Adding a central element from `S.inl` to the left argument of $\sigma$ does not change the
left translation. -/
@[simp, grind =]
theorem CentralExtension.sigma_add_inl_left (S : CentralExtension X A E) (e₁ e₂ : E)
    (a : TrivialLinearCycleSet A) : sigma (e₁ + S.inl a) e₂ = sigma e₁ e₂ := by
  rw [LinearCycleSet.add_sigma, S.sigma_inl_right, S.sigma_inl_left]

/-- Adding a central element from `S.inl` to the right argument of $\sigma$ shifts the output
by the same central element. -/
@[simp, grind =]
theorem CentralExtension.sigma_add_inl_right (S : CentralExtension X A E) (e₁ e₂ : E)
    (a : TrivialLinearCycleSet A) : sigma e₁ (e₂ + S.inl a) = sigma e₁ e₂ + S.inl a := by
  rw [LinearCycleSet.sigma_add, S.sigma_inl_right]

/-- Every central extension admits a normalized set-theoretic section $s : X \to E$ satisfying
$\pi \circ s = \mathrm{id}_X$ and $s(0) = 0$. -/
theorem CentralExtension.exists_normalized_section (S : CentralExtension X A E) :
    ∃ s : X → E, Function.RightInverse s S.rightHom ∧ s 0 = 0 := by
  classical
  let s₀ : X → E := fun x ↦ Classical.choose (S.rightHom_surjective x)
  refine ⟨fun x ↦ if x = 0 then 0 else s₀ x, fun x ↦ ?_, by simp⟩
  dsimp only
  split_ifs with hx
  · rw [hx, map_zero]
  · exact Classical.choose_spec (S.rightHom_surjective x)

/-- The $E$-valued map $(x, y) \mapsto s(x) \cdot s(y) - s(x \cdot y)$ induced by a section
$s : X \to E$. -/
def sectionCocycleF (s : X → E) (p : X × X) : E :=
  sigma (s p.1) (s p.2) - s (sigma p.1 p.2)

/-- The $E$-valued map $(x, y) \mapsto s(x) + s(y) - s(x + y)$ induced by a section
$s : X \to E$. -/
def sectionCocycleG (s : X → E) (p : X × X) : E := s p.1 + s p.2 - s (p.1 + p.2)

@[simp, grind =]
theorem sectionCocycleF_apply (s : X → E) (x y : X) :
    sectionCocycleF s (x, y) = sigma (s x) (s y) - s (sigma x y) := by rfl

@[simp, grind =]
theorem sectionCocycleG_apply (s : X → E) (x y : X) :
    sectionCocycleG s (x, y) = s x + s y - s (x + y) := by rfl

/-- For a set-theoretic section $s$ of $\pi$, $s(x) \cdot s(y) - s(x \cdot y)$ lies in
$\mathrm{im}(i)$. -/
theorem sectionCocycleF_mem_range_inl (S : CentralExtension X A E) {s : X → E}
    (hs : Function.RightInverse s S.rightHom) (p : X × X) :
    sectionCocycleF s p ∈ Set.range S.inl := by
  rw [S.mem_range_inl_iff_rightHom_eq_zero, sectionCocycleF, map_sub,
    LinearCycleSetHom.map_sigma, hs p.1, hs p.2, hs (sigma p.1 p.2), sub_self]

/-- For a set-theoretic section $s$ of $\pi$, $s(x) + s(y) - s(x + y)$ lies in
$\mathrm{im}(i)$. -/
theorem sectionCocycleG_mem_range_inl (S : CentralExtension X A E) {s : X → E}
    (hs : Function.RightInverse s S.rightHom) (p : X × X) :
    sectionCocycleG s p ∈ Set.range S.inl := by
  rw [S.mem_range_inl_iff_rightHom_eq_zero, sectionCocycleG, map_sub, map_add,
    hs p.1, hs p.2, hs (p.1 + p.2), sub_self]

/-- The $A$-valued first cocycle component pulled back along $i$ from
$s(x) \cdot s(y) - s(x \cdot y)$. -/
noncomputable def sectionF (S : CentralExtension X A E) {s : X → E}
    (hs : Function.RightInverse s S.rightHom) (p : X × X) : A :=
  (Classical.choose (sectionCocycleF_mem_range_inl S hs p)).toAdd

/-- The $A$-valued second cocycle component pulled back along $i$ from
$s(x) + s(y) - s(x + y)$. -/
noncomputable def sectionG (S : CentralExtension X A E) {s : X → E}
    (hs : Function.RightInverse s S.rightHom) (p : X × X) : A :=
  (Classical.choose (sectionCocycleG_mem_range_inl S hs p)).toAdd

@[simp, grind =]
theorem inl_ofAdd_sectionF (S : CentralExtension X A E) {s : X → E}
    (hs : Function.RightInverse s S.rightHom) (x y : X) :
    S.inl (ofAdd (sectionF S hs (x, y))) = sigma (s x) (s y) - s (sigma x y) :=
  Classical.choose_spec (sectionCocycleF_mem_range_inl S hs (x, y))

@[simp, grind =]
theorem inl_ofAdd_sectionG (S : CentralExtension X A E) {s : X → E}
    (hs : Function.RightInverse s S.rightHom) (x y : X) :
    S.inl (ofAdd (sectionG S hs (x, y))) = s x + s y - s (x + y) :=
  Classical.choose_spec (sectionCocycleG_mem_range_inl S hs (x, y))

private lemma eq_of_inl_ofAdd_eq (S : CentralExtension X A E) {a b : A}
    (h : S.inl (ofAdd a) = S.inl (ofAdd b)) : a = b :=
  congrArg TrivialLinearCycleSet.toAdd (S.inl_injective h)

private lemma inl_ofAdd_add (S : CentralExtension X A E) (a b : A) :
    S.inl (ofAdd (a + b)) = S.inl (ofAdd a) + S.inl (ofAdd b) :=
  map_add S.inl (ofAdd a) (ofAdd b)

private lemma inl_ofAdd_sub (S : CentralExtension X A E) (a b : A) :
    S.inl (ofAdd (a - b)) = S.inl (ofAdd a) - S.inl (ofAdd b) :=
  map_sub S.inl (ofAdd a) (ofAdd b)

private lemma section_add_eq (S : CentralExtension X A E) {s : X → E}
    (hs : Function.RightInverse s S.rightHom) (x y : X) :
    s x + s y = s (x + y) + S.inl (ofAdd (sectionG S hs (x, y))) := by
  rw [inl_ofAdd_sectionG]; abel

private lemma section_sigma_eq (S : CentralExtension X A E) {s : X → E}
    (hs : Function.RightInverse s S.rightHom) (x y : X) :
    sigma (s x) (s y) = s (sigma x y) + S.inl (ofAdd (sectionF S hs (x, y))) := by
  rw [inl_ofAdd_sectionF]; abel

/-- The pair `(sectionF S hs, sectionG S hs)` induced by any set-theoretic section $s$ of a
central extension $S$ is a 2-cocycle of $X$ with coefficients in $A$. -/
theorem isTwoCocycle_section (S : CentralExtension X A E) {s : X → E}
    (hs : Function.RightInverse s S.rightHom) :
    IsTwoCocycle X A (sectionF S hs) (sectionG S hs) where
  g_symm x y := eq_of_inl_ofAdd_eq S (by
    simp only [inl_ofAdd_sectionG, add_comm x y, add_comm (s x) (s y)])
  g_cocycle x y z := eq_of_inl_ofAdd_eq S (by
    simp only [inl_ofAdd_add, inl_ofAdd_sectionG, add_assoc]; abel)
  f_add_left x y z := eq_of_inl_ofAdd_eq S (by
    have h1 : sigma (s x + s y) (s z) =
        s (sigma (x + y) z) + S.inl (ofAdd (sectionF S hs (x + y, z))) := by
      rw [section_add_eq S hs x y, S.sigma_add_inl_left, section_sigma_eq S hs (x + y) z]
    have h2 : sigma (s x + s y) (s z) = s (sigma (x + y) z) +
        S.inl (ofAdd (sectionF S hs (sigma x y, sigma x z) + sectionF S hs (x, z))) := by
      rw [LinearCycleSet.add_sigma, section_sigma_eq S hs x y, section_sigma_eq S hs x z,
        S.sigma_add_inl_left, S.sigma_add_inl_right,
        section_sigma_eq S hs (sigma x y) (sigma x z), ← LinearCycleSet.add_sigma,
        inl_ofAdd_add, add_assoc]
    exact add_left_cancel (h1.symm.trans h2))
  f_add_right x y z := eq_of_inl_ofAdd_eq S (by
    have h1 : sigma (s x) (s y + s z) = s (sigma x (y + z)) +
        S.inl (ofAdd (sectionF S hs (x, y + z))) + S.inl (ofAdd (sectionG S hs (y, z))) := by
      rw [section_add_eq S hs y z, S.sigma_add_inl_right, section_sigma_eq S hs x (y + z)]
    have h2 : sigma (s x) (s y + s z) = s (sigma x (y + z)) +
        S.inl (ofAdd (sectionG S hs (sigma x y, sigma x z))) +
        S.inl (ofAdd (sectionF S hs (x, y))) + S.inl (ofAdd (sectionF S hs (x, z))) := by
      rw [LinearCycleSet.sigma_add, section_sigma_eq S hs x y, section_sigma_eq S hs x z]
      have hadd := section_add_eq S hs (sigma x y) (sigma x z)
      rw [← LinearCycleSet.sigma_add] at hadd
      rw [show s (sigma x y) + S.inl (ofAdd (sectionF S hs (x, y))) +
            (s (sigma x z) + S.inl (ofAdd (sectionF S hs (x, z)))) =
          (s (sigma x y) + s (sigma x z)) + S.inl (ofAdd (sectionF S hs (x, y))) +
            S.inl (ofAdd (sectionF S hs (x, z))) by abel, hadd]
    have heq := h1.symm.trans h2
    simp only [inl_ofAdd_sub]
    rw [← sub_eq_zero]
    calc
      _ = (s (sigma x (y + z)) + S.inl (ofAdd (sectionF S hs (x, y + z))) +
            S.inl (ofAdd (sectionG S hs (y, z)))) -
          (s (sigma x (y + z)) + S.inl (ofAdd (sectionG S hs (sigma x y, sigma x z))) +
            S.inl (ofAdd (sectionF S hs (x, y))) +
            S.inl (ofAdd (sectionF S hs (x, z)))) := by abel
      _ = 0 := by rw [heq, sub_self])

/-- The 2-cocycle `(sectionF S hs, sectionG S hs)` is normalized if and only if $s(0) = 0$. -/
theorem isNormalizedTwoCocycle_section_iff (S : CentralExtension X A E) {s : X → E}
    (hs : Function.RightInverse s S.rightHom) :
    IsNormalizedTwoCocycle X A (sectionF S hs) (sectionG S hs) ↔ s 0 = 0 := by
  have hg0 : S.inl (ofAdd (sectionG S hs (0, 0))) = s 0 := by
    rw [inl_ofAdd_sectionG, add_zero, add_sub_cancel_right]
  refine ⟨fun h ↦ by rw [← hg0, h.g_zero_zero]; exact map_zero S.inl,
    fun hs0 ↦ ⟨isTwoCocycle_section S hs,
      eq_of_inl_ofAdd_eq S (by rw [hg0, hs0]; exact (map_zero S.inl).symm)⟩⟩

/-- Normalized 2-cocycle in $\mathrm{Z}_N^2(X; A)$ attached to a normalized section $s$ of a
central extension $S$. -/
noncomputable def sectionZ2N (S : CentralExtension X A E) {s : X → E}
    (hs : Function.RightInverse s S.rightHom) (hs0 : s 0 = 0) : Z2N X A where
  f := sectionF S hs
  g := sectionG S hs
  isNormalized := (isNormalizedTwoCocycle_section_iff S hs).mpr hs0

@[simp, grind =]
theorem sectionZ2N_f (S : CentralExtension X A E) {s : X → E}
    (hs : Function.RightInverse s S.rightHom) (hs0 : s 0 = 0) :
    (sectionZ2N S hs hs0).f = sectionF S hs := by rfl

@[simp, grind =]
theorem sectionZ2N_g (S : CentralExtension X A E) {s : X → E}
    (hs : Function.RightInverse s S.rightHom) (hs0 : s 0 = 0) :
    (sectionZ2N S hs hs0).g = sectionG S hs := by rfl

private lemma sub_section_mem_range_inl (S : CentralExtension X A E) {s : X → E}
    (hs : Function.RightInverse s S.rightHom) (e : E) :
    e - s (S.rightHom e) ∈ Set.range S.inl := by
  rw [S.mem_range_inl_iff_rightHom_eq_zero, map_sub, hs (S.rightHom e), sub_self]

/-- Equivalence between $X \oplus_{f, g} A$ and $E$ for any set-theoretic section $s$ of a
central extension $S$ (not necessarily normalized). -/
noncomputable def sectionCocycleExtEquiv (S : CentralExtension X A E) {s : X → E}
    (hs : Function.RightInverse s S.rightHom) :
    @CentralExtension.Equiv _ _ _ _ _ (CocycleExt.instLinearCycleSet (isTwoCocycle_section S hs))
      (CocycleExt.centralExtensionOfTwoCocycle (isTwoCocycle_section S hs)) _ _ S :=
  let _ := CocycleExt.instLinearCycleSet (isTwoCocycle_section S hs)
  { toFun := fun p ↦ s p.fst + S.inl (ofAdd p.snd)
    invFun := fun e ↦ ⟨S.rightHom e, (Classical.choose (sub_section_mem_range_inl S hs e)).toAdd⟩
    left_inv := fun p ↦ by
      have hfst : S.rightHom (s p.fst + S.inl (ofAdd p.snd)) = p.fst := by
        rw [map_add, hs p.fst, S.rightHom_inl, add_zero]
      ext
      · exact hfst
      · apply eq_of_inl_ofAdd_eq S
        have hspec := Classical.choose_spec
          (sub_section_mem_range_inl S hs (s p.fst + S.inl (ofAdd p.snd)))
        change S.inl (Classical.choose _) = _
        rw [hspec, hfst, add_sub_cancel_left]
    right_inv := fun e ↦ by
      have hspec := Classical.choose_spec (sub_section_mem_range_inl S hs e)
      change s (S.rightHom e) + S.inl (Classical.choose _) = e
      rw [hspec]; abel
    map_add' := fun p q ↦ by
      change s (p.fst + q.fst) + S.inl (ofAdd (p.snd + q.snd + sectionG S hs (p.fst, q.fst))) =
        (s p.fst + S.inl (ofAdd p.snd)) + (s q.fst + S.inl (ofAdd q.snd))
      simp only [inl_ofAdd_add, inl_ofAdd_sectionG]; abel
    map_sigma' := fun p q ↦ by
      change s (sigma p.fst q.fst) + S.inl (ofAdd (q.snd + sectionF S hs (p.fst, q.fst))) =
        sigma (s p.fst + S.inl (ofAdd p.snd)) (s q.fst + S.inl (ofAdd q.snd))
      rw [S.sigma_add_inl_left, S.sigma_add_inl_right, inl_ofAdd_add, inl_ofAdd_sectionF]; abel
    inl_comm := fun a ↦ by
      change s 0 + S.inl (ofAdd (a.toAdd - sectionG S hs (0, 0))) = S.inl a
      rw [inl_ofAdd_sub, inl_ofAdd_sectionG, add_zero]; abel
    rightHom_comm := fun p ↦ by
      change S.rightHom (s p.fst + S.inl (ofAdd p.snd)) = p.fst
      rw [map_add, hs p.fst, S.rightHom_inl, add_zero] }

@[simp, grind =]
theorem sectionCocycleExtEquiv_apply (S : CentralExtension X A E) {s : X → E}
    (hs : Function.RightInverse s S.rightHom)
    (p : CocycleExt X A (sectionF S hs) (sectionG S hs)) :
    sectionCocycleExtEquiv S hs p = s p.fst + S.inl (ofAdd p.snd) := by rfl

/-- Equivalence between `CocycleExt.centralExtension (sectionZ2N S hs hs0)` and $S$ for a
normalized section $s$ ($s(0) = 0$). -/
noncomputable def sectionNormalizedCocycleExtEquiv (S : CentralExtension X A E) {s : X → E}
    (hs : Function.RightInverse s S.rightHom) (hs0 : s 0 = 0) :
    @CentralExtension.Equiv _ _ _ _ _
      (CocycleExt.instLinearCycleSet (sectionZ2N S hs hs0).isNormalized.toIsTwoCocycle)
      (CocycleExt.centralExtension (sectionZ2N S hs hs0)) _ _ S :=
  let _ := CocycleExt.instLinearCycleSet (sectionZ2N S hs hs0).isNormalized.toIsTwoCocycle
  { toFun := fun p ↦ s p.fst + S.inl (ofAdd p.snd)
    invFun := fun e ↦ ⟨S.rightHom e, (Classical.choose (sub_section_mem_range_inl S hs e)).toAdd⟩
    left_inv := (sectionCocycleExtEquiv S hs).left_inv
    right_inv := (sectionCocycleExtEquiv S hs).right_inv
    map_add' := fun p q ↦ by
      change s (p.fst + q.fst) + S.inl (ofAdd (p.snd + q.snd + sectionG S hs (p.fst, q.fst))) =
        (s p.fst + S.inl (ofAdd p.snd)) + (s q.fst + S.inl (ofAdd q.snd))
      simp only [inl_ofAdd_add, inl_ofAdd_sectionG]; abel
    map_sigma' := fun p q ↦ by
      change s (sigma p.fst q.fst) + S.inl (ofAdd (q.snd + sectionF S hs (p.fst, q.fst))) =
        sigma (s p.fst + S.inl (ofAdd p.snd)) (s q.fst + S.inl (ofAdd q.snd))
      rw [S.sigma_add_inl_left, S.sigma_add_inl_right, inl_ofAdd_add, inl_ofAdd_sectionF]; abel
    inl_comm := fun a ↦ by change s 0 + S.inl a = S.inl a; rw [hs0, zero_add]
    rightHom_comm := fun p ↦ by
      change S.rightHom (s p.fst + S.inl (ofAdd p.snd)) = p.fst
      rw [map_add, hs p.fst, S.rightHom_inl, add_zero] }

@[simp, grind =]
theorem sectionNormalizedCocycleExtEquiv_apply (S : CentralExtension X A E) {s : X → E}
    (hs : Function.RightInverse s S.rightHom) (hs0 : s 0 = 0)
    (p : CocycleExt X A (sectionZ2N S hs hs0).f (sectionZ2N S hs hs0).g) :
    sectionNormalizedCocycleExtEquiv S hs hs0 p = s p.fst + S.inl (ofAdd p.snd) := by rfl

private lemma section_diff_mem_range_inl (S : CentralExtension X A E) {s s' : X → E}
    (hs : Function.RightInverse s S.rightHom) (hs' : Function.RightInverse s' S.rightHom)
    (x : X) : s x - s' x ∈ Set.range S.inl := by
  rw [S.mem_range_inl_iff_rightHom_eq_zero, map_sub, hs x, hs' x, sub_self]

/-- The 2-cocycles associated to two sections $s, s'$ of the same central extension $S$ differ
by a 2-coboundary. -/
theorem section_sub_isTwoCoboundary (S : CentralExtension X A E) {s s' : X → E}
    (hs : Function.RightInverse s S.rightHom) (hs' : Function.RightInverse s' S.rightHom) :
    IsTwoCoboundary X A (sectionF S hs' - sectionF S hs) (sectionG S hs' - sectionG S hs) := by
  let lam : X → A := fun x ↦ (Classical.choose (section_diff_mem_range_inl S hs hs' x)).toAdd
  have hlam : ∀ x : X, S.inl (ofAdd (lam x)) = s x - s' x :=
    fun x ↦ Classical.choose_spec (section_diff_mem_range_inl S hs hs' x)
  have hs_eq : ∀ x : X, s x = s' x + S.inl (ofAdd (lam x)) := fun x ↦ by rw [hlam x]; abel
  refine ⟨lam, funext fun ⟨x, y⟩ ↦ eq_of_inl_ofAdd_eq S ?_,
    funext fun ⟨x, y⟩ ↦ eq_of_inl_ofAdd_eq S ?_⟩
  · simp only [Pi.sub_apply, coboundaryF_apply, inl_ofAdd_sub, inl_ofAdd_sectionF, hlam]
    have hsig : sigma (s x) (s y) = sigma (s' x) (s' y) + S.inl (ofAdd (lam y)) := by
      rw [hs_eq x, hs_eq y, S.sigma_add_inl_left, S.sigma_add_inl_right]
    rw [hsig, hlam y]; abel
  · simp only [Pi.sub_apply, coboundaryG_apply, inl_ofAdd_sub, inl_ofAdd_sectionG, hlam]; abel

/-- The normalized 2-cocycles associated to two normalized sections $s, s'$ of the same central
extension $S$ differ by a normalized 2-coboundary. -/
theorem sectionZ2N_sub_mem_B2N (S : CentralExtension X A E) {s s' : X → E}
    (hs : Function.RightInverse s S.rightHom) (hs' : Function.RightInverse s' S.rightHom)
    (hs0 : s 0 = 0) (hs0' : s' 0 = 0) :
    sectionZ2N S hs' hs0' - sectionZ2N S hs hs0 ∈ B2N X A := by
  obtain ⟨lam, hf, hg⟩ := section_sub_isTwoCoboundary S hs hs'
  have hlam0 : lam 0 = 0 := by
    have hg0 := congrFun hg (0, 0)
    simp only [Pi.sub_apply, coboundaryG_apply, add_zero, sub_self, zero_sub] at hg0
    rw [((isNormalizedTwoCocycle_section_iff S hs).mpr hs0).g_zero_zero,
      ((isNormalizedTwoCocycle_section_iff S hs').mpr hs0').g_zero_zero, sub_self] at hg0
    exact neg_eq_zero.mp hg0.symm
  exact ⟨lam, hlam0, Z2N.ext hf.symm hg.symm⟩

/-- Two normalized sections of the same central extension define the same cohomology class in
$\mathrm{H}_N^2(X; A)$. -/
theorem sectionZ2N_mk_eq (S : CentralExtension X A E) {s s' : X → E}
    (hs : Function.RightInverse s S.rightHom) (hs' : Function.RightInverse s' S.rightHom)
    (hs0 : s 0 = 0) (hs0' : s' 0 = 0) :
    (QuotientAddGroup.mk (sectionZ2N S hs hs0) : H2N X A) =
      QuotientAddGroup.mk (sectionZ2N S hs' hs0') := by
  rw [QuotientAddGroup.eq, neg_add_eq_sub]
  exact sectionZ2N_sub_mem_B2N S hs hs' hs0 hs0'

end ExtensionToCocycle

section ExtEquivH2N

variable (X : Type u) (A : Type v) [LinearCycleSet X] [AddCommGroup A]

private noncomputable def bundledClass (b : BundledCentralExtension X A) : H2N X A :=
  let hspec := Classical.choose_spec b.ext.exists_normalized_section
  QuotientAddGroup.mk (sectionZ2N b.ext hspec.1 hspec.2)

private lemma bundledClass_eq {b : BundledCentralExtension X A} {s : X → b.E}
    (hs : Function.RightInverse s b.ext.rightHom) (hs0 : s 0 = 0) :
    bundledClass X A b = QuotientAddGroup.mk (sectionZ2N b.ext hs hs0) :=
  sectionZ2N_mk_eq b.ext _ hs _ hs0

private lemma sectionZ2N_comp_equiv {E₁ E₂ : Type*} [LinearCycleSet E₁] [LinearCycleSet E₂]
    {S₁ : CentralExtension X A E₁} {S₂ : CentralExtension X A E₂} (e : S₁.Equiv S₂)
    {s : X → E₁} (hs : Function.RightInverse s S₁.rightHom) (hs0 : s 0 = 0) :
    have hs' : Function.RightInverse (e ∘ s) S₂.rightHom :=
      fun x ↦ by simp only [Function.comp_apply, e.rightHom_map, hs x]
    have hs0' : (e ∘ s) 0 = 0 := by simp only [Function.comp_apply, hs0, map_zero]
    sectionZ2N S₂ hs' hs0' = sectionZ2N S₁ hs hs0 := by
  intro hs' hs0'
  refine Z2N.ext (funext fun ⟨x, y⟩ ↦ eq_of_inl_ofAdd_eq S₂ ?_)
    (funext fun ⟨x, y⟩ ↦ eq_of_inl_ofAdd_eq S₂ ?_)
  · rw [sectionZ2N_f, sectionZ2N_f, inl_ofAdd_sectionF, ← e.map_inl, inl_ofAdd_sectionF, map_sub]
    change sigma (e (s x)) (e (s y)) - e (s (sigma x y)) =
      e.toLinearCycleSetEquiv (sigma (s x) (s y)) - e (s (sigma x y))
    rw [LinearCycleSetEquiv.map_sigma]; rfl
  · rw [sectionZ2N_g, sectionZ2N_g, inl_ofAdd_sectionG, ← e.map_inl, inl_ofAdd_sectionG,
      map_sub, map_add]; rfl

private lemma bundledClass_eq_of_equiv {b₁ b₂ : BundledCentralExtension X A}
    (h : EquivSetoid X A b₁ b₂) : bundledClass X A b₁ = bundledClass X A b₂ := by
  obtain ⟨e⟩ := h
  obtain ⟨s, hs, hs0⟩ := b₁.ext.exists_normalized_section
  have hs' : Function.RightInverse (e ∘ s) b₂.ext.rightHom :=
    fun x ↦ by simp only [Function.comp_apply, e.rightHom_map, hs x]
  have hs0' : (e ∘ s) 0 = 0 := by simp only [Function.comp_apply, hs0, map_zero]
  rw [bundledClass_eq X A hs hs0, bundledClass_eq X A hs' hs0',
    sectionZ2N_comp_equiv X A e hs hs0]

private def cocycleExtBundled (c : Z2N X A) : BundledCentralExtension X A where
  E := CocycleExt X A c.f c.g
  instLinearCycleSet := CocycleExt.instLinearCycleSet c.isNormalized.toIsTwoCocycle
  ext := CocycleExt.centralExtension c

private lemma sectionZ2N_canonical (c : Z2N X A) :
    @sectionZ2N X A _ _ _ (CocycleExt.instLinearCycleSet c.isNormalized.toIsTwoCocycle)
      (CocycleExt.centralExtension c) _
      (CocycleExt.canonicalSection_rightInverse c)
      (CocycleExt.canonicalSection_zero c) = c := by
  let _ := CocycleExt.instLinearCycleSet c.isNormalized.toIsTwoCocycle
  refine Z2N.ext (funext fun ⟨x, y⟩ ↦ eq_of_inl_ofAdd_eq (CocycleExt.centralExtension c) ?_)
    (funext fun ⟨x, y⟩ ↦ eq_of_inl_ofAdd_eq (CocycleExt.centralExtension c) ?_)
  · rw [sectionZ2N_f, inl_ofAdd_sectionF, sub_eq_iff_eq_add]
    ext
    · exact (zero_add _).symm
    · change 0 + c.f (x, y) = c.f (x, y) + 0 + c.g (0, sigma x y)
      rw [c.isNormalized.g_zero_left, add_zero, add_zero, zero_add]
  · rw [sectionZ2N_g, inl_ofAdd_sectionG, sub_eq_iff_eq_add]
    ext
    · exact (zero_add _).symm
    · change 0 + 0 + c.g (x, y) = c.g (x, y) + 0 + c.g (0, x + y)
      rw [c.isNormalized.g_zero_left]; abel

/-- Bijective correspondence $\mathrm{Ext}(X, A) \simeq \mathrm{H}_N^2(X; A)$ classifying central
extensions of a linear cycle set $X$ by an abelian group $A$ via normalized second cohomology. -/
noncomputable def extEquivH2N : Ext X A ≃ H2N X A where
  toFun := Quotient.lift (bundledClass X A) (fun _ _ h ↦ bundledClass_eq_of_equiv X A h)
  invFun := Quotient.lift
    (fun c : Z2N X A ↦ Quotient.mk (EquivSetoid X A) (cocycleExtBundled X A c))
    (fun c₁ c₂ h ↦ by
      apply Quotient.sound
      have hmem : c₂ - c₁ ∈ B2N X A := by
        rw [sub_eq_neg_add]; exact (QuotientAddGroup.leftRel_apply).mp h
      obtain ⟨lam, h0, hdiff⟩ := hmem
      exact ⟨CocycleExt.equivOfCoboundary lam h0 hdiff.symm⟩)
  left_inv q := Quotient.inductionOn q fun b ↦ by
    obtain ⟨s, hs, hs0⟩ := b.ext.exists_normalized_section
    change Quotient.lift _ _ (bundledClass X A b) = Quotient.mk (EquivSetoid X A) b
    rw [bundledClass_eq X A hs hs0]
    exact Quotient.sound ⟨sectionNormalizedCocycleExtEquiv b.ext hs hs0⟩
  right_inv q := Quotient.inductionOn q fun c ↦ by
    change bundledClass X A (cocycleExtBundled X A c) = QuotientAddGroup.mk c
    have h1 := bundledClass_eq X A (b := cocycleExtBundled X A c)
      (CocycleExt.canonicalSection_rightInverse c) (CocycleExt.canonicalSection_zero c)
    exact h1.trans (congrArg QuotientAddGroup.mk (sectionZ2N_canonical X A c))

theorem extEquivH2N_apply_mk (b : BundledCentralExtension X A) {s : X → b.E}
    (hs : Function.RightInverse s b.ext.rightHom) (hs0 : s 0 = 0) :
    extEquivH2N X A (Quotient.mk (EquivSetoid X A) b) =
      QuotientAddGroup.mk (sectionZ2N b.ext hs hs0) :=
  bundledClass_eq X A hs hs0

@[simp, grind =]
theorem extEquivH2N_symm_apply (c : Z2N X A) :
    (extEquivH2N X A).symm (QuotientAddGroup.mk c) =
      Quotient.mk (EquivSetoid X A)
        ⟨CocycleExt X A c.f c.g,
          CocycleExt.instLinearCycleSet c.isNormalized.toIsTwoCocycle,
          CocycleExt.centralExtension c⟩ := by rfl

end ExtEquivH2N

section GroupCohomologyComparison

section NormalizedGroupCohomology

variable (G A : Type*) [AddCommGroup G] [AddCommGroup A]

/-- Normalized group 2-cocycles $g : G \times G \to A$ of an additive abelian group $G$ with
coefficients in the trivial $G$-module $A$, satisfying
$g(x, y) + g(x + y, z) = g(y, z) + g(x, y + z)$ and $g(0, 0) = 0$. -/
structure GroupZ2N where
  /-- Underlying function $G \times G \to A$. -/
  toFun : G × G → A
  /-- Group 2-cocycle identity $g(x, y) + g(x + y, z) = g(y, z) + g(x, y + z)$. -/
  cocycle' : ∀ x y z : G, toFun (x, y) + toFun (x + y, z) = toFun (y, z) + toFun (x, y + z)
  /-- Normalization $g(0, 0) = 0$. -/
  map_zero_zero' : toFun (0, 0) = 0

variable {G A}

namespace GroupZ2N

instance instFunLike : FunLike (GroupZ2N G A) (G × G) A where
  coe g := g.toFun
  coe_injective g₁ g₂ h := by cases g₁; cases g₂; congr

@[ext]
theorem ext {g₁ g₂ : GroupZ2N G A} (h : ∀ x y : G, g₁ (x, y) = g₂ (x, y)) : g₁ = g₂ :=
  DFunLike.ext g₁ g₂ (Prod.forall.mpr h)

theorem cocycle (g : GroupZ2N G A) (x y z : G) :
    g (x, y) + g (x + y, z) = g (y, z) + g (x, y + z) := g.cocycle' x y z

@[grind =]
theorem map_zero_zero (g : GroupZ2N G A) : g (0, 0) = 0 := g.map_zero_zero'

@[simp, grind =]
theorem map_zero_left (g : GroupZ2N G A) (x : G) : g (0, x) = 0 := by
  have h := g.cocycle 0 0 x
  rw [zero_add, zero_add, g.map_zero_zero, zero_add] at h
  exact left_eq_add.mp h

@[simp, grind =]
theorem map_zero_right (g : GroupZ2N G A) (x : G) : g (x, 0) = 0 := by
  have h := g.cocycle x 0 0
  rw [add_zero, add_zero, g.map_zero_zero, zero_add] at h
  exact left_eq_add.mp h.symm

instance instAddCommGroup : AddCommGroup (GroupZ2N G A) where
  zero := { toFun := 0, cocycle' := fun _ _ _ ↦ by simp, map_zero_zero' := rfl }
  add g₁ g₂ :=
    { toFun := g₁ + g₂
      cocycle' := fun x y z ↦ by
        simp only [Pi.add_apply]; rw [add_add_add_comm, g₁.cocycle, g₂.cocycle, add_add_add_comm]
      map_zero_zero' := by simp }
  neg g :=
    { toFun := -g
      cocycle' := fun x y z ↦ by simp only [Pi.neg_apply]; rw [← neg_add, g.cocycle, neg_add]
      map_zero_zero' := by simp }
  sub g₁ g₂ :=
    { toFun := g₁ - g₂
      cocycle' := fun x y z ↦ by
        simp only [Pi.sub_apply]; rw [sub_add_sub_comm, g₁.cocycle, g₂.cocycle, sub_add_sub_comm]
      map_zero_zero' := by simp }
  nsmul n g :=
    { toFun := n • (g : G × G → A)
      cocycle' := fun x y z ↦ by simp only [Pi.smul_apply, ← smul_add, g.cocycle]
      map_zero_zero' := by simp }
  zsmul n g :=
    { toFun := n • (g : G × G → A)
      cocycle' := fun x y z ↦ by simp only [Pi.smul_apply, ← smul_add, g.cocycle]
      map_zero_zero' := by simp }
  add_assoc _ _ _ := ext fun _ _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ _ ↦ zero_add _
  add_zero _ := ext fun _ _ ↦ add_zero _
  neg_add_cancel _ := ext fun _ _ ↦ neg_add_cancel _
  sub_eq_add_neg _ _ := ext fun _ _ ↦ sub_eq_add_neg _ _
  nsmul_zero _ := ext fun _ _ ↦ zero_nsmul _
  nsmul_succ _ _ := ext fun _ _ ↦ succ_nsmul _ _
  zsmul_zero' _ := ext fun _ _ ↦ zero_zsmul _
  zsmul_succ' _ _ := ext fun _ _ ↦ SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := ext fun _ _ ↦ SubNegMonoid.zsmul_neg' _ _
  add_comm _ _ := ext fun _ _ ↦ add_comm _ _

@[simp, grind =] theorem zero_apply (p : G × G) : (0 : GroupZ2N G A) p = 0 := by rfl
@[simp, grind =] theorem add_apply (g₁ g₂ : GroupZ2N G A) (p : G × G) :
    (g₁ + g₂) p = g₁ p + g₂ p := by rfl
@[simp, grind =] theorem neg_apply (g : GroupZ2N G A) (p : G × G) : (-g) p = -g p := by rfl
@[simp, grind =] theorem sub_apply (g₁ g₂ : GroupZ2N G A) (p : G × G) :
    (g₁ - g₂) p = g₁ p - g₂ p := by rfl

end GroupZ2N

/-- Group 2-coboundary $(x, y) \mapsto \lambda(x + y) - \lambda(x) - \lambda(y)$ for
$\lambda : G \to A$. -/
def groupCoboundary (lam : G → A) (p : G × G) : A :=
  lam (p.1 + p.2) - lam p.1 - lam p.2

@[simp, grind =]
theorem groupCoboundary_apply (lam : G → A) (x y : G) :
    groupCoboundary lam (x, y) = lam (x + y) - lam x - lam y := by rfl

/-- Normalized group 2-coboundary bundled in `GroupZ2N G A`. -/
def groupCoboundaryZ2N (lam : G → A) (h0 : lam 0 = 0) : GroupZ2N G A where
  toFun := groupCoboundary lam
  cocycle' x y z := by simp only [groupCoboundary_apply, add_assoc]; abel
  map_zero_zero' := by simp only [groupCoboundary_apply, add_zero, h0, sub_zero]

@[simp, grind =]
theorem groupCoboundaryZ2N_apply (lam : G → A) (h0 : lam 0 = 0) (x y : G) :
    groupCoboundaryZ2N lam h0 (x, y) = lam (x + y) - lam x - lam y := by rfl

variable (G A)

/-- Subgroup of normalized group 2-coboundaries in `GroupZ2N G A`. -/
def GroupB2N : AddSubgroup (GroupZ2N G A) where
  carrier := {g | ∃ (lam : G → A) (h0 : lam 0 = 0), groupCoboundaryZ2N lam h0 = g}
  zero_mem' := ⟨0, rfl, GroupZ2N.ext fun _ _ ↦ by simp⟩
  add_mem' := by
    rintro _ _ ⟨lam₁, h₁, rfl⟩ ⟨lam₂, h₂, rfl⟩
    refine ⟨lam₁ + lam₂, by simp [h₁, h₂], GroupZ2N.ext fun x y ↦ ?_⟩
    simp only [GroupZ2N.add_apply, groupCoboundaryZ2N_apply, Pi.add_apply]; abel
  neg_mem' := by
    rintro _ ⟨lam, h0, rfl⟩
    refine ⟨-lam, by simp [h0], GroupZ2N.ext fun x y ↦ ?_⟩
    simp only [GroupZ2N.neg_apply, groupCoboundaryZ2N_apply, Pi.neg_apply]; abel

@[simp, grind =]
theorem mem_GroupB2N_iff {g : GroupZ2N G A} :
    g ∈ GroupB2N G A ↔ ∃ (lam : G → A) (h0 : lam 0 = 0), groupCoboundaryZ2N lam h0 = g := by
  exact Iff.rfl

/-- Second group cohomology $\mathrm{H}^2(G; A)$ of an abelian group $G$ with coefficients in the
trivial $G$-module $A$, presented via normalized 2-cocycles modulo normalized 2-coboundaries. -/
abbrev GroupH2 := GroupZ2N G A ⧸ GroupB2N G A

/-- Symmetric normalized group 2-cocycles $g : G \times G \to A$ of an additive abelian group $G$
with coefficients in $A$. -/
structure SymGroupZ2N extends GroupZ2N G A where
  /-- Symmetry $g(x, y) = g(y, x)$. -/
  symm' : ∀ x y : G, toFun (x, y) = toFun (y, x)

variable {G A}

namespace SymGroupZ2N

instance instFunLike : FunLike (SymGroupZ2N G A) (G × G) A where
  coe g := g.toFun
  coe_injective g₁ g₂ h := by cases g₁; cases g₂; congr; exact DFunLike.coe_injective h

@[ext]
theorem ext {g₁ g₂ : SymGroupZ2N G A} (h : ∀ x y : G, g₁ (x, y) = g₂ (x, y)) : g₁ = g₂ :=
  DFunLike.ext g₁ g₂ (Prod.forall.mpr h)

theorem symm (g : SymGroupZ2N G A) (x y : G) : g (x, y) = g (y, x) := g.symm' x y

theorem cocycle (g : SymGroupZ2N G A) (x y z : G) :
    g (x, y) + g (x + y, z) = g (y, z) + g (x, y + z) := g.cocycle' x y z

@[simp, grind =]
theorem map_zero_zero (g : SymGroupZ2N G A) : g (0, 0) = 0 := g.map_zero_zero'

@[simp, grind =]
theorem toGroupZ2N_apply (g : SymGroupZ2N G A) (p : G × G) : g.toGroupZ2N p = g p := by rfl

instance instAddCommGroup : AddCommGroup (SymGroupZ2N G A) where
  zero := { toGroupZ2N := 0, symm' := fun _ _ ↦ rfl }
  add g₁ g₂ :=
    { toGroupZ2N := g₁.toGroupZ2N + g₂.toGroupZ2N
      symm' := fun x y ↦ by
        change g₁ (x, y) + g₂ (x, y) = g₁ (y, x) + g₂ (y, x); rw [g₁.symm, g₂.symm] }
  neg g :=
    { toGroupZ2N := -g.toGroupZ2N
      symm' := fun x y ↦ by change -g (x, y) = -g (y, x); rw [g.symm] }
  sub g₁ g₂ :=
    { toGroupZ2N := g₁.toGroupZ2N - g₂.toGroupZ2N
      symm' := fun x y ↦ by
        change g₁ (x, y) - g₂ (x, y) = g₁ (y, x) - g₂ (y, x); rw [g₁.symm, g₂.symm] }
  nsmul n g :=
    { toGroupZ2N := n • g.toGroupZ2N
      symm' := fun x y ↦ by change n • g (x, y) = n • g (y, x); rw [g.symm x y] }
  zsmul n g :=
    { toGroupZ2N := n • g.toGroupZ2N
      symm' := fun x y ↦ by change n • g (x, y) = n • g (y, x); rw [g.symm x y] }
  add_assoc _ _ _ := ext fun _ _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ _ ↦ zero_add _
  add_zero _ := ext fun _ _ ↦ add_zero _
  neg_add_cancel _ := ext fun _ _ ↦ neg_add_cancel _
  sub_eq_add_neg _ _ := ext fun _ _ ↦ sub_eq_add_neg _ _
  nsmul_zero _ := ext fun _ _ ↦ zero_nsmul _
  nsmul_succ _ _ := ext fun _ _ ↦ succ_nsmul _ _
  zsmul_zero' _ := ext fun _ _ ↦ zero_zsmul _
  zsmul_succ' _ _ := ext fun _ _ ↦ SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := ext fun _ _ ↦ SubNegMonoid.zsmul_neg' _ _
  add_comm _ _ := ext fun _ _ ↦ add_comm _ _

@[simp, grind =] theorem zero_apply (p : G × G) : (0 : SymGroupZ2N G A) p = 0 := by rfl
@[simp, grind =] theorem add_apply (g₁ g₂ : SymGroupZ2N G A) (p : G × G) :
    (g₁ + g₂) p = g₁ p + g₂ p := by rfl
@[simp, grind =] theorem neg_apply (g : SymGroupZ2N G A) (p : G × G) : (-g) p = -g p := by rfl
@[simp, grind =] theorem sub_apply (g₁ g₂ : SymGroupZ2N G A) (p : G × G) :
    (g₁ - g₂) p = g₁ p - g₂ p := by rfl

end SymGroupZ2N

/-- Normalized symmetric group 2-coboundary bundled in `SymGroupZ2N G A`. -/
def symGroupCoboundaryZ2N (lam : G → A) (h0 : lam 0 = 0) : SymGroupZ2N G A where
  toGroupZ2N := groupCoboundaryZ2N lam h0
  symm' x y := by
    change lam (x + y) - lam x - lam y = lam (y + x) - lam y - lam x
    rw [add_comm x y]; abel

@[simp, grind =]
theorem symGroupCoboundaryZ2N_apply (lam : G → A) (h0 : lam 0 = 0) (x y : G) :
    symGroupCoboundaryZ2N lam h0 (x, y) = lam (x + y) - lam x - lam y := by rfl

variable (G A)

/-- Subgroup of normalized symmetric group 2-coboundaries in `SymGroupZ2N G A`. -/
def SymGroupB2N : AddSubgroup (SymGroupZ2N G A) where
  carrier := {g | ∃ (lam : G → A) (h0 : lam 0 = 0), symGroupCoboundaryZ2N lam h0 = g}
  zero_mem' := ⟨0, rfl, SymGroupZ2N.ext fun _ _ ↦ by simp⟩
  add_mem' := by
    rintro _ _ ⟨lam₁, h₁, rfl⟩ ⟨lam₂, h₂, rfl⟩
    refine ⟨lam₁ + lam₂, by simp [h₁, h₂], SymGroupZ2N.ext fun x y ↦ ?_⟩
    simp only [SymGroupZ2N.add_apply, symGroupCoboundaryZ2N_apply, Pi.add_apply]; abel
  neg_mem' := by
    rintro _ ⟨lam, h0, rfl⟩
    refine ⟨-lam, by simp [h0], SymGroupZ2N.ext fun x y ↦ ?_⟩
    simp only [SymGroupZ2N.neg_apply, symGroupCoboundaryZ2N_apply, Pi.neg_apply]; abel

@[simp, grind =]
theorem mem_SymGroupB2N_iff {g : SymGroupZ2N G A} :
    g ∈ SymGroupB2N G A ↔ ∃ (lam : G → A) (h0 : lam 0 = 0), symGroupCoboundaryZ2N lam h0 = g := by
  exact Iff.rfl

/-- Symmetric second group cohomology $\mathrm{H}_{\mathrm{sym}}^2(G; A)$ of an abelian group $G$
with coefficients in the trivial $G$-module $A$. -/
abbrev SymGroupH2 := SymGroupZ2N G A ⧸ SymGroupB2N G A

/-- Canonical additive homomorphism from symmetric group cohomology into full group cohomology. -/
def SymGroupH2.toGroupH2 : SymGroupH2 G A →+ GroupH2 G A :=
  QuotientAddGroup.map (SymGroupB2N G A) (GroupB2N G A)
    { toFun := SymGroupZ2N.toGroupZ2N, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (by rintro _ ⟨lam, h0, rfl⟩; exact ⟨lam, h0, rfl⟩)

@[simp, grind =]
theorem SymGroupH2.toGroupH2_mk (g : SymGroupZ2N G A) :
    SymGroupH2.toGroupH2 G A (QuotientAddGroup.mk g) = QuotientAddGroup.mk g.toGroupZ2N := by rfl

/-- Symmetric group cohomology injects into full group cohomology. -/
theorem SymGroupH2.toGroupH2_injective : Function.Injective (SymGroupH2.toGroupH2 G A) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  refine QuotientAddGroup.induction_on q (fun g hg ↦ ?_) hq
  rw [SymGroupH2.toGroupH2_mk, QuotientAddGroup.eq_zero_iff] at hg
  obtain ⟨lam, h0, hlam⟩ := hg
  rw [QuotientAddGroup.eq_zero_iff]
  exact ⟨lam, h0, SymGroupZ2N.ext fun x y ↦ congrArg (fun k : GroupZ2N G A ↦ k (x, y)) hlam⟩

end NormalizedGroupCohomology

section MathlibGroupCohomologyBridge

variable (G A : Type) [AddCommGroup G] [AddCommGroup A]

/-- Embedding of normalized group 2-cocycles `GroupZ2N G A` into Mathlib's
`groupCohomology.cocycles₂ (Rep.trivial ℤ (Multiplicative G) A)`. -/
def groupZ2NToCocycles₂ :
    GroupZ2N G A →+ groupCohomology.cocycles₂ (Rep.trivial ℤ (Multiplicative G) A) where
  toFun g :=
    ⟨fun p ↦ g (p.1.toAdd, p.2.toAdd),
      (groupCohomology.mem_cocycles₂_iff (A := Rep.trivial ℤ (Multiplicative G) A) _).mpr
        fun x y z ↦ by
          change g ((x * y).toAdd, z.toAdd) + g (x.toAdd, y.toAdd) =
            g (y.toAdd, z.toAdd) + g (x.toAdd, (y * z).toAdd)
          rw [toAdd_mul, toAdd_mul, add_comm (g (x.toAdd + y.toAdd, z.toAdd)), g.cocycle]⟩
  map_zero' := by ext _ _; rfl
  map_add' _ _ := by ext _ _; rfl

@[simp, grind =]
theorem groupZ2NToCocycles₂_apply (g : GroupZ2N G A) (p : Multiplicative G × Multiplicative G) :
    groupZ2NToCocycles₂ G A g p = g (p.1.toAdd, p.2.toAdd) := by rfl

private lemma groupZ2NToCocycles₂_mem_coboundaries₂_iff (g : GroupZ2N G A) :
    (groupZ2NToCocycles₂ G A g : Multiplicative G × Multiplicative G → A) ∈
        groupCohomology.coboundaries₂ (Rep.trivial ℤ (Multiplicative G) A) ↔
      g ∈ GroupB2N G A := by
  refine ⟨?_, ?_⟩
  · rintro ⟨φ, hφ⟩
    have hval : ∀ x y : G,
        φ (Multiplicative.ofAdd y) - φ (Multiplicative.ofAdd (x + y)) +
          φ (Multiplicative.ofAdd x) = g (x, y) := fun x y ↦ by
      have h := congrFun hφ (Multiplicative.ofAdd x, Multiplicative.ofAdd y)
      change φ (Multiplicative.ofAdd y) -
          φ (Multiplicative.ofAdd x * Multiplicative.ofAdd y) +
          φ (Multiplicative.ofAdd x) = g (x, y) at h
      simpa only [← ofAdd_add] using h
    have hφ0 : φ (Multiplicative.ofAdd (0 : G)) = 0 := by
      have h0 := hval 0 0
      rw [add_zero, sub_self, zero_add, g.map_zero_zero] at h0
      exact h0
    refine ⟨fun x ↦ -φ (Multiplicative.ofAdd x), ?_, GroupZ2N.ext fun x y ↦ ?_⟩
    · change -φ (Multiplicative.ofAdd (0 : G)) = 0; rw [hφ0, neg_zero]
    · rw [groupCoboundaryZ2N_apply, ← hval x y]; abel
  · rintro ⟨lam, h0, rfl⟩
    refine ⟨fun x ↦ -lam x.toAdd, funext fun ⟨x, y⟩ ↦ ?_⟩
    change -lam y.toAdd - (-lam (x * y).toAdd) + (-lam x.toAdd) =
      lam (x.toAdd + y.toAdd) - lam x.toAdd - lam y.toAdd
    rw [toAdd_mul]; abel

private def cocycles₂Normalize
    (f : groupCohomology.cocycles₂ (Rep.trivial ℤ (Multiplicative G) A)) : GroupZ2N G A where
  toFun p := f (Multiplicative.ofAdd p.1, Multiplicative.ofAdd p.2) - f (1, 1)
  cocycle' x y z := by
    have h := (groupCohomology.mem_cocycles₂_iff (A := Rep.trivial ℤ (Multiplicative G) A) f).mp
      f.2 (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) (Multiplicative.ofAdd z)
    change f (Multiplicative.ofAdd x * Multiplicative.ofAdd y, Multiplicative.ofAdd z) +
        f (Multiplicative.ofAdd x, Multiplicative.ofAdd y) =
      f (Multiplicative.ofAdd y, Multiplicative.ofAdd z) +
        f (Multiplicative.ofAdd x, Multiplicative.ofAdd y * Multiplicative.ofAdd z) at h
    rw [← ofAdd_add, ← ofAdd_add] at h
    rw [← sub_eq_zero]
    calc
      _ = (f (Multiplicative.ofAdd (x + y), Multiplicative.ofAdd z) +
            f (Multiplicative.ofAdd x, Multiplicative.ofAdd y)) -
          (f (Multiplicative.ofAdd y, Multiplicative.ofAdd z) +
            f (Multiplicative.ofAdd x, Multiplicative.ofAdd (y + z))) := by abel
      _ = 0 := by rw [h, sub_self]
  map_zero_zero' := sub_self _

private lemma H2π_groupZ2NToCocycles₂_normalize
    (f : groupCohomology.cocycles₂ (Rep.trivial ℤ (Multiplicative G) A)) :
    groupCohomology.H2π (Rep.trivial ℤ (Multiplicative G) A)
        (groupZ2NToCocycles₂ G A (cocycles₂Normalize G A f)) =
      groupCohomology.H2π (Rep.trivial ℤ (Multiplicative G) A) f := by
  rw [groupCohomology.H2π_eq_iff]
  refine ⟨fun _ ↦ -f (1, 1), funext fun ⟨x, y⟩ ↦ ?_⟩
  change -f (1, 1) - (-f (1, 1)) + (-f (1, 1)) = (f (x, y) - f (1, 1)) - f (x, y)
  abel

private noncomputable def groupH2ToGroupCohomologyHom :
    GroupH2 G A →+ groupCohomology.H2 (Rep.trivial ℤ (Multiplicative G) A) :=
  QuotientAddGroup.lift (GroupB2N G A)
    ((groupCohomology.H2π (Rep.trivial ℤ (Multiplicative G) A)).hom.toAddMonoidHom.comp
      (groupZ2NToCocycles₂ G A))
    (fun g hg ↦ by
      change groupCohomology.H2π (Rep.trivial ℤ (Multiplicative G) A)
        (groupZ2NToCocycles₂ G A g) = 0
      rw [groupCohomology.H2π_eq_zero_iff, groupZ2NToCocycles₂_mem_coboundaries₂_iff]
      exact hg)

/-- Explicit additive group isomorphism between normalized group cohomology `GroupH2 G A` and
Mathlib's `groupCohomology.H2 (Rep.trivial ℤ (Multiplicative G) A)`. -/
noncomputable def groupH2AddEquivGroupCohomology :
    GroupH2 G A ≃+ groupCohomology.H2 (Rep.trivial ℤ (Multiplicative G) A) :=
  AddEquiv.ofBijective (groupH2ToGroupCohomologyHom G A)
    ⟨by
      rw [injective_iff_map_eq_zero]
      intro q hq
      refine QuotientAddGroup.induction_on q (fun g hg ↦ ?_) hq
      change groupCohomology.H2π (Rep.trivial ℤ (Multiplicative G) A)
        (groupZ2NToCocycles₂ G A g) = 0 at hg
      rw [groupCohomology.H2π_eq_zero_iff, groupZ2NToCocycles₂_mem_coboundaries₂_iff] at hg
      exact (QuotientAddGroup.eq_zero_iff g).mpr hg,
     fun c ↦ groupCohomology.H2_induction_on c fun f ↦
      ⟨QuotientAddGroup.mk (cocycles₂Normalize G A f),
        H2π_groupZ2NToCocycles₂_normalize G A f⟩⟩

@[simp, grind =]
theorem groupH2AddEquivGroupCohomology_mk (g : GroupZ2N G A) :
    groupH2AddEquivGroupCohomology G A (QuotientAddGroup.mk g) =
      groupCohomology.H2π (Rep.trivial ℤ (Multiplicative G) A) (groupZ2NToCocycles₂ G A g) := by rfl

/-- The symmetric subgroup $\mathrm{H}_{\mathrm{sym}}^2(G; A)$ inside Mathlib's
`groupCohomology.H2 (Rep.trivial ℤ (Multiplicative G) A)`, consisting of cohomology classes
represented by symmetric 2-cocycles. -/
def groupCohomologySymH2 :
    AddSubgroup (groupCohomology.H2 (Rep.trivial ℤ (Multiplicative G) A)) where
  carrier :=
    {c | ∃ f : groupCohomology.cocycles₂ (Rep.trivial ℤ (Multiplicative G) A),
      (∀ x y : Multiplicative G, f (x, y) = f (y, x)) ∧
        groupCohomology.H2π (Rep.trivial ℤ (Multiplicative G) A) f = c}
  zero_mem' := ⟨0, fun _ _ ↦ rfl, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨f₁, hf₁, rfl⟩ ⟨f₂, hf₂, rfl⟩
    exact ⟨f₁ + f₂, fun x y ↦ congrArg₂ (· + ·) (hf₁ x y) (hf₂ x y), map_add _ f₁ f₂⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨-f, fun x y ↦ congrArg Neg.neg (hf x y), map_neg _ f⟩

@[simp, grind =]
theorem mem_groupCohomologySymH2_iff
    {c : groupCohomology.H2 (Rep.trivial ℤ (Multiplicative G) A)} :
    c ∈ groupCohomologySymH2 G A ↔
      ∃ f : groupCohomology.cocycles₂ (Rep.trivial ℤ (Multiplicative G) A),
        (∀ x y : Multiplicative G, f (x, y) = f (y, x)) ∧
          groupCohomology.H2π (Rep.trivial ℤ (Multiplicative G) A) f = c := by exact Iff.rfl

private noncomputable def symGroupH2ToGroupCohomologyHom :
    SymGroupH2 G A →+ groupCohomologySymH2 G A :=
  ((groupH2AddEquivGroupCohomology G A).toAddMonoidHom.comp (SymGroupH2.toGroupH2 G A)).codRestrict
    (groupCohomologySymH2 G A) fun q ↦
      QuotientAddGroup.induction_on q fun g ↦
        ⟨groupZ2NToCocycles₂ G A g.toGroupZ2N, fun x y ↦ g.symm x.toAdd y.toAdd,
          (groupH2AddEquivGroupCohomology_mk G A g.toGroupZ2N).symm⟩

/-- Explicit additive group isomorphism between `SymGroupH2 G A` and the symmetric subgroup
`groupCohomologySymH2 G A` of Mathlib's `groupCohomology.H2`. -/
noncomputable def symGroupH2AddEquivGroupCohomology :
    SymGroupH2 G A ≃+ groupCohomologySymH2 G A :=
  AddEquiv.ofBijective (symGroupH2ToGroupCohomologyHom G A)
    ⟨fun q₁ q₂ h ↦ SymGroupH2.toGroupH2_injective G A
        ((groupH2AddEquivGroupCohomology G A).injective (congrArg Subtype.val h)),
     fun ⟨_, f, hsymm, hf⟩ ↦ by
      let g : SymGroupZ2N G A :=
        { toGroupZ2N := cocycles₂Normalize G A f
          symm' := fun x y ↦ by
            change f (Multiplicative.ofAdd x, Multiplicative.ofAdd y) - f (1, 1) =
              f (Multiplicative.ofAdd y, Multiplicative.ofAdd x) - f (1, 1)
            rw [hsymm] }
      refine ⟨QuotientAddGroup.mk g, Subtype.ext ?_⟩
      exact (H2π_groupZ2NToCocycles₂_normalize G A f).trans hf⟩

@[simp, grind =]
theorem coe_symGroupH2AddEquivGroupCohomology_mk (g : SymGroupZ2N G A) :
    (symGroupH2AddEquivGroupCohomology G A (QuotientAddGroup.mk g) :
        groupCohomology.H2 (Rep.trivial ℤ (Multiplicative G) A)) =
      groupCohomology.H2π (Rep.trivial ℤ (Multiplicative G) A)
        (groupZ2NToCocycles₂ G A g.toGroupZ2N) := by rfl

end MathlibGroupCohomologyBridge

end GroupCohomologyComparison

section LambdaHomomorphism

section PolyLambda

variable (X A : Type*) [LinearCycleSet X] [AddCommGroup A]

/-- Forgetful additive homomorphism sending a normalized linear cycle set 2-cocycle $(f, g)$ to
its symmetric group 2-cocycle component $g$. -/
def Z2N.toSymGroupZ2N : Z2N X A →+ SymGroupZ2N X A where
  toFun c :=
    { toFun := c.g
      cocycle' := c.isNormalized.g_cocycle
      map_zero_zero' := c.isNormalized.g_zero_zero
      symm' := c.isNormalized.g_symm }
  map_zero' := rfl
  map_add' _ _ := rfl

variable {X A} in
@[simp, grind =]
theorem Z2N.toSymGroupZ2N_apply (c : Z2N X A) (p : X × X) : Z2N.toSymGroupZ2N X A c p = c.g p := by
  rfl

/-- Group homomorphism $\Lambda : \mathrm{H}_N^2(X; A) \to \mathrm{H}_{\mathrm{sym}}^2((X, +); A)$
sending $[(f, g)] \mapsto [g]$. -/
def lambdaHom : H2N X A →+ SymGroupH2 X A :=
  QuotientAddGroup.map (B2N X A) (SymGroupB2N X A) (Z2N.toSymGroupZ2N X A)
    (by rintro _ ⟨lam, h0, rfl⟩; exact ⟨lam, h0, rfl⟩)

variable {X A} in
@[simp, grind =]
theorem lambdaHom_mk (c : Z2N X A) :
    lambdaHom X A (QuotientAddGroup.mk c) = QuotientAddGroup.mk (Z2N.toSymGroupZ2N X A c) := by rfl

end PolyLambda

/-- Group homomorphism $\Lambda : \mathrm{H}_N^2(X; A) \to \mathrm{H}_{\mathrm{sym}}^2((X, +); A)$
valued in the symmetric subgroup of Mathlib's `groupCohomology.H2`. -/
noncomputable def lambdaGroupCohomologyHom (X A : Type) [LinearCycleSet X] [AddCommGroup A] :
    H2N X A →+ groupCohomologySymH2 X A :=
  (symGroupH2AddEquivGroupCohomology X A).toAddMonoidHom.comp (lambdaHom X A)

theorem lambdaGroupCohomologyHom_def (X A : Type) [LinearCycleSet X] [AddCommGroup A] :
    lambdaGroupCohomologyHom X A =
      (symGroupH2AddEquivGroupCohomology X A).toAddMonoidHom.comp (lambdaHom X A) := by rfl

@[simp, grind =]
theorem lambdaGroupCohomologyHom_apply (X A : Type) [LinearCycleSet X] [AddCommGroup A]
    (x : H2N X A) :
    lambdaGroupCohomologyHom X A x = symGroupH2AddEquivGroupCohomology X A (lambdaHom X A x) := by
  rfl

end LambdaHomomorphism

section TrivialLinearCycleSetCohomology

section PolyTrivial

variable {X A : Type*} [LinearCycleSet X] [AddCommGroup A]

/-- For a trivial linear cycle set $X$, the first component $f$ of any normalized 2-cocycle
$(f, g) \in \mathrm{Z}_N^2(X; A)$ is a $\mathbb{Z}$-bilinear map $X \times X \to A$. -/
def bilinOfZ2N (hTriv : LinearCycleSet.IsTrivial X) (c : Z2N X A) :
    LinearMap.BilinMap ℤ X A :=
  have hadd_left : ∀ x₁ x₂ y : X, c.f (x₁ + x₂, y) = c.f (x₁, y) + c.f (x₂, y) := fun x₁ x₂ y ↦ by
    have h := c.isNormalized.f_add_left x₁ x₂ y
    rw [hTriv, hTriv, add_comm (c.f (x₂, y))] at h
    exact h
  have hadd_right : ∀ x y₁ y₂ : X, c.f (x, y₁ + y₂) = c.f (x, y₁) + c.f (x, y₂) := fun x y₁ y₂ ↦ by
    have h := c.isNormalized.f_add_right x y₁ y₂
    rw [hTriv, hTriv, sub_self, sub_eq_zero, sub_eq_iff_eq_add] at h
    rw [h, add_comm]
  LinearMap.mk₂ ℤ (fun x y ↦ c.f (x, y))
    hadd_left
    (fun n x y ↦
      ({ toFun := fun u ↦ c.f (u, y)
         map_zero' := c.isNormalized.toIsTwoCocycle.f_zero_left y
         map_add' := fun u v ↦ hadd_left u v y } : X →+ A).map_zsmul n x)
    hadd_right
    (fun n x y ↦
      ({ toFun := fun v ↦ c.f (x, v)
         map_zero' := c.isNormalized.toIsTwoCocycle.f_zero_right x
         map_add' := fun u v ↦ hadd_right x u v } : X →+ A).map_zsmul n y)

@[simp, grind =]
theorem bilinOfZ2N_apply (hTriv : LinearCycleSet.IsTrivial X) (c : Z2N X A) (x y : X) :
    bilinOfZ2N hTriv c x y = c.f (x, y) := by rfl

/-- Assemble a normalized 2-cocycle of a trivial linear cycle set $X$ from a $\mathbb{Z}$-bilinear
map $B : X \times X \to A$ and a symmetric normalized group 2-cocycle $g$. -/
def z2NOfBilinSym (hTriv : LinearCycleSet.IsTrivial X) (B : LinearMap.BilinMap ℤ X A)
    (g : SymGroupZ2N X A) : Z2N X A where
  f p := B p.1 p.2
  g := g
  isNormalized :=
    { g_symm := g.symm
      g_cocycle := g.cocycle
      f_add_left := fun x y z ↦ by rw [hTriv, hTriv, LinearMap.map_add₂, add_comm]
      f_add_right := fun x y z ↦ by rw [hTriv, hTriv, map_add, sub_self]; abel
      g_zero_zero := g.map_zero_zero }

@[simp, grind =]
theorem z2NOfBilinSym_f (hTriv : LinearCycleSet.IsTrivial X) (B : LinearMap.BilinMap ℤ X A)
    (g : SymGroupZ2N X A) (x y : X) : (z2NOfBilinSym hTriv B g).f (x, y) = B x y := by rfl

@[simp, grind =]
theorem z2NOfBilinSym_g (hTriv : LinearCycleSet.IsTrivial X) (B : LinearMap.BilinMap ℤ X A)
    (g : SymGroupZ2N X A) (p : X × X) : (z2NOfBilinSym hTriv B g).g p = g p := by rfl

variable (X A)

/-- Additive group isomorphism
$\mathrm{H}_N^2(X; A) \simeq_+ \mathrm{Bilin}(X^2, A) \times \mathrm{H}_{\mathrm{sym}}^2((X, +); A)$
for a trivial linear cycle set $X$. -/
def trivialH2NEquiv (hTriv : LinearCycleSet.IsTrivial X) :
    H2N X A ≃+ LinearMap.BilinMap ℤ X A × SymGroupH2 X A :=
  let toBilin : H2N X A →+ LinearMap.BilinMap ℤ X A :=
    QuotientAddGroup.lift (B2N X A)
      { toFun := bilinOfZ2N hTriv
        map_zero' := LinearMap.ext₂ fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ LinearMap.ext₂ fun _ _ ↦ rfl }
      (by
        rintro _ ⟨lam, h0, rfl⟩
        exact LinearMap.ext₂ fun x y ↦ by
          change lam (sigma x y) - lam y = 0; rw [hTriv, sub_self])
  let invSnd : SymGroupH2 X A →+ H2N X A :=
    QuotientAddGroup.map (SymGroupB2N X A) (B2N X A)
      { toFun := z2NOfBilinSym hTriv 0
        map_zero' := Z2N.ext rfl (funext fun _ ↦ rfl)
        map_add' := fun _ _ ↦ Z2N.ext (funext fun ⟨_, _⟩ ↦ by simp) rfl }
      (by
        rintro _ ⟨lam, h0, rfl⟩
        refine ⟨lam, h0, Z2N.ext (funext fun ⟨x, y⟩ ↦ ?_) rfl⟩
        change lam (sigma x y) - lam y = 0; rw [hTriv, sub_self])
  let invFst : LinearMap.BilinMap ℤ X A →+ H2N X A :=
    { toFun := fun B ↦ QuotientAddGroup.mk (z2NOfBilinSym hTriv B 0)
      map_zero' := by
        change QuotientAddGroup.mk (z2NOfBilinSym hTriv 0 0) = (0 : H2N X A)
        rw [show z2NOfBilinSym hTriv (0 : LinearMap.BilinMap ℤ X A) 0 = 0 from
          Z2N.ext rfl (funext fun _ ↦ rfl)]
        rfl
      map_add' := fun B₁ B₂ ↦ by
        have h : z2NOfBilinSym hTriv (B₁ + B₂) (0 : SymGroupZ2N X A) =
            z2NOfBilinSym hTriv B₁ 0 + z2NOfBilinSym hTriv B₂ 0 :=
          Z2N.ext (funext fun ⟨_, _⟩ ↦ rfl) (funext fun _ ↦ by simp)
        rw [h]; rfl }
  { toFun := toBilin.prod (lambdaHom X A)
    invFun := fun p ↦ invFst p.1 + invSnd p.2
    map_add' := map_add (toBilin.prod (lambdaHom X A))
    left_inv := fun q ↦ QuotientAddGroup.induction_on q fun c ↦ by
      have hc : z2NOfBilinSym hTriv (bilinOfZ2N hTriv c) 0 +
          z2NOfBilinSym hTriv 0 (Z2N.toSymGroupZ2N X A c) = c :=
        Z2N.ext (funext fun ⟨_, _⟩ ↦ by simp) (funext fun _ ↦ by simp)
      change QuotientAddGroup.mk (z2NOfBilinSym hTriv (bilinOfZ2N hTriv c) 0) +
          QuotientAddGroup.mk (z2NOfBilinSym hTriv 0 (Z2N.toSymGroupZ2N X A c)) =
        QuotientAddGroup.mk c
      rw [← QuotientAddGroup.mk_add, hc]
    right_inv := fun ⟨B, q⟩ ↦ QuotientAddGroup.induction_on q fun g ↦ by
      refine Prod.ext (LinearMap.ext₂ fun x y ↦ ?_) ?_
      · change bilinOfZ2N hTriv (z2NOfBilinSym hTriv B 0) x y +
            bilinOfZ2N hTriv (z2NOfBilinSym hTriv 0 g) x y = B x y
        simp
      · change lambdaHom X A
            (QuotientAddGroup.mk (z2NOfBilinSym hTriv B 0) +
              QuotientAddGroup.mk (z2NOfBilinSym hTriv 0 g)) =
          QuotientAddGroup.mk g
        rw [map_add, lambdaHom_mk, lambdaHom_mk, ← QuotientAddGroup.mk_add]
        exact congrArg QuotientAddGroup.mk (SymGroupZ2N.ext fun _ _ ↦ by simp) }

@[simp, grind =]
theorem trivialH2NEquiv_mk (hTriv : LinearCycleSet.IsTrivial X) (c : Z2N X A) :
    trivialH2NEquiv X A hTriv (QuotientAddGroup.mk c) =
      (bilinOfZ2N hTriv c, QuotientAddGroup.mk (Z2N.toSymGroupZ2N X A c)) := by rfl

@[simp, grind =]
theorem trivialH2NEquiv_symm_apply_mk (hTriv : LinearCycleSet.IsTrivial X)
    (B : LinearMap.BilinMap ℤ X A) (g : SymGroupZ2N X A) :
    (trivialH2NEquiv X A hTriv).symm (B, QuotientAddGroup.mk g) =
      QuotientAddGroup.mk (z2NOfBilinSym hTriv B g) := by
  apply (trivialH2NEquiv X A hTriv).injective
  rw [AddEquiv.apply_symm_apply, trivialH2NEquiv_mk]
  exact Prod.ext (LinearMap.ext₂ fun _ _ ↦ rfl) rfl

/-- Under `trivialH2NEquiv`, the second projection is the homomorphism `lambdaHom`. -/
@[simp, grind =]
theorem snd_trivialH2NEquiv (hTriv : LinearCycleSet.IsTrivial X) (x : H2N X A) :
    (trivialH2NEquiv X A hTriv x).2 = lambdaHom X A x := by rfl

/-- For a trivial linear cycle set $X$, the homomorphism
$\Lambda : \mathrm{H}_N^2(X; A) \to \mathrm{H}_{\mathrm{sym}}^2((X, +); A)$ is surjective. -/
theorem lambdaHom_surjective_of_isTrivial (hTriv : LinearCycleSet.IsTrivial X) :
    Function.Surjective (lambdaHom X A) := fun y ↦
  ⟨(trivialH2NEquiv X A hTriv).symm (0, y), by
    rw [← snd_trivialH2NEquiv X A hTriv, AddEquiv.apply_symm_apply]⟩

end PolyTrivial

/-- Additive group isomorphism
$\mathrm{H}_N^2(X; A) \simeq_+ \mathrm{Bilin}(X^2, A) \times \mathrm{H}_{\mathrm{sym}}^2((X, +); A)$
expressed directly with Mathlib's `groupCohomologySymH2`. -/
noncomputable def trivialH2NEquivGroupCohomology (X A : Type) [LinearCycleSet X]
    [AddCommGroup A] (hTriv : LinearCycleSet.IsTrivial X) :
    H2N X A ≃+ LinearMap.BilinMap ℤ X A × groupCohomologySymH2 X A :=
  (trivialH2NEquiv X A hTriv).trans
    ((AddEquiv.refl (LinearMap.BilinMap ℤ X A)).prodCongr (symGroupH2AddEquivGroupCohomology X A))

@[simp, grind =]
theorem snd_trivialH2NEquivGroupCohomology (X A : Type) [LinearCycleSet X] [AddCommGroup A]
    (hTriv : LinearCycleSet.IsTrivial X) (x : H2N X A) :
    (trivialH2NEquivGroupCohomology X A hTriv x).2 = lambdaGroupCohomologyHom X A x := by rfl

end TrivialLinearCycleSetCohomology

end Papers.arxiv_2102_12709
