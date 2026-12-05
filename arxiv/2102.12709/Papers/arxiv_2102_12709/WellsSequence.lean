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

public import Papers.arxiv_2102_12709.CohomologyAction
public import Mathlib.GroupTheory.Complement
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

import Mathlib.Tactic.Abel

/-!
# Wells Exact Sequence and 1-Cocycle Properties of the Wells Map

Formalization of Section 4 (the subgroup $\mathrm{Aut}_A(E)$, Propositions 4.1--4.4, Theorem 4.5,
Corollary 4.6, and the repaired Corollary 4.7) and Section 5 (Lemma 5.2 and Theorem 5.3) of
Bardakov--Singh, *A Wells type exact sequence for non-degenerate unitary solutions of the
Yang--Baxter equation*.

## Source correspondence

- `cohomology-extensions-cycle-sets-12July2021.tex`, Section 4 (``,
  lines 406--536):
  - Proposition 4.1 ↔ `AutA`, `mem_autA_iff`, `mem_autA_iff_range_inl_invariant`.
  - Proposition 4.2 (``, eqs. (4.6)--(4.7)) ↔ `cocycleExtMap`,
    `IsCocycleExtAutData`, `exists_aut_eq_cocycleExtMap_iff`, `autAOfData`.
  - Proposition 4.3 (``) ↔ `wellsPsi`, `mem_range_wellsPsi_iff`,
    `range_wellsPsi_eq_preimage_zero`, `range_wellsPsi_eq_stabilizer`.
  - Proposition 4.4 (``) ↔ `wellsIota`, `wellsIota_injective`,
    `range_wellsIota_eq_ker_wellsPsi`, `wellsIotaKerEquiv`.
  - Theorem 4.5 (``, eq. (4.12)) ↔ `wells_exact_sequence`.
  - Corollary 4.6 ↔ `wellsPsi_surjective_of_subsingleton_h2n`.
  - Repaired Corollary 4.7 ↔ `mem_range_wellsPsi_of_mem_aut_stabilizer`,
    `mem_range_wellsPsi_of_mem_addGroupAut_stabilizer`.
- `cohomology-extensions-cycle-sets-12July2021.tex`, Section 5 (``,
  lines 565--598):
  - Lemma 5.2 (``) ↔ `distribMulActionToMulAut`,
    `cocycle1EquivComplement`, `mem_cocycle1EquivComplement_iff`,
    `cocycle1EquivComplement_symm_apply`.
  - Theorem 5.3 (``) ↔ `h2nSemidirect_stabilizer_isComplement`,
    `wellsMap_isCocycle₁`, `wellsMap_sub_isCoboundary₁`.

## Formalization Notes

In Corollary 4.7, the source writes $\mathrm{Aut}(X)_{[f]}$ and $\mathbf{Aut}(A)_{[g]}$ as if
$[f, g]$ decoupled into separate classes $[f]$ and $[g]$. The valid hypotheses are the stabilizers
of the full class $[f, g] \in \mathrm{H}_N^2(X; A)$ under $\mathrm{Aut}(X) \times \{1\}$ and
$\{1\} \times \mathbf{Aut}(A)$; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2102_12709

open YangBaxter.CycleSet (sigma)

attribute [local instance] BundledCentralExtension.instLinearCycleSet
section CocycleExtInstance

variable {X A : Type*} [LinearCycleSet X] [AddCommGroup A]

/-- Canonical `LinearCycleSet` instance on `CocycleExt X A c.f c.g` for $c \in \mathrm{Z}_N^2$.
-/
instance instLinearCycleSetCocycleExtZ2N (c : Z2N X A) :
    LinearCycleSet (CocycleExt X A c.f c.g) :=
  CocycleExt.instLinearCycleSet c.isNormalized.toIsTwoCocycle

/-- In the cocycle extension of a normalized 2-cocycle, the zero element is `(0, 0)`. -/
@[simp]
theorem cocycleExt_zero_eq (c : Z2N X A) : (0 : CocycleExt X A c.f c.g) = ⟨0, 0⟩ := by
  ext
  · rfl
  · change -c.g (0, 0) = 0; rw [c.isNormalized.g_zero_zero, neg_zero]

/-- Addition in `CocycleExt X A c.f c.g` for a normalized 2-cocycle `c`. -/
@[simp]
theorem cocycleExt_add_eq (c : Z2N X A) (p q : CocycleExt X A c.f c.g) :
    p + q = ⟨p.fst + q.fst, p.snd + q.snd + c.g (p.fst, q.fst)⟩ := rfl

/-- Left multiplication $\sigma$ in `CocycleExt X A c.f c.g` for a normalized 2-cocycle `c`. -/
@[simp]
theorem cocycleExt_sigma_eq (c : Z2N X A) (p q : CocycleExt X A c.f c.g) :
    sigma p q = ⟨sigma p.fst q.fst, q.snd + c.f (p.fst, q.fst)⟩ := rfl

end CocycleExtInstance

section AutASubgroup

variable {X A : Type*} [LinearCycleSet X] [AddCommGroup A]

/-- The subgroup $\mathrm{Aut}_A(E) \le \mathrm{Aut}(E)$ of automorphisms of
$E = X \oplus_{f, g} A$ having the form $\psi(x, a) = (\phi(x), \lambda(x) + \theta(a))$ for some
$(\phi, \theta) \in \mathrm{Aut}(X) \times \mathbf{Aut}(A)$ and map $\lambda : X \to A$. -/
def AutA (c : Z2N X A) : Subgroup (Aut (CocycleExt X A c.f c.g)) where
  carrier := {ψ | ∃ (φ : Aut X) (θ : AddGroupAut A) (lam : X → A),
    ∀ (x : X) (a : A), ψ ⟨x, a⟩ = ⟨φ x, lam x + θ.toAdd a⟩}
  one_mem' := ⟨1, 1, 0, fun x a ↦ by simp⟩
  mul_mem' := by
    rintro ψ₁ ψ₂ ⟨φ₁, θ₁, lam₁, h₁⟩ ⟨φ₂, θ₂, lam₂, h₂⟩
    refine ⟨φ₁ * φ₂, θ₁ * θ₂, fun x ↦ lam₁ (φ₂ x) + θ₁.toAdd (lam₂ x), fun x a ↦ ?_⟩
    rw [Aut.mul_apply, h₂ x a, h₁]
    exact CocycleExt.ext rfl (by simp only [AddGroupAut.map_add, AddGroupAut.mul_apply, add_assoc])
  inv_mem' := by
    rintro ψ ⟨φ, θ, lam, h⟩
    refine ⟨φ⁻¹, θ⁻¹, fun x ↦ θ⁻¹.toAdd (-lam (φ⁻¹ x)), fun x a ↦ ?_⟩
    apply ψ.toEquiv.injective
    change ψ (ψ⁻¹ ⟨x, a⟩) = ψ _
    rw [Aut.inv_apply, LinearCycleSetEquiv.apply_symm_apply, h]
    exact CocycleExt.ext (LinearCycleSetEquiv.apply_symm_apply φ x).symm
      (by simp only [AddGroupAut.map_add, AddGroupAut.apply_inv_apply]; abel)

/-- Membership criterion for `AutA c`. -/
@[simp, grind =]
theorem mem_autA_iff (c : Z2N X A) (ψ : Aut (CocycleExt X A c.f c.g)) :
    ψ ∈ AutA c ↔ ∃ (φ : Aut X) (θ : AddGroupAut A) (lam : X → A),
      ∀ (x : X) (a : A), ψ ⟨x, a⟩ = ⟨φ x, lam x + θ.toAdd a⟩ := by rfl

/-- Any representation $\psi(x, a) = (\phi(x), \lambda(x) + \theta(a))$ of an automorphism of a
normalized cocycle extension satisfies $\lambda(0) = 0$. -/
theorem autA_lam_zero {c : Z2N X A} {ψ : Aut (CocycleExt X A c.f c.g)}
    {φ : Aut X} {θ : AddGroupAut A} {lam : X → A}
    (h : ∀ (x : X) (a : A), ψ ⟨x, a⟩ = ⟨φ x, lam x + θ.toAdd a⟩) : lam 0 = 0 := by
  have h0 : ψ 0 = 0 := map_zero ψ
  rw [cocycleExt_zero_eq, h 0 0] at h0
  simpa only [AddGroupAut.map_zero, add_zero] using congrArg CocycleExt.snd h0

/-- Uniqueness of the first component: $\phi(x) = (\psi(x, 0))_1$. -/
theorem autA_fst_eq {c : Z2N X A} {ψ : Aut (CocycleExt X A c.f c.g)}
    {φ : Aut X} {θ : AddGroupAut A} {lam : X → A}
    (h : ∀ (x : X) (a : A), ψ ⟨x, a⟩ = ⟨φ x, lam x + θ.toAdd a⟩) (x : X) :
    φ x = (ψ ⟨x, 0⟩).fst := by rw [h x 0]

/-- Uniqueness of the twisting map: $\lambda(x) = (\psi(x, 0))_2$. -/
theorem autA_lam_eq {c : Z2N X A} {ψ : Aut (CocycleExt X A c.f c.g)}
    {φ : Aut X} {θ : AddGroupAut A} {lam : X → A}
    (h : ∀ (x : X) (a : A), ψ ⟨x, a⟩ = ⟨φ x, lam x + θ.toAdd a⟩) (x : X) :
    lam x = (ψ ⟨x, 0⟩).snd := by
  rw [h x 0]; simp only [AddGroupAut.map_zero, add_zero]

/-- Uniqueness of the fiber automorphism: $\theta(a) = (\psi(0, a))_2$. -/
theorem autA_snd_eq {c : Z2N X A} {ψ : Aut (CocycleExt X A c.f c.g)}
    {φ : Aut X} {θ : AddGroupAut A} {lam : X → A}
    (h : ∀ (x : X) (a : A), ψ ⟨x, a⟩ = ⟨φ x, lam x + θ.toAdd a⟩) (a : A) :
    θ.toAdd a = (ψ ⟨0, a⟩).snd := by
  rw [h 0 a]; simp only [autA_lam_zero h, zero_add]

/-- Uniqueness of the triple $(\phi, \theta, \lambda)$ representing $\psi \in \mathrm{Aut}_A(E)$.
-/
theorem autA_data_unique {c : Z2N X A} {ψ : Aut (CocycleExt X A c.f c.g)}
    {φ₁ φ₂ : Aut X} {θ₁ θ₂ : AddGroupAut A} {lam₁ lam₂ : X → A}
    (h₁ : ∀ (x : X) (a : A), ψ ⟨x, a⟩ = ⟨φ₁ x, lam₁ x + θ₁.toAdd a⟩)
    (h₂ : ∀ (x : X) (a : A), ψ ⟨x, a⟩ = ⟨φ₂ x, lam₂ x + θ₂.toAdd a⟩) :
    φ₁ = φ₂ ∧ θ₁ = θ₂ ∧ lam₁ = lam₂ :=
  ⟨LinearCycleSetEquiv.ext fun x ↦ (autA_fst_eq h₁ x).trans (autA_fst_eq h₂ x).symm,
   Multiplicative.toAdd.injective (AddEquiv.ext fun a ↦
     (autA_snd_eq h₁ a).trans (autA_snd_eq h₂ a).symm),
   funext fun x ↦ (autA_lam_eq h₁ x).trans (autA_lam_eq h₂ x).symm⟩

private theorem cocycleExt_split (c : Z2N X A) (x : X) (a : A) :
    (⟨x, a⟩ : CocycleExt X A c.f c.g) = ⟨x, 0⟩ + ⟨0, a⟩ :=
  CocycleExt.ext (add_zero x).symm
    (by change a = 0 + a + c.g (x, 0); rw [c.isNormalized.g_zero_right x, zero_add, add_zero])

private theorem cocycleExt_inl_fst_eq_zero {c : Z2N X A} {ψ : Aut (CocycleExt X A c.f c.g)}
    (hinv : Set.range (CocycleExt.inl c) = ψ '' Set.range (CocycleExt.inl c)) (a : A) :
    (ψ ⟨0, a⟩).fst = 0 ∧ (ψ⁻¹ ⟨0, a⟩).fst = 0 := by
  have ha : (⟨0, a⟩ : CocycleExt X A c.f c.g) ∈ Set.range (CocycleExt.inl c) :=
    ⟨TrivialLinearCycleSet.ofAdd a, CocycleExt.inl_apply c _⟩
  have hmem : ψ ⟨0, a⟩ ∈ Set.range (CocycleExt.inl c) := by rw [hinv]; exact ⟨_, ha, rfl⟩
  rcases hmem with ⟨b, hb⟩
  have hmem' : (⟨0, a⟩ : CocycleExt X A c.f c.g) ∈ ψ '' Set.range (CocycleExt.inl c) := by
    rw [← hinv]; exact ha
  rcases hmem' with ⟨_, ⟨b', rfl⟩, hq⟩
  have h2' : ψ⁻¹ ⟨0, a⟩ = CocycleExt.inl c b' := by
    rw [← hq, Aut.inv_apply, LinearCycleSetEquiv.symm_apply_apply]
  exact ⟨by rw [← hb, CocycleExt.inl_apply], by rw [h2', CocycleExt.inl_apply]⟩

/-- Canonical characterization: $\psi \in \mathrm{Aut}_A(E)$ if and only if $\psi$ leaves the
embedded subgroup $i(A) = \mathrm{range}(\mathrm{inl})$ setwise invariant. -/
theorem mem_autA_iff_range_inl_invariant (c : Z2N X A) (ψ : Aut (CocycleExt X A c.f c.g)) :
    ψ ∈ AutA c ↔ Set.range (CocycleExt.inl c) = ψ '' Set.range (CocycleExt.inl c) := by
  constructor
  · rintro ⟨φ, θ, lam, h⟩
    ext p
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨CocycleExt.inl c (TrivialLinearCycleSet.ofAdd (θ⁻¹.toAdd a.toAdd)), ⟨_, rfl⟩, ?_⟩
      rw [CocycleExt.inl_apply, CocycleExt.inl_apply, h 0, map_zero, autA_lam_zero h, zero_add]
      exact CocycleExt.ext rfl (AddGroupAut.apply_inv_apply θ a.toAdd)
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      refine ⟨TrivialLinearCycleSet.ofAdd (θ.toAdd a.toAdd), ?_⟩
      rw [CocycleExt.inl_apply, CocycleExt.inl_apply, h 0, map_zero, autA_lam_zero h, zero_add]
  · intro hinv
    have hfst := cocycleExt_inl_fst_eq_zero hinv
    have hsplit : ∀ (e : Aut (CocycleExt X A c.f c.g)), (∀ a, (e ⟨0, a⟩).fst = 0) →
        ∀ (x : X) (a : A), e ⟨x, a⟩ = ⟨(e ⟨x, 0⟩).fst, (e ⟨x, 0⟩).snd + (e ⟨0, a⟩).snd⟩ :=
      fun e he x a ↦ by
        rw [cocycleExt_split c x a, map_add, cocycleExt_add_eq, he a, add_zero,
          c.isNormalized.g_zero_right]
        simp only [add_zero]
    have hψ := hsplit ψ (fun a ↦ (hfst a).1)
    have hψi := hsplit ψ⁻¹ (fun a ↦ (hfst a).2)
    let φ : Aut X :=
      { toFun := fun x ↦ (ψ ⟨x, 0⟩).fst
        invFun := fun x ↦ (ψ⁻¹ ⟨x, 0⟩).fst
        left_inv := fun x ↦ by
          have h := congrArg CocycleExt.fst (LinearCycleSetEquiv.symm_apply_apply ψ ⟨x, 0⟩)
          change (ψ⁻¹ (ψ ⟨x, 0⟩)).fst = x at h
          rw [show ψ ⟨x, 0⟩ = ⟨(ψ ⟨x, 0⟩).fst, (ψ ⟨x, 0⟩).snd⟩ from rfl, hψi] at h; exact h
        right_inv := fun x ↦ by
          have h := congrArg CocycleExt.fst (LinearCycleSetEquiv.apply_symm_apply ψ ⟨x, 0⟩)
          change (ψ (ψ⁻¹ ⟨x, 0⟩)).fst = x at h
          rw [show ψ⁻¹ ⟨x, 0⟩ = ⟨(ψ⁻¹ ⟨x, 0⟩).fst, (ψ⁻¹ ⟨x, 0⟩).snd⟩ from rfl, hψ] at h; exact h
        map_add' := fun x y ↦ by
          have ha : (⟨x, 0⟩ : CocycleExt X A c.f c.g) + ⟨y, 0⟩ = ⟨x + y, 0⟩ + ⟨0, c.g (x, y)⟩ := by
            rw [← cocycleExt_split c (x + y)]; ext <;> simp
          have h := congrArg CocycleExt.fst ((congrArg ψ ha).symm.trans (map_add ψ ⟨x, 0⟩ ⟨y, 0⟩))
          rw [map_add, cocycleExt_add_eq, cocycleExt_add_eq, (hfst (c.g (x, y))).1, add_zero] at h
          exact h
        map_sigma' := fun x y ↦ by
          have hs : sigma (⟨x, 0⟩ : CocycleExt X A c.f c.g) ⟨y, 0⟩ =
              ⟨sigma x y, 0⟩ + ⟨0, c.f (x, y)⟩ := by
            rw [← cocycleExt_split c (sigma x y)]; ext <;> simp
          have h := congrArg CocycleExt.fst
            ((congrArg ψ hs).symm.trans (LinearCycleSetEquiv.map_sigma ψ ⟨x, 0⟩ ⟨y, 0⟩))
          rw [map_add, cocycleExt_add_eq, cocycleExt_sigma_eq, (hfst (c.f (x, y))).1, add_zero] at h
          exact h }
    let θ : AddGroupAut A := Multiplicative.ofAdd
      { toFun := fun a ↦ (ψ ⟨0, a⟩).snd
        invFun := fun a ↦ (ψ⁻¹ ⟨0, a⟩).snd
        left_inv := fun a ↦ by
          have h := congrArg CocycleExt.snd (LinearCycleSetEquiv.symm_apply_apply ψ ⟨0, a⟩)
          rw [← Aut.inv_apply, show ψ ⟨0, a⟩ = ⟨0, (ψ ⟨0, a⟩).snd⟩ from
            CocycleExt.ext (hfst a).1 rfl] at h
          exact h
        right_inv := fun a ↦ by
          have h := congrArg CocycleExt.snd (LinearCycleSetEquiv.apply_symm_apply ψ ⟨0, a⟩)
          rw [← Aut.inv_apply, show ψ⁻¹ ⟨0, a⟩ = ⟨0, (ψ⁻¹ ⟨0, a⟩).snd⟩ from
            CocycleExt.ext (hfst a).2 rfl] at h
          exact h
        map_add' := fun a b ↦ by
          have ha : (⟨0, a + b⟩ : CocycleExt X A c.f c.g) = ⟨0, a⟩ + ⟨0, b⟩ :=
            CocycleExt.ext (add_zero (0 : X)).symm (by simp [c.isNormalized.g_zero_zero])
          have h := congrArg CocycleExt.snd ((congrArg ψ ha).trans (map_add ψ ⟨0, a⟩ ⟨0, b⟩))
          rw [cocycleExt_add_eq, (hfst a).1, (hfst b).1, c.isNormalized.g_zero_zero] at h
          simpa only [add_zero] using h }
    exact ⟨φ, θ, fun x ↦ (ψ ⟨x, 0⟩).snd, hψ⟩

end AutASubgroup

section AutCriterion

variable {X A : Type*} [LinearCycleSet X] [AddCommGroup A]

/-- Underlying bijection $(x, a) \mapsto (\phi(x), \lambda(x) + \theta(a))$ on
`CocycleExt X A c.f c.g`. -/
def cocycleExtMap (c : Z2N X A) (φ : Aut X) (θ : AddGroupAut A) (lam : X → A) :
    CocycleExt X A c.f c.g ≃ CocycleExt X A c.f c.g where
  toFun p := ⟨φ p.fst, lam p.fst + θ.toAdd p.snd⟩
  invFun p := ⟨φ⁻¹ p.fst, θ⁻¹.toAdd (p.snd - lam (φ⁻¹ p.fst))⟩
  left_inv p := CocycleExt.ext (LinearCycleSetEquiv.symm_apply_apply φ p.fst) (by
    simp only [Aut.inv_apply, LinearCycleSetEquiv.symm_apply_apply, add_sub_cancel_left,
      AddGroupAut.inv_apply_apply])
  right_inv p := CocycleExt.ext (LinearCycleSetEquiv.apply_symm_apply φ p.fst) (by
    simp only [AddGroupAut.apply_inv_apply, add_sub_cancel])

@[simp, grind =]
theorem cocycleExtMap_apply (c : Z2N X A) (φ : Aut X) (θ : AddGroupAut A) (lam : X → A)
    (p : CocycleExt X A c.f c.g) :
    cocycleExtMap c φ θ lam p = ⟨φ p.fst, lam p.fst + θ.toAdd p.snd⟩ := by rfl

@[simp, grind =]
theorem cocycleExtMap_symm_apply (c : Z2N X A) (φ : Aut X) (θ : AddGroupAut A) (lam : X → A)
    (p : CocycleExt X A c.f c.g) :
    (cocycleExtMap c φ θ lam).symm p = ⟨φ⁻¹ p.fst, θ⁻¹.toAdd (p.snd - lam (φ⁻¹ p.fst))⟩ := by rfl

/-- Necessary and sufficient cocycle compatibility conditions for
$(x, a) \mapsto (\phi(x), \lambda(x) + \theta(a))$ to be an automorphism of $X \oplus_{f, g} A$.
-/
def IsCocycleExtAutData (c : Z2N X A) (φ : Aut X) (θ : AddGroupAut A) (lam : X → A) : Prop :=
  (∀ x y : X, lam (x + y) + θ.toAdd (c.g (x, y)) = lam x + lam y + c.g (φ x, φ y)) ∧
  (∀ x y : X, lam (sigma x y) + θ.toAdd (c.f (x, y)) = lam y + c.f (φ x, φ y))

/-- Definitional unfolding lemma for `IsCocycleExtAutData`. -/
theorem isCocycleExtAutData_iff (c : Z2N X A) (φ : Aut X) (θ : AddGroupAut A) (lam : X → A) :
    IsCocycleExtAutData c φ θ lam ↔
      (∀ x y : X, lam (x + y) + θ.toAdd (c.g (x, y)) = lam x + lam y + c.g (φ x, φ y)) ∧
      (∀ x y : X, lam (sigma x y) + θ.toAdd (c.f (x, y)) = lam y + c.f (φ x, φ y)) := by rfl

/-- Any triple satisfying `IsCocycleExtAutData` has $\lambda(0) = 0$. -/
theorem IsCocycleExtAutData.map_zero {c : Z2N X A} {φ : Aut X} {θ : AddGroupAut A} {lam : X → A}
    (h : IsCocycleExtAutData c φ θ lam) : lam 0 = 0 := by
  have h0 := h.1 0 0
  rw [add_zero, _root_.map_zero φ, c.isNormalized.g_zero_zero, AddGroupAut.map_zero, add_zero,
    add_zero] at h0
  exact left_eq_add.mp h0

/-- Construct an element of $\mathrm{Aut}_A(E)$ from compatible data $(\phi, \theta, \lambda)$. -/
def autAOfData (c : Z2N X A) (φ : Aut X) (θ : AddGroupAut A) (lam : X → A)
    (h : IsCocycleExtAutData c φ θ lam) : AutA c :=
  ⟨{ toEquiv := cocycleExtMap c φ θ lam
     map_add' := fun p q ↦ CocycleExt.ext (map_add φ p.fst q.fst) (by
       change lam (p.fst + q.fst) + θ.toAdd (p.snd + q.snd + c.g (p.fst, q.fst)) =
         (lam p.fst + θ.toAdd p.snd) + (lam q.fst + θ.toAdd q.snd) + c.g (φ p.fst, φ q.fst)
       have hg := h.1 p.fst q.fst
       simp only [AddGroupAut.map_add]
       calc _ = (lam (p.fst + q.fst) + θ.toAdd (c.g (p.fst, q.fst))) +
               θ.toAdd p.snd + θ.toAdd q.snd := by abel
         _ = (lam p.fst + lam q.fst + c.g (φ p.fst, φ q.fst)) +
               θ.toAdd p.snd + θ.toAdd q.snd := by rw [hg]
         _ = _ := by abel)
     map_sigma' := fun p q ↦ CocycleExt.ext (LinearCycleSetEquiv.map_sigma φ p.fst q.fst) (by
       change lam (sigma p.fst q.fst) + θ.toAdd (q.snd + c.f (p.fst, q.fst)) =
         (lam q.fst + θ.toAdd q.snd) + c.f (φ p.fst, φ q.fst)
       have hf := h.2 p.fst q.fst
       simp only [AddGroupAut.map_add]
       calc _ = (lam (sigma p.fst q.fst) + θ.toAdd (c.f (p.fst, q.fst))) + θ.toAdd q.snd := by abel
         _ = (lam q.fst + c.f (φ p.fst, φ q.fst)) + θ.toAdd q.snd := by rw [hf]
         _ = _ := by abel) },
   ⟨φ, θ, lam, fun _ _ ↦ rfl⟩⟩

@[simp, grind =]
theorem autAOfData_apply (c : Z2N X A) (φ : Aut X) (θ : AddGroupAut A) (lam : X → A)
    (h : IsCocycleExtAutData c φ θ lam) (p : CocycleExt X A c.f c.g) :
    (autAOfData c φ θ lam h : Aut (CocycleExt X A c.f c.g)) p =
      ⟨φ p.fst, lam p.fst + θ.toAdd p.snd⟩ := by rfl

/-- The bijection $(x, a) \mapsto (\phi(x), \lambda(x) + \theta(a))$ is an automorphism of
$X \oplus_{f, g} A$ if and only if `IsCocycleExtAutData c φ θ lam` holds. -/
theorem exists_aut_eq_cocycleExtMap_iff (c : Z2N X A) (φ : Aut X) (θ : AddGroupAut A)
    (lam : X → A) :
    (∃ ψ : Aut (CocycleExt X A c.f c.g),
      ∀ (x : X) (a : A), ψ ⟨x, a⟩ = ⟨φ x, lam x + θ.toAdd a⟩) ↔
      IsCocycleExtAutData c φ θ lam := by
  refine ⟨fun ⟨ψ, hψ⟩ ↦ ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩, fun h ↦ ⟨(autAOfData c φ θ lam h).1,
    fun _ _ ↦ rfl⟩⟩
  · have hadd := congrArg CocycleExt.snd (map_add ψ (⟨x, 0⟩ : CocycleExt X A c.f c.g) ⟨y, 0⟩)
    simpa only [cocycleExt_add_eq, zero_add, hψ, AddGroupAut.map_zero, add_zero] using hadd
  · have hsig := congrArg CocycleExt.snd
      (LinearCycleSetEquiv.map_sigma ψ (⟨x, 0⟩ : CocycleExt X A c.f c.g) ⟨y, 0⟩)
    simpa only [cocycleExt_sigma_eq, zero_add, hψ, AddGroupAut.map_zero, add_zero] using hsig

end AutCriterion

section WellsExactSequence

variable {X A : Type*} [LinearCycleSet X] [AddCommGroup A]

private noncomputable def autADataFst {c : Z2N X A} (ψ : AutA c) : Aut X :=
  Classical.choose ψ.2

private noncomputable def autADataSnd {c : Z2N X A} (ψ : AutA c) : AddGroupAut A :=
  Classical.choose (Classical.choose_spec ψ.2)

private theorem autAData_spec {c : Z2N X A} (ψ : AutA c) :
    ∃ lam : X → A, ∀ (x : X) (a : A),
      ψ.1 ⟨x, a⟩ = ⟨autADataFst ψ x, lam x + (autADataSnd ψ).toAdd a⟩ :=
  Classical.choose_spec (Classical.choose_spec ψ.2)

/-- The canonical homomorphism $\Psi : \mathrm{Aut}_A(E) \to \mathrm{Aut}(X) \times \mathbf{Aut}(A)$
sending $\psi(x, a) = (\phi(x), \lambda(x) + \theta(a))$ to $(\phi, \theta)$. -/
noncomputable def wellsPsi (c : Z2N X A) : AutA c →* Aut X × AddGroupAut A where
  toFun ψ := (autADataFst ψ, autADataSnd ψ)
  map_one' := by
    rcases autAData_spec (1 : AutA c) with ⟨_, hlam⟩
    have hu := autA_data_unique hlam (φ₂ := 1) (θ₂ := 1) (lam₂ := 0) (fun x a ↦ by simp)
    exact Prod.ext hu.1 hu.2.1
  map_mul' ψ₁ ψ₂ := by
    rcases autAData_spec ψ₁ with ⟨lam₁, h₁⟩
    rcases autAData_spec ψ₂ with ⟨lam₂, h₂⟩
    rcases autAData_spec (ψ₁ * ψ₂) with ⟨_, h⟩
    have hmul : ∀ (x : X) (a : A), (ψ₁ * ψ₂).1 ⟨x, a⟩ =
        ⟨(autADataFst ψ₁ * autADataFst ψ₂) x,
          (lam₁ (autADataFst ψ₂ x) + (autADataSnd ψ₁).toAdd (lam₂ x)) +
            (autADataSnd ψ₁ * autADataSnd ψ₂).toAdd a⟩ := fun x a ↦ by
      change (ψ₁.1 * ψ₂.1) ⟨x, a⟩ = _
      rw [Aut.mul_apply, h₂, h₁]
      exact CocycleExt.ext rfl
        (by simp only [AddGroupAut.map_add, AddGroupAut.mul_apply, add_assoc])
    have hu := autA_data_unique h hmul
    exact Prod.ext hu.1 hu.2.1

@[simp, grind =]
theorem wellsPsi_autAOfData (c : Z2N X A) (φ : Aut X) (θ : AddGroupAut A) (lam : X → A)
    (h : IsCocycleExtAutData c φ θ lam) :
    wellsPsi c (autAOfData c φ θ lam h) = (φ, θ) := by
  rcases autAData_spec (autAOfData c φ θ lam h) with ⟨_, h'⟩
  have hu := autA_data_unique h' (φ₂ := φ) (θ₂ := θ) (lam₂ := lam) (fun _ _ ↦ rfl)
  exact Prod.ext hu.1 hu.2.1

@[simp, grind =]
theorem wellsPsi_fst_apply (c : Z2N X A) (ψ : AutA c) (x : X) :
    (wellsPsi c ψ).1 x = (ψ.1 ⟨x, 0⟩).fst := by
  rcases autAData_spec ψ with ⟨_, h⟩; exact autA_fst_eq h x

@[simp, grind =]
theorem wellsPsi_snd_apply (c : Z2N X A) (ψ : AutA c) (a : A) :
    (wellsPsi c ψ).2.toAdd a = (ψ.1 ⟨0, a⟩).snd := by
  rcases autAData_spec ψ with ⟨_, h⟩; exact autA_snd_eq h a

/-- Characterization of the image of $\Psi$: a pair $(\phi, \theta)$ lies in $\mathrm{im}(\Psi)$
if and only if $\Theta_{[f, g]}(\phi, \theta) = 0$. -/
theorem mem_range_wellsPsi_iff (c : Z2N X A) (p : Aut X × AddGroupAut A) :
    p ∈ (wellsPsi c).range ↔ wellsMap (QuotientAddGroup.mk c) p = 0 := by
  rw [wellsMap_eq_zero_iff, smul_mk_h2n, QuotientAddGroup.eq, neg_add_eq_sub]
  constructor
  · rintro ⟨ψ, rfl⟩
    let φ := (wellsPsi c ψ).1; let θ := (wellsPsi c ψ).2
    rcases autAData_spec ψ with ⟨mu, hmu⟩
    have hdata : IsCocycleExtAutData c φ θ mu :=
      (exists_aut_eq_cocycleExtMap_iff c φ θ mu).mp ⟨ψ.1, hmu⟩
    refine ⟨fun u ↦ mu (φ⁻¹ u), by dsimp only; rw [map_zero]; exact hdata.map_zero,
      Z2N.ext (funext fun ⟨u, v⟩ ↦ ?_) (funext fun ⟨u, v⟩ ↦ ?_)⟩
    · have hf := hdata.2 (φ⁻¹ u) (φ⁻¹ v)
      simp only [Aut.inv_apply, LinearCycleSetEquiv.apply_symm_apply] at hf
      change mu (φ⁻¹ (sigma u v)) - mu (φ⁻¹ v) = c.f (u, v) - θ.toAdd (c.f (φ⁻¹ u, φ⁻¹ v))
      rw [LinearCycleSetEquiv.map_sigma, sub_eq_sub_iff_add_eq_add]
      exact hf.trans (add_comm _ _)
    · have hg := hdata.1 (φ⁻¹ u) (φ⁻¹ v)
      simp only [Aut.inv_apply, LinearCycleSetEquiv.apply_symm_apply] at hg
      change mu (φ⁻¹ (u + v)) - mu (φ⁻¹ u) - mu (φ⁻¹ v) =
        c.g (u, v) - θ.toAdd (c.g (φ⁻¹ u, φ⁻¹ v))
      rw [map_add, sub_sub, sub_eq_sub_iff_add_eq_add]
      exact hg.trans (add_comm _ _)
  · rintro ⟨lam, _, hcob⟩
    have hdata : IsCocycleExtAutData c p.1 p.2 (fun x ↦ lam (p.1 x)) := by
      refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
      · have hg := congrFun (congrArg Z2N.g hcob) (p.1 x, p.1 y)
        simp only [coboundaryZ2N_g, coboundaryG_apply, Z2N.sub_g, Pi.sub_apply, smul_z2n_g,
          Aut.inv_apply, LinearCycleSetEquiv.symm_apply_apply] at hg
        rw [sub_sub, sub_eq_sub_iff_add_eq_add] at hg
        dsimp only; rw [map_add]; exact hg.trans (add_comm _ _)
      · have hf := congrFun (congrArg Z2N.f hcob) (p.1 x, p.1 y)
        simp only [coboundaryZ2N_f, coboundaryF_apply, Z2N.sub_f, Pi.sub_apply, smul_z2n_f,
          Aut.inv_apply, LinearCycleSetEquiv.symm_apply_apply] at hf
        rw [sub_eq_sub_iff_add_eq_add] at hf
        dsimp only; rw [LinearCycleSetEquiv.map_sigma]; exact hf.trans (add_comm _ _)
    exact ⟨autAOfData c p.1 p.2 (fun x ↦ lam (p.1 x)) hdata, wellsPsi_autAOfData c _ _ _ _⟩

/-- Exactness at $\mathrm{Aut}(X) \times \mathbf{Aut}(A)$: $\mathrm{im}(\Psi) = \Theta^{-1}\{0\}$.
-/
theorem range_wellsPsi_eq_preimage_zero (c : Z2N X A) :
    Set.range (wellsPsi c) = wellsMap (QuotientAddGroup.mk c) ⁻¹' {0} :=
  Set.ext (mem_range_wellsPsi_iff c)

/-- The image of $\Psi$ equals the stabilizer of $[f, g] \in \mathrm{H}_N^2(X; A)$ under the
action of $\mathrm{Aut}(X) \times \mathbf{Aut}(A)$. -/
theorem range_wellsPsi_eq_stabilizer (c : Z2N X A) :
    (wellsPsi c).range =
      MulAction.stabilizer (Aut X × AddGroupAut A) (QuotientAddGroup.mk c : H2N X A) := by
  ext p; rw [mem_range_wellsPsi_iff, wellsMap_eq_zero_iff]; rfl

/-- The homomorphism $\iota : \mathrm{Multiplicative}(\mathrm{Z}_N^1(X; A)) \to \mathrm{Aut}_A(E)$
sending a normalized 1-cocycle $\lambda$ to $(x, a) \mapsto (x, \lambda(x) + a)$. -/
def wellsIota (c : Z2N X A) : Multiplicative (Z1N X A) →* AutA c where
  toFun lam :=
    autAOfData c 1 1 (fun x ↦ (Multiplicative.toAdd lam) x)
      ⟨fun x y ↦ by simp only [Z1N.map_add, AddGroupAut.one_apply, Aut.one_apply],
       fun x y ↦ by simp only [Z1N.map_sigma, AddGroupAut.one_apply, Aut.one_apply]⟩
  map_one' := Subtype.ext <| LinearCycleSetEquiv.ext fun ⟨x, a⟩ ↦ CocycleExt.ext rfl (by
    change (0 : Z1N X A) x + a = a; rw [Z1N.zero_apply, zero_add])
  map_mul' l₁ l₂ := Subtype.ext <| LinearCycleSetEquiv.ext fun ⟨x, a⟩ ↦ CocycleExt.ext rfl (by
    change (Multiplicative.toAdd l₁ + Multiplicative.toAdd l₂) x + a =
      (Multiplicative.toAdd l₁) x + ((Multiplicative.toAdd l₂) x + a)
    rw [Z1N.add_apply, add_assoc])

@[simp, grind =]
theorem wellsIota_apply (c : Z2N X A) (lam : Multiplicative (Z1N X A))
    (p : CocycleExt X A c.f c.g) :
    (wellsIota c lam : Aut (CocycleExt X A c.f c.g)) p =
      ⟨p.fst, (Multiplicative.toAdd lam) p.fst + p.snd⟩ := by rfl

/-- The homomorphism $\iota$ is injective. -/
theorem wellsIota_injective (c : Z2N X A) : Function.Injective (wellsIota c) := fun _ _ h ↦
  Multiplicative.toAdd.injective <| Z1N.ext fun x ↦ by
    simpa only [wellsIota_apply, add_zero] using congrArg (fun ψ : AutA c ↦ (ψ.1 ⟨x, 0⟩).snd) h

/-- Exactness at $\mathrm{Aut}_A(E)$: $\mathrm{im}(\iota) = \ker(\Psi)$. -/
theorem range_wellsIota_eq_ker_wellsPsi (c : Z2N X A) :
    (wellsIota c).range = (wellsPsi c).ker := by
  ext ψ
  constructor
  · rintro ⟨lam, rfl⟩
    change wellsPsi c (wellsIota c lam) = (1, 1)
    apply Prod.ext
    · ext x; rw [wellsPsi_fst_apply, wellsIota_apply]; rfl
    · apply Multiplicative.toAdd.injective; ext a
      rw [wellsPsi_snd_apply, wellsIota_apply]
      simp only [Z1N.map_zero, zero_add, AddGroupAut.one_apply]
  · intro hker
    have h1 : autADataFst ψ = 1 := congrArg Prod.fst hker
    have h2 : autADataSnd ψ = 1 := congrArg Prod.snd hker
    rcases autAData_spec ψ with ⟨lam, hlam⟩
    have hlam' : ∀ (x : X) (a : A), ψ.1 ⟨x, a⟩ = ⟨x, lam x + a⟩ := fun x a ↦ by
      simpa only [h1, h2, Aut.one_apply, AddGroupAut.one_apply] using hlam x a
    have hdata : IsCocycleExtAutData c 1 1 lam :=
      (exists_aut_eq_cocycleExtMap_iff c 1 1 lam).mp ⟨ψ.1, hlam'⟩
    let l : Z1N X A :=
      { toFun := lam
        map_add' := fun x y ↦ by simpa using hdata.1 x y
        map_sigma' := fun x y ↦ by simpa using hdata.2 x y }
    exact ⟨Multiplicative.ofAdd l, Subtype.ext (LinearCycleSetEquiv.ext fun ⟨x, a⟩ ↦
      (hlam' x a).symm)⟩

/-- Group isomorphism $\mathrm{Multiplicative}(\mathrm{Z}_N^1(X; A)) \simeq^* \ker(\Psi)$. -/
noncomputable def wellsIotaKerEquiv (c : Z2N X A) :
    Multiplicative (Z1N X A) ≃* (wellsPsi c).ker :=
  (MulEquiv.ofBijective (wellsIota c).rangeRestrict
    ⟨fun _ _ h ↦ wellsIota_injective c (congrArg Subtype.val h),
     (wellsIota c).rangeRestrict_surjective⟩).trans
    (MulEquiv.subgroupCongr (range_wellsIota_eq_ker_wellsPsi c))

@[simp, grind =]
theorem wellsIotaKerEquiv_apply (c : Z2N X A) (lam : Multiplicative (Z1N X A)) :
    ((wellsIotaKerEquiv c lam : (wellsPsi c).ker) : AutA c) = wellsIota c lam := by rfl

/-- The Wells exact sequence for central extensions of linear cycle sets:
$1 \to \mathrm{Z}_N^1(X; A) \xrightarrow{\iota} \mathrm{Aut}_A(E) \xrightarrow{\Psi}
\mathrm{Aut}(X) \times \mathbf{Aut}(A) \xrightarrow{\Theta} \mathrm{H}_N^2(X; A)$. -/
theorem wells_exact_sequence (c : Z2N X A) :
    Function.Injective (wellsIota c) ∧
      (wellsIota c).range = (wellsPsi c).ker ∧
      Set.range (wellsPsi c) = wellsMap (QuotientAddGroup.mk c) ⁻¹' {0} :=
  ⟨wellsIota_injective c, range_wellsIota_eq_ker_wellsPsi c, range_wellsPsi_eq_preimage_zero c⟩

/-- When $\mathrm{H}_N^2(X; A)$ is trivial, every pair in $\mathrm{Aut}(X) \times \mathbf{Aut}(A)$
extends to an automorphism in $\mathrm{Aut}_A(E)$. -/
theorem wellsPsi_surjective_of_subsingleton_h2n (c : Z2N X A) [Subsingleton (H2N X A)] :
    Function.Surjective (wellsPsi c) := fun p ↦
  (mem_range_wellsPsi_iff c p).mpr (Subsingleton.elim _ _)

/-- Every $\phi \in \mathrm{Aut}(X)$ stabilizing $[f, g] \in \mathrm{H}_N^2(X; A)$ extends to an
automorphism in $\mathrm{Aut}_A(E)$ acting as the identity on $A$. -/
theorem mem_range_wellsPsi_of_mem_aut_stabilizer (c : Z2N X A) (φ : Aut X)
    (h : (φ, (1 : AddGroupAut A)) • (QuotientAddGroup.mk c : H2N X A) = QuotientAddGroup.mk c) :
    ∃ ψ : AutA c, wellsPsi c ψ = (φ, 1) :=
  (mem_range_wellsPsi_iff c (φ, 1)).mpr ((wellsMap_eq_zero_iff _ _).mpr h)

/-- Every $\theta \in \mathbf{Aut}(A)$ stabilizing $[f, g] \in \mathrm{H}_N^2(X; A)$ extends to an
automorphism in $\mathrm{Aut}_A(E)$ inducing the identity on $X$. -/
theorem mem_range_wellsPsi_of_mem_addGroupAut_stabilizer (c : Z2N X A) (θ : AddGroupAut A)
    (h : ((1 : Aut X), θ) • (QuotientAddGroup.mk c : H2N X A) = QuotientAddGroup.mk c) :
    ∃ ψ : AutA c, wellsPsi c ψ = (1, θ) :=
  (mem_range_wellsPsi_iff c (1, θ)).mpr ((wellsMap_eq_zero_iff _ _).mpr h)

end WellsExactSequence

section CocycleComplement

/-- Convert a distributive group action of $G$ on an abelian group $H$ into a group homomorphism
$G \to \mathrm{Aut}(\mathrm{Multiplicative}\, H)$ for forming $H \rtimes G$. -/
@[expose] def distribMulActionToMulAut (G H : Type*) [Group G] [AddCommGroup H]
    [DistribMulAction G H] : G →* MulAut (Multiplicative H) where
  toFun g :=
    { toFun := fun x ↦ Multiplicative.ofAdd (g • Multiplicative.toAdd x)
      invFun := fun x ↦ Multiplicative.ofAdd (g⁻¹ • Multiplicative.toAdd x)
      left_inv := fun x ↦ by
        change Multiplicative.ofAdd (g⁻¹ • (g • Multiplicative.toAdd x)) = x
        rw [inv_smul_smul]; rfl
      right_inv := fun x ↦ by
        change Multiplicative.ofAdd (g • (g⁻¹ • Multiplicative.toAdd x)) = x
        rw [smul_inv_smul]; rfl
      map_mul' := fun x y ↦ by
        change Multiplicative.ofAdd (g • (Multiplicative.toAdd x + Multiplicative.toAdd y)) =
          Multiplicative.ofAdd (g • Multiplicative.toAdd x + g • Multiplicative.toAdd y)
        rw [smul_add] }
  map_one' := by
    ext x; change (1 : G) • Multiplicative.toAdd x = Multiplicative.toAdd x; exact one_smul G _
  map_mul' g₁ g₂ := by
    ext x; change (g₁ * g₂) • Multiplicative.toAdd x = g₁ • (g₂ • Multiplicative.toAdd x)
    exact mul_smul g₁ g₂ _

@[simp, grind =]
theorem distribMulActionToMulAut_apply {G H : Type*} [Group G] [AddCommGroup H]
    [DistribMulAction G H] (g : G) (x : Multiplicative H) :
    distribMulActionToMulAut G H g x = Multiplicative.ofAdd (g • Multiplicative.toAdd x) := rfl

private abbrev Semidir (G H : Type*) [Group G] [AddCommGroup H] [DistribMulAction G H] :=
  Multiplicative H ⋊[distribMulActionToMulAut G H] G

section Bijection

variable {G H : Type*} [Group G] [AddCommGroup H] [DistribMulAction G H]

private def subgroupOfCocycle₁ (f : G → H) (hf : groupCohomology.IsCocycle₁ f) :
    Subgroup (Semidir G H) where
  carrier := {s | s.left = Multiplicative.ofAdd (f s.right)}
  one_mem' := by
    change (1 : Multiplicative H) = Multiplicative.ofAdd (f 1)
    rw [groupCohomology.map_one_of_isCocycle₁ hf]; rfl
  mul_mem' {s₁ s₂} h₁ h₂ := by
    change s₁.left * distribMulActionToMulAut G H s₁.right s₂.left =
      Multiplicative.ofAdd (f (s₁.right * s₂.right))
    have h₁' : s₁.left = Multiplicative.ofAdd (f s₁.right) := h₁
    have h₂' : s₂.left = Multiplicative.ofAdd (f s₂.right) := h₂
    rw [h₁', h₂', distribMulActionToMulAut_apply, toAdd_ofAdd, hf s₁.right s₂.right, add_comm]; rfl
  inv_mem' {s} hs := by
    change distribMulActionToMulAut G H s.right⁻¹ s.left⁻¹ = Multiplicative.ofAdd (f s.right⁻¹)
    have hs' : s.left = Multiplicative.ofAdd (f s.right) := hs
    rw [hs', distribMulActionToMulAut_apply]
    exact congrArg Multiplicative.ofAdd (by
      rw [toAdd_inv, toAdd_ofAdd, ← groupCohomology.map_inv_of_isCocycle₁ hf s.right,
        inv_smul_smul])

private theorem isComplement'_subgroupOfCocycle₁ (f : G → H) (hf : groupCohomology.IsCocycle₁ f) :
    ((SemidirectProduct.inl : Multiplicative H →* Semidir G H).range).IsComplement'
      (subgroupOfCocycle₁ f hf) := by
  rw [Subgroup.isComplement'_def, Subgroup.isComplement_iff_existsUnique]
  intro s
  let n : Semidir G H :=
    SemidirectProduct.inl (Multiplicative.ofAdd (Multiplicative.toAdd s.left - f s.right))
  let k : Semidir G H := ⟨Multiplicative.ofAdd (f s.right), s.right⟩
  have hnk : n * k = s := SemidirectProduct.ext (by
    change Multiplicative.ofAdd ((Multiplicative.toAdd s.left - f s.right) +
      (1 : G) • f s.right) = s.left
    rw [one_smul, sub_add_cancel]; rfl) (one_mul s.right)
  have hk_mem : k ∈ subgroupOfCocycle₁ f hf := rfl
  refine ⟨(⟨n, ⟨_, rfl⟩⟩, ⟨k, hk_mem⟩), hnk, ?_⟩
  rintro ⟨⟨_, ⟨m, rfl⟩⟩, ⟨k', hk'⟩⟩ hprod
  have hprod' : SemidirectProduct.inl m * k' = s := hprod
  have hright : k'.right = s.right := by
    have hr : 1 * k'.right = s.right := congrArg SemidirectProduct.right hprod'
    rwa [one_mul] at hr
  have hk'' : k'.left = Multiplicative.ofAdd (f k'.right) := hk'
  have hk_eq : k' = k := SemidirectProduct.ext
    (hk''.trans (congrArg (fun g ↦ Multiplicative.ofAdd (f g)) hright)) hright
  have hn_eq : SemidirectProduct.inl m = n :=
    mul_right_cancel (b := k) (by rw [← hk_eq, hprod', ← hnk, hk_eq])
  exact Prod.ext (Subtype.ext hn_eq) (Subtype.ext hk_eq)

private theorem existsUnique_right_of_isComplement' {K : Subgroup (Semidir G H)}
    (hK : ((SemidirectProduct.inl : Multiplicative H →* Semidir G H).range).IsComplement' K)
    (g : G) : ∃! k : K, k.1.right = g := by
  let N := (SemidirectProduct.inl : Multiplicative H →* Semidir G H).range
  obtain ⟨⟨⟨_, ⟨m, rfl⟩⟩, k⟩, hprod, _⟩ :=
    (Subgroup.isComplement_iff_existsUnique.mp hK) (SemidirectProduct.inr g)
  have hk_right : k.1.right = g := by
    have hr : 1 * k.1.right = g := congrArg SemidirectProduct.right hprod
    rwa [one_mul] at hr
  refine ⟨k, hk_right, fun k' hk' ↦ ?_⟩
  have hmul_right : (k'.1 * k.1⁻¹).right = 1 := by
    rw [SemidirectProduct.mul_right, SemidirectProduct.inv_right, hk', hk_right, mul_inv_cancel]
  have hmemN : k'.1 * k.1⁻¹ ∈ N :=
    ⟨(k'.1 * k.1⁻¹).left, SemidirectProduct.ext rfl hmul_right.symm⟩
  have hu : ((⟨k'.1 * k.1⁻¹, hmemN⟩, ⟨1, K.one_mem⟩) : N × K) =
      (⟨1, N.one_mem⟩, ⟨k'.1 * k.1⁻¹, K.mul_mem k'.2 (K.inv_mem k.2)⟩) :=
    ((Subgroup.isComplement_iff_existsUnique.mp hK) (k'.1 * k.1⁻¹)).unique (mul_one _) (one_mul _)
  exact Subtype.ext (mul_inv_eq_one.mp (congrArg (fun x : N × K ↦ x.1.1) hu))

private noncomputable def cocycleOfComplement {K : Subgroup (Semidir G H)}
    (hK : ((SemidirectProduct.inl : Multiplicative H →* Semidir G H).range).IsComplement' K) :
    {f : G → H // groupCohomology.IsCocycle₁ f} :=
  let sec : G → K := fun g ↦ Classical.choose (existsUnique_right_of_isComplement' hK g)
  have hsec_right : ∀ g : G, (sec g).1.right = g := fun g ↦
    (Classical.choose_spec (existsUnique_right_of_isComplement' hK g)).1
  ⟨fun g ↦ Multiplicative.toAdd (sec g).1.left, fun g₁ g₂ ↦ by
    have hmul : (⟨(sec g₁).1 * (sec g₂).1, K.mul_mem (sec g₁).2 (sec g₂).2⟩ : K) =
        sec (g₁ * g₂) :=
      (Classical.choose_spec (existsUnique_right_of_isComplement' hK (g₁ * g₂))).2 _
        (by dsimp only; rw [SemidirectProduct.mul_right, hsec_right g₁, hsec_right g₂])
    have hl := congrArg (fun k : K ↦ Multiplicative.toAdd k.1.left) hmul.symm
    change Multiplicative.toAdd (sec (g₁ * g₂)).1.left =
      Multiplicative.toAdd ((sec g₁).1.left *
        distribMulActionToMulAut G H (sec g₁).1.right (sec g₂).1.left) at hl
    rw [hsec_right g₁, distribMulActionToMulAut_apply] at hl
    change Multiplicative.toAdd (sec (g₁ * g₂)).1.left =
      Multiplicative.toAdd (sec g₁).1.left + g₁ • Multiplicative.toAdd (sec g₂).1.left at hl
    dsimp only; rw [hl, add_comm]⟩

/-- Bijection between the set of group 1-cocycles $\mathbf{Z}^1(G; H)$ and the set of complements
of $H$ in the semidirect product $H \rtimes G$, sending $f \mapsto \{f(g)g \mid g \in G\}$. -/
noncomputable def cocycle1EquivComplement :
    {f : G → H // groupCohomology.IsCocycle₁ f} ≃
      {K : Subgroup (Multiplicative H ⋊[distribMulActionToMulAut G H] G) //
        Subgroup.IsComplement'
          (SemidirectProduct.inl :
            Multiplicative H →* Multiplicative H ⋊[distribMulActionToMulAut G H] G).range
          K} where
  toFun f := ⟨subgroupOfCocycle₁ f.1 f.2, isComplement'_subgroupOfCocycle₁ f.1 f.2⟩
  invFun K := cocycleOfComplement K.2
  left_inv f := Subtype.ext <| funext fun g ↦ by
    have hcomp := isComplement'_subgroupOfCocycle₁ f.1 f.2
    let k := Classical.choose (existsUnique_right_of_isComplement' hcomp g)
    have hmem : (⟨Multiplicative.ofAdd (f.1 g), g⟩ : Semidir G H) ∈ subgroupOfCocycle₁ f.1 f.2 :=
      rfl
    have hk : (⟨⟨Multiplicative.ofAdd (f.1 g), g⟩, hmem⟩ : subgroupOfCocycle₁ f.1 f.2) = k :=
      (Classical.choose_spec (existsUnique_right_of_isComplement' hcomp g)).2
        ⟨⟨Multiplicative.ofAdd (f.1 g), g⟩, hmem⟩ rfl
    change Multiplicative.toAdd k.1.left = f.1 g
    rw [← hk]; rfl
  right_inv K := Subtype.ext <| Subgroup.ext fun s ↦ by
    have hspec := Classical.choose_spec (existsUnique_right_of_isComplement' K.2 s.right)
    let k := Classical.choose (existsUnique_right_of_isComplement' K.2 s.right)
    have hgoal : (s.left = Multiplicative.ofAdd (Multiplicative.toAdd k.1.left) ↔ s ∈ K.1) := by
      rw [ofAdd_toAdd]
      exact ⟨fun hl ↦ (SemidirectProduct.ext hl hspec.1.symm) ▸ k.2,
        fun hs ↦ congrArg (fun x : K.1 ↦ x.1.left) (hspec.2 ⟨s, hs⟩ rfl)⟩
    exact hgoal

/-- Membership characterization for the complement associated to a 1-cocycle. -/
@[simp, grind =]
theorem mem_cocycle1EquivComplement_iff (f : {f : G → H // groupCohomology.IsCocycle₁ f})
    (s : Multiplicative H ⋊[distribMulActionToMulAut G H] G) :
    s ∈ (cocycle1EquivComplement f).1 ↔ s.left = Multiplicative.ofAdd (f.1 s.right) := Iff.rfl

/-- Characterization of the 1-cocycle associated to a complement $K$ of $H$ in $H \rtimes G$. -/
theorem cocycle1EquivComplement_symm_apply
    (K : {K : Subgroup (Multiplicative H ⋊[distribMulActionToMulAut G H] G) //
      ((SemidirectProduct.inl :
        Multiplicative H →* Multiplicative H ⋊[distribMulActionToMulAut G H] G).range).IsComplement'
        K})
    (g : G) (h : H) :
    (cocycle1EquivComplement.symm K).1 g = h ↔
      (⟨Multiplicative.ofAdd h, g⟩ :
        Multiplicative H ⋊[distribMulActionToMulAut G H] G) ∈ K.1 := by
  have hmem := mem_cocycle1EquivComplement_iff (cocycle1EquivComplement.symm K)
    ⟨Multiplicative.ofAdd h, g⟩
  rw [Equiv.apply_symm_apply] at hmem
  rw [hmem]
  exact ⟨fun heq ↦ by rw [heq], fun heq ↦ Multiplicative.ofAdd.injective heq.symm⟩

end Bijection

end CocycleComplement

section WellsMapCocycleProperties

variable {X A : Type*} [LinearCycleSet X] [AddCommGroup A]

/-- The stabilizer of $[\alpha] \in \mathrm{H}_N^2(X; A)$ in
$\mathrm{H}_N^2(X; A) \rtimes (\mathrm{Aut}(X) \times \mathbf{Aut}(A))$ is a complement of
$\mathrm{H}_N^2(X; A)$. -/
theorem h2nSemidirect_stabilizer_isComplement (α : H2N X A) :
    ((SemidirectProduct.inl : Multiplicative (H2N X A) →* H2NSemidirect X A).range).IsComplement'
      (MulAction.stabilizer (H2NSemidirect X A) α) := by
  rw [Subgroup.isComplement'_def, Subgroup.isComplement_iff_existsUnique]
  intro g
  let β : H2N X A := g • α - α
  let n : H2NSemidirect X A := SemidirectProduct.inl (Multiplicative.ofAdd β)
  have hn_smul : n • α = g • α := by rw [h2nSemidirect_inl_smul]; exact sub_add_cancel (g • α) α
  have hs_mem : n⁻¹ * g ∈ MulAction.stabilizer (H2NSemidirect X A) α := by
    change (n⁻¹ * g) • α = α; rw [mul_smul, ← hn_smul, inv_smul_smul]
  refine ⟨(⟨n, ⟨_, rfl⟩⟩, ⟨n⁻¹ * g, hs_mem⟩), mul_inv_cancel_left n g, ?_⟩
  rintro ⟨⟨_, ⟨m, rfl⟩⟩, ⟨s', hs'⟩⟩ hprod
  have hprod' : (SemidirectProduct.inl m : H2NSemidirect X A) * s' = g := hprod
  have hact : Multiplicative.toAdd m + α = β + α := by
    have hs'_eq : s' • α = α := hs'
    have h1 : (SemidirectProduct.inl m : H2NSemidirect X A) • α = g • α := by
      calc (SemidirectProduct.inl m : H2NSemidirect X A) • α
          = (SemidirectProduct.inl m : H2NSemidirect X A) • (s' • α) := by rw [hs'_eq]
        _ = ((SemidirectProduct.inl m : H2NSemidirect X A) * s') • α := (mul_smul _ _ _).symm
        _ = g • α := by rw [hprod']
    rw [← ofAdd_toAdd m, h2nSemidirect_inl_smul] at h1
    rw [h1, sub_add_cancel]
  have hn_eq : (SemidirectProduct.inl m : H2NSemidirect X A) = n :=
    congrArg SemidirectProduct.inl (Multiplicative.toAdd.injective (add_right_cancel hact))
  have hs_eq : s' = n⁻¹ * g := by rw [← hprod', hn_eq, inv_mul_cancel_left]
  exact Prod.ext (Subtype.ext hn_eq) (Subtype.ext hs_eq)

/-- For every $[\alpha] \in \mathrm{H}_N^2(X; A)$, the Wells map $\Theta_{[\alpha]}$ is a
group-theoretic 1-cocycle. -/
theorem wellsMap_isCocycle₁ (α : H2N X A) : groupCohomology.IsCocycle₁ (wellsMap α) := by
  let K : {K : Subgroup (H2NSemidirect X A) //
      ((SemidirectProduct.inl :
        Multiplicative (H2N X A) →* H2NSemidirect X A).range).IsComplement' K} :=
    ⟨MulAction.stabilizer (H2NSemidirect X A) α, h2nSemidirect_stabilizer_isComplement α⟩
  let f := cocycle1EquivComplement.symm K
  have hfeq : wellsMap α = f.1 := funext fun p ↦ by
    have hmem : (⟨Multiplicative.ofAdd (f.1 p), p⟩ : H2NSemidirect X A) ∈
        MulAction.stabilizer (H2NSemidirect X A) α :=
      (cocycle1EquivComplement_symm_apply K p (f.1 p)).mp rfl
    exact ((eq_wellsMap_iff α (f.1 p) p).mpr hmem).symm
  rw [hfeq]; exact f.2

/-- Any two Wells maps $\Theta_{[\alpha]}$ and $\Theta_{[\alpha']}$ differ by a group-theoretic
1-coboundary. -/
theorem wellsMap_sub_isCoboundary₁ (α α' : H2N X A) :
    groupCohomology.IsCoboundary₁ (fun p ↦ wellsMap α p - wellsMap α' p) := by
  let β : H2N X A := α - α'
  have hβ : β + α' = α := sub_add_cancel α α'
  refine ⟨-β, fun p ↦ ?_⟩
  have h4 : wellsMap α p + p • β = β + wellsMap α' p := add_right_cancel (b := p • α') <| by
    calc (wellsMap α p + p • β) + p • α'
        = wellsMap α p + p • (β + α') := by rw [smul_add, add_assoc]
      _ = β + (wellsMap α' p + p • α') := by rw [hβ, wellsMap_add_smul, ← hβ, wellsMap_add_smul]
      _ = (β + wellsMap α' p) + p • α' := by abel
  rw [smul_neg, sub_neg_eq_add, add_comm, ← sub_eq_add_neg, sub_eq_sub_iff_add_eq_add]
  exact h4.symm

end WellsMapCocycleProperties

section NonVacuityWitness

/-- Non-vacuity witness for the Wells exact sequence and 1-cocycle properties on the concrete
nontrivial linear cycle set `ZMod4LinearCycleSet` with coefficients in `ZMod 2`. -/
theorem exists_nontrivial_wells_exact_sequence :
    ∃ (X A : Type) (_ : LinearCycleSet X) (_ : AddCommGroup A),
      Nontrivial X ∧ Nontrivial A ∧
      ∀ c : Z2N X A,
        (Function.Injective (wellsIota c) ∧
          (wellsIota c).range = (wellsPsi c).ker ∧
          Set.range (wellsPsi c) = wellsMap (QuotientAddGroup.mk c) ⁻¹' {0}) ∧
        groupCohomology.IsCocycle₁ (wellsMap (QuotientAddGroup.mk c)) ∧
        ∀ α' : H2N X A,
          groupCohomology.IsCoboundary₁
            (fun p ↦ wellsMap (QuotientAddGroup.mk c) p - wellsMap α' p) :=
  ⟨ZMod4LinearCycleSet, ZMod 2, inferInstance, inferInstance, inferInstance, inferInstance,
    fun c ↦ ⟨wells_exact_sequence c, wellsMap_isCocycle₁ (QuotientAddGroup.mk c),
      fun α' ↦ wellsMap_sub_isCoboundary₁ (QuotientAddGroup.mk c) α'⟩⟩

end NonVacuityWitness

end Papers.arxiv_2102_12709
