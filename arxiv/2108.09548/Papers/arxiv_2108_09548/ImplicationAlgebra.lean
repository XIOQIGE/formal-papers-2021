module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda and Helmut Länger,
   "Implication in finite posets with pseudocomplemented sections", arXiv:2108.09548v1,
   https://arxiv.org/abs/2108.09548v1. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied.
   See README.md.
-/

public import Papers.arxiv_2108_09548.Basic

/-!
# Implication Algebras and the Bijection with Finite Posets with Pseudocomplemented Sections

This module formalizes Section 3 of Ivan Chajda and Helmut Länger, *Implication in finite posets
with pseudocomplemented sections*:

## Main declarations

- `Order.IAlgebraCore`: algebras `(A, →, 1)` with nonempty set-valued implication satisfying
  axioms `(I1)–(I5)` (without `(I6)`), together with the repaired version of Remark 3.4: assuming
  `alg.imp x y` is a singleton whenever `alg.imp y x = {alg.top}`, `(A, ≤, ^y, 1)` is a poset
  with pseudocomplemented sections (`Order.IAlgebraCore.toSecPseudocomplOrder`).
- `Order.IAlgebra`: finite `I`-algebras satisfying `(I1)–(I6)` (`\label{def1}`), with singleton
  implication on comparable pairs derived directly from `(I2)` and `(I6)`
  (`Order.IAlgebra.imp_subsingleton_of_le`).
- `Order.SecPseudocomplPoset.toIAlgebra` and `Order.SecPseudocomplOrder.toIAlgebra`: the
  assignment `ℙ ↦ 𝕀(ℙ)` (`\label{th1}`).
- `Order.IAlgebra.toSecPseudocomplOrder`: the reverse assignment `𝔸 ↦ ℙ(𝔸)` (`\label{th2}`).
- `Order.secPseudocomplOrder_toIAlgebra_toSecPseudocomplOrder`,
  `Order.IAlgebra.toIAlgebra_toSecPseudocomplOrder`, and
  `Order.secPseudocomplOrderEquivIAlgebra`: exact mutual inverses `ℙ(𝕀(ℙ)) = ℙ` and
  `𝕀(ℙ(𝔸)) = 𝔸` establishing the one-to-one correspondence on finite carriers.

## Source correspondence

From `main.tex` (`arXiv:2108.09548`):
- Section 3: `\label{def1}` (`Order.IAlgebra`), `\label{th1}`
  (`Order.SecPseudocomplPoset.toIAlgebra`), `\label{th2}`
  (`Order.IAlgebra.toSecPseudocomplOrder`), Remark 3.4 (repaired in
  `Order.IAlgebraCore.toSecPseudocomplOrder`), and Theorem 3.5 (exact mutual inverses).

## Formalization notes

See `README.md#formalization-notes` for the documented discrepancy in Remark 3.4: `(I1)–(I5)`
alone neither force `x → y` to be a singleton when `y ≤ x` nor guarantee pseudocomplemented
sections `[y, 1]` without either `(I6)` or the explicit singleton condition on `y ≤ x`.
-/

@[expose] public section

namespace Papers.arxiv_2108_09548

namespace Order

/-- Core implication algebra `(A, →, 1)` satisfying axioms `(I1)–(I5)` without `(I6)`. -/
@[ext]
structure IAlgebraCore (A : Type*) where
  /-- Set-valued unsharp implication `x → y` taking nonempty values in `2^A \ {∅}`. -/
  imp : A → A → Set A
  /-- Nonemptiness of every implication value `x → y`. -/
  imp_nonempty : ∀ x y : A, (imp x y).Nonempty
  /-- Distinguished top element `1 ∈ A`. -/
  top : A
  /-- `(I1a)`: `x → x = {1}`. -/
  imp_self : ∀ x : A, imp x x = {top}
  /-- `(I1b)`: `x → 1 = {1}`. -/
  imp_top : ∀ x : A, imp x top = {top}
  /-- `(I2)`: `x → y = {1}` and `y → x = {1}` imply `x = y`. -/
  eq_of_imp : ∀ ⦃x y : A⦄, imp x y = {top} → imp y x = {top} → x = y
  /-- `(I3)`: `x → y = {1}` and `y → z = {1}` imply `x → z = {1}`. -/
  imp_trans : ∀ ⦃x y z : A⦄, imp x y = {top} → imp y z = {top} → imp x z = {top}
  /-- `(I4)`: `y → z = {1}`, `z → x = {1}`, and `z → (x → y) = {1}` imply `z = y`. -/
  imp_section_disjoint : ∀ ⦃x y z : A⦄, imp y z = {top} → imp z x = {top} →
    (∀ w ∈ imp x y, imp z w = {top}) → z = y
  /-- `(I5)`: if `y → x = y → u = {1}` and `L(x, u) ∩ [y, 1] = {y}`, then `u → (x → y) = {1}`. -/
  imp_section_le : ∀ ⦃x y u : A⦄, imp y x = {top} → imp y u = {top} →
    (∀ z : A, imp y z = {top} → imp z x = {top} → imp z u = {top} → z = y) →
    ∀ w ∈ imp x y, imp u w = {top}

namespace IAlgebraCore

section CoreOrder

variable {A : Type*} (alg : IAlgebraCore A)

/-- Right set-lifting `z → B := ⋃ w ∈ B, z → w` on an `IAlgebraCore`. -/
def setImpRight (z : A) (B : Set A) : Set A :=
  ⋃ w ∈ B, alg.imp z w

/-- Definitional unfolding of `Order.IAlgebraCore.setImpRight`. -/
theorem setImpRight_def (z : A) (B : Set A) :
    alg.setImpRight z B = ⋃ w ∈ B, alg.imp z w := rfl

/-- For a nonempty subset `B`, `z → B = {1}` holds iff `z → w = {1}` for every `w ∈ B`. -/
theorem setImpRight_eq_singleton_top_iff {z : A} {B : Set A} (hB : B.Nonempty) :
    alg.setImpRight z B = {alg.top} ↔ ∀ w ∈ B, alg.imp z w = {alg.top} := by
  refine ⟨fun h w hw ↦ ?_, fun h ↦ ?_⟩
  · ext u
    simp only [Set.mem_singleton_iff]
    refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
    · have hu' : u ∈ alg.setImpRight z B :=
        Set.mem_iUnion.mpr ⟨w, Set.mem_iUnion.mpr ⟨hw, hu⟩⟩
      rwa [h, Set.mem_singleton_iff] at hu'
    · obtain ⟨u₀, hu₀⟩ := alg.imp_nonempty z w
      have hu₀' : u₀ ∈ alg.setImpRight z B :=
        Set.mem_iUnion.mpr ⟨w, Set.mem_iUnion.mpr ⟨hw, hu₀⟩⟩
      rw [h, Set.mem_singleton_iff] at hu₀'
      rwa [hu, ← hu₀']
  · ext u
    simp only [setImpRight_def, Set.mem_iUnion, exists_prop, Set.mem_singleton_iff]
    exact ⟨fun ⟨w, hw, hu⟩ ↦ by rwa [h w hw, Set.mem_singleton_iff] at hu,
      fun hu ↦ let ⟨w, hw⟩ := hB; ⟨w, hw, by rw [h w hw, Set.mem_singleton_iff]; exact hu⟩⟩

/-- Induced partial order `x ≤ y ↔ x → y = {1}` on an `IAlgebraCore`. -/
@[instance_reducible]
def partialOrder : PartialOrder A where
  le x y := alg.imp x y = {alg.top}
  le_refl := alg.imp_self
  le_trans _ _ _ h₁ h₂ := alg.imp_trans h₁ h₂
  le_antisymm _ _ h₁ h₂ := alg.eq_of_imp h₁ h₂

/-- Induced `OrderTop` instance on `A` from `alg.top`. -/
@[instance_reducible]
def orderTop : @OrderTop A alg.partialOrder.toLE :=
  let _ := alg.partialOrder
  { top := alg.top, le_top := alg.imp_top }

/-- Witness element in `alg.imp x.1 y` for `y ≤ x` in an `IAlgebraCore`. -/
noncomputable def coreScompl (y : A) (x : @Set.Ici A alg.partialOrder.toPreorder y) :
    @Set.Ici A alg.partialOrder.toPreorder y :=
  let _ := alg.partialOrder
  let hyx : alg.imp y x.1 = {alg.top} := x.2
  let w : A := (alg.imp_nonempty x.1 y).some
  have hw : w ∈ alg.imp x.1 y := (alg.imp_nonempty x.1 y).some_mem
  have hyw : alg.imp y w = {alg.top} :=
    alg.imp_section_le hyx (alg.imp_self y) (fun _ h₁ _ h₃ ↦ alg.eq_of_imp h₃ h₁) w hw
  ⟨w, hyw⟩

/-- Membership of `Order.IAlgebraCore.coreScompl` in `alg.imp x.1 y`. -/
theorem coreScompl_mem (y : A) (x : @Set.Ici A alg.partialOrder.toPreorder y) :
    (alg.coreScompl y x : A) ∈ alg.imp x.1 y :=
  (alg.imp_nonempty x.1 y).some_mem

/-- Under `(I1)–(I5)` together with singletonness of `x → y` whenever `y ≤ x`,
`(A, ≤, ^y, 1)` is a poset with pseudocomplemented sections. -/
noncomputable def toSecPseudocomplOrder
    (hsingle : ∀ x y : A, alg.imp y x = {alg.top} → (alg.imp x y).Subsingleton) :
    SecPseudocomplOrder A where
  toPartialOrder := alg.partialOrder
  toOrderTop := alg.orderTop
  toSecPseudocompl :=
    let _ := alg.partialOrder
    let _ := alg.orderTop
    { scompl := alg.coreScompl
      isGreatest_scompl := fun y x ↦ by
        let hyx : alg.imp y x.1 = {alg.top} := x.2
        let w : A := (alg.coreScompl y x : A)
        have hw : w ∈ alg.imp x.1 y := alg.coreScompl_mem y x
        have huniq : ∀ u ∈ alg.imp x.1 y, u = w :=
          fun u hu ↦ hsingle x.1 y hyx hu hw
        have hyw : alg.imp y w = {alg.top} := (alg.coreScompl y x).2
        refine ⟨?_, ?_⟩
        · ext ⟨z, hzy⟩
          refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
          · have hzx : alg.imp z x.1 = {alg.top} := hz (Set.mem_insert _ _)
            have hzw : alg.imp z w = {alg.top} :=
              hz (Set.mem_insert_of_mem _ (Set.mem_singleton _))
            have hz_all : ∀ u ∈ alg.imp x.1 y, alg.imp z u = {alg.top} :=
              fun u hu ↦ (huniq u hu).symm ▸ hzw
            exact Set.mem_singleton_iff.mpr (Subtype.ext (alg.imp_section_disjoint hzy hzx hz_all))
          · rw [Set.mem_singleton_iff.mp hz]
            intro v hv
            rcases Set.mem_insert_iff.mp hv with rfl | hv
            · exact hyx
            · rw [Set.mem_singleton_iff.mp hv]
              exact hyw
        · intro ⟨u, hyu⟩ hu
          change alg.imp u w = {alg.top}
          refine alg.imp_section_le hyx hyu (fun z hyz hzx hzu ↦ ?_) w hw
          have hz_mem : (⟨z, hyz⟩ : Set.Ici y) ∈ lowerBounds {x, ⟨u, hyu⟩} := by
            intro v hv
            rcases Set.mem_insert_iff.mp hv with rfl | hv
            · exact hzx
            · rw [Set.mem_singleton_iff.mp hv]
              exact hzu
          rw [hu] at hz_mem
          exact Subtype.ext_iff.mp (Set.mem_singleton_iff.mp hz_mem) }

/-- The underlying `PartialOrder` of `alg.toSecPseudocomplOrder hsingle` is `alg.partialOrder`. -/
theorem toSecPseudocomplOrder_toPartialOrder
    (hsingle : ∀ x y : A, alg.imp y x = {alg.top} → (alg.imp x y).Subsingleton) :
    (alg.toSecPseudocomplOrder hsingle).toPartialOrder = alg.partialOrder := rfl

/-- The top element of `alg.toSecPseudocomplOrder hsingle` is `alg.top`. -/
theorem toSecPseudocomplOrder_top
    (hsingle : ∀ x y : A, alg.imp y x = {alg.top} → (alg.imp x y).Subsingleton) :
    (alg.toSecPseudocomplOrder hsingle).toOrderTop.top = alg.top := rfl

/-- In `alg.toSecPseudocomplOrder hsingle`, every sectional pseudocomplement `x^y` belongs to
`alg.imp x y`. -/
theorem toSecPseudocomplOrder_secCompl_mem
    (hsingle : ∀ x y : A, alg.imp y x = {alg.top} → (alg.imp x y).Subsingleton)
    {x y : A} (hyx : @LE.le A (alg.toSecPseudocomplOrder hsingle).toPartialOrder.toLE y x) :
    @secCompl A (alg.toSecPseudocomplOrder hsingle).toPartialOrder
        (alg.toSecPseudocomplOrder hsingle).toOrderTop
        (alg.toSecPseudocomplOrder hsingle).toSecPseudocompl x y hyx ∈
      alg.imp x y := by
  rw [@secCompl_def A (alg.toSecPseudocomplOrder hsingle).toPartialOrder
    (alg.toSecPseudocomplOrder hsingle).toOrderTop
    (alg.toSecPseudocomplOrder hsingle).toSecPseudocompl]
  exact alg.coreScompl_mem y ⟨x, hyx⟩

end CoreOrder

end IAlgebraCore

/-- An `I`-algebra `(A, →, 1)` satisfying `(I1)–(I6)`, where finite `I`-algebras correspond
bijectively to finite posets with pseudocomplemented sections. -/
@[ext]
structure IAlgebra (A : Type*) extends IAlgebraCore A where
  /-- `(I6)`: `x → y` equals the set of singletons `z → y` over minimal upper bounds `z` of
  `{x, y}`. -/
  imp_formula : ∀ x y : A, imp x y =
    {w : A | ∃ z : A, imp x z = {top} ∧ imp y z = {top} ∧
      (∀ u : A, imp x u = {top} → imp y u = {top} → imp u z = {top} → u = z) ∧
      imp z y = {w}}

namespace IAlgebra

section Operations

variable {A : Type*} (alg : IAlgebra A)

/-- When `y ≤ x` (i.e. `y → x = {1}`), `(I2)` and `(I6)` force `x → y` to be a singleton. -/
theorem imp_subsingleton_of_le {x y : A} (hyx : alg.imp y x = {alg.top}) :
    (alg.imp x y).Subsingleton := by
  intro w₁ hw₁ w₂ hw₂
  rw [alg.imp_formula x y] at hw₁ hw₂
  obtain ⟨z₁, hxz₁, _, hmin₁, hz₁w₁⟩ := hw₁
  obtain ⟨z₂, hxz₂, _, hmin₂, hz₂w₂⟩ := hw₂
  have hx_eq₁ : x = z₁ := hmin₁ x (alg.imp_self x) hyx hxz₁
  have hx_eq₂ : x = z₂ := hmin₂ x (alg.imp_self x) hyx hxz₂
  rw [← hx_eq₁] at hz₁w₁
  rw [← hx_eq₂] at hz₂w₂
  have hsingle : ({w₁} : Set A) = {w₂} := hz₁w₁.symm.trans hz₂w₂
  exact Set.singleton_eq_singleton_iff.mp hsingle

/-- Construct a poset with pseudocomplemented sections `ℙ(𝔸)` from an `I`-algebra `𝔸`. -/
noncomputable def toSecPseudocomplOrder : SecPseudocomplOrder A :=
  alg.toIAlgebraCore.toSecPseudocomplOrder (fun _ _ h ↦ alg.imp_subsingleton_of_le h)

/-- Characterization of the induced order in `ℙ(𝔸)`: `x ≤ y ↔ x → y = {1}`. -/
theorem toSecPseudocomplOrder_le_iff (x y : A) :
    @LE.le A alg.toSecPseudocomplOrder.toPartialOrder.toLE x y ↔ alg.imp x y = {alg.top} :=
  Iff.rfl

/-- The top element of `ℙ(𝔸)` is `alg.top`. -/
theorem toSecPseudocomplOrder_top : alg.toSecPseudocomplOrder.toOrderTop.top = alg.top :=
  rfl

/-- Characterization of the sectional pseudocomplement `x^y` in `ℙ(𝔸)`: for `y ≤ x`,
`alg.imp x y = {secCompl x y hyx}`. -/
theorem toSecPseudocomplOrder_imp_eq_singleton_secCompl {x y : A}
    (hyx : @LE.le A alg.toSecPseudocomplOrder.toPartialOrder.toLE y x) :
    alg.imp x y =
      {@secCompl A alg.toSecPseudocomplOrder.toPartialOrder
        alg.toSecPseudocomplOrder.toOrderTop
        alg.toSecPseudocomplOrder.toSecPseudocompl x y hyx} := by
  let _ := alg.toSecPseudocomplOrder.toPartialOrder
  let _ := alg.toSecPseudocomplOrder.toOrderTop
  let _ := alg.toSecPseudocomplOrder.toSecPseudocompl
  have hxy_sub : (alg.imp x y).Subsingleton :=
    alg.imp_subsingleton_of_le ((alg.toSecPseudocomplOrder_le_iff y x).mp hyx)
  have hw_mem := alg.toIAlgebraCore.toSecPseudocomplOrder_secCompl_mem
    (fun _ _ h ↦ alg.imp_subsingleton_of_le h) hyx
  ext u
  simp only [Set.mem_singleton_iff]
  exact ⟨fun hu ↦ hxy_sub hu hw_mem, fun hu ↦ hu ▸ hw_mem⟩

/-- Characterization of `x^y` in `ℙ(𝔸)` via singleton implication:
`w = secCompl x y hyx ↔ alg.imp x y = {w}`. -/
theorem toSecPseudocomplOrder_secCompl_eq_iff {x y w : A}
    (hyx : @LE.le A alg.toSecPseudocomplOrder.toPartialOrder.toLE y x) :
    w = @secCompl A alg.toSecPseudocomplOrder.toPartialOrder
        alg.toSecPseudocomplOrder.toOrderTop alg.toSecPseudocomplOrder.toSecPseudocompl x y hyx ↔
      alg.imp x y = {w} := by
  rw [alg.toSecPseudocomplOrder_imp_eq_singleton_secCompl hyx, Set.singleton_eq_singleton_iff,
    eq_comm]

end Operations

end IAlgebra

section Correspondence

/-- Construct the finite `I`-algebra `𝕀(ℙ) = (P, →, 1)` from a finite poset with
pseudocomplemented sections `ℙ`. -/
def SecPseudocomplPoset.toIAlgebra (P : Type*) [PartialOrder P] [OrderTop P]
    [SecPseudocomplPoset P] [Finite P] : IAlgebra P where
  imp := secImp
  imp_nonempty := secImp_nonempty
  top := ⊤
  imp_self x := secImp_eq_singleton_top_iff.mpr le_rfl
  imp_top x := secImp_eq_singleton_top_iff.mpr le_top
  eq_of_imp x y h₁ h₂ := by
    rw [secImp_eq_singleton_top_iff] at h₁ h₂
    exact le_antisymm h₁ h₂
  imp_trans x y z h₁ h₂ := by
    rw [secImp_eq_singleton_top_iff] at h₁ h₂ ⊢
    exact h₁.trans h₂
  imp_section_disjoint x y z hyz hzx hzw := by
    rw [secImp_eq_singleton_top_iff] at hyz hzx
    have hyx : y ≤ x := hyz.trans hzx
    have hzx_y : z ≤ secCompl x y hyx := by
      have hw := hzw (secCompl x y hyx) (by rw [secImp_eq_of_le hyx]; exact rfl)
      rwa [secImp_eq_singleton_top_iff] at hw
    have hz_mem : z ∈ lowerBounds {x, secCompl x y hyx} ∩ Set.Ici y := by
      refine ⟨?_, hyz⟩
      intro w hw
      rcases Set.mem_insert_iff.mp hw with rfl | hw
      · exact hzx
      · rw [Set.mem_singleton_iff.mp hw]
        exact hzx_y
    rw [lowerBounds_pair_secCompl_inter_Ici x y hyx] at hz_mem
    exact Set.mem_singleton_iff.mp hz_mem
  imp_section_le x y u hyx hyu hmin w hw := by
    rw [secImp_eq_singleton_top_iff] at hyx hyu ⊢
    rw [secImp_eq_of_le hyx, Set.mem_singleton_iff] at hw
    subst hw
    refine (le_secCompl_iff hyx hyu).mpr ?_
    ext z
    refine ⟨fun ⟨hz, hyz⟩ ↦ ?_, fun hz ↦ ?_⟩
    · have hzx : z ≤ x := hz (Set.mem_insert _ _)
      have hzu : z ≤ u := hz (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have hzy : z = y := hmin z (secImp_eq_singleton_top_iff.mpr hyz)
        (secImp_eq_singleton_top_iff.mpr hzx) (secImp_eq_singleton_top_iff.mpr hzu)
      exact Set.mem_singleton_iff.mpr hzy
    · rw [Set.mem_singleton_iff.mp hz]
      refine ⟨?_, le_rfl⟩
      intro v hv
      rcases Set.mem_insert_iff.mp hv with rfl | hv
      · exact hyx
      · rw [Set.mem_singleton_iff.mp hv]
        exact hyu
  imp_formula x y := by
    ext w
    simp only [mem_secImp_iff, mem_minElts_iff, mem_upperBounds, Set.mem_insert_iff,
      Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, secImp_eq_singleton_top_iff,
      Set.mem_ofPred_eq]
    refine ⟨fun ⟨z, ⟨⟨hxz, hyz⟩, hmin⟩, hyz', hzw⟩ ↦ ?_,
      fun ⟨z, hxz, hyz, hmin, hzw⟩ ↦ ?_⟩
    · refine ⟨z, hxz, hyz, fun u hxu hyu huz ↦ (hmin ⟨hxu, hyu⟩ huz).symm, ?_⟩
      rw [secImp_eq_of_le hyz', hzw]
    · refine ⟨z, ⟨⟨hxz, hyz⟩, fun u ⟨hxu, hyu⟩ huz ↦ (hmin u hxu hyu huz).symm⟩, hyz, ?_⟩
      rw [secImp_eq_of_le hyz, Set.singleton_eq_singleton_iff] at hzw
      exact hzw

/-- Construct the finite `I`-algebra `𝕀(ℙ)` from a bundled `Order.SecPseudocomplOrder`. -/
def SecPseudocomplOrder.toIAlgebra {P : Type*} [Finite P] (ps : SecPseudocomplOrder P) :
    IAlgebra P :=
  @SecPseudocomplPoset.toIAlgebra P ps.toPartialOrder ps.toOrderTop ps.toSecPseudocompl _

/-- Round-trip identity `ℙ(𝕀(ℙ)) = ℙ` for any finite poset with pseudocomplemented sections. -/
theorem secPseudocomplOrder_toIAlgebra_toSecPseudocomplOrder {P : Type*} [Finite P]
    (ps : SecPseudocomplOrder P) :
    ps.toIAlgebra.toSecPseudocomplOrder = ps := by
  ext x y
  rw [ps.toIAlgebra.toSecPseudocomplOrder_le_iff]
  exact @secImp_eq_singleton_top_iff P ps.toPartialOrder ps.toOrderTop ps.toSecPseudocompl _ x y

/-- Direct sectional-pseudocomplement equality in `ℙ(𝕀(ℙ)) = ℙ`: `a_b = a^b` for `b ≤ a`. -/
theorem secCompl_toIAlgebra_toSecPseudocomplOrder {P : Type*} [Finite P]
    (ps : SecPseudocomplOrder P) {a b : P} (hba : @LE.le P ps.toPartialOrder.toLE b a) :
    @secCompl P ps.toIAlgebra.toSecPseudocomplOrder.toPartialOrder
        ps.toIAlgebra.toSecPseudocomplOrder.toOrderTop
        ps.toIAlgebra.toSecPseudocomplOrder.toSecPseudocompl a b
        ((ps.toIAlgebra.toSecPseudocomplOrder_le_iff b a).mpr
          ((@secImp_eq_singleton_top_iff P ps.toPartialOrder ps.toOrderTop
            ps.toSecPseudocompl _ b a).mpr hba)) =
      @secCompl P ps.toPartialOrder ps.toOrderTop ps.toSecPseudocompl a b hba := by
  have h1 := ps.toIAlgebra.toSecPseudocomplOrder_imp_eq_singleton_secCompl
    ((ps.toIAlgebra.toSecPseudocomplOrder_le_iff b a).mpr
      ((@secImp_eq_singleton_top_iff P ps.toPartialOrder ps.toOrderTop
        ps.toSecPseudocompl _ b a).mpr hba))
  have h2 : ps.toIAlgebra.imp a b =
      {@secCompl P ps.toPartialOrder ps.toOrderTop ps.toSecPseudocompl a b hba} :=
    @secImp_eq_of_le P ps.toPartialOrder ps.toOrderTop ps.toSecPseudocompl a b hba
  exact Set.singleton_eq_singleton_iff.mp (h1.symm.trans h2)

/-- Round-trip identity `𝕀(ℙ(𝔸)) = 𝔸` for any finite `I`-algebra `𝔸`. -/
theorem IAlgebra.toIAlgebra_toSecPseudocomplOrder {A : Type*} [Finite A] (alg : IAlgebra A) :
    alg.toSecPseudocomplOrder.toIAlgebra = alg := by
  refine IAlgebra.ext (funext fun x ↦ funext fun y ↦ ?_) alg.toSecPseudocomplOrder_top
  let _ := alg.toSecPseudocomplOrder.toPartialOrder
  let _ := alg.toSecPseudocomplOrder.toOrderTop
  let _ := alg.toSecPseudocomplOrder.toSecPseudocompl
  rw [alg.imp_formula x y]
  change @secImp A alg.toSecPseudocomplOrder.toPartialOrder
    alg.toSecPseudocomplOrder.toOrderTop alg.toSecPseudocomplOrder.toSecPseudocompl x y = _
  ext w
  simp only [@mem_secImp_iff A alg.toSecPseudocomplOrder.toPartialOrder
      alg.toSecPseudocomplOrder.toOrderTop alg.toSecPseudocomplOrder.toSecPseudocompl,
    @mem_minElts_iff A alg.toSecPseudocomplOrder.toPartialOrder,
    @mem_upperBounds A alg.toSecPseudocomplOrder.toPartialOrder.toPreorder,
    Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨z, ⟨⟨hxz, hyz⟩, hmin⟩, hyz', hzw⟩
    have hxz' := (alg.toSecPseudocomplOrder_le_iff x z).mp hxz
    have hyz'' := (alg.toSecPseudocomplOrder_le_iff y z).mp hyz
    refine ⟨z, hxz', hyz'', fun u hxu hyu huz ↦ ?_, ?_⟩
    · have hxu' := (alg.toSecPseudocomplOrder_le_iff x u).mpr hxu
      have hyu' := (alg.toSecPseudocomplOrder_le_iff y u).mpr hyu
      have huz' := (alg.toSecPseudocomplOrder_le_iff u z).mpr huz
      exact (hmin ⟨hxu', hyu'⟩ huz').symm
    · exact (alg.toSecPseudocomplOrder_secCompl_eq_iff hyz').mp hzw.symm
  · rintro ⟨z, hxz, hyz, hmin, hzw⟩
    have hxz' := (alg.toSecPseudocomplOrder_le_iff x z).mpr hxz
    have hyz' := (alg.toSecPseudocomplOrder_le_iff y z).mpr hyz
    refine ⟨z, ⟨⟨hxz', hyz'⟩, fun u ⟨hxu, hyu⟩ huz ↦ ?_⟩, hyz', ?_⟩
    · have hxu' := (alg.toSecPseudocomplOrder_le_iff x u).mp hxu
      have hyu' := (alg.toSecPseudocomplOrder_le_iff y u).mp hyu
      have huz' := (alg.toSecPseudocomplOrder_le_iff u z).mp huz
      exact (hmin u hxu' hyu' huz').symm
    · exact ((alg.toSecPseudocomplOrder_secCompl_eq_iff hyz').mpr hzw).symm

/-- Bijective correspondence between finite posets with pseudocomplemented sections and finite
`I`-algebras on the same finite carrier `P`. -/
noncomputable def secPseudocomplOrderEquivIAlgebra (P : Type*) [Finite P] :
    SecPseudocomplOrder P ≃ IAlgebra P where
  toFun ps := ps.toIAlgebra
  invFun alg := alg.toSecPseudocomplOrder
  left_inv ps := secPseudocomplOrder_toIAlgebra_toSecPseudocomplOrder ps
  right_inv alg := alg.toIAlgebra_toSecPseudocomplOrder

@[simp, grind =]
lemma secPseudocomplOrderEquivIAlgebra_apply {P : Type*} [Finite P]
    (ps : SecPseudocomplOrder P) :
    secPseudocomplOrderEquivIAlgebra P ps = ps.toIAlgebra := rfl

@[simp, grind =]
lemma secPseudocomplOrderEquivIAlgebra_symm_apply {P : Type*} [Finite P]
    (alg : IAlgebra P) :
    (secPseudocomplOrderEquivIAlgebra P).symm alg = alg.toSecPseudocomplOrder := rfl

end Correspondence

end Order

end Papers.arxiv_2108_09548
