module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Helmut Länger, "Algebras
   describing pseudocomplemented, relatively pseudocomplemented and sectionally
   pseudocomplemented posets", arXiv:2103.12582, https://arxiv.org/abs/2103.12582. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_12582.CongruenceTerms
public import Papers.arxiv_2103_12582.ExamplesOneToThree
public import Papers.arxiv_2103_12582.ExamplesFourToNonStrong

/-!
# Section 7 Direct-Product Congruence Decomposability & Concrete Benchmarks

Formalization of the remaining Section 7 conclusions (`arXiv:2103.12582v1`) together with concrete
Section 6 and Section 7 benchmarks across Boolean algebras, Heyting algebras, `Order.BowtiePoset`,
and the finite poset examples (`Fig1Poset`, `Fig2Poset`, `Fig3Poset`, `Fig5Poset`,
`NonStrongSpcPoset`):

1. `isMajorityTermOn_prod`: coordinatewise preservation of majority terms on direct products.
2. Direct-product congruence decomposability (Fraser–Horn property) and canonical congruence lattice
   order isomorphisms `Con(A₁) × Con(A₂) ≃o Con(A₁ × A₂)` for `StoneAssignedAlg`,
   `SectPcAssignedAlg`, and `SectPcTopAssignedAlg`.
3. `exists_distinct_congruences_relPc_fig1`: concrete Section 7 witness on `Fig1Poset` showing
   that distinct assigned meet-directoids yield distinct congruence relations on `(P, ⊓, *, 1)`.
4. Section 6 and Section 7 instances for `BooleanAlgebra`, `HeytingAlgebra`, `Order.BowtiePoset`,
   `Fig1Poset`, `Fig2Poset`, `Fig3Poset`, `Fig5Poset`, `NonStrongSpcPoset`, and `Bool × Bool`.
-/

public section

namespace Papers.arxiv_2103_12582

open Order FirstOrder FirstOrder.Language

/-! ### 1. Majority Terms on Direct Products & Direct-Product Congruence Decomposability -/

section ProductCongruenceDecomposability

/-- Coordinatewise preservation of `IsMajorityTermOn` on a binary product `M × N` of
`L`-structures sharing a ternary majority term `m`. -/
theorem isMajorityTermOn_prod {L : Language} {M N : Type*} [L.Structure M] [L.Structure N]
    {m : L.Term (Fin 3)} (hM : IsMajorityTermOn L M m) (hN : IsMajorityTermOn L N m) :
    IsMajorityTermOn L (M × N) m := by
  have hmM := isMajorityTermOn_iff.mp hM
  have hmN := isMajorityTermOn_iff.mp hN
  have hproj (v : Fin 3 → M × N) :
      m.realize v = (m.realize (Prod.fst ∘ v), m.realize (Prod.snd ∘ v)) :=
    Prod.ext (HomClass.realize_term (Hom.fst L M N)).symm
      (HomClass.realize_term (Hom.snd L M N)).symm
  have hfst (a b c : M × N) : Prod.fst ∘ ![a, b, c] = ![a.1, b.1, c.1] :=
    funext fun i ↦ by fin_cases i <;> rfl
  have hsnd (a b c : M × N) : Prod.snd ∘ ![a, b, c] = ![a.2, b.2, c.2] :=
    funext fun i ↦ by fin_cases i <;> rfl
  refine isMajorityTermOn_iff.mpr ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · rw [hproj, hfst, hsnd, hmM.1, hmN.1]
  · rw [hproj, hfst, hsnd, hmM.2.1, hmN.2.1]
  · rw [hproj, hfst, hsnd, hmM.2.2, hmN.2.2]

section StoneProd
variable {P₁ P₂ : Type*} [PartialOrder P₁] [PartialOrder P₂]
  {sup₁ inf₁ : P₁ → P₁ → P₁} {star₁ : P₁ → P₁} {zero₁ : P₁}
  {sup₂ inf₂ : P₂ → P₂ → P₂} {star₂ : P₂ → P₂} {zero₂ : P₂}

/-- `stoneMajorityTerm` is a majority term on the binary product of two assigned $\lambda$-lattice
`StoneAssignedAlg` algebras. -/
theorem isMajorityTermOn_stoneAssignedAlg_prod
    (hL₁ : IsAssignedLambdaLattice sup₁ inf₁) (hL₂ : IsAssignedLambdaLattice sup₂ inf₂) :
    IsMajorityTermOn stoneAlgLang
      (StoneAssignedAlg P₁ sup₁ inf₁ star₁ zero₁ × StoneAssignedAlg P₂ sup₂ inf₂ star₂ zero₂)
      stoneMajorityTerm :=
  isMajorityTermOn_prod (isMajorityTermOn_stoneAssignedAlg hL₁)
    (isMajorityTermOn_stoneAssignedAlg hL₂)

/-- The binary product of two assigned $\lambda$-lattice `StoneAssignedAlg` algebras is
congruence-distributive. -/
theorem isCongruenceDistributive_stoneAssignedAlg_prod
    (hL₁ : IsAssignedLambdaLattice sup₁ inf₁) (hL₂ : IsAssignedLambdaLattice sup₂ inf₂) :
    IsCongruenceDistributive stoneAlgLang
      (StoneAssignedAlg P₁ sup₁ inf₁ star₁ zero₁ × StoneAssignedAlg P₂ sup₂ inf₂ star₂ zero₂) :=
  isCongruenceDistributive_of_isMajorityTermOn (isMajorityTermOn_stoneAssignedAlg_prod hL₁ hL₂)

/-- Section 7 direct congruence decomposability for `StoneAssignedAlg`: every congruence `Θ` on
`A₁ × A₂` decomposes as `Θ₁.prod Θ₂`. -/
theorem exists_congruence_prod_eq_stoneAssignedAlg
    (hL₁ : IsAssignedLambdaLattice sup₁ inf₁) (hL₂ : IsAssignedLambdaLattice sup₂ inf₂)
    (Θ : stoneAlgLang.Congruence
      (StoneAssignedAlg P₁ sup₁ inf₁ star₁ zero₁ × StoneAssignedAlg P₂ sup₂ inf₂ star₂ zero₂)) :
    ∃ (Θ₁ : stoneAlgLang.Congruence (StoneAssignedAlg P₁ sup₁ inf₁ star₁ zero₁))
      (Θ₂ : stoneAlgLang.Congruence (StoneAssignedAlg P₂ sup₂ inf₂ star₂ zero₂)),
      Θ₁.prod Θ₂ = Θ :=
  exists_congruence_prod_eq_of_isCongruenceDistributive
    (isCongruenceDistributive_stoneAssignedAlg_prod hL₁ hL₂) Θ

/-- Canonical congruence lattice order isomorphism `Con(A₁) × Con(A₂) ≃o Con(A₁ × A₂)` for
assigned $\lambda$-lattice `StoneAssignedAlg` algebras. -/
@[expose] def stoneAssignedAlgProdCongruenceOrderIso
    (hL₁ : IsAssignedLambdaLattice sup₁ inf₁) (hL₂ : IsAssignedLambdaLattice sup₂ inf₂) :
    stoneAlgLang.Congruence (StoneAssignedAlg P₁ sup₁ inf₁ star₁ zero₁) ×
      stoneAlgLang.Congruence (StoneAssignedAlg P₂ sup₂ inf₂ star₂ zero₂) ≃o
    stoneAlgLang.Congruence
      (StoneAssignedAlg P₁ sup₁ inf₁ star₁ zero₁ × StoneAssignedAlg P₂ sup₂ inf₂ star₂ zero₂) :=
  congruenceProdOrderIso (isCongruenceDistributive_stoneAssignedAlg_prod hL₁ hL₂)

@[simp, grind =] theorem stoneAssignedAlgProdCongruenceOrderIso_apply
    (hL₁ : IsAssignedLambdaLattice sup₁ inf₁) (hL₂ : IsAssignedLambdaLattice sup₂ inf₂)
    (p : stoneAlgLang.Congruence (StoneAssignedAlg P₁ sup₁ inf₁ star₁ zero₁) ×
      stoneAlgLang.Congruence (StoneAssignedAlg P₂ sup₂ inf₂ star₂ zero₂)) :
    stoneAssignedAlgProdCongruenceOrderIso hL₁ hL₂ p = p.1.prod p.2 := rfl

@[simp, grind =] theorem stoneAssignedAlgProdCongruenceOrderIso_symm_apply
    (hL₁ : IsAssignedLambdaLattice sup₁ inf₁) (hL₂ : IsAssignedLambdaLattice sup₂ inf₂)
    (Θ : stoneAlgLang.Congruence
      (StoneAssignedAlg P₁ sup₁ inf₁ star₁ zero₁ × StoneAssignedAlg P₂ sup₂ inf₂ star₂ zero₂)) :
    (stoneAssignedAlgProdCongruenceOrderIso hL₁ hL₂).symm Θ =
      (Θ.map (Hom.fst stoneAlgLang _ _), Θ.map (Hom.snd stoneAlgLang _ _)) := rfl

end StoneProd

section SectPcProd
variable {P₁ P₂ : Type*} [PartialOrder P₁] [PartialOrder P₂]
  {sup₁ inf₁ sectImp₁ : P₁ → P₁ → P₁} {sup₂ inf₂ sectImp₂ : P₂ → P₂ → P₂}

/-- `sectPcMajorityTerm` is a majority term on the binary product of two assigned
$\lambda$-lattice `SectPcAssignedAlg` algebras. -/
theorem isMajorityTermOn_sectPcAssignedAlg_prod
    (hL₁ : IsAssignedLambdaLattice sup₁ inf₁) (hL₂ : IsAssignedLambdaLattice sup₂ inf₂) :
    IsMajorityTermOn sectPcAlgLang
      (SectPcAssignedAlg P₁ sup₁ inf₁ sectImp₁ × SectPcAssignedAlg P₂ sup₂ inf₂ sectImp₂)
      sectPcMajorityTerm :=
  isMajorityTermOn_prod (isMajorityTermOn_sectPcAssignedAlg hL₁)
    (isMajorityTermOn_sectPcAssignedAlg hL₂)

/-- The binary product of two assigned $\lambda$-lattice `SectPcAssignedAlg` algebras is
congruence-distributive. -/
theorem isCongruenceDistributive_sectPcAssignedAlg_prod
    (hL₁ : IsAssignedLambdaLattice sup₁ inf₁) (hL₂ : IsAssignedLambdaLattice sup₂ inf₂) :
    IsCongruenceDistributive sectPcAlgLang
      (SectPcAssignedAlg P₁ sup₁ inf₁ sectImp₁ × SectPcAssignedAlg P₂ sup₂ inf₂ sectImp₂) :=
  isCongruenceDistributive_of_isMajorityTermOn (isMajorityTermOn_sectPcAssignedAlg_prod hL₁ hL₂)

/-- Section 7 direct congruence decomposability for `SectPcAssignedAlg`: every congruence `Θ` on
`A₁ × A₂` decomposes as `Θ₁.prod Θ₂`. -/
theorem exists_congruence_prod_eq_sectPcAssignedAlg
    (hL₁ : IsAssignedLambdaLattice sup₁ inf₁) (hL₂ : IsAssignedLambdaLattice sup₂ inf₂)
    (Θ : sectPcAlgLang.Congruence
      (SectPcAssignedAlg P₁ sup₁ inf₁ sectImp₁ × SectPcAssignedAlg P₂ sup₂ inf₂ sectImp₂)) :
    ∃ (Θ₁ : sectPcAlgLang.Congruence (SectPcAssignedAlg P₁ sup₁ inf₁ sectImp₁))
      (Θ₂ : sectPcAlgLang.Congruence (SectPcAssignedAlg P₂ sup₂ inf₂ sectImp₂)),
      Θ₁.prod Θ₂ = Θ :=
  exists_congruence_prod_eq_of_isCongruenceDistributive
    (isCongruenceDistributive_sectPcAssignedAlg_prod hL₁ hL₂) Θ

/-- Canonical congruence lattice order isomorphism `Con(A₁) × Con(A₂) ≃o Con(A₁ × A₂)` for
nonempty assigned $\lambda$-lattice `SectPcAssignedAlg` algebras. -/
@[expose] def sectPcAssignedAlgProdCongruenceOrderIso [Nonempty P₁] [Nonempty P₂]
    (hL₁ : IsAssignedLambdaLattice sup₁ inf₁) (hL₂ : IsAssignedLambdaLattice sup₂ inf₂) :
    sectPcAlgLang.Congruence (SectPcAssignedAlg P₁ sup₁ inf₁ sectImp₁) ×
      sectPcAlgLang.Congruence (SectPcAssignedAlg P₂ sup₂ inf₂ sectImp₂) ≃o
    sectPcAlgLang.Congruence
      (SectPcAssignedAlg P₁ sup₁ inf₁ sectImp₁ × SectPcAssignedAlg P₂ sup₂ inf₂ sectImp₂) :=
  congruenceProdOrderIso (isCongruenceDistributive_sectPcAssignedAlg_prod hL₁ hL₂)

@[simp, grind =] theorem sectPcAssignedAlgProdCongruenceOrderIso_apply [Nonempty P₁] [Nonempty P₂]
    (hL₁ : IsAssignedLambdaLattice sup₁ inf₁) (hL₂ : IsAssignedLambdaLattice sup₂ inf₂)
    (p : sectPcAlgLang.Congruence (SectPcAssignedAlg P₁ sup₁ inf₁ sectImp₁) ×
      sectPcAlgLang.Congruence (SectPcAssignedAlg P₂ sup₂ inf₂ sectImp₂)) :
    sectPcAssignedAlgProdCongruenceOrderIso hL₁ hL₂ p = p.1.prod p.2 := rfl

@[simp, grind =] theorem sectPcAssignedAlgProdCongruenceOrderIso_symm_apply
    [Nonempty P₁] [Nonempty P₂] (hL₁ : IsAssignedLambdaLattice sup₁ inf₁)
    (hL₂ : IsAssignedLambdaLattice sup₂ inf₂)
    (Θ : sectPcAlgLang.Congruence
      (SectPcAssignedAlg P₁ sup₁ inf₁ sectImp₁ × SectPcAssignedAlg P₂ sup₂ inf₂ sectImp₂)) :
    (sectPcAssignedAlgProdCongruenceOrderIso hL₁ hL₂).symm Θ =
      (Θ.map (Hom.fst sectPcAlgLang _ _), Θ.map (Hom.snd sectPcAlgLang _ _)) := rfl

end SectPcProd

section SectPcTopProd
variable {P₁ P₂ : Type*} [PartialOrder P₁] [PartialOrder P₂]
  {sup₁ inf₁ sectImp₁ : P₁ → P₁ → P₁} {one₁ : P₁}
  {sup₂ inf₂ sectImp₂ : P₂ → P₂ → P₂} {one₂ : P₂}

/-- `sectPcTopMajorityTerm` is a majority term on the binary product of two assigned
$\lambda$-lattice `SectPcTopAssignedAlg` algebras. -/
theorem isMajorityTermOn_sectPcTopAssignedAlg_prod
    (hL₁ : IsAssignedLambdaLattice sup₁ inf₁) (hL₂ : IsAssignedLambdaLattice sup₂ inf₂) :
    IsMajorityTermOn sectPcTopAlgLang
      (SectPcTopAssignedAlg P₁ sup₁ inf₁ sectImp₁ one₁ ×
        SectPcTopAssignedAlg P₂ sup₂ inf₂ sectImp₂ one₂)
      sectPcTopMajorityTerm :=
  isMajorityTermOn_prod (isMajorityTermOn_sectPcTopAssignedAlg hL₁)
    (isMajorityTermOn_sectPcTopAssignedAlg hL₂)

/-- The binary product of two assigned $\lambda$-lattice `SectPcTopAssignedAlg` algebras is
congruence-distributive. -/
theorem isCongruenceDistributive_sectPcTopAssignedAlg_prod
    (hL₁ : IsAssignedLambdaLattice sup₁ inf₁) (hL₂ : IsAssignedLambdaLattice sup₂ inf₂) :
    IsCongruenceDistributive sectPcTopAlgLang
      (SectPcTopAssignedAlg P₁ sup₁ inf₁ sectImp₁ one₁ ×
        SectPcTopAssignedAlg P₂ sup₂ inf₂ sectImp₂ one₂) :=
  isCongruenceDistributive_of_isMajorityTermOn
    (isMajorityTermOn_sectPcTopAssignedAlg_prod hL₁ hL₂)

/-- Section 7 direct congruence decomposability for `SectPcTopAssignedAlg`: every congruence `Θ`
on `A₁ × A₂` decomposes as `Θ₁.prod Θ₂`. -/
theorem exists_congruence_prod_eq_sectPcTopAssignedAlg
    (hL₁ : IsAssignedLambdaLattice sup₁ inf₁) (hL₂ : IsAssignedLambdaLattice sup₂ inf₂)
    (Θ : sectPcTopAlgLang.Congruence
      (SectPcTopAssignedAlg P₁ sup₁ inf₁ sectImp₁ one₁ ×
        SectPcTopAssignedAlg P₂ sup₂ inf₂ sectImp₂ one₂)) :
    ∃ (Θ₁ : sectPcTopAlgLang.Congruence (SectPcTopAssignedAlg P₁ sup₁ inf₁ sectImp₁ one₁))
      (Θ₂ : sectPcTopAlgLang.Congruence (SectPcTopAssignedAlg P₂ sup₂ inf₂ sectImp₂ one₂)),
      Θ₁.prod Θ₂ = Θ :=
  exists_congruence_prod_eq_of_isCongruenceDistributive
    (isCongruenceDistributive_sectPcTopAssignedAlg_prod hL₁ hL₂) Θ

/-- Canonical congruence lattice order isomorphism `Con(A₁) × Con(A₂) ≃o Con(A₁ × A₂)` for
assigned $\lambda$-lattice `SectPcTopAssignedAlg` algebras. -/
@[expose] def sectPcTopAssignedAlgProdCongruenceOrderIso
    (hL₁ : IsAssignedLambdaLattice sup₁ inf₁) (hL₂ : IsAssignedLambdaLattice sup₂ inf₂) :
    sectPcTopAlgLang.Congruence (SectPcTopAssignedAlg P₁ sup₁ inf₁ sectImp₁ one₁) ×
      sectPcTopAlgLang.Congruence (SectPcTopAssignedAlg P₂ sup₂ inf₂ sectImp₂ one₂) ≃o
    sectPcTopAlgLang.Congruence
      (SectPcTopAssignedAlg P₁ sup₁ inf₁ sectImp₁ one₁ ×
        SectPcTopAssignedAlg P₂ sup₂ inf₂ sectImp₂ one₂) :=
  congruenceProdOrderIso (isCongruenceDistributive_sectPcTopAssignedAlg_prod hL₁ hL₂)

@[simp, grind =] theorem sectPcTopAssignedAlgProdCongruenceOrderIso_apply
    (hL₁ : IsAssignedLambdaLattice sup₁ inf₁) (hL₂ : IsAssignedLambdaLattice sup₂ inf₂)
    (p : sectPcTopAlgLang.Congruence (SectPcTopAssignedAlg P₁ sup₁ inf₁ sectImp₁ one₁) ×
      sectPcTopAlgLang.Congruence (SectPcTopAssignedAlg P₂ sup₂ inf₂ sectImp₂ one₂)) :
    sectPcTopAssignedAlgProdCongruenceOrderIso hL₁ hL₂ p = p.1.prod p.2 := rfl

@[simp, grind =] theorem sectPcTopAssignedAlgProdCongruenceOrderIso_symm_apply
    (hL₁ : IsAssignedLambdaLattice sup₁ inf₁) (hL₂ : IsAssignedLambdaLattice sup₂ inf₂)
    (Θ : sectPcTopAlgLang.Congruence
      (SectPcTopAssignedAlg P₁ sup₁ inf₁ sectImp₁ one₁ ×
        SectPcTopAssignedAlg P₂ sup₂ inf₂ sectImp₂ one₂)) :
    (sectPcTopAssignedAlgProdCongruenceOrderIso hL₁ hL₂).symm Θ =
      (Θ.map (Hom.fst sectPcTopAlgLang _ _), Θ.map (Hom.snd sectPcTopAlgLang _ _)) := rfl

end SectPcTopProd

end ProductCongruenceDecomposability

/-! ### 2. Section 7 Non-Uniqueness of Congruences Across Assigned Algebras -/

section CongruenceNonUniqueness

private def fig1InfLeft (x y : Fig1Poset) : Fig1Poset :=
  if Fig1Poset.leBool x y then x else if Fig1Poset.leBool y x then y else match x, y with
    | .c, .d | .d, .c => .a | _, _ => .zero

private def fig1InfRight (x y : Fig1Poset) : Fig1Poset :=
  if Fig1Poset.leBool x y then x else if Fig1Poset.leBool y x then y else match x, y with
    | .c, .d | .d, .c => .b | _, _ => .zero

private lemma isAssignedMeetDirectoid_fig1InfLeft : IsAssignedMeetDirectoid fig1InfLeft := by
  rw [isAssignedMeetDirectoid_iff_prescription]
  refine ⟨by intro x; cases x <;> decide, fun x y hxy ↦ ?_, fun x y ↦ ?_⟩
  · revert hxy; cases x <;> cases y <;> decide
  · simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq]
    cases x <;> cases y <;> decide

private lemma isAssignedMeetDirectoid_fig1InfRight : IsAssignedMeetDirectoid fig1InfRight := by
  rw [isAssignedMeetDirectoid_iff_prescription]
  refine ⟨by intro x; cases x <;> decide, fun x y hxy ↦ ?_, fun x y ↦ ?_⟩
  · revert hxy; cases x <;> cases y <;> decide
  · simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq]
    cases x <;> cases y <;> decide

private def fig1BoolProj : Fig1Poset → Bool
  | .zero | .b => false
  | .a | .c | .d | .one => true

private def fig1ToBoolRelPcHom :
    RelPcAssignedAlg Fig1Poset fig1InfLeft fig1Imp .one →[relPcAlgLang]
      RelPcAssignedAlg Bool (· ⊓ ·) (· ⇨ ·) true where
  toFun x := ⟨fig1BoolProj x.toCarrier⟩
  map_fun' {n} f x := match n, f with
    | 2, .infOp => RelPcAssignedAlg.ext <| by
        have h : ∀ u v : Fig1Poset, fig1BoolProj (fig1InfLeft u v) =
            (fig1BoolProj u && fig1BoolProj v) := by
          intro u; cases u <;> decide
        exact h (x 0).toCarrier (x 1).toCarrier
    | 2, .impOp => RelPcAssignedAlg.ext <| by
        have h : ∀ u v : Fig1Poset, fig1BoolProj (fig1Imp u v) =
            (fig1BoolProj u ⇨ fig1BoolProj v) := by
          intro u; cases u <;> decide
        exact h (x 0).toCarrier (x 1).toCarrier
    | 0, .oneOp => rfl
  map_rel' r _ := Empty.elim r

/-- Concrete Section 7 witness: distinct meet-directoids assigned to the same relatively
pseudocomplemented poset `(Fig1Poset, fig1Imp, 1)` can induce distinct congruences (the kernel of
`fig1BoolProj` with classes `{0, b}` and `{a, c, d, 1}` is a congruence for `c ⊓ d = a`, but not
for `c ⊓ d = b`). -/
theorem exists_distinct_congruences_relPc_fig1 :
    ∃ inf₁ inf₂ : Fig1Poset → Fig1Poset → Fig1Poset,
      IsAssignedMeetDirectoid inf₁ ∧
      IsAssignedMeetDirectoid inf₂ ∧
      IsAssignedRelPseudocomplAlgebra inf₁ fig1Imp .one ∧
      IsAssignedRelPseudocomplAlgebra inf₂ fig1Imp .one ∧
      ∃ θ : relPcAlgLang.Congruence (RelPcAssignedAlg Fig1Poset inf₁ fig1Imp .one),
        ¬ ∃ φ : relPcAlgLang.Congruence (RelPcAssignedAlg Fig1Poset inf₂ fig1Imp .one),
          ∀ x y : Fig1Poset, θ ⟨x⟩ ⟨y⟩ ↔ φ ⟨x⟩ ⟨y⟩ := by
  refine ⟨fig1InfLeft, fig1InfRight, isAssignedMeetDirectoid_fig1InfLeft,
    isAssignedMeetDirectoid_fig1InfRight,
    (isRelPseudocomplementedPoset_iff_assignedAlgebra fig1Imp
      isAssignedMeetDirectoid_fig1InfLeft).mp isRelPseudocomplementedPoset_fig1Imp,
    (isRelPseudocomplementedPoset_iff_assignedAlgebra fig1Imp
      isAssignedMeetDirectoid_fig1InfRight).mp isRelPseudocomplementedPoset_fig1Imp,
    Congruence.ker fig1ToBoolRelPcHom, ?_⟩
  rintro ⟨φ, hφ⟩
  have hcd : φ ⟨.c⟩ ⟨.d⟩ := (hφ .c .d).mp ((Congruence.ker_rel _).mpr rfl)
  have hinf := φ.realize_term_equiv (Term.func RelPcAlgFunc.infOp ![.var 0, .var 1])
    (v₁ := ![⟨.c⟩, ⟨.d⟩]) (v₂ := ![⟨.c⟩, ⟨.c⟩]) fun i ↦ by
      fin_cases i; exacts [φ.refl _, φ.symm hcd]
  have hcd_eq : fig1InfRight .c .d = .b := by decide
  have hcc_eq : fig1InfRight .c .c = .c := by decide
  have hbc : φ ⟨.b⟩ ⟨.c⟩ := by
    simpa [Term.realize, RelPcAssignedAlg.funMap_infOp, hcd_eq, hcc_eq] using hinf
  have hk := (hφ .b .c).mpr hbc
  rw [Congruence.ker_rel] at hk
  exact Bool.false_ne_true (congrArg RelPcAssignedAlg.toCarrier hk)

end CongruenceNonUniqueness

/-! ### 3. Concrete Benchmarks on Canonical Mathlib Algebras, `BowtiePoset`, and Figures 1–5 -/

section ConcreteBenchmarks

/-- Every Boolean algebra `B` instantiates `StoneAssignedAlg` as a congruence-distributive
algebra `(B, ⊔, ⊓, ᶜ, ⊥)`. -/
theorem isCongruenceDistributive_stoneAssignedAlg_of_booleanAlgebra (B : Type*)
    [BooleanAlgebra B] :
    IsCongruenceDistributive stoneAlgLang (StoneAssignedAlg B (· ⊔ ·) (· ⊓ ·) (·ᶜ) ⊥) :=
  isCongruenceDistributive_stoneAssignedAlg isAssignedLambdaLattice_sup_inf

/-- Every Heyting algebra `H` instantiates `RelPcAssignedAlg` as a congruence-permutable and
`⊤`-weakly-regular algebra `(H, ⊓, ⇨, ⊤)`. -/
theorem isCongruencePermutable_and_weaklyRegular_relPcAssignedAlg_of_heytingAlgebra (H : Type*)
    [HeytingAlgebra H] :
    IsCongruencePermutable relPcAlgLang (RelPcAssignedAlg H (· ⊓ ·) (· ⇨ ·) ⊤) ∧
      IsWeaklyRegularAt relPcAlgLang (RelPcAssignedAlg H (· ⊓ ·) (· ⇨ ·) ⊤) ⟨⊤⟩ :=
  isCongruencePermutable_and_weaklyRegular_relPcAssignedAlg_top
    isRelPseudocomplementedPoset_himp isAssignedMeetDirectoid_inf

/-- Every Heyting algebra `H` instantiates `SectPcTopAssignedAlg` as an arithmetical and
`⊤`-weakly-regular algebra `(H, ⊔, ⊓, ⇨, ⊤)`. -/
theorem isArithmetical_and_weaklyRegular_sectPcTopAssignedAlg_of_heytingAlgebra (H : Type*)
    [HeytingAlgebra H] :
    IsArithmetical sectPcTopAlgLang (SectPcTopAssignedAlg H (· ⊔ ·) (· ⊓ ·) (· ⇨ ·) ⊤) ∧
      IsWeaklyRegularAt sectPcTopAlgLang (SectPcTopAssignedAlg H (· ⊔ ·) (· ⊓ ·) (· ⇨ ·) ⊤) ⟨⊤⟩ :=
  isArithmetical_and_weaklyRegular_stronglySectPcTopAssignedAlg_top
    isStronglySectPseudocomplementedPoset_of_heytingAlgebra isAssignedLambdaLattice_sup_inf

/-- Direct-product congruence decomposability specialization for any product of two Heyting
algebras `H₁ × H₂`. -/
theorem exists_congruence_prod_eq_sectPcTopAssignedAlg_heytingAlgebra (H₁ H₂ : Type*)
    [HeytingAlgebra H₁] [HeytingAlgebra H₂]
    (Θ : sectPcTopAlgLang.Congruence
      (SectPcTopAssignedAlg H₁ (· ⊔ ·) (· ⊓ ·) (· ⇨ ·) ⊤ ×
        SectPcTopAssignedAlg H₂ (· ⊔ ·) (· ⊓ ·) (· ⇨ ·) ⊤)) :
    ∃ (Θ₁ : sectPcTopAlgLang.Congruence (SectPcTopAssignedAlg H₁ (· ⊔ ·) (· ⊓ ·) (· ⇨ ·) ⊤))
      (Θ₂ : sectPcTopAlgLang.Congruence (SectPcTopAssignedAlg H₂ (· ⊔ ·) (· ⊓ ·) (· ⇨ ·) ⊤)),
      Θ₁.prod Θ₂ = Θ :=
  exists_congruence_prod_eq_sectPcTopAssignedAlg
    isAssignedLambdaLattice_sup_inf isAssignedLambdaLattice_sup_inf Θ

/-- Non-lattice benchmark on `Order.BowtiePoset`: equipping `SectPcAssignedAlg` with the
non-associative assigned $\lambda$-lattice `(BowtiePoset.supLeft, BowtiePoset.infLeft)` yields a
congruence-distributive algebra. -/
theorem isCongruenceDistributive_sectPcAssignedAlg_bowtie
    (sectImp : BowtiePoset → BowtiePoset → BowtiePoset) :
    IsCongruenceDistributive sectPcAlgLang
      (SectPcAssignedAlg BowtiePoset BowtiePoset.supLeft BowtiePoset.infLeft sectImp) :=
  isCongruenceDistributive_sectPcAssignedAlg
    (isAssignedLambdaLattice_iff.mpr
      ⟨BowtiePoset.isAssignedJoinDirectoid_supLeft,
       BowtiePoset.isAssignedMeetDirectoid_infLeft⟩)

/-- Figure 1 (`Fig1Poset`, non-lattice relatively pseudocomplemented poset): `(fig1Inf, fig1Imp, 1)`
is congruence-permutable and `⊤`-weakly-regular. -/
theorem isCongruencePermutable_and_weaklyRegular_relPc_fig1 :
    IsCongruencePermutable relPcAlgLang (RelPcAssignedAlg Fig1Poset fig1Inf fig1Imp .one) ∧
      IsWeaklyRegularAt relPcAlgLang (RelPcAssignedAlg Fig1Poset fig1Inf fig1Imp .one) ⟨.one⟩ :=
  isCongruencePermutable_and_weaklyRegular_relPcAssignedAlg_top
    isRelPseudocomplementedPoset_fig1Imp isAssignedMeetDirectoid_fig1Inf

/-- Figure 2 (`Fig2Poset`, non-lattice Stone poset): `(fig2Sup, fig2Inf, fig2Star, 0)` is
congruence-distributive. -/
theorem isCongruenceDistributive_stone_fig2 :
    IsCongruenceDistributive stoneAlgLang
      (StoneAssignedAlg Fig2Poset fig2Sup fig2Inf fig2Star .zero) :=
  isCongruenceDistributive_stoneAssignedAlg isAssignedLambdaLattice_fig2

/-- Figure 3 (`Fig3Poset`, distributive non-lattice Stone poset): `(fig3Sup, fig3Inf, fig3Star, 0)`
is congruence-distributive. -/
theorem isCongruenceDistributive_stone_fig3 :
    IsCongruenceDistributive stoneAlgLang
      (StoneAssignedAlg Fig3Poset fig3Sup fig3Inf fig3Star .zero) :=
  isCongruenceDistributive_stoneAssignedAlg isAssignedLambdaLattice_fig3

/-- Figure 5 (`Fig5Poset`, non-distributive strongly sectionally pseudocomplemented non-lattice):
`(fig5Sup, fig5Inf, fig5SectImp, 1)` is arithmetical and `⊤`-weakly-regular. -/
theorem isArithmetical_and_weaklyRegular_stronglySectPc_fig5 :
    IsArithmetical sectPcTopAlgLang
        (SectPcTopAssignedAlg Fig5Poset fig5Sup fig5Inf fig5SectImp .one) ∧
      IsWeaklyRegularAt sectPcTopAlgLang
        (SectPcTopAssignedAlg Fig5Poset fig5Sup fig5Inf fig5SectImp .one) ⟨.one⟩ :=
  isArithmetical_and_weaklyRegular_stronglySectPcTopAssignedAlg_top
    isStronglySectPseudocomplementedPoset_fig5 isAssignedLambdaLattice_fig5

/-- Nine-element non-strong bounded sectionally pseudocomplemented poset (`NonStrongSpcPoset`):
despite failing strong sectional pseudocomplementation, `(nonStrongSup, nonStrongInf,
nonStrongSectImp, p8)` is still congruence-distributive and `p8`-weakly-regular by Section 6(iv).
-/
theorem isCongruenceDistributive_and_weaklyRegular_sectPcTop_nonStrong :
    IsCongruenceDistributive sectPcTopAlgLang
        (SectPcTopAssignedAlg NonStrongSpcPoset nonStrongSup nonStrongInf nonStrongSectImp .p8) ∧
      IsWeaklyRegularAt sectPcTopAlgLang
        (SectPcTopAssignedAlg NonStrongSpcPoset nonStrongSup nonStrongInf nonStrongSectImp .p8)
        ⟨.p8⟩ :=
  isCongruenceDistributive_and_weaklyRegular_sectPcTopAssignedAlg_top
    isSectPseudocomplementedPoset_nonStrongSpcPoset isAssignedLambdaLattice_nonStrongSpcPoset

/-- Section 7 factor-congruence witness on the Boolean product `Bool × Bool`: `(Bool × Bool, ⊔, ⊓,
⇨, ⊤)` admits nontrivial factor congruences `(θ, φ)` with `θ ≠ ⊤`, `φ ≠ ⊤`, `θ ⊔ φ = ⊤`,
`θ ⊓ φ = ⊥`, and `θ.Permutes φ`. -/
theorem exists_nontrivial_factor_congruences_sectPcTop_bool_prod :
    ∃ θ φ : sectPcTopAlgLang.Congruence
        (SectPcTopAssignedAlg (Bool × Bool) (· ⊔ ·) (· ⊓ ·) (· ⇨ ·) ⊤),
      θ ≠ ⊤ ∧ φ ≠ ⊤ ∧ θ ⊔ φ = ⊤ ∧ θ ⊓ φ = ⊥ ∧ θ.Permutes φ := by
  let A₁ := SectPcTopAssignedAlg Bool (· ⊔ ·) (· ⊓ ·) (· ⇨ ·) ⊤
  let eAlg : SectPcTopAssignedAlg (Bool × Bool) (· ⊔ ·) (· ⊓ ·) (· ⇨ ·) ⊤ ≃[sectPcTopAlgLang]
      A₁ × A₁ :=
    { toFun := fun x ↦ (⟨x.toCarrier.1⟩, ⟨x.toCarrier.2⟩)
      invFun := fun p ↦ ⟨(p.1.toCarrier, p.2.toCarrier)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_fun' := fun {n} f x ↦ match n, f with
        | 2, .supOp | 2, .infOp | 2, .sectImpOp | 0, .oneOp => rfl
      map_rel' := fun r _ ↦ Empty.elim r }
  let θ := Congruence.ker ((Hom.fst sectPcTopAlgLang A₁ A₁).comp eAlg.toHom)
  let φ := Congruence.ker ((Hom.snd sectPcTopAlgLang A₁ A₁).comp eAlg.toHom)
  have hcond := Congruence.isFactorPair_iff_inf_eq_bot_and_sup_eq_top_and_permutes.mp
    (isFactorPair_ker_prod_of_equiv eAlg)
  refine ⟨θ, φ, fun hθ ↦ ?_, fun hφ ↦ ?_, hcond.2.1, hcond.1, hcond.2.2⟩
  · have htop : θ ⟨(false, false)⟩ ⟨(true, false)⟩ := by rw [hθ]; trivial
    rw [Congruence.ker_rel] at htop
    exact Bool.false_ne_true (congrArg SectPcTopAssignedAlg.toCarrier htop)
  · have htop : φ ⟨(false, false)⟩ ⟨(false, true)⟩ := by rw [hφ]; trivial
    rw [Congruence.ker_rel] at htop
    exact Bool.false_ne_true (congrArg SectPcTopAssignedAlg.toCarrier htop)

end ConcreteBenchmarks

end Papers.arxiv_2103_12582
