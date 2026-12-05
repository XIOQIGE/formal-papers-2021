module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Maliar, "A bottom-up approach to
   Hilbert's Basis Theorem", arXiv:2110.08958, https://arxiv.org/abs/2110.08958. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Polynomial.Basic
public import «Papers».arxiv_2110_08958.RingsAndIdeals

/-!
# Affine Algebraic Sets, Hilbert's Basis Theorem, and Nullstellensatz

This module formalizes Section 3 ("Algebraic varieties and the polynomial ring") of Marc Maliar's
*A bottom-up approach to Hilbert's Basis Theorem* (`arXiv:2110.08958`), covering affine varieties
and vanishing ideals in `k^n`, Hilbert's Basis Theorem for `R[X]` and `k[X_1, ..., X_n]`, the
descending chain condition and irredundant irreducible decomposition for algebraic sets,
non-Noetherianness of `k[X_1, X_2, ...]`, the correspondence between irreducible algebraic sets
and prime ideals, and Hilbert's Nullstellensatz.

## Main declarations

- `Papers.arxiv_2110_08958.affineVariety`: vanishing locus `V(S) ⊆ k^n` of a set `S` of
  polynomials in `k[X_1, ..., X_n]`.
- `Papers.arxiv_2110_08958.IsAlgebraicSet`: predicate asserting `X = V(S)` for some subset
  `S ⊆ k[X_1, ..., X_n]`.
- `Papers.arxiv_2110_08958.planeCurve`: vanishing locus in `k^2` of a two-variable polynomial.
- `Papers.arxiv_2110_08958.planeCurve_nodalCubic_infinite`: infinitude of the real nodal cubic
  `y^2 - x^2(x + 1) = 0`.
- `Papers.arxiv_2110_08958.vanishingIdeal`: ideal `I(X)` of polynomials vanishing on `X ⊆ k^n`.
- `Papers.arxiv_2110_08958.hilbert_basis_polynomial`: Hilbert's Basis Theorem (`R` Noetherian
  implies `R[X]` Noetherian).
- `Papers.arxiv_2110_08958.mvPolynomial_fin_isNoetherianRing`: `k[X_1, ..., X_n]` is Noetherian.
- `Papers.arxiv_2110_08958.isAlgebraicSet_eq_iInter_finset_hypersurfaces`: every algebraic set
  is a finite intersection of polynomial hypersurfaces.
- `Papers.arxiv_2110_08958.IsIrreducibleAlgebraicSet`: irreducibility of a nonempty algebraic
  set.
- `Papers.arxiv_2110_08958.algebraicSet_dcc`: descending chain condition for algebraic sets.
- `Papers.arxiv_2110_08958.algebraicSet_irredundant_irreducible_union`: irredundant finite
  decomposition of an algebraic set into irreducible algebraic sets.
- `Papers.arxiv_2110_08958.mvPolynomial_nat_not_isNoetherianRing`: `k[X_1, X_2, ...]` is not
  Noetherian.
- `Papers.arxiv_2110_08958.isIrreducibleAlgebraicSet_iff_vanishingIdeal_isPrime`: an algebraic
  set `X` is irreducible iff `I(X)` is prime.
- `Papers.arxiv_2110_08958.hilberts_nullstellensatz`: `I(V(J)) = √J` over an algebraically
  closed field `k`.

## Source correspondence

- Section 3.1: `planeCurve`, `planeCurve_isAlgebraicSet`,
  `nodalCubicPoly`, `planeCurve_nodalCubic_infinite`.
- Section 3.3: `affineVariety`, `IsAlgebraicSet`, `affineVariety_univ`,
  `affineVariety_zero`, `vanishingIdeal`, `affineVariety_span`, `vanishingIdeal_anti`,
  `affineVariety_anti`, `subset_affineVariety_vanishingIdeal`,
  `affineVariety_vanishingIdeal_eq_iff`, `subset_vanishingIdeal_affineVariety`,
  `affineVariety_mul_singleton`, `affineVariety_span_pair`.
- Section 3.4: `isAlgebraicSet_union`,
  `isAlgebraicSet_biUnion_finset`, `isAlgebraicSet_iInter`, `planeCurve_biUnion_finset`,
  `hilbert_basis_polynomial`, `mvPolynomial_fin_isNoetherianRing`,
  `isAlgebraicSet_eq_iInter_finset_hypersurfaces`, `IsIrreducibleAlgebraicSet`,
  `algebraicSet_dcc`, `algebraicSet_irredundant_irreducible_union`,
  `mvPolynomial_nat_not_isNoetherianRing`.
- Section 3.5: `isIrreducibleAlgebraicSet_iff_vanishingIdeal_isPrime`,
  `real_xSqAddOne_variety_empty`, `complex_xSqAddOne_variety_ncard`,
  `real_xSq_variety_eq`, `mem_radical_iff_exists_pos`, `hilberts_nullstellensatz`.

## Formalization notes

In Section 3.4, irreducibility of an algebraic set `X ⊆ k^n` is stated without explicitly
requiring `X.Nonempty`, whereas the correspondence `X` irreducible `↔ I(X)` prime fails for
`X = ∅` (since `I(∅) = ⊤` is not prime); `IsIrreducibleAlgebraicSet` includes `X.Nonempty`
following standard convention. See `README.md#formalization-notes` and `ErrataExamples.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2110_08958

section AffineVarieties

variable {k : Type*} [Field k] {n : ℕ}

/-- The affine variety `V(S) ⊆ k^n` cut out by a subset `S ⊆ k[X_1, ..., X_n]`. -/
def affineVariety (S : Set (MvPolynomial (Fin n) k)) : Set (Fin n → k) :=
  {x : Fin n → k | ∀ f ∈ S, MvPolynomial.eval x f = 0}

@[simp]
theorem mem_affineVariety_iff {S : Set (MvPolynomial (Fin n) k)} {x : Fin n → k} :
    x ∈ affineVariety S ↔ ∀ f ∈ S, MvPolynomial.eval x f = 0 :=
  Iff.rfl

/-- Bridge between `affineVariety` of an ideal and Mathlib's `MvPolynomial.zeroLocus`. -/
@[simp]
theorem affineVariety_coe_ideal (I : Ideal (MvPolynomial (Fin n) k)) :
    affineVariety (I : Set (MvPolynomial (Fin n) k)) = MvPolynomial.zeroLocus k I := by
  ext x
  simp [affineVariety, MvPolynomial.zeroLocus, MvPolynomial.aeval_def]

/-- A subset `X ⊆ k^n` is an algebraic set if `X = V(S)` for some `S ⊆ k[X_1, ..., X_n]`. -/
def IsAlgebraicSet (X : Set (Fin n → k)) : Prop :=
  ∃ S : Set (MvPolynomial (Fin n) k), affineVariety S = X

/-- A plane curve in `k^2` defined by the vanishing of a polynomial `f ∈ k[X_0, X_1]`. -/
def planeCurve (f : MvPolynomial (Fin 2) k) : Set (Fin 2 → k) :=
  affineVariety ({f} : Set (MvPolynomial (Fin 2) k))

@[simp]
theorem mem_planeCurve_iff {f : MvPolynomial (Fin 2) k} {x : Fin 2 → k} :
    x ∈ planeCurve f ↔ MvPolynomial.eval x f = 0 := by
  simp [planeCurve]

/-- Every plane curve in `k^2` is an algebraic set. -/
theorem planeCurve_isAlgebraicSet (f : MvPolynomial (Fin 2) k) :
    IsAlgebraicSet (planeCurve f) :=
  ⟨{f}, rfl⟩

/-- The real cubic polynomial `y^2 - x^2(x + 1)` defining the nodal plane cubic curve. -/
noncomputable def nodalCubicPoly : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 2 * (MvPolynomial.X 0 + 1)

/-- The real plane curve `y^2 - x^2(x + 1) = 0` contains infinitely many points. -/
theorem planeCurve_nodalCubic_infinite :
    (planeCurve nodalCubicPoly).Infinite := by
  let γ : ℝ → Fin 2 → ℝ := fun t ↦ ![t ^ 2 - 1, t * (t ^ 2 - 1)]
  have hsub : γ '' Set.Ioi (1 : ℝ) ⊆ planeCurve nodalCubicPoly := by
    rintro _ ⟨t, _, rfl⟩
    simp [nodalCubicPoly, γ]
    ring
  refine ((Set.Ioi_infinite (1 : ℝ)).image ?_).mono hsub
  intro t₁ ht₁ t₂ _ hγ
  have h0 : t₁ ^ 2 - 1 = t₂ ^ 2 - 1 := congrFun hγ 0
  have h1 : t₁ * (t₁ ^ 2 - 1) = t₂ * (t₂ ^ 2 - 1) := congrFun hγ 1
  have hpos : t₁ ^ 2 - 1 ≠ 0 := by
    have ht1' : (1 : ℝ) < t₁ := ht₁
    nlinarith
  rw [← h0] at h1
  exact mul_right_cancel₀ hpos h1

/-- `V(k[X_1, ..., X_n]) = ∅`, so `∅` is an algebraic set. -/
theorem affineVariety_univ :
    affineVariety (Set.univ : Set (MvPolynomial (Fin n) k)) = ∅ := by
  ext x
  simp only [mem_affineVariety_iff, Set.mem_univ, forall_true_left, Set.mem_empty_iff_false,
    iff_false, not_forall]
  exact ⟨1, by simp⟩

/-- `V({0}) = k^n`, so `k^n` is an algebraic set. -/
theorem affineVariety_zero :
    affineVariety ({(0 : MvPolynomial (Fin n) k)} : Set (MvPolynomial (Fin n) k)) = Set.univ := by
  ext x
  simp

/-- The empty set `∅ ⊆ k^n` is an algebraic set. -/
theorem isAlgebraicSet_empty : IsAlgebraicSet (∅ : Set (Fin n → k)) :=
  ⟨Set.univ, affineVariety_univ⟩

/-- The whole affine space `k^n` is an algebraic set. -/
theorem isAlgebraicSet_univ : IsAlgebraicSet (Set.univ : Set (Fin n → k)) :=
  ⟨{0}, affineVariety_zero⟩

/-- The vanishing ideal `I(X)` of all polynomials in `k[X_1, ..., X_n]` vanishing on `X ⊆ k^n`. -/
def vanishingIdeal (X : Set (Fin n → k)) : Ideal (MvPolynomial (Fin n) k) where
  carrier := {f : MvPolynomial (Fin n) k | ∀ x ∈ X, MvPolynomial.eval x f = 0}
  zero_mem' _ _ := by simp
  add_mem' {f g} hf hg x hx := by simp [hf x hx, hg x hx]
  smul_mem' p {f} hf x hx := by simp [smul_eq_mul, hf x hx]

@[simp]
theorem mem_vanishingIdeal_iff {X : Set (Fin n → k)} {f : MvPolynomial (Fin n) k} :
    f ∈ vanishingIdeal X ↔ ∀ x ∈ X, MvPolynomial.eval x f = 0 :=
  Iff.rfl

/-- Bridge between `vanishingIdeal` and Mathlib's `MvPolynomial.vanishingIdeal`. -/
theorem vanishingIdeal_eq_mvPolynomial_vanishingIdeal (X : Set (Fin n → k)) :
    vanishingIdeal X = MvPolynomial.vanishingIdeal k X := by
  ext f
  simp [vanishingIdeal, MvPolynomial.vanishingIdeal, MvPolynomial.aeval_def]

/-- Taking the variety of the ideal generated by `S` yields the same variety as `S`. -/
theorem affineVariety_span (S : Set (MvPolynomial (Fin n) k)) :
    affineVariety (Ideal.span S : Set (MvPolynomial (Fin n) k)) = affineVariety S := by
  ext x
  simp [MvPolynomial.zeroLocus_span, MvPolynomial.aeval_def]

/-- Inclusion-reversing property of `I`: `X ⊆ Y → I(Y) ≤ I(X)`. -/
theorem vanishingIdeal_anti {X Y : Set (Fin n → k)} (h : X ⊆ Y) :
    vanishingIdeal Y ≤ vanishingIdeal X :=
  fun _ hf x hx ↦ hf x (h hx)

/-- Inclusion-reversing property of `V`: `S ⊆ T → V(T) ⊆ V(S)`. -/
theorem affineVariety_anti {S T : Set (MvPolynomial (Fin n) k)} (h : S ⊆ T) :
    affineVariety T ⊆ affineVariety S :=
  fun _ hx f hf ↦ hx f (h hf)

/-- Every subset `X ⊆ k^n` is contained in `V(I(X))`. -/
theorem subset_affineVariety_vanishingIdeal (X : Set (Fin n → k)) :
    X ⊆ affineVariety (vanishingIdeal X : Set (MvPolynomial (Fin n) k)) :=
  fun _ hx _ hf ↦ hf _ hx

/-- `V(I(X)) = X` if and only if `X` is an algebraic set. -/
theorem affineVariety_vanishingIdeal_eq_iff (X : Set (Fin n → k)) :
    affineVariety (vanishingIdeal X : Set (MvPolynomial (Fin n) k)) = X ↔ IsAlgebraicSet X := by
  constructor
  · intro h
    exact ⟨(vanishingIdeal X : Set (MvPolynomial (Fin n) k)), h⟩
  · rintro ⟨S, rfl⟩
    refine Set.Subset.antisymm ?_ (subset_affineVariety_vanishingIdeal _)
    exact affineVariety_anti fun f hf _ hx ↦ hx f hf

/-- Every subset `S ⊆ k[X_1, ..., X_n]` is contained in `I(V(S))`. -/
theorem subset_vanishingIdeal_affineVariety (S : Set (MvPolynomial (Fin n) k)) :
    S ⊆ (vanishingIdeal (affineVariety S) : Set (MvPolynomial (Fin n) k)) :=
  fun _ hf _ hx ↦ hx _ hf

/-- `V({f₁ * f₂}) = V({f₁}) ∪ V({f₂})` over a field `k`. -/
theorem affineVariety_mul_singleton (f₁ f₂ : MvPolynomial (Fin n) k) :
    affineVariety ({f₁ * f₂} : Set (MvPolynomial (Fin n) k)) =
      affineVariety ({f₁} : Set (MvPolynomial (Fin n) k)) ∪
        affineVariety ({f₂} : Set (MvPolynomial (Fin n) k)) := by
  ext x
  simp [mul_eq_zero]

/-- `V((f₁, f₂)) = V({f₁}) ∩ V({f₂})`. -/
theorem affineVariety_span_pair (f₁ f₂ : MvPolynomial (Fin n) k) :
    affineVariety (Ideal.span ({f₁, f₂} : Set (MvPolynomial (Fin n) k)) :
        Set (MvPolynomial (Fin n) k)) =
      affineVariety ({f₁} : Set (MvPolynomial (Fin n) k)) ∩
        affineVariety ({f₂} : Set (MvPolynomial (Fin n) k)) := by
  rw [affineVariety_span]
  ext x
  simp

/-- `V({f * g | f ∈ S, g ∈ T}) = V(S) ∪ V(T)` for subsets `S, T ⊆ k[X_1, ..., X_n]`. -/
theorem affineVariety_prodSet (S T : Set (MvPolynomial (Fin n) k)) :
    affineVariety {h : MvPolynomial (Fin n) k | ∃ f ∈ S, ∃ g ∈ T, h = f * g} =
      affineVariety S ∪ affineVariety T := by
  ext x
  simp only [mem_affineVariety_iff, Set.mem_ofPred_eq, forall_exists_index, and_imp, Set.mem_union]
  constructor
  · intro h
    by_cases hxS : ∀ f ∈ S, MvPolynomial.eval x f = 0
    · exact Or.inl hxS
    · push Not at hxS
      obtain ⟨f, hfS, hfx⟩ := hxS
      right
      intro g hgT
      have hfg : MvPolynomial.eval x (f * g) = 0 := h (f * g) f hfS g hgT rfl
      rw [map_mul, mul_eq_zero] at hfg
      exact hfg.resolve_left hfx
  · rintro (hxS | hxT) _ f hfS g hgT rfl
    · simp [hxS f hfS]
    · simp [hxT g hgT]

/-- The union of two algebraic sets is an algebraic set. -/
theorem isAlgebraicSet_union {X Y : Set (Fin n → k)}
    (hX : IsAlgebraicSet X) (hY : IsAlgebraicSet Y) :
    IsAlgebraicSet (X ∪ Y) := by
  obtain ⟨S, rfl⟩ := hX
  obtain ⟨T, rfl⟩ := hY
  exact ⟨{h | ∃ f ∈ S, ∃ g ∈ T, h = f * g}, affineVariety_prodSet S T⟩

/-- The union of finitely many algebraic sets is an algebraic set. -/
theorem isAlgebraicSet_biUnion_finset {ι : Type*} (s : Finset ι)
    (X : ι → Set (Fin n → k)) (hX : ∀ i ∈ s, IsAlgebraicSet (X i)) :
    IsAlgebraicSet (⋃ i ∈ s, X i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using isAlgebraicSet_empty
  | @insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact isAlgebraicSet_union (hX a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hX i (Finset.mem_insert_of_mem hi))

/-- `V(⋃ i, S i) = ⋂ i, V(S i)` for any indexed family of polynomial sets. -/
theorem affineVariety_iUnion {ι : Type*} (S : ι → Set (MvPolynomial (Fin n) k)) :
    affineVariety (⋃ i, S i) = ⋂ i, affineVariety (S i) := by
  ext x
  simp only [mem_affineVariety_iff, Set.mem_iUnion, forall_exists_index, Set.mem_iInter]
  exact ⟨fun h i f hf ↦ h f i hf, fun h f i hf ↦ h i f hf⟩

/-- The intersection of any collection of algebraic sets is an algebraic set. -/
theorem isAlgebraicSet_iInter {ι : Type*} (X : ι → Set (Fin n → k))
    (hX : ∀ i, IsAlgebraicSet (X i)) :
    IsAlgebraicSet (⋂ i, X i) := by
  choose S hS using hX
  refine ⟨⋃ i, S i, ?_⟩
  rw [affineVariety_iUnion]
  exact Set.iInter_congr hS

/-- The union of finitely many plane curves in `k^2` is a plane curve. -/
theorem planeCurve_biUnion_finset {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin 2) k) :
    (⋃ i ∈ s, planeCurve (f i)) = planeCurve (∏ i ∈ s, f i) := by
  ext x
  simp [Finset.prod_eq_zero_iff]

end AffineVarieties

section HilbertBasis

/-- Hilbert's Basis Theorem: if `R` is a Noetherian commutative ring, then `R[X]` is Noetherian. -/
theorem hilbert_basis_polynomial {R : Type*} [CommRing R] (hR : IsNoetherianRing R) :
    IsNoetherianRing (Polynomial R) :=
  @Polynomial.isNoetherianRing R _ hR

/-- For any field `k` and `n : ℕ`, the multivariate polynomial ring `k[X_1, ..., X_n]` is
Noetherian. -/
theorem mvPolynomial_fin_isNoetherianRing (k : Type*) [Field k] (n : ℕ) :
    IsNoetherianRing (MvPolynomial (Fin n) k) :=
  inferInstance

/-- Every algebraic set `X ⊆ k^n` is the intersection of the varieties of finitely many
polynomials. -/
theorem isAlgebraicSet_eq_iInter_finset_hypersurfaces {k : Type*} [Field k] {n : ℕ}
    {X : Set (Fin n → k)} (hX : IsAlgebraicSet X) :
    ∃ s : Finset (MvPolynomial (Fin n) k),
      X = ⋂ f ∈ s, affineVariety ({f} : Set (MvPolynomial (Fin n) k)) := by
  have hNoeth : IsNoetherianRing (MvPolynomial (Fin n) k) :=
    mvPolynomial_fin_isNoetherianRing k n
  obtain ⟨s, hs⟩ := hNoeth.noetherian (vanishingIdeal X)
  refine ⟨s, ?_⟩
  have hV : affineVariety (vanishingIdeal X : Set (MvPolynomial (Fin n) k)) = X :=
    (affineVariety_vanishingIdeal_eq_iff X).mpr hX
  rw [← hV, ← hs, affineVariety_span]
  ext x
  simp

end HilbertBasis

section IrreducibleDecomposition

variable {k : Type*} [Field k] {n : ℕ}

/-- An algebraic set `X ⊆ k^n` is irreducible if it is nonempty and cannot be written as the union
of two proper algebraic subsets. -/
def IsIrreducibleAlgebraicSet (X : Set (Fin n → k)) : Prop :=
  IsAlgebraicSet X ∧ X.Nonempty ∧
    ∀ X₁ X₂ : Set (Fin n → k),
      IsAlgebraicSet X₁ → IsAlgebraicSet X₂ → X = X₁ ∪ X₂ → X = X₁ ∨ X = X₂

/-- Every descending chain of algebraic sets in `k^n` eventually stabilizes. -/
theorem algebraicSet_dcc (X : ℕ → Set (Fin n → k))
    (hX : ∀ m : ℕ, IsAlgebraicSet (X m)) (hanti : Antitone X) :
    ∃ l : ℕ, ∀ m ≥ l, X l = X m := by
  let c : ℕ →o Ideal (MvPolynomial (Fin n) k) :=
    { toFun := fun m ↦ vanishingIdeal (X m)
      monotone' := fun a b hab ↦ vanishingIdeal_anti (hanti hab) }
  have h12 : IsNoetherianRing (MvPolynomial (Fin n) k) ↔
      ∀ c : ℕ →o Ideal (MvPolynomial (Fin n) k), ∃ l : ℕ, ∀ k ≥ l, c l = c k :=
    (noetherian_tfae (MvPolynomial (Fin n) k)).out 1 2
  obtain ⟨l, hl⟩ := h12.mp (mvPolynomial_fin_isNoetherianRing k n) c
  refine ⟨l, fun m hm ↦ ?_⟩
  have hVl : affineVariety (vanishingIdeal (X l) : Set (MvPolynomial (Fin n) k)) = X l :=
    (affineVariety_vanishingIdeal_eq_iff (X l)).mpr (hX l)
  have hVm : affineVariety (vanishingIdeal (X m) : Set (MvPolynomial (Fin n) k)) = X m :=
    (affineVariety_vanishingIdeal_eq_iff (X m)).mpr (hX m)
  rw [← hVl, ← hVm]
  exact congrArg (fun I : Ideal (MvPolynomial (Fin n) k) ↦
    affineVariety (I : Set (MvPolynomial (Fin n) k))) (hl m hm)

private lemma exists_minimal_algebraicSet
    (F : Set (Set (Fin n → k))) (hF : F.Nonempty)
    (halg : ∀ Y ∈ F, IsAlgebraicSet Y) :
    ∃ M ∈ F, ∀ Y ∈ F, Y ⊆ M → Y = M := by
  by_contra hmin
  push Not at hmin
  choose f hfF hfsub hfne using hmin
  have hstep : ∀ Y ∈ F, ∃ Z ∈ F, Z ⊂ Y := fun Y hY ↦
    ⟨f Y hY, hfF Y hY, ssubset_iff_subset_ne.mpr ⟨hfsub Y hY, hfne Y hY⟩⟩
  obtain ⟨Y₀, hY₀⟩ := hF
  let seq : ℕ → F := Nat.rec ⟨Y₀, hY₀⟩ fun _ prev ↦
    let h := hstep prev.1 prev.2
    ⟨h.choose, h.choose_spec.1⟩
  have hssub : ∀ m : ℕ, (seq (m + 1)).1 ⊂ (seq m).1 := fun m ↦
    (hstep (seq m).1 (seq m).2).choose_spec.2
  have hanti : Antitone (fun m : ℕ ↦ (seq m).1) :=
    antitone_nat_of_succ_le fun m ↦ (hssub m).le
  obtain ⟨l, hl⟩ := algebraicSet_dcc (fun m ↦ (seq m).1) (fun m ↦ halg _ (seq m).2) hanti
  exact (hssub l).ne (hl (l + 1) (Nat.le_succ l)).symm

private lemma algebraicSet_finite_irreducible_union
    {X : Set (Fin n → k)} (hX : IsAlgebraicSet X) :
    ∃ S : Finset (Set (Fin n → k)),
      (∀ Y ∈ S, IsIrreducibleAlgebraicSet Y) ∧ (⋃ Y ∈ S, Y) = X := by
  classical
  let F : Set (Set (Fin n → k)) :=
    {Y : Set (Fin n → k) | IsAlgebraicSet Y ∧
      ¬ ∃ S : Finset (Set (Fin n → k)),
        (∀ Z ∈ S, IsIrreducibleAlgebraicSet Z) ∧ (⋃ Z ∈ S, Z) = Y}
  by_contra hnot
  have hF : F.Nonempty := ⟨X, hX, hnot⟩
  obtain ⟨M, ⟨hMalg, hMnot⟩, hMmin⟩ := exists_minimal_algebraicSet F hF fun _ h ↦ h.1
  rcases M.eq_empty_or_nonempty with rfl | hMne
  · exact hMnot ⟨∅, by simp, by simp⟩
  · have hMnotIrr : ¬ IsIrreducibleAlgebraicSet M := by
      intro hIrr
      refine hMnot ⟨{M}, ?_, by simp⟩
      intro Z hZ
      rw [Finset.mem_singleton] at hZ
      rwa [hZ]
    unfold IsIrreducibleAlgebraicSet at hMnotIrr
    push Not at hMnotIrr
    obtain ⟨M₁, M₂, hM₁alg, hM₂alg, hMeq, hMne₁, hMne₂⟩ := hMnotIrr hMalg hMne
    have hM₁notF : M₁ ∉ F := by
      intro hM₁F
      exact hMne₁ (hMmin M₁ hM₁F (hMeq ▸ Set.subset_union_left)).symm
    have hM₂notF : M₂ ∉ F := by
      intro hM₂F
      exact hMne₂ (hMmin M₂ hM₂F (hMeq ▸ Set.subset_union_right)).symm
    have hM₁cov : ∃ S₁ : Finset (Set (Fin n → k)),
        (∀ Z ∈ S₁, IsIrreducibleAlgebraicSet Z) ∧ (⋃ Z ∈ S₁, Z) = M₁ := by
      by_contra h1
      exact hM₁notF ⟨hM₁alg, h1⟩
    have hM₂cov : ∃ S₂ : Finset (Set (Fin n → k)),
        (∀ Z ∈ S₂, IsIrreducibleAlgebraicSet Z) ∧ (⋃ Z ∈ S₂, Z) = M₂ := by
      by_contra h2
      exact hM₂notF ⟨hM₂alg, h2⟩
    obtain ⟨S₁, hS₁irr, hS₁eq⟩ := hM₁cov
    obtain ⟨S₂, hS₂irr, hS₂eq⟩ := hM₂cov
    refine hMnot ⟨S₁ ∪ S₂, ?_, ?_⟩
    · intro Z hZ
      rcases Finset.mem_union.mp hZ with h1 | h2
      · exact hS₁irr Z h1
      · exact hS₂irr Z h2
    · rw [Finset.set_biUnion_union, hS₁eq, hS₂eq, ← hMeq]

private lemma prune_irredundant_finset :
    ∀ (m : ℕ) (S : Finset (Set (Fin n → k))) (X : Set (Fin n → k)),
      S.card ≤ m →
      (∀ Y ∈ S, IsIrreducibleAlgebraicSet Y) →
      (⋃ Y ∈ S, Y) = X →
      ∃ S' : Finset (Set (Fin n → k)),
        (∀ Y ∈ S', IsIrreducibleAlgebraicSet Y) ∧
        (∀ Y ∈ S', ∀ Z ∈ S', Y ≠ Z → ¬ Y ⊆ Z) ∧
        (⋃ Y ∈ S', Y) = X
  | 0, S, X, hcard, hIrr, hEq => by
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    subst hS0
    exact ⟨∅, by simp, by simp, hEq⟩
  | m + 1, S, X, hcard, hIrr, hEq => by
    classical
    by_cases hirred : ∀ Y ∈ S, ∀ Z ∈ S, Y ≠ Z → ¬ Y ⊆ Z
    · exact ⟨S, hIrr, hirred, hEq⟩
    · push Not at hirred
      obtain ⟨Y, hYS, Z, hZS, hYZne, hYZsub⟩ := hirred
      have hcard' : (S.erase Y).card ≤ m := by
        have hlt : (S.erase Y).card < S.card := Finset.card_erase_lt_of_mem hYS
        omega
      have hEq' : (⋃ W ∈ S.erase Y, W) = X := by
        rw [← hEq]
        refine Set.Subset.antisymm ?_ ?_
        · intro x hx
          rcases Set.mem_iUnion₂.mp hx with ⟨W, hW, hxW⟩
          exact Set.mem_iUnion₂.mpr ⟨W, Finset.mem_of_mem_erase hW, hxW⟩
        · intro x hx
          rcases Set.mem_iUnion₂.mp hx with ⟨W, hW, hxW⟩
          by_cases hWY : W = Y
          · subst hWY
            refine Set.mem_iUnion₂.mpr ⟨Z, ?_, hYZsub hxW⟩
            exact Finset.mem_erase.mpr ⟨hYZne.symm, hZS⟩
          · exact Set.mem_iUnion₂.mpr ⟨W, Finset.mem_erase.mpr ⟨hWY, hW⟩, hxW⟩
      exact prune_irredundant_finset m (S.erase Y) X hcard'
        (fun W hW ↦ hIrr W (Finset.mem_of_mem_erase hW)) hEq'

/-- Every algebraic set `X ⊆ k^n` can be written as a finite irredundant union of irreducible
algebraic sets. -/
theorem algebraicSet_irredundant_irreducible_union
    {X : Set (Fin n → k)} (hX : IsAlgebraicSet X) :
    ∃ S : Finset (Set (Fin n → k)),
      (∀ Y ∈ S, IsIrreducibleAlgebraicSet Y) ∧
      (∀ Y ∈ S, ∀ Z ∈ S, Y ≠ Z → ¬ Y ⊆ Z) ∧
      (⋃ Y ∈ S, Y) = X := by
  obtain ⟨S, hIrr, hEq⟩ := algebraicSet_finite_irreducible_union hX
  exact prune_irredundant_finset S.card S X le_rfl hIrr hEq

/-- The polynomial ring `k[X_1, X_2, ...]` in countably many variables over a field `k` is not
Noetherian. -/
theorem mvPolynomial_nat_not_isNoetherianRing :
    ¬ IsNoetherianRing (MvPolynomial ℕ k) := by
  classical
  intro hNoeth
  let gen : ℕ → Finset (MvPolynomial ℕ k) := fun m ↦
    (Finset.range (m + 1)).image (MvPolynomial.X (R := k))
  let c : ℕ →o Ideal (MvPolynomial ℕ k) :=
    { toFun := fun m ↦ Ideal.span (gen m : Set (MvPolynomial ℕ k))
      monotone' := fun a b hab ↦ by
        apply Ideal.span_mono
        intro f hf
        rw [Finset.mem_coe, Finset.mem_image] at hf ⊢
        rcases hf with ⟨i, hi, rfl⟩
        refine ⟨i, Finset.mem_range.mpr ?_, rfl⟩
        have hi' : i < a + 1 := Finset.mem_range.mp hi
        omega }
  have h12 : IsNoetherianRing (MvPolynomial ℕ k) ↔
      ∀ c : ℕ →o Ideal (MvPolynomial ℕ k), ∃ l : ℕ, ∀ k ≥ l, c l = c k :=
    (noetherian_tfae (MvPolynomial ℕ k)).out 1 2
  obtain ⟨l, hl⟩ := h12.mp hNoeth c
  have hmem : MvPolynomial.X (R := k) (l + 1) ∈ c (l + 1) := by
    apply Ideal.subset_span
    rw [Finset.mem_coe, Finset.mem_image]
    exact ⟨l + 1, Finset.mem_range.mpr (Nat.lt_succ_self (l + 1)), rfl⟩
  rw [← hl (l + 1) (Nat.le_succ l)] at hmem
  let e : ℕ → k := fun i ↦ if i = l + 1 then 1 else 0
  have hvan : ∀ f ∈ c l, MvPolynomial.eval e f = 0 := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem g hg =>
      rw [Finset.mem_coe, Finset.mem_image] at hg
      rcases hg with ⟨i, hi, rfl⟩
      have hi' : i < l + 1 := Finset.mem_range.mp hi
      simp [e, Nat.ne_of_lt hi']
    | zero => simp
    | add g₁ g₂ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
    | smul p g _ ih => simp [smul_eq_mul, ih]
  have heval : MvPolynomial.eval e (MvPolynomial.X (R := k) (l + 1)) = 0 := hvan _ hmem
  simp [e] at heval

end IrreducibleDecomposition

section CorrespondencesAndNullstellensatz

variable {k : Type*} [Field k] {n : ℕ}

/-- An algebraic set `X ⊆ k^n` is irreducible if and only if its vanishing ideal `I(X)` is
prime. -/
theorem isIrreducibleAlgebraicSet_iff_vanishingIdeal_isPrime
    {X : Set (Fin n → k)} (hX : IsAlgebraicSet X) :
    IsIrreducibleAlgebraicSet X ↔ (vanishingIdeal X).IsPrime := by
  constructor
  · rintro ⟨_, ⟨x₀, hx₀⟩, hIrr⟩
    rw [Ideal.isPrime_iff]
    refine ⟨?_, ?_⟩
    · intro htop
      have h1 : (1 : MvPolynomial (Fin n) k) ∈ vanishingIdeal X := htop ▸ Submodule.mem_top
      have h10 : (1 : k) = 0 := by simpa using h1 x₀ hx₀
      exact one_ne_zero h10
    · intro f₁ f₂ hmul
      by_contra hneither
      push Not at hneither
      rcases hneither with ⟨hf₁, hf₂⟩
      let X₁ : Set (Fin n → k) := X ∩ affineVariety ({f₁} : Set (MvPolynomial (Fin n) k))
      let X₂ : Set (Fin n → k) := X ∩ affineVariety ({f₂} : Set (MvPolynomial (Fin n) k))
      have hX₁alg : IsAlgebraicSet X₁ := by
        have hfam : (⋂ i : Fin 2, ![X, affineVariety {f₁}] i) = X₁ := by
          ext x
          simp [X₁, Fin.forall_fin_two]
        rw [← hfam]
        refine isAlgebraicSet_iInter _ fun i ↦ ?_
        fin_cases i
        · exact hX
        · exact ⟨{f₁}, rfl⟩
      have hX₂alg : IsAlgebraicSet X₂ := by
        have hfam : (⋂ i : Fin 2, ![X, affineVariety {f₂}] i) = X₂ := by
          ext x
          simp [X₂, Fin.forall_fin_two]
        rw [← hfam]
        refine isAlgebraicSet_iInter _ fun i ↦ ?_
        fin_cases i
        · exact hX
        · exact ⟨{f₂}, rfl⟩
      have hunion : X = X₁ ∪ X₂ := by
        ext x
        simp only [X₁, X₂, Set.mem_union, Set.mem_inter_iff, mem_affineVariety_iff,
          Set.mem_singleton_iff, forall_eq]
        refine ⟨fun hx ↦ ?_, fun h ↦ h.elim And.left And.left⟩
        have h0 : MvPolynomial.eval x (f₁ * f₂) = 0 := hmul x hx
        rw [map_mul, mul_eq_zero] at h0
        rcases h0 with h0₁ | h0₂
        · exact Or.inl ⟨hx, h0₁⟩
        · exact Or.inr ⟨hx, h0₂⟩
      rcases hIrr X₁ X₂ hX₁alg hX₂alg hunion with hEq₁ | hEq₂
      · refine hf₁ fun x hx ↦ ?_
        have hx' : x ∈ X₁ := hEq₁ ▸ hx
        exact hx'.2 f₁ (Set.mem_singleton f₁)
      · refine hf₂ fun x hx ↦ ?_
        have hx' : x ∈ X₂ := hEq₂ ▸ hx
        exact hx'.2 f₂ (Set.mem_singleton f₂)
  · intro hPrime
    refine ⟨hX, ?_, ?_⟩
    · by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      subst hempty
      have htop : vanishingIdeal (∅ : Set (Fin n → k)) = ⊤ := by
        ext f
        simp
      exact hPrime.ne_top htop
    · intro X₁ X₂ hX₁ hX₂ hunion
      by_contra hneither
      push Not at hneither
      rcases hneither with ⟨hne₁, hne₂⟩
      have hnotle₁ : ¬ vanishingIdeal X₁ ≤ vanishingIdeal X := by
        intro hle
        apply hne₁
        refine Set.Subset.antisymm ?_ (by rw [hunion]; exact Set.subset_union_left)
        have hV₁ := (affineVariety_vanishingIdeal_eq_iff X₁).mpr hX₁
        have hV := (affineVariety_vanishingIdeal_eq_iff X).mpr hX
        rw [← hV₁, ← hV]
        exact affineVariety_anti (SetLike.coe_subset_coe.mpr hle)
      have hnotle₂ : ¬ vanishingIdeal X₂ ≤ vanishingIdeal X := by
        intro hle
        apply hne₂
        refine Set.Subset.antisymm ?_ (by rw [hunion]; exact Set.subset_union_right)
        have hV₂ := (affineVariety_vanishingIdeal_eq_iff X₂).mpr hX₂
        have hV := (affineVariety_vanishingIdeal_eq_iff X).mpr hX
        rw [← hV₂, ← hV]
        exact affineVariety_anti (SetLike.coe_subset_coe.mpr hle)
      rw [IsConcreteLE.not_le_iff_exists] at hnotle₁ hnotle₂
      obtain ⟨f₁, hf₁X₁, hf₁X⟩ := hnotle₁
      obtain ⟨f₂, hf₂X₂, hf₂X⟩ := hnotle₂
      have hmul : f₁ * f₂ ∈ vanishingIdeal X := by
        intro x hx
        rw [hunion] at hx
        rw [map_mul]
        rcases hx with hx₁ | hx₂
        · simp [hf₁X₁ x hx₁]
        · simp [hf₂X₂ x hx₂]
      rcases hPrime.mem_or_mem hmul with h1 | h2
      · exact hf₁X h1
      · exact hf₂X h2

/-- Over `ℝ`, the ideal `(X₀^2 + 1) ⊆ ℝ[X₀]` has empty vanishing locus and `I(V(J)) ≠ J`. -/
theorem real_xSqAddOne_variety_empty :
    let f : MvPolynomial (Fin 1) ℝ := MvPolynomial.X 0 ^ 2 + 1
    let J : Ideal (MvPolynomial (Fin 1) ℝ) := Ideal.span ({f} : Set (MvPolynomial (Fin 1) ℝ))
    affineVariety (J : Set (MvPolynomial (Fin 1) ℝ)) = ∅ ∧
      vanishingIdeal (affineVariety (J : Set (MvPolynomial (Fin 1) ℝ))) ≠ J := by
  intro f J
  have hemp : affineVariety (J : Set (MvPolynomial (Fin 1) ℝ)) = ∅ := by
    rw [affineVariety_span]
    ext x
    simp only [mem_affineVariety_iff, Set.mem_singleton_iff, forall_eq, Set.mem_empty_iff_false,
      iff_false]
    have hsq : 0 ≤ (x 0) ^ 2 := sq_nonneg (x 0)
    simp only [f, map_add, map_pow, MvPolynomial.eval_X, map_one]
    linarith
  refine ⟨hemp, ?_⟩
  rw [hemp]
  intro heq
  have h1 : (1 : MvPolynomial (Fin 1) ℝ) ∈ J := by
    rw [← heq]
    intro x hx
    exact False.elim (Set.notMem_empty x hx)
  rw [Ideal.mem_span_singleton] at h1
  rcases h1 with ⟨g, hg⟩
  have heval := congrArg (MvPolynomial.eval₂ (algebraMap ℝ ℂ) (![Complex.I])) hg
  simp [f, Complex.I_sq] at heval

/-- Over `ℂ`, the variety of `(X₀^2 + 1) ⊆ ℂ[X₀]` consists of `![I]` and `![-I]`, hence has
cardinality `2`. -/
theorem complex_xSqAddOne_variety_ncard :
    let f : MvPolynomial (Fin 1) ℂ := MvPolynomial.X 0 ^ 2 + 1
    let J : Ideal (MvPolynomial (Fin 1) ℂ) := Ideal.span ({f} : Set (MvPolynomial (Fin 1) ℂ))
    affineVariety (J : Set (MvPolynomial (Fin 1) ℂ)) = {![Complex.I], ![-Complex.I]} ∧
      (affineVariety (J : Set (MvPolynomial (Fin 1) ℂ))).ncard = 2 := by
  intro f J
  have hset : affineVariety (J : Set (MvPolynomial (Fin 1) ℂ)) = {![Complex.I], ![-Complex.I]} := by
    rw [affineVariety_span]
    ext x
    simp only [mem_affineVariety_iff, Set.mem_singleton_iff, forall_eq, f, map_add, map_pow,
      MvPolynomial.eval_X, map_one, Set.mem_insert_iff]
    have hfac : x 0 ^ 2 + 1 = (x 0 - Complex.I) * (x 0 + Complex.I) := by
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hfac, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
    constructor
    · rintro (h | h)
      · left; ext i; fin_cases i; exact h
      · right; ext i; fin_cases i; exact h
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
  refine ⟨hset, ?_⟩
  rw [hset]
  refine Set.ncard_pair ?_
  intro h
  have h0 : Complex.I = -Complex.I := congrFun h 0
  have h2I : (2 : ℂ) * Complex.I = 0 := by linear_combination h0
  exact mul_ne_zero two_ne_zero Complex.I_ne_zero h2I

/-- Over `ℝ`, the ideal `(X₀^2) ⊆ ℝ[X₀]` has vanishing set `{0}` and `I(V(J)) = (X₀) ≠ J`. -/
theorem real_xSq_variety_eq :
    let f : MvPolynomial (Fin 1) ℝ := MvPolynomial.X 0 ^ 2
    let J : Ideal (MvPolynomial (Fin 1) ℝ) := Ideal.span ({f} : Set (MvPolynomial (Fin 1) ℝ))
    affineVariety (J : Set (MvPolynomial (Fin 1) ℝ)) = {0} ∧
      vanishingIdeal (affineVariety (J : Set (MvPolynomial (Fin 1) ℝ))) =
        Ideal.span ({MvPolynomial.X 0} : Set (MvPolynomial (Fin 1) ℝ)) ∧
      vanishingIdeal (affineVariety (J : Set (MvPolynomial (Fin 1) ℝ))) ≠ J := by
  intro f J
  have hV : affineVariety (J : Set (MvPolynomial (Fin 1) ℝ)) = {0} := by
    rw [affineVariety_span]
    ext x
    simp only [mem_affineVariety_iff, Set.mem_singleton_iff, forall_eq, f, map_pow,
      MvPolynomial.eval_X, sq_eq_zero_iff]
    exact ⟨fun h ↦ funext fun i ↦ by fin_cases i; exact h, fun h ↦ congrFun h 0⟩
  have hI : vanishingIdeal ({(0 : Fin 1 → ℝ)}) =
      Ideal.span ({MvPolynomial.X 0} : Set (MvPolynomial (Fin 1) ℝ)) := by
    ext p
    simp only [mem_vanishingIdeal_iff, Set.mem_singleton_iff, forall_eq, Ideal.mem_span_singleton]
    constructor
    · intro hp
      have hcoeff0 : p.coeff 0 = 0 := by
        rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq] at hp
        exact hp
      rw [p.as_sum]
      refine Finset.dvd_sum fun d _ ↦ ?_
      by_cases hd0 : d 0 = 0
      · have hd_eq : d = 0 := Finsupp.ext fun i ↦ by fin_cases i; exact hd0
        subst hd_eq
        simp [hcoeff0]
      · have hd1 : 1 ≤ d 0 := Nat.one_le_iff_ne_zero.mpr hd0
        have hdecomp : Finsupp.single (0 : Fin 1) 1 + (d - Finsupp.single 0 1) = d := by
          refine Finsupp.ext fun i ↦ ?_
          fin_cases i
          simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
          change (Finsupp.single (0 : Fin 1) 1) 0 + (d 0 - (Finsupp.single (0 : Fin 1) 1) 0) = d 0
          rw [Finsupp.single_eq_same]
          omega
        refine ⟨MvPolynomial.monomial (d - Finsupp.single 0 1) (p.coeff d), ?_⟩
        have hX1 : MvPolynomial.X (R := ℝ) (0 : Fin 1) =
            MvPolynomial.monomial (Finsupp.single 0 1) 1 := by
          simpa using MvPolynomial.X_pow_eq_monomial (R := ℝ) (n := (0 : Fin 1)) (e := 1)
        rw [hX1, MvPolynomial.monomial_mul_monomial, one_mul, hdecomp]
    · rintro ⟨q, rfl⟩
      simp
  refine ⟨hV, ?_, ?_⟩
  · rw [hV]
    exact hI
  · rw [hV, hI]
    intro heq
    have hXmem : MvPolynomial.X 0 ∈ J := by
      rw [← heq]
      exact Ideal.subset_span (Set.mem_singleton _)
    rw [Ideal.mem_span_singleton] at hXmem
    rcases hXmem with ⟨q, hq⟩
    rw [mul_comm] at hq
    have hc := congrArg (fun p : MvPolynomial (Fin 1) ℝ ↦ p.coeff (Finsupp.single (0 : Fin 1) 1)) hq
    rw [MvPolynomial.coeff_X] at hc
    simp only [f, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul_monomial'] at hc
    have hnotle : ¬ Finsupp.single (0 : Fin 1) 2 ≤ Finsupp.single (0 : Fin 1) 1 := by
      intro hle
      have h21 := hle 0
      simp at h21
    simp [hnotle] at hc

/-- For any ideal `J` of a commutative ring `R`, `f ∈ √J` if and only if `f^n ∈ J` for some
positive natural number `n > 0`. -/
theorem mem_radical_iff_exists_pos {R : Type*} [CommRing R] (J : Ideal R) (f : R) :
    f ∈ J.radical ↔ ∃ n : ℕ, 0 < n ∧ f ^ n ∈ J := by
  rw [Ideal.mem_radical_iff]
  constructor
  · rintro ⟨n, hn⟩
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · refine ⟨1, Nat.one_pos, ?_⟩
      rw [pow_zero] at hn
      exact (Ideal.eq_top_iff_one J).mpr hn ▸ Submodule.mem_top
    · exact ⟨n, hpos, hn⟩
  · rintro ⟨n, _, hn⟩
    exact ⟨n, hn⟩

/-- Hilbert's Nullstellensatz: over an algebraically closed field `k`, `I(V(J)) = √J` for every
ideal `J ⊆ k[X_1, ..., X_n]`. -/
theorem hilberts_nullstellensatz [IsAlgClosed k]
    (J : Ideal (MvPolynomial (Fin n) k)) :
    vanishingIdeal (affineVariety (J : Set (MvPolynomial (Fin n) k))) = J.radical := by
  rw [affineVariety_coe_ideal, vanishingIdeal_eq_mvPolynomial_vanishingIdeal,
    MvPolynomial.vanishingIdeal_zeroLocus_eq_radical]

end CorrespondencesAndNullstellensatz

end Papers.arxiv_2110_08958
