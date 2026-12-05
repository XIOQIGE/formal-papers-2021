module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dali Zangurashvili, "Ideals in BIT speciale
   varieties", arXiv:2103.01561, https://arxiv.org/abs/2103.01561. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_01561.Characterizations
public import Mathlib.ModelTheory.LanguageMap
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.Sigma

/-!
# Ideal-Determining Term Sets and Variety Extensions in BIT Speciale Varieties

Complete formalization of the second half of Section 2 (lines 338–428) of Dali Zangurashvili,
*Ideals in BIT speciale varieties* (`arXiv:2103.01561`), under standard Lean axioms:

- **Theorem 2.6**: `idealTermSetI`–`idealTermSetIV` determine `0`-ideals in any BIT speciale
  variety `V`, and `semiAbelianTermSetI`–`semiAbelianTermSetIV` determine `0`-ideals in any
  pointed BIT speciale (semi-abelian) variety `V`.
- **Finite-signature observation**: when `Σ k, L.Functions k` is finite, all eight ideal-term
  sets are finite (`finite_idealTermSetI`–`IV`, `finite_semiAbelianTermSetI`–`IV`).
- **Variety extensions and Corollaries 2.7–2.10**: language-homomorphism transport
  `IsVarietyExtension`, inheritance of Ursini terms, Corollary 2.7 (`isZeroIdeal_extension_tfae`),
  Corollary 2.8 (`isZeroIdeal_extension_iff_of_surjective`, `isZeroIdeal_of_equations_subset_iff`),
  the sharpness counterexample (`exists_variety_extension_not_bitSpeciale_counterexample`) showing
  BIT speciale cannot be omitted on `⟨∅⟩ ⊆ groupVariety`, Corollary 2.9(a, b)
  (`determinesIdeals_extension_multiTheta`, `determinesIdeals_extension_singleTheta`), and
  Corollary 2.10 (`determinesIdeals_of_equations_subset`).

## Main declarations

- `Papers.«arxiv-2103.01561».determinesIdeals_idealTermSetI`–`IV`,
  `Papers.«arxiv-2103.01561».determinesIdeals_semiAbelianTermSetI`–`IV`.
- `Papers.«arxiv-2103.01561».finite_idealTermSetI`–`IV`,
  `Papers.«arxiv-2103.01561».finite_semiAbelianTermSetI`–`IV`.
- `Papers.«arxiv-2103.01561».mapFinEquation`, `Papers.«arxiv-2103.01561».mapSplitTerm`,
  `Papers.«arxiv-2103.01561».mapUrsiniTerms`, `Papers.«arxiv-2103.01561».IsVarietyExtension`.
- `Papers.«arxiv-2103.01561».isZeroIdeal_extension_tfae`,
  `Papers.«arxiv-2103.01561».isZeroIdeal_of_equations_subset_iff`,
  `Papers.«arxiv-2103.01561».exists_variety_extension_not_bitSpeciale_counterexample`.
- `Papers.«arxiv-2103.01561».determinesIdeals_extension_multiTheta`,
  `Papers.«arxiv-2103.01561».determinesIdeals_extension_singleTheta`,
  `Papers.«arxiv-2103.01561».determinesIdeals_of_equations_subset`.

## Source correspondence

- `main.tex` (`arXiv:2103.01561`), Section 2:
  - Theorem 2.6 (lines 338–393): `determinesIdeals_idealTermSetI`–`IV`,
    `determinesIdeals_semiAbelianTermSetI`–`IV`.
  - Finite-signature observation (line 395): `finite_idealTermSetI`–`IV`,
    `finite_semiAbelianTermSetI`–`IV`.
  - Variety extension setup and Corollary 2.7 (lines 398–408): `IsVarietyExtension`,
    `IsVarietyExtension.satisfiesUrsiniTerms`, `isZeroIdeal_extension_tfae`.
  - Corollary 2.8 and counterexample remark (lines 410–415):
    `isZeroIdeal_extension_iff_of_surjective`, `isZeroIdeal_of_equations_subset_iff`,
    `isZeroIdeal_reduct_of_extension`,
    `exists_variety_extension_not_bitSpeciale_counterexample`.
  - Corollaries 2.9 and 2.10 (lines 416–428): `determinesIdeals_extension_multiTheta`,
    `determinesIdeals_extension_singleTheta`, `determinesIdeals_of_equations_subset`.
-/

public section

universe u v v' w

namespace Papers.arxiv_2103_01561

open FirstOrder FirstOrder.Language

/-! ### 1. Theorem 2.6: Ideal-Determining Term Sets and Semi-Abelian Replacements -/

section Theorem26
variable {L : Language.{u, v}} {V : L.Variety} {ut : L.UrsiniTerms}

/-- **Theorem 2.6 (i)**: `idealTermSetI ut` determines `0`-ideals in `V`. -/
theorem determinesIdeals_idealTermSetI (hut : SatisfiesUrsiniTerms V ut) :
    Variety.DeterminesIdeals.{u, v, w} V ut.zero (idealTermSetI ut) := by
  rw [Variety.determinesIdeals_iff]
  refine ⟨fun _ ht ↦ isIdealTerm_of_mem_idealTermSetI hut ht, fun A _ hA H hne ↦ ?_⟩
  have heq : V.IsZeroIdeal ut.zero H ↔ Thm25CondII ut H :=
    (isZeroIdeal_tfae hut hA hne).out 1 2
  exact (forall_mem_idealTermSetI_closedSet_iff ut H).trans heq.symm

/-- **Theorem 2.6 (ii)**: `idealTermSetII ut` determines `0`-ideals in `V`. -/
theorem determinesIdeals_idealTermSetII (hut : SatisfiesUrsiniTerms V ut) :
    Variety.DeterminesIdeals.{u, v, w} V ut.zero (idealTermSetII ut) := by
  rw [Variety.determinesIdeals_iff]
  refine ⟨fun _ ht ↦ isIdealTerm_of_mem_idealTermSetII hut ht, fun A _ hA H hne ↦ ?_⟩
  have heq : V.IsZeroIdeal ut.zero H ↔ Thm25CondIII ut H :=
    (isZeroIdeal_tfae hut hA hne).out 1 3
  exact (forall_mem_idealTermSetII_closedSet_iff ut H).trans heq.symm

/-- **Theorem 2.6 (iii)**: `idealTermSetIII ut` determines `0`-ideals in `V`. -/
theorem determinesIdeals_idealTermSetIII (hut : SatisfiesUrsiniTerms V ut) :
    Variety.DeterminesIdeals.{u, v, w} V ut.zero (idealTermSetIII ut) := by
  rw [Variety.determinesIdeals_iff]
  refine ⟨fun _ ht ↦ isIdealTerm_of_mem_idealTermSetIII hut ht, fun A _ hA H hne ↦ ?_⟩
  have heq : V.IsZeroIdeal ut.zero H ↔ Thm25CondIV ut H :=
    (isZeroIdeal_tfae hut hA hne).out 1 4
  exact (forall_mem_idealTermSetIII_closedSet_iff ut H).trans heq.symm

/-- **Theorem 2.6 (iv)**: `idealTermSetIV ut` determines `0`-ideals in `V`. -/
theorem determinesIdeals_idealTermSetIV (hut : SatisfiesUrsiniTerms V ut) :
    Variety.DeterminesIdeals.{u, v, w} V ut.zero (idealTermSetIV ut) := by
  rw [Variety.determinesIdeals_iff]
  refine ⟨fun _ ht ↦ isIdealTerm_of_mem_idealTermSetIV hut ht, fun A _ hA H hne ↦ ?_⟩
  have heq : V.IsZeroIdeal ut.zero H ↔ Thm25CondV ut H :=
    (isZeroIdeal_tfae hut hA hne).out 1 5
  exact (forall_mem_idealTermSetIV_closedSet_iff ut H).trans heq.symm

/-- Unconditional ideal characterization via `semiAbelianTermSetI` (no `H.Nonempty` needed). -/
theorem isZeroIdeal_iff_forall_mem_semiAbelianTermSetI {M : Type w} [L.Structure M]
    (hut : SatisfiesUrsiniTerms V ut) (hc : V.IsPointed ut.zero) (hM : V.Models M) (H : Set M) :
    V.IsZeroIdeal ut.zero H ↔ ∀ t ∈ semiAbelianTermSetI ut, t.ClosedSet H := by
  have heq : V.IsZeroIdeal ut.zero H ↔ Thm25SemiAbelianCondII ut H :=
    (isZeroIdeal_semiAbelian_tfae hut hc hM H).out 1 2
  exact heq.trans (forall_mem_semiAbelianTermSetI_closedSet_iff ut H).symm

/-- Unconditional ideal characterization via `semiAbelianTermSetII` (no `H.Nonempty` needed). -/
theorem isZeroIdeal_iff_forall_mem_semiAbelianTermSetII {M : Type w} [L.Structure M]
    (hut : SatisfiesUrsiniTerms V ut) (hc : V.IsPointed ut.zero) (hM : V.Models M) (H : Set M) :
    V.IsZeroIdeal ut.zero H ↔ ∀ t ∈ semiAbelianTermSetII ut, t.ClosedSet H := by
  have heq : V.IsZeroIdeal ut.zero H ↔ Thm25SemiAbelianCondIII ut H :=
    (isZeroIdeal_semiAbelian_tfae hut hc hM H).out 1 3
  exact heq.trans (forall_mem_semiAbelianTermSetII_closedSet_iff ut H).symm

/-- Unconditional ideal characterization via `semiAbelianTermSetIII` (no `H.Nonempty` needed). -/
theorem isZeroIdeal_iff_forall_mem_semiAbelianTermSetIII {M : Type w} [L.Structure M]
    (hut : SatisfiesUrsiniTerms V ut) (hc : V.IsPointed ut.zero) (hM : V.Models M) (H : Set M) :
    V.IsZeroIdeal ut.zero H ↔ ∀ t ∈ semiAbelianTermSetIII ut, t.ClosedSet H := by
  have heq : V.IsZeroIdeal ut.zero H ↔ Thm25SemiAbelianCondIV ut H :=
    (isZeroIdeal_semiAbelian_tfae hut hc hM H).out 1 4
  exact heq.trans (forall_mem_semiAbelianTermSetIII_closedSet_iff ut H).symm

/-- Unconditional ideal characterization via `semiAbelianTermSetIV` (no `H.Nonempty` needed). -/
theorem isZeroIdeal_iff_forall_mem_semiAbelianTermSetIV {M : Type w} [L.Structure M]
    (hut : SatisfiesUrsiniTerms V ut) (hc : V.IsPointed ut.zero) (hM : V.Models M) (H : Set M) :
    V.IsZeroIdeal ut.zero H ↔ ∀ t ∈ semiAbelianTermSetIV ut, t.ClosedSet H := by
  have heq : V.IsZeroIdeal ut.zero H ↔ Thm25SemiAbelianCondV ut H :=
    (isZeroIdeal_semiAbelian_tfae hut hc hM H).out 1 5
  exact heq.trans (forall_mem_semiAbelianTermSetIV_closedSet_iff ut H).symm

/-- **Theorem 2.6 (semi-abelian i)**: `semiAbelianTermSetI ut` determines `0`-ideals in `V`. -/
theorem determinesIdeals_semiAbelianTermSetI (hut : SatisfiesUrsiniTerms V ut)
    (hc : V.IsPointed ut.zero) :
    Variety.DeterminesIdeals.{u, v, w} V ut.zero (semiAbelianTermSetI ut) :=
  (Variety.determinesIdeals_iff _ _ _).mpr
    ⟨fun _ ht ↦ isIdealTerm_of_mem_semiAbelianTermSetI hut hc ht,
      fun _ _ hA H _ ↦ (isZeroIdeal_iff_forall_mem_semiAbelianTermSetI hut hc hA H).symm⟩

/-- **Theorem 2.6 (semi-abelian ii)**: `semiAbelianTermSetII ut` determines `0`-ideals in `V`. -/
theorem determinesIdeals_semiAbelianTermSetII (hut : SatisfiesUrsiniTerms V ut)
    (hc : V.IsPointed ut.zero) :
    Variety.DeterminesIdeals.{u, v, w} V ut.zero (semiAbelianTermSetII ut) :=
  (Variety.determinesIdeals_iff _ _ _).mpr
    ⟨fun _ ht ↦ isIdealTerm_of_mem_semiAbelianTermSetII hut hc ht,
      fun _ _ hA H _ ↦ (isZeroIdeal_iff_forall_mem_semiAbelianTermSetII hut hc hA H).symm⟩

/-- **Theorem 2.6 (semi-abelian iii)**: `semiAbelianTermSetIII ut` determines `0`-ideals in `V`. -/
theorem determinesIdeals_semiAbelianTermSetIII (hut : SatisfiesUrsiniTerms V ut)
    (hc : V.IsPointed ut.zero) :
    Variety.DeterminesIdeals.{u, v, w} V ut.zero (semiAbelianTermSetIII ut) :=
  (Variety.determinesIdeals_iff _ _ _).mpr
    ⟨fun _ ht ↦ isIdealTerm_of_mem_semiAbelianTermSetIII hut hc ht,
      fun _ _ hA H _ ↦ (isZeroIdeal_iff_forall_mem_semiAbelianTermSetIII hut hc hA H).symm⟩

/-- **Theorem 2.6 (semi-abelian iv)**: `semiAbelianTermSetIV ut` determines `0`-ideals in `V`. -/
theorem determinesIdeals_semiAbelianTermSetIV (hut : SatisfiesUrsiniTerms V ut)
    (hc : V.IsPointed ut.zero) :
    Variety.DeterminesIdeals.{u, v, w} V ut.zero (semiAbelianTermSetIV ut) :=
  (Variety.determinesIdeals_iff _ _ _).mpr
    ⟨fun _ ht ↦ isIdealTerm_of_mem_semiAbelianTermSetIV hut hc ht,
      fun _ _ hA H _ ↦ (isZeroIdeal_iff_forall_mem_semiAbelianTermSetIV hut hc hA H).symm⟩

end Theorem26

/-! ### 2. Finite-Signature Observation (Line 395) -/

section FiniteSignature
variable {L : Language.{u, v}} [Finite (Σ k : ℕ, L.Functions k)]

private theorem finite_multiThetaFunSet (ut : L.UrsiniTerms) :
    {t : L.SplitTerm | ∃ (k : ℕ) (f : L.Functions k) (i : Fin ut.arity),
      t = alphaFunMultiThetaSplitTerm ut f i}.Finite := by
  refine (Set.finite_range
    (fun p : (Σ k : ℕ, L.Functions k) × Fin ut.arity ↦
      alphaFunMultiThetaSplitTerm ut p.1.2 p.2)).subset ?_
  rintro _ ⟨k, f, i, rfl⟩
  exact ⟨⟨⟨k, f⟩, i⟩, rfl⟩

private theorem finite_singleThetaFunSet (ut : L.UrsiniTerms) :
    {t : L.SplitTerm | ∃ (k : ℕ) (f : L.Functions k) (i : Fin ut.arity) (j : Fin k),
      t = alphaFunSingleThetaSplitTerm ut f i j}.Finite := by
  let Idx := Σ p : Σ k : ℕ, L.Functions k, Fin ut.arity × Fin p.1
  have _ : Finite Idx := Finite.instSigma
  refine (Set.finite_range (fun q : Idx ↦
    alphaFunSingleThetaSplitTerm ut q.1.2 q.2.1 q.2.2)).subset ?_
  rintro _ ⟨k, f, i, j, rfl⟩
  exact ⟨⟨⟨k, f⟩, (i, j)⟩, rfl⟩

/-- `subalgebraSplitTerms L` is finite when `Σ k, L.Functions k` is finite. -/
theorem finite_subalgebraSplitTerms : (subalgebraSplitTerms L).Finite := by
  refine (Set.finite_range
    (fun p : Σ k : ℕ, L.Functions k ↦ funIdealSplitTerm p.2)).subset ?_
  intro t ht
  rcases mem_subalgebraSplitTerms_iff.mp ht with ⟨k, f, rfl⟩
  exact ⟨⟨k, f⟩, rfl⟩

/-- `idealTermSetI ut` is finite when `Σ k, L.Functions k` is finite. -/
theorem finite_idealTermSetI (ut : L.UrsiniTerms) : (idealTermSetI ut).Finite := by
  rw [idealTermSetI_def]
  exact (((Set.finite_singleton _).union (Set.finite_range _)).union
    (finite_multiThetaFunSet ut)).union (Set.finite_range _)

/-- `idealTermSetII ut` is finite when `Σ k, L.Functions k` is finite. -/
theorem finite_idealTermSetII (ut : L.UrsiniTerms) : (idealTermSetII ut).Finite := by
  rw [idealTermSetII_def]
  have hαα : {t : L.SplitTerm | ∃ j i : Fin ut.arity,
      t = alphaAlphaMultiThetaSplitTerm ut j i}.Finite := by
    refine (Set.finite_range
      (fun p : Fin ut.arity × Fin ut.arity ↦ alphaAlphaMultiThetaSplitTerm ut p.1 p.2)).subset ?_
    rintro _ ⟨j, i, rfl⟩; exact ⟨(j, i), rfl⟩
  exact (((((Set.finite_singleton _).union (Set.finite_singleton _)).union
    (Set.finite_range _)).union (finite_multiThetaFunSet ut)).union
    (Set.finite_range _)).union hαα

/-- `idealTermSetIII ut` is finite when `Σ k, L.Functions k` is finite. -/
theorem finite_idealTermSetIII (ut : L.UrsiniTerms) : (idealTermSetIII ut).Finite := by
  rw [idealTermSetIII_def]
  exact (((Set.finite_singleton _).union (Set.finite_range _)).union
    (finite_multiThetaFunSet ut)).union (Set.finite_range _)

/-- `idealTermSetIV ut` is finite when `Σ k, L.Functions k` is finite. -/
theorem finite_idealTermSetIV (ut : L.UrsiniTerms) : (idealTermSetIV ut).Finite := by
  rw [idealTermSetIV_def]
  exact (((Set.finite_singleton _).union (Set.finite_range _)).union
    (Set.finite_range _)).union (finite_singleThetaFunSet ut)

/-- `semiAbelianTermSetI ut` is finite when `Σ k, L.Functions k` is finite. -/
theorem finite_semiAbelianTermSetI (ut : L.UrsiniTerms) : (semiAbelianTermSetI ut).Finite := by
  rw [semiAbelianTermSetI_def]
  exact (finite_subalgebraSplitTerms.union (finite_multiThetaFunSet ut)).union
    (Set.finite_range _)

/-- `semiAbelianTermSetII ut` is finite when `Σ k, L.Functions k` is finite. -/
theorem finite_semiAbelianTermSetII (ut : L.UrsiniTerms) : (semiAbelianTermSetII ut).Finite := by
  rw [semiAbelianTermSetII_def]
  have hαα : {t : L.SplitTerm | ∃ j i : Fin ut.arity,
      t = alphaAlphaMultiThetaSplitTerm ut j i}.Finite := by
    refine (Set.finite_range
      (fun p : Fin ut.arity × Fin ut.arity ↦ alphaAlphaMultiThetaSplitTerm ut p.1 p.2)).subset ?_
    rintro _ ⟨j, i, rfl⟩; exact ⟨(j, i), rfl⟩
  exact ((finite_subalgebraSplitTerms.union (finite_multiThetaFunSet ut)).union
    (Set.finite_range _)).union hαα

/-- `semiAbelianTermSetIII ut` is finite when `Σ k, L.Functions k` is finite. -/
theorem finite_semiAbelianTermSetIII (ut : L.UrsiniTerms) : (semiAbelianTermSetIII ut).Finite := by
  rw [semiAbelianTermSetIII_def]
  exact (finite_subalgebraSplitTerms.union (finite_multiThetaFunSet ut)).union
    (Set.finite_range _)

/-- `semiAbelianTermSetIV ut` is finite when `Σ k, L.Functions k` is finite. -/
theorem finite_semiAbelianTermSetIV (ut : L.UrsiniTerms) : (semiAbelianTermSetIV ut).Finite := by
  rw [semiAbelianTermSetIV_def]
  exact (finite_subalgebraSplitTerms.union (Set.finite_range _)).union
    (finite_singleThetaFunSet ut)

end FiniteSignature

/-! ### 3. Variety Extensions and Corollaries 2.7–2.10 -/

section VarietyExtensions
variable {L : Language.{u, v}} {L' : Language.{u, v'}}

private theorem funMap_reduct (φ : L →ᴸ L') {M : Type w} [L'.Structure M] {k : ℕ}
    (f : L.Functions k) (xs : Fin k → M) :
    @Structure.funMap L M (φ.reduct M) k f xs = Structure.funMap (φ.onFunction f) xs := rfl

private theorem realize_reduct (φ : L →ᴸ L') {M : Type w} [L'.Structure M] {α : Type*}
    (t : L.Term α) (v : α → M) :
    @Term.realize L M (φ.reduct M) α v t = (φ.onTerm t).realize v := by
  induction t with
  | var _ => rfl
  | func f ts ih =>
      simp only [LHom.onTerm, Term.realize_func, ← ih]
      rfl

/-- Push a finitary equation forward along a language homomorphism `φ : L →ᴸ L'`. -/
@[expose] def mapFinEquation (φ : L →ᴸ L') (e : L.FinEquation) : L'.FinEquation :=
  ⟨e.1, φ.onTerm e.2.1, φ.onTerm e.2.2⟩
theorem mapFinEquation_def (φ : L →ᴸ L') (e : L.FinEquation) :
    mapFinEquation φ e = ⟨e.1, φ.onTerm e.2.1, φ.onTerm e.2.2⟩ := rfl
@[simp, grind =] theorem mapFinEquation_id (e : L.FinEquation) :
    mapFinEquation (LHom.id L) e = e := by
  rcases e with ⟨n, t₁, t₂⟩
  simp [mapFinEquation]

/-- Push a `SplitTerm` forward along a language homomorphism `φ : L →ᴸ L'`. -/
@[expose] def mapSplitTerm (φ : L →ᴸ L') (t : L.SplitTerm) : L'.SplitTerm :=
  ⟨t.paramArity, t.idealArity, φ.onTerm t.term⟩
theorem mapSplitTerm_def (φ : L →ᴸ L') (t : L.SplitTerm) :
    mapSplitTerm φ t = ⟨t.paramArity, t.idealArity, φ.onTerm t.term⟩ := rfl
@[simp, grind =] theorem mapSplitTerm_paramArity (φ : L →ᴸ L') (t : L.SplitTerm) :
    (mapSplitTerm φ t).paramArity = t.paramArity := rfl
@[simp, grind =] theorem mapSplitTerm_idealArity (φ : L →ᴸ L') (t : L.SplitTerm) :
    (mapSplitTerm φ t).idealArity = t.idealArity := rfl
@[simp, grind =] theorem mapSplitTerm_id (t : L.SplitTerm) :
    mapSplitTerm (LHom.id L) t = t := by
  rcases t with ⟨m, n, term⟩
  simp [mapSplitTerm]

/-- Push syntactic `UrsiniTerms` forward along a language homomorphism `φ : L →ᴸ L'`. -/
@[expose] def mapUrsiniTerms (φ : L →ᴸ L') (ut : L.UrsiniTerms) : L'.UrsiniTerms :=
  ⟨ut.arity, φ.onTerm ut.zero, fun i ↦ φ.onTerm (ut.alpha i), φ.onTerm ut.theta⟩
theorem mapUrsiniTerms_def (φ : L →ᴸ L') (ut : L.UrsiniTerms) :
    mapUrsiniTerms φ ut =
      ⟨ut.arity, φ.onTerm ut.zero, fun i ↦ φ.onTerm (ut.alpha i), φ.onTerm ut.theta⟩ := rfl
@[simp, grind =] theorem mapUrsiniTerms_arity (φ : L →ᴸ L') (ut : L.UrsiniTerms) :
    (mapUrsiniTerms φ ut).arity = ut.arity := rfl
@[simp, grind =] theorem mapUrsiniTerms_zero (φ : L →ᴸ L') (ut : L.UrsiniTerms) :
    (mapUrsiniTerms φ ut).zero = φ.onTerm ut.zero := rfl

private theorem closedEval_onTerm (φ : L →ᴸ L') {M : Type w} [L'.Structure M] (c : L.Term Empty) :
    closedEval (φ.onTerm c) M = @closedEval L c M (φ.reduct M) := by
  rw [closedEval_def, closedEval_def, realize_reduct]

theorem eval_mapSplitTerm (φ : L →ᴸ L') {M : Type w} [L'.Structure M] (t : L.SplitTerm)
    (x : Fin t.paramArity → M) (y : Fin t.idealArity → M) :
    (mapSplitTerm φ t).eval x y = @SplitTerm.eval L M (φ.reduct M) t x y := by
  rw [SplitTerm.eval_def (mapSplitTerm φ t) x y,
    @SplitTerm.eval_def L M (φ.reduct M) t x y, realize_reduct]
  rfl

@[simp, grind =] theorem closedSet_mapSplitTerm_iff (φ : L →ᴸ L') {M : Type w} [L'.Structure M]
    (t : L.SplitTerm) (H : Set M) :
    (mapSplitTerm φ t).ClosedSet H ↔ @SplitTerm.ClosedSet L M (φ.reduct M) t H := by
  rw [SplitTerm.closedSet_iff, @SplitTerm.closedSet_iff L M (φ.reduct M)]
  simp only [mapSplitTerm_paramArity, mapSplitTerm_idealArity, eval_mapSplitTerm]

theorem evalZero_mapUrsiniTerms (φ : L →ᴸ L') {M : Type w} [L'.Structure M] (ut : L.UrsiniTerms) :
    (mapUrsiniTerms φ ut).evalZero M = @UrsiniTerms.evalZero L ut M (φ.reduct M) :=
  closedEval_onTerm φ ut.zero

theorem evalAlpha_mapUrsiniTerms (φ : L →ᴸ L') {M : Type w} [L'.Structure M] (ut : L.UrsiniTerms)
    (i : Fin ut.arity) (x y : M) :
    (mapUrsiniTerms φ ut).evalAlpha i x y = @UrsiniTerms.evalAlpha L M (φ.reduct M) ut i x y :=
  (realize_reduct φ (ut.alpha i) ![x, y]).symm

theorem evalTheta_mapUrsiniTerms (φ : L →ᴸ L') {M : Type w} [L'.Structure M] (ut : L.UrsiniTerms)
    (h : Fin ut.arity → M) (y : M) :
    (mapUrsiniTerms φ ut).evalTheta h y = @UrsiniTerms.evalTheta L M (φ.reduct M) ut h y :=
  (realize_reduct φ ut.theta (Fin.snoc h y)).symm

theorem thetaSet_mapUrsiniTerms (φ : L →ᴸ L') {M : Type w} [L'.Structure M] (ut : L.UrsiniTerms)
    (H : Set M) (b : M) :
    (mapUrsiniTerms φ ut).thetaSet H b = @UrsiniTerms.thetaSet L M (φ.reduct M) ut H b := by
  ext a
  rw [UrsiniTerms.mem_thetaSet_iff, @UrsiniTerms.mem_thetaSet_iff L M (φ.reduct M)]
  refine ⟨fun ⟨h, hh, heq⟩ ↦ ⟨h, hh, (evalTheta_mapUrsiniTerms φ ut h b).symm.trans heq⟩,
    fun ⟨h, hh, heq⟩ ↦ ⟨h, hh, (evalTheta_mapUrsiniTerms φ ut h b).trans heq⟩⟩

private theorem reduct_id {M : Type w} [str : L.Structure M] :
    (LHom.id L).reduct M = str := by
  cases str; rfl

theorem holdsIn_mapUrsiniTerms_iff (φ : L →ᴸ L') {M : Type w} [L'.Structure M]
    (ut : L.UrsiniTerms) :
    (mapUrsiniTerms φ ut).HoldsIn M ↔ @UrsiniTerms.HoldsIn L ut M (φ.reduct M) := by
  let _ : L.Structure M := φ.reduct M
  rw [UrsiniTerms.holdsIn_iff, @UrsiniTerms.holdsIn_iff L ut M (φ.reduct M)]
  refine ⟨fun ⟨hd, hr⟩ ↦ ⟨fun i x ↦ ?_, fun x y ↦ ?_⟩,
    fun ⟨hd, hr⟩ ↦ ⟨fun i x ↦ ?_, fun x y ↦ ?_⟩⟩
  · exact (evalAlpha_mapUrsiniTerms φ ut i x x).symm.trans
      ((hd i x).trans (evalZero_mapUrsiniTerms φ ut))
  · exact (evalTheta_mapUrsiniTerms φ ut _ y).symm.trans (by
      simpa [evalAlpha_mapUrsiniTerms] using hr x y)
  · exact (evalAlpha_mapUrsiniTerms φ ut i x x).trans
      ((hd i x).trans (evalZero_mapUrsiniTerms φ ut).symm)
  · exact (evalTheta_mapUrsiniTerms φ ut _ y).trans (by
      simpa [evalAlpha_mapUrsiniTerms] using hr x y)

/-- Variety extension `(V, V')` along `φ : L →ᴸ L'`: every defining identity `e ∈ V.equations`
maps under `φ` into `V'.equations`. -/
def IsVarietyExtension (φ : L →ᴸ L') (V : L.Variety) (V' : L'.Variety) : Prop :=
  ∀ e ∈ V.equations, mapFinEquation φ e ∈ V'.equations
theorem isVarietyExtension_def (φ : L →ᴸ L') (V : L.Variety) (V' : L'.Variety) :
    IsVarietyExtension φ V V' = ∀ e ∈ V.equations, mapFinEquation φ e ∈ V'.equations := by rfl
@[grind =] theorem isVarietyExtension_iff (φ : L →ᴸ L') (V : L.Variety) (V' : L'.Variety) :
    IsVarietyExtension φ V V' ↔ ∀ e ∈ V.equations, mapFinEquation φ e ∈ V'.equations := by rfl

@[simp] theorem isVarietyExtension_id_iff (V V' : L.Variety) :
    IsVarietyExtension (LHom.id L) V V' ↔ V.equations ⊆ V'.equations := by
  simp [isVarietyExtension_iff, Set.subset_def]

theorem IsVarietyExtension.models_reduct {φ : L →ᴸ L'} {V : L.Variety} {V' : L'.Variety}
    (hExt : IsVarietyExtension φ V V') {M : Type w} [L'.Structure M] (hM : V'.Models M) :
    @Variety.Models L V M (φ.reduct M) := by
  rw [@Variety.models_iff L V M (φ.reduct M)]
  rw [Variety.models_iff] at hM
  intro e he
  rw [@satisfiesEquation_iff L M (φ.reduct M)]
  intro v
  rw [realize_reduct, realize_reduct]
  exact satisfiesEquation_iff.mp
    (hM (mapFinEquation φ e) ((isVarietyExtension_iff φ V V').mp hExt e he)) v

theorem IsVarietyExtension.isIdealTerm_mapSplitTerm {φ : L →ᴸ L'} {V : L.Variety} {V' : L'.Variety}
    (hExt : IsVarietyExtension φ V V') {c : L.Term Empty} {t : L.SplitTerm}
    (ht : V.IsIdealTerm c t) : V'.IsIdealTerm (φ.onTerm c) (mapSplitTerm φ t) := by
  rw [Variety.isIdealTerm_iff]
  intro A' _ hA'
  let _ : L.Structure A' := φ.reduct A'
  rw [SplitTerm.isIdealTermIn_iff]
  intro x
  have hRed := (@SplitTerm.isIdealTermIn_iff L t c A' (φ.reduct A')).mp
    ((@Variety.isIdealTerm_iff L V c t).mp ht A' (hExt.models_reduct hA')) x
  have hev := eval_mapSplitTerm φ t x (fun _ ↦ closedEval (φ.onTerm c) A')
  rw [closedEval_onTerm φ c] at hev ⊢
  exact hev.trans hRed

/-- First half of the remark on line 414: without any BIT speciale assumption on `V`, every ideal
of `A'` in the extension variety `V'` is also an ideal of `φ.reduct A'` in `V`. -/
theorem isZeroIdeal_reduct_of_extension {φ : L →ᴸ L'} {V : L.Variety} {V' : L'.Variety}
    (hExt : IsVarietyExtension φ V V') {c : L.Term Empty} {A' : Type w} [L'.Structure A']
    {H : Set A'} (hH : V'.IsZeroIdeal (φ.onTerm c) H) :
    @Variety.IsZeroIdeal L A' (φ.reduct A') V c H :=
  (@Variety.isZeroIdeal_iff L A' (φ.reduct A') V c H).mpr
    ⟨hH.nonempty, fun t ht ↦ (closedSet_mapSplitTerm_iff φ t H).mp
      (hH.closed (hExt.isIdealTerm_mapSplitTerm ht))⟩

/-- Every extension `V'` of a BIT speciale variety `V` inherits the mapped Ursini terms. -/
theorem IsVarietyExtension.satisfiesUrsiniTerms {φ : L →ᴸ L'} {V : L.Variety} {V' : L'.Variety}
    (hExt : IsVarietyExtension φ V V') {ut : L.UrsiniTerms} (hut : SatisfiesUrsiniTerms V ut) :
    SatisfiesUrsiniTerms V' (mapUrsiniTerms φ ut) :=
  (satisfiesUrsiniTerms_iff V' _).mpr fun A' _ hA' ↦ by
    let _ : L.Structure A' := φ.reduct A'
    exact (holdsIn_mapUrsiniTerms_iff φ ut).mpr
      ((satisfiesUrsiniTerms_iff V ut).mp hut A' (hExt.models_reduct hA'))

/-- Existential inheritance of `Variety.HasUrsiniTerms` along `IsVarietyExtension`. -/
theorem IsVarietyExtension.hasUrsiniTerms {φ : L →ᴸ L'} {V : L.Variety} {V' : L'.Variety}
    (hExt : IsVarietyExtension φ V V') (hV : V.HasUrsiniTerms) : V'.HasUrsiniTerms := by
  rcases (Variety.hasUrsiniTerms_iff V).mp hV with ⟨ut, hut⟩
  exact (Variety.hasUrsiniTerms_iff V').mpr ⟨mapUrsiniTerms φ ut, hExt.satisfiesUrsiniTerms hut⟩

private theorem closedUnderTheta_map_iff (φ : L →ᴸ L') {M : Type w} [L'.Structure M]
    (ut : L.UrsiniTerms) (H : Set M) :
    ClosedUnderTheta (mapUrsiniTerms φ ut) H ↔
      @ClosedUnderTheta L M (φ.reduct M) ut H := by
  rw [closedUnderTheta_iff, @closedUnderTheta_iff L M (φ.reduct M)]
  simp only [mapUrsiniTerms_arity, evalTheta_mapUrsiniTerms]

private theorem closedUnderAlphaZero_map_iff (φ : L →ᴸ L') {M : Type w} [L'.Structure M]
    (ut : L.UrsiniTerms) (H : Set M) :
    ClosedUnderAlphaZero (mapUrsiniTerms φ ut) H ↔
      @ClosedUnderAlphaZero L M (φ.reduct M) ut H := by
  rw [closedUnderAlphaZero_iff, @closedUnderAlphaZero_iff L M (φ.reduct M)]
  simp only [mapUrsiniTerms_arity, evalZero_mapUrsiniTerms, evalAlpha_mapUrsiniTerms]

private theorem alphaThetaDiagSub_map_iff (φ : L →ᴸ L') {M : Type w} [L'.Structure M]
    (ut : L.UrsiniTerms) (H : Set M) :
    AlphaThetaDiagSub (mapUrsiniTerms φ ut) H ↔
      @AlphaThetaDiagSub L M (φ.reduct M) ut H := by
  rw [alphaThetaDiagSub_iff_forall, @alphaThetaDiagSub_iff_forall L M (φ.reduct M)]
  simp only [mapUrsiniTerms_arity, evalTheta_mapUrsiniTerms, evalAlpha_mapUrsiniTerms]

private theorem alphaOpSingleThetaSub_onFunction_iff (φ : L →ᴸ L') {M : Type w} [L'.Structure M]
    (ut : L.UrsiniTerms) {k : ℕ} (f : L.Functions k) (H : Set M) :
    AlphaOpSingleThetaSub (mapUrsiniTerms φ ut) (Structure.funMap (φ.onFunction f)) H ↔
      @AlphaOpSingleThetaSub L M (φ.reduct M) k ut
        (@Structure.funMap L M (φ.reduct M) k f) H := by
  rw [alphaOpSingleThetaSub_iff_forall, @alphaOpSingleThetaSub_iff_forall L M (φ.reduct M)]
  simp only [mapUrsiniTerms_arity, evalTheta_mapUrsiniTerms, evalAlpha_mapUrsiniTerms,
    funMap_reduct]

/-- **Corollary 2.7**: in an extension `V'` of a BIT speciale variety `V` along `φ : L →ᴸ L'`,
for any `V'`-model `A'` and subset `H : Set A'`, `H` is an ideal of `A'` in `V'` iff `H` is an
ideal of `φ.reduct A'` in `V` and satisfies multi-coordinate coset inclusion `(2.8)` (or
equivalently single-coordinate coset inclusion `(2.10)`) for all operations `f' ∉ range φ`. -/
theorem isZeroIdeal_extension_tfae {φ : L →ᴸ L'} {V : L.Variety} {V' : L'.Variety}
    (hExt : IsVarietyExtension φ V V') {ut : L.UrsiniTerms} (hut : SatisfiesUrsiniTerms V ut)
    {A' : Type w} [L'.Structure A'] (hA' : V'.Models A') (H : Set A') :
    List.TFAE [V'.IsZeroIdeal (mapUrsiniTerms φ ut).zero H,
      @Variety.IsZeroIdeal L A' (φ.reduct A') V ut.zero H ∧
        ∀ ⦃k : ℕ⦄ (f' : L'.Functions k), f' ∉ Set.range (@LHom.onFunction L L' φ k) →
          AlphaOpThetaSub (mapUrsiniTerms φ ut) (Structure.funMap f') H,
      @Variety.IsZeroIdeal L A' (φ.reduct A') V ut.zero H ∧
        ∀ ⦃k : ℕ⦄ (f' : L'.Functions k), f' ∉ Set.range (@LHom.onFunction L L' φ k) →
          AlphaOpSingleThetaSub (mapUrsiniTerms φ ut) (Structure.funMap f') H] := by
  have hut' : SatisfiesUrsiniTerms V' (mapUrsiniTerms φ ut) := hExt.satisfiesUrsiniTerms hut
  have hRed : @Variety.Models L V A' (φ.reduct A') := hExt.models_reduct hA'
  tfae_have 1 → 2 := fun hH' ↦ by
    have h4 : V'.IsZeroIdeal (mapUrsiniTerms φ ut).zero H ↔ Thm25CondIV (mapUrsiniTerms φ ut) H :=
      (isZeroIdeal_tfae hut' hA' hH'.nonempty).out 1 4
    rcases (thm25CondIV_iff (mapUrsiniTerms φ ut) H).mp (h4.mp hH') with ⟨_, _, hf', _⟩
    exact ⟨isZeroIdeal_reduct_of_extension hExt hH',
      fun _ f' _ ↦ (alphaFunThetaSub_iff _ H).mp hf' f'⟩
  tfae_have 2 → 3 := fun ⟨hHV, hnew⟩ ↦ by
    let _ : L.Structure A' := φ.reduct A'
    have hU' : (mapUrsiniTerms φ ut).HoldsIn A' := hut'.holdsIn hA'
    have hne : H.Nonempty := (@Variety.IsZeroIdeal.nonempty L A' (φ.reduct A') V ut.zero H) hHV
    have h4V : @Variety.IsZeroIdeal L A' (φ.reduct A') V ut.zero H ↔
        @Thm25CondIV L A' (φ.reduct A') ut H :=
      (@isZeroIdeal_tfae L V ut A' (φ.reduct A') hut hRed H hne).out 1 4
    rcases (@thm25CondIV_iff L A' (φ.reduct A') ut H).mp (h4V.mp hHV) with ⟨_, _, _, hdiagV⟩
    have hdiag' : AlphaThetaDiagSub (mapUrsiniTerms φ ut) H :=
      (alphaThetaDiagSub_map_iff φ ut H).mpr hdiagV
    have hz' : (mapUrsiniTerms φ ut).evalZero A' ∈ H :=
      zero_mem_of_alphaThetaDiagSub hU' hne hdiag'
    refine ⟨hHV, fun k f' hf' ↦ ?_⟩
    rw [alphaOpSingleThetaSub_iff_forall]
    intro i j a h hh
    let hm : Fin k → Fin (mapUrsiniTerms φ ut).arity → A' :=
      fun r s ↦ if r = j then h s else (mapUrsiniTerms φ ut).evalZero A'
    have hmem := (alphaOpThetaSub_iff_forall (mapUrsiniTerms φ ut)
      (Structure.funMap f') H).mp (hnew f' hf') i a hm fun r s ↦ by
        dsimp [hm]; split_ifs; exacts [hh s, hz']
    have hupd : (fun r : Fin k ↦ (mapUrsiniTerms φ ut).evalTheta (hm r) (a r)) =
        Function.update a j ((mapUrsiniTerms φ ut).evalTheta h (a j)) := by
      funext r; by_cases hr : r = j
      · subst hr; simp [hm]
      · simp only [hm, hr, ↓reduceIte, Function.update_of_ne hr]
        exact hU'.theta_zero (a r)
    rwa [hupd] at hmem
  tfae_have 3 → 1 := fun ⟨hHV, hnew⟩ ↦ by
    let _ : L.Structure A' := φ.reduct A'
    have hne : H.Nonempty := (@Variety.IsZeroIdeal.nonempty L A' (φ.reduct A') V ut.zero H) hHV
    have h5V : @Variety.IsZeroIdeal L A' (φ.reduct A') V ut.zero H ↔
        @Thm25CondV L A' (φ.reduct A') ut H :=
      (@isZeroIdeal_tfae L V ut A' (φ.reduct A') hut hRed H hne).out 1 5
    rcases (@thm25CondV_iff L A' (φ.reduct A') ut H).mp (h5V.mp hHV) with
      ⟨hθV, hα0V, hdiagV, hsingleV⟩
    have h5' : V'.IsZeroIdeal (mapUrsiniTerms φ ut).zero H ↔ Thm25CondV (mapUrsiniTerms φ ut) H :=
      (isZeroIdeal_tfae hut' hA' hne).out 1 5
    refine h5'.mpr ((thm25CondV_iff (mapUrsiniTerms φ ut) H).mpr
      ⟨(closedUnderTheta_map_iff φ ut H).mpr hθV,
       (closedUnderAlphaZero_map_iff φ ut H).mpr hα0V,
       (alphaThetaDiagSub_map_iff φ ut H).mpr hdiagV, ?_⟩)
    rw [alphaFunSingleThetaSub_iff]
    intro k f'
    by_cases hmem : f' ∈ Set.range (@LHom.onFunction L L' φ k)
    · rcases hmem with ⟨f, rfl⟩
      exact (alphaOpSingleThetaSub_onFunction_iff φ ut f H).mpr
        ((@alphaFunSingleThetaSub_iff L A' (φ.reduct A') ut H).mp hsingleV f)
    · exact hnew f' hmem
  tfae_finish

/-- **Corollary 2.8** (along a function-surjective language homomorphism): ideals in `V'` and `V`
coincide on every `V'`-model `A'`. -/
theorem isZeroIdeal_extension_iff_of_surjective {φ : L →ᴸ L'} {V : L.Variety} {V' : L'.Variety}
    (hExt : IsVarietyExtension φ V V')
    (hsurj : ∀ k, Function.Surjective (@LHom.onFunction L L' φ k))
    {ut : L.UrsiniTerms} (hut : SatisfiesUrsiniTerms V ut)
    {A' : Type w} [L'.Structure A'] (hA' : V'.Models A') (H : Set A') :
    V'.IsZeroIdeal (mapUrsiniTerms φ ut).zero H ↔
      @Variety.IsZeroIdeal L A' (φ.reduct A') V ut.zero H := by
  have h12 : V'.IsZeroIdeal (mapUrsiniTerms φ ut).zero H ↔
      @Variety.IsZeroIdeal L A' (φ.reduct A') V ut.zero H ∧
        ∀ ⦃k : ℕ⦄ (f' : L'.Functions k), f' ∉ Set.range (@LHom.onFunction L L' φ k) →
          AlphaOpThetaSub (mapUrsiniTerms φ ut) (Structure.funMap f') H :=
    (isZeroIdeal_extension_tfae hExt hut hA' H).out 1 2
  exact h12.trans ⟨And.left, fun hHV ↦ ⟨hHV, fun k f' hf' ↦ (hf' (hsurj k f')).elim⟩⟩

/-- **Corollary 2.8** (same signature `L`, `V.equations ⊆ V'.equations`): if `V` is BIT speciale
with Ursini terms `ut`, then a subset `H` of a `V'`-algebra `A'` is an ideal in `V'` iff it is an
ideal in `V`. -/
theorem isZeroIdeal_of_equations_subset_iff {V V' : L.Variety} (hsub : V.equations ⊆ V'.equations)
    {ut : L.UrsiniTerms} (hut : SatisfiesUrsiniTerms V ut)
    {A' : Type w} [L.Structure A'] (hA' : V'.Models A') (H : Set A') :
    V'.IsZeroIdeal ut.zero H ↔ V.IsZeroIdeal ut.zero H := by
  have hExt : IsVarietyExtension (LHom.id L) V V' := (isVarietyExtension_id_iff V V').mpr hsub
  have heq := isZeroIdeal_extension_iff_of_surjective hExt
    (fun _ ↦ Function.surjective_id) hut hA' H
  rw [mapUrsiniTerms_zero, LHom.id_onTerm, id_eq, reduct_id] at heq
  exact heq

/-- Multi-coordinate coset split terms `(2.15)` for new operation symbols `f' ∉ range φ`. -/
def extMultiThetaTerms (φ : L →ᴸ L') (ut : L.UrsiniTerms) : Set L'.SplitTerm :=
  {t' | ∃ (k : ℕ) (f' : L'.Functions k) (_ : f' ∉ Set.range (@LHom.onFunction L L' φ k))
    (i : Fin (mapUrsiniTerms φ ut).arity),
      t' = alphaFunMultiThetaSplitTerm (mapUrsiniTerms φ ut) f' i}
theorem extMultiThetaTerms_def (φ : L →ᴸ L') (ut : L.UrsiniTerms) :
    extMultiThetaTerms φ ut =
      {t' | ∃ (k : ℕ) (f' : L'.Functions k) (_ : f' ∉ Set.range (@LHom.onFunction L L' φ k))
        (i : Fin (mapUrsiniTerms φ ut).arity),
          t' = alphaFunMultiThetaSplitTerm (mapUrsiniTerms φ ut) f' i} := by rfl
@[simp, grind =] theorem mem_extMultiThetaTerms_iff {φ : L →ᴸ L'} {ut : L.UrsiniTerms}
    {t' : L'.SplitTerm} :
    t' ∈ extMultiThetaTerms φ ut ↔
      ∃ (k : ℕ) (f' : L'.Functions k) (_ : f' ∉ Set.range (@LHom.onFunction L L' φ k))
        (i : Fin (mapUrsiniTerms φ ut).arity),
          t' = alphaFunMultiThetaSplitTerm (mapUrsiniTerms φ ut) f' i := by rfl

/-- Single-coordinate coset split terms `(2.20)` for new operation symbols `f' ∉ range φ`. -/
def extSingleThetaTerms (φ : L →ᴸ L') (ut : L.UrsiniTerms) : Set L'.SplitTerm :=
  {t' | ∃ (k : ℕ) (f' : L'.Functions k) (_ : f' ∉ Set.range (@LHom.onFunction L L' φ k))
    (i : Fin (mapUrsiniTerms φ ut).arity) (j : Fin k),
      t' = alphaFunSingleThetaSplitTerm (mapUrsiniTerms φ ut) f' i j}
theorem extSingleThetaTerms_def (φ : L →ᴸ L') (ut : L.UrsiniTerms) :
    extSingleThetaTerms φ ut =
      {t' | ∃ (k : ℕ) (f' : L'.Functions k) (_ : f' ∉ Set.range (@LHom.onFunction L L' φ k))
        (i : Fin (mapUrsiniTerms φ ut).arity) (j : Fin k),
          t' = alphaFunSingleThetaSplitTerm (mapUrsiniTerms φ ut) f' i j} := by rfl
@[simp, grind =] theorem mem_extSingleThetaTerms_iff {φ : L →ᴸ L'} {ut : L.UrsiniTerms}
    {t' : L'.SplitTerm} :
    t' ∈ extSingleThetaTerms φ ut ↔
      ∃ (k : ℕ) (f' : L'.Functions k) (_ : f' ∉ Set.range (@LHom.onFunction L L' φ k))
        (i : Fin (mapUrsiniTerms φ ut).arity) (j : Fin k),
          t' = alphaFunSingleThetaSplitTerm (mapUrsiniTerms φ ut) f' i j := by rfl

/-- **Corollary 2.9 (a)**: the union of any ideal-determining term set `T` of a BIT speciale
variety `V` with `extMultiThetaTerms φ ut` determines ideals in `V'`. -/
theorem determinesIdeals_extension_multiTheta {φ : L →ᴸ L'} {V : L.Variety} {V' : L'.Variety}
    (hExt : IsVarietyExtension φ V V') {ut : L.UrsiniTerms} (hut : SatisfiesUrsiniTerms V ut)
    {T : Set L.SplitTerm} (hT : Variety.DeterminesIdeals.{u, v, w} V ut.zero T) :
    Variety.DeterminesIdeals.{u, v', w} V' (mapUrsiniTerms φ ut).zero
      ((mapSplitTerm φ '' T) ∪ extMultiThetaTerms φ ut) := by
  have hut' : SatisfiesUrsiniTerms V' (mapUrsiniTerms φ ut) := hExt.satisfiesUrsiniTerms hut
  rw [Variety.determinesIdeals_iff]
  refine ⟨fun t' ht' ↦ ?_, fun A' _ hA' H hne ↦ ?_⟩
  · rcases ht' with ⟨t, ht, rfl⟩ | ⟨_, f', _, i, rfl⟩
    · exact hExt.isIdealTerm_mapSplitTerm (hT.isIdealTerm ht)
    · exact isIdealTerm_alphaFunMultiThetaSplitTerm hut' f' i
  · have h12 : V'.IsZeroIdeal (mapUrsiniTerms φ ut).zero H ↔
        @Variety.IsZeroIdeal L A' (φ.reduct A') V ut.zero H ∧
          ∀ ⦃k : ℕ⦄ (f' : L'.Functions k), f' ∉ Set.range (@LHom.onFunction L L' φ k) →
            AlphaOpThetaSub (mapUrsiniTerms φ ut) (Structure.funMap f') H :=
      (isZeroIdeal_extension_tfae hExt hut hA' H).out 1 2
    have hTV := @Variety.DeterminesIdeals.isZeroIdeal_iff L A' (φ.reduct A') V ut.zero T hT
      (hExt.models_reduct hA') H hne
    rw [h12, hTV]
    refine ⟨fun h ↦ ⟨fun t ht ↦ (closedSet_mapSplitTerm_iff φ t H).mp
        (h _ (Or.inl ⟨t, ht, rfl⟩)),
      fun k f' hf' ↦ (forall_closedSet_alphaFunMultiThetaSplitTerm_iff
        (mapUrsiniTerms φ ut) f' H).mp fun i ↦
          h _ (Or.inr (mem_extMultiThetaTerms_iff.mpr ⟨k, f', hf', i, rfl⟩))⟩,
      fun ⟨h1, h2⟩ t' ht' ↦ ?_⟩
    rcases ht' with ⟨t, ht, rfl⟩ | ⟨k, f', hf', i, rfl⟩
    · exact (closedSet_mapSplitTerm_iff φ t H).mpr (h1 t ht)
    · exact (forall_closedSet_alphaFunMultiThetaSplitTerm_iff
        (mapUrsiniTerms φ ut) f' H).mpr (h2 f' hf') i

/-- **Corollary 2.9 (b)**: the union of any ideal-determining term set `T` of a BIT speciale
variety `V` with `extSingleThetaTerms φ ut` determines ideals in `V'`. -/
theorem determinesIdeals_extension_singleTheta {φ : L →ᴸ L'} {V : L.Variety} {V' : L'.Variety}
    (hExt : IsVarietyExtension φ V V') {ut : L.UrsiniTerms} (hut : SatisfiesUrsiniTerms V ut)
    {T : Set L.SplitTerm} (hT : Variety.DeterminesIdeals.{u, v, w} V ut.zero T) :
    Variety.DeterminesIdeals.{u, v', w} V' (mapUrsiniTerms φ ut).zero
      ((mapSplitTerm φ '' T) ∪ extSingleThetaTerms φ ut) := by
  have hut' : SatisfiesUrsiniTerms V' (mapUrsiniTerms φ ut) := hExt.satisfiesUrsiniTerms hut
  rw [Variety.determinesIdeals_iff]
  refine ⟨fun t' ht' ↦ ?_, fun A' _ hA' H hne ↦ ?_⟩
  · rcases ht' with ⟨t, ht, rfl⟩ | ⟨_, f', _, i, j, rfl⟩
    · exact hExt.isIdealTerm_mapSplitTerm (hT.isIdealTerm ht)
    · exact isIdealTerm_alphaFunSingleThetaSplitTerm hut' f' i j
  · have h13 : V'.IsZeroIdeal (mapUrsiniTerms φ ut).zero H ↔
        @Variety.IsZeroIdeal L A' (φ.reduct A') V ut.zero H ∧
          ∀ ⦃k : ℕ⦄ (f' : L'.Functions k), f' ∉ Set.range (@LHom.onFunction L L' φ k) →
            AlphaOpSingleThetaSub (mapUrsiniTerms φ ut) (Structure.funMap f') H :=
      (isZeroIdeal_extension_tfae hExt hut hA' H).out 1 3
    have hTV := @Variety.DeterminesIdeals.isZeroIdeal_iff L A' (φ.reduct A') V ut.zero T hT
      (hExt.models_reduct hA') H hne
    rw [h13, hTV]
    refine ⟨fun h ↦ ⟨fun t ht ↦ (closedSet_mapSplitTerm_iff φ t H).mp
        (h _ (Or.inl ⟨t, ht, rfl⟩)),
      fun k f' hf' ↦ (forall_closedSet_alphaFunSingleThetaSplitTerm_iff
        (mapUrsiniTerms φ ut) f' H).mp fun i j ↦
          h _ (Or.inr (mem_extSingleThetaTerms_iff.mpr ⟨k, f', hf', i, j, rfl⟩))⟩,
      fun ⟨h1, h2⟩ t' ht' ↦ ?_⟩
    rcases ht' with ⟨t, ht, rfl⟩ | ⟨k, f', hf', i, j, rfl⟩
    · exact (closedSet_mapSplitTerm_iff φ t H).mpr (h1 t ht)
    · exact (forall_closedSet_alphaFunSingleThetaSplitTerm_iff
        (mapUrsiniTerms φ ut) f' H).mpr (h2 f' hf') i j

/-- **Corollary 2.10** (along a function-surjective language homomorphism): if `V` is BIT speciale,
then `mapSplitTerm φ '' T` determines ideals in `V'` whenever `T` determines ideals in `V`. -/
theorem determinesIdeals_extension_of_surjective {φ : L →ᴸ L'} {V : L.Variety} {V' : L'.Variety}
    (hExt : IsVarietyExtension φ V V')
    (hsurj : ∀ k, Function.Surjective (@LHom.onFunction L L' φ k))
    {ut : L.UrsiniTerms} (hut : SatisfiesUrsiniTerms V ut)
    {T : Set L.SplitTerm} (hT : Variety.DeterminesIdeals.{u, v, w} V ut.zero T) :
    Variety.DeterminesIdeals.{u, v', w} V' (mapUrsiniTerms φ ut).zero (mapSplitTerm φ '' T) := by
  have hempty : extMultiThetaTerms φ ut = ∅ := by
    ext t'; simp only [mem_extMultiThetaTerms_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨k, f', hf', _, _⟩; exact hf' (hsurj k f')
  have h := determinesIdeals_extension_multiTheta hExt hut hT
  rwa [hempty, Set.union_empty] at h

/-- **Corollary 2.10** (same signature `L`, `V.equations ⊆ V'.equations`): if `V` is BIT speciale,
any set `T` determining ideals in `V` also determines ideals in `V'`. -/
theorem determinesIdeals_of_equations_subset {V V' : L.Variety} (hsub : V.equations ⊆ V'.equations)
    {ut : L.UrsiniTerms} (hut : SatisfiesUrsiniTerms V ut)
    {T : Set L.SplitTerm} (hT : Variety.DeterminesIdeals.{u, v, w} V ut.zero T) :
    Variety.DeterminesIdeals.{u, v, w} V' ut.zero T := by
  have hExt : IsVarietyExtension (LHom.id L) V V' := (isVarietyExtension_id_iff V V').mpr hsub
  have h := determinesIdeals_extension_of_surjective hExt
    (fun _ ↦ Function.surjective_id) hut hT
  have hid : mapSplitTerm (LHom.id L) '' T = T := by ext t; simp
  rw [mapUrsiniTerms_zero, LHom.id_onTerm, id_eq, hid] at h
  exact h

end VarietyExtensions

/-! ### 4. Counterexample Remark on Line 414: Necessity of BIT Speciale -/

section EmptyGroupSignatureCounterexample

/-- The empty-identity variety `⟨∅⟩` over `Language.group`. -/
def emptyGroupSigVariety : Language.group.Variety := ⟨∅⟩
theorem emptyGroupSigVariety_def : emptyGroupSigVariety = ⟨∅⟩ := by rfl

@[instance_reducible]
private def constFalseGroupStruct : Language.group.Structure Bool where
  funMap _ _ := false
  RelMap r := r.elim

@[instance_reducible]
private def oneFalseOtherTrueGroupStruct : Language.group.Structure Bool where
  funMap {k} f _ :=
    match k, f with
    | _, .one => false
    | _, .inv => true
    | _, .mul => true
  RelMap r := r.elim

theorem not_hasUrsiniTerms_emptyGroupSigVariety :
    ¬ emptyGroupSigVariety.HasUrsiniTerms := by
  rw [Variety.hasUrsiniTerms_iff]
  rintro ⟨ut, hut⟩
  let _ : Language.group.Structure Bool := constFalseGroupStruct
  have hBool : emptyGroupSigVariety.Models Bool := by
    rw [Variety.models_iff, emptyGroupSigVariety_def]; intro _ h; exact False.elim h
  have hU := (satisfiesUrsiniTerms_iff _ _).mp hut Bool hBool
  have hz : ut.evalZero Bool = false := by
    rw [UrsiniTerms.evalZero_def, closedEval_def]
    rcases ut.zero with e | ⟨f, ts⟩
    · exact e.elim
    · rfl
  have hθ0 : ut.evalTheta (fun _ ↦ false) true = true := by
    have h0 := hU.theta_zero true; rwa [hz] at h0
  have hθα : ut.evalTheta (fun i ↦ ut.evalAlpha i true false) false = true :=
    hU.theta_alpha true false
  rcases hθ : ut.theta with j | ⟨f, ts⟩
  · revert hθ
    refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> intro hθ
    · rw [UrsiniTerms.evalTheta_def, hθ, Term.realize_var, Fin.snoc_last] at hθα
      exact Bool.false_ne_true hθα
    · rw [UrsiniTerms.evalTheta_def, hθ, Term.realize_var, Fin.snoc_castSucc] at hθ0
      exact Bool.false_ne_true hθ0
  · rw [UrsiniTerms.evalTheta_def, hθ] at hθ0
    exact Bool.false_ne_true hθ0

/-- Every subset containing `closedEval 1 M` is a `1`-ideal in `emptyGroupSigVariety`. -/
theorem isZeroIdeal_emptyGroupSigVariety_of_one_mem {M : Type w} [Language.group.Structure M]
    {H : Set M} (h1 : closedEval (1 : Language.group.Term Empty) M ∈ H) :
    emptyGroupSigVariety.IsZeroIdeal (1 : Language.group.Term Empty) H := by
  rw [Variety.isZeroIdeal_iff]
  refine ⟨⟨_, h1⟩, fun t ht ↦ ?_⟩
  rw [SplitTerm.closedSet_iff]
  intro x y hy
  let _ : Language.group.Structure Bool := oneFalseOtherTrueGroupStruct
  have hBool : emptyGroupSigVariety.Models Bool := by
    rw [Variety.models_iff, emptyGroupSigVariety_def]; intro _ h; exact False.elim h
  have htBool := (@SplitTerm.isIdealTermIn_iff Language.group t
    (1 : Language.group.Term Empty) Bool oneFalseOtherTrueGroupStruct).mp
      ((Variety.isIdealTerm_iff _ _ t).mp ht Bool hBool)
  have hcBool : @closedEval Language.group (1 : Language.group.Term Empty) Bool
      oneFalseOtherTrueGroupStruct = false := by
    rw [closedEval_def]; rfl
  rcases hterm : t.term with s | ⟨f, ts⟩
  · cases s with
    | inl i =>
        have hbad := htBool (fun _ ↦ true)
        rw [hcBool, @SplitTerm.eval_def Language.group Bool oneFalseOtherTrueGroupStruct,
          hterm, Term.realize_var, Sum.elim_inl] at hbad
        exact False.elim (Bool.false_ne_true hbad.symm)
    | inr j =>
        rw [SplitTerm.eval_def, hterm, Term.realize_var, Sum.elim_inr]
        exact hy j
  · cases f with
    | one =>
        rw [SplitTerm.eval_def, hterm]
        change Structure.funMap (L := Language.group) .one
            (fun i ↦ (ts i).realize (Sum.elim x y)) ∈ H
        have heq : Structure.funMap (L := Language.group) .one
            (fun i ↦ (ts i).realize (Sum.elim x y)) =
            closedEval (1 : Language.group.Term Empty) M := by
          rw [closedEval_def]
          exact congrArg
            (Structure.funMap (L := Language.group) .one)
            (Subsingleton.elim _ _)
        rwa [heq]
    | inv =>
        have hbad := htBool (fun _ ↦ false)
        rw [hcBool, @SplitTerm.eval_def Language.group Bool oneFalseOtherTrueGroupStruct,
          hterm] at hbad
        exact False.elim (Bool.false_ne_true hbad.symm)
    | mul =>
        have hbad := htBool (fun _ ↦ false)
        rw [hcBool, @SplitTerm.eval_def Language.group Bool oneFalseOtherTrueGroupStruct,
          hterm] at hbad
        exact False.elim (Bool.false_ne_true hbad.symm)

/-- Second half of the remark on line 414: `emptyGroupSigVariety.equations ⊆ groupVariety.equations`
with the same signature `Language.group`, yet without BIT speciale on `emptyGroupSigVariety` there
exists a group `G` (`Multiplicative ℤ`) and a subset `H` (`{1, ofAdd 1}`) that is an ideal in
`emptyGroupSigVariety` without being an ideal in `groupVariety`. -/
theorem exists_variety_extension_not_bitSpeciale_counterexample :
    emptyGroupSigVariety.equations ⊆ groupVariety.equations ∧
    ¬ emptyGroupSigVariety.HasUrsiniTerms ∧
    ∃ (G : Type) (str : Language.group.Structure G) (H : Set G),
      @Variety.Models Language.group groupVariety G str ∧
      @Variety.IsZeroIdeal Language.group G str emptyGroupSigVariety groupUrsiniTerms.zero H ∧
      ¬ @Variety.IsZeroIdeal Language.group G str groupVariety groupUrsiniTerms.zero H := by
  refine ⟨Set.empty_subset _, not_hasUrsiniTerms_emptyGroupSigVariety, ?_⟩
  let G := Multiplicative ℤ
  let str : Language.group.Structure G := TauCeti.Group.structureOfGroup G
  let _ : Language.group.Structure G := str
  let g₁ : G := Multiplicative.ofAdd 1
  let H : Set G := {1, g₁}
  have hc1 : closedEval (1 : Language.group.Term Empty) G = 1 := by
    rw [closedEval_def, TauCeti.Group.realize_one]
  refine ⟨G, str, H, models_groupVariety_of_group G, ?_, ?_⟩
  · rw [groupUrsiniTerms_zero]
    exact isZeroIdeal_emptyGroupSigVariety_of_one_mem (hc1 ▸ Or.inl rfl)
  · intro hIdeal
    have hSub : IsSubalgebra Language.group H :=
      isSubalgebra_iff_exists_substructure.mpr
        (hIdeal.exists_substructure_of_isPointed groupVariety_isPointed)
    have hmul := (isSubalgebra_iff Language.group H).mp hSub
      (.mul : Language.group.Functions 2) ![g₁, g₁] fun r ↦ by fin_cases r <;> exact Or.inr rfl
    rw [TauCeti.Group.funMap_mul] at hmul
    rcases hmul with hEq0 | hEq1
    · have hadd : Multiplicative.toAdd (g₁ * g₁) = Multiplicative.toAdd (1 : G) :=
        congrArg Multiplicative.toAdd hEq0
      change (1 : ℤ) + 1 = 0 at hadd
      omega
    · have hadd : Multiplicative.toAdd (g₁ * g₁) = Multiplicative.toAdd g₁ :=
        congrArg Multiplicative.toAdd hEq1
      change (1 : ℤ) + 1 = 1 at hadd
      omega

end EmptyGroupSignatureCounterexample

end Papers.arxiv_2103_01561
