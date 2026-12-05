module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazumasa Nomura, Paul Terwilliger,
   "Compatibility and companions for Leonard pairs", arXiv:2112.13326 (v1),
   https://arxiv.org/abs/2112.13326. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.LinearAlgebra.LeonardPair.SimpleSpectrum

import Mathlib.Algebra.Central.Matrix
import Mathlib.RingTheory.SimpleRing.Matrix
import TauCeti.Algebra.CentralSimple.SkolemNoether

/-!
# Preliminaries, Tridiagonal Diagonal Equivalence, and Subdiagonal Normalization

Formalization of Sections 2, 3, and 4 of Kazumasa Nomura and Paul Terwilliger, *Compatibility and
companions for Leonard pairs* (`arXiv:2112.13326v1`), under standard Lean axioms over an arbitrary
field $F$:

1. **Multiplicity-free commutants and Skolem–Noether on $\mathrm{End}_F(V)$**: rank-one and
   unit-trace properties of `Module.End.primitiveIdempotent`, three-way equivalence between
   $H \in F[A]$, commutation with $A$, and commutation with all $E_i$, diagonal-matrix
   specializations on `Matrix.diagonal θ`, and inner-automorphism characterization of $F$-algebra
   automorphisms of $\mathrm{End}_F(V)$.
2. **Diagonal equivalence (`IsDiagEquiv`)**: equivalence-relation properties, entrywise conjugation
   formulas, diagonal and symmetric-product invariants, the $3 \times 3$ counterexample over any
   field $F$ to the unrestricted converse, preservation of tridiagonality and irreducibility,
   cumulative subdiagonal ratio `diagEquivScale` proving the converse for irreducible tridiagonal
   matrices, and five-way rigidity for off-diagonal-preserving diagonal conjugation.
3. **Subdiagonal normalization (`IsNormalizedIrredTridiagonal`)**: canonical form
   `normalizeIrredTridiagonal` and existence/uniqueness up to diagonal equivalence.

## Main declarations

- `finrank_range_primitiveIdempotent`, `trace_primitiveIdempotent`, `mem_adjoin_singleton_tfae`,
  `exists_unit_conj_end`, `exists_algEquiv_iff_exists_unit_conj`.
- `commute_forall_isDiag_iff_isDiag`, `commute_diagonal_iff_isDiag`,
  `mem_adjoin_diagonal_iff_commute`, `mem_adjoin_diagonal_iff_isDiag`.
- `IsDiagEquiv`, `equivalence_isDiagEquiv`, `diagEquivCounterexampleA`, `diagEquivCounterexampleB`,
  `diagEquivCounterexample_not_isDiagEquiv`, `diagEquivScale`,
  `isDiagEquiv_iff_of_isIrredTridiagonal`, `isDiag_conj_eq_tfae`.
- `IsNormalizedIrredTridiagonal`, `normalizeIrredTridiagonal`,
  `existsUnique_isNormalizedIrredTridiagonal_and_isDiagEquiv`.

## Source correspondence

- `main.tex` (`arXiv:2112.13326v1`), Section 2 (`\label{sec:pre}`,
  lines 503–600):
  - lines 550–552: `finrank_range_primitiveIdempotent`, `trace_primitiveIdempotent`.
  - `\label{lem:As2}` (lines 566–584): `commute_iff_forall_commute_primitiveIdempotent`,
    `mem_adjoin_iff_forall_commute_primitiveIdempotent`, `mem_adjoin_singleton_tfae`,
    `commute_forall_isDiag_iff_isDiag`, `commute_diagonal_iff_isDiag`,
    `mem_adjoin_diagonal_iff_commute`, `mem_adjoin_diagonal_iff_isDiag`.
  - `\label{lem:SN}` (lines 586–599): `exists_unit_conj_end`,
    `exists_algEquiv_iff_exists_unit_conj`.
- `main.tex` (`arXiv:2112.13326v1`), Section 3 (`\label{sec:trid}`,
  lines 617–809):
  - `\label{def:diagonalequiv}` (lines 627–634): `IsDiagEquiv`, `isDiagEquiv_def`,
    `isDiagEquiv_iff_exists_diagonal`, `IsDiagEquiv.refl`, `IsDiagEquiv.symm`,
    `IsDiagEquiv.trans`, `equivalence_isDiagEquiv`.
  - `\label{lem:trid1}` (lines 636–648): `diagonal_mul_mul_diagonal_inv_apply`,
    `isDiag_unit_conj_apply`.
  - `\label{cor:trid1}` (lines 650–662): `IsDiagEquiv.diag_eq`, `IsDiagEquiv.mul_symm_entry_eq`.
  - Counterexample (lines 664–683): `diagEquivCounterexampleA`, `diagEquivCounterexampleA_def`,
    `diagEquivCounterexampleB`, `diagEquivCounterexampleB_def`,
    `diagEquivCounterexample_not_isDiagEquiv`.
  - `\label{lem:trid5}` (lines 694–710): `isTridiagonal_diagonal_conj`,
    `isTridiagonal_and_entries_diagonal_conj`.
  - `\label{lem:trid5b}` (lines 714–723): `IsDiagEquiv.isTridiagonal_iff`,
    `IsDiagEquiv.isIrredTridiagonal_iff`.
  - `\label{lem:trid2}` (lines 728–765): `diagEquivScale`, `diagEquivScale_def`,
    `diagEquivScale_zero`, `diagEquivScale_succ`, `diagEquivScale_ne_zero`,
    `eq_diagonal_diagEquivScale_conj`, `isDiagEquiv_of_isIrredTridiagonal`,
    `isDiagEquiv_iff_of_isIrredTridiagonal`.
  - `\label{lem:tridnew1}` (lines 767–808): `isDiag_conj_eq_tfae`.
- `main.tex` (`arXiv:2112.13326v1`), Section 4
  (`\label{sec:normalize}`, lines 837–880):
  - `\label{def:normalized}` (lines 846–850): `IsNormalizedIrredTridiagonal`,
    `isNormalizedIrredTridiagonal_def`, `isNormalizedIrredTridiagonal_iff`,
    `IsNormalizedIrredTridiagonal.isIrredTridiagonal`,
    `IsNormalizedIrredTridiagonal.subdiag_eq_one_fin`,
    `IsNormalizedIrredTridiagonal.subdiag_eq_one`.
  - `\label{lem:trid4}` (lines 852–879): `normalizeIrredTridiagonal`,
    `normalizeIrredTridiagonal_def`, `normalizeIrredTridiagonal_diag`,
    `normalizeIrredTridiagonal_subdiag`, `normalizeIrredTridiagonal_superdiag`,
    `isNormalizedIrredTridiagonal_normalize`, `isDiagEquiv_normalize`,
    `existsUnique_isNormalizedIrredTridiagonal_and_isDiagEquiv`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_13326

open Finset Module.End

section Preliminaries

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Each primitive idempotent $E_i$ of a multiplicity-free endomorphism has rank $1$. -/
theorem finrank_range_primitiveIdempotent {n : ℕ} {A : Module.End F V} {θ : Fin n → F}
    (hθ : Function.Injective θ) {b : Module.Basis (Fin n) F V}
    (hb : ∀ k : Fin n, A (b k) = θ k • b k) (i : Fin n) :
    Module.finrank F (LinearMap.range (primitiveIdempotent A θ i)) = 1 := by
  have hrange : LinearMap.range (primitiveIdempotent A θ i) = F ∙ b i := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      rw [← b.sum_repr v, map_sum]
      refine Submodule.sum_mem _ fun k _ ↦ ?_
      rw [map_smul, primitiveIdempotent_apply_eigenbasis hθ hb]
      split_ifs
      · exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self (b i))
      · simp
    · rw [Submodule.span_singleton_le_iff_mem]
      exact ⟨b i, by simp [primitiveIdempotent_apply_eigenbasis hθ hb]⟩
  rw [hrange]
  exact finrank_span_singleton (b.ne_zero i)

/-- Each primitive idempotent $E_i$ of a multiplicity-free endomorphism has trace $1$. -/
theorem trace_primitiveIdempotent {n : ℕ} {A : Module.End F V} {θ : Fin n → F}
    (hθ : Function.Injective θ) {b : Module.Basis (Fin n) F V}
    (hb : ∀ k : Fin n, A (b k) = θ k • b k) (i : Fin n) :
    LinearMap.trace F V (primitiveIdempotent A θ i) = 1 := by
  rw [LinearMap.trace_eq_matrix_trace F b, Matrix.trace, Finset.sum_eq_single i]
  · simp [Matrix.diag_apply, LinearMap.toMatrix_apply, primitiveIdempotent_apply_eigenbasis hθ hb]
  · intro k _ hki
    simp [Matrix.diag_apply, LinearMap.toMatrix_apply,
      primitiveIdempotent_apply_eigenbasis hθ hb, Ne.symm hki]
  · simp

/-- An endomorphism $H$ commutes with a multiplicity-free endomorphism $A$ if and only if $H$
commutes with every primitive idempotent $E_i$ of $A$. -/
theorem commute_iff_forall_commute_primitiveIdempotent {d : ℕ} {A H : Module.End F V}
    {θ : Fin (d + 1) → F} (hθ : Function.Injective θ) {b : Module.Basis (Fin (d + 1)) F V}
    (hb : ∀ k : Fin (d + 1), A (b k) = θ k • b k) :
    Commute H A ↔ ∀ i : Fin (d + 1), Commute H (primitiveIdempotent A θ i) := by
  refine ⟨fun hcomm i ↦ ?_, fun hE ↦ ?_⟩
  · rcases (mem_adjoin_iff_exists_sum_primitiveIdempotent hθ hb).mp
        ((commute_iff_mem_adjoin hθ hb).mp hcomm.symm) with ⟨c, rfl⟩
    rw [commute_iff_eq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      primitiveIdempotent_mul_primitiveIdempotent hθ hb,
      primitiveIdempotent_mul_primitiveIdempotent hθ hb]
    by_cases hji : j = i
    · subst hji; rfl
    · simp [hji, Ne.symm hji]
  · rw [← sum_smul_primitiveIdempotent hθ hb, commute_iff_eq, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ ((hE i).smul_right (θ i)).eq

/-- An endomorphism $H$ belongs to $F[A]$ for a multiplicity-free endomorphism $A$ if and only if
$H$ commutes with every primitive idempotent $E_i$ of $A$. -/
theorem mem_adjoin_iff_forall_commute_primitiveIdempotent {d : ℕ} {A H : Module.End F V}
    {θ : Fin (d + 1) → F} (hθ : Function.Injective θ) {b : Module.Basis (Fin (d + 1)) F V}
    (hb : ∀ k : Fin (d + 1), A (b k) = θ k • b k) :
    H ∈ Algebra.adjoin F ({A} : Set (Module.End F V)) ↔
      ∀ i : Fin (d + 1), Commute H (primitiveIdempotent A θ i) := by
  rw [← commute_iff_mem_adjoin hθ hb, Commute.symm_iff,
    commute_iff_forall_commute_primitiveIdempotent hθ hb]

/-- Three-way equivalence for a multiplicity-free endomorphism $A$ with primitive idempotents
$E_0, \dots, E_d$: (1) $H \in F[A]$; (2) $H$ commutes with $A$; (3) $H$ commutes with every
$E_i$. -/
theorem mem_adjoin_singleton_tfae {d : ℕ} {A H : Module.End F V} {θ : Fin (d + 1) → F}
    (hθ : Function.Injective θ) {b : Module.Basis (Fin (d + 1)) F V}
    (hb : ∀ k : Fin (d + 1), A (b k) = θ k • b k) :
    List.TFAE [H ∈ Algebra.adjoin F ({A} : Set (Module.End F V)), Commute H A,
      ∀ i : Fin (d + 1), Commute H (primitiveIdempotent A θ i)] := by
  tfae_have 1 ↔ 2 := by rw [← commute_iff_mem_adjoin hθ hb, Commute.symm_iff]
  tfae_have 2 ↔ 3 := commute_iff_forall_commute_primitiveIdempotent hθ hb
  tfae_finish

/-- Every $F$-algebra automorphism of $\mathrm{End}_F(V)$ on a finite-dimensional $F$-vector space
$V$ is inner. -/
theorem exists_unit_conj_end [FiniteDimensional F V] (e : Module.End F V ≃ₐ[F] Module.End F V) :
    ∃ S : (Module.End F V)ˣ, ∀ X : Module.End F V,
      e X = (S : Module.End F V) * X * (↑S⁻¹ : Module.End F V) := by
  by_cases hsub : Subsingleton V
  · exact ⟨1, fun _ ↦ LinearMap.ext fun _ ↦ Subsingleton.elim _ _⟩
  · have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
    let n : ℕ := Module.finrank F V
    have : NeZero n := ⟨(Module.finrank_pos (R := F) (M := V)).ne'⟩
    have : Algebra.IsCentral F F := ⟨fun x _ ↦ ⟨x, rfl⟩⟩
    let φ := LinearMap.toMatrixAlgEquiv (Module.finBasis F V)
    let eMat := φ.symm.trans (e.trans φ)
    rcases TauCeti.exists_unit_conj_of_algEquiv F eMat with ⟨u, hu⟩
    refine ⟨Units.map φ.symm.toAlgHom.toMonoidHom u, fun X ↦ ?_⟩
    have hX : e X = φ.symm (eMat (φ X)) := by simp [eMat]
    rw [hX, hu (φ X), map_mul, map_mul, φ.symm_apply_apply]; rfl

private def conjAlgHom (S : (Module.End F V)ˣ) : Module.End F V →ₐ[F] Module.End F V where
  toFun X := (S : Module.End F V) * X * (↑S⁻¹ : Module.End F V)
  map_one' := by simp
  map_mul' X Y := by
    calc (S : Module.End F V) * (X * Y) * (↑S⁻¹ : Module.End F V)
      _ = (S : Module.End F V) * X * ((↑S⁻¹ : Module.End F V) * (S : Module.End F V)) *
            Y * (↑S⁻¹ : Module.End F V) := by simp [mul_assoc]
      _ = ((S : Module.End F V) * X * (↑S⁻¹ : Module.End F V)) *
            ((S : Module.End F V) * Y * (↑S⁻¹ : Module.End F V)) := by simp only [mul_assoc]
  map_zero' := by simp
  map_add' X Y := by simp [mul_add, add_mul]
  commutes' c := by
    rw [← Algebra.commutes (c : F) (S : Module.End F V), mul_assoc, Units.mul_inv, mul_one]

private lemma conjAlgHom_comp (S T : (Module.End F V)ˣ) :
    (conjAlgHom S).comp (conjAlgHom T) = conjAlgHom (S * T) := by
  ext X v; simp [conjAlgHom, mul_inv_rev, mul_assoc]

/-- Skolem–Noether characterization on $\mathrm{End}_F(V)$ for finite-dimensional $V$: a map
$\sigma : \mathrm{End}_F(V) \to \mathrm{End}_F(V)$ is an $F$-algebra isomorphism if and only if it
is conjugation by an invertible endomorphism $S \in \mathrm{End}_F(V)^\times$. -/
theorem exists_algEquiv_iff_exists_unit_conj [FiniteDimensional F V]
    (σ : Module.End F V → Module.End F V) :
    (∃ e : Module.End F V ≃ₐ[F] Module.End F V, ∀ X : Module.End F V, σ X = e X) ↔
      ∃ S : (Module.End F V)ˣ, ∀ X : Module.End F V,
        σ X = (S : Module.End F V) * X * (↑S⁻¹ : Module.End F V) := by
  refine ⟨fun ⟨e, hσ⟩ ↦ ?_, fun ⟨S, hS⟩ ↦ ?_⟩
  · rcases exists_unit_conj_end e with ⟨S, hS⟩
    exact ⟨S, fun X ↦ (hσ X).trans (hS X)⟩
  · refine ⟨AlgEquiv.ofAlgHom (conjAlgHom S) (conjAlgHom S⁻¹) ?_ ?_, hS⟩
    · rw [conjAlgHom_comp, mul_inv_cancel]; ext; simp [conjAlgHom]
    · rw [conjAlgHom_comp, inv_mul_cancel]; ext; simp [conjAlgHom]

end Preliminaries

open Polynomial Matrix

section DiagonalCommutant

variable {d : ℕ} {F : Type*} [Field F]

/-- A matrix $H \in \mathrm{Mat}_{d+1}(F)$ commutes with every diagonal matrix if and only if $H$
is diagonal. -/
theorem commute_forall_isDiag_iff_isDiag {H : Matrix (Fin (d + 1)) (Fin (d + 1)) F} :
    (∀ D : Matrix (Fin (d + 1)) (Fin (d + 1)) F, D.IsDiag → Commute H D) ↔ H.IsDiag := by
  classical
  refine ⟨fun h i j hij ↦ ?_, fun hH D hD ↦ ?_⟩
  · have hcomm := congr_fun (congr_fun (h (diagonal (Pi.single j 1)) (isDiag_diagonal _)).eq i) j
    rwa [mul_diagonal, diagonal_mul, Pi.single_eq_same, Pi.single_eq_of_ne hij, mul_one,
      zero_mul] at hcomm
  · rw [← hH.diagonal_diag, ← hD.diagonal_diag, commute_iff_eq, diagonal_mul_diagonal,
      diagonal_mul_diagonal]
    ext; simp [mul_comm]

/-- For an injective diagonal tuple $\theta$, a matrix $H$ commutes with $\mathrm{diag}(\theta)$ if
and only if $H$ is diagonal. -/
theorem commute_diagonal_iff_isDiag {θ : Fin (d + 1) → F} (hθ : Function.Injective θ)
    {H : Matrix (Fin (d + 1)) (Fin (d + 1)) F} :
    Commute H (diagonal θ) ↔ H.IsDiag := by
  refine ⟨fun h i j hij ↦ ?_, fun hH ↦
    commute_forall_isDiag_iff_isDiag.mpr hH (diagonal θ) (isDiag_diagonal θ)⟩
  have hcomm := congr_fun (congr_fun h.eq i) j
  rw [mul_diagonal, diagonal_mul] at hcomm
  exact (mul_eq_zero.mp (show (θ j - θ i) * H i j = 0 by linear_combination hcomm)).resolve_left
    (sub_ne_zero.mpr (hθ.ne hij.symm))

private lemma aeval_diagonal (θ : Fin (d + 1) → F) (p : Polynomial F) :
    Polynomial.aeval (diagonal θ) p = diagonal (fun k ↦ p.eval (θ k)) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp [map_add, Polynomial.eval_add, ihp, ihq, diagonal_add]
  | monomial m c =>
    have hpow : (diagonal θ) ^ m = diagonal (fun k ↦ θ k ^ m) := by
      induction m with
      | zero => simp
      | succ m ihm => rw [pow_succ, ihm, diagonal_mul_diagonal]; congr 1; ext k; rw [pow_succ]
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, hpow,
      ← diagonal_smul]
    congr 1; ext k; simp [Polynomial.eval_monomial]

/-- For an injective diagonal tuple $\theta$, a matrix $H$ lies in $F[\mathrm{diag}(\theta)]$ if
and only if $H$ commutes with $\mathrm{diag}(\theta)$. -/
theorem mem_adjoin_diagonal_iff_commute {θ : Fin (d + 1) → F} (hθ : Function.Injective θ)
    {H : Matrix (Fin (d + 1)) (Fin (d + 1)) F} :
    H ∈ Algebra.adjoin F ({diagonal θ} : Set (Matrix (Fin (d + 1)) (Fin (d + 1)) F)) ↔
      Commute H (diagonal θ) := by
  rw [commute_diagonal_iff_isDiag hθ, Algebra.adjoin_singleton_eq_range_aeval]
  refine ⟨?_, fun hH ↦ ⟨∑ i : Fin (d + 1), Polynomial.C (H i i) * lagrangePoly θ i, ?_⟩⟩
  · rintro ⟨p, rfl⟩; change (Polynomial.aeval (diagonal θ) p).IsDiag
    rw [aeval_diagonal]; exact isDiag_diagonal _
  · change Polynomial.aeval (diagonal θ) _ = H
    rw [aeval_diagonal]; conv_rhs => rw [← hH.diagonal_diag]
    congr 1; ext k; change (Polynomial.evalRingHom (θ k)) _ = H.diag k
    rw [map_sum, Finset.sum_eq_single k]
    · simp [eval_lagrangePoly hθ]
    · intro i _ hik; simp [eval_lagrangePoly hθ, hik]
    · simp

/-- For an injective diagonal tuple $\theta$, $F[\mathrm{diag}(\theta)]$ consists precisely of all
diagonal matrices. -/
theorem mem_adjoin_diagonal_iff_isDiag {θ : Fin (d + 1) → F} (hθ : Function.Injective θ)
    {H : Matrix (Fin (d + 1)) (Fin (d + 1)) F} :
    H ∈ Algebra.adjoin F ({diagonal θ} : Set (Matrix (Fin (d + 1)) (Fin (d + 1)) F)) ↔ H.IsDiag :=
  (mem_adjoin_diagonal_iff_commute hθ).trans (commute_diagonal_iff_isDiag hθ)

end DiagonalCommutant

section TridiagonalHelpers

variable {d : ℕ} {F : Type*} [Field F]

private lemma inv_diagonal_eq_of_ne_zero {n : ℕ} {s : Fin n → F} (hs : ∀ i, s i ≠ 0) :
    (diagonal s)⁻¹ = diagonal (fun i ↦ (s i)⁻¹) := by
  apply inv_eq_right_inv; rw [diagonal_mul_diagonal]
  convert diagonal_one (n := Fin n) (α := F) with i; exact mul_inv_cancel₀ (hs i)

private lemma coe_units_diag_ne_zero {n : ℕ} {S : (Matrix (Fin n) (Fin n) F)ˣ}
    (hS : (S : Matrix (Fin n) (Fin n) F).IsDiag) (i : Fin n) :
    (S : Matrix (Fin n) (Fin n) F) i i ≠ 0 := fun hi0 ↦ by
  have hmul := congr_fun (congr_fun S.val_inv i) i
  rw [← hS.diagonal_diag, diagonal_mul, diag_apply, hi0, zero_mul, one_apply_eq] at hmul
  exact zero_ne_one hmul

private lemma coe_units_inv_eq_diagonal {n : ℕ} {S : (Matrix (Fin n) (Fin n) F)ˣ}
    (hS : (S : Matrix (Fin n) (Fin n) F).IsDiag) :
    (↑S⁻¹ : Matrix (Fin n) (Fin n) F) =
      diagonal (fun i ↦ ((S : Matrix (Fin n) (Fin n) F) i i)⁻¹) := by
  calc (↑S⁻¹ : Matrix (Fin n) (Fin n) F)
    _ = (diagonal (S : Matrix (Fin n) (Fin n) F).diag)⁻¹ := by rw [coe_units_inv, hS.diagonal_diag]
    _ = diagonal (fun i ↦ ((S : Matrix (Fin n) (Fin n) F) i i)⁻¹) :=
          inv_diagonal_eq_of_ne_zero (coe_units_diag_ne_zero hS)

private noncomputable def diagonalUnit {n : ℕ} (s : Fin n → F) (hs : ∀ i, s i ≠ 0) :
    (Matrix (Fin n) (Fin n) F)ˣ where
  val := diagonal s
  inv := diagonal (fun i ↦ (s i)⁻¹)
  val_inv := by
    rw [diagonal_mul_diagonal]; convert diagonal_one (n := Fin n) (α := F) with i
    exact mul_inv_cancel₀ (hs i)
  inv_val := by
    rw [diagonal_mul_diagonal]; convert diagonal_one (n := Fin n) (α := F) with i
    exact inv_mul_cancel₀ (hs i)

private lemma fin_succ_trichotomy (i j : Fin (d + 1)) :
    i = j ∨ (∃ k : Fin d, i = k.succ ∧ j = k.castSucc) ∨
      (∃ k : Fin d, i = k.castSucc ∧ j = k.succ) ∨ ((i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) := by
  by_cases hij : i = j
  · exact Or.inl hij
  · by_cases hsub : (j : ℕ) + 1 = i
    · exact Or.inr (Or.inl ⟨⟨j, by omega⟩, Fin.ext (by simp [← hsub]), Fin.ext rfl⟩)
    · by_cases hsup : (i : ℕ) + 1 = j
      · exact Or.inr (Or.inr (Or.inl ⟨⟨i, by omega⟩, Fin.ext rfl, Fin.ext (by simp [← hsup])⟩))
      · have : (i : ℕ) ≠ j := fun h ↦ hij (Fin.ext h)
        exact Or.inr (Or.inr (Or.inr (by omega)))

/-- Every subdiagonal entry `A k.succ k.castSucc` of an irreducible tridiagonal matrix is
nonzero. -/
theorem subdiag_fin_ne_zero {A : Matrix (Fin (d + 1)) (Fin (d + 1)) F}
    (hA : A.IsIrredTridiagonal) (k : Fin d) : A k.succ k.castSucc ≠ 0 :=
  hA.subdiag_ne_zero (by simp)

/-- Every superdiagonal entry `A k.castSucc k.succ` of an irreducible tridiagonal matrix is
nonzero. -/
theorem superdiag_fin_ne_zero {A : Matrix (Fin (d + 1)) (Fin (d + 1)) F}
    (hA : A.IsIrredTridiagonal) (k : Fin d) : A k.castSucc k.succ ≠ 0 :=
  hA.superdiag_ne_zero (by simp)

/-- The difference of two tridiagonal matrices is tridiagonal. -/
theorem isTridiagonal_sub {A B : Matrix (Fin (d + 1)) (Fin (d + 1)) F}
    (hA : A.IsTridiagonal) (hB : B.IsTridiagonal) : (A - B).IsTridiagonal :=
  isTridiagonal_iff.mpr fun i j hij ↦ by
    rw [Matrix.sub_apply, isTridiagonal_iff.mp hA i j hij, isTridiagonal_iff.mp hB i j hij,
      sub_zero]

/-- Two tridiagonal matrices with matching diagonal, subdiagonal, and superdiagonal entries are
equal. -/
theorem isTridiagonal_eq_of_entries {A B : Matrix (Fin (d + 1)) (Fin (d + 1)) F}
    (hA : A.IsTridiagonal) (hB : B.IsTridiagonal) (hdiag : ∀ i, A i i = B i i)
    (hsub : ∀ k : Fin d, A k.succ k.castSucc = B k.succ k.castSucc)
    (hsup : ∀ k : Fin d, A k.castSucc k.succ = B k.castSucc k.succ) : A = B := by
  ext i j
  rcases fin_succ_trichotomy i j with rfl | ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩ | hoff
  · exact hdiag i
  · exact hsub k
  · exact hsup k
  · rw [isTridiagonal_iff.mp hA i j hoff, isTridiagonal_iff.mp hB i j hoff]

/-- A tridiagonal matrix is diagonal if and only if all subdiagonal and superdiagonal entries
vanish. -/
theorem isDiag_iff_of_isTridiagonal {X : Matrix (Fin (d + 1)) (Fin (d + 1)) F}
    (hX : X.IsTridiagonal) :
    X.IsDiag ↔
      (∀ k : Fin d, X k.succ k.castSucc = 0) ∧ (∀ k : Fin d, X k.castSucc k.succ = 0) := by
  refine ⟨fun hD ↦ ⟨fun k ↦ hD (Fin.ne_of_val_ne (by simp)),
    fun k ↦ hD (Fin.ne_of_val_ne (by simp))⟩, fun ⟨hsub, hsup⟩ i j hij ↦ ?_⟩
  rcases fin_succ_trichotomy i j with rfl | ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩ | hoff
  · exact absurd rfl hij
  · exact hsub k
  · exact hsup k
  · exact isTridiagonal_iff.mp hX i j hoff

end TridiagonalHelpers

section DiagonalEquiv

variable {d : ℕ} {F : Type*} [Field F] {A B C : Matrix (Fin (d + 1)) (Fin (d + 1)) F}

/-- Matrices $A, B \in \mathrm{Mat}_{d+1}(F)$ are *diagonally equivalent* when $B = S A S^{-1}$ for
some invertible diagonal matrix $S \in \mathrm{Mat}_{d+1}(F)^\times$. -/
def IsDiagEquiv (A B : Matrix (Fin (d + 1)) (Fin (d + 1)) F) : Prop :=
  ∃ S : (Matrix (Fin (d + 1)) (Fin (d + 1)) F)ˣ,
    (S : Matrix (Fin (d + 1)) (Fin (d + 1)) F).IsDiag ∧
      B = (S : Matrix (Fin (d + 1)) (Fin (d + 1)) F) * A *
        (↑S⁻¹ : Matrix (Fin (d + 1)) (Fin (d + 1)) F)

/-- Definitional expansion of `IsDiagEquiv`. -/
theorem isDiagEquiv_def (A B : Matrix (Fin (d + 1)) (Fin (d + 1)) F) :
    IsDiagEquiv A B ↔
      ∃ S : (Matrix (Fin (d + 1)) (Fin (d + 1)) F)ˣ,
        (S : Matrix (Fin (d + 1)) (Fin (d + 1)) F).IsDiag ∧
          B = (S : Matrix (Fin (d + 1)) (Fin (d + 1)) F) * A *
            (↑S⁻¹ : Matrix (Fin (d + 1)) (Fin (d + 1)) F) := Iff.rfl

/-- Characterization of `IsDiagEquiv` via $B = \mathrm{diag}(s) A \mathrm{diag}(s)^{-1}$ with
$s_i \neq 0$ for all $i$. -/
@[grind =]
theorem isDiagEquiv_iff_exists_diagonal :
    IsDiagEquiv A B ↔
      ∃ s : Fin (d + 1) → F, (∀ i, s i ≠ 0) ∧ B = diagonal s * A * (diagonal s)⁻¹ :=
  ⟨fun ⟨S, hS, hB⟩ ↦ ⟨(S : Matrix (Fin (d + 1)) (Fin (d + 1)) F).diag, coe_units_diag_ne_zero hS,
     by rw [hB, hS.diagonal_diag, ← coe_units_inv]⟩,
   fun ⟨s, hs, hB⟩ ↦ ⟨diagonalUnit s hs, isDiag_diagonal s, by rw [hB, coe_units_inv]; rfl⟩⟩

/-- Diagonal equivalence is reflexive. -/
@[refl]
theorem IsDiagEquiv.refl (A : Matrix (Fin (d + 1)) (Fin (d + 1)) F) : IsDiagEquiv A A :=
  ⟨1, isDiag_one, by simp⟩

/-- Diagonal equivalence is symmetric. -/
@[symm]
theorem IsDiagEquiv.symm (h : IsDiagEquiv A B) : IsDiagEquiv B A := by
  rcases h with ⟨S, hS, rfl⟩
  refine ⟨S⁻¹, coe_units_inv_eq_diagonal hS ▸ isDiag_diagonal _, ?_⟩
  simp only [inv_inv]
  calc A = ((↑S⁻¹ : Matrix _ _ F) * (S : Matrix _ _ F)) * A *
             ((↑S⁻¹ : Matrix _ _ F) * (S : Matrix _ _ F)) := by simp
    _ = (↑S⁻¹ : Matrix _ _ F) * ((S : Matrix _ _ F) * A * (↑S⁻¹ : Matrix _ _ F)) *
          (S : Matrix _ _ F) := by simp only [mul_assoc]

/-- Diagonal equivalence is transitive. -/
theorem IsDiagEquiv.trans (hAB : IsDiagEquiv A B) (hBC : IsDiagEquiv B C) : IsDiagEquiv A C := by
  rcases hAB with ⟨S, hS, rfl⟩
  rcases hBC with ⟨T, hT, rfl⟩
  refine ⟨T * S, ?_, by simp [mul_assoc]⟩
  rw [Units.val_mul, ← hT.diagonal_diag, ← hS.diagonal_diag, diagonal_mul_diagonal]
  exact isDiag_diagonal _

/-- `IsDiagEquiv` is an equivalence relation on `Matrix (Fin (d + 1)) (Fin (d + 1)) F`. -/
theorem equivalence_isDiagEquiv : Equivalence (@IsDiagEquiv d F _) :=
  ⟨IsDiagEquiv.refl, IsDiagEquiv.symm, IsDiagEquiv.trans⟩

/-- Entrywise formula $(\mathrm{diag}(s) A \mathrm{diag}(s)^{-1})_{i, j} = s_i s_j^{-1} A_{i, j}$
for nonzero diagonal entries $s$. -/
theorem diagonal_mul_mul_diagonal_inv_apply (A : Matrix (Fin (d + 1)) (Fin (d + 1)) F)
    {s : Fin (d + 1) → F} (hs : ∀ i, s i ≠ 0) (i j : Fin (d + 1)) :
    (diagonal s * A * (diagonal s)⁻¹) i j = s i * (s j)⁻¹ * A i j := by
  rw [inv_diagonal_eq_of_ne_zero hs, mul_diagonal, diagonal_mul]; ring

/-- Unit-form entrywise formula $(S A S^{-1})_{i, j} = S_{i, i} S_{j, j}^{-1} A_{i, j}$ for an
invertible diagonal matrix $S$. -/
theorem isDiag_unit_conj_apply (A : Matrix (Fin (d + 1)) (Fin (d + 1)) F)
    {S : (Matrix (Fin (d + 1)) (Fin (d + 1)) F)ˣ}
    (hS : (S : Matrix (Fin (d + 1)) (Fin (d + 1)) F).IsDiag) (i j : Fin (d + 1)) :
    ((S : Matrix (Fin (d + 1)) (Fin (d + 1)) F) * A *
      (↑S⁻¹ : Matrix (Fin (d + 1)) (Fin (d + 1)) F)) i j =
      (S : Matrix (Fin (d + 1)) (Fin (d + 1)) F) i i *
        ((S : Matrix (Fin (d + 1)) (Fin (d + 1)) F) j j)⁻¹ * A i j := by
  conv_lhs => rw [← hS.diagonal_diag]
  rw [coe_units_inv_eq_diagonal hS, mul_diagonal, diagonal_mul, diag_apply]; ring

/-- Diagonally equivalent matrices have equal diagonal entries $A_{i, i} = B_{i, i}$. -/
theorem IsDiagEquiv.diag_eq (h : IsDiagEquiv A B) (i : Fin (d + 1)) : A i i = B i i := by
  rcases isDiagEquiv_iff_exists_diagonal.mp h with ⟨s, hs, rfl⟩
  rw [diagonal_mul_mul_diagonal_inv_apply A hs i i, mul_inv_cancel₀ (hs i), one_mul]

/-- Diagonally equivalent matrices satisfy $A_{i, j} A_{j, i} = B_{i, j} B_{j, i}$ for all
$i, j$. -/
theorem IsDiagEquiv.mul_symm_entry_eq (h : IsDiagEquiv A B) (i j : Fin (d + 1)) :
    A i j * A j i = B i j * B j i := by
  rcases isDiagEquiv_iff_exists_diagonal.mp h with ⟨s, hs, rfl⟩
  rw [diagonal_mul_mul_diagonal_inv_apply A hs i j, diagonal_mul_mul_diagonal_inv_apply A hs j i]
  calc A i j * A j i = (s i * (s i)⁻¹) * (s j * (s j)⁻¹) * (A i j * A j i) := by
        rw [mul_inv_cancel₀ (hs i), mul_inv_cancel₀ (hs j), one_mul, one_mul]
    _ = s i * (s j)⁻¹ * A i j * (s j * (s i)⁻¹ * A j i) := by ring

/-- First matrix $A = [[0, 1, 2], [1, 0, 1], [2, 1, 0]]$ over $R$ of the $3 \times 3$
counterexample to the unrestricted converse of diagonal-equivalence invariants. -/
def diagEquivCounterexampleA (R : Type*) [Ring R] : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of ![![0, 1, 2], ![1, 0, 1], ![2, 1, 0]]

/-- Definitional expansion of `diagEquivCounterexampleA`. -/
theorem diagEquivCounterexampleA_def (R : Type*) [Ring R] :
    diagEquivCounterexampleA R = Matrix.of ![![0, 1, 2], ![1, 0, 1], ![2, 1, 0]] := rfl

/-- Second matrix $B = [[0, 1, 4], [1, 0, 1], [1, 1, 0]]$ over $R$ of the $3 \times 3$
counterexample to the unrestricted converse of diagonal-equivalence invariants. -/
def diagEquivCounterexampleB (R : Type*) [Ring R] : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of ![![0, 1, 4], ![1, 0, 1], ![1, 1, 0]]

/-- Definitional expansion of `diagEquivCounterexampleB`. -/
theorem diagEquivCounterexampleB_def (R : Type*) [Ring R] :
    diagEquivCounterexampleB R = Matrix.of ![![0, 1, 4], ![1, 0, 1], ![1, 1, 0]] := rfl

variable (F) in
/-- Over every field $F$, `diagEquivCounterexampleA F` and `diagEquivCounterexampleB F` agree on
all diagonal entries and all symmetric entry products $A_{i, j} A_{j, i} = B_{i, j} B_{j, i}$, yet
are not diagonally equivalent. -/
theorem diagEquivCounterexample_not_isDiagEquiv :
    (∀ i : Fin 3, diagEquivCounterexampleA F i i = diagEquivCounterexampleB F i i) ∧
      (∀ i j : Fin 3, diagEquivCounterexampleA F i j * diagEquivCounterexampleA F j i =
        diagEquivCounterexampleB F i j * diagEquivCounterexampleB F j i) ∧
      ¬ IsDiagEquiv (diagEquivCounterexampleA F) (diagEquivCounterexampleB F) := by
  refine ⟨fun i ↦ by fin_cases i <;> rfl, fun i j ↦ ?_, fun hEq ↦ ?_⟩
  · rw [diagEquivCounterexampleA_def, diagEquivCounterexampleB_def]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  · rcases isDiagEquiv_iff_exists_diagonal.mp hEq with ⟨s, hs, hB⟩
    have h01 := congr_fun (congr_fun hB 0) 1
    have h12 := congr_fun (congr_fun hB 1) 2
    have h02 := congr_fun (congr_fun hB 0) 2
    have h20 := congr_fun (congr_fun hB 2) 0
    rw [diagonal_mul_mul_diagonal_inv_apply _ hs] at h01 h12 h02 h20
    change (1 : F) = s 0 * (s 1)⁻¹ * 1 at h01
    change (1 : F) = s 1 * (s 2)⁻¹ * 1 at h12
    change (4 : F) = s 0 * (s 2)⁻¹ * 2 at h02
    change (1 : F) = s 2 * (s 0)⁻¹ * 2 at h20
    have hs1 := hs 1; have hs2 := hs 2
    have hs01 : s 0 = s 1 := by field_simp at h01; linear_combination -h01
    have hs12 : s 1 = s 2 := by field_simp at h12; linear_combination -h12
    have hs02 : s 0 = s 2 := hs01.trans hs12
    rw [hs02, mul_inv_cancel₀ hs2, one_mul] at h02 h20
    have h2 : (2 : F) = 0 := by linear_combination h02
    rw [h2] at h20
    exact one_ne_zero h20

/-- Conjugating a tridiagonal matrix by $\mathrm{diag}(s)$ ($s_i \neq 0$) preserves
tridiagonality. -/
theorem isTridiagonal_diagonal_conj (hA : A.IsTridiagonal) {s : Fin (d + 1) → F}
    (hs : ∀ i, s i ≠ 0) : (diagonal s * A * (diagonal s)⁻¹).IsTridiagonal :=
  isTridiagonal_iff.mpr fun i j hij ↦ by
    rw [diagonal_mul_mul_diagonal_inv_apply A hs i j, isTridiagonal_iff.mp hA i j hij, mul_zero]

/-- Conjugating a tridiagonal matrix $A$ by $\mathrm{diag}(s)$ ($s_i \neq 0$) yields a tridiagonal
matrix with $(i, i)$-entry $A_{i, i}$, $(k+1, k)$-entry $s_{k+1} s_k^{-1} A_{k+1, k}$, and
$(k, k+1)$-entry $s_k s_{k+1}^{-1} A_{k, k+1}$. -/
theorem isTridiagonal_and_entries_diagonal_conj (hA : A.IsTridiagonal) {s : Fin (d + 1) → F}
    (hs : ∀ i, s i ≠ 0) :
    (diagonal s * A * (diagonal s)⁻¹).IsTridiagonal ∧
      (∀ i : Fin (d + 1), (diagonal s * A * (diagonal s)⁻¹) i i = A i i) ∧
      (∀ k : Fin d, (diagonal s * A * (diagonal s)⁻¹) k.succ k.castSucc =
        s k.succ * (s k.castSucc)⁻¹ * A k.succ k.castSucc) ∧
      (∀ k : Fin d, (diagonal s * A * (diagonal s)⁻¹) k.castSucc k.succ =
        s k.castSucc * (s k.succ)⁻¹ * A k.castSucc k.succ) :=
  ⟨isTridiagonal_diagonal_conj hA hs,
   fun i ↦ by rw [diagonal_mul_mul_diagonal_inv_apply A hs i i, mul_inv_cancel₀ (hs i), one_mul],
   fun k ↦ diagonal_mul_mul_diagonal_inv_apply A hs k.succ k.castSucc,
   fun k ↦ diagonal_mul_mul_diagonal_inv_apply A hs k.castSucc k.succ⟩

/-- Conjugating an irreducible tridiagonal matrix by $\mathrm{diag}(s)$ ($s_i \neq 0$) preserves
irreducible tridiagonality. -/
theorem isIrredTridiagonal_diagonal_conj (hA : A.IsIrredTridiagonal) {s : Fin (d + 1) → F}
    (hs : ∀ i, s i ≠ 0) : (diagonal s * A * (diagonal s)⁻¹).IsIrredTridiagonal :=
  isIrredTridiagonal_iff.mpr ⟨isTridiagonal_diagonal_conj hA.isTridiagonal hs,
    fun i j hij ↦ by
      rw [diagonal_mul_mul_diagonal_inv_apply A hs i j]
      exact mul_ne_zero (mul_ne_zero (hs i) (inv_ne_zero (hs j))) (hA.superdiag_ne_zero hij),
    fun i j hij ↦ by
      rw [diagonal_mul_mul_diagonal_inv_apply A hs i j]
      exact mul_ne_zero (mul_ne_zero (hs i) (inv_ne_zero (hs j))) (hA.subdiag_ne_zero hij)⟩

/-- Diagonal equivalence preserves tridiagonality. -/
theorem IsDiagEquiv.isTridiagonal_iff (h : IsDiagEquiv A B) :
    A.IsTridiagonal ↔ B.IsTridiagonal :=
  ⟨fun hA ↦ by
     rcases isDiagEquiv_iff_exists_diagonal.mp h with ⟨s, hs, rfl⟩
     exact isTridiagonal_diagonal_conj hA hs,
   fun hB ↦ by
     rcases isDiagEquiv_iff_exists_diagonal.mp h.symm with ⟨s, hs, rfl⟩
     exact isTridiagonal_diagonal_conj hB hs⟩

/-- Diagonal equivalence preserves irreducible tridiagonality. -/
theorem IsDiagEquiv.isIrredTridiagonal_iff (h : IsDiagEquiv A B) :
    A.IsIrredTridiagonal ↔ B.IsIrredTridiagonal :=
  ⟨fun hA ↦ by
     rcases isDiagEquiv_iff_exists_diagonal.mp h with ⟨s, hs, rfl⟩
     exact isIrredTridiagonal_diagonal_conj hA hs,
   fun hB ↦ by
     rcases isDiagEquiv_iff_exists_diagonal.mp h.symm with ⟨s, hs, rfl⟩
     exact isIrredTridiagonal_diagonal_conj hB hs⟩

/-- Cumulative subdiagonal ratio
$s_i = (\prod_{m=1}^i B_{m, m-1}) / (\prod_{m=1}^i A_{m, m-1})$ conjugating $A$ to $B$. -/
def diagEquivScale (A B : Matrix (Fin (d + 1)) (Fin (d + 1)) F) (i : Fin (d + 1)) : F :=
  (∏ k ∈ Finset.univ.filter (fun k : Fin d ↦ (k : ℕ) < (i : ℕ)), B k.succ k.castSucc) /
    (∏ k ∈ Finset.univ.filter (fun k : Fin d ↦ (k : ℕ) < (i : ℕ)), A k.succ k.castSucc)

/-- Definitional expansion of `diagEquivScale`. -/
theorem diagEquivScale_def (A B : Matrix (Fin (d + 1)) (Fin (d + 1)) F) (i : Fin (d + 1)) :
    diagEquivScale A B i =
      (∏ k ∈ Finset.univ.filter (fun k : Fin d ↦ (k : ℕ) < (i : ℕ)), B k.succ k.castSucc) /
        (∏ k ∈ Finset.univ.filter (fun k : Fin d ↦ (k : ℕ) < (i : ℕ)), A k.succ k.castSucc) := rfl

/-- At index $0$, the empty subdiagonal ratio `diagEquivScale A B 0` equals $1$. -/
@[simp, grind =]
theorem diagEquivScale_zero (A B : Matrix (Fin (d + 1)) (Fin (d + 1)) F) :
    diagEquivScale A B 0 = 1 := by simp [diagEquivScale_def]

/-- Multiplicative step relation for `diagEquivScale`. -/
theorem diagEquivScale_succ (A B : Matrix (Fin (d + 1)) (Fin (d + 1)) F) (m : Fin d) :
    diagEquivScale A B m.succ =
      (B m.succ m.castSucc / A m.succ m.castSucc) * diagEquivScale A B m.castSucc := by
  have hset : Finset.univ.filter (fun k : Fin d ↦ (k : ℕ) < (m.succ : ℕ)) =
      insert m (Finset.univ.filter (fun k : Fin d ↦ (k : ℕ) < (m.castSucc : ℕ))) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.val_succ, Fin.val_castSucc]
    exact ⟨fun hk ↦ (Nat.lt_succ_iff_lt_or_eq.mp hk).elim Or.inr (fun h ↦ Or.inl (Fin.ext h)),
      fun hk ↦ hk.elim (fun h ↦ by subst h; omega) (fun h ↦ by omega)⟩
  have hmem : m ∉ Finset.univ.filter (fun k : Fin d ↦ (k : ℕ) < (m.castSucc : ℕ)) := by simp
  rw [diagEquivScale_def, diagEquivScale_def, hset, Finset.prod_insert hmem,
    Finset.prod_insert hmem, mul_div_mul_comm]

/-- For irreducible tridiagonal matrices $A$ and $B$, every `diagEquivScale A B i` is nonzero. -/
theorem diagEquivScale_ne_zero (hA : A.IsIrredTridiagonal) (hB : B.IsIrredTridiagonal)
    (i : Fin (d + 1)) : diagEquivScale A B i ≠ 0 :=
  div_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ subdiag_fin_ne_zero hB k)
    (Finset.prod_ne_zero_iff.mpr fun k _ ↦ subdiag_fin_ne_zero hA k)

/-- Explicit diagonal conjugation $B = \mathrm{diag}(s) A \mathrm{diag}(s)^{-1}$ for irreducible
tridiagonal matrices $A, B$ with equal diagonals and adjacent off-diagonal entry products, where
$s = \mathrm{diagEquivScale}\ A\ B$. -/
theorem eq_diagonal_diagEquivScale_conj (hA : A.IsIrredTridiagonal) (hB : B.IsIrredTridiagonal)
    (hdiag : ∀ i : Fin (d + 1), A i i = B i i)
    (hprod : ∀ i : Fin d,
      A i.succ i.castSucc * A i.castSucc i.succ = B i.succ i.castSucc * B i.castSucc i.succ) :
    B = diagonal (diagEquivScale A B) * A * (diagonal (diagEquivScale A B))⁻¹ := by
  have hs := diagEquivScale_ne_zero hA hB
  symm
  refine isTridiagonal_eq_of_entries (isTridiagonal_diagonal_conj hA.isTridiagonal hs)
    hB.isTridiagonal
    (fun i ↦ by rw [diagonal_mul_mul_diagonal_inv_apply A hs i i, mul_inv_cancel₀ (hs i), one_mul,
      hdiag i]) (fun k ↦ ?_) (fun k ↦ ?_)
  · have := subdiag_fin_ne_zero hA k; have := hs k.castSucc
    rw [diagonal_mul_mul_diagonal_inv_apply A hs k.succ k.castSucc, diagEquivScale_succ]
    field_simp
  · have := subdiag_fin_ne_zero hA k; have := subdiag_fin_ne_zero hB k; have := hs k.castSucc
    have hk := hprod k
    rw [diagonal_mul_mul_diagonal_inv_apply A hs k.castSucc k.succ, diagEquivScale_succ]
    field_simp; linear_combination hk

/-- Irreducible tridiagonal matrices with matching diagonals and matching adjacent off-diagonal
products are diagonally equivalent. -/
theorem isDiagEquiv_of_isIrredTridiagonal (hA : A.IsIrredTridiagonal) (hB : B.IsIrredTridiagonal)
    (hdiag : ∀ i : Fin (d + 1), A i i = B i i)
    (hprod : ∀ i : Fin d,
      A i.succ i.castSucc * A i.castSucc i.succ = B i.succ i.castSucc * B i.castSucc i.succ) :
    IsDiagEquiv A B :=
  isDiagEquiv_iff_exists_diagonal.mpr
    ⟨diagEquivScale A B, diagEquivScale_ne_zero hA hB,
      eq_diagonal_diagEquivScale_conj hA hB hdiag hprod⟩

/-- Entrywise characterization of diagonal equivalence on irreducible tridiagonal matrices. -/
theorem isDiagEquiv_iff_of_isIrredTridiagonal (hA : A.IsIrredTridiagonal)
    (hB : B.IsIrredTridiagonal) :
    IsDiagEquiv A B ↔
      (∀ i : Fin (d + 1), A i i = B i i) ∧
        (∀ i : Fin d, A i.succ i.castSucc * A i.castSucc i.succ =
          B i.succ i.castSucc * B i.castSucc i.succ) :=
  ⟨fun h ↦ ⟨h.diag_eq, fun i ↦ h.mul_symm_entry_eq i.succ i.castSucc⟩,
   fun ⟨hdiag, hprod⟩ ↦ isDiagEquiv_of_isIrredTridiagonal hA hB hdiag hprod⟩

/-- Uniform subdiagonal scaling $A_{k+1, k} = c B_{k+1, k}$ under $B = S A S^{-1}$ ($A$ irreducible
tridiagonal, $S$ invertible diagonal, $c \neq 0$) is equivalent to $S_{i, i} = c^{-i} S_{0, 0}$. -/
theorem unit_diag_eq_pow_mul_zero_iff (hA : A.IsIrredTridiagonal)
    {S : (Matrix (Fin (d + 1)) (Fin (d + 1)) F)ˣ}
    (hS : (S : Matrix (Fin (d + 1)) (Fin (d + 1)) F).IsDiag)
    (hB : B = (S : Matrix (Fin (d + 1)) (Fin (d + 1)) F) * A *
      (↑S⁻¹ : Matrix (Fin (d + 1)) (Fin (d + 1)) F)) {c : F} (hc : c ≠ 0) :
    (∀ k : Fin d, A k.succ k.castSucc = c * B k.succ k.castSucc) ↔
      ∀ i : Fin (d + 1),
        (S : Matrix (Fin (d + 1)) (Fin (d + 1)) F) i i =
          c⁻¹ ^ (i : ℕ) * (S : Matrix (Fin (d + 1)) (Fin (d + 1)) F) 0 0 := by
  refine ⟨fun h1 ⟨m, hm⟩ ↦ ?_, fun h5 k ↦ ?_⟩
  · induction m with
    | zero => simp
    | succ m ih =>
      let k : Fin d := ⟨m, by omega⟩
      have hk := h1 k
      rw [hB, isDiag_unit_conj_apply A hS k.succ k.castSucc] at hk
      have := subdiag_fin_ne_zero hA k; have := coe_units_diag_ne_zero hS k.castSucc
      have hstep : (S : Matrix (Fin (d + 1)) (Fin (d + 1)) F) k.succ k.succ =
          c⁻¹ * (S : Matrix (Fin (d + 1)) (Fin (d + 1)) F) k.castSucc k.castSucc := by
        field_simp at hk ⊢; linear_combination -hk
      have hprev : (S : Matrix (Fin (d + 1)) (Fin (d + 1)) F) k.castSucc k.castSucc =
          c⁻¹ ^ m * (S : Matrix (Fin (d + 1)) (Fin (d + 1)) F) 0 0 := ih (by omega)
      change (S : Matrix (Fin (d + 1)) (Fin (d + 1)) F) k.succ k.succ =
        c⁻¹ ^ (m + 1) * (S : Matrix (Fin (d + 1)) (Fin (d + 1)) F) 0 0
      rw [hstep, hprev, pow_succ']; ring
  · have := coe_units_diag_ne_zero hS 0
    have : c⁻¹ ^ (k : ℕ) ≠ 0 := pow_ne_zero _ (inv_ne_zero hc)
    rw [hB, isDiag_unit_conj_apply A hS k.succ k.castSucc, h5 k.succ, h5 k.castSucc]
    simp only [Fin.val_succ, Fin.val_castSucc, pow_succ']; field_simp

/-- Five-way equivalence for an irreducible tridiagonal matrix $A$ and $B = S A S^{-1}$ with $S$
invertible diagonal: (1) matching subdiagonals; (2) matching superdiagonals; (3) $A - B$ is
diagonal; (4) $A = B$; (5) $S_{i, i} = S_{0, 0}$ for all $i$. -/
theorem isDiag_conj_eq_tfae (hA : A.IsIrredTridiagonal)
    {S : (Matrix (Fin (d + 1)) (Fin (d + 1)) F)ˣ}
    (hS : (S : Matrix (Fin (d + 1)) (Fin (d + 1)) F).IsDiag)
    (hB : B = (S : Matrix (Fin (d + 1)) (Fin (d + 1)) F) * A *
      (↑S⁻¹ : Matrix (Fin (d + 1)) (Fin (d + 1)) F)) :
    List.TFAE [∀ i : Fin d, A i.succ i.castSucc = B i.succ i.castSucc,
      ∀ i : Fin d, A i.castSucc i.succ = B i.castSucc i.succ, (A - B).IsDiag, A = B,
      ∀ i : Fin (d + 1),
        (S : Matrix (Fin (d + 1)) (Fin (d + 1)) F) i i =
          (S : Matrix (Fin (d + 1)) (Fin (d + 1)) F) 0 0] := by
  have hAB : IsDiagEquiv A B := ⟨S, hS, hB⟩
  have hBirr : B.IsIrredTridiagonal := hAB.isIrredTridiagonal_iff.mp hA
  have h12 : (∀ i : Fin d, A i.succ i.castSucc = B i.succ i.castSucc) ↔
      (∀ i : Fin d, A i.castSucc i.succ = B i.castSucc i.succ) :=
    ⟨fun h1 i ↦ mul_left_cancel₀ (subdiag_fin_ne_zero hBirr i)
       (h1 i ▸ hAB.mul_symm_entry_eq i.succ i.castSucc),
     fun h2 i ↦ mul_right_cancel₀ (superdiag_fin_ne_zero hBirr i)
       (h2 i ▸ hAB.mul_symm_entry_eq i.succ i.castSucc)⟩
  have h3 : (A - B).IsDiag ↔ (∀ i : Fin d, A i.succ i.castSucc = B i.succ i.castSucc) ∧
      (∀ i : Fin d, A i.castSucc i.succ = B i.castSucc i.succ) := by
    rw [isDiag_iff_of_isTridiagonal (isTridiagonal_sub hA.isTridiagonal hBirr.isTridiagonal)]
    simp only [Matrix.sub_apply, sub_eq_zero]
  tfae_have 1 ↔ 2 := h12
  tfae_have 1 → 3 := fun h1 ↦ h3.mpr ⟨h1, h12.mp h1⟩
  tfae_have 3 → 4 := fun hD ↦ isTridiagonal_eq_of_entries hA.isTridiagonal hBirr.isTridiagonal
    hAB.diag_eq (h3.mp hD).1 (h3.mp hD).2
  tfae_have 4 → 1 := fun hEq _ ↦ by rw [hEq]
  tfae_have 1 ↔ 5 := by
    simpa using unit_diag_eq_pow_mul_zero_iff hA hS hB (one_ne_zero : (1 : F) ≠ 0)
  tfae_finish

end DiagonalEquiv

section Normalization

variable {d : ℕ} {F : Type*} [Field F] {A : Matrix (Fin (d + 1)) (Fin (d + 1)) F}

/-- An irreducible tridiagonal matrix $A \in \mathrm{Mat}_{d+1}(F)$ is *normalized* when
$A_{i, i-1} = 1$ for $1 \le i \le d$. -/
def IsNormalizedIrredTridiagonal (A : Matrix (Fin (d + 1)) (Fin (d + 1)) F) : Prop :=
  A.IsIrredTridiagonal ∧ ∀ i : Fin d, A i.succ i.castSucc = 1

/-- Definitional expansion of `IsNormalizedIrredTridiagonal`. -/
theorem isNormalizedIrredTridiagonal_def (A : Matrix (Fin (d + 1)) (Fin (d + 1)) F) :
    IsNormalizedIrredTridiagonal A ↔
      A.IsIrredTridiagonal ∧ ∀ i : Fin d, A i.succ i.castSucc = 1 := Iff.rfl

/-- Pointwise characterization of `IsNormalizedIrredTridiagonal`. -/
@[grind =]
theorem isNormalizedIrredTridiagonal_iff :
    IsNormalizedIrredTridiagonal A ↔
      A.IsIrredTridiagonal ∧ ∀ i : Fin d, A i.succ i.castSucc = 1 := Iff.rfl

/-- Every normalized irreducible tridiagonal matrix is irreducible tridiagonal. -/
theorem IsNormalizedIrredTridiagonal.isIrredTridiagonal (hA : IsNormalizedIrredTridiagonal A) :
    A.IsIrredTridiagonal := hA.1

/-- Subdiagonal entries indexed by `Fin d` equal $1$ in a normalized irreducible tridiagonal
matrix. -/
theorem IsNormalizedIrredTridiagonal.subdiag_eq_one_fin (hA : IsNormalizedIrredTridiagonal A)
    (i : Fin d) : A i.succ i.castSucc = 1 := hA.2 i

/-- Every subdiagonal entry $(i, j)$ with $j + 1 = i$ equals $1$ in a normalized irreducible
tridiagonal matrix. -/
theorem IsNormalizedIrredTridiagonal.subdiag_eq_one (hA : IsNormalizedIrredTridiagonal A)
    {i j : Fin (d + 1)} (hij : (j : ℕ) + 1 = i) : A i j = 1 := by
  let k : Fin d := ⟨j, by omega⟩
  rw [show i = k.succ from Fin.ext (by simp [k, ← hij]), show j = k.castSucc from Fin.ext rfl]
  exact hA.2 k

/-- Canonical subdiagonal-normalized tridiagonal form associated with $A \in \mathrm{Mat}_{d+1}(F)$,
with diagonal $A_{i, i}$, subdiagonal $1$, and superdiagonal $A_{i, i-1} A_{i-1, i}$. -/
def normalizeIrredTridiagonal (A : Matrix (Fin (d + 1)) (Fin (d + 1)) F) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) F :=
  Matrix.of fun i j : Fin (d + 1) ↦
    if (i : ℕ) = j then A i i else if (j : ℕ) + 1 = i then 1
    else if (i : ℕ) + 1 = j then A j i * A i j else 0

/-- Definitional expansion of `normalizeIrredTridiagonal`. -/
theorem normalizeIrredTridiagonal_def (A : Matrix (Fin (d + 1)) (Fin (d + 1)) F) :
    normalizeIrredTridiagonal A = Matrix.of fun i j : Fin (d + 1) ↦
      if (i : ℕ) = j then A i i else if (j : ℕ) + 1 = i then 1
      else if (i : ℕ) + 1 = j then A j i * A i j else 0 := rfl

/-- Diagonal entries of `normalizeIrredTridiagonal A` equal those of `A`. -/
@[simp, grind =]
theorem normalizeIrredTridiagonal_diag (A : Matrix (Fin (d + 1)) (Fin (d + 1)) F)
    (i : Fin (d + 1)) : normalizeIrredTridiagonal A i i = A i i := by
  simp [normalizeIrredTridiagonal_def]

/-- Subdiagonal entries of `normalizeIrredTridiagonal A` equal $1$. -/
@[simp, grind =]
theorem normalizeIrredTridiagonal_subdiag (A : Matrix (Fin (d + 1)) (Fin (d + 1)) F) (k : Fin d) :
    normalizeIrredTridiagonal A k.succ k.castSucc = 1 := by
  rw [normalizeIrredTridiagonal_def, of_apply]; simp only [Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> first | rfl | omega

/-- Superdiagonal entries of `normalizeIrredTridiagonal A` equal
`A k.succ k.castSucc * A k.castSucc k.succ`. -/
@[simp, grind =]
theorem normalizeIrredTridiagonal_superdiag (A : Matrix (Fin (d + 1)) (Fin (d + 1)) F) (k : Fin d) :
    normalizeIrredTridiagonal A k.castSucc k.succ = A k.succ k.castSucc * A k.castSucc k.succ := by
  rw [normalizeIrredTridiagonal_def, of_apply]; simp only [Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> first | rfl | omega

/-- For any irreducible tridiagonal matrix $A$, `normalizeIrredTridiagonal A` is normalized
irreducible tridiagonal. -/
theorem isNormalizedIrredTridiagonal_normalize (hA : A.IsIrredTridiagonal) :
    IsNormalizedIrredTridiagonal (normalizeIrredTridiagonal A) := by
  refine ⟨isIrredTridiagonal_iff.mpr ⟨isTridiagonal_iff.mpr fun i j hij ↦ ?_,
    fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩, normalizeIrredTridiagonal_subdiag A⟩
  · rw [normalizeIrredTridiagonal_def, of_apply]; split_ifs <;> first | rfl | omega
  · rcases fin_succ_trichotomy i j with rfl | ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩ | _
    · omega
    · simp only [Fin.val_succ, Fin.val_castSucc] at hij; omega
    · rw [normalizeIrredTridiagonal_superdiag]
      exact mul_ne_zero (subdiag_fin_ne_zero hA k) (superdiag_fin_ne_zero hA k)
    · omega
  · rcases fin_succ_trichotomy i j with rfl | ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩ | _
    · omega
    · rw [normalizeIrredTridiagonal_subdiag]; exact one_ne_zero
    · simp only [Fin.val_succ, Fin.val_castSucc] at hij; omega
    · omega

/-- Every irreducible tridiagonal matrix $A$ is diagonally equivalent to
`normalizeIrredTridiagonal A`. -/
theorem isDiagEquiv_normalize (hA : A.IsIrredTridiagonal) :
    IsDiagEquiv A (normalizeIrredTridiagonal A) :=
  isDiagEquiv_of_isIrredTridiagonal hA
    (isNormalizedIrredTridiagonal_normalize hA).isIrredTridiagonal (by simp) (by simp)

/-- Every irreducible tridiagonal matrix in $\mathrm{Mat}_{d+1}(F)$ is diagonally equivalent to a
unique normalized irreducible tridiagonal matrix in $\mathrm{Mat}_{d+1}(F)$. -/
theorem existsUnique_isNormalizedIrredTridiagonal_and_isDiagEquiv (hA : A.IsIrredTridiagonal) :
    ∃! B : Matrix (Fin (d + 1)) (Fin (d + 1)) F,
      IsNormalizedIrredTridiagonal B ∧ IsDiagEquiv A B := by
  refine ⟨normalizeIrredTridiagonal A,
    ⟨isNormalizedIrredTridiagonal_normalize hA, isDiagEquiv_normalize hA⟩, fun B ⟨hB, hAB⟩ ↦ ?_⟩
  rcases hAB.symm.trans (isDiagEquiv_normalize hA) with ⟨S, hS, hEq⟩
  exact ((isDiag_conj_eq_tfae hB.isIrredTridiagonal hS hEq).out 1 4).mp fun i ↦ by
    rw [hB.subdiag_eq_one_fin i, normalizeIrredTridiagonal_subdiag]

end Normalization

end Papers.arxiv_2112_13326
