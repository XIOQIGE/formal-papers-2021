module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tania Biswas, Sayantan Maity, Abhijit
   Banerjee, "On transcendental meromorphic solutions of certain types of differential
   equations", arXiv:2103.14893, https://arxiv.org/abs/2103.14893. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Nevanlinna.BorelTheorem
public import PaperLib.Analysis.Nevanlinna.MeromorphicHadamard
public import Papers.arxiv_2103_14893.Defs
public import Papers.arxiv_2103_14893.Elimination

import PaperLib.Analysis.Complex.NevanlinnaLogDeriv
import PaperLib.Analysis.Meromorphic.CodiscreteAlgebra
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Papers.arxiv_2103_14893.Growth
import Papers.arxiv_2103_14893.ZeroFiniteness
import TauCeti.RingTheory.Derivation.Wronskian.Basic

/-!
# Section 3 Integration and Structural Reductions for `arXiv:2103.14893`

Connects Clunie's lemma, Cramer elimination, Borel's exponential-combination theorem, and
Hadamard factorization to Equation (2.1), establishing:
1. Transcendence of any meromorphic solution with finitely many poles when `1 ≤ k`.
2. Nonvanishing of the `k × k` rational Wronskian determinant under `HasNonConstDistinctExps`.
3. Unconditional existence of the eliminated linear ODE of order `k` with nonvanishing top
   coefficient.
4. Finiteness of zeros and the rational-exponential normal form `f = q * exp ∘ Q`.

## Main declarations

* `Papers.arxiv_2103_14893.isTranscendental_of_satisfiesEq21`
* `Papers.arxiv_2103_14893.wronskianRatMatrix_det_ne_zero_of_nonConstDistinctExps`
* `Papers.arxiv_2103_14893.exists_cramer_ode_of_satisfiesEq21`
* `Papers.arxiv_2103_14893.finite_zeros_of_satisfiesEq21`
* `Papers.arxiv_2103_14893.exists_evalRatFunc_mul_cexp_poly_of_satisfiesEq21`

## Source correspondence

* `main.tex` (`arXiv:2103.14893`):
  - Section 3 (Lemmas 3.1--3.4): backed by `PaperLib.Analysis.Nevanlinna.Clunie`,
    `Mathlib.LinearAlgebra.Matrix.Adjugate`, `PaperLib.Analysis.Nevanlinna.BorelTheorem`, and
    `PaperLib.Analysis.Nevanlinna.MeromorphicHadamard`.
  - Section 4 initial reduction and zero-finiteness: `isTranscendental_of_satisfiesEq21`,
    `wronskianRatMatrix_det_ne_zero_of_nonConstDistinctExps`, `exists_cramer_ode_of_satisfiesEq21`,
    `finite_zeros_of_satisfiesEq21`, `exists_evalRatFunc_mul_cexp_poly_of_satisfiesEq21`.

## Formalization notes

See `README.md ## Formalization Notes` regarding Lemma 3.3 missing the degree/transcendence
hypothesis on individual exponents `g_j` (documented and proved with counterexample in
`ErrataCounterexamples.lean`).
-/

public noncomputable section

open Filter Matrix MeromorphicOn Polynomial ValueDistribution

namespace Papers.arxiv_2103_14893

private lemma evalRatFunc_finset_sum'' {ι : Type*} (s : Finset ι) (g : ι → RatFunc ℂ) :
    evalRatFunc (∑ i ∈ s, g i) =ᶠ[codiscrete ℂ] fun z ↦ ∑ i ∈ s, evalRatFunc (g i) z := by
  classical
  induction s using Finset.induction with
  | empty => filter_upwards with z; simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [evalRatFunc_add_eventuallyEq (g a) (∑ i ∈ t, g i), ih] with z h1 h2
    rw [h1, h2, Finset.sum_insert ha]

private lemma evalRatFunc_finset_prod'' {ι : Type*} (s : Finset ι) (g : ι → RatFunc ℂ) :
    evalRatFunc (∏ i ∈ s, g i) =ᶠ[codiscrete ℂ] fun z ↦ ∏ i ∈ s, evalRatFunc (g i) z := by
  classical
  induction s using Finset.induction with
  | empty => filter_upwards with z; simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    filter_upwards [evalRatFunc_mul_eventuallyEq (g a) (∏ i ∈ t, g i), ih] with z h1 h2
    rw [h1, h2, Finset.prod_insert ha]

private lemma evalRatFunc_det_eventuallyEq {n : ℕ} (M : Matrix (Fin n) (Fin n) (RatFunc ℂ)) :
    evalRatFunc M.det =ᶠ[codiscrete ℂ]
      fun z ↦ Matrix.det (Matrix.of fun i j ↦ evalRatFunc (M i j) z) := by
  have hev_term : ∀ σ : Equiv.Perm (Fin n),
      evalRatFunc (((Equiv.Perm.sign σ : ℤ) : RatFunc ℂ) * ∏ i : Fin n, M (σ i) i)
        =ᶠ[codiscrete ℂ] fun z ↦
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin n, evalRatFunc (M (σ i) i) z := fun σ ↦ by
    filter_upwards [evalRatFunc_mul_eventuallyEq ((Equiv.Perm.sign σ : ℤ) : RatFunc ℂ)
        (∏ i : Fin n, M (σ i) i),
      evalRatFunc_finset_prod'' Finset.univ (fun i ↦ M (σ i) i)] with z hm hp
    have hsign_ev : evalRatFunc ((Equiv.Perm.sign σ : ℤ) : RatFunc ℂ) z =
        ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
      · simp [hs]
      · simp [hs, evalRatFunc_neg]
    rw [hm, hsign_ev, hp]
  have hdet_eq : M.det =
      ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : RatFunc ℂ) * ∏ i : Fin n, M (σ i) i := by
    simp [Matrix.det_apply']
  rw [hdet_eq]
  filter_upwards [evalRatFunc_finset_sum'' Finset.univ (fun σ : Equiv.Perm (Fin n) ↦
      ((Equiv.Perm.sign σ : ℤ) : RatFunc ℂ) * ∏ i : Fin n, M (σ i) i),
    (eventually_all_finset (Finset.univ : Finset (Equiv.Perm (Fin n)))).mpr
      fun σ _ ↦ hev_term σ] with z hsum hterm
  rw [hsum, Matrix.det_apply']
  exact Finset.sum_congr rfl fun σ _ ↦ hterm σ (Finset.mem_univ σ)

private lemma codiscrete_mk_sum'' {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℂ)
    (hF : ∀ i, Meromorphic (F i)) :
    (TauCeti.meromorphicCodiscrete.mk (fun z ↦ ∑ i ∈ s, F i z)
      (Meromorphic.fun_sum fun i _ ↦ hF i).meromorphicOn :
        TauCeti.meromorphicCodiscrete ℂ Set.univ) =
      ∑ i ∈ s, TauCeti.meromorphicCodiscrete.mk (F i) (hF i).meromorphicOn := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact TauCeti.meromorphicCodiscrete.mk_zero
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [← ih, ← TauCeti.meromorphicCodiscrete.mk_add]
    exact TauCeti.meromorphicCodiscrete.mk_eq_mk_iff.mpr (Eventually.of_forall fun _ ↦ rfl)

private lemma codiscrete_mk_prod'' {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℂ)
    (hF : ∀ i, Meromorphic (F i)) :
    (TauCeti.meromorphicCodiscrete.mk (fun z ↦ ∏ i ∈ s, F i z)
      (Meromorphic.fun_prod fun i _ ↦ hF i).meromorphicOn :
        TauCeti.meromorphicCodiscrete ℂ Set.univ) =
      ∏ i ∈ s, TauCeti.meromorphicCodiscrete.mk (F i) (hF i).meromorphicOn := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty]; exact TauCeti.meromorphicCodiscrete.mk_one
  | insert a t ha ih =>
    simp_rw [Finset.prod_insert ha]
    rw [← ih, ← TauCeti.meromorphicCodiscrete.mk_mul]
    exact TauCeti.meromorphicCodiscrete.mk_eq_mk_iff.mpr (Eventually.of_forall fun _ ↦ rfl)

private lemma meromorphic_det'' {n : ℕ} {M : Fin n → Fin n → ℂ → ℂ}
    (hM : ∀ i j, Meromorphic (M i j)) :
    Meromorphic (fun z ↦ Matrix.det (Matrix.of fun i j ↦ M i j z)) := by
  have heq : (fun z ↦ Matrix.det (Matrix.of fun i j ↦ M i j z)) =
      fun z ↦ ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin n, M (σ i) i z := by
    ext z; simp [Matrix.det_apply']
  rw [heq]
  exact Meromorphic.fun_sum fun σ _ ↦
    (Meromorphic.const _).mul (Meromorphic.fun_prod fun i _ ↦ hM (σ i) i)

private lemma iteratedDeriv_derivation_mk'' {f : ℂ → ℂ} (hf : MeromorphicOn f Set.univ) (k : ℕ) :
    (TauCeti.meromorphicCodiscrete.derivation (𝕜 := ℂ) isOpen_univ :
        TauCeti.meromorphicCodiscrete ℂ Set.univ →
          TauCeti.meromorphicCodiscrete ℂ Set.univ)^[k]
        (TauCeti.meromorphicCodiscrete.mk f hf) =
      TauCeti.meromorphicCodiscrete.mk (iteratedDeriv k f)
        (meromorphic_iteratedDeriv (fun z ↦ hf z (Set.mem_univ z)) k).meromorphicOn := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, TauCeti.meromorphicCodiscrete.derivation_mk]
    simp_rw [iteratedDeriv_succ]

private lemma codiscrete_det_wronskian_eq'' {n : ℕ} (h : Fin n → ℂ → ℂ)
    (hm : ∀ j, Meromorphic (h j)) :
    let Φ : Fin n → TauCeti.meromorphicCodiscrete ℂ Set.univ :=
      fun j ↦ TauCeti.meromorphicCodiscrete.mk (h j) (hm j).meromorphicOn
    TauCeti.meromorphicCodiscrete.mk
      (fun z ↦ Matrix.det (Matrix.of fun i j : Fin n ↦ iteratedDeriv i.val (h j) z))
      (meromorphic_det'' fun i j ↦ meromorphic_iteratedDeriv (hm j) i.val).meromorphicOn =
        (TauCeti.meromorphicCodiscrete.derivation (𝕜 := ℂ) isOpen_univ).wronskian Φ := by
  intro Φ
  rw [Derivation.wronskian_def]
  have hdet : ∀ (M : Fin n → Fin n → ℂ → ℂ) (hM : ∀ i j, Meromorphic (M i j)),
      (TauCeti.meromorphicCodiscrete.mk (fun z ↦ Matrix.det (Matrix.of fun i j ↦ M i j z))
        (meromorphic_det'' hM).meromorphicOn : TauCeti.meromorphicCodiscrete ℂ Set.univ) =
      Matrix.det (Matrix.of fun i j ↦
        (TauCeti.meromorphicCodiscrete.mk (M i j) (hM i j).meromorphicOn :
          TauCeti.meromorphicCodiscrete ℂ Set.univ)) := by
    intro M hM
    simp only [Matrix.det_apply', Matrix.of_apply]
    rw [codiscrete_mk_sum'' Finset.univ
      (fun σ z ↦ ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin n, M (σ i) i z)
      (fun σ ↦ (Meromorphic.const _).mul (Meromorphic.fun_prod fun i _ ↦ hM (σ i) i))]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hconst : (TauCeti.meromorphicCodiscrete.mk
        (fun _ : ℂ ↦ ((Equiv.Perm.sign σ : ℤ) : ℂ))
        (analyticOnNhd_const (s := Set.univ)).meromorphicOn :
          TauCeti.meromorphicCodiscrete ℂ Set.univ) =
        ((Equiv.Perm.sign σ : ℤ) : TauCeti.meromorphicCodiscrete ℂ Set.univ) := by
      rw [TauCeti.meromorphicCodiscrete.mk_const, map_intCast]
    rw [← codiscrete_mk_prod'' Finset.univ (fun i ↦ M (σ i) i) (fun i ↦ hM (σ i) i), ← hconst,
      ← TauCeti.meromorphicCodiscrete.mk_mul]
    rfl
  rw [hdet (fun i j z ↦ iteratedDeriv i.val (h j) z)
    (fun i j ↦ meromorphic_iteratedDeriv (hm j) i.val)]
  apply congr_arg Matrix.det
  apply congr_arg Matrix.of
  funext i j
  exact (iteratedDeriv_derivation_mk'' (hm j).meromorphicOn i.val).symm

/-- Any meromorphic solution of Equation (2.1) with `1 ≤ k` and `HasNonConstDistinctExps p α` is
transcendental. -/
theorem isTranscendental_of_satisfiesEq21 {a : ℂ} {P : MvPolynomial ℕ (RatFunc ℂ)}
    {k : ℕ} (hk : 1 ≤ k) {p : Fin k → RatFunc ℂ} {α : Fin k → ℂ[X]} {n : ℕ} {f : ℂ → ℂ}
    (hRHS : HasNonConstDistinctExps p α) (hpoles : HasFinitePoles f)
    (hsat : satisfiesEq21 a P p α n f) :
    IsTranscendental f := by
  refine isTranscendental_of_finite_poles_not_isRationalFunction hpoles.meromorphic
    hpoles.finite_poles fun hrat ↦ ?_
  obtain ⟨r₀, hr₀⟩ := (isRationalFunction_def _).mp (isRationalFunction_lhsTerm a P n hrat)
  have heq : (fun z ↦ ∑ i : Fin k, evalRatFunc (p i) z * Complex.exp ((α i).eval z))
      =ᶠ[codiscrete ℂ] evalRatFunc r₀ := by
    filter_upwards [(satisfiesEq21_iff a P p α n f).mp hsat, hr₀] with z hz1 hz2
    rw [← expRatSum_def, ← hz1, ← lhsTerm_def, hz2]
  obtain ⟨hp0_ne, hα_deg, hα_diff⟩ := (hasNonConstDistinctExps_iff p α).mp hRHS
  obtain ⟨-, hp0⟩ := ratFunc_exp_poly_eq_zero_of_distinct hα_deg hα_diff heq
  exact hp0_ne ⟨0, hk⟩ (hp0 ⟨0, hk⟩)

/-- Under `HasNonConstDistinctExps p α`, the `k × k` rational Wronskian matrix
`wronskianRatMatrix p α` has nonzero determinant. -/
theorem wronskianRatMatrix_det_ne_zero_of_nonConstDistinctExps {k : ℕ}
    {p : Fin k → RatFunc ℂ} {α : Fin k → ℂ[X]} (hRHS : HasNonConstDistinctExps p α) :
    (wronskianRatMatrix p α).det ≠ 0 := by
  obtain ⟨hp_ne, hα_deg, hα_diff⟩ := (hasNonConstDistinctExps_iff p α).mp hRHS
  let g : Fin k → ℂ → ℂ := fun i z ↦ evalRatFunc (p i) z * Complex.exp ((α i).eval z)
  have hgm : ∀ i, Meromorphic (g i) := fun i ↦
    (meromorphic_evalRatFunc (p i)).mul
      (fun z ↦ ((Complex.differentiable_exp.comp (α i).differentiable).analyticAt z).meromorphicAt)
  let Φ : Fin k → TauCeti.meromorphicCodiscrete ℂ Set.univ :=
    fun i ↦ TauCeti.meromorphicCodiscrete.mk (g i) (hgm i).meromorphicOn
  have hlin : LinearIndependent ℂ Φ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hsum_cod : (fun z ↦ ∑ j : Fin k, c j * g j z) =ᶠ[codiscrete ℂ] 0 := by
      have hmk : TauCeti.meromorphicCodiscrete.mk (fun z ↦ ∑ j : Fin k, c j * g j z)
          (Meromorphic.fun_sum fun j _ ↦ (Meromorphic.const _).mul (hgm j)).meromorphicOn =
          ∑ j : Fin k, c j • Φ j := by
        rw [codiscrete_mk_sum'' Finset.univ (fun j z ↦ c j * g j z)
          (fun j ↦ (Meromorphic.const _).mul (hgm j))]
        exact Finset.sum_congr rfl fun j _ ↦
          TauCeti.meromorphicCodiscrete.mk_smul (c j) (hgm j).meromorphicOn
      rw [hc, ← TauCeti.meromorphicCodiscrete.mk_zero,
        TauCeti.meromorphicCodiscrete.mk_eq_mk_iff] at hmk
      exact hmk
    have heq : (fun z ↦ ∑ j : Fin k,
          evalRatFunc (RatFunc.C (c j) * p j) z * Complex.exp ((α j).eval z))
        =ᶠ[codiscrete ℂ] evalRatFunc 0 := by
      filter_upwards [hsum_cod,
        (eventually_all_finset (Finset.univ : Finset (Fin k))).mpr fun j _ ↦
          evalRatFunc_mul_eventuallyEq (RatFunc.C (c j)) (p j)] with z hz hm
      simp only [Pi.zero_apply] at hz
      simp only [evalRatFunc_zero]
      rw [← hz]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hm j (Finset.mem_univ j), evalRatFunc_C]
      dsimp only [g]; ring
    obtain ⟨-, hcp⟩ := ratFunc_exp_poly_eq_zero_of_distinct hα_deg hα_diff heq
    have hc_rat : RatFunc.C (c i) = 0 := (mul_eq_zero.mp (hcp i)).resolve_right (hp_ne i)
    rw [← RatFunc.C.map_zero] at hc_rat
    exact RatFunc.C_injective hc_rat
  have hwr_ne : (TauCeti.meromorphicCodiscrete.derivation (𝕜 := ℂ) isOpen_univ).wronskian Φ ≠ 0 :=
    (TauCeti.meromorphicCodiscrete.wronskian_derivation_ne_zero_iff isOpen_univ
      isConnected_univ Φ).mpr hlin
  intro hdet0
  apply hwr_ne
  rw [← codiscrete_det_wronskian_eq'' g hgm, ← TauCeti.meromorphicCodiscrete.mk_zero,
    TauCeti.meromorphicCodiscrete.mk_eq_mk_iff]
  have hder_q : ∀ q : Fin k × Fin k,
      iteratedDeriv q.1.val (g q.2) =ᶠ[codiscrete ℂ]
        fun z ↦ evalRatFunc (wronskianRatMatrix p α q.1 q.2) z * Complex.exp ((α q.2).eval z) :=
    fun q ↦ (iteratedDeriv_evalRatFunc_mul_cexp_poly_eventuallyEq q.1.val (p q.2) (α q.2)).mono
      fun z hz ↦ by simpa [wronskianRatMatrix_apply, g] using hz
  have hder_all : ∀ᶠ z in codiscrete ℂ, ∀ r j : Fin k,
      iteratedDeriv r.val (g j) z =
        evalRatFunc (wronskianRatMatrix p α r j) z * Complex.exp ((α j).eval z) :=
    ((eventually_all_finset (Finset.univ : Finset (Fin k × Fin k))).mpr
      fun q _ ↦ hder_q q).mono fun z hz r j ↦ hz (r, j) (Finset.mem_univ _)
  filter_upwards [hder_all, evalRatFunc_det_eventuallyEq (wronskianRatMatrix p α)]
    with z hdz hdetz
  have hmat : (Matrix.of fun r j : Fin k ↦ iteratedDeriv r.val (g j) z) =
      Matrix.of fun r j ↦ Complex.exp ((α j).eval z) *
        (Matrix.of fun r j ↦ evalRatFunc (wronskianRatMatrix p α r j) z) r j := by
    ext r j
    rw [Matrix.of_apply, Matrix.of_apply, Matrix.of_apply, hdz r j, mul_comm]
  rw [hmat, Matrix.det_mul_row, ← hdetz, hdet0, evalRatFunc_zero, mul_zero]

/-- Unconditional Cramer elimination for Equation (2.1) when `1 ≤ k` and
`HasNonConstDistinctExps p α`. -/
theorem exists_cramer_ode_of_satisfiesEq21 {a : ℂ} {P : MvPolynomial ℕ (RatFunc ℂ)}
    {k : ℕ} (hk : 1 ≤ k) {p : Fin k → RatFunc ℂ} {α : Fin k → ℂ[X]} {n : ℕ} {f : ℂ → ℂ}
    (hRHS : HasNonConstDistinctExps p α) (hpoles : HasFinitePoles f)
    (hsat : satisfiesEq21 a P p α n f) :
    ∃ B : Fin (k + 1) → RatFunc ℂ,
      B (Fin.last k) ≠ 0 ∧
      (fun z ↦ ∑ m : Fin (k + 1), evalRatFunc (B m) z * iteratedDeriv m.val (lhsTerm a P n f) z)
        =ᶠ[codiscrete ℂ] 0 := by
  obtain ⟨hp_ne, hα_deg, hα_diff⟩ := (hasNonConstDistinctExps_iff p α).mp hRHS
  have hf : Meromorphic f := hpoles.meromorphic
  have hlhs_m : Meromorphic (lhsTerm a P n f) := by
    rw [show lhsTerm a P n f = fun z ↦ f z ^ n + a * f z ^ (n - 2) * deriv f z +
        evalRatDiffPoly P f z from funext (lhsTerm_def a P n f)]
    exact fun z ↦ (((hf z).fun_pow n).add (((MeromorphicAt.const a z).mul
      ((hf z).fun_pow (n - 2))).mul
      (by simpa [iteratedDeriv_one] using meromorphic_iteratedDeriv hf 1 z))).add
      (meromorphic_evalRatDiffPoly P hf z)
  have hdet : (wronskianRatMatrix p α).det ≠ 0 :=
    wronskianRatMatrix_det_ne_zero_of_nonConstDistinctExps hRHS
  have hsub : ∀ (m : ℕ) (hm : k = m + 1),
      (Matrix.of fun r j : Fin m ↦
        wronskianRatMatrix p α ⟨r.val, by omega⟩ ⟨j.val + 1, by omega⟩).det ≠ 0 := by
    intro m hm
    subst hm
    let p' : Fin m → RatFunc ℂ := fun j ↦ p j.succ
    let α' : Fin m → ℂ[X] := fun j ↦ α j.succ
    have hRHS' : HasNonConstDistinctExps p' α' :=
      (hasNonConstDistinctExps_iff p' α').mpr
        ⟨fun j ↦ hp_ne j.succ, fun j ↦ hα_deg j.succ,
          fun i j hij ↦ hα_diff i.succ j.succ ((Fin.succ_injective m).ne hij)⟩
    have hmat_eq : (Matrix.of fun r j : Fin m ↦
        wronskianRatMatrix p α ⟨r.val, by omega⟩ ⟨j.val + 1, by omega⟩) =
        wronskianRatMatrix p' α' := by
      ext r j
      simp only [Matrix.of_apply, wronskianRatMatrix_apply]
      rfl
    rw [hmat_eq]
    exact wronskianRatMatrix_det_ne_zero_of_nonConstDistinctExps hRHS'
  have hsat' : lhsTerm a P n f =ᶠ[codiscrete ℂ] expRatSum p α := by
    filter_upwards [(satisfiesEq21_iff a P p α n f).mp hsat] with z hz
    rw [lhsTerm_def]
    exact hz
  exact exists_cramer_ode_of_wronskian_ne_zero hk p α hlhs_m hsat' hdet hsub

/-- Any meromorphic solution of Equation (2.1) with finitely many poles and the degree/order
bounds of Theorem 2.1 has at most finitely many zeros. -/
theorem finite_zeros_of_satisfiesEq21 {a : ℂ} {P : MvPolynomial ℕ (RatFunc ℂ)}
    {k : ℕ} (hk : 1 ≤ k) {p : Fin k → RatFunc ℂ} {α : Fin k → ℂ[X]} {n : ℕ} {f : ℂ → ℂ}
    (hRHS : HasNonConstDistinctExps p α) (hpoles : HasFinitePoles f)
    (hsat : satisfiesEq21 a P p α n f)
    (hbound : (a = 0 ∧ k + 1 ≤ n ∧ P.totalDegree ≤ n - k - 1) ∨
      (a ≠ 0 ∧ k + 4 ≤ n ∧ P.totalDegree ≤ n - k - 3)) :
    {z : ℂ | 0 < zeroMultiplicity f z}.Finite := by
  have hf_trans := isTranscendental_of_satisfiesEq21 hk hRHS hpoles hsat
  have ha0 : a = 0 → P.totalDegree < n := fun ha ↦ by
    rcases hbound with ⟨_, hk1, hdeg⟩ | ⟨hne, _⟩
    · omega
    · exact absurd ha hne
  have ha_ne : a ≠ 0 → 2 ≤ n ∧ P.totalDegree < n := fun ha ↦ by
    rcases hbound with ⟨heq, _⟩ | ⟨_, hk4, hdeg⟩
    · exact absurd heq ha
    · omega
  have hf_ord := isFiniteNevanlinnaOrder_of_satisfiesEq21 ha0 ha_ne hpoles hsat
  obtain ⟨B, hB_last, hode⟩ := exists_cramer_ode_of_satisfiesEq21 hk hRHS hpoles hsat
  exact finite_zeros_of_leading_ode hpoles.meromorphic
    hf_trans hf_ord hpoles.finite_poles hB_last hode hbound

/-- Normal-form reduction for Theorem 2.1: under the standing hypotheses and degree bounds, every
meromorphic solution with finitely many poles satisfies `f = q * exp ∘ Q` codiscretely with
nonzero `q : RatFunc ℂ` and non-constant polynomial `Q : ℂ[X]`. -/
theorem exists_evalRatFunc_mul_cexp_poly_of_satisfiesEq21 {a : ℂ}
    {P : MvPolynomial ℕ (RatFunc ℂ)} {k : ℕ} (hk : 1 ≤ k) {p : Fin k → RatFunc ℂ}
    {α : Fin k → ℂ[X]} {n : ℕ} {f : ℂ → ℂ}
    (hRHS : HasNonConstDistinctExps p α) (hpoles : HasFinitePoles f)
    (hsat : satisfiesEq21 a P p α n f)
    (hbound : (a = 0 ∧ k + 1 ≤ n ∧ P.totalDegree ≤ n - k - 1) ∨
      (a ≠ 0 ∧ k + 4 ≤ n ∧ P.totalDegree ≤ n - k - 3)) :
    ∃ (q : RatFunc ℂ) (Q : ℂ[X]),
      q ≠ 0 ∧ 1 ≤ Q.natDegree ∧
      f =ᶠ[codiscrete ℂ] fun z ↦ evalRatFunc q z * Complex.exp (Q.eval z) := by
  have hf_trans := isTranscendental_of_satisfiesEq21 hk hRHS hpoles hsat
  have ha0 : a = 0 → P.totalDegree < n := fun ha ↦ by
    rcases hbound with ⟨_, hk1, hdeg⟩ | ⟨hne, _⟩
    · omega
    · exact absurd ha hne
  have ha_ne : a ≠ 0 → 2 ≤ n ∧ P.totalDegree < n := fun ha ↦ by
    rcases hbound with ⟨heq, _⟩ | ⟨_, hk4, hdeg⟩
    · exact absurd heq ha
    · omega
  have hf_ord := isFiniteNevanlinnaOrder_of_satisfiesEq21 ha0 ha_ne hpoles hsat
  have hzeros := finite_zeros_of_satisfiesEq21 hk hRHS hpoles hsat hbound
  obtain ⟨q, Q, hq, hdeg, heq⟩ :=
    Complex.exists_eq_evalRatFunc_mul_cexp_poly_of_finite_zeros_poles hpoles.meromorphic hf_ord
      (fun h0 ↦ hf_trans.not_eventuallyEq_codiscrete_const ⟨0, h0⟩) hzeros hpoles.finite_poles
  exact ⟨q, Q, hq, hdeg hf_trans, heq⟩

end Papers.arxiv_2103_14893
