module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manik Dhar, "The Kakeya Set Conjecture for
   $\mathbb{Z}/N\mathbb{Z}$ for general $N$", arXiv:2110.14889 (v3),
   https://arxiv.org/abs/2110.14889, DOI: https://doi.org/10.19086/aic.2024.2. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Papers.arxiv_2110_14889.CyclotomicReduction
public import TauCeti.Algebra.MvPolynomial.HasseDeriv.Basic

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Coprime.Lemmas
import TauCeti.RingTheory.MvPolynomial.HasseDeriv.Taylor

/-!
# Hasse Derivatives, Hermite Interpolation, and Rich-Line Torus Decoding

Formalizes Section 3 (`body.tex:321-430`) of Manik Dhar, *"The Kakeya Set Conjecture for
$\mathbb{Z}/N\mathbb{Z}$ for general $N$"* (`arXiv:2110.14889v3`):

- Multi-index weights `multiWeight`, bounded-weight multi-index types `BoundedMultiIndex` and
  `LeMultiIndex` with exact cardinality $\binom{b + n - 1}{n}$ (`card_boundedMultiIndex`), and
  tuple-indexed multivariate Hasse derivatives `mvHasseDeriv` with multivariate Taylor expansion
  (`eval_add_eq_sum_mvHasseDeriv`, `aeval_X_add_X_eq_sum_mvHasseDeriv`).
- Monomial Hasse evaluation row vectors $U_d^{(\alpha)}(y)$ over a general commutative ring
  (`evalHasseVec`) and over cyclotomic roots on $(\mathbb{Z}/p^k\mathbb{Z})^n$ (`evalHasseTorusRow`,
  `evalHasseTorusMat`).
- Univariate vanishing-order characterization via Hasse derivatives
  (`dvd_pow_X_sub_C_iff_hasseDeriv_eval_eq_zero`), the multivariate-univariate composition chain
  rule (`exists_hasseDeriv_comp_coeffs`), and the Hermite evaluation isomorphism and interpolation
  polynomials (`hermiteEvalEquiv`, `exists_hermite_interp_polys`).
- Monomial line-shift Hasse identities (`exists_monomial_line_hasse_coeffs`), decoding of integer
  polynomials in $\overline{T}_\ell$ from Hasse evaluations along rich lines over
  $\mathbb{Z}/p^k\mathbb{Z}$ (`exists_richLine_decoding_polys`), and row-matrix decoding of the
  torus Vandermonde vector $M_{p^\ell, n}(u')$ (`exists_decoding_row_matrix`,
  `exists_decoding_subset_row_matrix`).

## Main declarations

- `multiWeight`, `BoundedMultiIndex`, `LeMultiIndex`, `card_boundedMultiIndex`
- `mvHasseDeriv`, `eval_add_eq_sum_mvHasseDeriv`, `aeval_X_add_X_eq_sum_mvHasseDeriv`
- `evalHasseVec`, `evalHasseTorusRow`, `evalHasseTorusMat`
- `dvd_pow_X_sub_C_iff_hasseDeriv_eval_eq_zero`, `exists_hasseDeriv_comp_coeffs`
- `hermiteModulus`, `hermiteEvalMap`, `hermiteEvalEquiv`, `exists_hermite_interp_polys`
- `exists_monomial_line_hasse_coeffs`, `exists_richLine_decoding_polys`,
  `exists_decoding_row_matrix`, `exists_decoding_subset_row_matrix`

## Source correspondence

- Definition 3.8 (`body.tex:321-323, 329`): `multiWeight`, `BoundedMultiIndex`, `mvHasseDeriv`,
  `eval_add_eq_sum_mvHasseDeriv`, `aeval_X_add_X_eq_sum_mvHasseDeriv`
- Definition 3.9 (`body.tex:325-327`): `evalHasseVec`, `evalHasseTorusRow`, `evalHasseTorusMat`
- Lemma 3.10 (`body.tex:331-333`):
  `dvd_pow_X_sub_C_iff_hasseDeriv_eval_eq_zero`
- Lemma 3.11 (`body.tex:339-346`): `exists_richLine_decoding_polys`
- Lemma 3.12 (`body.tex:349-354`): `exists_hasseDeriv_comp_coeffs`
- Lemma 3.13 (`body.tex:360-364`): `hermiteModulus`, `hermiteEvalMap`,
  `hermiteEvalEquiv`
- Corollary 3.14 (`body.tex:368-374`): `exists_hermite_interp_polys`
- Claim 3.15 (`body.tex:383-403`): `exists_monomial_line_hasse_coeffs`
- Corollary 3.16 (`body.tex:425-430`): `exists_decoding_row_matrix`,
  `exists_decoding_subset_row_matrix`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_14889

open Finset Matrix Polynomial
open scoped Papers.arxiv_2110_14889

section MultiIndicesAndHasse

/-- Total weight $\mathrm{wt}(\alpha) = \sum_{i=1}^n \alpha_i$ of a multi-index
$\alpha \in \mathbb{N}^n$. -/
@[nolint defsWithUnderscore]
def multiWeight {n : ℕ} (α : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, α i

theorem multiWeight_def {n : ℕ} (α : Fin n → ℕ) :
    multiWeight α = ∑ i : Fin n, α i := by
  rfl

@[simp]
theorem multiWeight_zero (n : ℕ) : multiWeight (0 : Fin n → ℕ) = 0 := by
  simp [multiWeight]

/-- Subtype of multi-indices $\alpha \in \mathbb{N}^n$ of weight strictly less than $b$. -/
@[nolint defsWithUnderscore]
abbrev BoundedMultiIndex (n b : ℕ) :=
  {α : Fin n → ℕ // multiWeight α < b}

/-- Subtype of multi-indices $\alpha \in \mathbb{N}^n$ of weight at most $w$. -/
@[nolint defsWithUnderscore]
abbrev LeMultiIndex (n w : ℕ) :=
  {α : Fin n → ℕ // multiWeight α ≤ w}

@[nolint defsWithUnderscore]
instance instFintypeBoundedMultiIndex (n b : ℕ) : Fintype (BoundedMultiIndex n b) :=
  Fintype.ofFinset (p := {α : Fin n → ℕ | multiWeight α < b})
    ((Finset.range b).biUnion (Finset.Nat.antidiagonalTuple n)) fun α ↦ by
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.Nat.mem_antidiagonalTuple,
        Set.mem_ofPred_eq, multiWeight_def]
      exact ⟨fun ⟨w, hw, hsum⟩ ↦ hsum ▸ hw, fun h ↦ ⟨∑ i, α i, h, rfl⟩⟩

@[nolint defsWithUnderscore]
instance instFintypeLeMultiIndex (n w : ℕ) : Fintype (LeMultiIndex n w) :=
  Fintype.ofEquiv (BoundedMultiIndex n (w + 1))
    { toFun := fun α ↦ ⟨α.1, Nat.lt_succ_iff.mp α.2⟩
      invFun := fun α ↦ ⟨α.1, Nat.lt_succ_iff.mpr α.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

@[simp]
theorem card_boundedMultiIndex_zero (n : ℕ) :
    Fintype.card (BoundedMultiIndex n 0) = 0 := by
  rw [Fintype.card_eq_zero_iff]
  exact ⟨fun α ↦ Nat.not_lt_zero _ α.2⟩

private def boundedMultiIndexSuccEquiv (n m : ℕ) :
    BoundedMultiIndex (n + 1) (m + 2) ≃
      BoundedMultiIndex n (m + 2) ⊕ BoundedMultiIndex (n + 1) (m + 1) where
  toFun α :=
    if h0 : α.1 0 = 0 then
      Sum.inl ⟨Fin.tail α.1, by
        have hsum : multiWeight α.1 = α.1 0 + multiWeight (Fin.tail α.1) := Fin.sum_univ_succ α.1
        have hlt := α.2
        omega⟩
    else
      Sum.inr ⟨Fin.cons (α.1 0 - 1) (Fin.tail α.1), by
        have hsum : multiWeight α.1 = α.1 0 + multiWeight (Fin.tail α.1) := Fin.sum_univ_succ α.1
        have hsum' : multiWeight (Fin.cons (α.1 0 - 1) (Fin.tail α.1)) =
            (α.1 0 - 1) + multiWeight (Fin.tail α.1) := by simp [multiWeight]
        have hlt := α.2
        omega⟩
  invFun s :=
    match s with
    | Sum.inl β =>
      ⟨Fin.cons 0 β.1, by
        have hsum : multiWeight (Fin.cons 0 β.1) = multiWeight β.1 := by simp [multiWeight]
        exact hsum.trans_lt β.2⟩
    | Sum.inr γ =>
      ⟨Fin.cons (γ.1 0 + 1) (Fin.tail γ.1), by
        have hsum : multiWeight γ.1 = γ.1 0 + multiWeight (Fin.tail γ.1) := Fin.sum_univ_succ γ.1
        have hsum' : multiWeight (Fin.cons (γ.1 0 + 1) (Fin.tail γ.1)) =
            (γ.1 0 + 1) + multiWeight (Fin.tail γ.1) := by simp [multiWeight]
        have hlt := γ.2
        omega⟩
  left_inv α := by
    by_cases h0 : α.1 0 = 0
    · simp only [h0, ↓reduceDIte]
      ext i
      refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [h0, Fin.tail]
    · simp only [h0, ↓reduceDIte]
      ext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp; omega
      · simp [Fin.tail]
  right_inv s := by
    rcases s with β | γ
    · simp
    · dsimp only
      split_ifs with h0
      · simp at h0
      · congr 1
        ext i
        refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [Fin.tail]

private lemma card_boundedMultiIndex_succ (n m : ℕ) :
    Fintype.card (BoundedMultiIndex n (m + 1)) = Nat.choose (m + n) n := by
  induction n generalizing m with
  | zero =>
    have huniq : Unique (BoundedMultiIndex 0 (m + 1)) :=
      { default := ⟨0, by simp [multiWeight]⟩
        uniq := fun α ↦ Subtype.ext (Subsingleton.elim _ _) }
    rw [@Fintype.card_unique _ huniq _, Nat.choose_zero_right]
  | succ n ihn =>
    induction m with
    | zero =>
      have huniq : Unique (BoundedMultiIndex (n + 1) 1) :=
        { default := ⟨0, by simp [multiWeight]⟩
          uniq := fun α ↦ by
            ext i
            have h0 : ∑ j : Fin (n + 1), α.1 j = 0 := Nat.lt_one_iff.mp α.2
            exact (Finset.sum_eq_zero_iff.mp h0) i (Finset.mem_univ i) }
      rw [@Fintype.card_unique _ huniq _, zero_add, Nat.choose_self]
    | succ m ihm =>
      rw [Fintype.card_congr (boundedMultiIndexSuccEquiv n m), Fintype.card_sum,
        ihn (m + 1), ihm]
      have h1 : m + 1 + n = m + n + 1 := by omega
      have h2 : m + (n + 1) = m + n + 1 := by omega
      have h3 : m + 1 + (n + 1) = m + n + 2 := by omega
      rw [h1, h2, h3]
      exact (Nat.choose_succ_succ (m + n + 1) n).symm

/-- The number of multi-indices in $\mathbb{N}^n$ of weight strictly less than $b$ ($1 \le b$) is
$\binom{b + n - 1}{n}$. -/
theorem card_boundedMultiIndex (n b : ℕ) (hb : 1 ≤ b) :
    Fintype.card (BoundedMultiIndex n b) = Nat.choose (b + n - 1) n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hb
  rw [card_boundedMultiIndex_succ]
  congr 1
  omega

/-- Multivariate Hasse derivative $f^{(\alpha)}$ indexed by a tuple $\alpha : \mathrm{Fin}\,n \to
\mathbb{N}$, wrapping `MvPolynomial.hasseDeriv`. -/
@[nolint defsWithUnderscore]
noncomputable def mvHasseDeriv {R : Type*} [CommSemiring R] {n : ℕ} (α : Fin n → ℕ) :
    MvPolynomial (Fin n) R →ₗ[R] MvPolynomial (Fin n) R :=
  MvPolynomial.hasseDeriv (Finsupp.equivFunOnFinite.symm α)

theorem mvHasseDeriv_def {R : Type*} [CommSemiring R] {n : ℕ} (α : Fin n → ℕ) :
    mvHasseDeriv (R := R) α = MvPolynomial.hasseDeriv (Finsupp.equivFunOnFinite.symm α) := by
  rfl

theorem mvHasseDeriv_apply {R : Type*} [CommSemiring R] {n : ℕ} (α : Fin n → ℕ)
    (f : MvPolynomial (Fin n) R) :
    mvHasseDeriv α f = MvPolynomial.hasseDeriv (Finsupp.equivFunOnFinite.symm α) f := by
  rfl

@[simp]
theorem mvHasseDeriv_zero {R : Type*} [CommSemiring R] {n : ℕ} (f : MvPolynomial (Fin n) R) :
    mvHasseDeriv (0 : Fin n → ℕ) f = f := by
  have h0 : Finsupp.equivFunOnFinite.symm (0 : Fin n → ℕ) = 0 := by ext; rfl
  rw [mvHasseDeriv_apply, h0, MvPolynomial.hasseDeriv_zero, LinearMap.id_apply]

theorem mvHasseDeriv_map {R S : Type*} [CommSemiring R] [CommSemiring S] {n : ℕ}
    (φ : R →+* S) (α : Fin n → ℕ) (f : MvPolynomial (Fin n) R) :
    mvHasseDeriv α (MvPolynomial.map φ f) = MvPolynomial.map φ (mvHasseDeriv α f) := by
  exact MvPolynomial.hasseDeriv_map φ (Finsupp.equivFunOnFinite.symm α) f

/-- Any Hasse derivative of weight strictly greater than $\deg f$ vanishes. -/
theorem mvHasseDeriv_eq_zero_of_totalDegree_lt {R : Type*} [CommSemiring R] {n : ℕ}
    {α : Fin n → ℕ} {f : MvPolynomial (Fin n) R} (h : f.totalDegree < multiWeight α) :
    mvHasseDeriv α f = 0 := by
  ext m
  rw [mvHasseDeriv_apply, MvPolynomial.hasseDeriv_coeff]
  change _ * f.coeff (m + Finsupp.equivFunOnFinite.symm α) = 0
  have hnotmem : m + Finsupp.equivFunOnFinite.symm α ∉ f.support := by
    intro hmem
    have hle : (m + Finsupp.equivFunOnFinite.symm α).sum (fun _ x ↦ x) ≤ f.totalDegree :=
      MvPolynomial.le_totalDegree hmem
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hle
    have hge : multiWeight α ≤ ∑ i : Fin n, (m + Finsupp.equivFunOnFinite.symm α) i :=
      Finset.sum_le_sum fun i _ ↦ Nat.le_add_left (α i) (m i)
    omega
  rw [MvPolynomial.notMem_support_iff.mp hnotmem, mul_zero]

/-- Multivariate Taylor expansion at $(x, z) \in R^n \times R^n$:
$f(x + z) = \sum_{\mathrm{wt}(\beta) < b} f^{(\beta)}(x) \prod_k z_k^{\beta_k}$ whenever
$\deg f < b$. -/
theorem eval_add_eq_sum_mvHasseDeriv {R : Type*} [CommSemiring R] {n : ℕ}
    (f : MvPolynomial (Fin n) R) (x z : Fin n → R) {b : ℕ} (hb : f.totalDegree < b) :
    MvPolynomial.eval (x + z) f =
      ∑ β : BoundedMultiIndex n b,
        MvPolynomial.eval x (mvHasseDeriv β.1 f) * ∏ k : Fin n, z k ^ β.1 k := by
  rw [MvPolynomial.eval_add_eq_finsum_hasseDeriv]
  let g : (Fin n →₀ ℕ) → R := fun d ↦
    MvPolynomial.eval x (MvPolynomial.hasseDeriv d f) * d.prod fun j k ↦ z j ^ k
  let s : Finset (Fin n →₀ ℕ) :=
    (Finset.univ : Finset (BoundedMultiIndex n b)).map
      { toFun := fun β ↦ Finsupp.equivFunOnFinite.symm β.1
        inj' := fun β₁ β₂ h ↦ Subtype.ext (Finsupp.equivFunOnFinite.symm.injective h) }
  have hsupp : Function.support g ⊆ (s : Set (Fin n →₀ ℕ)) := by
    intro d hd
    rw [Function.mem_support] at hd
    have hlt : multiWeight (Finsupp.equivFunOnFinite d) < b := by
      by_contra! hge
      have h0 := mvHasseDeriv_eq_zero_of_totalDegree_lt (α := Finsupp.equivFunOnFinite d)
        (f := f) (hb.trans_le hge)
      rw [mvHasseDeriv_apply, Equiv.symm_apply_apply] at h0
      exact hd (by simp [g, h0])
    rw [Finset.mem_coe, Finset.mem_map]
    exact ⟨⟨Finsupp.equivFunOnFinite d, hlt⟩, Finset.mem_univ _,
      Equiv.symm_apply_apply Finsupp.equivFunOnFinite d⟩
  rw [finsum_eq_sum_of_support_subset g hsupp, Finset.sum_map]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  dsimp only [g, Function.Embedding.coeFn_mk]
  rw [mvHasseDeriv_apply]
  congr 1
  exact Finsupp.prod_fintype (Finsupp.equivFunOnFinite.symm β.1)
    (fun j k ↦ z j ^ k) (fun j ↦ pow_zero (z j))

private lemma totalDegree_map_le {R S σ : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (f : MvPolynomial σ R) :
    (MvPolynomial.map φ f).totalDegree ≤ f.totalDegree :=
  Finset.sup_le fun _ hm ↦ MvPolynomial.le_totalDegree (MvPolynomial.support_map_subset φ f hm)

/-- Polynomial Taylor expansion $f(x + z) = \sum_{\mathrm{wt}(\beta) < b} f^{(\beta)}(x) z^\beta$
in $R[x_1, \dots, x_n, z_1, \dots, z_n]$ for $\deg f < b$. -/
theorem aeval_X_add_X_eq_sum_mvHasseDeriv {R : Type*} [CommSemiring R] {n : ℕ}
    (f : MvPolynomial (Fin n) R) {b : ℕ} (hb : f.totalDegree < b) :
    MvPolynomial.aeval
        (fun k : Fin n ↦ (MvPolynomial.X (Sum.inl k) + MvPolynomial.X (Sum.inr k) :
          MvPolynomial (Fin n ⊕ Fin n) R)) f =
      ∑ β : BoundedMultiIndex n b,
        MvPolynomial.rename Sum.inl (mvHasseDeriv β.1 f) *
          ∏ k : Fin n, MvPolynomial.X (Sum.inr k) ^ β.1 k := by
  let P : MvPolynomial (Fin n) (MvPolynomial (Fin n ⊕ Fin n) R) :=
    MvPolynomial.map MvPolynomial.C f
  have heval := eval_add_eq_sum_mvHasseDeriv P
    (fun k ↦ MvPolynomial.X (Sum.inl k))
    (fun k ↦ MvPolynomial.X (Sum.inr k)) ((totalDegree_map_le _ f).trans_lt hb)
  have hlhs : MvPolynomial.eval
      ((fun k ↦ MvPolynomial.X (Sum.inl k)) + fun k ↦ MvPolynomial.X (Sum.inr k)) P =
      MvPolynomial.aeval
        (fun k : Fin n ↦ MvPolynomial.X (Sum.inl k) + MvPolynomial.X (Sum.inr k)) f := by
    rw [MvPolynomial.aeval_def]
    simp [P, MvPolynomial.eval_map, Pi.add_def]
  rw [← hlhs, heval]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  congr 1
  rw [mvHasseDeriv_map, MvPolynomial.eval_map, MvPolynomial.rename_eq_aeval,
    MvPolynomial.aeval_def]
  rfl

end MultiIndicesAndHasse

section EvaluationVectors

/-- The $1 \times d^n$ monomial Hasse evaluation row vector $U_d^{(\alpha)}(y)$ over $F$, whose
column at $j \in \{0, \dots, d - 1\}^n$ is $m_j^{(\alpha)}(y)$ for $m_j = \prod_k X_k^{j_k}$. -/
@[nolint defsWithUnderscore]
noncomputable def evalHasseVec {F : Type*} [CommRing F] (n d : ℕ) (α : Fin n → ℕ)
    (y : Fin n → F) : Matrix Unit (Fin n → Fin d) F :=
  Matrix.of fun _ j ↦
    MvPolynomial.eval y (mvHasseDeriv α (∏ k : Fin n, MvPolynomial.X k ^ (j k).1))

@[simp]
theorem evalHasseVec_apply {F : Type*} [CommRing F] (n d : ℕ) (α : Fin n → ℕ)
    (y : Fin n → F) (star : Unit) (j : Fin n → Fin d) :
    evalHasseVec n d α y star j =
      MvPolynomial.eval y (mvHasseDeriv α (∏ k : Fin n, MvPolynomial.X k ^ (j k).1)) := by
  rfl

/-- Torus-indexed monomial Hasse evaluation row vector $U_{p^\ell}^{(\alpha)}(\zeta_{p^k}^x)$ with
columns indexed by $(\mathbb{Z}/p^\ell\mathbb{Z})^n$ matching `vandermondeZModRow`. -/
@[nolint defsWithUnderscore]
noncomputable def evalHasseTorusRow (p k ℓ n : ℕ) (α : Fin n → ℕ)
    (x : Fin n → ZMod (p ^ k)) : Matrix Unit (Fin n → ZMod (p ^ ℓ)) (ZetaField p k) :=
  Matrix.of fun _ v ↦
    MvPolynomial.eval (fun i ↦ zetaQPow p k (x i))
      (mvHasseDeriv α (∏ i : Fin n, MvPolynomial.X i ^ (v i).val))

@[simp]
theorem evalHasseTorusRow_apply (p k ℓ n : ℕ) (α : Fin n → ℕ)
    (x : Fin n → ZMod (p ^ k)) (star : Unit) (v : Fin n → ZMod (p ^ ℓ)) :
    evalHasseTorusRow p k ℓ n α x star v =
      MvPolynomial.eval (fun i ↦ zetaQPow p k (x i))
        (mvHasseDeriv α (∏ i : Fin n, MvPolynomial.X i ^ (v i).val)) := by
  rfl

/-- Stacked Hasse evaluation matrix $\mathcal{U}_{T, p^\ell}$ over `TQRing p k ℓ` whose row at
$(x, \alpha) \in T \times \mathrm{BoundedMultiIndex}\,n\,b$ is the constant-in-$z$ embedding of
$U_{p^\ell}^{(\alpha)}(\zeta_{p^k}^x)$. -/
@[nolint defsWithUnderscore]
noncomputable def evalHasseTorusMat (p k ℓ n b : ℕ)
    (T : Finset (Fin n → ZMod (p ^ k))) :
    Matrix (T × BoundedMultiIndex n b) (Fin n → ZMod (p ^ ℓ)) (TQRing p k ℓ) :=
  Matrix.of fun (x, α) v ↦
    algebraMap (ZetaField p k) (TQRing p k ℓ) (evalHasseTorusRow p k ℓ n α.1 x.1 () v)

@[simp]
theorem evalHasseTorusMat_apply (p k ℓ n b : ℕ) (T : Finset (Fin n → ZMod (p ^ k)))
    (x : T) (α : BoundedMultiIndex n b) (v : Fin n → ZMod (p ^ ℓ)) :
    evalHasseTorusMat p k ℓ n b T (x, α) v =
      algebraMap (ZetaField p k) (TQRing p k ℓ) (evalHasseTorusRow p k ℓ n α.1 x.1 () v) := by
  rfl

theorem evalHasseTorusMat_row_eq_map (p k ℓ n b : ℕ) (T : Finset (Fin n → ZMod (p ^ k)))
    (x : T) (α : BoundedMultiIndex n b) (v : Fin n → ZMod (p ^ ℓ)) :
    evalHasseTorusMat p k ℓ n b T (x, α) v =
      Ideal.Quotient.mk _ (Polynomial.C (evalHasseTorusRow p k ℓ n α.1 x.1 () v)) := by
  rfl

end EvaluationVectors

section HermiteInterpolation

/-- A univariate polynomial $f \in F[X]$ has all Hasse derivatives of order $< w$ vanishing at $y$
if and only if $(X - y)^w \mid f$. -/
theorem dvd_pow_X_sub_C_iff_hasseDeriv_eval_eq_zero {F : Type*} [Field F] (y : F) (w : ℕ)
    (f : F[X]) :
    (∀ j < w, (Polynomial.hasseDeriv j f).eval y = 0) ↔
      (Polynomial.X - Polynomial.C y) ^ w ∣ f := by
  have heq : Polynomial.taylorEquiv y ((Polynomial.X - Polynomial.C y) ^ w) =
      Polynomial.X ^ w := by
    rw [map_pow]
    congr 1
    change Polynomial.taylor y (Polynomial.X - Polynomial.C y) = Polynomial.X
    rw [map_sub, Polynomial.taylor_X, Polynomial.taylor_C, add_sub_cancel_right]
  have hdvd_iff : (Polynomial.X - Polynomial.C y) ^ w ∣ f ↔
      Polynomial.taylorEquiv y ((Polynomial.X - Polynomial.C y) ^ w) ∣
        Polynomial.taylorEquiv y f := by
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨Polynomial.taylorEquiv y q, map_mul _ _ _⟩
    · rintro ⟨q, hq⟩
      refine ⟨(Polynomial.taylorEquiv y).symm q, (Polynomial.taylorEquiv y).injective ?_⟩
      rw [map_mul, AlgEquiv.apply_symm_apply, hq]
  rw [hdvd_iff, heq, Polynomial.X_pow_dvd_iff]
  refine forall₂_congr fun j _ ↦ ?_
  change (Polynomial.hasseDeriv j f).eval y = 0 ↔ (Polynomial.taylor y f).coeff j = 0
  rw [Polynomial.taylor_coeff]

/-- Composition chain rule for Hasse derivatives: the $w$-th Hasse derivative of
$f(C_1(y), \dots, C_n(y))$ at $\gamma \in F$ is an $F$-linear combination (independent of $f$) of
$f^{(\alpha)}(C_1(\gamma), \dots, C_n(\gamma))$ over $\mathrm{wt}(\alpha) \le w$. -/
theorem exists_hasseDeriv_comp_coeffs {F : Type*} [Field F] (n : ℕ) (C : Fin n → F[X])
    (w : ℕ) (γ : F) :
    ∃ b : LeMultiIndex n w → F, ∀ f : MvPolynomial (Fin n) F,
      (Polynomial.hasseDeriv w (MvPolynomial.aeval C f)).eval γ =
        ∑ α : LeMultiIndex n w,
          b α * MvPolynomial.eval (fun i ↦ (C i).eval γ) (mvHasseDeriv α.1 f) := by
  let a : Fin n → F := fun i ↦ (C i).eval γ
  let δ : Fin n → F[X] := fun i ↦ Polynomial.taylor γ (C i) - Polynomial.C (a i)
  have hX_dvd : ∀ i : Fin n, Polynomial.X ∣ δ i := by
    intro i
    have h1 := (Polynomial.X_pow_dvd_iff (f := δ i) (n := 1)).mpr fun d hd ↦ by
      have hd0 : d = 0 := Nat.lt_one_iff.mp hd
      subst hd0
      simp [δ, a, Polynomial.taylor_coeff_zero]
    simpa using h1
  have hcoeff_zero : ∀ {α : Fin n → ℕ}, w < multiWeight α →
      (∏ i : Fin n, δ i ^ α i).coeff w = 0 := by
    intro α hgt
    have hdvd : Polynomial.X ^ multiWeight α ∣ ∏ i : Fin n, δ i ^ α i := by
      rw [multiWeight, ← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ pow_dvd_pow_of_dvd (hX_dvd i) (α i)
    exact (Polynomial.X_pow_dvd_iff.mp hdvd) w hgt
  have heval₂_C : ∀ g : MvPolynomial (Fin n) F,
      MvPolynomial.eval₂ Polynomial.C (fun i ↦ Polynomial.C (a i)) g =
        Polynomial.C (MvPolynomial.eval a g) := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp]
  refine ⟨fun α ↦ (∏ i : Fin n, δ i ^ α.1 i).coeff w, fun f ↦ ?_⟩
  have hcomp : Polynomial.taylor γ (MvPolynomial.aeval C f) =
      MvPolynomial.aeval (fun i ↦ Polynomial.taylor γ (C i)) f := by
    induction f using MvPolynomial.induction_on with
    | C c => simp [Polynomial.taylor_C]
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, Polynomial.taylor_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, hp]
  let B : ℕ := max (f.totalDegree + 1) (w + 1)
  have hdegf : f.totalDegree < B := by omega
  have hwB : w + 1 ≤ B := le_max_right _ _
  have htaylor : Polynomial.taylor γ (MvPolynomial.aeval C f) =
      MvPolynomial.eval ((fun i ↦ Polynomial.C (a i)) + δ)
        (MvPolynomial.map Polynomial.C f) := by
    rw [hcomp, MvPolynomial.eval_map, MvPolynomial.aeval_def]
    congr 1
    ext i
    simp [δ, Pi.add_apply]
  have hdeg_map : (MvPolynomial.map Polynomial.C f).totalDegree < B :=
    (totalDegree_map_le Polynomial.C f).trans_lt hdegf
  rw [← Polynomial.taylor_coeff, htaylor, eval_add_eq_sum_mvHasseDeriv _ _ _ hdeg_map,
    ← Polynomial.lcoeff_apply, map_sum]
  have hevalC : ∀ β : Fin n → ℕ,
      MvPolynomial.eval (fun i ↦ Polynomial.C (a i))
        (mvHasseDeriv β (MvPolynomial.map Polynomial.C f)) =
        Polynomial.C (MvPolynomial.eval a (mvHasseDeriv β f)) := by
    intro β
    rw [mvHasseDeriv_map, MvPolynomial.eval_map]
    exact heval₂_C (mvHasseDeriv β f)
  let emb : LeMultiIndex n w ↪ BoundedMultiIndex n B :=
    { toFun := fun α ↦ ⟨α.1, (Nat.lt_succ_iff.mpr α.2).trans_le hwB⟩
      inj' := fun α₁ α₂ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h) }
  let termFn : BoundedMultiIndex n B → F := fun β ↦
    Polynomial.lcoeff F w
      (MvPolynomial.eval (fun i ↦ Polynomial.C (a i))
        (mvHasseDeriv β.1 (MvPolynomial.map Polynomial.C f)) *
          ∏ k : Fin n, δ k ^ β.1 k)
  change ∑ β, termFn β = _
  refine (Finset.sum_subset (s₁ := Finset.univ.map emb) (Finset.subset_univ _)
    fun β _ hnotmem ↦ ?_).symm.trans ?_
  · have hgt : w < multiWeight β.1 := by
      by_contra! hle
      exact hnotmem (Finset.mem_map.mpr ⟨⟨β.1, hle⟩, Finset.mem_univ _, rfl⟩)
    simp only [termFn, Polynomial.lcoeff_apply, hevalC β.1, Polynomial.coeff_C_mul,
      hcoeff_zero hgt, mul_zero]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hemb : (emb α).1 = α.1 := rfl
    dsimp only [termFn]
    rw [hemb, Polynomial.lcoeff_apply, hevalC α.1, Polynomial.coeff_C_mul, mul_comm]

/-- Hermite modulus polynomial $h(X) = \prod_{i \in \iota} (X - a_i)^{m_i}$. -/
@[nolint defsWithUnderscore]
noncomputable def hermiteModulus {R ι : Type*} [CommRing R] [Fintype ι]
    (a : ι → R) (m : ι → ℕ) : R[X] :=
  ∏ i : ι, (Polynomial.X - Polynomial.C (a i)) ^ m i

theorem hermiteModulus_def {R ι : Type*} [CommRing R] [Fintype ι]
    (a : ι → R) (m : ι → ℕ) :
    hermiteModulus a m = ∏ i : ι, (Polynomial.X - Polynomial.C (a i)) ^ m i := by
  rfl

theorem hermiteModulus_monic {R ι : Type*} [CommRing R] [Fintype ι]
    (a : ι → R) (m : ι → ℕ) : (hermiteModulus a m).Monic := by
  exact Polynomial.monic_prod_of_monic _ _ fun i _ ↦ (Polynomial.monic_X_sub_C (a i)).pow (m i)

@[simp]
theorem map_hermiteModulus {R S ι : Type*} [CommRing R] [CommRing S] [Fintype ι]
    (φ : R →+* S) (a : ι → R) (m : ι → ℕ) :
    (hermiteModulus a m).map φ = hermiteModulus (fun i ↦ φ (a i)) m := by
  simp [hermiteModulus, Polynomial.map_prod]

@[simp]
theorem natDegree_hermiteModulus {R ι : Type*} [CommRing R] [Nontrivial R] [Fintype ι]
    (a : ι → R) (m : ι → ℕ) :
    (hermiteModulus a m).natDegree = ∑ i : ι, m i := by
  rw [hermiteModulus, Polynomial.natDegree_prod_of_monic _ _
    (fun i _ ↦ (Polynomial.monic_X_sub_C (a i)).pow (m i))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(Polynomial.monic_X_sub_C (a i)).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]

/-- Hasse evaluation map sending $f \bmod h(X)$ to $(f^{(j)}(a_i))_{i \in \iota, j < m_i}$. -/
@[nolint defsWithUnderscore]
noncomputable def hermiteEvalMap {F ι : Type*} [Field F] [Fintype ι]
    (a : ι → F) (m : ι → ℕ) :
    PolyQuot F (hermiteModulus a m) →ₗ[F] ((Σ i : ι, Fin (m i)) → F) :=
  ((Ideal.span ({hermiteModulus a m} : Set F[X])).restrictScalars F).liftQ
    { toFun := fun f idx ↦ (Polynomial.hasseDeriv idx.2.1 f).eval (a idx.1)
      map_add' := fun f g ↦ by ext idx; simp [Polynomial.eval_add]
      map_smul' := fun c f ↦ by ext idx; simp [Polynomial.eval_smul] }
    (by
      intro f hf
      rw [LinearMap.mem_ker]
      change f ∈ Ideal.span ({hermiteModulus a m} : Set F[X]) at hf
      rw [Ideal.mem_span_singleton] at hf
      ext ⟨i, j⟩
      have hdvd : (Polynomial.X - Polynomial.C (a i)) ^ m i ∣ f :=
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans hf
      exact (dvd_pow_X_sub_C_iff_hasseDeriv_eval_eq_zero (a i) (m i) f).mpr hdvd j.1 j.2)

@[simp]
theorem hermiteEvalMap_mk {F ι : Type*} [Field F] [Fintype ι] (a : ι → F) (m : ι → ℕ)
    (f : F[X]) (idx : Σ i : ι, Fin (m i)) :
    hermiteEvalMap a m (Ideal.Quotient.mk _ f) idx =
      (Polynomial.hasseDeriv idx.2.1 f).eval (a idx.1) := by
  rfl

private lemma hermiteEvalMap_bijective {F ι : Type*} [Field F] [Fintype ι] {a : ι → F}
    (ha : Function.Injective a) (m : ι → ℕ) :
    Function.Bijective (hermiteEvalMap a m) := by
  have hinj : Function.Injective (hermiteEvalMap a m) := by
    rw [injective_iff_map_eq_zero]
    intro q
    refine Submodule.Quotient.induction_on _ q fun f hq ↦ ?_
    have hdvd_each : ∀ i : ι, (Polynomial.X - Polynomial.C (a i)) ^ m i ∣ f := by
      intro i
      refine (dvd_pow_X_sub_C_iff_hasseDeriv_eval_eq_zero (a i) (m i) f).mp fun j hj ↦ ?_
      exact congrFun hq ⟨i, ⟨j, hj⟩⟩
    have hcop : Pairwise fun i₁ i₂ : ι ↦
        IsCoprime ((Polynomial.X - Polynomial.C (a i₁)) ^ m i₁)
          ((Polynomial.X - Polynomial.C (a i₂)) ^ m i₂) := by
      intro i₁ i₂ hne
      have hane : a i₂ - a i₁ ≠ 0 := sub_ne_zero.mpr (ha.ne hne.symm)
      have hbase : IsCoprime (Polynomial.X - Polynomial.C (a i₁))
          (Polynomial.X - Polynomial.C (a i₂)) := by
        refine ⟨Polynomial.C (a i₂ - a i₁)⁻¹, -Polynomial.C (a i₂ - a i₁)⁻¹, ?_⟩
        calc
          Polynomial.C (a i₂ - a i₁)⁻¹ * (Polynomial.X - Polynomial.C (a i₁)) +
              -Polynomial.C (a i₂ - a i₁)⁻¹ * (Polynomial.X - Polynomial.C (a i₂))
            = Polynomial.C (a i₂ - a i₁)⁻¹ * Polynomial.C (a i₂ - a i₁) := by
                rw [Polynomial.C_sub]; ring
          _ = 1 := by rw [← Polynomial.C_mul, inv_mul_cancel₀ hane, Polynomial.C_1]
      exact hbase.pow
    have hdvd_prod : hermiteModulus a m ∣ f := Fintype.prod_dvd_of_coprime hcop hdvd_each
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdvd_prod)
  by_cases hsum : ∑ i : ι, m i = 0
  · have hm0 : ∀ i : ι, m i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff.mp hsum) i (Finset.mem_univ i)
    have : IsEmpty (Σ i : ι, Fin (m i)) := ⟨fun ⟨i, j⟩ ↦ Fin.elim0 (hm0 i ▸ j)⟩
    exact ⟨hinj, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  · have hdeg : 0 < (hermiteModulus a m).natDegree := by
      rw [natDegree_hermiteModulus]; omega
    let eQ := polyEquivVec (hermiteModulus a m) hdeg
    have : FiniteDimensional F (PolyQuot F (hermiteModulus a m)) := Module.Finite.equiv eQ.symm
    have hfinrank : Module.finrank F (PolyQuot F (hermiteModulus a m)) =
        Module.finrank F ((Σ i : ι, Fin (m i)) → F) := by
      rw [eQ.finrank_eq, Module.finrank_pi, Module.finrank_pi, Fintype.card_fin,
        natDegree_hermiteModulus, Fintype.card_sigma]
      simp [Fintype.card_fin]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank).mp hinj⟩

/-- Hermite evaluation isomorphism $F[z]/\langle \prod_i (z - a_i)^{m_i} \rangle \simeq_F
F^{\sum_i m_i}$ for distinct evaluation points $a_i \in F$. -/
@[nolint defsWithUnderscore]
noncomputable def hermiteEvalEquiv {F ι : Type*} [Field F] [Fintype ι] {a : ι → F}
    (ha : Function.Injective a) (m : ι → ℕ) :
    PolyQuot F (hermiteModulus a m) ≃ₗ[F] ((Σ i : ι, Fin (m i)) → F) :=
  LinearEquiv.ofBijective (hermiteEvalMap a m) (hermiteEvalMap_bijective ha m)

@[simp]
theorem hermiteEvalEquiv_apply {F ι : Type*} [Field F] [Fintype ι] {a : ι → F}
    (ha : Function.Injective a) (m : ι → ℕ) (f : F[X]) (idx : Σ i : ι, Fin (m i)) :
    hermiteEvalEquiv ha m (Ideal.Quotient.mk _ f) idx =
      (Polynomial.hasseDeriv idx.2.1 f).eval (a idx.1) := by
  rfl

private lemma mk_modByMonic_eq {R : Type*} [CommRing R] (p g : R[X]) :
    Ideal.Quotient.mk (Ideal.span ({g} : Set R[X])) (p %ₘ g) =
      Ideal.Quotient.mk (Ideal.span ({g} : Set R[X])) p := by
  conv_rhs => rw [← Polynomial.modByMonic_add_div p g]
  rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_span_singleton.mpr ⟨p /ₘ g, rfl⟩), add_zero]

/-- Hermite interpolation polynomials $t_{i, j} \in F[z]$ of degree $< \sum_i m_i$ reconstructing
$f \bmod h(z)$ (and the exact remainder $f \bmod_{\mathrm{monic}} h$) from Hasse evaluations
$f^{(j)}(a_i)$. -/
theorem exists_hermite_interp_polys {F ι : Type*} [Field F] [Fintype ι] {a : ι → F}
    (ha : Function.Injective a) (m : ι → ℕ) :
    ∃ t : (Σ i : ι, Fin (m i)) → F[X],
      (∀ idx deg, (∑ i : ι, m i) ≤ deg → (t idx).coeff deg = 0) ∧
      (∀ f : F[X],
        ∑ idx : (Σ i : ι, Fin (m i)),
          Polynomial.C ((Polynomial.hasseDeriv idx.2.1 f).eval (a idx.1)) * t idx =
          f %ₘ hermiteModulus a m) ∧
      (∀ f : F[X],
        Ideal.Quotient.mk (Ideal.span ({hermiteModulus a m} : Set F[X]))
          (∑ idx : (Σ i : ι, Fin (m i)),
            Polynomial.C ((Polynomial.hasseDeriv idx.2.1 f).eval (a idx.1)) * t idx) =
          Ideal.Quotient.mk _ f) := by
  classical
  let h := hermiteModulus a m
  have hm_monic : h.Monic := hermiteModulus_monic a m
  have hhdeg : h.natDegree = ∑ i : ι, m i := natDegree_hermiteModulus a m
  let e := (hermiteEvalEquiv ha m).symm
  let t : (Σ i : ι, Fin (m i)) → F[X] := fun idx ↦
    ∑ d : Fin h.natDegree, Polynomial.monomial d.1 (polyRem h (e (Pi.single idx 1)) d)
  have ht_deg : ∀ idx deg, (∑ i : ι, m i) ≤ deg → (t idx).coeff deg = 0 := by
    intro idx deg hdeg
    rw [← Polynomial.lcoeff_apply, map_sum]
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    have hd := d.2
    have hd_lt : d.1 < deg := by omega
    simp [Polynomial.coeff_monomial, Nat.ne_of_lt hd_lt]
  have hrem : ∀ f : F[X],
      ∑ idx : (Σ i : ι, Fin (m i)),
        Polynomial.C ((Polynomial.hasseDeriv idx.2.1 f).eval (a idx.1)) * t idx =
        f %ₘ h := by
    intro f
    by_cases hsum0 : ∑ i : ι, m i = 0
    · have hm0 : ∀ i : ι, m i = 0 := fun i ↦
        (Finset.sum_eq_zero_iff.mp hsum0) i (Finset.mem_univ i)
      have : IsEmpty (Σ i : ι, Fin (m i)) := ⟨fun ⟨i, j⟩ ↦ Fin.elim0 (hm0 i ▸ j)⟩
      have hh1 : h = 1 := by simp [h, hermiteModulus, hm0]
      simp [hh1]
    · have hdeg_pos : 0 < h.natDegree := by omega
      let S : F[X] := ∑ idx : (Σ i : ι, Fin (m i)),
        Polynomial.C ((Polynomial.hasseDeriv idx.2.1 f).eval (a idx.1)) * t idx
      have hmk_t : ∀ idx, Ideal.Quotient.mk (Ideal.span ({h} : Set F[X])) (t idx) =
          e (Pi.single idx 1) := by
        intro idx
        rw [← polyOfVec_apply]
        exact polyOfVec_polyRem hdeg_pos (e (Pi.single idx 1))
      let v : (Σ i : ι, Fin (m i)) → F :=
        hermiteEvalEquiv ha m (Ideal.Quotient.mk (Ideal.span ({h} : Set F[X])) f)
      have he_sum : ∀ s : Finset (Σ i : ι, Fin (m i)),
          e (∑ idx ∈ s, v idx • Pi.single idx 1) =
            ∑ idx ∈ s, v idx • e (Pi.single idx 1) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert idx s hni ih =>
          rw [Finset.sum_insert hni, Finset.sum_insert hni, e.map_add, e.map_smul, ih]
      have hv_sum : (∑ idx, v idx • Pi.single idx (1 : F)) = v := by
        ext idx₀
        simp [Pi.single_apply]
      have hmk_S : Ideal.Quotient.mk (Ideal.span ({h} : Set F[X])) S =
          Ideal.Quotient.mk _ f := by
        have hstep : Ideal.Quotient.mk (Ideal.span ({h} : Set F[X])) S =
            ∑ idx, v idx • e (Pi.single idx 1) := by
          simp only [S, map_sum, map_mul]
          refine Finset.sum_congr rfl fun idx _ ↦ ?_
          rw [hmk_t idx, Algebra.smul_def]
          rfl
        rw [hstep, ← he_sum Finset.univ, hv_sum]
        exact (hermiteEvalEquiv ha m).symm_apply_apply _
      have hS_deg : S.degree < h.degree := by
        rw [Polynomial.degree_eq_natDegree hm_monic.ne_zero]
        by_cases hS0 : S = 0
        · simp [hS0]
        · rw [Polynomial.degree_eq_natDegree hS0]
          refine Nat.cast_lt.mpr ?_
          by_contra! hge
          have hcoeff0 : S.coeff S.natDegree = 0 := by
            rw [← Polynomial.lcoeff_apply, map_sum]
            refine Finset.sum_eq_zero fun idx _ ↦ ?_
            rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul,
              ht_deg idx S.natDegree (hhdeg ▸ hge), mul_zero]
          exact Polynomial.leadingCoeff_ne_zero.mpr hS0 hcoeff0
      have hS_mod : S %ₘ h = S := (Polynomial.modByMonic_eq_self_iff hm_monic).mpr hS_deg
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at hmk_S
      obtain ⟨q, hq⟩ := hmk_S
      have hmod_eq : (S - f) %ₘ h = 0 :=
        (Polynomial.modByMonic_eq_zero_iff_dvd hm_monic).mpr ⟨q, hq⟩
      rw [Polynomial.sub_modByMonic, sub_eq_zero, hS_mod] at hmod_eq
      exact hmod_eq
  refine ⟨t, ht_deg, hrem, fun f ↦ ?_⟩
  rw [hrem f]
  exact mk_modByMonic_eq f h

end HermiteInterpolation

section RichLineDecoding

/-- Parameterization $\lambda \mapsto a + \lambda u$ of an affine line in a unimodular direction
is injective. -/
theorem affineLine_param_injective {N n : ℕ} [NeZero N] (a : Fin n → ZMod N)
    {u : Fin n → ZMod N} (hu : IsUnimodular N n u) :
    Function.Injective (fun lam : ZMod N ↦ a + lam • u) := by
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  intro lam₁ lam₂ h
  have hdiff : ∀ i : Fin n, (lam₁ - lam₂) * u i = 0 := by
    intro i
    have hi := add_left_cancel (congrFun h i)
    change lam₁ * u i = lam₂ * u i at hi
    rw [sub_mul, hi, sub_self]
  have htop := (isUnimodular_iff_ideal_span_eq_top hN u).mp hu
  rw [Ideal.eq_top_iff_one, Ideal.mem_span_range_iff_exists_fun] at htop
  obtain ⟨c, hc⟩ := htop
  have hmul : lam₁ - lam₂ = 0 := by
    calc
      lam₁ - lam₂ = (lam₁ - lam₂) * 1 := (mul_one _).symm
      _ = (lam₁ - lam₂) * ∑ i : Fin n, c i * u i := by rw [hc]
      _ = ∑ i : Fin n, c i * ((lam₁ - lam₂) * u i) := by
            simp only [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 0 := by simp [hdiff]
  exact sub_eq_zero.mp hmul

/-- Canonical bijection $\mathbb{Z}/N\mathbb{Z} \simeq \{a + \lambda u \mid \lambda \in
\mathbb{Z}/N\mathbb{Z}\}$ for unimodular $u$. -/
@[nolint defsWithUnderscore]
noncomputable def affineLineEquiv {N n : ℕ} [NeZero N] (a : Fin n → ZMod N)
    {u : Fin n → ZMod N} (hu : IsUnimodular N n u) : ZMod N ≃ affineLine a u :=
  Equiv.ofBijective
    (fun lam ↦ ⟨a + lam • u, mem_affineLine_iff.mpr ⟨lam, rfl⟩⟩)
    ⟨fun lam₁ lam₂ h ↦ affineLine_param_injective a hu (congrArg Subtype.val h),
      fun ⟨_, hx⟩ ↦ by
        obtain ⟨lam, rfl⟩ := mem_affineLine_iff.mp hx
        exact ⟨lam, rfl⟩⟩

/-- Summing over `affineLine a u` for unimodular $u$ equals summing over $\lambda \in
\mathbb{Z}/N\mathbb{Z}$. -/
theorem sum_affineLine {N n : ℕ} [NeZero N] {M : Type*} [AddCommMonoid M]
    (a : Fin n → ZMod N) {u : Fin n → ZMod N} (hu : IsUnimodular N n u)
    (g : (Fin n → ZMod N) → M) :
    ∑ x ∈ affineLine a u, g x = ∑ lam : ZMod N, g (a + lam • u) := by
  rw [affineLine_def, Finset.sum_image fun _ _ _ _ h ↦ affineLine_param_injective a hu h]

private lemma zetaQPow_zero (p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) :
    zetaQPow p k 0 = 1 := by
  simpa using zetaQPow_natCast p k hk 0

private lemma zetaQPow_mul_natCast (p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k)
    (c : ZMod (p ^ k)) (m : ℕ) :
    zetaQPow p k (c * (m : ZMod (p ^ k))) = zetaQPow p k c ^ m := by
  conv_lhs => rw [← ZMod.natCast_zmod_val c, ← Nat.cast_mul]
  conv_rhs => rw [← ZMod.natCast_zmod_val c]
  rw [zetaQPow_natCast p k hk, zetaQPow_natCast p k hk, pow_mul]

private lemma zetaQPow_sum {ι : Type*} [Fintype ι] (p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k)
    (f : ι → ZMod (p ^ k)) :
    zetaQPow p k (∑ i : ι, f i) = ∏ i : ι, zetaQPow p k (f i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp [zetaQPow_zero p k hk]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, zetaQPow_add p k hk, ih]

private lemma eval_mvHasseDeriv_monomial {R : Type*} [CommRing R] {n : ℕ}
    (x : Fin n → R) (α v : Fin n → ℕ) :
    MvPolynomial.eval x (mvHasseDeriv α (∏ i : Fin n, MvPolynomial.X i ^ v i)) =
      ∏ i : Fin n, ((v i).choose (α i) : R) * x i ^ (v i - α i) := by
  let mv := Finsupp.equivFunOnFinite.symm v
  let dα := Finsupp.equivFunOnFinite.symm α
  have hmon : (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) R) ^ v i) =
      MvPolynomial.monomial mv 1 := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul]
    exact (Finsupp.prod_fintype mv
      (fun i e ↦ (MvPolynomial.X i : MvPolynomial (Fin n) R) ^ e)
      (fun i ↦ pow_zero (MvPolynomial.X i))).symm
  rw [hmon, mvHasseDeriv_apply, MvPolynomial.hasseDeriv_monomial, mul_one,
    MvPolynomial.eval_monomial]
  have hchoose : ((dα.prod fun j m ↦ (mv j).choose m : ℕ) : R) =
      ∏ i : Fin n, ((v i).choose (α i) : R) := by
    rw [Finsupp.prod_fintype dα (fun j m ↦ (mv j).choose m)
      (fun j ↦ Nat.choose_zero_right (mv j)), Nat.cast_prod]
    rfl
  have hpow : ((mv - dα).prod fun j m ↦ x j ^ m) = ∏ i : Fin n, x i ^ (v i - α i) :=
    Finsupp.prod_fintype (mv - dα) (fun j m ↦ x j ^ m) (fun j ↦ pow_zero (x j))
  rw [hchoose, hpow, ← Finset.prod_mul_distrib]

/-- Monomial line-shift Hasse identity: for fixed $w \in \mathbb{N}$ and $\lambda \in
\mathbb{Z}/p^k\mathbb{Z}$, a uniform $\mathbb{Q}(\zeta_{p^k})$-linear combination of
$m_v^{(\alpha)}(\zeta^{a + \lambda u})$ over $\mathrm{wt}(\alpha) \le w$ computes
$\zeta^{\langle a, v \rangle} (m_v \circ C)^{(w)}(\zeta^\lambda)$ for all $v \in \mathbb{N}^n$. -/
theorem exists_monomial_line_hasse_coeffs {p k ℓ n : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (hkℓ : k ≤ ℓ) (a u : Fin n → ZMod (p ^ k)) (u' : Fin n → ZMod (p ^ ℓ))
    (hu' : ∀ i : Fin n, ZMod.castHom (pow_dvd_pow p hkℓ) (ZMod (p ^ k)) (u' i) = u i)
    (w : ℕ) (lam : ZMod (p ^ k)) :
    ∃ b' : LeMultiIndex n w → ZetaField p k, ∀ v : Fin n → ℕ,
      ∑ α : LeMultiIndex n w,
        b' α * MvPolynomial.eval (fun i ↦ zetaQPow p k ((a + lam • u) i))
          (mvHasseDeriv α.1 (∏ i : Fin n, MvPolynomial.X i ^ v i)) =
        zetaQPow p k (∑ i : Fin n, a i * (v i : ZMod (p ^ k))) *
          (Polynomial.hasseDeriv w
            (Polynomial.X ^ (∑ i : Fin n, v i * (u' i).val))).eval (zetaQPow p k lam) := by
  let C : Fin n → (ZetaField p k)[X] := fun i ↦ Polynomial.X ^ (u' i).val
  obtain ⟨b, hb⟩ := exists_hasseDeriv_comp_coeffs n C w (zetaQPow p k lam)
  refine ⟨fun α ↦ zetaQPow p k (∑ i : Fin n, a i * (α.1 i : ZMod (p ^ k))) * b α, fun v ↦ ?_⟩
  let m_v : MvPolynomial (Fin n) (ZetaField p k) := ∏ i : Fin n, MvPolynomial.X i ^ v i
  have haeval_mv : MvPolynomial.aeval C m_v =
      Polynomial.X ^ (∑ i : Fin n, v i * (u' i).val) := by
    simp only [m_v, C, map_prod, map_pow, MvPolynomial.aeval_X]
    calc
      ∏ i : Fin n, ((Polynomial.X : (ZetaField p k)[X]) ^ (u' i).val) ^ v i
        = ∏ i : Fin n, Polynomial.X ^ (v i * (u' i).val) := by
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [← pow_mul, mul_comm]
      _ = Polynomial.X ^ (∑ i : Fin n, v i * (u' i).val) := Finset.prod_pow_eq_pow_sum _ _ _
  have hevalC_eq : (fun i : Fin n ↦ (C i).eval (zetaQPow p k lam)) =
      fun i ↦ zetaQPow p k ((lam • u) i) := by
    ext i
    simp only [C, Polynomial.eval_pow, Polynomial.eval_X, Pi.smul_apply, smul_eq_mul]
    rw [← zetaQPow_mul_natCast p k hk lam (u' i).val]
    congr 1
    have hcast : ((u' i).val : ZMod (p ^ k)) = u i := by
      rw [← hu' i]
      conv_rhs => rw [← ZMod.natCast_zmod_val (u' i)]
      exact (map_natCast (ZMod.castHom (pow_dvd_pow p hkℓ) (ZMod (p ^ k))) (u' i).val).symm
    rw [hcast]
  have hshift : ∀ α : Fin n → ℕ,
      zetaQPow p k (∑ i : Fin n, a i * (α i : ZMod (p ^ k))) *
        MvPolynomial.eval (fun i ↦ zetaQPow p k ((a + lam • u) i)) (mvHasseDeriv α m_v) =
      zetaQPow p k (∑ i : Fin n, a i * (v i : ZMod (p ^ k))) *
        MvPolynomial.eval (fun i ↦ zetaQPow p k ((lam • u) i)) (mvHasseDeriv α m_v) := by
    intro α
    rw [eval_mvHasseDeriv_monomial, eval_mvHasseDeriv_monomial,
      zetaQPow_sum p k hk, zetaQPow_sum p k hk, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases hle : α i ≤ v i
    · rw [Pi.add_apply, zetaQPow_add p k hk, mul_pow,
        zetaQPow_mul_natCast p k hk (a i) (α i),
        zetaQPow_mul_natCast p k hk (a i) (v i)]
      have hpow_add : zetaQPow p k (a i) ^ α i * zetaQPow p k (a i) ^ (v i - α i) =
          zetaQPow p k (a i) ^ v i := by
        rw [← pow_add, Nat.add_sub_of_le hle]
      calc
        zetaQPow p k (a i) ^ α i *
            (((v i).choose (α i) : ZetaField p k) *
              (zetaQPow p k (a i) ^ (v i - α i) * zetaQPow p k ((lam • u) i) ^ (v i - α i)))
          = (zetaQPow p k (a i) ^ α i * zetaQPow p k (a i) ^ (v i - α i)) *
              (((v i).choose (α i) : ZetaField p k) *
                zetaQPow p k ((lam • u) i) ^ (v i - α i)) := by ring
        _ = zetaQPow p k (a i) ^ v i *
              (((v i).choose (α i) : ZetaField p k) *
                zetaQPow p k ((lam • u) i) ^ (v i - α i)) := by rw [hpow_add]
    · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hle)]
  calc
    ∑ α : LeMultiIndex n w,
        (zetaQPow p k (∑ i : Fin n, a i * (α.1 i : ZMod (p ^ k))) * b α) *
          MvPolynomial.eval (fun i ↦ zetaQPow p k ((a + lam • u) i)) (mvHasseDeriv α.1 m_v)
      = ∑ α : LeMultiIndex n w,
          b α * (zetaQPow p k (∑ i : Fin n, a i * (α.1 i : ZMod (p ^ k))) *
            MvPolynomial.eval (fun i ↦ zetaQPow p k ((a + lam • u) i))
              (mvHasseDeriv α.1 m_v)) := Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ α : LeMultiIndex n w,
          b α * (zetaQPow p k (∑ i : Fin n, a i * (v i : ZMod (p ^ k))) *
            MvPolynomial.eval (fun i ↦ zetaQPow p k ((lam • u) i))
              (mvHasseDeriv α.1 m_v)) := Finset.sum_congr rfl fun α _ ↦ by rw [hshift α.1]
    _ = zetaQPow p k (∑ i : Fin n, a i * (v i : ZMod (p ^ k))) *
          ∑ α : LeMultiIndex n w,
            b α * MvPolynomial.eval (fun i ↦ (C i).eval (zetaQPow p k lam))
              (mvHasseDeriv α.1 m_v) := by
          rw [hevalC_eq, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = zetaQPow p k (∑ i : Fin n, a i * (v i : ZMod (p ^ k))) *
          (Polynomial.hasseDeriv w
            (Polynomial.X ^ (∑ i : Fin n, v i * (u' i).val))).eval (zetaQPow p k lam) := by
          rw [← hb m_v, haeval_mv]

private lemma exists_le_and_sum_eq {ι : Type*} [Fintype ι] (f : ι → ℕ) (M : ℕ)
    (hM : M ≤ ∑ i : ι, f i) :
    ∃ g : ι → ℕ, (∀ i : ι, g i ≤ f i) ∧ ∑ i : ι, g i = M := by
  classical
  induction M with
  | zero => exact ⟨fun _ ↦ 0, fun _ ↦ Nat.zero_le _, by simp⟩
  | succ M ih =>
    obtain ⟨g, hgle, hgsum⟩ := ih (Nat.le_of_succ_le hM)
    have hex : ∃ i₀ : ι, g i₀ < f i₀ := by
      by_contra! hall
      have heq : ∑ i : ι, g i = ∑ i : ι, f i :=
        Finset.sum_congr rfl fun i _ ↦ le_antisymm (hgle i) (hall i)
      omega
    obtain ⟨i₀, hi₀⟩ := hex
    refine ⟨Function.update g i₀ (g i₀ + 1), fun i ↦ ?_, ?_⟩
    · by_cases hi : i = i₀
      · subst hi; simp [hi₀]
      · simp [hi, hgle i]
    · rw [Finset.sum_update_of_mem (Finset.mem_univ i₀), Finset.sdiff_singleton_eq_erase]
      rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ i₀)] at hgsum
      omega

private lemma zPowSubOne_ZMod_eq (p ℓ : ℕ) [hp : Fact p.Prime] :
    zPowSubOne (ZMod p) p ℓ = Polynomial.X ^ (p ^ ℓ) - 1 := by
  let g := zPowSubOne (ZMod p) p ℓ
  let f : (ZMod p)[X] := Polynomial.X ^ (p ^ ℓ) - 1
  have hg_monic : g.Monic := zPowSubOne_monic (ZMod p) hp.out.pos ℓ
  have hg_deg : g.natDegree = p ^ ℓ := natDegree_zPowSubOne (ZMod p) hp.out.pos ℓ
  have hf_monic : f.Monic :=
    Polynomial.monic_X_pow_sub_C (1 : ZMod p) (Nat.ne_of_gt (Nat.pow_pos hp.out.pos))
  have hf_deg : f.natDegree = p ^ ℓ := by
    simpa [f] using Polynomial.natDegree_X_pow_sub_C (n := p ^ ℓ) (a := (1 : ZMod p))
  have hmk := tBarZPow_nat p ℓ (p ^ ℓ)
  rw [ZMod.natCast_self, ZMod.val_zero, pow_zero] at hmk
  have hdvd : g ∣ f := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
    change Ideal.Quotient.mk _ (Polynomial.X ^ (p ^ ℓ) - 1) = 0
    rw [map_sub, hmk, map_one, sub_self]
  have hd_deg : (f - g).degree < g.degree := by
    rw [Polynomial.degree_eq_natDegree hg_monic.ne_zero]
    by_cases hd0 : f - g = 0
    · simp [hd0]
    · rw [Polynomial.degree_eq_natDegree hd0]
      refine Nat.cast_lt.mpr ?_
      by_contra! hge
      have hcoeff0 : (f - g).coeff (f - g).natDegree = 0 := by
        rw [Polynomial.coeff_sub]
        rcases eq_or_lt_of_le (hg_deg ▸ hge) with heq | hgt
        · rw [← heq]
          have hcf : f.coeff (p ^ ℓ) = 1 := by rw [← hf_deg]; exact hf_monic.leadingCoeff
          have hcg : g.coeff (p ^ ℓ) = 1 := by rw [← hg_deg]; exact hg_monic.leadingCoeff
          rw [hcf, hcg, sub_self]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hf_deg.trans_lt hgt),
            Polynomial.coeff_eq_zero_of_natDegree_lt (hg_deg.trans_lt hgt), sub_self]
      exact Polynomial.leadingCoeff_ne_zero.mpr hd0 hcoeff0
  have hmod0 : (f - g) %ₘ g = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd hg_monic).mpr (dvd_sub hdvd dvd_rfl)
  have hself : (f - g) %ₘ g = f - g := (Polynomial.modByMonic_eq_self_iff hg_monic).mpr hd_deg
  exact (sub_eq_zero.mp (hself.symm.trans hmod0)).symm

/-- Decoding $f(z^{u'}) \in \overline{T}_\ell$ for every $f \in \mathbb{Z}[X_1, \dots, X_n]$ from
Hasse evaluations of weight $< \pi(x)$ along a rich line $L = \{a + \lambda u\}$ with
$\sum_{x \in L} \pi(x) \ge p^\ell$. -/
theorem exists_richLine_decoding_polys {p k ℓ n : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (hkℓ : k ≤ ℓ) (a u : Fin n → ZMod (p ^ k)) (hu : IsUnimodular (p ^ k) n u)
    (u' : Fin n → ZMod (p ^ ℓ))
    (hu' : ∀ i : Fin n, ZMod.castHom (pow_dvd_pow p hkℓ) (ZMod (p ^ k)) (u' i) = u i)
    (π : (Fin n → ZMod (p ^ k)) → ℕ)
    (hπ : p ^ ℓ ≤ ∑ x ∈ affineLine a u, π x) :
    ∃ c : (Σ lam : ZMod (p ^ k), BoundedMultiIndex n (π (a + lam • u))) →
        (ZetaField p k)[X],
      ∀ f : MvPolynomial (Fin n) ℤ,
        ∃ P_Z : (ZetaRing p k)[X],
          P_Z.map (zetaRingToField p k) =
            (∑ idx, c idx * Polynomial.C
              (MvPolynomial.eval (fun i ↦ zetaQPow p k ((a + idx.1 • u) i))
                (mvHasseDeriv idx.2.1
                  (MvPolynomial.map (Int.castRingHom (ZetaField p k)) f)))) ∧
          psiTRing p k ℓ hk (Ideal.Quotient.mk _ P_Z) =
            MvPolynomial.aeval
              (fun i ↦ (Ideal.Quotient.mk _ (Polynomial.X ^ (u' i).val) : TBar p ℓ)) f := by
  classical
  rw [sum_affineLine a hu] at hπ
  obtain ⟨πtilde, hπle, hπsum⟩ := exists_le_and_sum_eq (fun lam ↦ π (a + lam • u)) (p ^ ℓ) hπ
  let hZ : (ZetaRing p k)[X] := hermiteModulus (zetaZPow p k) πtilde
  have hhZ_monic : hZ.Monic := hermiteModulus_monic (zetaZPow p k) πtilde
  have hhZ_field : hZ.map (zetaRingToField p k) = hermiteModulus (zetaQPow p k) πtilde := by
    simp [hZ]
  have hhZ_psi : hZ.map (psiZeta p k hk) = zPowSubOne (ZMod p) p ℓ := by
    calc
      hZ.map (psiZeta p k hk)
        = hermiteModulus (fun _ : ZMod (p ^ k) ↦ (1 : ZMod p)) πtilde := by simp [hZ]
      _ = ∏ lam : ZMod (p ^ k), (Polynomial.X - 1 : (ZMod p)[X]) ^ πtilde lam := by
            simp [hermiteModulus]
      _ = (Polynomial.X - 1 : (ZMod p)[X]) ^ (∑ lam : ZMod (p ^ k), πtilde lam) :=
            Finset.prod_pow_eq_pow_sum _ _ _
      _ = (Polynomial.X - 1 : (ZMod p)[X]) ^ (p ^ ℓ) := by rw [hπsum]
      _ = zPowSubOne (ZMod p) p ℓ := by
            rw [sub_pow_char_pow, one_pow, zPowSubOne_ZMod_eq]
  obtain ⟨t, _, ht_rem, _⟩ :=
    exists_hermite_interp_polys (zetaQPow_injective p k hk) πtilde
  have hb_ex : ∀ (lam : ZMod (p ^ k)) (j : Fin (πtilde lam)),
      ∃ b' : LeMultiIndex n j.1 → ZetaField p k, ∀ v : Fin n → ℕ,
        ∑ α : LeMultiIndex n j.1,
          b' α * MvPolynomial.eval (fun i ↦ zetaQPow p k ((a + lam • u) i))
            (mvHasseDeriv α.1 (∏ i : Fin n, MvPolynomial.X i ^ v i)) =
          zetaQPow p k (∑ i : Fin n, a i * (v i : ZMod (p ^ k))) *
            (Polynomial.hasseDeriv j.1
              (Polynomial.X ^ (∑ i : Fin n, v i * (u' i).val))).eval (zetaQPow p k lam) :=
    fun lam j ↦ exists_monomial_line_hasse_coeffs hk hkℓ a u u' hu' j.1 lam
  choose b' hb' using hb_ex
  let Idx := Σ lam : ZMod (p ^ k), BoundedMultiIndex n (π (a + lam • u))
  let c : Idx → (ZetaField p k)[X] := fun ⟨lam, α⟩ ↦
    ∑ j : Fin (πtilde lam),
      if hαj : multiWeight α.1 ≤ j.1 then
        t ⟨lam, j⟩ * Polynomial.C (b' lam j ⟨α.1, hαj⟩)
      else 0
  let S_map : MvPolynomial (Fin n) ℤ → (ZetaField p k)[X] := fun f ↦
    ∑ idx : Idx, c idx * Polynomial.C
      (MvPolynomial.eval (fun i ↦ zetaQPow p k ((a + idx.1 • u) i))
        (mvHasseDeriv idx.2.1 (MvPolynomial.map (Int.castRingHom (ZetaField p k)) f)))
  have hS_add : ∀ f g, S_map (f + g) = S_map f + S_map g := by
    intro f g
    simp only [S_map, map_add]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hS_zsmul : ∀ (r : ℤ) (f : MvPolynomial (Fin n) ℤ), S_map (r • f) = r • S_map f := by
    intro r f
    simp only [S_map, map_zsmul, mul_smul_comm, Finset.smul_sum]
  have hmon : ∀ v : Fin n → ℕ,
      ∃ P_Z : (ZetaRing p k)[X],
        P_Z.map (zetaRingToField p k) = S_map (∏ i : Fin n, MvPolynomial.X i ^ v i) ∧
        psiTRing p k ℓ hk (Ideal.Quotient.mk _ P_Z) =
          MvPolynomial.aeval
            (fun i ↦ (Ideal.Quotient.mk _ (Polynomial.X ^ (u' i).val) : TBar p ℓ))
            (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℤ) ^ v i) := by
    intro v
    let av : ZMod (p ^ k) := ∑ i : Fin n, a i * (v i : ZMod (p ^ k))
    let deg_v : ℕ := ∑ i : Fin n, v i * (u' i).val
    let Q_Z : (ZetaRing p k)[X] := Polynomial.C (zetaZPow p k av) * Polynomial.X ^ deg_v
    let P_Z : (ZetaRing p k)[X] := Q_Z %ₘ hZ
    refine ⟨P_Z, ?_, ?_⟩
    · have hfv_map : MvPolynomial.map (Int.castRingHom (ZetaField p k))
          (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℤ) ^ v i) =
          ∏ i : Fin n, MvPolynomial.X i ^ v i := by simp
      have hQ_map : Q_Z.map (zetaRingToField p k) =
          Polynomial.C (zetaQPow p k av) * Polynomial.X ^ deg_v := by simp [Q_Z]
      rw [Polynomial.map_modByMonic (zetaRingToField p k) hhZ_monic, hhZ_field, hQ_map,
        ← ht_rem]
      simp only [S_map, hfv_map, Idx]
      rw [Fintype.sum_sigma, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun lam _ ↦ ?_
      have hinner : ∑ α : BoundedMultiIndex n (π (a + lam • u)),
            c ⟨lam, α⟩ * Polynomial.C
              (MvPolynomial.eval (fun i ↦ zetaQPow p k ((a + lam • u) i))
                (mvHasseDeriv α.1 (∏ i : Fin n, MvPolynomial.X i ^ v i))) =
          ∑ j : Fin (πtilde lam),
            t ⟨lam, j⟩ * Polynomial.C
              (∑ α : LeMultiIndex n j.1,
                b' lam j α * MvPolynomial.eval (fun i ↦ zetaQPow p k ((a + lam • u) i))
                  (mvHasseDeriv α.1 (∏ i : Fin n, MvPolynomial.X i ^ v i))) := by
        simp only [c, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_sum, Finset.mul_sum]
        let emb : LeMultiIndex n j.1 ↪ BoundedMultiIndex n (π (a + lam • u)) :=
          { toFun := fun α ↦ ⟨α.1, (Nat.lt_of_le_of_lt α.2 j.2).trans_le (hπle lam)⟩
            inj' := fun α₁ α₂ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h) }
        let lhsFn : BoundedMultiIndex n (π (a + lam • u)) → (ZetaField p k)[X] := fun α ↦
          (if hαj : multiWeight α.1 ≤ j.1 then
            t ⟨lam, j⟩ * Polynomial.C (b' lam j ⟨α.1, hαj⟩) else 0) *
          Polynomial.C (MvPolynomial.eval (fun i ↦ zetaQPow p k ((a + lam • u) i))
            (mvHasseDeriv α.1 (∏ i : Fin n, MvPolynomial.X i ^ v i)))
        change ∑ α, lhsFn α = _
        refine (Finset.sum_subset (s₁ := Finset.univ.map emb) (Finset.subset_univ _)
          fun α _ hnotmem ↦ ?_).symm.trans ?_
        · have hnotle : ¬ multiWeight α.1 ≤ j.1 := fun hle ↦
            hnotmem (Finset.mem_map.mpr ⟨⟨α.1, hle⟩, Finset.mem_univ _, rfl⟩)
          simp [lhsFn, hnotle]
        · rw [Finset.sum_map]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          have hemb : emb α = ⟨α.1, (Nat.lt_of_le_of_lt α.2 j.2).trans_le (hπle lam)⟩ := rfl
          dsimp only [lhsFn]
          rw [hemb]
          split_ifs with hαj
          · rw [Polynomial.C_mul, mul_assoc]
          · exact absurd α.2 hαj
      rw [hinner]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hb' lam j v]
      have hhasse_smul :
          (Polynomial.hasseDeriv j.1
            (Polynomial.C (zetaQPow p k av) * Polynomial.X ^ deg_v)).eval
              (zetaQPow p k lam) =
            zetaQPow p k av *
              (Polynomial.hasseDeriv j.1 (Polynomial.X ^ deg_v)).eval (zetaQPow p k lam) := by
        have hsmul : Polynomial.C (zetaQPow p k av) * (Polynomial.X ^ deg_v : (ZetaField p k)[X]) =
            zetaQPow p k av • (Polynomial.X ^ deg_v) := (Polynomial.smul_eq_C_mul _).symm
        rw [hsmul, LinearMap.map_smul, Polynomial.eval_smul, smul_eq_mul]
      rw [← hhasse_smul, mul_comm (t ⟨lam, j⟩)]
    · rw [psiTRing_mk, Polynomial.map_modByMonic (psiZeta p k hk) hhZ_monic, hhZ_psi]
      have hQ_psi : Q_Z.map (psiZeta p k hk) = (Polynomial.X : (ZMod p)[X]) ^ deg_v := by
        simp [Q_Z]
      rw [hQ_psi, mk_modByMonic_eq, map_prod]
      have haeval_prod :
          ∏ i : Fin n, MvPolynomial.aeval
              (fun j ↦ (Ideal.Quotient.mk _ (Polynomial.X ^ (u' j).val) : TBar p ℓ))
              ((MvPolynomial.X i : MvPolynomial (Fin n) ℤ) ^ v i) =
            Ideal.Quotient.mk _
              (∏ i : Fin n, ((Polynomial.X : (ZMod p)[X]) ^ (u' i).val) ^ v i) := by
        rw [map_prod]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [map_pow, MvPolynomial.aeval_X, ← map_pow]
      rw [haeval_prod]
      congr 1
      calc
        (Polynomial.X : (ZMod p)[X]) ^ deg_v
          = ∏ i : Fin n, Polynomial.X ^ (v i * (u' i).val) :=
              (Finset.prod_pow_eq_pow_sum _ _ _).symm
        _ = ∏ i : Fin n, (Polynomial.X ^ (u' i).val) ^ v i := by
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              rw [← pow_mul, mul_comm]
  refine ⟨c, fun f ↦ ?_⟩
  induction f using MvPolynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    obtain ⟨P₁, hP₁_map, hP₁_psi⟩ := ih₁
    obtain ⟨P₂, hP₂_map, hP₂_psi⟩ := ih₂
    refine ⟨P₁ + P₂, ?_, ?_⟩
    · change (P₁ + P₂).map (zetaRingToField p k) = S_map (f₁ + f₂)
      rw [Polynomial.map_add, hP₁_map, hP₂_map, hS_add]
    · rw [map_add, map_add, hP₁_psi, hP₂_psi, map_add]
  | monomial s r =>
    let v : Fin n → ℕ := Finsupp.equivFunOnFinite s
    have hmon_eq : (MvPolynomial.monomial s r : MvPolynomial (Fin n) ℤ) =
        r • (∏ i : Fin n, MvPolynomial.X i ^ v i) := by
      rw [MvPolynomial.monomial_eq, Algebra.smul_def]
      have hC : (MvPolynomial.C r : MvPolynomial (Fin n) ℤ) = algebraMap ℤ _ r := rfl
      rw [hC]
      congr 1
      exact Finsupp.prod_fintype s
        (fun i k ↦ (MvPolynomial.X i : MvPolynomial (Fin n) ℤ) ^ k)
        (fun i ↦ pow_zero (MvPolynomial.X i))
    obtain ⟨P_v, hPv_map, hPv_psi⟩ := hmon v
    refine ⟨r • P_v, ?_, ?_⟩
    · change Polynomial.mapRingHom (zetaRingToField p k) (r • P_v) =
        S_map (MvPolynomial.monomial s r)
      rw [map_zsmul, hmon_eq, hS_zsmul, ← hPv_map]
      rfl
    · rw [hmon_eq, map_zsmul, map_zsmul, hPv_psi, map_zsmul]

/-- Matrix form of rich-line decoding: given $\pi : L \to \{0, \dots, b\}$ with $\sum_{x \in L}
\pi(x) \ge p^\ell$, there exist a row vector $C_{\mathrm{row}}$ over `TQRing p k ℓ` (supported on
$\mathrm{wt}(\alpha) < \pi(x)$) and an integral row vector $M_{\mathrm{int}}$ over `TRing p k ℓ`
decoding $M_{p^\ell, n}(u')$ from $\mathcal{U}_{L, p^\ell}$. -/
theorem exists_decoding_row_matrix {p k ℓ n : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (hkℓ : k ≤ ℓ) (b : ℕ) (a u : Fin n → ZMod (p ^ k))
    (hu : IsUnimodular (p ^ k) n u) (u' : Fin n → ZMod (p ^ ℓ))
    (hu' : ∀ i : Fin n, ZMod.castHom (pow_dvd_pow p hkℓ) (ZMod (p ^ k)) (u' i) = u i)
    (π : affineLine a u → ℕ) (hπb : ∀ x : affineLine a u, π x ≤ b)
    (hπsum : p ^ ℓ ≤ ∑ x : affineLine a u, π x) :
    ∃ (C_row : Matrix Unit (affineLine a u × BoundedMultiIndex n b) (TQRing p k ℓ))
      (M_int : Matrix Unit (Fin n → ZMod (p ^ ℓ)) (TRing p k ℓ)),
      (∀ (x : affineLine a u) (α : BoundedMultiIndex n b),
        π x ≤ multiWeight α.1 → C_row () (x, α) = 0) ∧
      C_row * evalHasseTorusMat p k ℓ n b (affineLine a u) = M_int.map (tRingToTQ p k ℓ) ∧
      M_int.map (psiTRing p k ℓ hk) = vandermondeZModRow p ℓ n u' := by
  classical
  let πext : (Fin n → ZMod (p ^ k)) → ℕ := fun x ↦
    if hx : x ∈ affineLine a u then π ⟨x, hx⟩ else 0
  have hπext_coe : ∀ x : affineLine a u, πext x.1 = π x := by
    intro x
    dsimp only [πext]
    split_ifs with hx
    · rfl
    · exact absurd x.2 hx
  have hπext_sum : p ^ ℓ ≤ ∑ x ∈ affineLine a u, πext x := by
    have heq : ∑ x ∈ affineLine a u, πext x = ∑ x : affineLine a u, π x := by
      rw [← Finset.sum_coe_sort (affineLine a u) πext]
      exact Finset.sum_congr rfl fun x _ ↦ hπext_coe x
    exact hπsum.trans_eq heq.symm
  obtain ⟨c, hc⟩ := exists_richLine_decoding_polys hk hkℓ a u hu u' hu' πext hπext_sum
  let eqL := affineLineEquiv a hu
  let C_row : Matrix Unit (affineLine a u × BoundedMultiIndex n b) (TQRing p k ℓ) :=
    Matrix.of fun _ (x, α) ↦
      if hα : multiWeight α.1 < π x then
        let lam := eqL.symm x
        have hx_eq : a + lam • u = x.1 := congrArg Subtype.val (eqL.apply_symm_apply x)
        have hlt_ext : multiWeight α.1 < πext (a + lam • u) := by
          rw [hx_eq, hπext_coe x]; exact hα
        Ideal.Quotient.mk _ (c ⟨lam, ⟨α.1, hlt_ext⟩⟩)
      else 0
  have hPZ_ex : ∀ v : Fin n → ZMod (p ^ ℓ),
      let f_v : MvPolynomial (Fin n) ℤ := ∏ i : Fin n, MvPolynomial.X i ^ (v i).val
      ∃ P_Z : (ZetaRing p k)[X],
        P_Z.map (zetaRingToField p k) =
          (∑ idx, c idx * Polynomial.C
            (MvPolynomial.eval (fun i ↦ zetaQPow p k ((a + idx.1 • u) i))
              (mvHasseDeriv idx.2.1
                (MvPolynomial.map (Int.castRingHom (ZetaField p k)) f_v)))) ∧
        psiTRing p k ℓ hk (Ideal.Quotient.mk _ P_Z) =
          MvPolynomial.aeval
            (fun i ↦ (Ideal.Quotient.mk _ (Polynomial.X ^ (u' i).val) : TBar p ℓ)) f_v :=
    fun v ↦ hc (∏ i : Fin n, MvPolynomial.X i ^ (v i).val)
  choose P_Z hPZ_map hPZ_psi using hPZ_ex
  let M_int : Matrix Unit (Fin n → ZMod (p ^ ℓ)) (TRing p k ℓ) :=
    Matrix.of fun _ v ↦ Ideal.Quotient.mk _ (P_Z v)
  refine ⟨C_row, M_int, ?_, ?_, ?_⟩
  · intro x α hge
    have hnotlt : ¬ multiWeight α.1 < π x := not_lt.mpr hge
    simp [C_row, hnotlt]
  · ext ⟨⟩ v
    change ∑ p_idx : affineLine a u × BoundedMultiIndex n b,
        C_row () p_idx * evalHasseTorusMat p k ℓ n b (affineLine a u) p_idx v =
      tRingToTQ p k ℓ (Ideal.Quotient.mk _ (P_Z v))
    rw [tRingToTQ_mk, hPZ_map v]
    have hfv_map : MvPolynomial.map (Int.castRingHom (ZetaField p k))
        (∏ i : Fin n, MvPolynomial.X i ^ (v i).val) =
        ∏ i : Fin n, MvPolynomial.X i ^ (v i).val := by simp
    rw [hfv_map, map_sum]
    let emb : (Σ lam : ZMod (p ^ k), BoundedMultiIndex n (πext (a + lam • u))) ↪
        affineLine a u × BoundedMultiIndex n b :=
      { toFun := fun ⟨lam, α⟩ ↦
          let x := eqL lam
          ⟨x, ⟨α.1, by
            have hπ_eq : πext (a + lam • u) = π x := hπext_coe x
            have hlt := α.2
            have hle := hπb x
            omega⟩⟩
        inj' := fun ⟨lam₁, α₁⟩ ⟨lam₂, α₂⟩ h ↦ by
          dsimp only at h
          have hlam : lam₁ = lam₂ := eqL.injective (congrArg Prod.fst h)
          subst hlam
          have hα : α₁.1 = α₂.1 := congrArg (fun q ↦ q.2.1) h
          exact Sigma.ext rfl (heq_of_eq (Subtype.ext hα)) }
    let lhsFn : affineLine a u × BoundedMultiIndex n b → TQRing p k ℓ :=
      fun p_idx ↦ C_row () p_idx * evalHasseTorusMat p k ℓ n b (affineLine a u) p_idx v
    change ∑ p_idx, lhsFn p_idx = _
    refine (Finset.sum_subset (s₁ := Finset.univ.map emb) (Finset.subset_univ _)
      fun p_idx _ hnotmem ↦ ?_).symm.trans ?_
    · rcases p_idx with ⟨x, α⟩
      have hnotlt : ¬ multiWeight α.1 < π x := by
        intro hlt
        let lam := eqL.symm x
        have hx_eq : eqL lam = x := eqL.apply_symm_apply x
        have hlt_ext : multiWeight α.1 < πext (a + lam • u) := by
          have hval : a + lam • u = x.1 := congrArg Subtype.val hx_eq
          rw [hval, hπext_coe x]; exact hlt
        apply hnotmem
        rw [Finset.mem_map]
        exact ⟨⟨lam, ⟨α.1, hlt_ext⟩⟩, Finset.mem_univ _, Prod.ext hx_eq (Subtype.ext rfl)⟩
      simp [lhsFn, C_row, hnotlt]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun ⟨lam, α⟩ _ ↦ ?_
      have hlt_x : multiWeight α.1 < π (eqL lam) := α.2.trans_eq (hπext_coe (eqL lam))
      have hemb : emb ⟨lam, α⟩ =
          (eqL lam, ⟨α.1, hlt_x.trans_le (hπb (eqL lam))⟩) := rfl
      have hidx : ∀ (l : ZMod (p ^ k)) (_hl : l = lam)
          (hlt : multiWeight α.1 < πext (a + l • u)),
          (⟨l, ⟨α.1, hlt⟩⟩ :
            Σ l' : ZMod (p ^ k), BoundedMultiIndex n (πext (a + l' • u))) = ⟨lam, α⟩ := by
        rintro l rfl hlt
        rfl
      dsimp only [lhsFn]
      rw [hemb, evalHasseTorusMat_row_eq_map, evalHasseTorusRow_apply, map_mul]
      congr 1
      dsimp only [C_row]
      rw [Matrix.of_apply]
      split_ifs with hα
      · congr 1
        congr 1
        exact hidx (eqL.symm (eqL lam)) (eqL.symm_apply_apply lam) _
      · exact absurd hlt_x hα
  · ext ⟨⟩ v
    simp only [Matrix.map_apply, M_int, Matrix.of_apply, vandermondeZModRow_apply,
      vandermondeZModMat_apply]
    rw [hPZ_psi v, map_prod]
    have haeval_prod :
        ∏ i : Fin n, MvPolynomial.aeval
            (fun j ↦ (Ideal.Quotient.mk _ (Polynomial.X ^ (u' j).val) : TBar p ℓ))
            ((MvPolynomial.X i : MvPolynomial (Fin n) ℤ) ^ (v i).val) =
          Ideal.Quotient.mk _
            (∏ i : Fin n, ((Polynomial.X : (ZMod p)[X]) ^ (u' i).val) ^ (v i).val) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [map_pow, MvPolynomial.aeval_X, ← map_pow]
    rw [haeval_prod]
    have hpow : ∏ i : Fin n, ((Polynomial.X : (ZMod p)[X]) ^ (u' i).val) ^ (v i).val =
        Polynomial.X ^ (∑ i : Fin n, (u' i).val * (v i).val) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_congr rfl fun i _ ↦ (pow_mul _ _ _).symm
    rw [hpow, tBarZPow_nat]
    congr 2
    have hcast : ((∑ i : Fin n, (u' i).val * (v i).val : ℕ) : ZMod (p ^ ℓ)) =
        dotProduct u' v := by
      simp [dotProduct]
    rw [hcast]

/-- Rich-subset specialization of `exists_decoding_row_matrix` for $S_L \subseteq L$ satisfying
$|S_L| \cdot b \ge p^\ell$, using only rows in $S_L \times \mathrm{BoundedMultiIndex}\,n\,b$. -/
theorem exists_decoding_subset_row_matrix {p k ℓ n : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (hkℓ : k ≤ ℓ) (b : ℕ) (a u : Fin n → ZMod (p ^ k))
    (hu : IsUnimodular (p ^ k) n u) (u' : Fin n → ZMod (p ^ ℓ))
    (hu' : ∀ i : Fin n, ZMod.castHom (pow_dvd_pow p hkℓ) (ZMod (p ^ k)) (u' i) = u i)
    (S_L : Finset (Fin n → ZMod (p ^ k))) (hS_sub : S_L ⊆ affineLine a u)
    (hS_rich : p ^ ℓ ≤ S_L.card * b) :
    ∃ (C_row : Matrix Unit (S_L × BoundedMultiIndex n b) (TQRing p k ℓ))
      (M_int : Matrix Unit (Fin n → ZMod (p ^ ℓ)) (TRing p k ℓ)),
      C_row * evalHasseTorusMat p k ℓ n b S_L = M_int.map (tRingToTQ p k ℓ) ∧
      M_int.map (psiTRing p k ℓ hk) = vandermondeZModRow p ℓ n u' := by
  classical
  let π : affineLine a u → ℕ := fun x ↦ if x.1 ∈ S_L then b else 0
  have hπb : ∀ x : affineLine a u, π x ≤ b := by
    intro x; dsimp only [π]; split_ifs <;> omega
  have hπsum : p ^ ℓ ≤ ∑ x : affineLine a u, π x := by
    have hsum_eq : ∑ x : affineLine a u, π x = S_L.card * b := by
      calc
        ∑ x : affineLine a u, π x
          = ∑ x ∈ affineLine a u, (if x ∈ S_L then b else 0) :=
              Finset.sum_coe_sort (affineLine a u) (fun x ↦ if x ∈ S_L then b else 0)
        _ = ∑ x ∈ (affineLine a u).filter (· ∈ S_L), b := (Finset.sum_filter _ _).symm
        _ = ∑ x ∈ S_L, b := by
              rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS_sub]
        _ = S_L.card * b := by rw [Finset.sum_const, smul_eq_mul]
    exact hS_rich.trans_eq hsum_eq.symm
  obtain ⟨C_full, M_int, hC_zero, hmul, hpsi⟩ :=
    exists_decoding_row_matrix hk hkℓ b a u hu u' hu' π hπb hπsum
  let C_sub : Matrix Unit (S_L × BoundedMultiIndex n b) (TQRing p k ℓ) :=
    Matrix.of fun _ (x, α) ↦ C_full () (⟨x.1, hS_sub x.2⟩, α)
  refine ⟨C_sub, M_int, ?_, hpsi⟩
  rw [← hmul]
  ext ⟨⟩ v
  let emb : S_L × BoundedMultiIndex n b ↪ affineLine a u × BoundedMultiIndex n b :=
    { toFun := fun p_sub ↦ (⟨p_sub.1.1, hS_sub p_sub.1.2⟩, p_sub.2)
      inj' := fun p₁ p₂ h ↦
        Prod.ext (Subtype.ext (Subtype.mk.inj (Prod.mk.inj h).1)) (Prod.mk.inj h).2 }
  let fullFn : affineLine a u × BoundedMultiIndex n b → TQRing p k ℓ :=
    fun p_idx ↦ C_full () p_idx * evalHasseTorusMat p k ℓ n b (affineLine a u) p_idx v
  change ∑ p_sub : S_L × BoundedMultiIndex n b,
      C_sub () p_sub * evalHasseTorusMat p k ℓ n b S_L p_sub v = ∑ p_idx, fullFn p_idx
  have hemb_sum : ∑ p_sub : S_L × BoundedMultiIndex n b,
      C_sub () p_sub * evalHasseTorusMat p k ℓ n b S_L p_sub v =
      ∑ p_idx ∈ Finset.univ.map emb, fullFn p_idx := by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun ⟨_, _⟩ _ ↦ rfl
  rw [hemb_sum]
  refine Finset.sum_subset (Finset.subset_univ _) fun p_idx _ hnotmem ↦ ?_
  rcases p_idx with ⟨y, α⟩
  have hy_not : y.1 ∉ S_L := fun hy ↦
    hnotmem (Finset.mem_map.mpr ⟨(⟨y.1, hy⟩, α), Finset.mem_univ _, rfl⟩)
  have hπ0 : π y ≤ multiWeight α.1 := by simp [π, hy_not]
  simp [fullFn, hC_zero y α hπ0]

end RichLineDecoding

end Papers.arxiv_2110_14889
