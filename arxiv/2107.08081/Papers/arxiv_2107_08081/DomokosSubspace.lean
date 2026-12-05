module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustapha Raïs, "Discriminants et sommes de
   carr\'es", arXiv:2107.08081, https://arxiv.org/abs/2107.08081. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_08081.HarmonicIrreducible
public import Papers.arxiv_2107_08081.LaxVanishing

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Papers.arxiv_2107_08081.OrthogonalPair
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Domokos's $SO(n)$-Submodule Theorem and Harmonic Sum-of-Squares Bound (§1.9)

This file formalizes §1.9 (Domokos's theorem) of Mustapha Raïs, *Discriminants et sommes de carrés*
(`arXiv:2107.08081v1`). Lax's theorem (§1.7) and the $SO(n)$-irreducibility of $H(d, n)$ are in
`LaxVanishing.lean` and `HarmonicIrreducible.lean`. All results use only standard Lean axioms.

## Main declarations

* `symmDiscriminantSosLength`, `exists_sum_sq_eq_symmDiscriminant_of_sosLength`:
  §1.9 minimum number $l(D)$ of squares of polynomials expressing $D$ on $\mathfrak{p}$.
* `conjSymmMatrix`, `symmActionMatrix`, `symmVanishingAction`,
  `exists_const_mul_discriminant_of_so_invariant_vanishing`,
  `domokos_sos_and_length_le_of_so_invariant_submodule`:
  §1.9 orthogonal $SO(n)$-action on $\mathfrak{p}$ and $V$, uniqueness up to scalar of $D$ among
  $SO(n)$-invariant degree-$n(n-1)$ polynomials vanishing on $\{D = 0\}$, and Domokos's bound
  $l(D) \le \dim W$ for every nonzero $SO(n)$-invariant subspace $W \le V$.
* `domokosKrylovMap`, `domokosKrylovMap_equivariant`, `domokosKrylovMap_injective`,
  `exists_so_invariant_submodule_equiv_harmonic`, `symmDiscriminantSosLength_le_finrank_harmonic`,
  `finrank_harmonicSubmodule_three_three`:
  §1.9 Domokos's $SO(n)$-equivariant embedding $H(n, n) \hookrightarrow V$, the universal bound
  $l(D) \le \dim H(n, n)$, and $\dim H(3, 3) = 7$.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_08081

open MeasureTheory Metric Module Set BigOperators
open scoped InnerProductSpace Matrix RealInnerProductSpace

/-! ### §1.9 Sum-of-Squares Length $l(D)$, $SO(n)$-Action, and General $SO(n)$-Submodule Bound -/

/-- §1.7 & §1.9 (`main.tex:530-531, 577-585`): the minimum number `l(D)` of squares of real
polynomials on `Sym_n(ℝ)` whose sum equals the discriminant `D(X) = X.charpoly.discr`. -/
noncomputable def symmDiscriminantSosLength (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ f : Fin m → MvPolynomial (SymmMatrixIdx n) ℝ,
    ∀ X : symmMatricesSubmodule n ℝ,
      (X : Matrix (Fin n) (Fin n) ℝ).charpoly.discr =
        ∑ k : Fin m, (MvPolynomial.eval ((symmMatricesOrthonormalBasis n).repr X) (f k)) ^ 2}

theorem symmDiscriminantSosSet_nonempty (n : ℕ) :
    {m : ℕ | ∃ f : Fin m → MvPolynomial (SymmMatrixIdx n) ℝ,
      ∀ X : symmMatricesSubmodule n ℝ,
        (X : Matrix (Fin n) (Fin n) ℝ).charpoly.discr =
          ∑ k : Fin m,
            (MvPolynomial.eval ((symmMatricesOrthonormalBasis n).repr X) (f k)) ^ 2}.Nonempty := by
  let m := Fintype.card (Set.powersetCard (SymmMatrixIdx n) n)
  let eqv : Fin m ≃ Set.powersetCard (SymmMatrixIdx n) n := (Fintype.equivFin _).symm
  refine ⟨m, fun k ↦ symmIlyushechkinMinorMvPoly n (eqv k), fun X ↦ ?_⟩
  rw [discr_charpoly_eq_sum_sq_symmIlyushechkinMinor (symmMatricesSubmodule_isSymm X),
    ← Fintype.sum_equiv eqv _ _ (fun _ ↦ rfl)]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [eval_symmIlyushechkinMinorMvPoly]

theorem exists_sum_sq_eq_symmDiscriminant_of_sosLength (n : ℕ) :
    ∃ f : Fin (symmDiscriminantSosLength n) → MvPolynomial (SymmMatrixIdx n) ℝ,
      ∀ X : symmMatricesSubmodule n ℝ,
        (X : Matrix (Fin n) (Fin n) ℝ).charpoly.discr =
          ∑ k : Fin (symmDiscriminantSosLength n),
            (MvPolynomial.eval ((symmMatricesOrthonormalBasis n).repr X) (f k)) ^ 2 :=
  Nat.sInf_mem (symmDiscriminantSosSet_nonempty n)

theorem symmDiscriminantSosLength_le_of_exists_sum_sq {n m : ℕ}
    (f : Fin m → MvPolynomial (SymmMatrixIdx n) ℝ)
    (hf : ∀ X : symmMatricesSubmodule n ℝ,
      (X : Matrix (Fin n) (Fin n) ℝ).charpoly.discr =
        ∑ k : Fin m, (MvPolynomial.eval ((symmMatricesOrthonormalBasis n).repr X) (f k)) ^ 2) :
    symmDiscriminantSosLength n ≤ m :=
  Nat.sInf_le ⟨f, hf⟩

/-- Orthogonal `SO(n)` conjugation isometry `X ↦ g * X * gᵀ` on `symmMatricesSubmodule n ℝ`. -/
noncomputable def conjSymmMatrix {n : ℕ} (g : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    symmMatricesSubmodule n ℝ ≃ₗᵢ[ℝ] symmMatricesSubmodule n ℝ :=
  (glRealPEquiv n).trans ((conjGlReal_p (soTransposeMulSelf g)).trans (glRealPEquiv n).symm)

@[simp]
theorem coe_conjSymmMatrix {n : ℕ} (g : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (X : symmMatricesSubmodule n ℝ) :
    ((conjSymmMatrix g X) : Matrix (Fin n) (Fin n) ℝ) =
      (g : Matrix (Fin n) (Fin n) ℝ) * X.1 * (g : Matrix (Fin n) (Fin n) ℝ)ᵀ := by rfl

theorem charpoly_discr_conjSymmMatrix {n : ℕ} (g : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (X : symmMatricesSubmodule n ℝ) :
    ((conjSymmMatrix g X) : Matrix (Fin n) (Fin n) ℝ).charpoly.discr = X.1.charpoly.discr := by
  have hcp : ((g : Matrix (Fin n) (Fin n) ℝ) * X.1 *
      (g : Matrix (Fin n) (Fin n) ℝ)ᵀ).charpoly = X.1.charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, soTransposeMulSelf g, Matrix.one_mul]
  exact congrArg Polynomial.discr hcp

/-- Coordinate matrix of `conjSymmMatrix g` in `symmMatricesOrthonormalBasis n`. -/
noncomputable def symmActionMatrix {n : ℕ} (g : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    Matrix (SymmMatrixIdx n) (SymmMatrixIdx n) ℝ :=
  LinearMap.toMatrix (symmMatricesOrthonormalBasis n).toBasis
    (symmMatricesOrthonormalBasis n).toBasis (conjSymmMatrix g).toLinearEquiv.toLinearMap

theorem repr_conjSymmMatrix {n : ℕ} (g : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (X : symmMatricesSubmodule n ℝ) :
    ((symmMatricesOrthonormalBasis n).repr (conjSymmMatrix g X)).ofLp =
      symmActionMatrix g *ᵥ ((symmMatricesOrthonormalBasis n).repr X).ofLp := by
  let b := symmMatricesOrthonormalBasis n
  have hcoe : (b.toBasis.repr X : SymmMatrixIdx n → ℝ) = (b.repr X).ofLp :=
    funext fun p ↦ b.coe_toBasis_repr_apply X p
  have hm := LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis
    (conjSymmMatrix g).toLinearEquiv.toLinearMap X
  rw [hcoe] at hm
  ext p
  exact (b.coe_toBasis_repr_apply (conjSymmMatrix g X) p).symm.trans (congrFun hm p).symm

/-- `SO(n)` action on `symmDiscriminantVanishingSubmodule n` by pullback along `conjSymmMatrix g`
(`(g • P)(X) = P(g X gᵀ)`). -/
noncomputable def symmVanishingAction {n : ℕ} (g : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    symmDiscriminantVanishingSubmodule n →ₗ[ℝ] symmDiscriminantVanishingSubmodule n where
  toFun P :=
    ⟨⟨MvPolynomial.linearSubst (symmActionMatrix g) P.1.1, P.1.2.linearSubst _⟩, fun X hX ↦ by
      rw [MvPolynomial.eval_linearSubst, ← repr_conjSymmMatrix]
      exact P.2 (conjSymmMatrix g X) ((charpoly_discr_conjSymmMatrix g X).trans hX)⟩
  map_add' P Q := Subtype.ext <| Subtype.ext <| map_add _ P.1.1 Q.1.1
  map_smul' c P := Subtype.ext <| Subtype.ext <| by simp [MvPolynomial.smul_eq_C_mul]

@[simp]
theorem eval_symmVanishingAction {n : ℕ} (g : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (P : symmDiscriminantVanishingSubmodule n) (X : symmMatricesSubmodule n ℝ) :
    MvPolynomial.eval ((symmMatricesOrthonormalBasis n).repr X) (symmVanishingAction g P).1.1 =
      MvPolynomial.eval ((symmMatricesOrthonormalBasis n).repr (conjSymmMatrix g X)) P.1.1 := by
  dsimp only [symmVanishingAction, LinearMap.coe_mk, AddHom.coe_mk]
  rw [MvPolynomial.eval_linearSubst, ← repr_conjSymmMatrix]

/-! #### Elementary Polynomial Divisibility for Symmetric Vanishing Forms -/

private def equivOptionNe {n : ℕ} (i : Fin n) : Fin n ≃ Option {k : Fin n // k ≠ i} where
  toFun r := if hr : r = i then none else some ⟨r, hr⟩
  invFun o := Option.elim' i Subtype.val o
  left_inv r := by by_cases hr : r = i <;> simp [hr]
  right_inv o := by cases o with | none => simp | some k => simp [k.2]

/-- Isolate variable `i : Fin n` as the univariate indeterminate over `{k : Fin n // k ≠ i}`. -/
private noncomputable def isoVar {n : ℕ} (i : Fin n) :
    MvPolynomial (Fin n) ℝ ≃ₐ[ℝ] Polynomial (MvPolynomial {k : Fin n // k ≠ i} ℝ) :=
  (MvPolynomial.renameEquiv ℝ (equivOptionNe i)).trans
    (MvPolynomial.optionEquivLeft ℝ {k : Fin n // k ≠ i})

private lemma isoVar_X_self {n : ℕ} (i : Fin n) :
    isoVar i (MvPolynomial.X i) = Polynomial.X := by
  simp [isoVar, equivOptionNe]

private lemma isoVar_X_ne {n : ℕ} {i j : Fin n} (hj : j ≠ i) :
    isoVar i (MvPolynomial.X j) = Polynomial.C (MvPolynomial.X ⟨j, hj⟩) := by
  simp [isoVar, equivOptionNe, hj]

private lemma eval_symm_isoVar {n : ℕ} (i : Fin n)
    (P : Polynomial (MvPolynomial {k : Fin n // k ≠ i} ℝ))
    (y : {k : Fin n // k ≠ i} → ℝ) (t : ℝ) :
    MvPolynomial.eval (fun r ↦ if hr : r = i then t else y ⟨r, hr⟩) ((isoVar i).symm P) =
      (P.map (MvPolynomial.eval y)).eval t := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | monomial m c =>
    have hsymm_X : (isoVar i).symm Polynomial.X = MvPolynomial.X i :=
      (isoVar i).symm_apply_eq.mpr (isoVar_X_self i).symm
    have hsymm_C : (isoVar i).symm (Polynomial.C c) =
        MvPolynomial.rename Subtype.val c := by
      apply (isoVar i).injective
      rw [(isoVar i).apply_symm_apply]
      induction c using MvPolynomial.induction_on with
      | C a => simp [isoVar]
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p k hp =>
        rw [Polynomial.C_mul, hp, map_mul, map_mul, MvPolynomial.rename_X, isoVar_X_ne k.2]
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, hsymm_C, hsymm_X, map_mul,
      map_pow, MvPolynomial.eval_X, dite_eq_left rfl, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    congr 1
    have hfun : ((fun r ↦ if hr : r = i then t else y ⟨r, hr⟩) ∘ Subtype.val) = y :=
      funext fun k ↦ dite_eq_right k.2
    rw [MvPolynomial.eval_rename, hfun]

private lemma eval_eval_isoVar {n : ℕ} (i : Fin n) {j : Fin n} (hji : j ≠ i)
    (P : Polynomial (MvPolynomial {k : Fin n // k ≠ i} ℝ))
    (y : {k : Fin n // k ≠ i} → ℝ) :
    MvPolynomial.eval y (P.eval (MvPolynomial.X ⟨j, hji⟩)) =
      (P.map (MvPolynomial.eval y)).eval (y ⟨j, hji⟩) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval_add, map_add, hp, hq, Polynomial.map_add, Polynomial.eval_add]
  | monomial m c =>
    rw [Polynomial.eval_monomial, map_mul, map_pow, MvPolynomial.eval_X,
      Polynomial.map_monomial, Polynomial.eval_monomial]

private lemma X_sub_X_ne_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (MvPolynomial.X i - MvPolynomial.X j : MvPolynomial (Fin n) ℝ) ≠ 0 := fun h0 ↦ by
  have hev := congrArg (MvPolynomial.eval (Pi.single i (1 : ℝ))) h0
  simp [hij] at hev

private lemma isoVar_eval_X_eq_zero {n : ℕ} {i j : Fin n} (hji : j ≠ i)
    (P : MvPolynomial (Fin n) ℝ)
    (h0 : ∀ x : Fin n → ℝ, x i = x j → MvPolynomial.eval x P = 0) :
    (isoVar i P).eval (MvPolynomial.X ⟨j, hji⟩) = 0 :=
  MvPolynomial.funext fun y ↦ by
    rw [map_zero, eval_eval_isoVar i hji (isoVar i P) y,
      ← eval_symm_isoVar i (isoVar i P) y (y ⟨j, hji⟩), (isoVar i).symm_apply_apply]
    exact h0 _ (by simp [hji])

private lemma X_sub_X_dvd_of_isoVar {n : ℕ} {i j : Fin n} (hji : j ≠ i)
    (P : MvPolynomial (Fin n) ℝ)
    (h0 : (isoVar i P).eval (MvPolynomial.X ⟨j, hji⟩) = 0) :
    (MvPolynomial.X i - MvPolynomial.X j) ∣ P := by
  obtain ⟨R, hR⟩ := Polynomial.dvd_iff_isRoot.mpr h0
  refine ⟨(isoVar i).symm R, (isoVar i).injective ?_⟩
  rw [hR, map_mul, map_sub, isoVar_X_self, isoVar_X_ne hji, (isoVar i).apply_symm_apply]

/-- If a real homogeneous polynomial `Q` of degree `n(n-1)` in `n` variables is symmetric under
coordinate transpositions and vanishes whenever two coordinates coincide, then
`Q = C c * ∏_{i < j} (X_i - X_j)^2` for some `c : ℝ`. -/
private lemma exists_const_mul_prod_sq_of_symm_vanishing {n : ℕ}
    (Q : MvPolynomial (Fin n) ℝ) (hQ_hom : Q.IsHomogeneous (n * (n - 1)))
    (hQ_symm : ∀ i j : Fin n, i < j → MvPolynomial.rename (Equiv.swap i j) Q = Q)
    (hQ_van : ∀ x : Fin n → ℝ, (∃ i j : Fin n, i < j ∧ x i = x j) → MvPolynomial.eval x Q = 0) :
    ∃ c : ℝ, ∀ x : Fin n → ℝ,
      MvPolynomial.eval x Q =
        c * ∏ q ∈ ((Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter
          fun q ↦ q.1 < q.2), (x q.1 - x q.2) ^ 2 := by
  set Lt := ((Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter fun q ↦ q.1 < q.2)
  have hdvd_sq : ∀ i j : Fin n, i < j →
      ((MvPolynomial.X i - MvPolynomial.X j : MvPolynomial (Fin n) ℝ) ^ 2) ∣ Q := by
    intro i j hij
    have hji : j ≠ i := hij.ne'
    obtain ⟨R, hQR⟩ := X_sub_X_dvd_of_isoVar hji Q
      (isoVar_eval_X_eq_zero hji Q fun x hx ↦ hQ_van x ⟨i, j, hij, hx⟩)
    have hswap : MvPolynomial.rename (Equiv.swap i j) Q =
        (MvPolynomial.X i - MvPolynomial.X j) * (-MvPolynomial.rename (Equiv.swap i j) R) := by
      conv_lhs => rw [hQR]
      rw [map_mul, map_sub, MvPolynomial.rename_X, MvPolynomial.rename_X,
        Equiv.swap_apply_left, Equiv.swap_apply_right]
      ring
    rw [hQ_symm i j hij, hQR] at hswap
    have hR_neg : R = -MvPolynomial.rename (Equiv.swap i j) R :=
      mul_left_cancel₀ (X_sub_X_ne_zero hij.ne) hswap
    obtain ⟨R₁, hR₁⟩ := X_sub_X_dvd_of_isoVar hji R
      (isoVar_eval_X_eq_zero hji R fun x hx ↦ by
        have hx_swap : x ∘ Equiv.swap i j = x := funext fun r ↦ by
          rcases eq_or_ne r i with rfl | hri
          · simp [hx]
          · rcases eq_or_ne r j with rfl | hrj
            · simp [hx]
            · simp [Equiv.swap_apply_of_ne_of_ne hri hrj]
        have h0 := congrArg (MvPolynomial.eval x) hR_neg
        rw [map_neg, MvPolynomial.eval_rename, hx_swap] at h0; linarith)
    exact ⟨R₁, by rw [hQR, hR₁, sq, mul_assoc]⟩
  have hdvd : ∀ S : Finset (Fin n × Fin n), S ⊆ Lt →
      (∏ q ∈ S, (MvPolynomial.X q.1 - MvPolynomial.X q.2 : MvPolynomial (Fin n) ℝ) ^ 2) ∣ Q := by
    intro S
    refine Finset.induction_on S (fun _ ↦ by simp) fun p S hp_not ih hS_sub ↦ ?_
    have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp (hS_sub (Finset.mem_insert_self p S))).2
    have hS_lt : S ⊆ Lt := (Finset.subset_insert p S).trans hS_sub
    obtain ⟨B, hQB⟩ := ih hS_lt
    set i := p.1
    set j := p.2
    have hji : j ≠ i := hp_lt.ne'
    let A : MvPolynomial (Fin n) ℝ :=
      ∏ q ∈ S, (MvPolynomial.X q.1 - MvPolynomial.X q.2 : MvPolynomial (Fin n) ℝ) ^ 2
    change Q = A * B at hQB
    let Xj : MvPolynomial {k : Fin n // k ≠ i} ℝ := MvPolynomial.X ⟨j, hji⟩
    have hA_eval_ne : (isoVar i A).eval Xj ≠ 0 := by
      intro h0
      let y₀ : {k : Fin n // k ≠ i} → ℝ := fun k ↦ if k.1 = j then 0 else (k.1 : ℝ) + 1
      let x₀ : Fin n → ℝ := fun r ↦ if hr : r = i then y₀ ⟨j, hji⟩ else y₀ ⟨r, hr⟩
      have hev : MvPolynomial.eval y₀ ((isoVar i A).eval Xj) = MvPolynomial.eval x₀ A := by
        have h1 := eval_symm_isoVar i (isoVar i A) y₀ (y₀ ⟨j, hji⟩)
        rw [(isoVar i).symm_apply_apply] at h1
        exact (eval_eval_isoVar i hji (isoVar i A) y₀).trans h1.symm
      rw [h0, map_zero] at hev
      have hA_nz : MvPolynomial.eval x₀ A ≠ 0 := by
        dsimp only [A]; rw [map_prod]
        refine Finset.prod_ne_zero_iff.mpr fun q hq ↦ ?_
        rw [map_pow, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_X]
        refine pow_ne_zero 2 (sub_ne_zero.mpr ?_)
        have hq_lt : q.1 < q.2 := (Finset.mem_filter.mp (hS_lt hq)).2
        have hqp : q ≠ p := fun h ↦ hp_not (h ▸ hq)
        have hx₀_i : x₀ i = 0 := by simp [x₀, y₀]
        have hx₀_j : x₀ j = 0 := by simp [x₀, hji, y₀]
        have hx₀_other (r : Fin n) (hri : r ≠ i) (hrj : r ≠ j) : x₀ r = (r : ℝ) + 1 := by
          simp [x₀, hri, y₀, hrj]
        by_cases h1 : q.1 = i
        · rw [h1, hx₀_i, hx₀_other q.2 (h1 ▸ hq_lt).ne' (fun h2 ↦ hqp (Prod.ext h1 h2))]
          positivity
        · by_cases h1j : q.1 = j
          · rw [h1j, hx₀_j,
              hx₀_other q.2 (hp_lt.trans (h1j ▸ hq_lt)).ne' (h1j ▸ hq_lt).ne']
            positivity
          · rw [hx₀_other q.1 h1 h1j]
            by_cases h2i : q.2 = i
            · rw [h2i, hx₀_i]; positivity
            · by_cases h2j : q.2 = j
              · rw [h2j, hx₀_j]; positivity
              · rw [hx₀_other q.2 h2i h2j]
                have hlt_val : ((q.1 : ℕ) : ℝ) < ((q.2 : ℕ) : ℝ) := Nat.cast_lt.mpr hq_lt
                linarith
      exact hA_nz hev.symm
    have hB_eval_zero : (isoVar i B).eval Xj = 0 := by
      have hQ0 := isoVar_eval_X_eq_zero hji Q fun x hx ↦ hQ_van x ⟨i, j, hp_lt, hx⟩
      rw [hQB, map_mul, Polynomial.eval_mul] at hQ0
      exact (mul_eq_zero.mp hQ0).resolve_left hA_eval_ne
    obtain ⟨B₁, hBB₁⟩ := X_sub_X_dvd_of_isoVar hji B hB_eval_zero
    obtain ⟨R', hQR'⟩ := hdvd_sq i j hp_lt
    have hAB₁_eq : A * B₁ = (MvPolynomial.X i - MvPolynomial.X j) * R' := by
      apply mul_left_cancel₀ (X_sub_X_ne_zero hp_lt.ne)
      calc (MvPolynomial.X i - MvPolynomial.X j) * (A * B₁)
          = A * ((MvPolynomial.X i - MvPolynomial.X j) * B₁) := by ring
        _ = Q := by rw [← hBB₁, ← hQB]
        _ = (MvPolynomial.X i - MvPolynomial.X j) *
            ((MvPolynomial.X i - MvPolynomial.X j) * R') := by rw [hQR', sq, mul_assoc]
    have hB₁_eval_zero : (isoVar i B₁).eval Xj = 0 := by
      have h0 : (isoVar i A).eval Xj * (isoVar i B₁).eval Xj = 0 := by
        rw [← Polynomial.eval_mul, ← map_mul, hAB₁_eq, map_mul, map_sub, isoVar_X_self,
          isoVar_X_ne hji, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C, sub_self, zero_mul]
      exact (mul_eq_zero.mp h0).resolve_left hA_eval_ne
    obtain ⟨B', hB'⟩ := X_sub_X_dvd_of_isoVar hji B₁ hB₁_eval_zero
    refine ⟨B', ?_⟩
    rw [hQB, hBB₁, hB', show A * ((MvPolynomial.X i - MvPolynomial.X j) *
        ((MvPolynomial.X i - MvPolynomial.X j) * B')) =
      ((MvPolynomial.X i - MvPolynomial.X j) ^ 2 * A) * B' by ring,
      Finset.prod_insert hp_not]
  obtain ⟨Rpoly, hQR⟩ := hdvd Lt Subset.rfl
  let Dpoly : MvPolynomial (Fin n) ℝ :=
    ∏ q ∈ Lt, (MvPolynomial.X q.1 - MvPolynomial.X q.2 : MvPolynomial (Fin n) ℝ) ^ 2
  change Q = Dpoly * Rpoly at hQR
  let x₀ : Fin n → ℝ := fun i ↦ (i : ℝ)
  have hD_pos : 0 < MvPolynomial.eval x₀ Dpoly := by
    dsimp only [Dpoly]; rw [map_prod]
    refine Finset.prod_pos fun q hq ↦ ?_
    rw [map_pow, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_X]
    refine sq_pos_of_ne_zero ?_
    have hlt : (q.1 : ℝ) < (q.2 : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hq).2
    dsimp [x₀]; linarith
  have hD_ne : Dpoly ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hD_pos; linarith
  have hD_hom : Dpoly.IsHomogeneous (n * (n - 1)) := by
    have hcard : 2 * Lt.card = n * (n - 1) := by
      rw [card_lt_pairs n]
      have hev : Even (n * (n - 1)) := by
        cases n with
        | zero => simp
        | succ m => simpa [Nat.add_sub_cancel, mul_comm] using Nat.even_mul_succ_self m
      exact Nat.two_mul_div_two_of_even hev
    rw [← hcard]
    have hp : (∏ q ∈ Lt, (MvPolynomial.X q.1 - MvPolynomial.X q.2 :
        MvPolynomial (Fin n) ℝ) ^ 2).IsHomogeneous (∑ _q ∈ Lt, 2) :=
      MvPolynomial.IsHomogeneous.prod _ _ _ fun q _ ↦
        ((MvPolynomial.isHomogeneous_X ℝ q.1).sub (MvPolynomial.isHomogeneous_X ℝ q.2)).pow 2
    simpa [Finset.sum_const, smul_eq_mul, mul_comm] using hp
  by_cases hQ0 : Q = 0
  · subst hQ0; exact ⟨0, fun x ↦ by simp⟩
  · have hR_ne : Rpoly ≠ 0 := fun h0 ↦ hQ0 (by rw [hQR, h0, mul_zero])
    have hdeg_Q : Q.totalDegree = n * (n - 1) := hQ_hom.totalDegree hQ0
    have hdeg_D : Dpoly.totalDegree = n * (n - 1) := hD_hom.totalDegree hD_ne
    have hdeg_mul := MvPolynomial.totalDegree_mul_of_isDomain hD_ne hR_ne
    rw [← hQR, hdeg_Q, hdeg_D] at hdeg_mul
    have hdeg_R : Rpoly.totalDegree = 0 := by omega
    have hR_C : Rpoly = MvPolynomial.C (Rpoly.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg_R
    refine ⟨Rpoly.coeff 0, fun x ↦ ?_⟩
    rw [hQR, map_mul, mul_comm]
    refine congrArg₂ (· * ·) (by nth_rw 1 [hR_C]; simp) ?_
    dsimp only [Dpoly]; rw [map_prod]
    exact Finset.prod_congr rfl fun q _ ↦ by simp

/-- Diagonal matrix `diag x` viewed in `symmMatricesSubmodule n ℝ`. -/
def symmDiagSubmodule {n : ℕ} (x : Fin n → ℝ) : symmMatricesSubmodule n ℝ :=
  ⟨Matrix.diagonal x, mem_symmMatricesSubmodule.mpr (Matrix.isSymm_diagonal x)⟩

/-- Planar `(i, j)`-rotation in `SO(n)` (`i ≠ j`) conjugating `diag x` to `diag (x ∘ swap i j)`. -/
private lemma exists_so_swap_diag {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    ∃ g : Matrix.specialOrthogonalGroup (Fin n) ℝ, ∀ x : Fin n → ℝ,
      conjSymmMatrix g (symmDiagSubmodule x) = symmDiagSubmodule (x ∘ Equiv.swap i j) := by
  let d : Fin n → ℝ := Function.update 1 j (-1)
  let M : Matrix (Fin n) (Fin n) ℝ := (Matrix.diagonal d).submatrix (Equiv.swap i j) id
  have hd_sq (r : Fin n) : d r * d r = 1 := by by_cases hr : r = j <;> simp [d, hr]
  have hM_apply (r s : Fin n) : M r s = if Equiv.swap i j r = s then d s else 0 := by
    split_ifs with h <;> simp [M, h]
  have hMtM : Mᵀ * M = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (Equiv.swap i j a)]
    · by_cases hab : a = b
      · subst hab; simp [hM_apply, hd_sq]
      · simp [hM_apply, hab]
    · intro r _ hr
      have hne : Equiv.swap i j r ≠ a :=
        fun h ↦ hr ((Equiv.swap i j).injective (by simpa using h))
      simp [hM_apply, hne]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hM_orth : M ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hMtM
  have hM_det : M.det = 1 := by
    dsimp only [M]
    rw [Matrix.det_permute, Equiv.Perm.sign_swap hij, Matrix.det_diagonal,
      Finset.prod_eq_single j (fun r _ hr ↦ by simp [d, hr])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [d]
  refine ⟨⟨M, hM_orth, hM_det⟩, fun x ↦ Subtype.ext ?_⟩
  rw [coe_conjSymmMatrix]
  ext r s
  change ((M * Matrix.diagonal x) * Mᵀ) r s = Matrix.diagonal (x ∘ Equiv.swap i j) r s
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, hM_apply]
  rw [Finset.sum_eq_single (Equiv.swap i j r)]
  · by_cases hrs : r = s
    · subst hrs
      simp only [↓reduceIte, Matrix.diagonal_apply_eq, Function.comp_apply]
      rw [mul_right_comm, hd_sq, one_mul]
    · have hne : Equiv.swap i j s ≠ Equiv.swap i j r :=
        fun h ↦ hrs ((Equiv.swap i j).injective h.symm)
      simp [hrs, hne]
  · intro k _ hk; simp [Ne.symm hk]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Polynomial map sending `P ∈ MvPolynomial (SymmMatrixIdx n) ℝ` to its restriction along
`x ↦ symmDiagSubmodule x`. -/
noncomputable def restrictToDiagMvPoly (n : ℕ) :
    MvPolynomial (SymmMatrixIdx n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
  MvPolynomial.aeval fun p ↦
    ∑ i : Fin n,
      MvPolynomial.C (((symmMatricesOrthonormalBasis n).repr
        (symmDiagSubmodule (Pi.single i 1))).ofLp p) * MvPolynomial.X i

theorem eval_restrictToDiagMvPoly {n : ℕ} (P : MvPolynomial (SymmMatrixIdx n) ℝ)
    (x : Fin n → ℝ) :
    MvPolynomial.eval x (restrictToDiagMvPoly n P) =
      MvPolynomial.eval ((symmMatricesOrthonormalBasis n).repr (symmDiagSubmodule x)) P := by
  have hx : symmDiagSubmodule x = ∑ i : Fin n, x i • symmDiagSubmodule (Pi.single i 1) := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simp only [SetLike.val_smul, symmDiagSubmodule]
    ext r s; rw [Matrix.sum_apply]
    by_cases hrs : r = s
    · subst hrs
      rw [Matrix.diagonal_apply_eq, Finset.sum_eq_single r]
      · simp
      · intro i _ hir; simp [Ne.symm hir]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · rw [Matrix.diagonal_apply_ne _ hrs]
      exact (Finset.sum_eq_zero fun i _ ↦ by simp [hrs]).symm
  have hcoord (p : SymmMatrixIdx n) :
      MvPolynomial.eval x (restrictToDiagMvPoly n (MvPolynomial.X p)) =
        ((symmMatricesOrthonormalBasis n).repr (symmDiagSubmodule x)).ofLp p := by
    dsimp only [restrictToDiagMvPoly]
    rw [MvPolynomial.aeval_X, map_sum]
    have hrep := congrArg (fun Y ↦ ((symmMatricesOrthonormalBasis n).repr Y).ofLp p) hx
    rw [map_sum] at hrep
    simp only [WithLp.ofLp_sum, Finset.sum_apply, map_smul, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul] at hrep
    rw [hrep]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
  induction P using MvPolynomial.induction_on with
  | C a => simp [restrictToDiagMvPoly]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p idx hp => simp [map_mul, hp, hcoord idx]

theorem isHomogeneous_restrictToDiagMvPoly {n d : ℕ} {P : MvPolynomial (SymmMatrixIdx n) ℝ}
    (hP : P.IsHomogeneous d) :
    (restrictToDiagMvPoly n P).IsHomogeneous d := by
  dsimp only [restrictToDiagMvPoly]
  rw [← one_mul d]
  exact hP.aeval _ fun p ↦
    MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ MvPolynomial.isHomogeneous_C_mul_X _ i

/-- **§1.9 Lax–Domokos Uniqueness of $D$ up to Scalar (`main.tex:570-573`)**:
any `SO(n)`-invariant homogeneous polynomial `P` of degree `n(n-1)` on `Sym_n(ℝ)` that vanishes
on `{X | X.charpoly.discr = 0}` is a scalar multiple `c * D(X)` of the discriminant. -/
theorem exists_const_mul_discriminant_of_so_invariant_vanishing {n : ℕ}
    (P : MvPolynomial (SymmMatrixIdx n) ℝ)
    (hP_hom : P.IsHomogeneous (n * (n - 1)))
    (hP_so : ∀ (g : Matrix.specialOrthogonalGroup (Fin n) ℝ) (X : symmMatricesSubmodule n ℝ),
      MvPolynomial.eval ((symmMatricesOrthonormalBasis n).repr (conjSymmMatrix g X)) P =
        MvPolynomial.eval ((symmMatricesOrthonormalBasis n).repr X) P)
    (hP_van : ∀ X : symmMatricesSubmodule n ℝ,
      (X : Matrix (Fin n) (Fin n) ℝ).charpoly.discr = 0 →
        MvPolynomial.eval ((symmMatricesOrthonormalBasis n).repr X) P = 0) :
    ∃ c : ℝ, ∀ X : symmMatricesSubmodule n ℝ,
      MvPolynomial.eval ((symmMatricesOrthonormalBasis n).repr X) P =
        c * (X : Matrix (Fin n) (Fin n) ℝ).charpoly.discr := by
  let Q := restrictToDiagMvPoly n P
  have hQ_hom : Q.IsHomogeneous (n * (n - 1)) := isHomogeneous_restrictToDiagMvPoly hP_hom
  have hQ_symm : ∀ i j : Fin n, i < j → MvPolynomial.rename (Equiv.swap i j) Q = Q := by
    intro i j hij
    obtain ⟨g, hg⟩ := exists_so_swap_diag i j hij.ne
    refine MvPolynomial.funext fun x ↦ ?_
    rw [MvPolynomial.eval_rename, eval_restrictToDiagMvPoly, eval_restrictToDiagMvPoly,
      ← hg x, hP_so]
  have hQ_van : ∀ x : Fin n → ℝ,
      (∃ i j : Fin n, i < j ∧ x i = x j) → MvPolynomial.eval x Q = 0 := by
    rintro x ⟨i, j, hij, heq⟩
    rw [eval_restrictToDiagMvPoly]
    refine hP_van (symmDiagSubmodule x) ?_
    change (Matrix.diagonal x).charpoly.discr = 0
    rw [discr_charpoly_diagonal_eq_prod]
    have hmem_ij : (i, j) ∈
        ((Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter fun q ↦ q.1 < q.2) :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩, hij⟩
    exact Finset.prod_eq_zero hmem_ij (by dsimp; rw [heq, sub_self, zero_pow (by norm_num)])
  obtain ⟨c, hc_diag⟩ := exists_const_mul_prod_sq_of_symm_vanishing Q hQ_hom hQ_symm hQ_van
  refine ⟨c, fun X ↦ ?_⟩
  let hXh : X.1.IsHermitian := symmMatricesSubmodule_isSymm X
  obtain ⟨g, hg⟩ := exists_specialOrthogonal_conj_diagonal (symmMatricesSubmodule_isSymm X)
  have hX_eq : X = conjSymmMatrix g (symmDiagSubmodule hXh.eigenvalues) := Subtype.ext hg
  have hd_eq : (symmDiagSubmodule hXh.eigenvalues : Matrix (Fin n) (Fin n) ℝ).charpoly.discr =
      X.1.charpoly.discr := by
    rw [congrArg (fun Y : symmMatricesSubmodule n ℝ ↦ Y.1.charpoly.discr) hX_eq,
      charpoly_discr_conjSymmMatrix]
  rw [congrArg (fun Y ↦ MvPolynomial.eval ((symmMatricesOrthonormalBasis n).repr Y) P) hX_eq,
    hP_so g, ← eval_restrictToDiagMvPoly, hc_diag, ← discr_charpoly_diagonal_eq_prod, ← hd_eq]
  rfl

/-! #### $L^2$ Inner Product on Homogeneous Polynomials on $\mathrm{Sym}_n(\mathbb{R})$ -/

/-- $L^2$ inner product on `MvPolynomial.homogeneousSubmodule (SymmMatrixIdx n) ℝ d` integrated
against `uniformSphereMeasure (EuclideanSpace ℝ (SymmMatrixIdx n))`. -/
noncomputable def symmSphereL2Inner {n d : ℕ}
    (P Q : MvPolynomial.homogeneousSubmodule (SymmMatrixIdx n) ℝ d) : ℝ :=
  ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (SymmMatrixIdx n)) 1,
    MvPolynomial.eval (v : EuclideanSpace ℝ (SymmMatrixIdx n)).ofLp P.1 *
      MvPolynomial.eval (v : EuclideanSpace ℝ (SymmMatrixIdx n)).ofLp Q.1
    ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (SymmMatrixIdx n))

private lemma continuous_eval_symmSphere {n : ℕ} (P : MvPolynomial (SymmMatrixIdx n) ℝ) :
    Continuous (fun v : Metric.sphere (0 : EuclideanSpace ℝ (SymmMatrixIdx n)) 1 ↦
      MvPolynomial.eval (v : EuclideanSpace ℝ (SymmMatrixIdx n)).ofLp P) := by
  have h1 : Continuous (fun v : Metric.sphere (0 : EuclideanSpace ℝ (SymmMatrixIdx n)) 1 ↦
      (v : EuclideanSpace ℝ (SymmMatrixIdx n)).ofLp) :=
    (PiLp.continuous_ofLp 2 _).comp continuous_subtype_val
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using continuous_const
  | add p q hp hq =>
    have : (fun v : Metric.sphere (0 : EuclideanSpace ℝ (SymmMatrixIdx n)) 1 ↦
        MvPolynomial.eval (v : EuclideanSpace ℝ (SymmMatrixIdx n)).ofLp (p + q)) =
      fun v : Metric.sphere (0 : EuclideanSpace ℝ (SymmMatrixIdx n)) 1 ↦
        MvPolynomial.eval (v : EuclideanSpace ℝ (SymmMatrixIdx n)).ofLp p +
          MvPolynomial.eval (v : EuclideanSpace ℝ (SymmMatrixIdx n)).ofLp q := by ext v; simp
    rw [this]; exact hp.add hq
  | mul_X p idx hp =>
    have : (fun v : Metric.sphere (0 : EuclideanSpace ℝ (SymmMatrixIdx n)) 1 ↦
        MvPolynomial.eval (v : EuclideanSpace ℝ (SymmMatrixIdx n)).ofLp (p * MvPolynomial.X idx)) =
      fun v : Metric.sphere (0 : EuclideanSpace ℝ (SymmMatrixIdx n)) 1 ↦
        MvPolynomial.eval (v : EuclideanSpace ℝ (SymmMatrixIdx n)).ofLp p *
          (v : EuclideanSpace ℝ (SymmMatrixIdx n)).ofLp idx := by ext v; simp
    rw [this]; exact hp.mul ((continuous_apply idx).comp h1)

private lemma integrable_eval_mul_symmSphere {n : ℕ} (p q : MvPolynomial (SymmMatrixIdx n) ℝ) :
    Integrable (fun v : Metric.sphere (0 : EuclideanSpace ℝ (SymmMatrixIdx n)) 1 ↦
      MvPolynomial.eval (v : EuclideanSpace ℝ (SymmMatrixIdx n)).ofLp p *
        MvPolynomial.eval (v : EuclideanSpace ℝ (SymmMatrixIdx n)).ofLp q)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (SymmMatrixIdx n))) :=
  ((continuous_eval_symmSphere p).mul
    (continuous_eval_symmSphere q)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem symmSphereL2Inner_conjSymm {n : ℕ}
    (g : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (P Q : symmDiscriminantVanishingSubmodule n) :
    symmSphereL2Inner (symmVanishingAction g P).1 (symmVanishingAction g Q).1 =
      symmSphereL2Inner P.1 Q.1 := by
  let b := symmMatricesOrthonormalBasis n
  let e : EuclideanSpace ℝ (SymmMatrixIdx n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (SymmMatrixIdx n) :=
    b.repr.symm.trans ((conjSymmMatrix g).trans b.repr)
  let f : Metric.sphere (0 : EuclideanSpace ℝ (SymmMatrixIdx n)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (SymmMatrixIdx n)) 1 :=
    Subtype.map e fun v hv ↦ by simpa using hv
  have hmap : (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (SymmMatrixIdx n))).map
      f = TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (SymmMatrixIdx n)) :=
    e.map_uniformSphereMeasure
  have hf_meas : Measurable f := e.continuous.measurable.subtype_map _
  have hcont : Continuous (fun v : Metric.sphere (0 : EuclideanSpace ℝ (SymmMatrixIdx n)) 1 ↦
      MvPolynomial.eval (v : EuclideanSpace ℝ (SymmMatrixIdx n)).ofLp P.1.1 *
        MvPolynomial.eval (v : EuclideanSpace ℝ (SymmMatrixIdx n)).ofLp Q.1.1) :=
    (continuous_eval_symmSphere P.1.1).mul (continuous_eval_symmSphere Q.1.1)
  have hm := integral_map
    (μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (SymmMatrixIdx n)))
    hf_meas.aemeasurable hcont.aestronglyMeasurable
  rw [hmap] at hm
  dsimp only [symmSphereL2Inner]
  rw [hm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  dsimp only [f, Subtype.map, symmVanishingAction, LinearMap.coe_mk, AddHom.coe_mk]
  have hev : (e v.1).ofLp =
      symmActionMatrix g *ᵥ (v : EuclideanSpace ℝ (SymmMatrixIdx n)).ofLp := by
    have hr := repr_conjSymmMatrix g (b.repr.symm v.1)
    simpa [e, b] using hr
  rw [MvPolynomial.eval_linearSubst, MvPolynomial.eval_linearSubst, hev]

theorem symmSphereL2Inner_self_eq_zero_iff {n d : ℕ} (hn : 1 ≤ n)
    (P : MvPolynomial.homogeneousSubmodule (SymmMatrixIdx n) ℝ d) :
    symmSphereL2Inner P P = 0 ↔ P = 0 := by
  let p₀ : SymmMatrixIdx n := ⟨toLex (⟨0, hn⟩, ⟨0, hn⟩), le_rfl⟩
  have : Nonempty (SymmMatrixIdx n) := ⟨p₀⟩
  constructor
  · intro h0
    dsimp only [symmSphereL2Inner] at h0
    have hnn : 0 ≤ fun v : Metric.sphere (0 : EuclideanSpace ℝ (SymmMatrixIdx n)) 1 ↦
        MvPolynomial.eval (v : EuclideanSpace ℝ (SymmMatrixIdx n)).ofLp P.1 *
          MvPolynomial.eval (v : EuclideanSpace ℝ (SymmMatrixIdx n)).ofLp P.1 :=
      fun _ ↦ mul_self_nonneg _
    have hae := (integral_eq_zero_iff_of_nonneg hnn
      (integrable_eval_mul_symmSphere P.1 P.1)).mp h0
    have hcont := (continuous_eval_symmSphere P.1).mul (continuous_eval_symmSphere P.1)
    have hzero_sphere : ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (SymmMatrixIdx n)) 1,
        MvPolynomial.eval (v : EuclideanSpace ℝ (SymmMatrixIdx n)).ofLp P.1 = 0 := fun v ↦ by
      by_contra hne
      have hopen := isOpen_ne_fun hcont (continuous_const (y := (0 : ℝ)))
      have hmem : v ∈ {w : Metric.sphere (0 : EuclideanSpace ℝ (SymmMatrixIdx n)) 1 |
          MvPolynomial.eval (w : EuclideanSpace ℝ (SymmMatrixIdx n)).ofLp P.1 *
            MvPolynomial.eval (w : EuclideanSpace ℝ (SymmMatrixIdx n)).ofLp P.1 ≠ 0} :=
        mul_ne_zero hne hne
      have hsupp : v ∈ (TauCeti.Probability.uniformSphereMeasure
          (EuclideanSpace ℝ (SymmMatrixIdx n))).support := by
        rw [TauCeti.Probability.support_uniformSphereMeasure]; exact Set.mem_univ v
      have hpos := ((Measure.mem_support_iff_forall v).mp hsupp _ (hopen.mem_nhds hmem)).ne'
      exact hpos (ae_iff.mp hae)
    apply Subtype.ext
    refine P.2.eq_zero_of_forall_eval_eq_zero fun x ↦ ?_
    by_cases hx : x = 0
    · subst hx
      by_cases hd0 : d = 0
      · subst hd0
        let v0 : EuclideanSpace ℝ (SymmMatrixIdx n) := EuclideanSpace.single p₀ 1
        let e0 : Metric.sphere (0 : EuclideanSpace ℝ (SymmMatrixIdx n)) 1 :=
          ⟨v0, by
            rw [mem_sphere_zero_iff_norm]
            have hsq : ‖v0‖ ^ 2 = 1 := by
              rw [EuclideanSpace.real_norm_sq_eq]; simp [v0, PiLp.single_apply]
            nlinarith [norm_nonneg v0]⟩
        have hsc := P.2.eval_smul (0 : ℝ) (e0 : EuclideanSpace ℝ (SymmMatrixIdx n)).ofLp
        simpa [hzero_sphere e0] using hsc
      · have hsc := P.2.eval_smul (0 : ℝ) (0 : SymmMatrixIdx n → ℝ)
        simpa [zero_pow hd0] using hsc
    · let vx : EuclideanSpace ℝ (SymmMatrixIdx n) := WithLp.toLp 2 x
      have hvx : vx ≠ 0 := fun h ↦ hx (by simpa [vx] using congrArg WithLp.ofLp h)
      let u : Metric.sphere (0 : EuclideanSpace ℝ (SymmMatrixIdx n)) 1 :=
        ⟨‖vx‖⁻¹ • vx, by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hvx)]⟩
      have hx_eq : x = ‖vx‖ • (u : EuclideanSpace ℝ (SymmMatrixIdx n)).ofLp := by
        ext p; simp [u, vx, mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr hvx)]
      rw [hx_eq]
      have hsc := P.2.eval_smul ‖vx‖ (u : EuclideanSpace ℝ (SymmMatrixIdx n)).ofLp
      simpa [hzero_sphere u] using hsc
  · rintro rfl; simp [symmSphereL2Inner]

/-- **§1.9 Domokos's General $SO(n)$-Submodule Theorem (`main.tex:567-580`)**:
let `W` be any nonzero `SO(n)`-invariant subspace of `V = symmDiscriminantVanishingSubmodule n`
(for `1 ≤ n`; when `n = 0`, `l(D) ≤ 1 = dim V`). Then `D(X)` is a sum of `Module.finrank ℝ W`
squares of polynomials in `W`, and consequently `symmDiscriminantSosLength n ≤ Module.finrank ℝ W`.
Moreover, for any `symmSphereL2Inner`-orthonormal basis `φ` of `W` (`1 ≤ n`),
`∑ j, φ_j(X)^2 = c * D(X)` with `c > 0`. -/
theorem domokos_sos_and_length_le_of_so_invariant_submodule {n : ℕ}
    (W : Submodule ℝ (symmDiscriminantVanishingSubmodule n))
    (hW_ne : W ≠ ⊥)
    (hW_inv : ∀ (g : Matrix.specialOrthogonalGroup (Fin n) ℝ) (w : W),
      symmVanishingAction g w.1 ∈ W) :
    (∃ f : Fin (Module.finrank ℝ W) → W,
      ∀ X : symmMatricesSubmodule n ℝ,
        (X : Matrix (Fin n) (Fin n) ℝ).charpoly.discr =
          ∑ k : Fin (Module.finrank ℝ W),
            (MvPolynomial.eval ((symmMatricesOrthonormalBasis n).repr X) (f k).1.1.1) ^ 2) ∧
    symmDiscriminantSosLength n ≤ Module.finrank ℝ W := by
  by_cases hn0 : n = 0
  · subst hn0
    have hpos : 0 < Module.finrank ℝ W :=
      Nat.pos_of_ne_zero fun h0 ↦ hW_ne (Submodule.finrank_eq_zero.mp h0)
    have hdimV : Module.finrank ℝ (symmDiscriminantVanishingSubmodule 0) ≤ 1 := by
      refine (Submodule.finrank_le _).trans ?_
      rw [TauCeti.finrank_homogeneousSubmodule_eq_multichoose]
      simp
    have hdimW : Module.finrank ℝ W = 1 := by
      have hle := (Submodule.finrank_le W).trans hdimV
      omega
    have h1_mem : (⟨⟨1, MvPolynomial.isHomogeneous_one _ _⟩, fun X hX ↦ by
        have hd1 : (X : Matrix (Fin 0) (Fin 0) ℝ).charpoly.discr = 1 := by
          have : X.1 = Matrix.diagonal (Fin.elim0 : Fin 0 → ℝ) := Matrix.ext fun i ↦ Fin.elim0 i
          rw [this, discr_charpoly_diagonal_eq_prod]; simp
        linarith⟩ : symmDiscriminantVanishingSubmodule 0) ∈ W := by
      have htop : W = ⊤ := Submodule.eq_top_of_finrank_eq
        (le_antisymm (Submodule.finrank_le W) (by omega))
      rw [htop]; trivial
    let f : Fin (Module.finrank ℝ W) → W := fun _ ↦ ⟨_, h1_mem⟩
    have hf : ∀ X : symmMatricesSubmodule 0 ℝ,
        (X : Matrix (Fin 0) (Fin 0) ℝ).charpoly.discr =
          ∑ k : Fin (Module.finrank ℝ W),
            (MvPolynomial.eval ((symmMatricesOrthonormalBasis 0).repr X) (f k).1.1.1) ^ 2 := by
      intro X
      have hd1 : (X : Matrix (Fin 0) (Fin 0) ℝ).charpoly.discr = 1 := by
        have : X.1 = Matrix.diagonal (Fin.elim0 : Fin 0 → ℝ) := Matrix.ext fun i ↦ Fin.elim0 i
        rw [this, discr_charpoly_diagonal_eq_prod]; simp
      have hterm (k : Fin (Module.finrank ℝ W)) :
          (MvPolynomial.eval ((symmMatricesOrthonormalBasis 0).repr X) (f k).1.1.1) ^ 2 = 1 := by
        change (MvPolynomial.eval _ (1 : MvPolynomial _ ℝ)) ^ 2 = 1; simp
      rw [hd1, Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, hdimW]; norm_num
    exact ⟨⟨f, hf⟩, symmDiscriminantSosLength_le_of_exists_sum_sq (fun k ↦ (f k).1.1.1) hf⟩
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  -- Equip `W` with the `SO(n)`-invariant `symmSphereL2Inner` inner product
  let core : InnerProductSpace.Core ℝ W :=
    { inner := fun u v ↦ symmSphereL2Inner u.1.1 v.1.1
      conj_inner_symm := fun u v ↦ by
        simp only [starRingEnd_apply, star_trivial, symmSphereL2Inner, mul_comm]
      re_inner_nonneg := fun u ↦ by
        simp only [RCLike.re_to_real, symmSphereL2Inner]
        exact integral_nonneg fun _ ↦ mul_self_nonneg _
      definite := fun u hu ↦
        Subtype.ext <| Subtype.ext <| (symmSphereL2Inner_self_eq_zero_iff hn1 u.1.1).mp hu
      add_left := fun u v w ↦ by
        simp only [symmSphereL2Inner]
        have : (fun x : Metric.sphere (0 : EuclideanSpace ℝ (SymmMatrixIdx n)) 1 ↦
            MvPolynomial.eval (x : EuclideanSpace ℝ (SymmMatrixIdx n)).ofLp (u + v).1.1.1 *
              MvPolynomial.eval (x : EuclideanSpace ℝ (SymmMatrixIdx n)).ofLp w.1.1.1) =
          fun x : Metric.sphere (0 : EuclideanSpace ℝ (SymmMatrixIdx n)) 1 ↦
            MvPolynomial.eval (x : EuclideanSpace ℝ (SymmMatrixIdx n)).ofLp u.1.1.1 *
                MvPolynomial.eval (x : EuclideanSpace ℝ (SymmMatrixIdx n)).ofLp w.1.1.1 +
              MvPolynomial.eval (x : EuclideanSpace ℝ (SymmMatrixIdx n)).ofLp v.1.1.1 *
                MvPolynomial.eval (x : EuclideanSpace ℝ (SymmMatrixIdx n)).ofLp w.1.1.1 := by
          ext x; change MvPolynomial.eval _ (u.1.1.1 + v.1.1.1) * _ = _; rw [map_add, add_mul]
        rw [this]
        exact integral_add (integrable_eval_mul_symmSphere u.1.1.1 w.1.1.1)
          (integrable_eval_mul_symmSphere v.1.1.1 w.1.1.1)
      smul_left := fun u v r ↦ by
        simp only [symmSphereL2Inner, starRingEnd_apply, star_trivial]
        have : (fun x : Metric.sphere (0 : EuclideanSpace ℝ (SymmMatrixIdx n)) 1 ↦
            MvPolynomial.eval (x : EuclideanSpace ℝ (SymmMatrixIdx n)).ofLp (r • u).1.1.1 *
              MvPolynomial.eval (x : EuclideanSpace ℝ (SymmMatrixIdx n)).ofLp v.1.1.1) =
          fun x : Metric.sphere (0 : EuclideanSpace ℝ (SymmMatrixIdx n)) 1 ↦
            r * (MvPolynomial.eval (x : EuclideanSpace ℝ (SymmMatrixIdx n)).ofLp u.1.1.1 *
              MvPolynomial.eval (x : EuclideanSpace ℝ (SymmMatrixIdx n)).ofLp v.1.1.1) := by
          ext x
          change MvPolynomial.eval _ (r • u.1.1.1) * _ = _
          rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, mul_assoc]
        rw [this, integral_const_mul] }
  let _ : NormedAddCommGroup W := core.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ W := InnerProductSpace.ofCore core.toCore
  let m := Module.finrank ℝ W
  let φ : OrthonormalBasis (Fin m) ℝ W := stdOrthonormalBasis ℝ W
  let actW (g : Matrix.specialOrthogonalGroup (Fin n) ℝ) : W →ₗ[ℝ] W :=
    { toFun := fun u ↦ ⟨symmVanishingAction g u.1, hW_inv g u⟩
      map_add' := fun u v ↦ Subtype.ext (map_add _ u.1 v.1)
      map_smul' := fun r u ↦ Subtype.ext (map_smul _ r u.1) }
  let Fpoly : MvPolynomial (SymmMatrixIdx n) ℝ := ∑ j : Fin m, ((φ j).1.1.1) ^ 2
  have hF_hom : Fpoly.IsHomogeneous (n * (n - 1)) := by
    have hdeg2 : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
      have hev : Even (n * (n - 1)) := by
        cases n with
        | zero => simp
        | succ k => simpa [Nat.add_sub_cancel, mul_comm] using Nat.even_mul_succ_self k
      exact Nat.two_mul_div_two_of_even hev
    rw [← hdeg2]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦ ?_
    simpa [two_mul, sq] using (φ j).1.1.2.mul (φ j).1.1.2
  have hF_eval (X : symmMatricesSubmodule n ℝ) :
      MvPolynomial.eval ((symmMatricesOrthonormalBasis n).repr X) Fpoly =
        ∑ j : Fin m, (MvPolynomial.eval ((symmMatricesOrthonormalBasis n).repr X)
          (φ j).1.1.1) ^ 2 := by
    dsimp only [Fpoly]; rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ map_pow _ _ 2
  --Orthogonal coordinate matrix of `actW g` in `φ` gives `SO(n)`-invariance of `Fpoly`
  have hF_so : ∀ (g : Matrix.specialOrthogonalGroup (Fin n) ℝ) (X : symmMatricesSubmodule n ℝ),
      MvPolynomial.eval ((symmMatricesOrthonormalBasis n).repr (conjSymmMatrix g X)) Fpoly =
        MvPolynomial.eval ((symmMatricesOrthonormalBasis n).repr X) Fpoly := by
    intro g X
    rw [hF_eval, hF_eval]
    let evX : W →ₗ[ℝ] ℝ :=
      { toFun := fun u ↦ MvPolynomial.eval ((symmMatricesOrthonormalBasis n).repr X) u.1.1.1
        map_add' := fun u v ↦ by
          change MvPolynomial.eval _ (u.1.1.1 + v.1.1.1) = _; rw [map_add]
        map_smul' := fun r u ↦ by
          change MvPolynomial.eval _ (r • u.1.1.1) = _
          simp [MvPolynomial.smul_eq_C_mul] }
    let A : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun k j ↦ ⟪φ k, actW g (φ j)⟫_ℝ
    have hact_expand (j : Fin m) : actW g (φ j) = ∑ k : Fin m, A k j • φ k := by
      simpa [A] using (φ.sum_repr' (actW g (φ j))).symm
    have hAtA : Aᵀ * A = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hin_ij : ⟪actW g (φ i), actW g (φ j)⟫_ℝ = if i = j then 1 else 0 := by
        change symmSphereL2Inner (symmVanishingAction g (φ i).1).1
          (symmVanishingAction g (φ j).1).1 = _
        rw [symmSphereL2Inner_conjSymm]
        exact orthonormal_iff_ite.mp φ.orthonormal i j
      rw [← hin_ij, hact_expand i, sum_inner]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [real_inner_smul_left]; rfl
    have hAAt : A * Aᵀ = 1 := mul_eq_one_comm.mp hAtA
    let v : Fin m → ℝ := fun k ↦ evX (φ k)
    have hlhs : ∑ j : Fin m, (MvPolynomial.eval
        ((symmMatricesOrthonormalBasis n).repr (conjSymmMatrix g X)) (φ j).1.1.1) ^ 2 =
        ∑ j : Fin m, (∑ k : Fin m, A k j * v k) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← eval_symmVanishingAction]
      have hev_j : MvPolynomial.eval ((symmMatricesOrthonormalBasis n).repr X)
          (symmVanishingAction g (φ j).1).1.1 = evX (actW g (φ j)) := rfl
      rw [hev_j, hact_expand j, map_sum]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ map_smul evX (A k j) (φ k)
    rw [hlhs]
    calc ∑ j : Fin m, (∑ k : Fin m, A k j * v k) ^ 2
        = ∑ j : Fin m, ∑ k₁ : Fin m, ∑ k₂ : Fin m, (A k₁ j * A k₂ j) * (v k₁ * v k₂) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k₂ _ ↦ by ring
      _ = ∑ k₁ : Fin m, ∑ k₂ : Fin m, (∑ j : Fin m, A k₁ j * A k₂ j) * (v k₁ * v k₂) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k₂ _ ↦ (Finset.sum_mul _ _ _).symm
      _ = ∑ k₁ : Fin m, (v k₁) ^ 2 := by
          refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
          rw [Finset.sum_eq_single k₁]
          · have h1 := congrFun (congrFun hAAt k₁) k₁
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h1
            rw [h1, one_mul, sq]
          · intro k₂ _ hk₂
            have h0 := congrFun (congrFun hAAt k₁) k₂
            simp only [Matrix.mul_apply, Matrix.transpose_apply,
              Matrix.one_apply_ne (Ne.symm hk₂)] at h0
            rw [h0, zero_mul]
          · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hF_van : ∀ X : symmMatricesSubmodule n ℝ,
      (X : Matrix (Fin n) (Fin n) ℝ).charpoly.discr = 0 →
        MvPolynomial.eval ((symmMatricesOrthonormalBasis n).repr X) Fpoly = 0 := fun X hX ↦ by
    rw [hF_eval]; exact Finset.sum_eq_zero fun j _ ↦ by rw [(φ j).1.2 X hX, zero_pow (by norm_num)]
  obtain ⟨c, hc_eq⟩ :=
    exists_const_mul_discriminant_of_so_invariant_vanishing Fpoly hF_hom hF_so hF_van
  have hc_nn : 0 ≤ c := by
    let X₀ := symmDiagSubmodule (fun i : Fin n ↦ (i : ℝ))
    have hF0 : 0 ≤ MvPolynomial.eval ((symmMatricesOrthonormalBasis n).repr X₀) Fpoly := by
      rw [hF_eval]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hD0 : 0 < (X₀ : Matrix (Fin n) (Fin n) ℝ).charpoly.discr := by
      change 0 < (Matrix.diagonal fun i : Fin n ↦ (i : ℝ)).charpoly.discr
      rw [discr_charpoly_diagonal_eq_prod]
      exact Finset.prod_pos fun q hq ↦ sq_pos_of_ne_zero (sub_ne_zero.mpr (by
        have hlt : (q.1 : ℝ) < (q.2 : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hq).2
        exact hlt.ne))
    rw [hc_eq X₀] at hF0; exact nonneg_of_mul_nonneg_left hF0 hD0
  have hc_pos : 0 < c := by
    rcases eq_or_lt_of_le hc_nn with rfl | hpos
    · exfalso
      have hm_pos : 0 < m :=
        Nat.pos_of_ne_zero fun h0 ↦ hW_ne (Submodule.finrank_eq_zero.mp h0)
      let j₀ : Fin m := ⟨0, hm_pos⟩
      have hφ_ne : φ j₀ ≠ 0 := φ.orthonormal.ne_zero j₀
      have hpol_zero : (φ j₀).1.1 = 0 := by
        apply Subtype.ext
        refine (φ j₀).1.1.2.eq_zero_of_forall_eval_eq_zero fun v ↦ ?_
        let X := symmMatrixOfCoord n v
        rw [← repr_symmMatrixOfCoord v]
        have hsum0 : ∑ j : Fin m,
            (MvPolynomial.eval ((symmMatricesOrthonormalBasis n).repr X) (φ j).1.1.1) ^ 2 = 0 := by
          rw [← hF_eval X, hc_eq X, zero_mul]
        have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hsum0 j₀
          (Finset.mem_univ j₀)
        exact sq_eq_zero_iff.mp hj0
      exact hφ_ne (Subtype.ext (Subtype.ext hpol_zero))
    · exact hpos
  let f : Fin m → W := fun j ↦ (Real.sqrt c)⁻¹ • φ j
  have hf : ∀ X : symmMatricesSubmodule n ℝ,
      (X : Matrix (Fin n) (Fin n) ℝ).charpoly.discr =
        ∑ j : Fin m,
          (MvPolynomial.eval ((symmMatricesOrthonormalBasis n).repr X) (f j).1.1.1) ^ 2 := by
    intro X
    have hsum : ∑ j : Fin m,
        (MvPolynomial.eval ((symmMatricesOrthonormalBasis n).repr X) (f j).1.1.1) ^ 2 =
        c⁻¹ * MvPolynomial.eval ((symmMatricesOrthonormalBasis n).repr X) Fpoly := by
      rw [hF_eval, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change (MvPolynomial.eval _ ((Real.sqrt c)⁻¹ • (φ j).1.1.1)) ^ 2 = _
      rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, mul_pow, inv_pow,
        Real.sq_sqrt hc_pos.le]
    rw [hsum, hc_eq X, ← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
  exact ⟨⟨f, hf⟩, symmDiscriminantSosLength_le_of_exists_sum_sq (fun j ↦ (f j).1.1.1) hf⟩

/-! ### §1.9 Domokos's Embedding $H(n, n) \hookrightarrow_{SO(n)} V$ and $l(D) \le \dim H(n, n)$ -/

/-- Universal Krylov-Vandermonde polynomial `det ((X^j y)_i)` in
`MvPolynomial (Fin n) (MvPolynomial (SymmMatrixIdx n) ℝ)`. -/
noncomputable def univKrylovPoly (n : ℕ) :
    MvPolynomial (Fin n) (MvPolynomial (SymmMatrixIdx n) ℝ) :=
  (Matrix.of fun i j : Fin n ↦
    ∑ k : Fin n,
      MvPolynomial.C (((symmGenericMat n) ^ (j : ℕ)) i k) * MvPolynomial.X k).det

/-- Krylov-Vandermonde polynomial `K_X(y) = det ((X^j y)_i)` in `MvPolynomial (Fin n) ℝ` for a fixed
symmetric matrix `X : symmMatricesSubmodule n ℝ`. -/
noncomputable def matrixKrylovPoly {n : ℕ} (X : symmMatricesSubmodule n ℝ) :
    MvPolynomial (Fin n) ℝ :=
  (Matrix.of fun i j : Fin n ↦
    ∑ k : Fin n, MvPolynomial.C ((X.1 ^ (j : ℕ)) i k) * MvPolynomial.X k).det

theorem eval_matrixKrylovPoly {n : ℕ} (X : symmMatricesSubmodule n ℝ) (y : Fin n → ℝ) :
    MvPolynomial.eval y (matrixKrylovPoly X) =
      (Matrix.of fun i j : Fin n ↦ ((X.1 ^ (j : ℕ)) *ᵥ y) i).det := by
  dsimp only [matrixKrylovPoly]
  rw [RingHom.map_det (MvPolynomial.eval y)]; congr 1
  ext i j
  simp [Matrix.mulVec, dotProduct]

theorem isHomogeneous_matrixKrylovPoly {n : ℕ} (X : symmMatricesSubmodule n ℝ) :
    (matrixKrylovPoly X).IsHomogeneous n := by
  dsimp only [matrixKrylovPoly]
  rw [Matrix.det_apply]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul]
  have hsign : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin n) ℝ).IsHomogeneous 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · rw [h]; simpa using MvPolynomial.isHomogeneous_one (Fin n) ℝ
    · rw [h]; simpa using (MvPolynomial.isHomogeneous_one (Fin n) ℝ).neg
  have hprod : (∏ j : Fin n, ∑ k : Fin n,
      MvPolynomial.C ((X.1 ^ (j : ℕ)) (σ j) k) * MvPolynomial.X k).IsHomogeneous n := by
    simpa using MvPolynomial.IsHomogeneous.prod Finset.univ
      (fun j : Fin n ↦ ∑ k : Fin n, MvPolynomial.C ((X.1 ^ (j : ℕ)) (σ j) k) * MvPolynomial.X k)
      (fun _ ↦ 1) fun j _ ↦
        MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ ↦ MvPolynomial.isHomogeneous_C_mul_X _ k
  simpa [zero_add] using hsign.mul hprod

theorem map_eval_univKrylovPoly {n : ℕ} (X : symmMatricesSubmodule n ℝ) :
    MvPolynomial.map (MvPolynomial.eval ((symmMatricesOrthonormalBasis n).repr X))
      (univKrylovPoly n) = matrixKrylovPoly X := by
  let ev := MvPolynomial.eval ((symmMatricesOrthonormalBasis n).repr X)
  have hgen : ev.mapMatrix (symmGenericMat n) = X.1 :=
    eval_mapMatrix_symmGenericMat (glRealPEquiv n X)
  dsimp only [univKrylovPoly, matrixKrylovPoly]
  rw [RingHom.map_det (MvPolynomial.map ev)]; congr 1
  refine Matrix.ext fun i j ↦ ?_
  have hpow : ev.mapMatrix ((symmGenericMat n) ^ (j : ℕ)) = X.1 ^ (j : ℕ) := by
    rw [map_pow, hgen]
  change (MvPolynomial.map ev)
      (∑ k : Fin n, MvPolynomial.C (((symmGenericMat n) ^ (j : ℕ)) i k) * MvPolynomial.X k) =
    ∑ k : Fin n, MvPolynomial.C ((X.1 ^ (j : ℕ)) i k) * MvPolynomial.X k
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, MvPolynomial.map_C, MvPolynomial.map_X, ← congrFun (congrFun hpow i) k]; rfl

private lemma univKrylovPoly_coeff_isHomogeneous {n : ℕ} (s : Fin n →₀ ℕ) :
    ((univKrylovPoly n).coeff s).IsHomogeneous (n * (n - 1) / 2) ∧
    (s ∈ (univKrylovPoly n).support → (s.weight fun _ ↦ 1) = n) := by
  have hU_hom : (univKrylovPoly n).IsHomogeneous n := by
    dsimp only [univKrylovPoly]
    rw [Matrix.det_apply]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
    have hsign : ((Equiv.Perm.sign σ : ℤ) :
        MvPolynomial (Fin n) (MvPolynomial (SymmMatrixIdx n) ℝ)).IsHomogeneous 0 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
      · rw [h]; simpa using MvPolynomial.isHomogeneous_one _ _
      · rw [h]; simpa using (MvPolynomial.isHomogeneous_one _ _).neg
    have hprod : (∏ j : Fin n, ∑ k : Fin n,
        MvPolynomial.C (((symmGenericMat n) ^ (j : ℕ)) (σ j) k) *
          MvPolynomial.X k).IsHomogeneous n := by
      simpa using MvPolynomial.IsHomogeneous.prod Finset.univ
        (fun j : Fin n ↦ ∑ k : Fin n,
          MvPolynomial.C (((symmGenericMat n) ^ (j : ℕ)) (σ j) k) * MvPolynomial.X k)
        (fun _ ↦ 1) fun j _ ↦
          MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ ↦ MvPolynomial.isHomogeneous_C_mul_X _ k
    simpa [zero_add] using hsign.mul hprod
  refine ⟨?_, fun hs ↦ hU_hom (MvPolynomial.mem_support_iff.mp hs)⟩
  dsimp only [univKrylovPoly]
  rw [Matrix.det_apply, MvPolynomial.coeff_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul]
  have hsign_eq : ∀ P : MvPolynomial (Fin n) (MvPolynomial (SymmMatrixIdx n) ℝ),
      ((((Equiv.Perm.sign σ : ℤ) :
        MvPolynomial (Fin n) (MvPolynomial (SymmMatrixIdx n) ℝ)) * P).coeff s).IsHomogeneous
        (n * (n - 1) / 2) ↔ (P.coeff s).IsHomogeneous (n * (n - 1) / 2) := fun P ↦ by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · rw [h]; simp
    · rw [h]
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
        MvPolynomial.coeff_neg]
      exact ⟨fun hh ↦ by simpa using hh.neg, fun hh ↦ hh.neg⟩
  rw [hsign_eq, ← sum_fin_val_eq_choose_two n]
  -- By induction over `u : Finset (Fin n)`, every `y`-coefficient of `∏_{j ∈ u} (...)` is
  -- homogeneous of degree `∑_{j ∈ u} j` in `SymmMatrixIdx n`.
  have hfin : ∀ (u : Finset (Fin n)) (t : Fin n →₀ ℕ),
      (((∏ j ∈ u, ∑ k : Fin n,
        MvPolynomial.C (((symmGenericMat n) ^ (j : ℕ)) (σ j) k) * MvPolynomial.X k)).coeff
        t).IsHomogeneous (∑ j ∈ u, (j : ℕ)) := by
    intro u; refine Finset.induction_on u (fun t ↦ ?_) fun j w hjw ih t ↦ ?_
    · rw [Finset.prod_empty, Finset.sum_empty, MvPolynomial.coeff_one]
      split_ifs
      · exact MvPolynomial.isHomogeneous_one _ _
      · exact MvPolynomial.isHomogeneous_zero _ _ 0
    · rw [Finset.prod_insert hjw, Finset.sum_insert hjw, MvPolynomial.coeff_mul]
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun ab hab ↦ ?_
      have hja : ((∑ k : Fin n, MvPolynomial.C (((symmGenericMat n) ^ (j : ℕ)) (σ j) k) *
          MvPolynomial.X k).coeff ab.1).IsHomogeneous (j : ℕ) := by
        rw [MvPolynomial.coeff_sum]
        refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ ↦ ?_
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
        split_ifs
        · simpa using isHomogeneous_symmGenericMat_pow_entry (j : ℕ) (σ j) k
        · simpa using MvPolynomial.isHomogeneous_zero (SymmMatrixIdx n) ℝ (j : ℕ)
      exact hja.mul (ih ab.2)
  exact hfin Finset.univ s

/-- If `X.charpoly.discr = 0`, then `matrixKrylovPoly X = 0`. -/
theorem matrixKrylovPoly_eq_zero_of_discr_eq_zero {n : ℕ} (X : symmMatricesSubmodule n ℝ)
    (hX : (X : Matrix (Fin n) (Fin n) ℝ).charpoly.discr = 0) :
    matrixKrylovPoly X = 0 := by
  let hXh : X.1.IsHermitian := symmMatricesSubmodule_isSymm X
  obtain ⟨g, hg⟩ := exists_specialOrthogonal_conj_diagonal (symmMatricesSubmodule_isSymm X)
  have hcp : X.1.charpoly = (Matrix.diagonal hXh.eigenvalues).charpoly := by
    rw [hXh.charpoly_eq, Matrix.charpoly_diagonal]
    refine Finset.prod_congr rfl fun i _ ↦ ?_; simp [RCLike.ofReal_real_eq_id]
  rw [hcp, discr_charpoly_diagonal_eq_prod] at hX
  obtain ⟨q, hq_mem, hq0⟩ := Finset.prod_eq_zero_iff.mp hX
  have hlt : q.1 < q.2 := (Finset.mem_filter.mp hq_mem).2
  have heig_eq : hXh.eigenvalues q.1 = hXh.eigenvalues q.2 :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp hq0)
  have hvand_det : (Matrix.vandermonde hXh.eigenvalues).det = 0 := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_eq_zero (Finset.mem_univ q.1) ?_
    exact Finset.prod_eq_zero (Finset.mem_Ioi.mpr hlt) (by rw [heig_eq, sub_self])
  obtain ⟨c, hc_ne, hc_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hvand_det
  -- `∑ j, c j • (diag λ)^j = 0`, hence `∑ j, c j • X^j = 0`
  have hdiag_dep : ∑ j : Fin n, c j • (Matrix.diagonal hXh.eigenvalues) ^ (j : ℕ) = 0 := by
    ext r s
    rw [Matrix.sum_apply, Matrix.zero_apply]
    by_cases hrs : r = s
    · subst hrs
      have hr := congrFun hc_zero r
      simp only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, Pi.zero_apply] at hr
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hr
      rw [Matrix.smul_apply, Matrix.diagonal_pow, Matrix.diagonal_apply_eq, Pi.pow_apply,
        smul_eq_mul, mul_comm]
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [Matrix.smul_apply, Matrix.diagonal_pow, Matrix.diagonal_apply_ne _ hrs, smul_zero]
  have hpow_conj (j : ℕ) : X.1 ^ j =
      (g : Matrix (Fin n) (Fin n) ℝ) * (Matrix.diagonal hXh.eigenvalues) ^ j *
        (g : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
    induction j with
    | zero => simp [mul_eq_one_comm.mp (soTransposeMulSelf g)]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      conv_lhs => rhs; rw [hg]
      calc (g : Matrix (Fin n) (Fin n) ℝ) * (Matrix.diagonal hXh.eigenvalues) ^ k *
          (g : Matrix (Fin n) (Fin n) ℝ)ᵀ * ((g : Matrix (Fin n) (Fin n) ℝ) *
          Matrix.diagonal hXh.eigenvalues * (g : Matrix (Fin n) (Fin n) ℝ)ᵀ)
          = (g : Matrix (Fin n) (Fin n) ℝ) * (Matrix.diagonal hXh.eigenvalues) ^ k *
            ((g : Matrix (Fin n) (Fin n) ℝ)ᵀ * (g : Matrix (Fin n) (Fin n) ℝ)) *
            Matrix.diagonal hXh.eigenvalues * (g : Matrix (Fin n) (Fin n) ℝ)ᵀ := by noncomm_ring
        _ = (g : Matrix (Fin n) (Fin n) ℝ) *
            ((Matrix.diagonal hXh.eigenvalues) ^ k * Matrix.diagonal hXh.eigenvalues) *
            (g : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
          rw [soTransposeMulSelf g, Matrix.mul_one]; noncomm_ring
  have hX_dep : ∑ j : Fin n, c j • (X.1 ^ (j : ℕ)) = 0 := by
    have h1 : (∑ j : Fin n, c j • (X.1 ^ (j : ℕ))) =
        (g : Matrix (Fin n) (Fin n) ℝ) *
          (∑ j : Fin n, c j • (Matrix.diagonal hXh.eigenvalues) ^ (j : ℕ)) *
          (g : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hpow_conj, Matrix.mul_smul, Matrix.smul_mul]
    rw [h1, hdiag_dep, Matrix.mul_zero, Matrix.zero_mul]
  refine (isHomogeneous_matrixKrylovPoly X).eq_zero_of_forall_eval_eq_zero fun y ↦ ?_
  rw [eval_matrixKrylovPoly]
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, hc_ne, ?_⟩
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
  have hi := congrFun (congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M *ᵥ y) hX_dep) i
  simp only [Matrix.mulVec, dotProduct, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul] at hi ⊢
  rw [Finset.sum_comm] at hi
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hi
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma sum_integral_eq_integral_sum {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (u : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ u, Integrable (f i) μ) :
    (∑ i ∈ u, ∫ x, f i x ∂μ) = ∫ x, (∑ i ∈ u, f i x) ∂μ := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert a w haw ih =>
    have hw : ∀ i ∈ w, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hint : ∀ v : Finset ι, (∀ i ∈ v, Integrable (f i) μ) →
        Integrable (fun x ↦ ∑ i ∈ v, f i x) μ := fun v ↦
      Finset.induction_on v (fun _ ↦ by simp) fun b s hb ihs hs ↦ by
        rw [show (fun x ↦ ∑ i ∈ insert b s, f i x) = f b + fun x ↦ ∑ i ∈ s, f i x from
          funext fun x ↦ Finset.sum_insert hb]
        exact (hs b (Finset.mem_insert_self b s)).add
          (ihs fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))
    have hfn : (fun x ↦ ∑ i ∈ insert a w, f i x) = fun x ↦ f a x + ∑ i ∈ w, f i x :=
      funext fun x ↦ Finset.sum_insert haw
    rw [Finset.sum_insert haw, ih hw, hfn,
      integral_add (hf a (Finset.mem_insert_self a w)) (hint w hw)]

/-- Monomial element of `homogeneousSubmodule (Fin n) ℝ n` for `s ∈ (univKrylovPoly n).support`. -/
noncomputable def krylovMonHom {n : ℕ} (s : {s // s ∈ (univKrylovPoly n).support}) :
    MvPolynomial.homogeneousSubmodule (Fin n) ℝ n :=
  ⟨MvPolynomial.monomial s.1 1, fun t ht ↦ by
    rw [MvPolynomial.coeff_monomial] at ht
    split_ifs at ht with h
    · subst h; exact (univKrylovPoly_coeff_isHomogeneous s.1).2 s.2
    · exact absurd rfl ht⟩

private lemma eval_sum_realSphereL2Inner_univKrylovPoly {n : ℕ}
    (h : harmonicInHomogeneous n n) (X : symmMatricesSubmodule n ℝ) :
    MvPolynomial.eval ((symmMatricesOrthonormalBasis n).repr X)
      (∑ s : {s // s ∈ (univKrylovPoly n).support},
        MvPolynomial.C (realSphereL2Inner (krylovMonHom s) h.1) *
          (univKrylovPoly n).coeff s.1) =
      realSphereL2Inner ⟨matrixKrylovPoly X, isHomogeneous_matrixKrylovPoly X⟩ h.1 := by
  let evX := MvPolynomial.eval ((symmMatricesOrthonormalBasis n).repr X)
  let evS (p : MvPolynomial (Fin n) ℝ) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
      ℝ := MvPolynomial.eval (x : EuclideanSpace ℝ (Fin n)).ofLp p
  let μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  rw [map_sum]
  simp only [map_mul, MvPolynomial.eval_C, realSphereL2Inner_def]
  have hstep : (∑ s : {s // s ∈ (univKrylovPoly n).support},
      (∫ x, evS (krylovMonHom s).1 x * evS h.1.1 x ∂μ) * evX ((univKrylovPoly n).coeff s.1)) =
      ∑ s : {s // s ∈ (univKrylovPoly n).support},
        ∫ x, (evX ((univKrylovPoly n).coeff s.1) * evS (krylovMonHom s).1 x) *
          evS h.1.1 x ∂μ := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [mul_comm, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  rw [hstep, sum_integral_eq_integral_sum μ Finset.univ
    (fun s x ↦ (evX ((univKrylovPoly n).coeff s.1) * evS (krylovMonHom s).1 x) *
      evS h.1.1 x)
    fun s _ ↦ ((continuous_const.mul (continuous_eval_realSphere (krylovMonHom s).1)).mul
      (continuous_eval_realSphere h.1.1)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [evS]
  rw [← Finset.sum_mul]
  congr 1
  conv_rhs =>
    rw [← map_eval_univKrylovPoly X, (univKrylovPoly n).as_sum, map_sum, map_sum,
      ← Finset.sum_attach (univKrylovPoly n).support]
  exact Finset.sum_congr rfl fun s _ ↦ by
    simp [evX, krylovMonHom, MvPolynomial.map_monomial, MvPolynomial.eval_monomial]

/-- **§1.9 Domokos's $SO(n)$-Equivariant Linear Map $\Phi : H(n, n) \to V$ (`main.tex:580-582`)**:
for `n ≥ 1`, pairs `h ∈ H(n, n)` with `univKrylovPoly n` via `realSphereL2Inner`; for `n = 0`, maps
constants `C c ∈ H(0, 0)` directly to `C c ∈ V`. -/
noncomputable def domokosKrylovMap (n : ℕ) :
    harmonicInHomogeneous n n →ₗ[ℝ] symmDiscriminantVanishingSubmodule n :=
  if hn0 : n = 0 then
    { toFun := fun h ↦
        ⟨⟨MvPolynomial.C (h.1.1.coeff 0), by
          have hdeg0 : n * (n - 1) / 2 = 0 := by rw [hn0]
          change (MvPolynomial.C (h.1.1.coeff 0)).IsHomogeneous (n * (n - 1) / 2)
          rw [hdeg0]; exact MvPolynomial.isHomogeneous_C _ _⟩, fun X hX ↦ by
          subst hn0
          have hd1 : (X : Matrix (Fin 0) (Fin 0) ℝ).charpoly.discr = 1 := by
            have : X.1 = Matrix.diagonal (Fin.elim0 : Fin 0 → ℝ) := Matrix.ext fun i ↦ Fin.elim0 i
            rw [this, discr_charpoly_diagonal_eq_prod]; simp
          linarith⟩
      map_add' := fun p q ↦ Subtype.ext <| Subtype.ext <| by
        change MvPolynomial.C ((p.1.1 + q.1.1).coeff 0) =
          MvPolynomial.C (p.1.1.coeff 0) + MvPolynomial.C (q.1.1.coeff 0)
        rw [← MvPolynomial.lcoeff_apply, map_add, MvPolynomial.lcoeff_apply,
          MvPolynomial.lcoeff_apply, map_add]
      map_smul' := fun r p ↦ Subtype.ext <| Subtype.ext <| by
        change MvPolynomial.C ((r • p.1.1).coeff 0) = r • MvPolynomial.C (p.1.1.coeff 0)
        rw [MvPolynomial.coeff_smul, smul_eq_mul, map_mul, MvPolynomial.smul_eq_C_mul] }
  else
    { toFun := fun h ↦
        ⟨⟨∑ s : {s // s ∈ (univKrylovPoly n).support},
          MvPolynomial.C (realSphereL2Inner (krylovMonHom s) h.1) *
            (univKrylovPoly n).coeff s.1,
          MvPolynomial.IsHomogeneous.sum _ _ _ fun s _ ↦ by
            simpa using (MvPolynomial.isHomogeneous_C _ _).mul
              (univKrylovPoly_coeff_isHomogeneous s.1).1⟩, fun X hX ↦ by
          rw [eval_sum_realSphereL2Inner_univKrylovPoly h X]
          have hK0 : (⟨matrixKrylovPoly X, isHomogeneous_matrixKrylovPoly X⟩ :
              MvPolynomial.homogeneousSubmodule (Fin n) ℝ n) = 0 :=
            Subtype.ext (matrixKrylovPoly_eq_zero_of_discr_eq_zero X hX)
          rw [hK0]; simp [realSphereL2Inner_def]⟩
      map_add' := fun p q ↦ Subtype.ext <| Subtype.ext <| by
        change (∑ s : {s // s ∈ (univKrylovPoly n).support},
            MvPolynomial.C (realSphereL2Inner (krylovMonHom s) (p + q).1) *
              (univKrylovPoly n).coeff s.1) =
          (∑ s : {s // s ∈ (univKrylovPoly n).support},
            MvPolynomial.C (realSphereL2Inner (krylovMonHom s) p.1) *
              (univKrylovPoly n).coeff s.1) +
          (∑ s : {s // s ∈ (univKrylovPoly n).support},
            MvPolynomial.C (realSphereL2Inner (krylovMonHom s) q.1) *
              (univKrylovPoly n).coeff s.1)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hlin : realSphereL2Inner (krylovMonHom s) (p + q).1 =
            realSphereL2Inner (krylovMonHom s) p.1 + realSphereL2Inner (krylovMonHom s) q.1 := by
          simp only [realSphereL2Inner_def, Submodule.coe_add, map_add, mul_add]
          exact integral_add (integrable_eval_mul_realSphere (krylovMonHom s).1 p.1.1)
            (integrable_eval_mul_realSphere (krylovMonHom s).1 q.1.1)
        rw [hlin, map_add, add_mul]
      map_smul' := fun r p ↦ Subtype.ext <| Subtype.ext <| by
        change (∑ s : {s // s ∈ (univKrylovPoly n).support},
            MvPolynomial.C (realSphereL2Inner (krylovMonHom s) (r • p).1) *
              (univKrylovPoly n).coeff s.1) =
          r • (∑ s : {s // s ∈ (univKrylovPoly n).support},
            MvPolynomial.C (realSphereL2Inner (krylovMonHom s) p.1) *
              (univKrylovPoly n).coeff s.1)
        rw [MvPolynomial.smul_eq_C_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hlin : realSphereL2Inner (krylovMonHom s) (r • p).1 =
            r * realSphereL2Inner (krylovMonHom s) p.1 := by
          simp only [realSphereL2Inner_def, SetLike.val_smul, MvPolynomial.smul_eq_C_mul,
            map_mul, MvPolynomial.eval_C]
          have : (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
              MvPolynomial.eval (x : EuclideanSpace ℝ (Fin n)).ofLp (krylovMonHom s).1 *
                (r * MvPolynomial.eval (x : EuclideanSpace ℝ (Fin n)).ofLp p.1.1)) =
            fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
              r * (MvPolynomial.eval (x : EuclideanSpace ℝ (Fin n)).ofLp (krylovMonHom s).1 *
                MvPolynomial.eval (x : EuclideanSpace ℝ (Fin n)).ofLp p.1.1) := by ext x; ring
          rw [this, integral_const_mul]
        rw [hlin, map_mul, mul_assoc] }

theorem eval_domokosKrylovMap_of_pos {n : ℕ} (hn : 1 ≤ n)
    (h : harmonicInHomogeneous n n) (X : symmMatricesSubmodule n ℝ) :
    MvPolynomial.eval ((symmMatricesOrthonormalBasis n).repr X) (domokosKrylovMap n h).1.1 =
      realSphereL2Inner ⟨matrixKrylovPoly X, isHomogeneous_matrixKrylovPoly X⟩ h.1 := by
  have hn0 : n ≠ 0 := by omega
  dsimp only [domokosKrylovMap]
  rw [dite_eq_right hn0]
  exact eval_sum_realSphereL2Inner_univKrylovPoly h X

/-- `$SO(n)$-equivariance of Domokos's Krylov map:
`symmVanishingAction g (domokosKrylovMap n h) = domokosKrylovMap n (harmonicSOAction g h)`. -/
theorem domokosKrylovMap_equivariant (n : ℕ) (g : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (h : harmonicInHomogeneous n n) :
    symmVanishingAction g (domokosKrylovMap n h) =
      domokosKrylovMap n (harmonicSOAction g h) := by
  by_cases hn0 : n = 0
  · subst hn0
    apply Subtype.ext; apply Subtype.ext
    dsimp [domokosKrylovMap, symmVanishingAction]
    have hC : h.1.1 = MvPolynomial.C (h.1.1.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (by
        by_cases hz : h.1.1 = 0 <;> [ (rw [hz]; simp); exact h.1.2.totalDegree hz ])
    have hgh : (harmonicSOAction g h).1.1 = MvPolynomial.C (h.1.1.coeff 0) := by
      have hval : (harmonicSOAction g h).1.1 =
          MvPolynomial.linearSubst (g : Matrix (Fin 0) (Fin 0) ℝ) h.1.1 :=
        congrArg Subtype.val (coe_harmonicSOAction g h)
      rw [hval, hC]
      simp [MvPolynomial.linearSubst_eq_aeval]
    rw [hgh]
    simp [MvPolynomial.linearSubst_eq_aeval]
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  apply Subtype.ext; apply Subtype.ext
  refine MvPolynomial.funext fun v ↦ ?_
  let X := symmMatrixOfCoord n v
  rw [← repr_symmMatrixOfCoord v, eval_symmVanishingAction,
    eval_domokosKrylovMap_of_pos hn1, eval_domokosKrylovMap_of_pos hn1]
  -- `K_{g X gᵀ}(y) = K_X(gᵀ *ᵥ y)` because `det g = 1`
  let ginv : Matrix.specialOrthogonalGroup (Fin n) ℝ := g⁻¹
  have hginv_mat : (ginv : Matrix (Fin n) (Fin n) ℝ) = (g : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
    change (star g.1) = g.1ᵀ
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hK_conj : (⟨matrixKrylovPoly (conjSymmMatrix g X),
      isHomogeneous_matrixKrylovPoly _⟩ : MvPolynomial.homogeneousSubmodule (Fin n) ℝ n) =
      ⟨MvPolynomial.linearSubst (ginv : Matrix (Fin n) (Fin n) ℝ) (matrixKrylovPoly X),
        (isHomogeneous_matrixKrylovPoly X).linearSubst _⟩ := by
    apply Subtype.ext
    refine MvPolynomial.funext fun y ↦ ?_
    rw [MvPolynomial.eval_linearSubst, hginv_mat, eval_matrixKrylovPoly, eval_matrixKrylovPoly]
    have hpow : ∀ k : ℕ, ((conjSymmMatrix g X).1 ^ k) =
        (g : Matrix (Fin n) (Fin n) ℝ) * (X.1 ^ k) * (g : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
      intro k; induction k with
      | zero => simp [mul_eq_one_comm.mp (soTransposeMulSelf g)]
      | succ r ih =>
        rw [pow_succ, ih, pow_succ, coe_conjSymmMatrix]
        calc (g : Matrix (Fin n) (Fin n) ℝ) * X.1 ^ r * (g : Matrix (Fin n) (Fin n) ℝ)ᵀ *
            ((g : Matrix (Fin n) (Fin n) ℝ) * X.1 * (g : Matrix (Fin n) (Fin n) ℝ)ᵀ)
            = (g : Matrix (Fin n) (Fin n) ℝ) * X.1 ^ r *
              ((g : Matrix (Fin n) (Fin n) ℝ)ᵀ * (g : Matrix (Fin n) (Fin n) ℝ)) * X.1 *
              (g : Matrix (Fin n) (Fin n) ℝ)ᵀ := by noncomm_ring
          _ = (g : Matrix (Fin n) (Fin n) ℝ) * (X.1 ^ r * X.1) *
              (g : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
            rw [soTransposeMulSelf g, Matrix.mul_one]; noncomm_ring
    have hmat_mul : (Matrix.of fun i j : Fin n ↦ (((conjSymmMatrix g X).1 ^ (j : ℕ)) *ᵥ y) i) =
        (g : Matrix (Fin n) (Fin n) ℝ) * Matrix.of fun i j : Fin n ↦
          ((X.1 ^ (j : ℕ)) *ᵥ ((g : Matrix (Fin n) (Fin n) ℝ)ᵀ *ᵥ y)) i := by
      refine Matrix.ext fun i j ↦ ?_
      rw [Matrix.of_apply, Matrix.mul_apply]
      have hv_eq : ((conjSymmMatrix g X).1 ^ (j : ℕ)) *ᵥ y = (g : Matrix (Fin n) (Fin n) ℝ) *ᵥ
          ((X.1 ^ (j : ℕ)) *ᵥ ((g : Matrix (Fin n) (Fin n) ℝ)ᵀ *ᵥ y)) := by
        rw [hpow (j : ℕ), Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      exact congrFun hv_eq i
    rw [hmat_mul, Matrix.det_mul, show (g : Matrix (Fin n) (Fin n) ℝ).det = 1 from g.2.2, one_mul]
  let Kg : MvPolynomial.homogeneousSubmodule (Fin n) ℝ n :=
    ⟨MvPolynomial.linearSubst (ginv : Matrix (Fin n) (Fin n) ℝ) (matrixKrylovPoly X),
      (isHomogeneous_matrixKrylovPoly X).linearSubst _⟩
  have hKg_eq : (⟨MvPolynomial.linearSubst (g : Matrix (Fin n) (Fin n) ℝ) Kg.1,
      Kg.2.linearSubst _⟩ : MvPolynomial.homogeneousSubmodule (Fin n) ℝ n) =
      ⟨matrixKrylovPoly X, isHomogeneous_matrixKrylovPoly X⟩ := by
    apply Subtype.ext; dsimp only [Kg]
    rw [← MvPolynomial.linearSubst_mul_apply,
      show (ginv : Matrix (Fin n) (Fin n) ℝ) * (g : Matrix (Fin n) (Fin n) ℝ) = 1 from
        congrArg Subtype.val (inv_mul_cancel g), MvPolynomial.linearSubst_one]; rfl
  have hin := realSphereL2Inner_linearSubst_so g Kg h.1
  rw [← coe_harmonicSOAction g h] at hin
  rw [hK_conj]
  exact hin.symm.trans (congrArg (fun P ↦ realSphereL2Inner P (harmonicSOAction g h).1) hKg_eq)

/-- **Injectivity of Domokos's Krylov map**: `domokosKrylovMap n` is injective for every `n : ℕ`. -/
theorem domokosKrylovMap_injective (n : ℕ) : Function.Injective (domokosKrylovMap n) := by
  by_cases hn0 : n = 0
  · subst hn0
    intro p q hpq
    apply Subtype.ext; apply Subtype.ext
    have hpC : p.1.1 = MvPolynomial.C (p.1.1.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
        (by
          by_cases hz : p.1.1 = 0
          · simp [hz]
          · exact p.1.2.totalDegree hz)
    have hqC : q.1.1 = MvPolynomial.C (q.1.1.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
        (by
          by_cases hz : q.1.1 = 0
          · simp [hz]
          · exact q.1.2.totalDegree hz)
    have heq : MvPolynomial.C (p.1.1.coeff 0) =
        (MvPolynomial.C (q.1.1.coeff 0) : MvPolynomial (SymmMatrixIdx 0) ℝ) := by
      simpa [domokosKrylovMap] using
        congrArg (fun u : symmDiscriminantVanishingSubmodule 0 ↦ u.1.1) hpq
    have hc : p.1.1.coeff 0 = q.1.1.coeff 0 := MvPolynomial.C_injective _ _ heq
    rw [hpC, hqC, hc]
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  rw [← LinearMap.ker_eq_bot]
  have hker_inv : ∀ (g : Matrix.specialOrthogonalGroup (Fin n) ℝ)
      (w : LinearMap.ker (domokosKrylovMap n)),
      harmonicSOAction g w.1 ∈ LinearMap.ker (domokosKrylovMap n) := fun g w ↦ by
    rw [LinearMap.mem_ker, ← domokosKrylovMap_equivariant, w.2, map_zero]
  rcases harmonicInHomogeneous_isIrreducible_so n n (LinearMap.ker (domokosKrylovMap n)) hker_inv
    with hbot | htop
  · exact hbot
  exfalso
  -- Nonzero witness `h₀ = ∏ i, X_i ∈ H(n, n)` evaluated at `X₀ = diag(0, 1, ..., n - 1)`
  let h₀_poly : MvPolynomial (Fin n) ℝ := ∏ i : Fin n, MvPolynomial.X i
  have hh₀_hom : h₀_poly.IsHomogeneous n := by
    simpa using MvPolynomial.IsHomogeneous.prod Finset.univ (fun i : Fin n ↦ MvPolynomial.X i)
      (fun _ ↦ 1) fun i _ ↦ MvPolynomial.isHomogeneous_X ℝ i
  have hh₀_lap : MvPolynomial.laplacian h₀_poly = 0 := by
    rw [MvPolynomial.laplacian_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hp0 : ∀ u : Finset (Fin n), i ∉ u →
        MvPolynomial.pderiv i (∏ r ∈ u, (MvPolynomial.X r : MvPolynomial (Fin n) ℝ)) = 0 := by
      intro u; refine Finset.induction_on u (by simp) fun b w hb ihw hni ↦ ?_
      have hbi : b ≠ i := fun h ↦ hni (h ▸ Finset.mem_insert_self b w)
      rw [Finset.prod_insert hb, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne hbi,
        zero_mul, zero_add, ihw (fun h ↦ hni (Finset.mem_insert_of_mem h)), mul_zero]
    dsimp only [h₀_poly]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun r : Fin n ↦ (MvPolynomial.X r : MvPolynomial (Fin n) ℝ)) (Finset.mem_univ i),
      MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, one_mul,
      hp0 _ (Finset.notMem_erase i Finset.univ), mul_zero, add_zero,
      hp0 _ (Finset.notMem_erase i Finset.univ)]
  let h₀ : harmonicInHomogeneous n n :=
    ⟨⟨h₀_poly, hh₀_hom⟩,
      mem_harmonicInHomogeneous_iff.mpr (MvPolynomial.mem_harmonicSubmodule_iff.mpr
        ⟨hh₀_hom, hh₀_lap⟩)⟩
  have hh₀_ne : h₀.1 ≠ 0 := fun h0 ↦ by
    have hev := congrArg (MvPolynomial.eval (fun _ : Fin n ↦ (1 : ℝ))) (congrArg Subtype.val h0)
    simp [h₀, h₀_poly] at hev
  let x₀ : Fin n → ℝ := fun i ↦ (i : ℝ)
  let X₀ : symmMatricesSubmodule n ℝ := symmDiagSubmodule x₀
  have hV₀_ne : (Matrix.vandermonde x₀).det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    have hlt : (i : ℝ) < (j : ℝ) := by exact_mod_cast (Finset.mem_Ioi.mp hj)
    dsimp [x₀]; linarith
  have hK_X₀ : matrixKrylovPoly X₀ = MvPolynomial.C (Matrix.vandermonde x₀).det * h₀_poly := by
    refine MvPolynomial.funext fun y ↦ ?_
    rw [eval_matrixKrylovPoly, map_mul, MvPolynomial.eval_C]
    dsimp only [h₀_poly]; rw [map_prod]
    have hmat : (Matrix.of fun i j : Fin n ↦ ((X₀.1 ^ (j : ℕ)) *ᵥ y) i) =
        Matrix.diagonal y * Matrix.vandermonde x₀ := by
      ext i j
      change (((Matrix.diagonal x₀) ^ (j : ℕ)) *ᵥ y) i =
        (Matrix.diagonal y * Matrix.vandermonde x₀) i j
      rw [Matrix.diagonal_pow, Matrix.mulVec_diagonal, Matrix.diagonal_mul,
        Matrix.vandermonde_apply, Pi.pow_apply, mul_comm]
    rw [hmat, Matrix.det_mul, Matrix.det_diagonal, mul_comm]
    exact congrArg (_ * ·) (Finset.prod_congr rfl fun i _ ↦ (MvPolynomial.eval_X i).symm)
  have hh₀_ker : h₀ ∈ LinearMap.ker (domokosKrylovMap n) := by rw [htop]; trivial
  have hev0 : MvPolynomial.eval ((symmMatricesOrthonormalBasis n).repr X₀)
      (domokosKrylovMap n h₀).1.1 = 0 := by
    rw [LinearMap.mem_ker.mp hh₀_ker]; simp
  rw [eval_domokosKrylovMap_of_pos hn1] at hev0
  have hK_smul : (⟨matrixKrylovPoly X₀, isHomogeneous_matrixKrylovPoly X₀⟩ :
      MvPolynomial.homogeneousSubmodule (Fin n) ℝ n) = (Matrix.vandermonde x₀).det • h₀.1 :=
    Subtype.ext (show matrixKrylovPoly X₀ = ((Matrix.vandermonde x₀).det • h₀.1).1 by
      rw [hK_X₀, SetLike.val_smul, MvPolynomial.smul_eq_C_mul])
  have hinner_smul : realSphereL2Inner ((Matrix.vandermonde x₀).det • h₀.1) h₀.1 =
      (Matrix.vandermonde x₀).det * realSphereL2Inner h₀.1 h₀.1 := by
    simp only [realSphereL2Inner_def, SetLike.val_smul, MvPolynomial.smul_eq_C_mul, map_mul,
      MvPolynomial.eval_C, mul_assoc, integral_const_mul]
  rw [hK_smul, hinner_smul] at hev0
  have hself0 := (mul_eq_zero.mp hev0).resolve_left hV₀_ne
  exact hh₀_ne ((realSphereL2Inner_self_eq_zero_iff hn1 h₀.1).mp hself0)

/-- **§1.9 Domokos's $SO(n)$-Submodule Theorem (`main.tex:580-582`)**:
the vanishing subspace `V = symmDiscriminantVanishingSubmodule n` contains an `SO(n)`-invariant
subspace `W` linearly and `SO(n)`-equivariantly isomorphic to `harmonicInHomogeneous n n`. -/
theorem exists_so_invariant_submodule_equiv_harmonic (n : ℕ) :
    ∃ (W : Submodule ℝ (symmDiscriminantVanishingSubmodule n))
      (e : harmonicInHomogeneous n n ≃ₗ[ℝ] W),
      (∀ (g : Matrix.specialOrthogonalGroup (Fin n) ℝ) (w : W),
        symmVanishingAction g w.1 ∈ W) ∧
      (∀ (g : Matrix.specialOrthogonalGroup (Fin n) ℝ) (h : harmonicInHomogeneous n n),
        (e (harmonicSOAction g h)).1 = symmVanishingAction g (e h).1) := by
  let W := LinearMap.range (domokosKrylovMap n)
  let e : harmonicInHomogeneous n n ≃ₗ[ℝ] W :=
    LinearEquiv.ofInjective (domokosKrylovMap n) (domokosKrylovMap_injective n)
  refine ⟨W, e, ?_, fun g h ↦ (domokosKrylovMap_equivariant n g h).symm⟩
  rintro g ⟨_, ⟨h, rfl⟩⟩
  exact ⟨harmonicSOAction g h, (domokosKrylovMap_equivariant n g h).symm⟩

/-- **§1.9 Domokos's Universal Bound (`main.tex:583-585`)**:
`l(D) ≤ dim H(n, n)` for every `n : ℕ`. -/
theorem symmDiscriminantSosLength_le_finrank_harmonic (n : ℕ) :
    symmDiscriminantSosLength n ≤
      Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin n) ℝ n) := by
  obtain ⟨W, e, hW_inv, _⟩ := exists_so_invariant_submodule_equiv_harmonic n
  have hdim_eq : Module.finrank ℝ W =
      Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin n) ℝ n) := by
    rw [← e.finrank_eq, finrank_harmonicInHomogeneous]
  have hW_ne : W ≠ ⊥ := by
    have hpos : 0 < Module.finrank ℝ W := by
      rw [hdim_eq]
      match n with
      | 0 =>
        rw [MvPolynomial.finrank_harmonicSubmodule_of_le_one (by omega : 0 ≤ 1)]; simp
      | 1 =>
        rw [MvPolynomial.finrank_harmonicSubmodule_of_le_one le_rfl, Fintype.card_fin]
        simp [Nat.multichoose_eq]
      | m + 2 =>
        rw [MvPolynomial.finrank_harmonicSubmodule_add_two, Fintype.card_fin,
          Nat.multichoose_eq, Nat.multichoose_eq]
        have h1 : (m + 2 + m - 1).choose m ≤ (m + 2 + (m + 1) - 1).choose (m + 1) := by
          rw [show m + 2 + (m + 1) - 1 = (m + 2 + m - 1) + 1 by omega, Nat.choose_succ_succ]
          exact Nat.le_add_right _ _
        have h2 : (m + 2 + (m + 1) - 1).choose (m + 1) <
            (m + 2 + (m + 2) - 1).choose (m + 2) := by
          rw [show m + 2 + (m + 2) - 1 = (m + 2 + (m + 1) - 1) + 1 by omega,
            Nat.choose_succ_succ]
          exact Nat.lt_add_of_pos_right (Nat.choose_pos (by omega))
        exact Nat.sub_pos_of_lt (lt_of_le_of_lt h1 h2)
    intro hbot; rw [hbot, finrank_bot] at hpos; exact Nat.lt_irrefl 0 hpos
  rw [← hdim_eq]
  exact (domokos_sos_and_length_le_of_so_invariant_submodule W hW_ne hW_inv).2

/-- **§1.9 Dimension of $H(3, 3)$ (`main.tex:588-589`)**:
`dim H(3, 3) = 7` (giving `l(D) ≤ 7` via `H(3, 3)` for `3 × 3` real symmetric matrices). -/
theorem finrank_harmonicSubmodule_three_three :
    Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin 3) ℝ 3) = 7 := by
  have h := finrank_harmonicSubmodule_mul_factorial (k := 3) (le_rfl : 3 ≤ 3)
  norm_num [Nat.factorial] at h
  omega

end Papers.arxiv_2107_08081

end
