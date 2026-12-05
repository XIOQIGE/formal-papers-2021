module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenyuan Wu, Changbo Chen, "A Companion
   Curve Tracing Method for Rank-deficient Polynomial Systems", arXiv:2101.12453v1,
   https://arxiv.org/abs/2101.12453. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2101_12453.Defs

import Mathlib.Analysis.Real.Sqrt
import TauCeti.RingTheory.MvPolynomial.Dehomogenization

/-!
# Degree Index, Homogenization, Slack Embeddings, and Tracing Matrix

Supplemental shared definitions for `arXiv:2101.12453v1`:

- Degree index `lineRestrictPoly`, `degreeIndex`, `shiftPoly`, `sysDegreeIndex`
  (Definition 2.2).
- Homogenized system `homogenizedSys` and homogenized penalty `homogenizedMu` (Section 4).
- Slack embeddings `embedPolyG` (Eq. (2.4)), `embedPolyH` (Eq. (2.5)),
  their nonlinear programs `embedProgramG`, `embedProgramH`, and full-rank Jacobian property.
- Lagrangian system `lagrangianSys` (Eq. (6.2)) and symmetric tracing matrix
  `symmTracingMatrix` (Section 6.2).
-/

public section

noncomputable section

open MvPolynomial Set
open scoped BigOperators Matrix

namespace Papers.arxiv_2101_12453

section DegreeIndex

variable {n k : ℕ}

/-- Restriction `t ↦ p(v t)` of a multivariate polynomial along direction `v` (Definition 2.2). -/
@[expose] def lineRestrictPoly (p : MvPolynomial (Fin n) ℝ) (v : Fin n → ℝ) :
    Polynomial ℝ :=
  MvPolynomial.aeval (fun i => Polynomial.C (v i) * Polynomial.X) p

theorem lineRestrictPoly_def (p : MvPolynomial (Fin n) ℝ) (v : Fin n → ℝ) :
    lineRestrictPoly p v =
      MvPolynomial.aeval (fun i => Polynomial.C (v i) * Polynomial.X) p :=
  rfl

@[simp]
theorem eval_lineRestrictPoly (p : MvPolynomial (Fin n) ℝ) (v : Fin n → ℝ) (t : ℝ) :
    (lineRestrictPoly p v).eval t = MvPolynomial.eval (fun i => v i * t) p := by
  rw [lineRestrictPoly_def]
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem natDegree_lineRestrictPoly_le (p : MvPolynomial (Fin n) ℝ) (v : Fin n → ℝ) :
    (lineRestrictPoly p v).natDegree ≤ p.totalDegree := by
  classical
  rw [lineRestrictPoly_def]
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine (Polynomial.natDegree_sum_le p.support _).trans (Finset.sup_le fun s hs => ?_)
  simp only [Function.comp_apply, aeval_monomial, Polynomial.C_eq_algebraMap]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le s.support _).trans ?_
  have hterm : ∑ i ∈ s.support, ((Polynomial.C (v i) * Polynomial.X) ^ s i).natDegree ≤
      s.sum fun _ m => m := by
    rw [Finsupp.sum]
    refine Finset.sum_le_sum fun i _ => ?_
    refine (Polynomial.natDegree_pow_le).trans ?_
    have hdeg1 : (Polynomial.C (v i) * Polynomial.X).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      simp
    simpa [mul_one] using Nat.mul_le_mul_left (s i) hdeg1
  exact hterm.trans (MvPolynomial.le_totalDegree hs)

/-- Degree index `deg_{ind}(p) = max_{v ≠ 0} deg_{min}(p_v)` (Definition 2.2). -/
@[expose] def degreeIndex (p : MvPolynomial (Fin n) ℝ) : ℕ :=
  sSup {d : ℕ | ∃ v : EuclideanSpace ℝ (Fin n),
    v ≠ 0 ∧ lineRestrictPoly p v.ofLp ≠ 0 ∧ (lineRestrictPoly p v.ofLp).natTrailingDegree = d}

theorem degreeIndex_def (p : MvPolynomial (Fin n) ℝ) :
    degreeIndex p = sSup {d : ℕ | ∃ v : EuclideanSpace ℝ (Fin n),
      v ≠ 0 ∧ lineRestrictPoly p v.ofLp ≠ 0 ∧
        (lineRestrictPoly p v.ofLp).natTrailingDegree = d} :=
  rfl

theorem degreeIndex_le_totalDegree (p : MvPolynomial (Fin n) ℝ) :
    degreeIndex p ≤ p.totalDegree := by
  rw [degreeIndex_def]
  apply csSup_le'
  rintro d ⟨v, _, _, rfl⟩
  exact (Polynomial.natTrailingDegree_le_natDegree _).trans (natDegree_lineRestrictPoly_le p v.ofLp)

theorem natTrailingDegree_le_degreeIndex {p : MvPolynomial (Fin n) ℝ}
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) (hne : lineRestrictPoly p v.ofLp ≠ 0) :
    (lineRestrictPoly p v.ofLp).natTrailingDegree ≤ degreeIndex p := by
  rw [degreeIndex_def]
  refine le_csSup ⟨p.totalDegree, ?_⟩ ⟨v, hv, hne, rfl⟩
  rintro d ⟨w, _, _, rfl⟩
  exact (Polynomial.natTrailingDegree_le_natDegree _).trans (natDegree_lineRestrictPoly_le p w.ofLp)

/-- Shifted polynomial `p(x + q)` around `q`. -/
@[expose] def shiftPoly (p : MvPolynomial (Fin n) ℝ) (q : Fin n → ℝ) :
    MvPolynomial (Fin n) ℝ :=
  MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (q i)) p

theorem shiftPoly_def (p : MvPolynomial (Fin n) ℝ) (q : Fin n → ℝ) :
    shiftPoly p q = MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (q i)) p :=
  rfl

@[simp]
theorem eval_shiftPoly (p : MvPolynomial (Fin n) ℝ) (q x : Fin n → ℝ) :
    MvPolynomial.eval x (shiftPoly p q) = MvPolynomial.eval (x + q) p := by
  rw [shiftPoly_def]
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf]

/-- System degree index `I = max_i deg_{ind}(f_i(x + p))` (Theorem 2.3). -/
@[expose] def sysDegreeIndex (f : Fin k → MvPolynomial (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin n)) : ℕ :=
  (Finset.univ : Finset (Fin k)).sup fun i => degreeIndex (shiftPoly (f i) p.ofLp)

theorem sysDegreeIndex_def (f : Fin k → MvPolynomial (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin n)) :
    sysDegreeIndex f p =
      (Finset.univ : Finset (Fin k)).sup fun i => degreeIndex (shiftPoly (f i) p.ofLp) :=
  rfl

end DegreeIndex

section Homogenization

variable {n k : ℕ}

/-- Homogenization of `p ∈ ℝ[x_1, ..., x_n]` into `ℝ[x_0, ..., x_n]` using `x_0` (Section 4). -/
@[expose] def homogenizePoly (p : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin (n + 1)) ℝ :=
  ∑ j ∈ Finset.range (p.totalDegree + 1),
    MvPolynomial.homogeneousComponent j (MvPolynomial.rename Fin.succ p) *
      MvPolynomial.X 0 ^ (p.totalDegree - j)

theorem homogenizePoly_def (p : MvPolynomial (Fin n) ℝ) :
    homogenizePoly p = ∑ j ∈ Finset.range (p.totalDegree + 1),
      MvPolynomial.homogeneousComponent j (MvPolynomial.rename Fin.succ p) *
        MvPolynomial.X 0 ^ (p.totalDegree - j) :=
  rfl

theorem isHomogeneous_homogenizePoly (p : MvPolynomial (Fin n) ℝ) :
    (homogenizePoly p).IsHomogeneous p.totalDegree := by
  rw [homogenizePoly_def]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j hj => ?_
  have h := (MvPolynomial.homogeneousComponent_isHomogeneous j
    (MvPolynomial.rename Fin.succ p)).mul
    (MvPolynomial.isHomogeneous_X_pow (R := ℝ) (0 : Fin (n + 1)) (p.totalDegree - j))
  rwa [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))] at h

theorem dehomogenize_homogenizePoly (p : MvPolynomial (Fin n) ℝ) :
    TauCeti.dehomogenize (0 : Fin (n + 1)) (homogenizePoly p) = p := by
  rw [homogenizePoly_def]
  have hsucc : (0 : Fin (n + 1)).succAbove = Fin.succ := rfl
  simp only [map_sum, map_mul, map_pow, TauCeti.dehomogenize_X, Fin.insertNth_apply_same,
    one_pow, mul_one]
  have hdeg : (MvPolynomial.rename Fin.succ p).totalDegree ≤ p.totalDegree :=
    MvPolynomial.totalDegree_rename_le _ _
  rw [← map_sum, ← Finset.sum_subset (Finset.range_subset_range.mpr (Nat.succ_le_succ hdeg)),
    MvPolynomial.sum_homogeneousComponent, ← hsucc, TauCeti.dehomogenize_rename_succAbove]
  intro j _ hj
  exact MvPolynomial.homogeneousComponent_eq_zero _ _ (by simpa [Nat.lt_succ_iff] using hj)

theorem eval_homogenizePoly_of_ne_zero (p : MvPolynomial (Fin n) ℝ)
    {x : Fin (n + 1) → ℝ} (hx0 : x 0 ≠ 0) :
    MvPolynomial.eval x (homogenizePoly p) =
      x 0 ^ p.totalDegree * MvPolynomial.eval (fun j : Fin n => x j.succ / x 0) p := by
  have h := TauCeti.eval_dehomogenize_div (0 : Fin (n + 1))
    (isHomogeneous_homogenizePoly p) x hx0
  rw [dehomogenize_homogenizePoly] at h
  have hsucc : (fun j : Fin n => x ((0 : Fin (n + 1)).succAbove j) / x 0) =
      fun j => x j.succ / x 0 := rfl
  rw [hsucc] at h
  calc MvPolynomial.eval x (homogenizePoly p)
      = x 0 ^ p.totalDegree *
          ((x 0)⁻¹ ^ p.totalDegree * MvPolynomial.eval x (homogenizePoly p)) := by
          rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hx0, one_pow, one_mul]
    _ = x 0 ^ p.totalDegree * MvPolynomial.eval (fun j : Fin n => x j.succ / x 0) p := by
          rw [← h]

/-- Homogenized system `\bar{f}` augmented by `\bar{f}_{k+1} = ∑_{i=0}^n x_i² - 1` (Section 4). -/
@[expose] def homogenizedSys (f : Fin k → MvPolynomial (Fin n) ℝ) :
    Fin (k + 1) → MvPolynomial (Fin (n + 1)) ℝ :=
  Fin.snoc (fun i => homogenizePoly (f i)) ((∑ j : Fin (n + 1), MvPolynomial.X j ^ 2) - 1)

theorem homogenizedSys_castSucc (f : Fin k → MvPolynomial (Fin n) ℝ) (i : Fin k) :
    homogenizedSys f i.castSucc = homogenizePoly (f i) :=
  Fin.snoc_castSucc ..

theorem homogenizedSys_last (f : Fin k → MvPolynomial (Fin n) ℝ) :
    homogenizedSys f (Fin.last k) = (∑ j : Fin (n + 1), MvPolynomial.X j ^ 2) - 1 :=
  Fin.snoc_last ..

/-- Homogenized penalty objective `\bar{μ}` (Eq. (4.1)). -/
@[expose] def homogenizedMu (f : Fin k → MvPolynomial (Fin n) ℝ)
    (a : EuclideanSpace ℝ (Fin (n + 1))) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  penaltyMu (homogenizedSys f) a β x

theorem homogenizedMu_def (f : Fin k → MvPolynomial (Fin n) ℝ)
    (a : EuclideanSpace ℝ (Fin (n + 1))) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    homogenizedMu f a β x = penaltyMu (homogenizedSys f) a β x :=
  rfl

theorem homogenizedMu_eq (f : Fin k → MvPolynomial (Fin n) ℝ)
    (a : EuclideanSpace ℝ (Fin (n + 1))) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    homogenizedMu f a β x = (β * ((∑ i : Fin k, evalPoly (homogenizePoly (f i)) x ^ 2) +
      (∑ j : Fin (n + 1), x j ^ 2 - 1) ^ 2) + ‖x - a‖ ^ 2) / 2 := by
  rw [homogenizedMu_def, penaltyMu_eq, distSq_def, Fin.sum_univ_castSucc]
  simp only [homogenizedSys_castSucc, homogenizedSys_last, evalPoly_def, map_sub, map_sum,
    map_pow, eval_X, map_one]

end Homogenization

section EmbeddingAndLagrangian

variable {n k : ℕ}

/-- Combine `x : EuclideanSpace ℝ (Fin n)` and `w : EuclideanSpace ℝ (Fin k)` in `ℝ^{n+k}`. -/
@[expose] def joinEuclid (x : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin n ⊕ Fin k) :=
  WithLp.toLp 2 (Sum.elim x.ofLp w.ofLp)

@[simp]
theorem joinEuclid_inl (x : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin k))
    (i : Fin n) :
    joinEuclid x w (Sum.inl i) = x i :=
  rfl

@[simp]
theorem joinEuclid_inr (x : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin k))
    (j : Fin k) :
    joinEuclid x w (Sum.inr j) = w j :=
  rfl

theorem norm_sq_joinEuclid_sub (x a : EuclideanSpace ℝ (Fin n))
    (w b : EuclideanSpace ℝ (Fin k)) :
    ‖joinEuclid x w - joinEuclid a b‖ ^ 2 = ‖x - a‖ ^ 2 + ‖w - b‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Real.norm_eq_abs, sq_abs,
    PiLp.sub_apply, joinEuclid_inl, joinEuclid_inr]

/-- Slack system `g = {f_1 + z_1, ..., f_k + z_k} ⊂ ℝ[x, z]` (Eq. (2.4)). -/
@[expose] def embedPolyG (f : Fin k → MvPolynomial (Fin n) ℝ) :
    Fin k → MvPolynomial (Fin n ⊕ Fin k) ℝ :=
  fun j => MvPolynomial.rename Sum.inl (f j) + MvPolynomial.X (Sum.inr j)

theorem embedPolyG_def (f : Fin k → MvPolynomial (Fin n) ℝ) (j : Fin k) :
    embedPolyG f j = MvPolynomial.rename Sum.inl (f j) + MvPolynomial.X (Sum.inr j) :=
  rfl

@[simp]
theorem eval_embedPolyG (f : Fin k → MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) (z : Fin k → ℝ) (j : Fin k) :
    MvPolynomial.eval (Sum.elim x z) (embedPolyG f j) = MvPolynomial.eval x (f j) + z j := by
  simp [embedPolyG_def, MvPolynomial.eval_rename]

/-- Scaled slack system `h = {f_1 + w_1 / √β, ..., f_k + w_k / √β}` (Eq. (2.5)). -/
@[expose] def embedPolyH (f : Fin k → MvPolynomial (Fin n) ℝ) (β : ℝ) :
    Fin k → MvPolynomial (Fin n ⊕ Fin k) ℝ :=
  fun j => MvPolynomial.rename Sum.inl (f j) +
    MvPolynomial.C (Real.sqrt β)⁻¹ * MvPolynomial.X (Sum.inr j)

theorem embedPolyH_def (f : Fin k → MvPolynomial (Fin n) ℝ) (β : ℝ) (j : Fin k) :
    embedPolyH f β j = MvPolynomial.rename Sum.inl (f j) +
      MvPolynomial.C (Real.sqrt β)⁻¹ * MvPolynomial.X (Sum.inr j) :=
  rfl

@[simp]
theorem eval_embedPolyH (f : Fin k → MvPolynomial (Fin n) ℝ) (β : ℝ)
    (x : Fin n → ℝ) (w : Fin k → ℝ) (j : Fin k) :
    MvPolynomial.eval (Sum.elim x w) (embedPolyH f β j) =
      MvPolynomial.eval x (f j) + (Real.sqrt β)⁻¹ * w j := by
  simp [embedPolyH_def, MvPolynomial.eval_rename]

private lemma pderiv_inr_rename_inl (l : Fin k) (q : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.pderiv (Sum.inr l) (MvPolynomial.rename Sum.inl q) = 0 := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, MvPolynomial.pderiv_X]

theorem surjective_jacobiMatrixAt_embedPolyH (f : Fin k → MvPolynomial (Fin n) ℝ)
    {β : ℝ} (hβ : 0 < β) (p : Fin n ⊕ Fin k → ℝ) :
    Function.Surjective (TauCeti.jacobiMatrixAt (embedPolyH f β) p).mulVec := by
  classical
  intro u
  refine ⟨Sum.elim 0 (fun l => Real.sqrt β * u l), ?_⟩
  ext j
  simp only [Matrix.mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr]
  have hpderiv : ∀ l : Fin k, MvPolynomial.pderiv (Sum.inr l) (embedPolyH f β j) =
      if l = j then MvPolynomial.C (Real.sqrt β)⁻¹ else 0 := fun l => by
    rw [embedPolyH_def, map_add, pderiv_inr_rename_inl l (f j),
      zero_add, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X]
    simp [Pi.single_apply, eq_comm]
  simp only [hpderiv]
  have hsqrt : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
  simp [apply_ite, hsqrt]

/-- Constrained optimization problem Eq. (2.4) over `(x, z) ∈ V_ℝ(g)`. -/
@[expose] def embedProgramG (f : Fin k → MvPolynomial (Fin n) ℝ)
    (a : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin n ⊕ Fin k)) (Fin k) Empty where
  obj p := (β * ∑ j : Fin k, p (Sum.inr j) ^ 2 +
    ∑ i : Fin n, (p (Sum.inl i) - a i) ^ 2) / 2
  eqCon j p := MvPolynomial.eval p.ofLp (embedPolyG f j)
  ineqCon := isEmptyElim

/-- Constrained distance program Eq. (2.5) / Eq. (6.3) over `(x, w) ∈ V_ℝ(h)`. -/
@[expose] def embedProgramH (f : Fin k → MvPolynomial (Fin n) ℝ)
    (a : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin k)) (β : ℝ) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin n ⊕ Fin k)) (Fin k) Empty where
  obj p := ‖p - joinEuclid a b‖ ^ 2 / 2
  eqCon j p := MvPolynomial.eval p.ofLp (embedPolyH f β j)
  ineqCon := isEmptyElim

/-- Lagrangian polynomial system Eq. (6.2) for constrained distance minimization
`min ‖x - b‖² / 2` subject to `h(x) = 0`:
`(x - b) - Jac_h(x)^T λ = 0` and `h(x) = 0`. -/
@[expose] def lagrangianSys {σ ι : Type*} [Fintype ι] (h : ι → MvPolynomial σ ℝ)
    (b : σ → ℝ) : σ ⊕ ι → MvPolynomial (σ ⊕ ι) ℝ
  | Sum.inl i => MvPolynomial.X (Sum.inl i) - MvPolynomial.C (b i) -
      ∑ j : ι, MvPolynomial.rename Sum.inl (MvPolynomial.pderiv i (h j)) *
        MvPolynomial.X (Sum.inr j)
  | Sum.inr j => MvPolynomial.rename Sum.inl (h j)

theorem lagrangianSys_inl {σ ι : Type*} [Fintype ι] (h : ι → MvPolynomial σ ℝ) (b : σ → ℝ)
    (i : σ) :
    lagrangianSys h b (Sum.inl i) = MvPolynomial.X (Sum.inl i) - MvPolynomial.C (b i) -
      ∑ j : ι, MvPolynomial.rename Sum.inl (MvPolynomial.pderiv i (h j)) *
        MvPolynomial.X (Sum.inr j) :=
  rfl

theorem lagrangianSys_inr {σ ι : Type*} [Fintype ι] (h : ι → MvPolynomial σ ℝ) (b : σ → ℝ)
    (j : ι) :
    lagrangianSys h b (Sum.inr j) = MvPolynomial.rename Sum.inl (h j) :=
  rfl

theorem mem_affineZeroLocus_lagrangianSys_iff {σ ι : Type*} [Fintype ι]
    (h : ι → MvPolynomial σ ℝ) (b x : σ → ℝ) (lam : ι → ℝ) :
    Sum.elim x lam ∈ TauCeti.affineZeroLocus (lagrangianSys h b) ↔
      (∀ i : σ, x i - b i = ∑ j : ι, MvPolynomial.eval x (pderiv i (h j)) * lam j) ∧
      (∀ j : ι, MvPolynomial.eval x (h j) = 0) := by
  rw [TauCeti.mem_affineZeroLocus, Sum.forall]
  simp only [lagrangianSys_inl, lagrangianSys_inr, map_sub, map_sum, map_mul, eval_X, eval_C,
    Sum.elim_inl, Sum.elim_inr, MvPolynomial.eval_rename, Function.comp_def, sub_eq_zero]

end EmbeddingAndLagrangian

section TracingMatrix

variable {n k : ℕ}

/-- Symmetric tracing matrix `β · ∂(Jac_f^T · f)/∂x + I` (Section 6.2). -/
@[expose] def symmTracingMatrix (f : Fin k → MvPolynomial (Fin n) ℝ) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  β • TauCeti.jacobiMatrixAt (jacTransposeMulPoly f) x.ofLp + 1

theorem symmTracingMatrix_def (f : Fin k → MvPolynomial (Fin n) ℝ) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    symmTracingMatrix f β x =
      β • TauCeti.jacobiMatrixAt (jacTransposeMulPoly f) x.ofLp + 1 :=
  rfl

theorem symmTracingMatrix_apply (f : Fin k → MvPolynomial (Fin n) ℝ) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    symmTracingMatrix f β x i j =
      β * ∑ l : Fin k, (evalPoly (pderiv j (pderiv i (f l))) x * evalPoly (f l) x +
        evalPoly (pderiv i (f l)) x * evalPoly (pderiv j (f l)) x) +
      (if i = j then 1 else 0) := by
  rw [symmTracingMatrix_def]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    TauCeti.jacobiMatrixAt_apply, jacTransposeMulPoly_def, map_sum, MvPolynomial.pderiv_mul,
    evalPoly_def, map_add, map_mul]

theorem symmTracingMatrix_isHermitian (f : Fin k → MvPolynomial (Fin n) ℝ) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (symmTracingMatrix f β x).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, symmTracingMatrix_apply,
    eq_comm (a := j)]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [MvPolynomial.pderiv_comm i j (f l)]
  ring

end TracingMatrix

end Papers.arxiv_2101_12453
