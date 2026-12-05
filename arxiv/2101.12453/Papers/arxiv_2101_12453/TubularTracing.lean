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

public import Papers.arxiv_2101_12453.Defs
public import Papers.arxiv_2101_12453.Embeddings
public import Papers.arxiv_2101_12453.TubularProjection

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.MvPolynomial.Jacobian

/-!
# Tubular Companion Curve Tracing (Section 6.1)

Second half of Section 6.1 of Wenyuan Wu and Changbo Chen,
*"A Companion Curve Tracing Method for Rank-deficient Polynomial Systems"* (`arXiv:2101.12453v1`):

- Unconditional nonemptiness and tubular neighborhood of the scaled slack variety
  `V_ℝ(embedPolyH f β)` (`embedPolyH_variety_nonempty`, `cor_regular3`, Corollary 6.3).
- Main tubular path-tracing theorem (`main_tubular_tracing`, Theorem 6.4): open tubular
  neighborhood `U' ⊇ V_ℝ(f)`, smooth projection `xProj`, unique minimum-distance critical point,
  isolated simple criticality of `criticalSys`, and unique continuous / piecewise-smooth curve
  tracking without curve jumping.

## Main declarations

- `embedPolyH_variety_nonempty`, `cor_regular3`, `main_tubular_tracing`.

## Source correspondence

- Corollary 6.3 (Section 6.1): `embedPolyH_variety_nonempty`,
  `cor_regular3` (establishes `V_ℝ(embedPolyH f β) ≠ ∅` unconditionally for all `β > 0`).
- Theorem 6.4 (Section 6.1): `main_tubular_tracing`.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_12453

open Filter MvPolynomial Set Topology
open scoped BigOperators ContDiff InnerProductSpace Matrix

section SlackTubularAndCurveTracing

/-- For any polynomial system `f` and `β > 0`, the scaled slack variety of `embedPolyH f β`
is always nonempty, independently of whether `realVariety f` is nonempty. -/
theorem embedPolyH_variety_nonempty {n k : ℕ} (f : Fin k → MvPolynomial (Fin n) ℝ)
    {β : ℝ} (hβ : 0 < β) :
    ({p : EuclideanSpace ℝ (Fin n ⊕ Fin k) |
      p.ofLp ∈ TauCeti.affineZeroLocus (embedPolyH f β)}).Nonempty := by
  let w₀ : Fin k → ℝ := fun j ↦ -Real.sqrt β * MvPolynomial.eval 0 (f j)
  refine ⟨WithLp.toLp 2 (Sum.elim (0 : Fin n → ℝ) w₀), ?_⟩
  change (WithLp.toLp 2 (Sum.elim (0 : Fin n → ℝ) w₀)).ofLp ∈
    TauCeti.affineZeroLocus (embedPolyH f β)
  rw [TauCeti.mem_affineZeroLocus]
  intro j
  change MvPolynomial.eval (Sum.elim (0 : Fin n → ℝ) w₀) (embedPolyH f β j) = 0
  rw [eval_embedPolyH]
  have hsqrt : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
  simp only [w₀]
  field_simp [hsqrt]
  ring

/-- **Corollary 6.3**: for any `f` and `β > 0`, the slack variety of
`embedPolyH f β` admits a tubular neighborhood `U ⊆ EuclideanSpace ℝ (Fin n ⊕ Fin k)` (with
continuous positive normal radius `δ`) on which every point `q` has a unique minimum-distance
normal projection `proj q` onto `V_ℝ(embedPolyH f β)` (`dist · q` and `‖· - q‖²`) with
`‖q - proj q‖ < δ ⟨proj q, _⟩` and a unique isolated simple zero `(proj q, lam_q)` of
`lagrangianSys (embedPolyH f β) q.ofLp` over both `ℝ` and `ℂ`. -/
theorem cor_regular3 {n k : ℕ} (f : Fin k → MvPolynomial (Fin n) ℝ) {β : ℝ} (hβ : 0 < β) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin n ⊕ Fin k)))
      (proj : EuclideanSpace ℝ (Fin n ⊕ Fin k) → EuclideanSpace ℝ (Fin n ⊕ Fin k))
      (δ : {p : EuclideanSpace ℝ (Fin n ⊕ Fin k) |
        p.ofLp ∈ TauCeti.affineZeroLocus (embedPolyH f β)} → ℝ),
      IsOpen U ∧
      {p : EuclideanSpace ℝ (Fin n ⊕ Fin k) |
        p.ofLp ∈ TauCeti.affineZeroLocus (embedPolyH f β)} ⊆ U ∧
      Continuous δ ∧ (∀ x, 0 < δ x) ∧ ContDiffOn ℝ ∞ proj U ∧
      (∀ x : {p : EuclideanSpace ℝ (Fin n ⊕ Fin k) |
        p.ofLp ∈ TauCeti.affineZeroLocus (embedPolyH f β)}, proj x.1 = x.1) ∧
      (∀ (x : {p : EuclideanSpace ℝ (Fin n ⊕ Fin k) |
          p.ofLp ∈ TauCeti.affineZeroLocus (embedPolyH f β)})
        (v : EuclideanSpace ℝ (Fin n ⊕ Fin k)),
        (∀ w : EuclideanSpace ℝ (Fin n ⊕ Fin k),
          TauCeti.jacobiMatrixAt (embedPolyH f β) x.1.ofLp *ᵥ w.ofLp = 0 →
          ⟪v, w⟫_ℝ = 0) →
        ‖v‖ < δ x → x.1 + v ∈ U ∧ proj (x.1 + v) = x.1) ∧
      ∀ q ∈ U,
        (proj q).ofLp ∈ TauCeti.affineZeroLocus (embedPolyH f β) ∧
        IsMinOn (dist · q)
          {p : EuclideanSpace ℝ (Fin n ⊕ Fin k) |
            p.ofLp ∈ TauCeti.affineZeroLocus (embedPolyH f β)} (proj q) ∧
        IsMinOn (fun p ↦ ‖p - q‖ ^ 2)
          {p : EuclideanSpace ℝ (Fin n ⊕ Fin k) |
            p.ofLp ∈ TauCeti.affineZeroLocus (embedPolyH f β)} (proj q) ∧
        (∀ p' : EuclideanSpace ℝ (Fin n ⊕ Fin k),
          p'.ofLp ∈ TauCeti.affineZeroLocus (embedPolyH f β) →
          IsMinOn (dist · q)
            {p : EuclideanSpace ℝ (Fin n ⊕ Fin k) |
              p.ofLp ∈ TauCeti.affineZeroLocus (embedPolyH f β)} p' →
          p' = proj q) ∧
        (∀ p' : EuclideanSpace ℝ (Fin n ⊕ Fin k),
          p'.ofLp ∈ TauCeti.affineZeroLocus (embedPolyH f β) →
          IsMinOn (fun p ↦ ‖p - q‖ ^ 2)
            {p : EuclideanSpace ℝ (Fin n ⊕ Fin k) |
              p.ofLp ∈ TauCeti.affineZeroLocus (embedPolyH f β)} p' →
          p' = proj q) ∧
        (∀ w : EuclideanSpace ℝ (Fin n ⊕ Fin k),
          TauCeti.jacobiMatrixAt (embedPolyH f β) (proj q).ofLp *ᵥ w.ofLp = 0 →
          ⟪q - proj q, w⟫_ℝ = 0) ∧
        (∃ hmem : (proj q).ofLp ∈ TauCeti.affineZeroLocus (embedPolyH f β),
          ‖q - proj q‖ < δ ⟨proj q, hmem⟩) ∧
        (∃! lam_q : Fin k → ℝ,
          Sum.elim (proj q).ofLp lam_q ∈
            TauCeti.affineZeroLocus (lagrangianSys (embedPolyH f β) q.ofLp)) ∧
        (∀ lam_q : Fin k → ℝ,
          Sum.elim (proj q).ofLp lam_q ∈
            TauCeti.affineZeroLocus (lagrangianSys (embedPolyH f β) q.ofLp) →
          IsSimpleZero (lagrangianSys (embedPolyH f β) q.ofLp)
            (Sum.elim (proj q).ofLp lam_q)) := by
  obtain ⟨U, proj, δ, hUo, hsub, hδc, hδp, hprojcd, hfix, htube, hprops⟩ :=
    lem_regular2_affineZeroLocus (embedPolyH f β) (embedPolyH_variety_nonempty f hβ)
      fun p _ ↦ surjective_jacobiMatrixAt_embedPolyH f hβ p
  refine ⟨U, proj, δ, hUo, hsub, hδc, hδp, hprojcd, hfix, htube, fun q hqU ↦ ?_⟩
  obtain ⟨hm, hmd, hund, hnorm, hrad, hkkt, hsimp⟩ := hprops q hqU
  have hsq_of_dist : ∀ p : EuclideanSpace ℝ (Fin n ⊕ Fin k),
      IsMinOn (dist · q)
        {x : EuclideanSpace ℝ (Fin n ⊕ Fin k) |
          x.ofLp ∈ TauCeti.affineZeroLocus (embedPolyH f β)} p →
      IsMinOn (fun x ↦ ‖x - q‖ ^ 2)
        {x : EuclideanSpace ℝ (Fin n ⊕ Fin k) |
          x.ofLp ∈ TauCeti.affineZeroLocus (embedPolyH f β)} p :=
    fun p hp y hy ↦ by
      change ‖p - q‖ ^ 2 ≤ ‖y - q‖ ^ 2
      rw [← dist_eq_norm, ← dist_eq_norm]
      exact pow_le_pow_left₀ dist_nonneg (hp hy) 2
  have hdist_of_sq : ∀ p : EuclideanSpace ℝ (Fin n ⊕ Fin k),
      IsMinOn (fun x ↦ ‖x - q‖ ^ 2)
        {x : EuclideanSpace ℝ (Fin n ⊕ Fin k) |
          x.ofLp ∈ TauCeti.affineZeroLocus (embedPolyH f β)} p →
      IsMinOn (dist · q)
        {x : EuclideanSpace ℝ (Fin n ⊕ Fin k) |
          x.ofLp ∈ TauCeti.affineZeroLocus (embedPolyH f β)} p :=
    fun p hp y hy ↦ by
      have hle : ‖p - q‖ ^ 2 ≤ ‖y - q‖ ^ 2 := hp hy
      change dist p q ≤ dist y q
      rw [dist_eq_norm, dist_eq_norm]
      nlinarith [norm_nonneg (p - q), norm_nonneg (y - q)]
  exact ⟨hm, hmd, hsq_of_dist (proj q) hmd, hund,
    fun p' hp' hsq ↦ hund p' hp' (hdist_of_sq p' hsq), hnorm, hrad, hkkt, hsimp⟩

private def projLeftCLM {n k : ℕ} :
    EuclideanSpace ℝ (Fin n ⊕ Fin k) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin n ↦
      (ContinuousLinearMap.proj (Sum.inl i) : (Fin n ⊕ Fin k → ℝ) →L[ℝ] ℝ).comp
        (EuclideanSpace.equiv (Fin n ⊕ Fin k) ℝ).toContinuousLinearMap)

private def joinEuclidZeroCLM {n k : ℕ} :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin k) :=
  (EuclideanSpace.equiv (Fin n ⊕ Fin k) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi
      (Sum.elim
        (fun i : Fin n ↦
          (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).comp
            (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap)
        (fun _ : Fin k ↦ 0)))

private lemma joinEuclid_zero_eq {n k : ℕ} (a : EuclideanSpace ℝ (Fin n)) :
    joinEuclid a (0 : EuclideanSpace ℝ (Fin k)) = joinEuclidZeroCLM a := by
  ext (i | j) <;> rfl

private lemma pderiv_inl_rename_inl {σ ι : Type*} (r : σ) (p : MvPolynomial σ ℝ) :
    MvPolynomial.pderiv (Sum.inl (β := ι) r) (MvPolynomial.rename Sum.inl p) =
      MvPolynomial.rename Sum.inl (MvPolynomial.pderiv r p) :=
  MvPolynomial.pderiv_rename Sum.inl_injective r p

private lemma pderiv_inr_rename_inl_gen {σ ι : Type*} (l : ι) (p : MvPolynomial σ ℝ) :
    MvPolynomial.pderiv (Sum.inr (α := σ) l) (MvPolynomial.rename Sum.inl p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private lemma jacobiMatrixAt_lagrangianSys_mulVec_inr {σ ι : Type*} [Fintype σ] [Fintype ι]
    (h : ι → MvPolynomial σ ℝ) (b x Δx : σ → ℝ) (lam Δlam : ι → ℝ) (j : ι) :
    ((TauCeti.jacobiMatrixAt (lagrangianSys h b) (Sum.elim x lam)).mulVec
      (Sum.elim Δx Δlam)) (Sum.inr j) =
      ((TauCeti.jacobiMatrixAt h x).mulVec Δx) j := by
  classical
  simp only [Matrix.mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, lagrangianSys_inr, pderiv_inr_rename_inl_gen,
    pderiv_inl_rename_inl, map_zero, zero_mul, Finset.sum_const_zero, add_zero,
    MvPolynomial.eval_rename, Function.comp_def]

private lemma jacobiMatrixAt_lagrangianSys_mulVec_inl {σ ι : Type*} [Fintype σ] [Fintype ι]
    (h : ι → MvPolynomial σ ℝ) (b x Δx : σ → ℝ) (lam Δlam : ι → ℝ) (i : σ) :
    ((TauCeti.jacobiMatrixAt (lagrangianSys h b) (Sum.elim x lam)).mulVec
      (Sum.elim Δx Δlam)) (Sum.inl i) =
      Δx i - ∑ j : ι, ((∑ r : σ, MvPolynomial.eval x (pderiv r (pderiv i (h j))) * Δx r) *
        lam j + MvPolynomial.eval x (pderiv i (h j)) * Δlam j) := by
  classical
  simp only [Matrix.mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, lagrangianSys_inl]
  have h1 : (∑ r : σ, MvPolynomial.eval (Sum.elim x lam)
      (MvPolynomial.pderiv (Sum.inl r) (MvPolynomial.X (Sum.inl i) - MvPolynomial.C (b i) -
        ∑ j : ι, MvPolynomial.rename Sum.inl (pderiv i (h j)) * MvPolynomial.X (Sum.inr j))) *
      Δx r) =
      Δx i - ∑ j : ι, (∑ r : σ, MvPolynomial.eval x (pderiv r (pderiv i (h j))) * Δx r) *
        lam j := by
    have hpd : ∀ r : σ, MvPolynomial.eval (Sum.elim x lam)
        (MvPolynomial.pderiv (Sum.inl r) (MvPolynomial.X (Sum.inl i) - MvPolynomial.C (b i) -
          ∑ j : ι, MvPolynomial.rename Sum.inl (pderiv i (h j)) * MvPolynomial.X (Sum.inr j))) =
        (if r = i then (1 : ℝ) else 0) -
          ∑ j : ι, MvPolynomial.eval x (pderiv r (pderiv i (h j))) * lam j := fun r ↦ by
      simp only [map_sub, map_sum, MvPolynomial.pderiv_X, MvPolynomial.pderiv_C, sub_zero,
        MvPolynomial.pderiv_mul, pderiv_inl_rename_inl, MvPolynomial.pderiv_X,
        Pi.single_apply, Sum.inl.injEq, reduceCtorEq, ↓reduceIte, mul_zero, add_zero,
        map_mul, MvPolynomial.eval_X, Sum.elim_inr, MvPolynomial.eval_rename,
        Function.comp_def, Sum.elim_inl]
      simp [eq_comm]
    simp only [hpd, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    congr 1
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
  have h2 : (∑ l : ι, MvPolynomial.eval (Sum.elim x lam)
      (MvPolynomial.pderiv (Sum.inr l) (MvPolynomial.X (Sum.inl i) - MvPolynomial.C (b i) -
        ∑ j : ι, MvPolynomial.rename Sum.inl (pderiv i (h j)) * MvPolynomial.X (Sum.inr j))) *
      Δlam l) =
      - ∑ j : ι, MvPolynomial.eval x (pderiv i (h j)) * Δlam j := by
    have hpd : ∀ l : ι, MvPolynomial.eval (Sum.elim x lam)
        (MvPolynomial.pderiv (Sum.inr l) (MvPolynomial.X (Sum.inl i) - MvPolynomial.C (b i) -
          ∑ j : ι, MvPolynomial.rename Sum.inl (pderiv i (h j)) * MvPolynomial.X (Sum.inr j))) =
        - MvPolynomial.eval x (pderiv i (h l)) := fun l ↦ by
      simp only [map_sub, map_sum, MvPolynomial.pderiv_X, MvPolynomial.pderiv_C, sub_zero,
        MvPolynomial.pderiv_mul, pderiv_inr_rename_inl_gen, zero_mul, zero_add,
        Pi.single_apply, reduceCtorEq, ↓reduceIte, Sum.inr.injEq, mul_ite, mul_one, mul_zero,
        zero_sub, map_neg, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        MvPolynomial.eval_rename, Function.comp_def, Sum.elim_inl]
    simp only [hpd, neg_mul, Finset.sum_neg_distrib]
  rw [h1, h2]
  simp only [Finset.sum_add_distrib]
  ring

private lemma lagrangianSys_embedPolyH_iff {n k : ℕ} (f : Fin k → MvPolynomial (Fin n) ℝ)
    {β : ℝ} (hβ : 0 < β) (a x : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin k))
    (lam : Fin k → ℝ) :
    Sum.elim (joinEuclid x w).ofLp lam ∈
      TauCeti.affineZeroLocus (lagrangianSys (embedPolyH f β) (joinEuclid a 0).ofLp) ↔
      w = (-Real.sqrt β) • evalSys f x ∧
      (∀ j : Fin k, lam j = -β * evalPoly (f j) x) ∧
      criticalMap f β x = a := by
  rw [mem_affineZeroLocus_lagrangianSys_iff]
  have hsqrt : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
  have hsq : Real.sqrt β * Real.sqrt β = β := Real.mul_self_sqrt hβ.le
  have hp_inl : ∀ (i : Fin n) (j : Fin k),
      MvPolynomial.eval (joinEuclid x w).ofLp (pderiv (Sum.inl i) (embedPolyH f β j)) =
      evalPoly (pderiv i (f j)) x := fun i j ↦ by
    rw [embedPolyH_def, map_add, MvPolynomial.pderiv_rename Sum.inl_injective,
      MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X, Pi.single_apply]
    simp [evalPoly_def, MvPolynomial.eval_rename, Function.comp_def]
  have hp_inr : ∀ (l j : Fin k),
      MvPolynomial.eval (joinEuclid x w).ofLp (pderiv (Sum.inr l) (embedPolyH f β j)) =
      if l = j then (Real.sqrt β)⁻¹ else 0 := fun l j ↦ by
    rw [embedPolyH_def, map_add, pderiv_inr_rename_inl_gen, zero_add, MvPolynomial.pderiv_C_mul,
      MvPolynomial.pderiv_X, Pi.single_apply]
    by_cases hlj : l = j <;> simp [hlj, eq_comm]
  constructor
  · rintro ⟨hstat, hzero⟩
    have hw_coord : ∀ j : Fin k, w j = -Real.sqrt β * evalPoly (f j) x := fun j ↦ by
      have hj := hzero j
      change MvPolynomial.eval (Sum.elim x.ofLp w.ofLp) (embedPolyH f β j) = 0 at hj
      rw [eval_embedPolyH] at hj
      have hj' : (Real.sqrt β)⁻¹ * w j = -evalPoly (f j) x := eq_neg_of_add_eq_zero_right hj
      calc w j = Real.sqrt β * ((Real.sqrt β)⁻¹ * w j) := by field_simp [hsqrt]
        _ = Real.sqrt β * (-evalPoly (f j) x) := by rw [hj']
        _ = -Real.sqrt β * evalPoly (f j) x := by ring
    have hw : w = (-Real.sqrt β) • evalSys f x := by
      ext j; simp [hw_coord j]
    have hlam : ∀ j : Fin k, lam j = -β * evalPoly (f j) x := fun j ↦ by
      have hj := hstat (Sum.inr j)
      simp only [joinEuclid_inr, PiLp.zero_apply, sub_zero, hp_inr, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hj
      have hj' : lam j = Real.sqrt β * w j := by
        calc lam j = Real.sqrt β * ((Real.sqrt β)⁻¹ * lam j) := by field_simp [hsqrt]
          _ = Real.sqrt β * w j := by rw [← hj]
      rw [hj', hw_coord j]
      calc Real.sqrt β * (-Real.sqrt β * evalPoly (f j) x) =
          -(Real.sqrt β * Real.sqrt β) * evalPoly (f j) x := by ring
        _ = -β * evalPoly (f j) x := by rw [hsq]
    have hcrit : criticalMap f β x = a := by
      ext i
      have hi := hstat (Sum.inl i)
      simp only [joinEuclid_inl, hp_inl, hlam] at hi
      simp only [criticalMap_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        jacTransposeMul_apply, Finset.mul_sum]
      linarith [show (∑ j : Fin k, evalPoly (pderiv i (f j)) x * (-β * evalPoly (f j) x)) =
          -∑ j : Fin k, β * (evalPoly (pderiv i (f j)) x * evalPoly (f j) x) from by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring]
    exact ⟨hw, hlam, hcrit⟩
  · rintro ⟨rfl, hlam, hcrit⟩
    refine ⟨?_, ?_⟩
    · rintro (i | j)
      · have hi := congrFun (congrArg WithLp.ofLp hcrit) i
        simp only [criticalMap_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          jacTransposeMul_apply, Finset.mul_sum] at hi
        simp only [joinEuclid_inl, hp_inl, hlam]
        linarith [show (∑ j : Fin k, evalPoly (pderiv i (f j)) x * (-β * evalPoly (f j) x)) =
            -∑ j : Fin k, β * (evalPoly (pderiv i (f j)) x * evalPoly (f j) x) from by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring]
      · simp only [joinEuclid_inr, PiLp.zero_apply, sub_zero, hp_inr, hlam, ite_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, PiLp.smul_apply, smul_eq_mul,
          evalSys_apply]
        calc -Real.sqrt β * evalPoly (f j) x =
            (Real.sqrt β)⁻¹ * (-(Real.sqrt β * Real.sqrt β) * evalPoly (f j) x) := by
              field_simp [hsqrt]
          _ = (Real.sqrt β)⁻¹ * (-β * evalPoly (f j) x) := by rw [hsq]
    · intro j
      change MvPolynomial.eval (Sum.elim x.ofLp ((-Real.sqrt β • evalSys f x).ofLp))
        (embedPolyH f β j) = 0
      rw [eval_embedPolyH]
      simp only [PiLp.smul_apply, smul_eq_mul, evalSys_apply, evalPoly_def]
      field_simp [hsqrt]
      ring

private lemma jacobiMatrixAt_criticalSys_mulVec {n k : ℕ} (f : Fin k → MvPolynomial (Fin n) ℝ)
    (β : ℝ) (a x Δx : Fin n → ℝ) (i : Fin n) :
    ((TauCeti.jacobiMatrixAt (criticalSys f β a) x).mulVec Δx) i =
      Δx i + β * ∑ j : Fin k,
        ((∑ r : Fin n, MvPolynomial.eval x (pderiv r (pderiv i (f j))) * Δx r) *
          MvPolynomial.eval x (f j) +
         MvPolynomial.eval x (pderiv i (f j)) *
          ∑ r : Fin n, MvPolynomial.eval x (pderiv r (f j)) * Δx r) := by
  classical
  simp only [Matrix.mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply]
  have hp : ∀ r : Fin n, MvPolynomial.eval x (pderiv r (criticalSys f β a i)) =
      (if r = i then (1 : ℝ) else 0) + β * ∑ j : Fin k,
        (MvPolynomial.eval x (pderiv r (pderiv i (f j))) * MvPolynomial.eval x (f j) +
         MvPolynomial.eval x (pderiv i (f j)) * MvPolynomial.eval x (pderiv r (f j))) :=
    fun r ↦ by
      simp only [criticalSys_def, jacTransposeMulPoly_def, map_add, map_sub, map_sum, map_mul,
        MvPolynomial.pderiv_X, MvPolynomial.pderiv_C, sub_zero,
        MvPolynomial.pderiv_mul, MvPolynomial.eval_C, Pi.single_apply]
      simp [eq_comm]
  simp only [hp, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  congr 1
  simp only [Finset.sum_add_distrib, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1 <;>
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma isSimpleZero_criticalSys_of_lagrangianSys {n k : ℕ}
    (f : Fin k → MvPolynomial (Fin n) ℝ) {β : ℝ} (hβ : 0 < β)
    (a x : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin k)) (lam : Fin k → ℝ)
    (hsimp : IsSimpleZero (lagrangianSys (embedPolyH f β) (joinEuclid a 0).ofLp)
      (Sum.elim (joinEuclid x w).ofLp lam)) :
    IsSimpleZero (criticalSys f β a.ofLp) x.ofLp := by
  obtain ⟨_, hlam, hcrit⟩ :=
    (lagrangianSys_embedPolyH_iff f hβ a x w lam).mp hsimp.mem_affineZeroLocus
  have hmem : x.ofLp ∈ TauCeti.affineZeroLocus (criticalSys f β a.ofLp) :=
    (criticalMap_eq_iff f β a x).mp hcrit
  refine isSimpleZero_of_injective_mulVec hmem ?_
  rw [← Matrix.coe_mulVecLin, LinearMap.ker_eq_bot.symm, Submodule.eq_bot_iff]
  intro Δx hΔx
  have hΔx_ker : (TauCeti.jacobiMatrixAt (criticalSys f β a.ofLp) x.ofLp).mulVec Δx = 0 :=
    LinearMap.mem_ker.mp hΔx
  let Δf : Fin k → ℝ := fun j ↦ ∑ r : Fin n, MvPolynomial.eval x.ofLp (pderiv r (f j)) * Δx r
  let Δw : Fin k → ℝ := fun j ↦ -Real.sqrt β * Δf j
  let Δlam : Fin k → ℝ := fun j ↦ -β * Δf j
  let Δ : (Fin n ⊕ Fin k) ⊕ Fin k → ℝ := Sum.elim (Sum.elim Δx Δw) Δlam
  have hsqrt : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
  have hsq : Real.sqrt β * Real.sqrt β = β := Real.mul_self_sqrt hβ.le
  have hp_inl : ∀ (i : Fin n) (j : Fin k),
      MvPolynomial.eval (joinEuclid x w).ofLp (pderiv (Sum.inl i) (embedPolyH f β j)) =
      MvPolynomial.eval x.ofLp (pderiv i (f j)) := fun i j ↦ by
    rw [embedPolyH_def, map_add, MvPolynomial.pderiv_rename Sum.inl_injective,
      MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X, Pi.single_apply]
    simp [MvPolynomial.eval_rename, Function.comp_def]
  have hp_inl2 : ∀ (r i : Fin n) (j : Fin k),
      MvPolynomial.eval (joinEuclid x w).ofLp
        (pderiv (Sum.inl r) (pderiv (Sum.inl i) (embedPolyH f β j))) =
      MvPolynomial.eval x.ofLp (pderiv r (pderiv i (f j))) := fun r i j ↦ by
    rw [embedPolyH_def, map_add, MvPolynomial.pderiv_rename Sum.inl_injective,
      MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X, Pi.single_apply]
    simp [MvPolynomial.pderiv_rename Sum.inl_injective, MvPolynomial.eval_rename,
      Function.comp_def]
  have hp_inr_inl : ∀ (l : Fin k) (i : Fin n) (j : Fin k),
      pderiv (Sum.inr l) (pderiv (Sum.inl i) (embedPolyH f β j)) = 0 := fun l i j ↦ by
    rw [embedPolyH_def, map_add, MvPolynomial.pderiv_rename Sum.inl_injective,
      MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X, Pi.single_apply]
    simp [pderiv_inr_rename_inl_gen]
  have hp_inr : ∀ (l j : Fin k),
      MvPolynomial.eval (joinEuclid x w).ofLp (pderiv (Sum.inr l) (embedPolyH f β j)) =
      if l = j then (Real.sqrt β)⁻¹ else 0 := fun l j ↦ by
    rw [embedPolyH_def, map_add, pderiv_inr_rename_inl_gen, zero_add, MvPolynomial.pderiv_C_mul,
      MvPolynomial.pderiv_X, Pi.single_apply]
    by_cases hlj : l = j <;> simp [hlj, eq_comm]
  have hp_inr_any : ∀ (z : Fin n ⊕ Fin k) (l j : Fin k),
      pderiv z (pderiv (Sum.inr l) (embedPolyH f β j)) = 0 := fun z l j ↦ by
    rw [embedPolyH_def, map_add, pderiv_inr_rename_inl_gen, zero_add, MvPolynomial.pderiv_C_mul,
      MvPolynomial.pderiv_X, Pi.single_apply]
    split_ifs <;> simp
  have hker_big : (TauCeti.jacobiMatrixAt (lagrangianSys (embedPolyH f β) (joinEuclid a 0).ofLp)
      (Sum.elim (joinEuclid x w).ofLp lam)).mulVec Δ = 0 := by
    ext ((i | l) | j)
    · rw [jacobiMatrixAt_lagrangianSys_mulVec_inl]
      have hcrit_i := congrFun hΔx_ker i
      rw [jacobiMatrixAt_criticalSys_mulVec] at hcrit_i
      simp only [Sum.elim_inl, Fintype.sum_sum_type, hp_inl2, hp_inr_inl, map_zero, zero_mul,
        Finset.sum_const_zero, add_zero, hp_inl, hlam, Δlam, Δf, evalPoly_def]
      calc Δx i - ∑ j : Fin k, ((∑ r : Fin n,
              MvPolynomial.eval x.ofLp (pderiv r (pderiv i (f j))) * Δx r) *
              (-β * MvPolynomial.eval x.ofLp (f j)) +
            MvPolynomial.eval x.ofLp (pderiv i (f j)) *
              (-β * ∑ r : Fin n, MvPolynomial.eval x.ofLp (pderiv r (f j)) * Δx r))
          = Δx i + β * ∑ j : Fin k,
              ((∑ r : Fin n, MvPolynomial.eval x.ofLp (pderiv r (pderiv i (f j))) * Δx r) *
                MvPolynomial.eval x.ofLp (f j) +
               MvPolynomial.eval x.ofLp (pderiv i (f j)) *
                ∑ r : Fin n, MvPolynomial.eval x.ofLp (pderiv r (f j)) * Δx r) := by
            rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, Finset.mul_sum]
            refine congrArg (Δx i + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
            ring
        _ = 0 := hcrit_i
    · rw [jacobiMatrixAt_lagrangianSys_mulVec_inl]
      simp only [Sum.elim_inr, hp_inr_any, map_zero, zero_mul, Finset.sum_const_zero,
        hp_inr, ite_mul, zero_mul, zero_add, Δw, Δlam]
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ↓reduceIte]
      calc -Real.sqrt β * Δf l - (Real.sqrt β)⁻¹ * (-β * Δf l)
          = (-Real.sqrt β + (Real.sqrt β)⁻¹ * (Real.sqrt β * Real.sqrt β)) * Δf l := by
            rw [hsq]; ring
        _ = 0 := by field_simp [hsqrt]; ring
    · rw [jacobiMatrixAt_lagrangianSys_mulVec_inr]
      simp only [Matrix.mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply, Fintype.sum_sum_type,
        Sum.elim_inl, Sum.elim_inr, hp_inl, hp_inr, ite_mul, zero_mul, Δw, Δf, Pi.zero_apply]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      field_simp [hsqrt]
      ring
  have hΔ0 := hsimp.bijective_mulVec.injective (hker_big.trans (Matrix.mulVec_zero _).symm)
  ext i
  exact congrFun hΔ0 (Sum.inl (Sum.inl i))

private lemma curve_tracking_unique_of_simple_zeros {n k : ℕ}
    (f : Fin k → MvPolynomial (Fin n) ℝ) (β : ℝ)
    {U' : Set (EuclideanSpace ℝ (Fin n))}
    {xProj : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hcrit : ∀ a ∈ U', criticalMap f β (xProj a) = a)
    (hsimp : ∀ a ∈ U', IsSimpleZero (criticalSys f β a.ofLp) (xProj a).ofLp)
    {γ x : ℝ → EuclideanSpace ℝ (Fin n)} {s : Set ℝ} {t₀ : ℝ}
    (hs_conn : IsPreconnected s) (ht₀ : t₀ ∈ s) (hγ_in : ∀ t ∈ s, γ t ∈ U')
    (hx_cont : ContinuousOn x s) (hx_proj : ContinuousOn (xProj ∘ γ) s)
    (hx₀ : x t₀ = xProj (γ t₀)) (hx_crit : ∀ t ∈ s, criticalMap f β (x t) = γ t) :
    ∀ t ∈ s, x t = xProj (γ t) := by
  let S_eq : Set ℝ := {t | x t = xProj (γ t)}
  have hclosed_in : ∀ t ∈ s \ S_eq, ∃ V ∈ 𝓝[s] t, Disjoint V (s ∩ S_eq) := by
    intro t ⟨hts, htne⟩
    have hneq : x t ≠ xProj (γ t) := htne
    obtain ⟨V₁, V₂, hV₁o, hV₂o, hxV₁, hxV₂, hdisj⟩ := t2_separation hneq
    have hV₁_pre : x ⁻¹' V₁ ∈ 𝓝[s] t :=
      (hx_cont t hts).preimage_mem_nhdsWithin (hV₁o.mem_nhds hxV₁)
    have hV₂_pre : (xProj ∘ γ) ⁻¹' V₂ ∈ 𝓝[s] t :=
      (hx_proj t hts).preimage_mem_nhdsWithin (hV₂o.mem_nhds hxV₂)
    refine ⟨x ⁻¹' V₁ ∩ (xProj ∘ γ) ⁻¹' V₂, inter_mem hV₁_pre hV₂_pre, ?_⟩
    rw [Set.disjoint_left]
    rintro u ⟨hu1, hu2⟩ ⟨_, hu_eq⟩
    exact Set.disjoint_left.mp hdisj hu1 (by rwa [hu_eq])
  have hopen_in : ∀ t ∈ s ∩ S_eq, ∃ V ∈ 𝓝[s] t, V ⊆ S_eq := by
    intro t ⟨hts, hteq⟩
    have ha : γ t ∈ U' := hγ_in t hts
    have hsz := hsimp (γ t) ha
    let F : (Fin n → ℝ) → (Fin n → ℝ) :=
      fun y i ↦ MvPolynomial.eval y (criticalSys f β (γ t).ofLp i)
    have hF_cd : ContDiffAt ℝ 1 F (xProj (γ t)).ofLp :=
      ((TauCeti.analyticOnNhd_eval_family _).contDiff.contDiffAt).of_le le_top
    have hbij : Function.Bijective
        (fderiv ℝ F (xProj (γ t)).ofLp : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) := by
      have hfun := congrArg (fun T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) ↦ ⇑T)
        (TauCeti.fderiv_eval_family (criticalSys f β (γ t).ofLp) (xProj (γ t)).ofLp)
      change Function.Bijective (fderiv ℝ F _)
      rw [show ⇑(fderiv ℝ F _) = (TauCeti.jacobiMatrixAt (criticalSys f β (γ t).ofLp)
          (xProj (γ t)).ofLp).mulVec from hfun]
      exact hsz.bijective_mulVec
    let e : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
      (LinearEquiv.ofBijective (fderiv ℝ F (xProj (γ t)).ofLp : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
        hbij).toContinuousLinearEquiv
    have he : (e : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) = fderiv ℝ F (xProj (γ t)).ofLp := by
      ext v i; rfl
    have hstr : HasStrictFDerivAt F (e : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (xProj (γ t)).ofLp := by
      rw [he]
      exact hF_cd.hasStrictFDerivAt_fderiv one_ne_zero
    let Φ := hstr.toOpenPartialHomeomorph F
    let W : Set (EuclideanSpace ℝ (Fin n)) := (EuclideanSpace.equiv (Fin n) ℝ) ⁻¹' Φ.source
    have hWo : IsOpen W := Φ.open_source.preimage (EuclideanSpace.equiv (Fin n) ℝ).continuous
    have hmemW : xProj (γ t) ∈ W := hstr.mem_toOpenPartialHomeomorph_source
    have hx_memW : x t ∈ W := hteq.symm ▸ hmemW
    have hpre1 : x ⁻¹' W ∈ 𝓝[s] t :=
      (hx_cont t hts).preimage_mem_nhdsWithin (hWo.mem_nhds hx_memW)
    have hpre2 : (xProj ∘ γ) ⁻¹' W ∈ 𝓝[s] t :=
      (hx_proj t hts).preimage_mem_nhdsWithin (hWo.mem_nhds hmemW)
    refine ⟨s ∩ (x ⁻¹' W ∩ (xProj ∘ γ) ⁻¹' W),
      inter_mem self_mem_nhdsWithin (inter_mem hpre1 hpre2), ?_⟩
    rintro u ⟨hus, hu1, hu2⟩
    change x u = xProj (γ u)
    have hcu1 : criticalMap f β (x u) = γ u := hx_crit u hus
    have hcu2 : criticalMap f β (xProj (γ u)) = γ u := hcrit (γ u) (hγ_in u hus)
    have heq_F : F (x u).ofLp = F (xProj (γ u)).ofLp := by
      ext i
      have hcu1_i := congrFun (congrArg WithLp.ofLp hcu1) i
      have hcu2_i := congrFun (congrArg WithLp.ofLp hcu2) i
      simp only [F, criticalSys_def, map_add, map_sub, eval_X, eval_C, map_mul]
      simp only [criticalMap_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        jacTransposeMul_eq_eval_poly, evalPoly_def] at hcu1_i hcu2_i
      linarith
    have heq_ofLp : (x u).ofLp = (xProj (γ u)).ofLp :=
      Φ.injOn hu1 hu2 (by change F (x u).ofLp = F (xProj (γ u)).ofLp; exact heq_F)
    ext i
    exact congrFun heq_ofLp i
  have hsub_empty : (s \ S_eq) = ∅ := by
    let U₁ : Set ℝ := ⋃₀ {W : Set ℝ | IsOpen W ∧ s ∩ W ⊆ S_eq}
    let U₂ : Set ℝ := ⋃₀ {W : Set ℝ | IsOpen W ∧ s ∩ W ⊆ S_eqᶜ}
    have hU₁ : IsOpen U₁ := isOpen_sUnion fun _ hW ↦ hW.1
    have hU₂ : IsOpen U₂ := isOpen_sUnion fun _ hW ↦ hW.1
    have hsub : s ⊆ U₁ ∪ U₂ := fun t hts ↦ by
      by_cases ht : t ∈ S_eq
      · obtain ⟨V, hV, hVS⟩ := hopen_in t ⟨hts, ht⟩
        obtain ⟨W, hWo, htW, hWs⟩ := mem_nhdsWithin.mp hV
        refine Or.inl ⟨W, ⟨hWo, fun u ⟨hus, huW⟩ ↦ hVS (hWs ⟨huW, hus⟩)⟩, htW⟩
      · obtain ⟨V, hV, hVd⟩ := hclosed_in t ⟨hts, ht⟩
        obtain ⟨W, hWo, htW, hWs⟩ := mem_nhdsWithin.mp hV
        refine Or.inr ⟨W, ⟨hWo, fun u ⟨hus, huW⟩ huS ↦ ?_⟩, htW⟩
        exact Set.disjoint_left.mp hVd (hWs ⟨huW, hus⟩) ⟨hus, huS⟩
    have hne₁ : (s ∩ U₁).Nonempty := by
      obtain ⟨V, hV, hVS⟩ := hopen_in t₀ ⟨ht₀, hx₀⟩
      obtain ⟨W, hWo, htW, hWs⟩ := mem_nhdsWithin.mp hV
      exact ⟨t₀, ht₀, ⟨W, ⟨hWo, fun u ⟨hus, huW⟩ ↦ hVS (hWs ⟨huW, hus⟩)⟩, htW⟩⟩
    ext t
    simp only [Set.mem_sdiff, Set.mem_empty_iff_false, iff_false, not_and, not_not]
    intro hts
    by_contra hnt
    have hne₂ : (s ∩ U₂).Nonempty := by
      obtain ⟨V, hV, hVd⟩ := hclosed_in t ⟨hts, hnt⟩
      obtain ⟨W, hWo, htW, hWs⟩ := mem_nhdsWithin.mp hV
      refine ⟨t, hts, ⟨W, ⟨hWo, fun u ⟨hus, huW⟩ huS ↦ ?_⟩, htW⟩⟩
      exact Set.disjoint_left.mp hVd (hWs ⟨huW, hus⟩) ⟨hus, huS⟩
    obtain ⟨u, hus, ⟨W₁, ⟨_, hW₁⟩, huW₁⟩, ⟨W₂, ⟨_, hW₂⟩, huW₂⟩⟩ :=
      hs_conn U₁ U₂ hU₁ hU₂ hsub hne₁ hne₂
    exact hW₂ ⟨hus, huW₂⟩ (hW₁ ⟨hus, huW₁⟩)
  intro t hts
  by_contra hnt
  have hmem : t ∈ s \ S_eq := ⟨hts, hnt⟩
  rw [hsub_empty] at hmem
  exact hmem

/-- **Main Tubular Curve Tracing Theorem (`L1081`)**: for any `f : Fin k → MvPolynomial (Fin n) ℝ`
with `V_ℝ(f) ≠ ∅` and any `β > 0`, there exist an open neighborhood
`U' ⊆ EuclideanSpace ℝ (Fin n)` containing `V_ℝ(f)` and a smooth projection
`xProj : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` (`ContDiffOn ℝ ∞ xProj U'`)
such that:
1. For every `a ∈ U'`, `joinEuclid (xProj a) ((-Real.sqrt β) • evalSys f (xProj a))` is the
   unique minimum-distance point on `V_ℝ(embedPolyH f β)` to `joinEuclid a 0`,
   `criticalMap f β (xProj a) = a`, and `IsSimpleZero (criticalSys f β a.ofLp) (xProj a).ofLp`
   (isolated simple zero over both `ℝ` and `ℂ`, with nonzero Jacobian determinant).
2. Along any continuous or piecewise-smooth curve `γ : ℝ → EuclideanSpace ℝ (Fin n)` into `U'`,
   `t ↦ xProj (γ t)` tracks the unique continuous solution branch of `criticalMap f β (x t) = γ t`
   from `γ t₀`, preserving continuity and piecewise smoothness. -/
theorem main_tubular_tracing {n k : ℕ} (f : Fin k → MvPolynomial (Fin n) ℝ)
    (hne : (realVariety f).Nonempty) {β : ℝ} (hβ : 0 < β) :
    ∃ (U' : Set (EuclideanSpace ℝ (Fin n)))
      (xProj : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      IsOpen U' ∧ U'.Nonempty ∧ realVariety f ⊆ U' ∧ ContDiffOn ℝ ∞ xProj U' ∧
      (∀ a ∈ realVariety f, xProj a = a) ∧
      (∀ a ∈ U',
        let w_a := (-Real.sqrt β) • evalSys f (xProj a)
        (joinEuclid (xProj a) w_a).ofLp ∈ TauCeti.affineZeroLocus (embedPolyH f β) ∧
        IsMinOn (dist · (joinEuclid a 0))
          {p : EuclideanSpace ℝ (Fin n ⊕ Fin k) |
            p.ofLp ∈ TauCeti.affineZeroLocus (embedPolyH f β)}
          (joinEuclid (xProj a) w_a) ∧
        (∀ p' : EuclideanSpace ℝ (Fin n ⊕ Fin k),
          p'.ofLp ∈ TauCeti.affineZeroLocus (embedPolyH f β) →
          IsMinOn (dist · (joinEuclid a 0))
            {p : EuclideanSpace ℝ (Fin n ⊕ Fin k) |
              p.ofLp ∈ TauCeti.affineZeroLocus (embedPolyH f β)} p' →
          p' = joinEuclid (xProj a) w_a) ∧
        criticalMap f β (xProj a) = a ∧
        IsSimpleZero (criticalSys f β a.ofLp) (xProj a).ofLp) ∧
      (∀ (γ : ℝ → EuclideanSpace ℝ (Fin n)) (s : Set ℝ),
        (∀ t ∈ s, γ t ∈ U') →
        (ContinuousOn γ s → ContinuousOn (xProj ∘ γ) s ∧
          ∀ t ∈ s, criticalMap f β (xProj (γ t)) = γ t) ∧
        (∀ (r : ℕ∞) (s' : Set ℝ), s' ⊆ s →
          ContDiffOn ℝ r γ s' → ContDiffOn ℝ r (xProj ∘ γ) s') ∧
        (∀ (x : ℝ → EuclideanSpace ℝ (Fin n)) (t₀ : ℝ),
          IsPreconnected s → t₀ ∈ s → ContinuousOn γ s → ContinuousOn x s →
          x t₀ = xProj (γ t₀) → (∀ t ∈ s, criticalMap f β (x t) = γ t) →
          ∀ t ∈ s, x t = xProj (γ t))) := by
  obtain ⟨U, proj, δ, hUo, hsub, _, _, hprojcd, _, _, hprops⟩ := cor_regular3 f hβ
  let U' : Set (EuclideanSpace ℝ (Fin n)) := {a | joinEuclid a 0 ∈ U}
  let xProj : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun a ↦ projLeftCLM (proj (joinEuclid a 0))
  have hU'_open : IsOpen U' := by
    have hpre : U' = joinEuclidZeroCLM ⁻¹' U := by
      ext a; simp [U', joinEuclid_zero_eq]
    rw [hpre]
    exact hUo.preimage joinEuclidZeroCLM.continuous
  have hvar_sub : realVariety f ⊆ U' := fun a ha ↦ by
    apply hsub
    change (joinEuclid a 0).ofLp ∈ TauCeti.affineZeroLocus (embedPolyH f β)
    rw [TauCeti.mem_affineZeroLocus]
    intro j
    change MvPolynomial.eval (Sum.elim a.ofLp 0) (embedPolyH f β j) = 0
    rw [eval_embedPolyH]
    simpa [evalPoly_def] using (mem_realVariety_iff f a).mp ha j
  have hU'_ne : U'.Nonempty := let ⟨a, ha⟩ := hne; ⟨a, hvar_sub ha⟩
  have hxProj_cd : ContDiffOn ℝ ∞ xProj U' := by
    have heq : xProj = fun a ↦ projLeftCLM (proj (joinEuclidZeroCLM a)) := by
      funext a; simp [xProj, joinEuclid_zero_eq]
    rw [heq]
    have h1 := hprojcd.comp joinEuclidZeroCLM.contDiff.contDiffOn
      (fun a (ha : a ∈ U') ↦ (joinEuclid_zero_eq a ▸ ha : joinEuclidZeroCLM a ∈ U))
    exact projLeftCLM.contDiff.contDiffOn.comp h1 (Set.mapsTo_univ _ _)
  have ha_props : ∀ a ∈ U',
      let w_a := (-Real.sqrt β) • evalSys f (xProj a)
      (joinEuclid (xProj a) w_a).ofLp ∈ TauCeti.affineZeroLocus (embedPolyH f β) ∧
      IsMinOn (dist · (joinEuclid a 0))
        {p : EuclideanSpace ℝ (Fin n ⊕ Fin k) |
          p.ofLp ∈ TauCeti.affineZeroLocus (embedPolyH f β)}
        (joinEuclid (xProj a) w_a) ∧
      (∀ p' : EuclideanSpace ℝ (Fin n ⊕ Fin k),
        p'.ofLp ∈ TauCeti.affineZeroLocus (embedPolyH f β) →
        IsMinOn (dist · (joinEuclid a 0))
          {p : EuclideanSpace ℝ (Fin n ⊕ Fin k) |
            p.ofLp ∈ TauCeti.affineZeroLocus (embedPolyH f β)} p' →
        p' = joinEuclid (xProj a) w_a) ∧
      criticalMap f β (xProj a) = a ∧
      IsSimpleZero (criticalSys f β a.ofLp) (xProj a).ofLp := by
    intro a haU'
    obtain ⟨hm, hmd, _, hund, _, _, _, hkkt, hsimp⟩ := hprops (joinEuclid a 0) haU'
    obtain ⟨lam_a, hlam_a, _⟩ := hkkt
    let w_a : EuclideanSpace ℝ (Fin k) :=
      WithLp.toLp 2 fun j ↦ (proj (joinEuclid a 0)) (Sum.inr j)
    have hproj_join : proj (joinEuclid a 0) = joinEuclid (xProj a) w_a := by
      ext (i | j)
      · rfl
      · rfl
    rw [hproj_join] at hlam_a
    obtain ⟨hw_eq, _, hcrit_eq⟩ :=
      (lagrangianSys_embedPolyH_iff f hβ a (xProj a) w_a lam_a).mp hlam_a
    have hjoin_eq :
        joinEuclid (xProj a) ((-Real.sqrt β) • evalSys f (xProj a)) = proj (joinEuclid a 0) := by
      rw [← hw_eq, ← hproj_join]
    have hsimp_z := hsimp lam_a (by rwa [hproj_join])
    rw [hproj_join] at hsimp_z
    have hsimp_crit :=
      isSimpleZero_criticalSys_of_lagrangianSys f hβ a (xProj a) w_a lam_a hsimp_z
    refine ⟨?_, ?_, ?_, hcrit_eq, hsimp_crit⟩
    · rwa [hjoin_eq]
    · rwa [hjoin_eq]
    · intro p' hp' hmin'
      rw [hjoin_eq]
      exact hund p' hp' hmin'
  have hvar_fix : ∀ a ∈ realVariety f, xProj a = a := fun a ha ↦ by
    obtain ⟨_, _, hund, _, _⟩ := ha_props a (hvar_sub ha)
    have ha0_mem : (joinEuclid a (0 : EuclideanSpace ℝ (Fin k))).ofLp ∈
        TauCeti.affineZeroLocus (embedPolyH f β) := by
      rw [TauCeti.mem_affineZeroLocus]
      intro j
      change MvPolynomial.eval (Sum.elim a.ofLp 0) (embedPolyH f β j) = 0
      rw [eval_embedPolyH]
      simpa [evalPoly_def] using (mem_realVariety_iff f a).mp ha j
    have ha0_min : IsMinOn (dist · (joinEuclid a 0))
        {p : EuclideanSpace ℝ (Fin n ⊕ Fin k) |
          p.ofLp ∈ TauCeti.affineZeroLocus (embedPolyH f β)}
        (joinEuclid a 0) := fun p' _ ↦ by
      change dist (joinEuclid a 0) (joinEuclid a 0) ≤ dist p' (joinEuclid a 0)
      rw [dist_self]
      exact dist_nonneg
    have heq := hund (joinEuclid a 0) ha0_mem ha0_min
    have hleft := congrArg projLeftCLM heq
    simpa [projLeftCLM, joinEuclid_inl] using hleft.symm
  refine ⟨U', xProj, hU'_open, hU'_ne, hvar_sub, hxProj_cd, hvar_fix, ha_props, ?_⟩
  intro γ s hγU
  refine ⟨?_, ?_, ?_⟩
  · intro hγc
    refine ⟨hxProj_cd.continuousOn.comp hγc hγU, fun t ht ↦ (ha_props (γ t) (hγU t ht)).2.2.2.1⟩
  · intro r s' hs' hγs'
    exact (hxProj_cd.of_le (WithTop.coe_le_coe.mpr le_top)).comp hγs' fun t ht ↦ hγU t (hs' ht)
  · intro x t₀ hs_conn ht₀ hγc hxc hx₀ hx_crit t hts
    exact curve_tracking_unique_of_simple_zeros f β
      (fun a ha ↦ (ha_props a ha).2.2.2.1) (fun a ha ↦ (ha_props a ha).2.2.2.2)
      hs_conn ht₀ hγU hxc (hxProj_cd.continuousOn.comp hγc hγU) hx₀ hx_crit t hts

end SlackTubularAndCurveTracing

end Papers.arxiv_2101_12453
