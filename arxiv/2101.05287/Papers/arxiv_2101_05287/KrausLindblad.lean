module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zixuan Hu, Kade Head-Marsden, David A.
   Mazziotti, Prineha Narang, Sabre Kais, "A general quantum algorithm for open quantum dynamics
   demonstrated with the Fenna-Matthews-Olson complex", arXiv:2101.05287,
   https://arxiv.org/abs/2101.05287, DOI: https://doi.org/10.22331/q-2022-05-30-726. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Operator.Basic
public import Papers.arxiv_2101_05287.SzNagyDilation
import CslibFrontier.Foundations.Quantum.DensityMatrix.Isometry
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Iterative Kraus Channels and Lindblad–Euler Correspondence

Formalizes the generalized open-quantum-dynamics framework of `arXiv:2101.05287` (Main Text
Eqs. 1, 3–8, and 10, `main.tex:81-136, 154-160, 213`; Methods, `main.tex:223-230`; SI Eqs. S1–S4,
`main.tex:261-281`):

* Trace-preserving Kraus maps `ℰ(ρ) = ∑_k M_k ρ M_kᴴ`: density-matrix preservation, contractivity
  of each Kraus operator, pure-state mixture expansion (Eqs. S1–S2, S4), and `s`-step word
  unfolding `ℰ^[s](ρ) = ∑_{w : Fin s → κ} M_w ρ M_wᴴ` with `|κ|^s` terms (Eqs. 1 & 8).
* Term-reduction identities from Methods (`main.tex:223-226`): zero-term elimination, exact
  collapse of proportional Kraus classes, and operator-norm truncation error bounds.
* Lindblad dissipator `𝒟(ρ)` (Eq. 3), full coherent-dissipative generator `ℒ_H(ρ)` (Eq. 10),
  and continuous-time semigroup `exp(t ℒ_H)(ρ₀)` solving `dρ/dt = ℒ_H(ρ)` with trace conservation.
* First-order approximate Euler–Kraus map (Eqs. 4–6): exact `O(δt²)` expansions for both the
  state update (Eq. 5) and Kraus completeness defect (Eq. 6).
* Exact trace-preserving Kraus map with `M_0 = √(I - ∑_{k>0} M_kᴴ M_k)` (Eq. 7) and coherent
  unitary factor `U(δt) = exp(-i H δt)` (`main.tex:160`): exact CPTP preservation, explicit
  `O(δt²)` matrix square-root and local Euler truncation bounds, and global `S → ∞` convergence
  `(ℰ_{t/S})^[S](ρ₀) → exp(t ℒ_H)(ρ₀)` for every finite-dimensional Lindblad master equation.
-/

public section

namespace Papers.arxiv_2101_05287

open Matrix Finset Filter Topology Cslib.Quantum
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder

section KrausBasic

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Operator-sum (Kraus) quantum map `ℰ(ρ) = ∑_k M_k ρ M_kᴴ` (Eqs. 1 & S2). -/
def krausMap (M : κ → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ k : κ, M k * ρ * (M k)ᴴ

/-- Operator-sum expansion of `krausMap`. -/
theorem krausMap_eq_sum (M : κ → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    krausMap M ρ = ∑ k : κ, M k * ρ * (M k)ᴴ := by rw [krausMap]

/-- The Kraus map as a `ℂ`-linear superoperator. -/
def krausLinearMap (M : κ → Matrix ι ι ℂ) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun := krausMap M
  map_add' ρ σ := by
    simp only [krausMap, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c ρ := by
    simp only [krausMap, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, RingHom.id_apply]

/-- The Kraus map as a continuous linear superoperator. -/
noncomputable def krausCLM (M : κ → Matrix ι ι ℂ) : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ :=
  LinearMap.toContinuousLinearMap (krausLinearMap M)

/-- Evaluation of `krausCLM` matches `krausMap`. -/
@[simp]
theorem krausCLM_apply (M : κ → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    krausCLM M ρ = krausMap M ρ := by
  rw [krausCLM, LinearMap.coe_toContinuousLinearMap']
  rfl

/-- Every Kraus map preserves positive semidefiniteness. -/
theorem krausMap_posSemidef (M : κ → Matrix ι ι ℂ) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    (krausMap M ρ).PosSemidef := by
  classical
  rw [krausMap]
  refine Finset.sum_induction (fun k => M k * ρ * (M k)ᴴ) Matrix.PosSemidef
    (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero fun k _ => ?_
  exact hρ.mul_mul_conjTranspose_same (M k)

/-- Iterated Kraus evolution `ρ(s) = ℰ^[s](ρ(0))` (Eq. 1, `main.tex:81-84`). -/
def iterKraus (M : κ → Matrix ι ι ℂ) (s : ℕ) (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (krausMap M)^[s] ρ

/-- Zero iterations leave the density matrix unchanged. -/
@[simp]
theorem iterKraus_zero (M : κ → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    iterKraus M 0 ρ = ρ := by
  simp [iterKraus]

/-- Successor step of iterative Kraus evolution (Eq. 1, `main.tex:82`). -/
theorem iterKraus_succ (M : κ → Matrix ι ι ℂ) (s : ℕ) (ρ : Matrix ι ι ℂ) :
    iterKraus M (s + 1) ρ = krausMap M (iterKraus M s ρ) :=
  Function.iterate_succ_apply' (krausMap M) s ρ

/-- First time step unfolding: `ρ(1) = ∑_k M_k ρ(0) M_kᴴ` (Eq. 8, `main.tex:129`). -/
theorem iterKraus_one (M : κ → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    iterKraus M 1 ρ = ∑ k : κ, M k * ρ * (M k)ᴴ := by
  simp [iterKraus, krausMap]

/-- Second time step unfolding: `ρ(2) = ∑_j ∑_k (M_j M_k) ρ(0) (M_j M_k)ᴴ`
(Eq. 8, `main.tex:131`). -/
theorem iterKraus_two (M : κ → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    iterKraus M 2 ρ = ∑ j : κ, ∑ k : κ, (M j * M k) * ρ * (M j * M k)ᴴ := by
  rw [iterKraus_succ, iterKraus_one, krausMap]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Third time step unfolding: `ρ(3) = ∑_i ∑_j ∑_k (M_i M_j M_k) ρ(0) (M_i M_j M_k)ᴴ`
(Eq. 8, `main.tex:133`). -/
theorem iterKraus_three (M : κ → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    iterKraus M 3 ρ =
      ∑ i : κ, ∑ j : κ, ∑ k : κ, (M i * M j * M k) * ρ * (M i * M j * M k)ᴴ := by
  rw [iterKraus_succ, iterKraus_two, krausMap]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Methods term reduction (1): zero Kraus operators contribute nothing and may be omitted
(`main.tex:225`). -/
theorem krausMap_filter_nonzero (M : κ → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ)
    [DecidablePred fun k : κ => M k ≠ 0] :
    krausMap M ρ = ∑ k ∈ Finset.univ.filter (fun k => M k ≠ 0), M k * ρ * (M k)ᴴ := by
  rw [krausMap, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : M k = 0 <;> simp [hk]

omit [Fintype κ] in
/-- Methods term reduction (2): a class `S` of Kraus operators proportional to a common matrix `B`
(`M k = c k • B`) collapses exactly into a single rescaled Kraus operator
`√(∑_{k ∈ S} ‖c k‖²) • B` (`main.tex:225`). -/
theorem krausMap_proportional_collapse (M : κ → Matrix ι ι ℂ) (S : Finset κ) (c : κ → ℂ)
    (B ρ : Matrix ι ι ℂ) (hprop : ∀ k ∈ S, M k = c k • B) :
    ∑ k ∈ S, M k * ρ * (M k)ᴴ =
      (((Real.sqrt (∑ k ∈ S, ‖c k‖ ^ 2) : ℝ) : ℂ) • B) * ρ *
        ((((Real.sqrt (∑ k ∈ S, ‖c k‖ ^ 2) : ℝ) : ℂ) • B))ᴴ := by
  have hnonneg : 0 ≤ ∑ k ∈ S, ‖c k‖ ^ 2 := Finset.sum_nonneg fun k _ => by positivity
  have hL : ∑ k ∈ S, M k * ρ * (M k)ᴴ =
      (((∑ k ∈ S, ‖c k‖ ^ 2 : ℝ) : ℂ)) • (B * ρ * Bᴴ) := by
    calc
      ∑ k ∈ S, M k * ρ * (M k)ᴴ
          = ∑ k ∈ S, (c k * star (c k)) • (B * ρ * Bᴴ) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            rw [hprop k hk, Matrix.conjTranspose_smul]
            simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]
      _ = (∑ k ∈ S, c k * star (c k)) • (B * ρ * Bᴴ) := (Finset.sum_smul).symm
      _ = (((∑ k ∈ S, ‖c k‖ ^ 2 : ℝ) : ℂ)) • (B * ρ * Bᴴ) := by
            congr 1
            rw [Complex.ofReal_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  rw [hL, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
    Real.mul_self_sqrt hnonneg]

end KrausBasic

section KrausTracePreserving

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Trace-preserving completeness condition `∑_k M_kᴴ M_k = I` for a Kraus family. -/
def IsTracePreservingKraus (M : κ → Matrix ι ι ℂ) : Prop :=
  ∑ k : κ, (M k)ᴴ * M k = 1

/-- Completeness characterization of `IsTracePreservingKraus`. -/
theorem isTracePreservingKraus_iff (M : κ → Matrix ι ι ℂ) :
    IsTracePreservingKraus M ↔ ∑ k : κ, (M k)ᴴ * M k = 1 := by rw [IsTracePreservingKraus]

/-- A trace-preserving Kraus map preserves the matrix trace. -/
theorem krausMap_trace {M : κ → Matrix ι ι ℂ} (hM : IsTracePreservingKraus M)
    (ρ : Matrix ι ι ℂ) : (krausMap M ρ).trace = ρ.trace := by
  rw [krausMap, Matrix.trace_sum]
  have hcyc : ∀ k : κ, (M k * ρ * (M k)ᴴ).trace = ((M k)ᴴ * M k * ρ).trace := fun k => by
    rw [Matrix.trace_mul_cycle (M k) ρ (M k)ᴴ]
  simp_rw [hcyc]
  rw [← Matrix.trace_sum, ← Matrix.sum_mul, hM, Matrix.one_mul]

/-- A trace-preserving Kraus map preserves density matrices (`Cslib.Quantum.IsDensityMatrix`). -/
theorem krausMap_isDensityMatrix {M : κ → Matrix ι ι ℂ} (hM : IsTracePreservingKraus M)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) : IsDensityMatrix (krausMap M ρ) :=
  ⟨krausMap_posSemidef M hρ.posSemidef, by rw [krausMap_trace hM, hρ.trace_eq_one]⟩

/-- Every Kraus operator in a trace-preserving family is automatically a contraction, so its
Sz.-Nagy unitary dilation exists. -/
theorem isContraction_of_isTracePreservingKraus {M : κ → Matrix ι ι ℂ}
    (hM : IsTracePreservingKraus M) (k : κ) : IsContraction (M k) := by
  classical
  rw [isContraction_iff_conjTranspose_mul_le_one, Matrix.le_iff, ← hM]
  have hdiff : (∑ j : κ, (M j)ᴴ * M j) - (M k)ᴴ * M k =
      ∑ j ∈ Finset.univ.erase k, (M j)ᴴ * M j := by
    rw [← Finset.add_sum_erase Finset.univ (fun j => (M j)ᴴ * M j) (Finset.mem_univ k),
      add_sub_cancel_left]
  rw [hdiff]
  refine Finset.sum_induction (fun j => (M j)ᴴ * M j) Matrix.PosSemidef
    (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero fun j _ => ?_
  exact Matrix.posSemidef_conjTranspose_mul_self (M j)

/-- Pure-state mixture expansion of a Kraus channel (Eqs. S1–S2, `main.tex:261-269`). -/
theorem krausMap_pureMixture {α : Type*} [Fintype α] (M : κ → Matrix ι ι ℂ) (p : α → ℝ)
    (v : α → EuclideanSpace ℂ ι) :
    krausMap M (∑ i : α, (p i : ℂ) • pureState (v i)) =
      ∑ i : α, ∑ k : κ, (p i : ℂ) • pureState ((M k).toEuclideanLin (v i)) := by
  rw [krausMap]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  congr 1
  simpa only [densityConj_apply] using densityConj_pureState (M k) (v i)

/-- Diagonal population formula for a Kraus channel acting on a pure-state mixture
(Eq. S4, `main.tex:278-281`). -/
theorem krausMap_diag_pureMixture {α : Type*} [Fintype α] (M : κ → Matrix ι ι ℂ) (p : α → ℝ)
    (v : α → EuclideanSpace ℂ ι) (j : ι) :
    (krausMap M (∑ i : α, (p i : ℂ) • pureState (v i)) j j).re =
      ∑ i : α, ∑ k : κ, p i * ‖((M k).toEuclideanLin (v i)).ofLp j‖ ^ 2 := by
  rw [krausMap_pureMixture]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.re_sum,
    pureState_apply, Complex.star_def, Complex.mul_conj']
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Iterative Kraus evolution preserves density matrices for every step count `s`. -/
theorem iterKraus_isDensityMatrix {M : κ → Matrix ι ι ℂ} (hM : IsTracePreservingKraus M)
    (s : ℕ) {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (iterKraus M s ρ) := by
  induction s with
  | zero => exact hρ
  | succ s ih =>
    rw [iterKraus_succ]
    exact krausMap_isDensityMatrix hM ih

/-- Ordered Kraus word product `M_{w(s-1)} ⋯ M_{w(0)}` indexed by a word `w : Fin s → κ`. -/
def krausWordProd (M : κ → Matrix ι ι ℂ) {s : ℕ} (w : Fin s → κ) : Matrix ι ι ℂ :=
  seqProd (fun j => M (w j))

omit [Fintype κ] in
/-- Helper: `krausWordProd` on a snoc word left-multiplies by the appended Kraus operator. -/
private lemma krausWordProd_snoc (M : κ → Matrix ι ι ℂ) {s : ℕ} (w : Fin s → κ) (k : κ) :
    krausWordProd M (Fin.snoc (α := fun _ => κ) w k) = M k * krausWordProd M w := by
  have hfun : (fun j : Fin (s + 1) => M (Fin.snoc (α := fun _ => κ) w k j)) =
      Fin.snoc (α := fun _ => Matrix ι ι ℂ) (fun j : Fin s => M (w j)) (M k) := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp
    · simp
  rw [krausWordProd, hfun, seqProd_snoc, krausWordProd]

/-- Unfolding `s` iterations of a Kraus channel into the `|κ|^s`-term word sum
(Eq. 8, `main.tex:126-136`). -/
theorem iterKraus_eq_sum_words (M : κ → Matrix ι ι ℂ) (s : ℕ) (ρ : Matrix ι ι ℂ) :
    iterKraus M s ρ = ∑ w : Fin s → κ, krausWordProd M w * ρ * (krausWordProd M w)ᴴ := by
  induction s with
  | zero =>
    rw [iterKraus_zero, Fintype.sum_unique]
    rw [krausWordProd, seqProd_zero, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  | succ s ih =>
    rw [iterKraus_succ, ih, krausMap]
    let e : (κ × (Fin s → κ)) ≃ (Fin (s + 1) → κ) :=
      { toFun := fun p => Fin.snoc (α := fun _ => κ) p.2 p.1
        invFun := fun w => (w (Fin.last s), Fin.init w)
        left_inv := fun ⟨k, w⟩ => by
          ext
          · simp
          · simp
        right_inv := fun w => Fin.snoc_init_self w }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    change M k * (krausWordProd M w * ρ * (krausWordProd M w)ᴴ) * (M k)ᴴ =
      krausWordProd M (Fin.snoc (α := fun _ => κ) w k) * ρ *
        (krausWordProd M (Fin.snoc (α := fun _ => κ) w k))ᴴ
    rw [krausWordProd_snoc, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]

/-- The `s`-step word products of a trace-preserving Kraus family are again trace-preserving. -/
theorem isTracePreservingKraus_words {M : κ → Matrix ι ι ℂ} (hM : IsTracePreservingKraus M)
    (s : ℕ) : IsTracePreservingKraus (krausWordProd M (s := s)) := by
  induction s with
  | zero =>
    rw [IsTracePreservingKraus, Fintype.sum_unique, krausWordProd, seqProd_zero,
      Matrix.conjTranspose_one, Matrix.one_mul]
  | succ s ih =>
    rw [IsTracePreservingKraus]
    let e : (κ × (Fin s → κ)) ≃ (Fin (s + 1) → κ) :=
      { toFun := fun p => Fin.snoc (α := fun _ => κ) p.2 p.1
        invFun := fun w => (w (Fin.last s), Fin.init w)
        left_inv := fun ⟨k, w⟩ => by ext <;> simp
        right_inv := fun w => Fin.snoc_init_self w }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
    have hrewrite : ∀ (w : Fin s → κ) (k : κ),
        (krausWordProd M (e (k, w)))ᴴ * krausWordProd M (e (k, w)) =
          (krausWordProd M w)ᴴ * ((M k)ᴴ * M k) * krausWordProd M w := by
      intro w k
      change (krausWordProd M (Fin.snoc (α := fun _ => κ) w k))ᴴ *
          krausWordProd M (Fin.snoc (α := fun _ => κ) w k) = _
      rw [krausWordProd_snoc, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    simp_rw [hrewrite]
    calc
      ∑ w : Fin s → κ, ∑ k : κ, (krausWordProd M w)ᴴ * ((M k)ᴴ * M k) * krausWordProd M w
          = ∑ w : Fin s → κ,
              (krausWordProd M w)ᴴ * (∑ k : κ, (M k)ᴴ * M k) * krausWordProd M w := by
            refine Finset.sum_congr rfl fun w _ => ?_
            simp only [Matrix.mul_sum, Matrix.sum_mul]
      _ = ∑ w : Fin s → κ, (krausWordProd M w)ᴴ * krausWordProd M w := by
            rw [hM]; simp only [Matrix.mul_one]
      _ = 1 := ih

/-- Methods term reduction (3): dropping all Kraus operators with operator norm `≤ ε` introduces
an operator-norm error of at most `(#dropped) * ε² * ‖ρ‖` (`main.tex:225`). -/
theorem krausMap_norm_truncation_bound [DecidableEq κ] (M : κ → Matrix ι ι ℂ)
    (ρ : Matrix ι ι ℂ) {ε : ℝ} (hε : 0 ≤ ε) (S : Finset κ) (hS : ∀ k ∈ S, ‖M k‖ ≤ ε) :
    ‖krausMap M ρ - ∑ k ∈ Sᶜ, M k * ρ * (M k)ᴴ‖ ≤ (S.card : ℝ) * ε ^ 2 * ‖ρ‖ := by
  have hdiff : krausMap M ρ - ∑ k ∈ Sᶜ, M k * ρ * (M k)ᴴ = ∑ k ∈ S, M k * ρ * (M k)ᴴ := by
    rw [krausMap, ← Finset.sum_add_sum_compl S (fun k => M k * ρ * (M k)ᴴ), add_sub_cancel_right]
  rw [hdiff]
  calc
    ‖∑ k ∈ S, M k * ρ * (M k)ᴴ‖ ≤ ∑ k ∈ S, ‖M k * ρ * (M k)ᴴ‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ S, ε ^ 2 * ‖ρ‖ := by
      refine Finset.sum_le_sum fun k hk => ?_
      calc
        ‖M k * ρ * (M k)ᴴ‖ ≤ ‖M k * ρ‖ * ‖(M k)ᴴ‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖M k‖ * ‖ρ‖) * ‖M k‖ := by
          rw [Matrix.l2_opNorm_conjTranspose]
          exact mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
        _ = ‖M k‖ ^ 2 * ‖ρ‖ := by ring
        _ ≤ ε ^ 2 * ‖ρ‖ := by
          have hle : ‖M k‖ ^ 2 ≤ ε ^ 2 := by nlinarith [hS k hk, norm_nonneg (M k)]
          exact mul_le_mul_of_nonneg_right hle (norm_nonneg ρ)
    _ = (S.card : ℝ) * ε ^ 2 * ‖ρ‖ := by
      rw [Finset.sum_const, nsmul_eq_mul]; ring

end KrausTracePreserving

section LindbladMasterEquation

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Matrix anticommutator `{A, B} = A B + B A` (Eq. 3, `main.tex:92`). -/
def anticommutator (A B : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  A * B + B * A

/-- Expansion of the matrix anticommutator `{A, B} = A B + B A`. -/
theorem anticommutator_eq_add (A B : Matrix ι ι ℂ) :
    anticommutator A B = A * B + B * A := by rw [anticommutator]

/-- Matrix commutator `[A, B] = A B - B A` (Eq. 10, `main.tex:155`). -/
def commutator (A B : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  A * B - B * A

/-- Dissipative Lindblad superoperator
`𝒟(ρ) = ∑_k γ_k (L_k ρ L_kᴴ - (1/2) {L_kᴴ L_k, ρ})` (Eq. 3, `main.tex:92`). -/
noncomputable def lindbladDissipator (γ : κ → ℝ) (L : κ → Matrix ι ι ℂ)
    (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ k : κ, (γ k : ℂ) •
    (L k * ρ * (L k)ᴴ - (1 / 2 : ℂ) • anticommutator ((L k)ᴴ * L k) ρ)

/-- Sum expansion of the Lindblad dissipator. -/
theorem lindbladDissipator_eq_sum (γ : κ → ℝ) (L : κ → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    lindbladDissipator γ L ρ = ∑ k : κ, (γ k : ℂ) •
      (L k * ρ * (L k)ᴴ - (1 / 2 : ℂ) • anticommutator ((L k)ᴴ * L k) ρ) := by
  rw [lindbladDissipator]

/-- Full GKLS Lindblad generator `ℒ_H(ρ) = -i [H, ρ] + 𝒟(ρ)` (Eq. 10, `main.tex:155`). -/
noncomputable def lindbladGenerator (H : Matrix ι ι ℂ) (γ : κ → ℝ)
    (L : κ → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (-Complex.I) • commutator H ρ + lindbladDissipator γ L ρ

/-- The Lindblad generator as a `ℂ`-linear superoperator. -/
noncomputable def lindbladLinearMap (H : Matrix ι ι ℂ) (γ : κ → ℝ) (L : κ → Matrix ι ι ℂ) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun := lindbladGenerator H γ L
  map_add' ρ σ := by
    have hcomm : commutator H (ρ + σ) = commutator H ρ + commutator H σ := by
      simp only [commutator, Matrix.mul_add, Matrix.add_mul]
      abel
    have hdiss : lindbladDissipator γ L (ρ + σ) =
        lindbladDissipator γ L ρ + lindbladDissipator γ L σ := by
      simp only [lindbladDissipator, anticommutator, Matrix.mul_add, Matrix.add_mul]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← smul_add]
      congr 1
      simp only [smul_add]
      abel
    rw [lindbladGenerator, hcomm, hdiss, smul_add, lindbladGenerator, lindbladGenerator]
    abel
  map_smul' c ρ := by
    simp only [lindbladGenerator, commutator, lindbladDissipator, anticommutator,
      Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub, smul_comm c, Finset.smul_sum,
      RingHom.id_apply]

/-- The Lindblad generator as a continuous linear superoperator. -/
noncomputable def lindbladCLM (H : Matrix ι ι ℂ) (γ : κ → ℝ) (L : κ → Matrix ι ι ℂ) :
    Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ :=
  LinearMap.toContinuousLinearMap (lindbladLinearMap H γ L)

/-- Evaluation of `lindbladCLM` matches `lindbladGenerator`. -/
@[simp]
theorem lindbladCLM_apply (H : Matrix ι ι ℂ) (γ : κ → ℝ) (L : κ → Matrix ι ι ℂ)
    (ρ : Matrix ι ι ℂ) : lindbladCLM H γ L ρ = lindbladGenerator H γ L ρ := by
  rw [lindbladCLM, LinearMap.coe_toContinuousLinearMap']
  rfl

/-- The Lindblad dissipator is traceless: `Tr(𝒟(ρ)) = 0`. -/
theorem trace_lindbladDissipator_eq_zero (γ : κ → ℝ) (L : κ → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    (lindbladDissipator γ L ρ).trace = 0 := by
  rw [lindbladDissipator, Matrix.trace_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, anticommutator, Matrix.trace_add,
    Matrix.trace_mul_cycle (L k) ρ (L k)ᴴ, Matrix.trace_mul_comm ρ ((L k)ᴴ * L k)]
  simp only [smul_eq_mul]
  ring

/-- The full Lindblad generator is traceless: `Tr(ℒ_H(ρ)) = 0`. -/
theorem trace_lindbladGenerator_eq_zero (H : Matrix ι ι ℂ) (γ : κ → ℝ)
    (L : κ → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    (lindbladGenerator H γ L ρ).trace = 0 := by
  rw [lindbladGenerator, Matrix.trace_add, Matrix.trace_smul, commutator, Matrix.trace_sub,
    Matrix.trace_mul_comm H ρ, sub_self, smul_zero, zero_add,
    trace_lindbladDissipator_eq_zero]

/-- For Hermitian `H` and `ρ`, the Lindblad generator preserves Hermiticity. -/
theorem isHermitian_lindbladGenerator {H ρ : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (hρ : ρ.IsHermitian) (γ : κ → ℝ) (L : κ → Matrix ι ι ℂ) :
    (lindbladGenerator H γ L ρ).IsHermitian := by
  rw [Matrix.IsHermitian, lindbladGenerator, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, commutator, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, hH.eq, hρ.eq]
  have hcoh : star (-Complex.I) • (ρ * H - H * ρ) = (-Complex.I) • (H * ρ - ρ * H) := by
    simp only [star_neg, Complex.star_def, Complex.conj_I, neg_neg]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  rw [hcoh]
  congr 1
  rw [lindbladDissipator, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hρ.eq,
    Matrix.mul_assoc, Matrix.conjTranspose_smul]
  have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
  rw [hhalf]
  congr 2
  simp only [anticommutator, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hρ.eq, add_comm]

end LindbladMasterEquation

section LindbladSemigroup

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Continuous-time Lindblad semigroup evolution `ρ(t) = exp(t ℒ_H)(ρ₀)` solving Eq. (10). -/
noncomputable def lindbladSemigroup (H : Matrix ι ι ℂ) (γ : κ → ℝ) (L : κ → Matrix ι ι ℂ)
    (t : ℝ) (ρ₀ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  NormedSpace.exp (t • lindbladCLM H γ L) ρ₀

/-- At `t = 0`, the Lindblad semigroup evaluates to the initial state `ρ₀`. -/
@[simp]
theorem lindbladSemigroup_zero (H : Matrix ι ι ℂ) (γ : κ → ℝ) (L : κ → Matrix ι ι ℂ)
    (ρ₀ : Matrix ι ι ℂ) : lindbladSemigroup H γ L 0 ρ₀ = ρ₀ := by
  simp [lindbladSemigroup]

/-- Entrywise differentiability of the Lindblad semigroup `d(ρ(t)_{ij})/dt = (ℒ_H(ρ(t)))_{ij}`
(Eqs. 3 & 10). -/
theorem hasDerivAt_lindbladSemigroup_apply (H : Matrix ι ι ℂ) (γ : κ → ℝ)
    (L : κ → Matrix ι ι ℂ) (ρ₀ : Matrix ι ι ℂ) (t : ℝ) (i j : ι) :
    HasDerivAt (fun u : ℝ => lindbladSemigroup H γ L u ρ₀ i j)
      (lindbladGenerator H γ L (lindbladSemigroup H γ L t ρ₀) i j) t := by
  have hexp := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (lindbladCLM H γ L) t
  let entryLin : (Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun T => T ρ₀ i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let entryCLM : (Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) →L[ℝ] ℂ :=
    (LinearMap.toContinuousLinearMap entryLin).restrictScalars ℝ
  have h := (entryCLM.hasFDerivAt (x := NormedSpace.exp (t • lindbladCLM H γ L))).comp_hasDerivAt t
    hexp
  have hfun : (fun u : ℝ => entryCLM (NormedSpace.exp (u • lindbladCLM H γ L))) =
      fun u : ℝ => lindbladSemigroup H γ L u ρ₀ i j := by
    funext u
    rfl
  have hval : entryCLM (lindbladCLM H γ L * NormedSpace.exp (t • lindbladCLM H γ L)) =
      lindbladGenerator H γ L (lindbladSemigroup H γ L t ρ₀) i j := by
    change (lindbladCLM H γ L * NormedSpace.exp (t • lindbladCLM H γ L)) ρ₀ i j = _
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, lindbladCLM_apply]
    rfl
  rw [← hfun, ← hval]
  exact h

/-- The semigroup `ρ(t) = exp(t ℒ_H)(ρ₀)` is an exact differentiable solution to the Lindblad
master equation `dρ/dt = ℒ_H(ρ(t))` (Eqs. 3 & 10). -/
theorem hasDerivAt_lindbladSemigroup (H : Matrix ι ι ℂ) (γ : κ → ℝ) (L : κ → Matrix ι ι ℂ)
    (ρ₀ : Matrix ι ι ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => lindbladSemigroup H γ L u ρ₀)
      (lindbladGenerator H γ L (lindbladSemigroup H γ L t ρ₀)) t := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hpi : Tendsto (fun u => fun i j => slope (fun s => lindbladSemigroup H γ L s ρ₀ i j) t u)
      (𝓝[≠] t) (𝓝 fun i j => lindbladGenerator H γ L (lindbladSemigroup H γ L t ρ₀) i j) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
      hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_lindbladSemigroup_apply H γ L ρ₀ t i j)
  have hcont : Continuous (Matrix.of : (ι → ι → ℂ) → Matrix ι ι ℂ) :=
    continuous_matrix fun i j => continuous_apply_apply i j
  exact (hcont.tendsto _).comp hpi

/-- The continuous-time Lindblad evolution preserves the matrix trace for all `t ∈ ℝ`. -/
theorem trace_lindbladSemigroup (H : Matrix ι ι ℂ) (γ : κ → ℝ) (L : κ → Matrix ι ι ℂ)
    (ρ₀ : Matrix ι ι ℂ) (t : ℝ) :
    (lindbladSemigroup H γ L t ρ₀).trace = ρ₀.trace := by
  have hderiv : ∀ u : ℝ, HasDerivAt (fun s : ℝ => (lindbladSemigroup H γ L s ρ₀).trace) 0 u := by
    intro u
    have hsum : HasDerivAt (fun s : ℝ => ∑ i : ι, lindbladSemigroup H γ L s ρ₀ i i)
        (∑ i : ι, lindbladGenerator H γ L (lindbladSemigroup H γ L u ρ₀) i i) u :=
      HasDerivAt.fun_sum fun i _ => hasDerivAt_lindbladSemigroup_apply H γ L ρ₀ u i i
    have htr0 :
        ∑ i : ι, lindbladGenerator H γ L (lindbladSemigroup H γ L u ρ₀) i i = 0 :=
      trace_lindbladGenerator_eq_zero H γ L (lindbladSemigroup H γ L u ρ₀)
    simpa only [Matrix.trace, Matrix.diag, htr0] using hsum
  have hconst := is_const_of_deriv_eq_zero (fun u => (hderiv u).differentiableAt)
    (fun u => (hderiv u).deriv) t 0
  simpa only [lindbladSemigroup_zero] using hconst

end LindbladSemigroup

section JumpSum

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Weighted sum of jump-operator products `A = ∑_k γ_k L_kᴴ L_k`. -/
def jumpSum (γ : κ → ℝ) (L : κ → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ k : κ, (γ k : ℂ) • ((L k)ᴴ * L k)

/-- Sum expansion of `jumpSum`. -/
theorem jumpSum_eq_sum (γ : κ → ℝ) (L : κ → Matrix ι ι ℂ) :
    jumpSum γ L = ∑ k : κ, (γ k : ℂ) • ((L k)ᴴ * L k) := by rw [jumpSum]

/-- `jumpSum γ L` is positive semidefinite whenever all rates `γ_k ≥ 0`. -/
theorem jumpSum_posSemidef {γ : κ → ℝ} (hγ : ∀ k, 0 ≤ γ k) (L : κ → Matrix ι ι ℂ) :
    (jumpSum γ L).PosSemidef := by
  classical
  rw [jumpSum]
  refine Finset.sum_induction (fun k => (γ k : ℂ) • ((L k)ᴴ * L k)) Matrix.PosSemidef
    (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero fun k _ => ?_
  exact (Matrix.posSemidef_conjTranspose_mul_self (L k)).smul (Complex.zero_le_real.2 (hγ k))

/-- `jumpSum γ L` is Hermitian whenever all rates `γ_k ≥ 0`. -/
theorem jumpSum_isHermitian {γ : κ → ℝ} (hγ : ∀ k, 0 ≤ γ k) (L : κ → Matrix ι ι ℂ) :
    (jumpSum γ L).IsHermitian :=
  (jumpSum_posSemidef hγ L).isHermitian

/-- Dissipative jump Kraus operator `M_k = √(γ_k δt) L_k` (Eq. 4, `main.tex:97`). -/
noncomputable def eulerKrausJump (γ : κ → ℝ) (L : κ → Matrix ι ι ℂ) (dt : ℝ) (k : κ) :
    Matrix ι ι ℂ :=
  ((Real.sqrt (γ k * dt) : ℝ) : ℂ) • L k

omit [Fintype ι] [Fintype κ] in
/-- Scalar-multiple form of `eulerKrausJump`. -/
theorem eulerKrausJump_eq_smul (γ : κ → ℝ) (L : κ → Matrix ι ι ℂ) (dt : ℝ) (k : κ) :
    eulerKrausJump γ L dt k = ((Real.sqrt (γ k * dt) : ℝ) : ℂ) • L k := by rw [eulerKrausJump]

end JumpSum

section EulerKrausCorrespondence

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- First-order approximate no-jump Kraus operator `M_0 = I - (δt / 2) ∑_k γ_k L_kᴴ L_k`
(`main.tex:100`). -/
noncomputable def eulerKrausApproxZero (γ : κ → ℝ) (L : κ → Matrix ι ι ℂ) (dt : ℝ) :
    Matrix ι ι ℂ :=
  1 - ((dt / 2 : ℝ) : ℂ) • jumpSum γ L

/-- First-order approximate Kraus family `{M_0} ∪ {M_k}` indexed by `Option κ`
(Eqs. 4–6, `main.tex:96-119`). -/
noncomputable def eulerKrausApprox (γ : κ → ℝ) (L : κ → Matrix ι ι ℂ) (dt : ℝ) :
    Option κ → Matrix ι ι ℂ
  | none => eulerKrausApproxZero γ L dt
  | some k => eulerKrausJump γ L dt k

/-- Exact expansion of Eq. (5) (`main.tex:103-107`): the approximate Euler–Kraus map equals
`ρ + δt 𝒟(ρ) + (δt² / 4) A ρ A` with `A = ∑_k γ_k L_kᴴ L_k`. -/
theorem krausMap_eulerKrausApprox_eq {γ : κ → ℝ} (hγ : ∀ k, 0 ≤ γ k) (L : κ → Matrix ι ι ℂ)
    {dt : ℝ} (hdt : 0 ≤ dt) (ρ : Matrix ι ι ℂ) :
    krausMap (eulerKrausApprox γ L dt) ρ =
      ρ + (dt : ℂ) • lindbladDissipator γ L ρ +
        ((dt ^ 2 / 4 : ℝ) : ℂ) • (jumpSum γ L * ρ * jumpSum γ L) := by
  have hA : (jumpSum γ L)ᴴ = jumpSum γ L := (jumpSum_isHermitian hγ L).eq
  rw [krausMap, Fintype.sum_option]
  have hjumps : ∑ k : κ, eulerKrausJump γ L dt k * ρ * (eulerKrausJump γ L dt k)ᴴ =
      (dt : ℂ) • ∑ k : κ, (γ k : ℂ) • (L k * ρ * (L k)ᴴ) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eulerKrausJump, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul]
    rw [Real.mul_self_sqrt (mul_nonneg (hγ k) hdt), mul_comm]
  have hzero : eulerKrausApproxZero γ L dt * ρ * (eulerKrausApproxZero γ L dt)ᴴ =
      ρ - ((dt / 2 : ℝ) : ℂ) • (jumpSum γ L * ρ + ρ * jumpSum γ L) +
        ((dt ^ 2 / 4 : ℝ) : ℂ) • (jumpSum γ L * ρ * jumpSum γ L) := by
    rw [eulerKrausApproxZero, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul]
    have hsq : ((dt / 2 : ℝ) : ℂ) * ((dt / 2 : ℝ) : ℂ) = ((dt ^ 2 / 4 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hsq, smul_add]
    abel
  have hdiss : (dt : ℂ) • lindbladDissipator γ L ρ =
      (dt : ℂ) • (∑ k : κ, (γ k : ℂ) • (L k * ρ * (L k)ᴴ)) -
        ((dt / 2 : ℝ) : ℂ) • (jumpSum γ L * ρ + ρ * jumpSum γ L) := by
    rw [lindbladDissipator]
    simp only [smul_sub, Finset.sum_sub_distrib]
    congr 1
    rw [jumpSum, Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_add_distrib, Finset.smul_sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [anticommutator, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, smul_smul]
    congr 1
    push_cast
    ring
  change eulerKrausApproxZero γ L dt * ρ * (eulerKrausApproxZero γ L dt)ᴴ +
      ∑ k : κ, eulerKrausJump γ L dt k * ρ * (eulerKrausJump γ L dt k)ᴴ = _
  rw [hzero, hjumps, hdiss]
  abel

/-- Difference-quotient limit of Eq. (5) (`main.tex:109`): as `δt → 0⁺`,
`(ρ(t + δt) - ρ(t)) / δt → 𝒟(ρ(t))`. -/
theorem tendsto_eulerKrausApprox_deriv {γ : κ → ℝ} (hγ : ∀ k, 0 ≤ γ k)
    (L : κ → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    Tendsto (fun dt : ℝ => ((dt : ℂ)⁻¹) • (krausMap (eulerKrausApprox γ L dt) ρ - ρ))
      (𝓝[>] (0 : ℝ)) (𝓝 (lindbladDissipator γ L ρ)) := by
  have hev : (fun dt : ℝ => ((dt : ℂ)⁻¹) • (krausMap (eulerKrausApprox γ L dt) ρ - ρ)) =ᶠ[𝓝[>] 0]
      fun dt : ℝ => lindbladDissipator γ L ρ +
        ((dt / 4 : ℝ) : ℂ) • (jumpSum γ L * ρ * jumpSum γ L) := by
    filter_upwards [self_mem_nhdsWithin] with dt hdt
    have hdt' : (dt : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt hdt)
    rw [krausMap_eulerKrausApprox_eq hγ L (le_of_lt hdt) ρ, add_assoc, add_sub_cancel_left,
      smul_add, smul_smul, inv_mul_cancel₀ hdt', one_smul, smul_smul]
    congr 2
    push_cast
    field_simp [hdt']
  rw [tendsto_congr' hev]
  have hlim : Tendsto (fun dt : ℝ => lindbladDissipator γ L ρ +
      ((dt / 4 : ℝ) : ℂ) • (jumpSum γ L * ρ * jumpSum γ L))
      (𝓝 (0 : ℝ)) (𝓝 (lindbladDissipator γ L ρ +
        (((0 : ℝ) / 4 : ℝ) : ℂ) • (jumpSum γ L * ρ * jumpSum γ L))) := by
    refine tendsto_const_nhds.add ?_
    exact ((Complex.continuous_ofReal.comp (continuous_id.div_const 4)).tendsto 0).smul
      tendsto_const_nhds
  simpa only [zero_div, Complex.ofReal_zero, zero_smul, add_zero] using
    hlim.mono_left nhdsWithin_le_nhds

/-- Exact expansion of Eq. (6) (`main.tex:112-118`):
`∑_k M_kᴴ M_k = I + (δt² / 4) A² = I + O(δt²)`. -/
theorem sum_conjTranspose_mul_eulerKrausApprox {γ : κ → ℝ} (hγ : ∀ k, 0 ≤ γ k)
    (L : κ → Matrix ι ι ℂ) {dt : ℝ} (hdt : 0 ≤ dt) :
    ∑ k : Option κ, (eulerKrausApprox γ L dt k)ᴴ * eulerKrausApprox γ L dt k =
      1 + ((dt ^ 2 / 4 : ℝ) : ℂ) • (jumpSum γ L * jumpSum γ L) := by
  have hA : (jumpSum γ L)ᴴ = jumpSum γ L := (jumpSum_isHermitian hγ L).eq
  rw [Fintype.sum_option]
  change (eulerKrausApproxZero γ L dt)ᴴ * eulerKrausApproxZero γ L dt +
      ∑ k : κ, (eulerKrausJump γ L dt k)ᴴ * eulerKrausJump γ L dt k = _
  have hjumps : ∑ k : κ, (eulerKrausJump γ L dt k)ᴴ * eulerKrausJump γ L dt k =
      (dt : ℂ) • jumpSum γ L := by
    rw [jumpSum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eulerKrausJump, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul]
    rw [Real.mul_self_sqrt (mul_nonneg (hγ k) hdt), mul_comm]
  rw [hjumps, eulerKrausApproxZero, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, smul_sub, smul_smul]
  have hsq : ((dt / 2 : ℝ) : ℂ) * ((dt / 2 : ℝ) : ℂ) = ((dt ^ 2 / 4 : ℝ) : ℂ) := by
    push_cast; ring
  have hlin : ((dt / 2 : ℝ) : ℂ) • jumpSum γ L + ((dt / 2 : ℝ) : ℂ) • jumpSum γ L =
      (dt : ℂ) • jumpSum γ L := by
    rw [← add_smul]
    congr 1
    push_cast; ring
  rw [hsq, ← hlin]
  abel

/-- Exact trace-preserving no-jump Kraus operator `M_0 = √(I - ∑_{k>0} M_kᴴ M_k)`
(Eq. 7, `main.tex:122`). -/
noncomputable def eulerKrausExactZero (γ : κ → ℝ) (L : κ → Matrix ι ι ℂ) (dt : ℝ) :
    Matrix ι ι ℂ :=
  CFC.sqrt (1 - (dt : ℂ) • jumpSum γ L)

/-- Uniqueness characterization of `eulerKrausExactZero`: any positive semidefinite square root of
`1 - dt • jumpSum γ L` equals `eulerKrausExactZero γ L dt`. -/
theorem eulerKrausExactZero_eq_of_sq {γ : κ → ℝ} {L : κ → Matrix ι ι ℂ} {dt : ℝ}
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (hsq : A * A = 1 - (dt : ℂ) • jumpSum γ L) :
    eulerKrausExactZero γ L dt = A := by
  have h1 : (1 - (dt : ℂ) • jumpSum γ L).PosSemidef := by
    rw [← hsq]
    simpa only [hA.isHermitian.eq] using Matrix.posSemidef_conjTranspose_mul_self A
  exact (CFC.sqrt_eq_iff _ A h1.nonneg hA.nonneg).2 hsq

/-- Coherent unitary evolution factor `U(δt) = exp(-i δt H)` (`main.tex:160`). -/
noncomputable def coherentUnitary (H : Matrix ι ι ℂ) (dt : ℝ) : Matrix ι ι ℂ :=
  NormedSpace.exp ((-Complex.I * (dt : ℂ)) • H)

/-- For any Hermitian Hamiltonian `H` and real `dt`, `U(δt) = exp(-i δt H)` is unitary. -/
theorem coherentUnitary_mem_unitaryGroup {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (dt : ℝ) :
    coherentUnitary H dt ∈ Matrix.unitaryGroup ι ℂ := by
  set X : Matrix ι ι ℂ := (-Complex.I * (dt : ℂ)) • H
  have hXstar : star X = -X := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, hH.eq, star_mul', star_neg,
      Complex.star_def, Complex.conj_I, Complex.conj_ofReal, neg_neg, ← neg_smul]
    congr 1
    ring
  let _ : NormedAlgebra ℚ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  rw [Matrix.mem_unitaryGroup_iff']
  rw [coherentUnitary, NormedSpace.star_exp, hXstar,
    ← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl X)),
    neg_add_cancel, NormedSpace.exp_zero]

/-- Coherent-plus-dissipative exact trace-preserving Kraus family
`M̃_k(δt) = exp(-i δt H) M_k(δt)` (Eqs. 4, 7, and 10, `main.tex:97, 122, 160`). -/
noncomputable def coherentEulerKraus (H : Matrix ι ι ℂ) (γ : κ → ℝ)
    (L : κ → Matrix ι ι ℂ) (dt : ℝ) : Option κ → Matrix ι ι ℂ
  | none => coherentUnitary H dt * eulerKrausExactZero γ L dt
  | some k => coherentUnitary H dt * eulerKrausJump γ L dt k

/-- No-jump branch of `coherentEulerKraus`. -/
theorem coherentEulerKraus_none (H : Matrix ι ι ℂ) (γ : κ → ℝ) (L : κ → Matrix ι ι ℂ) (dt : ℝ) :
    coherentEulerKraus H γ L dt none = coherentUnitary H dt * eulerKrausExactZero γ L dt := by
  rw [coherentEulerKraus]

/-- Jump branch of `coherentEulerKraus`. -/
theorem coherentEulerKraus_some (H : Matrix ι ι ℂ) (γ : κ → ℝ) (L : κ → Matrix ι ι ℂ) (dt : ℝ)
    (k : κ) : coherentEulerKraus H γ L dt (some k) =
      coherentUnitary H dt * eulerKrausJump γ L dt k := by rw [coherentEulerKraus]

/-- Helper: if `A.PosSemidef`, `0 ≤ dt`, and `dt * ‖A‖ ≤ 1`, then `(dt : ℂ) • A ≤ 1`. -/
private lemma smul_le_one_of_mul_norm_le_one {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {dt : ℝ}
    (hdt : 0 ≤ dt) (hbound : dt * ‖A‖ ≤ 1) : (dt : ℂ) • A ≤ 1 := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  have hdtA_herm : ((dt : ℂ) • A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      hA.isHermitian.eq]
  refine ⟨Matrix.isHermitian_one.sub hdtA_herm, fun x => ?_⟩
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul]
  have hx : star x ⬝ᵥ x = ((‖WithLp.toLp 2 x‖ ^ 2 : ℝ) : ℂ) := by
    rw [EuclideanSpace.norm_sq_eq, dotProduct, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Complex.conj_mul']
  have hq_nonneg : 0 ≤ star x ⬝ᵥ (A *ᵥ x) :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.1 hA).2 x
  have hq_im : (star x ⬝ᵥ (A *ᵥ x)).im = 0 := (Complex.nonneg_iff.1 hq_nonneg).2.symm
  have hq_norm : ‖star x ⬝ᵥ (A *ᵥ x)‖ ≤ ‖A‖ * ‖WithLp.toLp 2 x‖ ^ 2 := by
    have hinner : star x ⬝ᵥ (A *ᵥ x) =
        @inner ℂ (EuclideanSpace ℂ ι) _ (WithLp.toLp 2 x)
          (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A (WithLp.toLp 2 x)) := by
      rw [Matrix.toEuclideanCLM_toLp, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rw [hinner]
    calc
      ‖@inner ℂ (EuclideanSpace ℂ ι) _ (WithLp.toLp 2 x)
          (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A (WithLp.toLp 2 x))‖
          ≤ ‖WithLp.toLp 2 x‖ *
              ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A (WithLp.toLp 2 x)‖ :=
            norm_inner_le_norm _ _
      _ ≤ ‖WithLp.toLp 2 x‖ *
              (‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖ * ‖WithLp.toLp 2 x‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖A‖ * ‖WithLp.toLp 2 x‖ ^ 2 := by rw [← Matrix.cstar_norm_def]; ring
  rw [hx, Complex.nonneg_iff]
  refine ⟨?_, ?_⟩
  · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    have hre : (star x ⬝ᵥ (A *ᵥ x)).re ≤ ‖A‖ * ‖WithLp.toLp 2 x‖ ^ 2 :=
      (Complex.re_le_norm _).trans hq_norm
    have h1 : dt * (star x ⬝ᵥ (A *ᵥ x)).re ≤ (dt * ‖A‖) * ‖WithLp.toLp 2 x‖ ^ 2 := by
      calc
        dt * (star x ⬝ᵥ (A *ᵥ x)).re ≤ dt * (‖A‖ * ‖WithLp.toLp 2 x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hre hdt
        _ = (dt * ‖A‖) * ‖WithLp.toLp 2 x‖ ^ 2 := by ring
    have h2 : (dt * ‖A‖) * ‖WithLp.toLp 2 x‖ ^ 2 ≤ 1 * ‖WithLp.toLp 2 x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hbound (sq_nonneg _)
    linarith
  · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_mul, add_zero, sub_zero, hq_im]

/-- Exact trace preservation (Eq. 7 & `main.tex:160`): `coherentEulerKraus H γ L dt` is an
exact trace-preserving Kraus family whenever `H` is Hermitian, `γ_k ≥ 0`, and
`δt ‖∑ γ_k L_kᴴ L_k‖ ≤ 1`. -/
theorem coherentEulerKraus_isTracePreserving {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {γ : κ → ℝ} (hγ : ∀ k, 0 ≤ γ k) (L : κ → Matrix ι ι ℂ) {dt : ℝ} (hdt : 0 ≤ dt)
    (hstep : dt * ‖jumpSum γ L‖ ≤ 1) :
    IsTracePreservingKraus (coherentEulerKraus H γ L dt) := by
  have hU : (coherentUnitary H dt)ᴴ * coherentUnitary H dt = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.1 (coherentUnitary_mem_unitaryGroup hH dt)
  have hle : (dt : ℂ) • jumpSum γ L ≤ 1 :=
    smul_le_one_of_mul_norm_le_one (jumpSum_posSemidef hγ L) hdt hstep
  have hpsd : (1 - (dt : ℂ) • jumpSum γ L).PosSemidef := Matrix.le_iff.1 hle
  have hM0_herm : (eulerKrausExactZero γ L dt)ᴴ = eulerKrausExactZero γ L dt :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg _)).isHermitian.eq
  have hM0_sq : eulerKrausExactZero γ L dt * eulerKrausExactZero γ L dt =
      1 - (dt : ℂ) • jumpSum γ L :=
    CFC.sqrt_mul_sqrt_self _ hpsd.nonneg
  rw [IsTracePreservingKraus, Fintype.sum_option]
  have h0 : (coherentEulerKraus H γ L dt none)ᴴ * coherentEulerKraus H γ L dt none =
      1 - (dt : ℂ) • jumpSum γ L := by
    simp only [coherentEulerKraus, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (coherentUnitary H dt)ᴴ (coherentUnitary H dt), hU, Matrix.one_mul,
      hM0_herm, hM0_sq]
  have hsum : ∑ k : κ, (coherentEulerKraus H γ L dt (some k))ᴴ *
      coherentEulerKraus H γ L dt (some k) = (dt : ℂ) • jumpSum γ L := by
    rw [jumpSum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [coherentEulerKraus, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (coherentUnitary H dt)ᴴ (coherentUnitary H dt), hU, Matrix.one_mul,
      eulerKrausJump, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul]
    rw [Real.mul_self_sqrt (mul_nonneg (hγ k) hdt), mul_comm]
  rw [h0, hsum, sub_add_cancel]

/-- For any positive semidefinite matrix `S`, `1 + S` is invertible and `‖(1 + S)⁻¹‖ ≤ 1`. -/
private lemma one_add_posSemidef_inv_norm_le_one {S : Matrix ι ι ℂ} (hS : S.PosSemidef) :
    IsUnit (1 + S) ∧ ‖(1 + S)⁻¹‖ ≤ 1 := by
  have hpd : (1 + S).PosDef := Matrix.PosDef.one.add_posSemidef hS
  have hunit : IsUnit (1 + S) := (Matrix.isUnit_iff_isUnit_det (1 + S)).2 hpd.det_pos.ne'.isUnit
  refine ⟨hunit, ?_⟩
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  set y : EuclideanSpace ℂ ι := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (1 + S)⁻¹ x
  have hxy : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (1 + S) y = x := by
    change Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (1 + S)
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (1 + S)⁻¹ x) = x
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
      Matrix.mul_nonsing_inv _ (hpd.det_pos.ne'.isUnit), map_one]
    rfl
  have hq : 0 ≤ star y.ofLp ⬝ᵥ (S *ᵥ y.ofLp) :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.1 hS).2 y.ofLp
  have hre_nonneg : 0 ≤ (star y.ofLp ⬝ᵥ (S *ᵥ y.ofLp)).re := (Complex.nonneg_iff.1 hq).1
  have hinner : @inner ℂ (EuclideanSpace ℂ ι) _ y x =
      ((‖y‖ ^ 2 : ℝ) : ℂ) + star y.ofLp ⬝ᵥ (S *ᵥ y.ofLp) := by
    rw [← hxy, Matrix.ofLp_toEuclideanCLM, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    change star y.ofLp ⬝ᵥ ((1 + S) *ᵥ y.ofLp) = _
    rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
    congr 1
    rw [EuclideanSpace.norm_sq_eq, dotProduct, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => by simp [Complex.conj_mul']
  have hle_re : ‖y‖ ^ 2 ≤ (@inner ℂ (EuclideanSpace ℂ ι) _ y x).re := by
    rw [hinner, Complex.add_re, Complex.ofReal_re]
    linarith
  have hcs : (@inner ℂ (EuclideanSpace ℂ ι) _ y x).re ≤ ‖y‖ * ‖x‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm y x)
  nlinarith [norm_nonneg y, norm_nonneg x]

/-- Explicit second-order matrix square-root error bound: for `A ≥ 0`, `0 ≤ δt`, and
`δt ‖A‖ ≤ 1`, `‖√(I - δt A) - (I - (δt / 2) A)‖ ≤ (δt² / 2) ‖A‖²`. -/
theorem norm_cfc_sqrt_one_sub_smul_sub_linear_le {A : Matrix ι ι ℂ} (hA : A.PosSemidef)
    {dt : ℝ} (hdt : 0 ≤ dt) (hbound : dt * ‖A‖ ≤ 1) :
    ‖CFC.sqrt (1 - (dt : ℂ) • A) - (1 - ((dt / 2 : ℝ) : ℂ) • A)‖ ≤
      (dt ^ 2 / 2) * ‖A‖ ^ 2 := by
  set S : Matrix ι ι ℂ := CFC.sqrt (1 - (dt : ℂ) • A)
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg _)
  have hle : (dt : ℂ) • A ≤ 1 := smul_le_one_of_mul_norm_le_one hA hdt hbound
  have hS_sq : S * S = 1 - (dt : ℂ) • A :=
    CFC.sqrt_mul_sqrt_self _ (Matrix.le_iff.1 hle).nonneg
  obtain ⟨hunit, hinv_norm⟩ := one_add_posSemidef_inv_norm_le_one hS_psd
  have hinv : (1 + S) * (1 + S)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hunit)
  have h1 : (1 - S) * (1 + S) = (dt : ℂ) • A := by
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hS_sq]
    abel
  have h1S : 1 - S = ((dt : ℂ) • A) * (1 + S)⁻¹ := by
    calc
      1 - S = (1 - S) * ((1 + S) * (1 + S)⁻¹) := by rw [hinv, Matrix.mul_one]
      _ = ((1 - S) * (1 + S)) * (1 + S)⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = ((dt : ℂ) • A) * (1 + S)⁻¹ := by rw [h1]
  have hnorm_1S : ‖1 - S‖ ≤ dt * ‖A‖ := by
    rw [h1S]
    calc
      ‖((dt : ℂ) • A) * (1 + S)⁻¹‖ ≤ ‖(dt : ℂ) • A‖ * ‖(1 + S)⁻¹‖ :=
        Matrix.l2_opNorm_mul _ _
      _ ≤ ‖(dt : ℂ) • A‖ * 1 := mul_le_mul_of_nonneg_left hinv_norm (norm_nonneg _)
      _ = dt * ‖A‖ := by
        rw [mul_one, norm_smul, Complex.norm_real, Real.norm_of_nonneg hdt]
  have h2 : (1 - ((dt / 2 : ℝ) : ℂ) • A - S) * (1 + S) =
      (((dt / 2 : ℝ) : ℂ) • A) * (1 - S) := by
    calc
      (1 - ((dt / 2 : ℝ) : ℂ) • A - S) * (1 + S)
          = (1 - S) * (1 + S) - (((dt / 2 : ℝ) : ℂ) • A) * (1 + S) := by
            rw [sub_right_comm, Matrix.sub_mul]
      _ = (dt : ℂ) • A - (((dt / 2 : ℝ) : ℂ) • A) * (1 + S) := by rw [h1]
      _ = (((dt / 2 : ℝ) : ℂ) • A) * (1 - S) := by
            simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul]
            have htwo : (dt : ℂ) • A =
                ((dt / 2 : ℝ) : ℂ) • A + ((dt / 2 : ℝ) : ℂ) • A := by
              rw [← add_smul]
              congr 1
              push_cast; ring
            rw [htwo]
            abel
  have hdiff : 1 - ((dt / 2 : ℝ) : ℂ) • A - S =
      (((dt / 2 : ℝ) : ℂ) • A) * (1 - S) * (1 + S)⁻¹ := by
    calc
      1 - ((dt / 2 : ℝ) : ℂ) • A - S
          = (1 - ((dt / 2 : ℝ) : ℂ) • A - S) * ((1 + S) * (1 + S)⁻¹) := by
            rw [hinv, Matrix.mul_one]
      _ = ((1 - ((dt / 2 : ℝ) : ℂ) • A - S) * (1 + S)) * (1 + S)⁻¹ :=
            (Matrix.mul_assoc _ _ _).symm
      _ = (((dt / 2 : ℝ) : ℂ) • A) * (1 - S) * (1 + S)⁻¹ := by rw [h2]
  have hsymm : S - (1 - ((dt / 2 : ℝ) : ℂ) • A) = -(1 - ((dt / 2 : ℝ) : ℂ) • A - S) := by abel
  rw [hsymm, norm_neg, hdiff]
  calc
    ‖(((dt / 2 : ℝ) : ℂ) • A) * (1 - S) * (1 + S)⁻¹‖
        ≤ ‖(((dt / 2 : ℝ) : ℂ) • A) * (1 - S)‖ * ‖(1 + S)⁻¹‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖((dt / 2 : ℝ) : ℂ) • A‖ * ‖1 - S‖) * 1 :=
        mul_le_mul (Matrix.l2_opNorm_mul _ _) hinv_norm (norm_nonneg _) (by positivity)
    _ ≤ ((dt / 2) * ‖A‖ * (dt * ‖A‖)) * 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hnorm_1S (by positivity)) zero_le_one
    _ = (dt ^ 2 / 2) * ‖A‖ ^ 2 := by ring

/-- Elementary second-order remainder bound for the exponential in any Banach algebra:
if `‖x‖ ≤ 1`, then `‖exp x - (1 + x)‖ ≤ ‖x‖²`. -/
private lemma norm_exp_sub_one_sub_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] {x : 𝔸} (hx : ‖x‖ ≤ 1) :
    ‖NormedSpace.exp x - (1 + x)‖ ≤ ‖x‖ ^ 2 := by
  have hsum : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • x ^ n) (NormedSpace.exp x) := by
    simpa only [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) x
  have htail : HasSum (fun n : ℕ => (((n + 2).factorial : ℝ)⁻¹) • x ^ (n + 2))
      (NormedSpace.exp x - (1 + x)) := by
    have h2 := (hasSum_nat_add_iff' 2).2 hsum
    simpa [Finset.sum_range_succ, pow_zero, pow_one, Nat.factorial] using h2
  have hnorm_sum : Summable (fun n : ℕ => ‖(((n + 2).factorial : ℝ)⁻¹) • x ^ (n + 2)‖) :=
    (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) x).comp_injective (add_left_injective 2)
  have hfac_all : ∀ n : ℕ, (2 : ℝ) ^ (n + 1) ≤ ((n + 2).factorial : ℝ) := by
    intro n
    induction n with
    | zero => norm_num [Nat.factorial]
    | succ n ihn =>
      have hstep : ((n + 3).factorial : ℝ) = ((n + 3 : ℕ) : ℝ) * ((n + 2).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ (n + 2)
      rw [hstep, pow_succ]
      have h23 : (2 : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by norm_cast; omega
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (n + 1)]
  have hbound_term : ∀ n : ℕ,
      ‖(((n + 2).factorial : ℝ)⁻¹) • x ^ (n + 2)‖ ≤ ‖x‖ ^ 2 * (1 / 2 : ℝ) ^ (n + 1) := by
    intro n
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hpow : ‖x ^ (n + 2)‖ ≤ ‖x‖ ^ 2 := by
      calc
        ‖x ^ (n + 2)‖ ≤ ‖x‖ ^ (n + 2) := norm_pow_le' x (Nat.succ_pos _)
        _ = ‖x‖ ^ 2 * ‖x‖ ^ n := by ring
        _ ≤ ‖x‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg x) hx) (sq_nonneg _)
        _ = ‖x‖ ^ 2 := mul_one _
    have hinv : ((n + 2).factorial : ℝ)⁻¹ ≤ (1 / 2 : ℝ) ^ (n + 1) := by
      rw [one_div, inv_pow]
      exact inv_anti₀ (by positivity) (hfac_all n)
    calc
      ((n + 2).factorial : ℝ)⁻¹ * ‖x ^ (n + 2)‖
          ≤ (1 / 2 : ℝ) ^ (n + 1) * ‖x‖ ^ 2 :=
        mul_le_mul hinv hpow (norm_nonneg _) (by positivity)
      _ = ‖x‖ ^ 2 * (1 / 2 : ℝ) ^ (n + 1) := mul_comm _ _
  have hgeom : HasSum (fun n : ℕ => ‖x‖ ^ 2 * (1 / 2 : ℝ) ^ (n + 1)) (‖x‖ ^ 2) := by
    have h0 := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
    have h1 : HasSum (fun n : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n) ((1 / 2 : ℝ) * (1 - 1 / 2)⁻¹) :=
      h0.mul_left (1 / 2 : ℝ)
    have h1' : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) 1 := by
      have heq : (1 / 2 : ℝ) * (1 - 1 / 2)⁻¹ = 1 := by norm_num
      rw [heq] at h1
      simpa only [pow_succ'] using h1
    simpa only [mul_one] using h1'.mul_left (‖x‖ ^ 2)
  rw [← htail.tsum_eq]
  calc
    ‖∑' n : ℕ, (((n + 2).factorial : ℝ)⁻¹) • x ^ (n + 2)‖
        ≤ ∑' n : ℕ, ‖(((n + 2).factorial : ℝ)⁻¹) • x ^ (n + 2)‖ :=
      norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, ‖x‖ ^ 2 * (1 / 2 : ℝ) ^ (n + 1) :=
      hnorm_sum.tsum_le_tsum hbound_term hgeom.summable
    _ = ‖x‖ ^ 2 := hgeom.tsum_eq

/-- Norm bound `‖exp x‖ ≤ Real.exp ‖x‖` in any real Banach algebra with `‖1‖ ≤ 1`. -/
private lemma norm_exp_le_real_exp_norm {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (h1 : ‖(1 : 𝔸)‖ ≤ 1) (x : 𝔸) :
    ‖NormedSpace.exp x‖ ≤ Real.exp ‖x‖ := by
  have hsum : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • x ^ n) (NormedSpace.exp x) := by
    simpa only [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) x
  have hnorm_sum : Summable (fun n : ℕ => ‖((n.factorial : ℝ)⁻¹) • x ^ n‖) :=
    NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) x
  have hreal_sum : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) * ‖x‖ ^ n) (Real.exp ‖x‖) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa only [NormedSpace.expSeries_apply_eq, smul_eq_mul] using
      NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) ‖x‖
  rw [← hsum.tsum_eq, ← hreal_sum.tsum_eq]
  refine (norm_tsum_le_tsum_norm hnorm_sum).trans (hnorm_sum.tsum_le_tsum ?_ hreal_sum.summable)
  intro n
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  cases n with
  | zero => simpa only [pow_zero] using h1
  | succ k => exact norm_pow_le' x (Nat.succ_pos k)

/-- Exponential of a natural multiple `exp (n • x) = (exp x) ^ n` over `ℝ`. -/
private lemma exp_nsmul_real {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (n : ℕ) (x : 𝔸) :
    NormedSpace.exp ((n : ℝ) • x) = (NormedSpace.exp x) ^ n := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  induction n with
  | zero => simp [NormedSpace.exp_zero]
  | succ n ih =>
    rw [Nat.cast_succ, add_smul, one_smul,
      NormedSpace.exp_add_of_commute ((Commute.refl x).smul_left (n : ℝ)),
      ih, pow_succ]

/-- Local `O(δt²)` Euler truncation error of the exact trace-preserving coherent–dissipative
Kraus step against `I + δt ℒ_H` (Main Text Eqs. 5, 7, 10 & Error Analysis,
`main.tex:106, 122, 160, 213`). -/
theorem exists_coherentEulerKraus_local_error_bound {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {γ : κ → ℝ} (hγ : ∀ k, 0 ≤ γ k) (L : κ → Matrix ι ι ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {dt : ℝ}, 0 ≤ dt → dt * ‖jumpSum γ L‖ ≤ 1 → dt * ‖H‖ ≤ 1 →
        ‖krausCLM (coherentEulerKraus H γ L dt) -
          (ContinuousLinearMap.id ℂ _ + (dt : ℂ) • lindbladCLM H γ L)‖ ≤ C * dt ^ 2 := by
  set A := jumpSum γ L
  set B := ‖A‖
  set hnorm := ‖H‖
  set dnorm := ‖lindbladCLM 0 γ L‖
  let C : ℝ := 3 / 2 * B ^ 2 + 4 * hnorm ^ 2 + 6 * hnorm * dnorm
  refine ⟨C, by positivity, fun {dt} hdt hA_dt hH_dt => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ρ => ?_
  have hdt_norm : ‖(-Complex.I * (dt : ℂ)) • H‖ = dt * hnorm := by
    rw [norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hdt]
  -- Step 1: Pure dissipative exact step vs `ρ + dt • 𝒟(ρ)`.
  let E_exact : Matrix ι ι ℂ :=
    eulerKrausExactZero γ L dt * ρ * (eulerKrausExactZero γ L dt)ᴴ +
      ∑ k : κ, eulerKrausJump γ L dt k * ρ * (eulerKrausJump γ L dt k)ᴴ
  have hE_exact_eq : krausMap (coherentEulerKraus H γ L dt) ρ =
      coherentUnitary H dt * E_exact * (coherentUnitary H dt)ᴴ := by
    rw [krausMap, Fintype.sum_option]
    simp only [coherentEulerKraus, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul, E_exact]
  have hS_err : ‖eulerKrausExactZero γ L dt - eulerKrausApproxZero γ L dt‖ ≤
      (dt ^ 2 / 2) * B ^ 2 :=
    norm_cfc_sqrt_one_sub_smul_sub_linear_le (jumpSum_posSemidef hγ L) hdt hA_dt
  have hS_norm : ‖eulerKrausExactZero γ L dt‖ ≤ 1 := by
    have hS_psd : (eulerKrausExactZero γ L dt).PosSemidef :=
      Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg _)
    have hsq : (eulerKrausExactZero γ L dt)ᴴ * eulerKrausExactZero γ L dt =
        1 - (dt : ℂ) • A := by
      rw [hS_psd.isHermitian.eq]
      have hle : (dt : ℂ) • A ≤ 1 :=
        smul_le_one_of_mul_norm_le_one (jumpSum_posSemidef hγ L) hdt hA_dt
      exact CFC.sqrt_mul_sqrt_self _ (Matrix.le_iff.1 hle).nonneg
    have hcontr : IsContraction (eulerKrausExactZero γ L dt) := by
      rw [isContraction_iff_conjTranspose_mul_le_one, hsq, Matrix.le_iff]
      simpa only [sub_sub_cancel] using
        (jumpSum_posSemidef hγ L).smul (Complex.zero_le_real.2 hdt)
    exact hcontr.norm_le_one
  have hM0_norm : ‖eulerKrausApproxZero γ L dt‖ ≤ 3 / 2 := by
    calc
      ‖eulerKrausApproxZero γ L dt‖ ≤ ‖(1 : Matrix ι ι ℂ)‖ + ‖((dt / 2 : ℝ) : ℂ) • A‖ :=
        norm_sub_le _ _
      _ ≤ 1 + (dt / 2) * B := by
        have h1 : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := isContraction_one.norm_le_one
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        linarith
      _ ≤ 3 / 2 := by linarith
  have hdiff_exact_approx : ‖E_exact - krausMap (eulerKrausApprox γ L dt) ρ‖ ≤
      (5 / 4) * dt ^ 2 * B ^ 2 * ‖ρ‖ := by
    have hsub : E_exact - krausMap (eulerKrausApprox γ L dt) ρ =
        (eulerKrausExactZero γ L dt - eulerKrausApproxZero γ L dt) * ρ *
          (eulerKrausExactZero γ L dt)ᴴ +
        eulerKrausApproxZero γ L dt * ρ *
          (eulerKrausExactZero γ L dt - eulerKrausApproxZero γ L dt)ᴴ := by
      rw [krausMap, Fintype.sum_option]
      simp only [eulerKrausApprox, E_exact, Matrix.conjTranspose_sub, Matrix.sub_mul,
        Matrix.mul_sub]
      abel
    rw [hsub]
    set δ := eulerKrausExactZero γ L dt - eulerKrausApproxZero γ L dt
    have hterm1 : ‖δ * ρ * (eulerKrausExactZero γ L dt)ᴴ‖ ≤
        (dt ^ 2 / 2) * B ^ 2 * ‖ρ‖ := by
      calc
        ‖δ * ρ * (eulerKrausExactZero γ L dt)ᴴ‖
            ≤ ‖δ * ρ‖ * ‖(eulerKrausExactZero γ L dt)ᴴ‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖δ‖ * ‖ρ‖) * 1 := by
            rw [Matrix.l2_opNorm_conjTranspose]
            exact mul_le_mul (Matrix.l2_opNorm_mul _ _) hS_norm (norm_nonneg _) (by positivity)
        _ ≤ ((dt ^ 2 / 2) * B ^ 2 * ‖ρ‖) * 1 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hS_err (norm_nonneg ρ)) zero_le_one
        _ = (dt ^ 2 / 2) * B ^ 2 * ‖ρ‖ := mul_one _
    have hterm2 : ‖eulerKrausApproxZero γ L dt * ρ * δᴴ‖ ≤
        (3 / 4) * dt ^ 2 * B ^ 2 * ‖ρ‖ := by
      calc
        ‖eulerKrausApproxZero γ L dt * ρ * δᴴ‖
            ≤ ‖eulerKrausApproxZero γ L dt * ρ‖ * ‖δᴴ‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖eulerKrausApproxZero γ L dt‖ * ‖ρ‖) * ‖δ‖ := by
            rw [Matrix.l2_opNorm_conjTranspose]
            exact mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
        _ ≤ ((3 / 2) * ‖ρ‖) * ((dt ^ 2 / 2) * B ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hM0_norm (norm_nonneg ρ)) hS_err
              (norm_nonneg _) (by positivity)
        _ = (3 / 4) * dt ^ 2 * B ^ 2 * ‖ρ‖ := by ring
    calc
      ‖δ * ρ * (eulerKrausExactZero γ L dt)ᴴ + eulerKrausApproxZero γ L dt * ρ * δᴴ‖
          ≤ ‖δ * ρ * (eulerKrausExactZero γ L dt)ᴴ‖ +
            ‖eulerKrausApproxZero γ L dt * ρ * δᴴ‖ := norm_add_le _ _
      _ ≤ (dt ^ 2 / 2) * B ^ 2 * ‖ρ‖ + (3 / 4) * dt ^ 2 * B ^ 2 * ‖ρ‖ :=
            add_le_add hterm1 hterm2
      _ = (5 / 4) * dt ^ 2 * B ^ 2 * ‖ρ‖ := by ring
  set R_diss := E_exact - (ρ + (dt : ℂ) • lindbladDissipator γ L ρ)
  have hR_diss : ‖R_diss‖ ≤ (3 / 2) * B ^ 2 * dt ^ 2 * ‖ρ‖ := by
    have hsplit : R_diss = (E_exact - krausMap (eulerKrausApprox γ L dt) ρ) +
        ((dt ^ 2 / 4 : ℝ) : ℂ) • (A * ρ * A) := by
      dsimp only [R_diss, A]
      rw [krausMap_eulerKrausApprox_eq hγ L hdt ρ]
      abel
    have hrem : ‖((dt ^ 2 / 4 : ℝ) : ℂ) • (A * ρ * A)‖ ≤ (1 / 4) * B ^ 2 * dt ^ 2 * ‖ρ‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hmul : ‖A * ρ * A‖ ≤ B ^ 2 * ‖ρ‖ := by
        calc
          ‖A * ρ * A‖ ≤ ‖A * ρ‖ * ‖A‖ := Matrix.l2_opNorm_mul _ _
          _ ≤ (‖A‖ * ‖ρ‖) * ‖A‖ :=
              mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
          _ = B ^ 2 * ‖ρ‖ := by ring
      calc
        (dt ^ 2 / 4) * ‖A * ρ * A‖ ≤ (dt ^ 2 / 4) * (B ^ 2 * ‖ρ‖) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = (1 / 4) * B ^ 2 * dt ^ 2 * ‖ρ‖ := by ring
    rw [hsplit]
    calc
      ‖(E_exact - krausMap (eulerKrausApprox γ L dt) ρ) +
          ((dt ^ 2 / 4 : ℝ) : ℂ) • (A * ρ * A)‖
          ≤ ‖E_exact - krausMap (eulerKrausApprox γ L dt) ρ‖ +
            ‖((dt ^ 2 / 4 : ℝ) : ℂ) • (A * ρ * A)‖ := norm_add_le _ _
      _ ≤ (5 / 4) * dt ^ 2 * B ^ 2 * ‖ρ‖ + (1 / 4) * B ^ 2 * dt ^ 2 * ‖ρ‖ :=
            add_le_add hdiff_exact_approx hrem
      _ = (3 / 2) * B ^ 2 * dt ^ 2 * ‖ρ‖ := by ring
  -- Step 2: Coherent unitary expansion `U = 1 - i dt H + EU` with `‖EU‖ ≤ (dt ‖H‖)²`.
  set X : Matrix ι ι ℂ := (-Complex.I * (dt : ℂ)) • H
  set U : Matrix ι ι ℂ := coherentUnitary H dt
  set EU : Matrix ι ι ℂ := U - (1 + X)
  have hEU : ‖EU‖ ≤ (dt * hnorm) ^ 2 := by
    have hX : ‖X‖ ≤ 1 := by rwa [hdt_norm]
    simpa only [EU, U, coherentUnitary, X, hdt_norm] using norm_exp_sub_one_sub_le hX
  have hU_norm : ‖U‖ ≤ 1 :=
    (isContraction_of_mem_unitaryGroup (coherentUnitary_mem_unitaryGroup hH dt)).norm_le_one
  have hX_conj : Xᴴ = -X := by
    rw [Matrix.conjTranspose_smul, hH.eq, star_mul', star_neg, Complex.star_def,
      Complex.conj_I, Complex.conj_ofReal, neg_neg, ← neg_smul]
    congr 1
    ring
  have hU_eq : U = 1 + X + EU := by simp [EU]
  have hUh_eq : Uᴴ = 1 - X + EUᴴ := by
    rw [show Uᴴ = (1 + X + EU)ᴴ by rw [← hU_eq], Matrix.conjTranspose_add,
      Matrix.conjTranspose_add, Matrix.conjTranspose_one, hX_conj]
    abel
  have hD_norm : ‖lindbladDissipator γ L ρ‖ ≤ dnorm * ‖ρ‖ := by
    have h0 : lindbladCLM 0 γ L ρ = lindbladDissipator γ L ρ := by
      simp [lindbladGenerator, commutator]
    rw [← h0]
    exact ContinuousLinearMap.le_opNorm (lindbladCLM 0 γ L) ρ
  set D := (dt : ℂ) • lindbladDissipator γ L ρ
  have hE_eq : E_exact = ρ + D + R_diss := by simp [R_diss, D]
  have hcoh_term : X * ρ - ρ * X = (dt : ℂ) • ((-Complex.I) • commutator H ρ) := by
    simp only [X, commutator, Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul, mul_comm]
  have htotal : krausMap (coherentEulerKraus H γ L dt) ρ -
      (ρ + (dt : ℂ) • lindbladGenerator H γ L ρ) =
      U * R_diss * Uᴴ +
      (EU * (ρ + D) * Uᴴ + (1 + X) * (ρ + D) * EUᴴ + (X * D - D * X) - X * (ρ + D) * X) := by
    rw [hE_exact_eq, hE_eq, lindbladGenerator, smul_add, ← hcoh_term]
    have hsplit1 : U * (ρ + D + R_diss) * Uᴴ = U * (ρ + D) * Uᴴ + U * R_diss * Uᴴ := by
      simp only [Matrix.mul_add, Matrix.add_mul]
    have hsplit2 : U * (ρ + D) * Uᴴ =
        EU * (ρ + D) * Uᴴ + (1 + X) * (ρ + D) * EUᴴ + (1 + X) * (ρ + D) * (1 - X) := by
      calc
        U * (ρ + D) * Uᴴ = (1 + X + EU) * (ρ + D) * Uᴴ := by rw [← hU_eq]
        _ = (1 + X) * (ρ + D) * Uᴴ + EU * (ρ + D) * Uᴴ := by simp only [Matrix.add_mul]
        _ = (1 + X) * (ρ + D) * (1 - X + EUᴴ) + EU * (ρ + D) * Uᴴ := by rw [← hUh_eq]
        _ = EU * (ρ + D) * Uᴴ + (1 + X) * (ρ + D) * EUᴴ + (1 + X) * (ρ + D) * (1 - X) := by
            simp only [Matrix.mul_add]; abel
    have hsplit3 : (1 + X) * (ρ + D) * (1 - X) =
        ρ + D + (X * ρ - ρ * X) + (X * D - D * X) - X * (ρ + D) * X := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
      abel
    rw [hsplit1, hsplit2, hsplit3]
    abel
  have hrhoD : ‖ρ + D‖ ≤ (1 + dt * dnorm) * ‖ρ‖ := by
    have hD_le : ‖D‖ ≤ dt * (dnorm * ‖ρ‖) := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hdt]
      exact mul_le_mul_of_nonneg_left hD_norm hdt
    linarith [norm_add_le ρ D]
  have h1X : ‖1 + X‖ ≤ 2 := by
    have h1n : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := isContraction_one.norm_le_one
    linarith [norm_add_le (1 : Matrix ι ι ℂ) X, hdt_norm, hH_dt]
  have hmul3 : ∀ P Q R : Matrix ι ι ℂ, ‖P * Q * R‖ ≤ ‖P‖ * ‖Q‖ * ‖R‖ := fun P Q R =>
    (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
  have ht1 : ‖U * R_diss * Uᴴ‖ ≤ (3 / 2) * B ^ 2 * dt ^ 2 * ‖ρ‖ := by
    have h1 := hmul3 U R_diss Uᴴ
    rw [Matrix.l2_opNorm_conjTranspose] at h1
    nlinarith [norm_nonneg U, norm_nonneg R_diss,
      mul_le_mul hU_norm hR_diss (norm_nonneg _) zero_le_one]
  have ht2 : ‖EU * (ρ + D) * Uᴴ‖ ≤ (dt * hnorm) ^ 2 * (1 + dt * dnorm) * ‖ρ‖ := by
    have h1 := hmul3 EU (ρ + D) Uᴴ
    rw [Matrix.l2_opNorm_conjTranspose] at h1
    have h2 := mul_le_mul (mul_le_mul hEU hrhoD (norm_nonneg _) (by positivity)) hU_norm
      (norm_nonneg _) (by positivity)
    exact (h1.trans h2).trans_eq (by ring)
  have ht3 : ‖(1 + X) * (ρ + D) * EUᴴ‖ ≤ 2 * (dt * hnorm) ^ 2 * (1 + dt * dnorm) * ‖ρ‖ := by
    have h1 := hmul3 (1 + X) (ρ + D) EUᴴ
    rw [Matrix.l2_opNorm_conjTranspose] at h1
    have h2 := mul_le_mul (mul_le_mul h1X hrhoD (norm_nonneg _) (by norm_num)) hEU
      (norm_nonneg _) (by positivity)
    exact (h1.trans h2).trans_eq (by ring)
  have ht4 : ‖X * D - D * X‖ ≤ 2 * hnorm * dnorm * dt ^ 2 * ‖ρ‖ := by
    have hD_le : ‖D‖ ≤ dt * dnorm * ‖ρ‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hdt]; nlinarith
    have h1 := (norm_sub_le _ _).trans
      (add_le_add (Matrix.l2_opNorm_mul X D) (Matrix.l2_opNorm_mul D X))
    rw [hdt_norm] at h1
    nlinarith [mul_nonneg hdt (norm_nonneg H)]
  have ht5 : ‖X * (ρ + D) * X‖ ≤ (dt * hnorm) ^ 2 * (1 + dt * dnorm) * ‖ρ‖ := by
    have h1 := hmul3 X (ρ + D) X
    rw [hdt_norm] at h1
    have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrhoD (by positivity : 0 ≤ dt * hnorm))
      (by positivity : 0 ≤ dt * hnorm)
    exact (h1.trans h2).trans_eq (by ring)
  have hdt_hd : (dt * hnorm) ^ 2 * (dt * dnorm) ≤ hnorm * dnorm * dt ^ 2 := by
    calc
      (dt * hnorm) ^ 2 * (dt * dnorm) = (hnorm * dnorm * dt ^ 2) * (dt * hnorm) := by ring
      _ ≤ (hnorm * dnorm * dt ^ 2) * 1 :=
        mul_le_mul_of_nonneg_left hH_dt (by positivity)
      _ = hnorm * dnorm * dt ^ 2 := mul_one _
  change ‖krausMap (coherentEulerKraus H γ L dt) ρ -
      (ρ + (dt : ℂ) • lindbladGenerator H γ L ρ)‖ ≤ C * dt ^ 2 * ‖ρ‖
  rw [htotal]
  have hsum_le :
      ‖U * R_diss * Uᴴ +
        (EU * (ρ + D) * Uᴴ + (1 + X) * (ρ + D) * EUᴴ + (X * D - D * X) - X * (ρ + D) * X)‖ ≤
      ‖U * R_diss * Uᴴ‖ + ‖EU * (ρ + D) * Uᴴ‖ + ‖(1 + X) * (ρ + D) * EUᴴ‖ +
        ‖X * D - D * X‖ + ‖X * (ρ + D) * X‖ := by
    linarith [
      norm_add_le (U * R_diss * Uᴴ)
        (EU * (ρ + D) * Uᴴ + (1 + X) * (ρ + D) * EUᴴ + (X * D - D * X) - X * (ρ + D) * X),
      norm_sub_le (EU * (ρ + D) * Uᴴ + (1 + X) * (ρ + D) * EUᴴ + (X * D - D * X))
        (X * (ρ + D) * X),
      norm_add_le (EU * (ρ + D) * Uᴴ + (1 + X) * (ρ + D) * EUᴴ) (X * D - D * X),
      norm_add_le (EU * (ρ + D) * Uᴴ) ((1 + X) * (ρ + D) * EUᴴ)]
  have hcomb :
      (3 / 2) * B ^ 2 * dt ^ 2 * ‖ρ‖ +
      (dt * hnorm) ^ 2 * (1 + dt * dnorm) * ‖ρ‖ +
      2 * (dt * hnorm) ^ 2 * (1 + dt * dnorm) * ‖ρ‖ +
      2 * hnorm * dnorm * dt ^ 2 * ‖ρ‖ +
      (dt * hnorm) ^ 2 * (1 + dt * dnorm) * ‖ρ‖ ≤ C * dt ^ 2 * ‖ρ‖ := by
    have h4 : 4 * (dt * hnorm) ^ 2 * (1 + dt * dnorm) ≤
        (4 * hnorm ^ 2 + 4 * hnorm * dnorm) * dt ^ 2 := by
      have : 4 * (dt * hnorm) ^ 2 * (1 + dt * dnorm) =
          4 * hnorm ^ 2 * dt ^ 2 + 4 * ((dt * hnorm) ^ 2 * (dt * dnorm)) := by ring
      linarith [hdt_hd]
    have hcoeff :
        (3 / 2) * B ^ 2 * dt ^ 2 +
        4 * (dt * hnorm) ^ 2 * (1 + dt * dnorm) +
        2 * hnorm * dnorm * dt ^ 2 ≤ C * dt ^ 2 := by
      dsimp [C]; linarith
    calc
      _ = ((3 / 2) * B ^ 2 * dt ^ 2 + 4 * (dt * hnorm) ^ 2 * (1 + dt * dnorm) +
            2 * hnorm * dnorm * dt ^ 2) * ‖ρ‖ := by ring
      _ ≤ (C * dt ^ 2) * ‖ρ‖ := mul_le_mul_of_nonneg_right hcoeff (norm_nonneg ρ)
  linarith [hsum_le, ht1, ht2, ht3, ht4, ht5, hcomb]

/-- Telescoping identity in a ring: `a^n - b^n = ∑_{j < n} a^j * (a - b) * b^(n - 1 - j)`. -/
private lemma pow_sub_pow_eq_sum {R : Type*} [Ring R] (a b : R) (n : ℕ) :
    a ^ n - b ^ n = ∑ j ∈ Finset.range n, a ^ j * (a - b) * b ^ (n - 1 - j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have hsplit : a ^ (n + 1) - b ^ (n + 1) = (a ^ n - b ^ n) * b + a ^ n * (a - b) := by
      rw [pow_succ, pow_succ, sub_mul, mul_sub]
      abel
    rw [hsplit, ih, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjlt : j < n := Finset.mem_range.1 hj
    have hexp : n - 1 - j + 1 = n - j := by omega
    rw [mul_assoc (a ^ j * (a - b)), ← pow_succ, hexp]

/-- Global Euler convergence theorem (Main Text Eqs. 1, 4–7, 10, `main.tex:81-136, 160, 213`):
for every finite-dimensional Lindblad master equation with Hermitian `H` and nonnegative rates
`γ_k ≥ 0`, iterating the exact trace-preserving coherent–dissipative Kraus step `S` times with
step size `δt = t / S` converges to the exact continuous-time Lindblad solution
`exp(t ℒ_H)(ρ₀)` as `S → ∞`. -/
theorem tendsto_iterKraus_coherentEulerKraus {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {γ : κ → ℝ} (hγ : ∀ k, 0 ≤ γ k) (L : κ → Matrix ι ι ℂ) {t : ℝ} (ht : 0 ≤ t)
    (ρ₀ : Matrix ι ι ℂ) :
    Tendsto (fun S : ℕ => iterKraus (coherentEulerKraus H γ L (t / S)) S ρ₀)
      atTop (𝓝 (lindbladSemigroup H γ L t ρ₀)) := by
  obtain ⟨C, hC_nonneg, hloc⟩ := exists_coherentEulerKraus_local_error_bound hH hγ L
  set G : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ := lindbladCLM H γ L
  set M : ℝ := ‖G‖
  set K : ℝ := C + M ^ 2
  set N0 : ℕ := Nat.ceil (t * (‖jumpSum γ L‖ + ‖H‖ + M + 1)) + 1
  have h1op : ‖(1 : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ)‖ ≤ 1 :=
    ContinuousLinearMap.norm_id_le
  have hbound : ∀ S : ℕ, N0 ≤ S →
      ‖iterKraus (coherentEulerKraus H γ L (t / S)) S ρ₀ -
        lindbladSemigroup H γ L t ρ₀‖ ≤
      (K * t ^ 2 * Real.exp ((M + C * t) * t) * ‖ρ₀‖) / S := by
    intro S hS
    have hSpos : (0 : ℝ) < S := Nat.cast_pos.2 (by omega)
    set dt : ℝ := t / S
    have hdt : 0 ≤ dt := div_nonneg ht (le_of_lt hSpos)
    have hS_ge : t * (‖jumpSum γ L‖ + ‖H‖ + M + 1) ≤ S := by
      have hceil : t * (‖jumpSum γ L‖ + ‖H‖ + M + 1) ≤
          (Nat.ceil (t * (‖jumpSum γ L‖ + ‖H‖ + M + 1)) : ℝ) := Nat.le_ceil _
      have hnat : (Nat.ceil (t * (‖jumpSum γ L‖ + ‖H‖ + M + 1)) : ℝ) ≤ S := by
        exact_mod_cast (by omega : Nat.ceil (t * (‖jumpSum γ L‖ + ‖H‖ + M + 1)) ≤ S)
      linarith
    have hdt_sum : dt * (‖jumpSum γ L‖ + ‖H‖ + M + 1) ≤ 1 := by
      dsimp [dt]
      rw [div_mul_eq_mul_div, div_le_one hSpos]
      exact hS_ge
    have hA_dt : dt * ‖jumpSum γ L‖ ≤ 1 := by
      nlinarith [norm_nonneg (jumpSum γ L), norm_nonneg H, norm_nonneg G]
    have hH_dt : dt * ‖H‖ ≤ 1 := by
      nlinarith [norm_nonneg (jumpSum γ L), norm_nonneg H, norm_nonneg G]
    have hM_dt : dt * M ≤ 1 := by
      nlinarith [norm_nonneg (jumpSum γ L), norm_nonneg H, norm_nonneg G]
    have hdt_le_t : dt ≤ t := by
      have h1 : (1 : ℝ) ≤ S := by exact_mod_cast (by omega : 1 ≤ S)
      exact div_le_self ht h1
    set Bop : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ := krausCLM (coherentEulerKraus H γ L dt)
    set Eop : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ := NormedSpace.exp (dt • G)
    have hB_iter : iterKraus (coherentEulerKraus H γ L dt) S ρ₀ = (Bop ^ S) ρ₀ := by
      have hiter : ∀ k : ℕ, iterKraus (coherentEulerKraus H γ L dt) k ρ₀ = (Bop ^ k) ρ₀ := by
        intro k
        induction k with
        | zero => simp [iterKraus]
        | succ k ih =>
          rw [iterKraus_succ, ih, pow_succ', ContinuousLinearMap.mul_def,
            ContinuousLinearMap.comp_apply, krausCLM_apply]
      exact hiter S
    have hE_iter : lindbladSemigroup H γ L t ρ₀ = (Eop ^ S) ρ₀ := by
      rw [lindbladSemigroup, ← exp_nsmul_real S (dt • G)]
      congr 2
      rw [smul_smul]
      congr 1
      dsimp [dt]
      field_simp [ne_of_gt hSpos]
    have hB_loc : ‖Bop - (1 + dt • G)‖ ≤ C * dt ^ 2 := by
      have h1 := hloc hdt hA_dt hH_dt
      simpa only [show (1 : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) = ContinuousLinearMap.id ℂ _ from rfl,
        show (dt : ℂ) • G = dt • G by rfl] using h1
    have hE_loc : ‖Eop - (1 + dt • G)‖ ≤ M ^ 2 * dt ^ 2 := by
      have hnorm_dtG : ‖dt • G‖ = dt * M := by
        rw [norm_smul, Real.norm_of_nonneg hdt]
      have h1 := norm_exp_sub_one_sub_le (x := dt • G) (by rwa [hnorm_dtG])
      rw [hnorm_dtG] at h1
      linarith [show (dt * M) ^ 2 = M ^ 2 * dt ^ 2 by ring]
    have hBE : ‖Bop - Eop‖ ≤ K * dt ^ 2 := by
      have hsplit : Bop - Eop = (Bop - (1 + dt • G)) - (Eop - (1 + dt • G)) := by abel
      rw [hsplit]
      calc
        ‖(Bop - (1 + dt • G)) - (Eop - (1 + dt • G))‖
            ≤ ‖Bop - (1 + dt • G)‖ + ‖Eop - (1 + dt • G)‖ := norm_sub_le _ _
        _ ≤ C * dt ^ 2 + M ^ 2 * dt ^ 2 := add_le_add hB_loc hE_loc
        _ = K * dt ^ 2 := by ring
    have hB_norm : ‖Bop‖ ≤ Real.exp ((M + C * t) * dt) := by
      have hdt2 : C * dt ^ 2 ≤ C * t * dt := by
        have : C * dt ^ 2 = (C * dt) * dt := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdt_le_t hC_nonneg) hdt
      have h1 : ‖Bop‖ ≤ 1 + (M + C * t) * dt := by
        calc
          ‖Bop‖ = ‖(1 + dt • G) + (Bop - (1 + dt • G))‖ := by congr 1; abel
          _ ≤ ‖1 + dt • G‖ + ‖Bop - (1 + dt • G)‖ := norm_add_le _ _
          _ ≤ (‖(1 : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ)‖ + ‖dt • G‖) + C * dt ^ 2 :=
              add_le_add (norm_add_le _ _) hB_loc
          _ ≤ (1 + dt * M) + C * dt ^ 2 := by
              rw [norm_smul, Real.norm_of_nonneg hdt]; linarith
          _ ≤ 1 + (M + C * t) * dt := by linarith
      linarith [Real.add_one_le_exp ((M + C * t) * dt)]
    have hE_norm : ‖Eop‖ ≤ Real.exp ((M + C * t) * dt) := by
      have h1 : ‖Eop‖ ≤ Real.exp (‖dt • G‖) := norm_exp_le_real_exp_norm h1op _
      rw [norm_smul, Real.norm_of_nonneg hdt] at h1
      have hle_exp : dt * M ≤ (M + C * t) * dt := by
        have : 0 ≤ C * t * dt := by positivity
        linarith
      exact h1.trans (Real.exp_le_exp.2 hle_exp)
    set r : ℝ := Real.exp ((M + C * t) * dt)
    have hr_nonneg : 0 ≤ r := Real.exp_nonneg _
    have hpow_diff : ‖Bop ^ S - Eop ^ S‖ ≤ (S : ℝ) * (r ^ (S - 1) * (K * dt ^ 2)) := by
      rw [pow_sub_pow_eq_sum Bop Eop S]
      calc
        ‖∑ j ∈ Finset.range S, Bop ^ j * (Bop - Eop) * Eop ^ (S - 1 - j)‖
            ≤ ∑ j ∈ Finset.range S, ‖Bop ^ j * (Bop - Eop) * Eop ^ (S - 1 - j)‖ :=
              norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.range S, r ^ (S - 1) * (K * dt ^ 2) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjlt : j < S := Finset.mem_range.1 hj
            have hBj : ‖Bop ^ j‖ ≤ r ^ j := by
              rcases j with _ | j
              · simpa only [pow_zero] using h1op
              · exact (norm_pow_le' Bop (Nat.succ_pos j)).trans
                  (pow_le_pow_left₀ (norm_nonneg _) hB_norm _)
            have hEj : ‖Eop ^ (S - 1 - j)‖ ≤ r ^ (S - 1 - j) := by
              cases h : S - 1 - j with
              | zero => simpa only [pow_zero] using h1op
              | succ m =>
                exact (norm_pow_le' Eop (Nat.succ_pos m)).trans
                  (pow_le_pow_left₀ (norm_nonneg _) hE_norm _)
            have hexp : r ^ j * r ^ (S - 1 - j) = r ^ (S - 1) := by
              rw [← pow_add, Nat.add_sub_of_le (by omega : j ≤ S - 1)]
            calc
              ‖Bop ^ j * (Bop - Eop) * Eop ^ (S - 1 - j)‖
                  ≤ ‖Bop ^ j * (Bop - Eop)‖ * ‖Eop ^ (S - 1 - j)‖ := norm_mul_le _ _
              _ ≤ (‖Bop ^ j‖ * ‖Bop - Eop‖) * ‖Eop ^ (S - 1 - j)‖ :=
                  mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
              _ ≤ (r ^ j * (K * dt ^ 2)) * r ^ (S - 1 - j) :=
                  mul_le_mul
                    (mul_le_mul hBj hBE (norm_nonneg _) (pow_nonneg hr_nonneg _))
                    hEj (norm_nonneg _) (by positivity)
              _ = (r ^ j * r ^ (S - 1 - j)) * (K * dt ^ 2) := by ring
              _ = r ^ (S - 1) * (K * dt ^ 2) := by rw [hexp]
        _ = (S : ℝ) * (r ^ (S - 1) * (K * dt ^ 2)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hrS : r ^ (S - 1) ≤ Real.exp ((M + C * t) * t) := by
      have h1 : r ^ (S - 1) ≤ r ^ S := by
        have hr1 : 1 ≤ r := Real.one_le_exp (by positivity)
        exact pow_le_pow_right₀ hr1 (Nat.sub_le S 1)
      have h2 : r ^ S = Real.exp ((M + C * t) * t) := by
        rw [← Real.exp_nat_mul]
        congr 1
        dsimp [dt]
        field_simp [ne_of_gt hSpos]
      exact h1.trans_eq h2
    rw [hB_iter, hE_iter, ← sub_apply]
    calc
      ‖(Bop ^ S - Eop ^ S) ρ₀‖ ≤ ‖Bop ^ S - Eop ^ S‖ * ‖ρ₀‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ ((S : ℝ) * (r ^ (S - 1) * (K * dt ^ 2))) * ‖ρ₀‖ :=
        mul_le_mul_of_nonneg_right hpow_diff (norm_nonneg _)
      _ ≤ ((S : ℝ) * (Real.exp ((M + C * t) * t) * (K * dt ^ 2))) * ‖ρ₀‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hrS (by positivity)) (le_of_lt hSpos))
          (norm_nonneg _)
      _ = (K * t ^ 2 * Real.exp ((M + C * t) * t) * ‖ρ₀‖) / S := by
        dsimp [dt]
        field_simp [ne_of_gt hSpos]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set constVal : ℝ := K * t ^ 2 * Real.exp ((M + C * t) * t) * ‖ρ₀‖
  have hlim : Tendsto (fun S : ℕ => constVal / (S : ℝ)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun S : ℕ => ((S : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds (x := constVal)).mul hinv
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [Filter.eventually_ge_atTop N0] with S hS
  exact hbound S hS

end EulerKrausCorrespondence

end Papers.arxiv_2101_05287
