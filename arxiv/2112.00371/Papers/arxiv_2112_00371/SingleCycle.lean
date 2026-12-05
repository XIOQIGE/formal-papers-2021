module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia Belluccini, Martín López-García,
   Grant Lythe, Carmen Molina-París, "A multi-stage model of cell proliferation and death:
   tracking cell divisions with Erlang distributions", arXiv:2112.00371 (v1),
   https://arxiv.org/abs/2112.00371. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.ZeroLEOne
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Data.Nat.ModEq
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Multi-Stage Model of Cell Division and Death (Single-Cycle Dynamics)

Formalizes Section 2 and Section 2.1 of
Belluccini, López-García, Lythe, and Molina-París (`arXiv:2112.00371v1`), describing a cell cycle
partitioned into $N$ sequential stages with stage-dependent birth rates $\lambda^{(j)}$ and a
constant per-capita death rate $\mu$.

## Main declarations

- `phaseTypeSubgenerator`, `initialStageVec`,
  `multiStageGenerator_eq_phaseTypeSubgenerator_transpose`,
  `stageMean_zero_eq_smul_initialStageVec`: continuous phase-type sub-generator matrix
  $\mathbf{T}$ and initial distribution $\boldsymbol{\tau} = (1, 0, \dots, 0)$ (Figure 1),
  connected directly to `multiStageGenerator` and `stageMean 0`.
- `multiStageGenerator`, `IsMultiStageODESol`: generator matrix and componentwise ODE system
  for expected stage populations $M_j(t)$.
- `IsIdenticalRateODESol`, `rescaledStage`, `IsRescaledStageODESol`: identical-rate ODE system
  and rescaling $m_j(t) = e^{(\lambda + \mu)t} M_j(t)$.
- `rescaledStage_iteratedDeriv_last`: higher-order ODE reduction
  $\frac{d^N m_N}{dt^N} = 2 \lambda^N m_N$.
- `nthRootOfUnity`, `stageMeanComplex`, `stageMean`, `stageMeanComplex_im_eq_zero`,
  `ofReal_stageMean`, `stageMean_zero`, `stageMean_isIdenticalRateODESol`,
  `eq_stageMean_of_isIdenticalRateODESol`: closed-form analytical solution $M_j(t)$ via $N$-th roots
  of unity, together with reality, initial conditions, ODE satisfaction, and
  global uniqueness.
- `totalMean`, `totalMean_eq_rootSum`, `hasDerivAt_totalMean`: expected total cell population
  $M(t) = \sum_{j=1}^N M_j(t)$ and its ODE.

## Source correspondence

- Figure 1: `phaseTypeSubgenerator`, `initialStageVec`,
  `multiStageGenerator_eq_phaseTypeSubgenerator_transpose`,
  `stageMean_zero_eq_smul_initialStageVec`.
- Eq.: `multiStageGenerator`, `IsMultiStageODESol`,
  `hasDerivAt_multiStageGenerator_iff_isMultiStageODESol`.
- Eq.: `IsIdenticalRateODESol`.
- Eq.: `rescaledStage`, `IsRescaledStageODESol`,
  `isIdenticalRateODESol_iff_rescaled`.
- Eqs.,:
  `rescaledStage_iteratedDeriv_last`.
- Eq.: `stageMean`, `stageMean_zero`, `stageMean_isIdenticalRateODESol`,
  `eq_stageMean_of_isIdenticalRateODESol`.
- Eqs.,: `totalMean`,
  `totalMean_eq_rootSum`, `hasDerivAt_totalMean`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_00371

open Complex Finset

/-- Continuous phase-type sub-generator matrix $\mathbf{T}$ of size $N \times N$ for the
division clock with stage birth rates $\lambda^{(1)}, \dots, \lambda^{(N)}$ (Figure 1). -/
def phaseTypeSubgenerator {N : ℕ} (lam : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i = j then -lam i else if j.1 = i.1 + 1 then lam i else 0

lemma phaseTypeSubgenerator_apply {N : ℕ} (lam : Fin N → ℝ) (i j : Fin N) :
    phaseTypeSubgenerator lam i j =
      if i = j then -lam i else if j.1 = i.1 + 1 then lam i else 0 := by
  unfold phaseTypeSubgenerator; rfl

/-- Initial stage probability vector $\boldsymbol{\tau} = (1, 0, \dots, 0)$ (Figure 1). -/
def initialStageVec (N : ℕ) : Fin N → ℝ :=
  fun i ↦ if i.1 = 0 then 1 else 0

@[simp]
lemma initialStageVec_apply (N : ℕ) (i : Fin N) :
    initialStageVec N i = if i.1 = 0 then 1 else 0 := by
  unfold initialStageVec; rfl

/-- Generator matrix of size $N \times N$ governing the mean stage populations $M_j(t)$
with stage birth rates $\lambda^{(1)}, \dots, \lambda^{(N)}$ and death rate $\mu$. -/
def multiStageGenerator {N : ℕ} (lam : Fin N → ℝ) (mu : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    (if i.1 = 0 ∧ j.1 + 1 = N then 2 * lam j else 0) +
      (if i.1 = j.1 + 1 then lam j else 0) -
      (if i = j then lam i + mu else 0)

lemma multiStageGenerator_apply {N : ℕ} (lam : Fin N → ℝ) (mu : ℝ) (i j : Fin N) :
    multiStageGenerator lam mu i j =
      (if i.1 = 0 ∧ j.1 + 1 = N then 2 * lam j else 0) +
        (if i.1 = j.1 + 1 then lam j else 0) -
        (if i = j then lam i + mu else 0) := by
  unfold multiStageGenerator; rfl

/-- Componentwise differential equation system for the mean number of cells $M_j(t)$ in stage
$j \in \{1, \dots, N\}$. -/
def IsMultiStageODESol {N : ℕ} (lam : Fin N → ℝ) (mu : ℝ) (M : ℝ → Fin N → ℝ) : Prop :=
  ∀ (t : ℝ) (j : Fin N),
    HasDerivAt (fun s ↦ M s j)
      (if hj : j.1 = 0 then
        2 * lam ⟨N - 1, Nat.sub_lt (Fin.pos j) zero_lt_one⟩ *
          M t ⟨N - 1, Nat.sub_lt (Fin.pos j) zero_lt_one⟩ - (lam j + mu) * M t j
      else
        lam ⟨j.1 - 1, by omega⟩ * M t ⟨j.1 - 1, by omega⟩ - (lam j + mu) * M t j) t

lemma multiStageGenerator_mulVec {N : ℕ} (lam : Fin N → ℝ) (mu : ℝ) (v : Fin N → ℝ) (j : Fin N) :
    Matrix.mulVec (multiStageGenerator lam mu) v j =
      if hj : j.1 = 0 then
        2 * lam ⟨N - 1, Nat.sub_lt (Fin.pos j) zero_lt_one⟩ *
          v ⟨N - 1, Nat.sub_lt (Fin.pos j) zero_lt_one⟩ - (lam j + mu) * v j
      else
        lam ⟨j.1 - 1, by omega⟩ * v ⟨j.1 - 1, by omega⟩ - (lam j + mu) * v j := by
  simp only [Matrix.mulVec, dotProduct, multiStageGenerator_apply]
  have hN : 0 < N := Fin.pos j
  have hsum3 : (∑ x : Fin N, (if j = x then lam x + mu else 0) * v x) =
      (lam j + mu) * v j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    simp only [↓reduceIte, add_eq_left]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hne : j ≠ x := Ne.symm (Finset.mem_erase.mp hx).1
    simp [hne]
  have hsum3' : ∑ x : Fin N, (if j = x then lam j + mu else 0) * v x = (lam j + mu) * v j := by
    rw [← hsum3]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases h : j = x
    · subst h; rfl
    · simp [h]
  by_cases hj : j.1 = 0
  · simp only [hj, ↓reduceDIte, true_and]
    have hsum_eq : (∑ x : Fin N,
        (((if x.1 + 1 = N then 2 * lam x else 0) +
          (if (0 : ℕ) = x.1 + 1 then lam x else 0)) -
          (if j = x then lam j + mu else 0)) * v x) =
        ∑ x : Fin N,
          ((if x.1 + 1 = N then 2 * lam x else 0) * v x -
            (if j = x then lam j + mu else 0) * v x) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have h0 : (if (0 : ℕ) = x.1 + 1 then lam x else 0) = 0 := by simp
      rw [h0, add_zero, sub_mul]
    rw [hsum_eq, Finset.sum_sub_distrib, hsum3']
    congr 1
    let last : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
    have hlast : last.1 + 1 = N := Nat.sub_add_cancel hN
    simp only [hlast, ↓reduceIte]
    rw [add_eq_left]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hne : x.1 + 1 ≠ N := by
      intro h; apply (Finset.mem_erase.mp hx).1; ext; simp [last]; omega
    simp [hne]
  · simp only [hj, ↓reduceDIte, false_and, ↓reduceIte, zero_add]
    have hsum_eq : (∑ x : Fin N,
        ((if j.1 = x.1 + 1 then lam x else 0) - (if j = x then lam j + mu else 0)) * v x) =
        ∑ x : Fin N,
          ((if j.1 = x.1 + 1 then lam x else 0) * v x -
            (if j = x then lam j + mu else 0) * v x) :=
      Finset.sum_congr rfl fun x _ ↦ sub_mul _ _ _
    rw [hsum_eq, Finset.sum_sub_distrib, hsum3']
    congr 1
    let prev : Fin N := ⟨j.1 - 1, by omega⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ prev)]
    have hprev : j.1 = prev.1 + 1 := by simp [prev]; omega
    conv_lhs =>
      rw [hprev]
      simp only [↓reduceIte]
    rw [add_eq_left]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hne_val : prev.1 ≠ x.1 := Fin.ext_iff.ne.mp (Ne.symm (Finset.mem_erase.mp hx).1)
    simp [hne_val]

/-- The multi-stage generator matrix $\mathbf{A}$ equals the transpose of the phase-type
sub-generator $\mathbf{T}^\top$ minus $\mu \mathbf{I}$ plus the $2 \lambda^{(N)}$ daughter-cell
re-entry entry at $(0, N - 1)$ (Figure 1). -/
theorem multiStageGenerator_eq_phaseTypeSubgenerator_transpose {N : ℕ} (lam : Fin N → ℝ)
    (mu : ℝ) (i j : Fin N) :
    multiStageGenerator lam mu i j =
      (phaseTypeSubgenerator lam).transpose i j +
        (if i.1 = 0 ∧ j.1 + 1 = N then 2 * lam j else 0) -
        (if i = j then mu else 0) := by
  rw [multiStageGenerator_apply, Matrix.transpose_apply, phaseTypeSubgenerator_apply]
  by_cases hij : i = j
  · subst hij
    simp; ring
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte, sub_zero]
    by_cases h1 : i.1 = j.1 + 1 <;> simp [h1]

/-- Vector ODE $\frac{dM}{dt} = \mathbf{A} M(t)$ is equivalent to the componentwise system. -/
theorem hasDerivAt_multiStageGenerator_iff_isMultiStageODESol {N : ℕ} (lam : Fin N → ℝ)
    (mu : ℝ) (M : ℝ → Fin N → ℝ) :
    (∀ t : ℝ, HasDerivAt M (Matrix.mulVec (multiStageGenerator lam mu) (M t)) t) ↔
      IsMultiStageODESol lam mu M := by
  simp only [hasDerivAt_pi, multiStageGenerator_mulVec, IsMultiStageODESol]

/-- For $N = 1$, the multi-stage ODE reduces to the linear birth-death equation
$\frac{dM_1}{dt} = (\lambda^{(1)} - \mu) M_1(t)$ (Section 2.1). -/
theorem isMultiStageODESol_one_iff (lam : Fin 1 → ℝ) (mu : ℝ) (M : ℝ → Fin 1 → ℝ) :
    IsMultiStageODESol lam mu M ↔
      ∀ t : ℝ, HasDerivAt (fun s ↦ M s 0) ((lam 0 - mu) * M t 0) t := by
  constructor
  · intro h t
    have ht := h t 0
    simp only [Fin.val_zero, ↓reduceDIte, Nat.sub_self, Fin.zero_eta] at ht
    convert ht using 2
    ring
  · intro h t j
    fin_cases j
    simp only [Fin.zero_eta, ↓reduceDIte, Nat.sub_self]
    convert h t using 2
    ring

/-- Identical-rate multi-stage ODE system where $\lambda^{(j)} = \lambda$ for all
$j \in \{1, \dots, N\}$. -/
def IsIdenticalRateODESol {N : ℕ} (lam mu : ℝ) (M : ℝ → Fin N → ℝ) : Prop :=
  ∀ (t : ℝ) (j : Fin N),
    HasDerivAt (fun s ↦ M s j)
      (if hj : j.1 = 0 then
        2 * lam * M t ⟨N - 1, Nat.sub_lt (Fin.pos j) zero_lt_one⟩ - (lam + mu) * M t j
      else
        lam * M t ⟨j.1 - 1, by omega⟩ - (lam + mu) * M t j) t

lemma isIdenticalRateODESol_iff_multiStage {N : ℕ} (lam mu : ℝ) (M : ℝ → Fin N → ℝ) :
    IsIdenticalRateODESol lam mu M ↔ IsMultiStageODESol (fun _ ↦ lam) mu M :=
  Iff.rfl

/-- Componentwise characterization of `IsIdenticalRateODESol`. -/
theorem isIdenticalRateODESol_iff {N : ℕ} (lam mu : ℝ) (M : ℝ → Fin N → ℝ) :
    IsIdenticalRateODESol lam mu M ↔
      ∀ (t : ℝ) (j : Fin N),
        HasDerivAt (fun s ↦ M s j)
          (if hj : j.1 = 0 then
            2 * lam * M t ⟨N - 1, Nat.sub_lt (Fin.pos j) zero_lt_one⟩ - (lam + mu) * M t j
          else
            lam * M t ⟨j.1 - 1, by omega⟩ - (lam + mu) * M t j) t :=
  Iff.rfl

/-- Integrating-factor rescaling $m_j(t) = e^{(\lambda + \mu)t} M_j(t)$ (Section 2.1). -/
noncomputable def rescaledStage {N : ℕ} (lam mu : ℝ) (M : ℝ → Fin N → ℝ)
    (t : ℝ) (j : Fin N) : ℝ :=
  Real.exp ((lam + mu) * t) * M t j

lemma rescaledStage_def {N : ℕ} (lam mu : ℝ) (M : ℝ → Fin N → ℝ) (t : ℝ) (j : Fin N) :
    rescaledStage lam mu M t j = Real.exp ((lam + mu) * t) * M t j := by
  unfold rescaledStage; rfl

/-- Rescaled ODE system $\frac{dm_1}{dt} = 2\lambda m_N(t)$ and
$\frac{dm_j}{dt} = \lambda m_{j-1}(t)$ for $j \ge 2$. -/
def IsRescaledStageODESol {N : ℕ} (lam : ℝ) (m : ℝ → Fin N → ℝ) : Prop :=
  ∀ (t : ℝ) (j : Fin N),
    HasDerivAt (fun s ↦ m s j)
      (if hj : j.1 = 0 then
        2 * lam * m t ⟨N - 1, Nat.sub_lt (Fin.pos j) zero_lt_one⟩
      else
        lam * m t ⟨j.1 - 1, by omega⟩) t

/-- Componentwise characterization of `IsRescaledStageODESol`. -/
theorem isRescaledStageODESol_iff {N : ℕ} (lam : ℝ) (m : ℝ → Fin N → ℝ) :
    IsRescaledStageODESol lam m ↔
      ∀ (t : ℝ) (j : Fin N),
        HasDerivAt (fun s ↦ m s j)
          (if hj : j.1 = 0 then
            2 * lam * m t ⟨N - 1, Nat.sub_lt (Fin.pos j) zero_lt_one⟩
          else
            lam * m t ⟨j.1 - 1, by omega⟩) t :=
  Iff.rfl

/-- Equivalence between the identical-rate system and the
rescaled system. -/
theorem isIdenticalRateODESol_iff_rescaled {N : ℕ} (lam mu : ℝ) (M : ℝ → Fin N → ℝ) :
    IsIdenticalRateODESol lam mu M ↔ IsRescaledStageODESol lam (rescaledStage lam mu M) := by
  constructor
  · intro hM t j
    have h1 : HasDerivAt (fun s ↦ Real.exp ((lam + mu) * s))
        (Real.exp ((lam + mu) * t) * (lam + mu)) t := by
      simpa using ((hasDerivAt_id t).const_mul (lam + mu)).exp
    have h2 := hM t j
    have hprod := h1.mul h2
    have hfun : (fun s ↦ rescaledStage lam mu M s j) =
        (fun s ↦ Real.exp ((lam + mu) * s)) * (fun s ↦ M s j) := by
      ext s; simp [rescaledStage_def]
    rw [hfun]
    by_cases hj : j.1 = 0
    · simp only [hj, ↓reduceDIte] at hprod ⊢
      convert hprod using 1
      simp only [rescaledStage_def]
      ring
    · simp only [hj, ↓reduceDIte] at hprod ⊢
      convert hprod using 1
      simp only [rescaledStage_def]
      ring
  · intro hm t j
    have heq : (fun s ↦ M s j) =
        (fun s ↦ Real.exp (-((lam + mu) * s))) * (fun s ↦ rescaledStage lam mu M s j) := by
      ext s
      simp only [Pi.mul_apply, rescaledStage_def, ← mul_assoc, ← Real.exp_add,
        neg_add_cancel, Real.exp_zero, one_mul]
    rw [heq]
    have h1 : HasDerivAt (fun s ↦ Real.exp (-((lam + mu) * s)))
        (Real.exp (-((lam + mu) * t)) * (-(lam + mu))) t := by
      simpa using (((hasDerivAt_id t).const_mul (lam + mu)).neg).exp
    have h2 := hm t j
    have hprod := h1.mul h2
    have hcancel : ∀ k : Fin N,
        Real.exp (-((lam + mu) * t)) * rescaledStage lam mu M t k = M t k := by
      intro k
      simp only [rescaledStage_def, ← mul_assoc, ← Real.exp_add, neg_add_cancel,
        Real.exp_zero, one_mul]
    by_cases hj : j.1 = 0
    · simp only [hj, ↓reduceDIte] at hprod ⊢
      convert hprod using 1
      have hc1 := hcancel j
      have hc2 := hcancel ⟨N - 1, Nat.sub_lt (Fin.pos j) zero_lt_one⟩
      calc 2 * lam * M t ⟨N - 1, Nat.sub_lt (Fin.pos j) zero_lt_one⟩ - (lam + mu) * M t j
          = 2 * lam * (Real.exp (-((lam + mu) * t)) *
              rescaledStage lam mu M t ⟨N - 1, Nat.sub_lt (Fin.pos j) zero_lt_one⟩) -
            (lam + mu) * (Real.exp (-((lam + mu) * t)) * rescaledStage lam mu M t j) := by
              rw [hc1, hc2]
        _ = Real.exp (-((lam + mu) * t)) * -(lam + mu) * rescaledStage lam mu M t j +
            Real.exp (-((lam + mu) * t)) *
              (2 * lam * rescaledStage lam mu M t ⟨N - 1, Nat.sub_lt (Fin.pos j) zero_lt_one⟩) := by
              ring
    · simp only [hj, ↓reduceDIte] at hprod ⊢
      convert hprod using 1
      have hc1 := hcancel j
      have hc2 := hcancel ⟨j.1 - 1, by omega⟩
      calc lam * M t ⟨j.1 - 1, by omega⟩ - (lam + mu) * M t j
          = lam * (Real.exp (-((lam + mu) * t)) *
              rescaledStage lam mu M t ⟨j.1 - 1, by omega⟩) -
            (lam + mu) * (Real.exp (-((lam + mu) * t)) * rescaledStage lam mu M t j) := by
              rw [hc1, hc2]
        _ = Real.exp (-((lam + mu) * t)) * -(lam + mu) * rescaledStage lam mu M t j +
            Real.exp (-((lam + mu) * t)) *
              (lam * rescaledStage lam mu M t ⟨j.1 - 1, by omega⟩) := by
              ring

/-- Higher-order ODE reduction for the last stage $m_N(t)$:
$\frac{d^k m_N}{dt^k} = \lambda^k m_{N-k}(t)$ for $k < N$ and
$\frac{d^N m_N}{dt^N} = 2\lambda^N m_N(t)$. -/
theorem rescaledStage_iteratedDeriv_last {N : ℕ} (hN : 0 < N) {lam : ℝ} {m : ℝ → Fin N → ℝ}
    (hm : IsRescaledStageODESol lam m) :
    (∀ k (hk : k < N) (t : ℝ),
      iteratedDeriv k (fun s ↦ m s ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) t =
        lam ^ k * m t ⟨N - 1 - k, by omega⟩) ∧
    (∀ t : ℝ,
      iteratedDeriv N (fun s ↦ m s ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) t =
        2 * lam ^ N * m t ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) := by
  have hpart1 : ∀ k (hk : k < N) (t : ℝ),
      iteratedDeriv k (fun s ↦ m s ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) t =
        lam ^ k * m t ⟨N - 1 - k, by omega⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk t
      simp
    | succ k ih =>
      intro hk t
      rw [iteratedDeriv_succ]
      have hfun : iteratedDeriv k (fun s ↦ m s ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) =
          fun s ↦ lam ^ k * m s ⟨N - 1 - k, by omega⟩ := by
        ext s; exact ih (by omega) s
      rw [hfun]
      have hj0 : (N - 1 - k) ≠ 0 := by omega
      have hder := hm t ⟨N - 1 - k, by omega⟩
      simp only [hj0, ↓reduceDIte] at hder
      have hder' : HasDerivAt (fun s ↦ lam ^ k * m s ⟨N - 1 - k, by omega⟩)
          (lam ^ (k + 1) * m t ⟨N - 1 - (k + 1), by omega⟩) t := by
        convert hder.const_mul (lam ^ k) using 1
        have hidx : (⟨N - 1 - k - 1, by omega⟩ : Fin N) =
            ⟨N - 1 - (k + 1), by omega⟩ := by ext; simp; omega
        rw [hidx]
        ring
      exact hder'.deriv
  refine ⟨hpart1, fun t ↦ ?_⟩
  have hN_eq : N = (N - 1) + 1 := (Nat.sub_add_cancel hN).symm
  have hstep : iteratedDeriv N (fun s ↦ m s ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) t =
      iteratedDeriv ((N - 1) + 1) (fun s ↦ m s ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) t := by
    congr 1
  rw [hstep, iteratedDeriv_succ]
  have hfun : iteratedDeriv (N - 1) (fun s ↦ m s ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) =
      fun s ↦ lam ^ (N - 1) * m s ⟨0, hN⟩ := by
    ext s
    have h0 := hpart1 (N - 1) (Nat.sub_lt hN zero_lt_one) s
    have hidx : (⟨N - 1 - (N - 1), by omega⟩ : Fin N) = ⟨0, hN⟩ := by ext; simp
    rwa [hidx] at h0
  rw [hfun]
  have hder := hm t ⟨0, hN⟩
  simp only [↓reduceDIte] at hder
  have hder' : HasDerivAt (fun s ↦ lam ^ (N - 1) * m s ⟨0, hN⟩)
      (2 * lam ^ ((N - 1) + 1) * m t ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) t := by
    convert hder.const_mul (lam ^ (N - 1)) using 1
    ring
  rw [hder'.deriv, ← hN_eq]

/-- Principal $N$-th root of unity $z = e^{2\pi i / N}$. -/
noncomputable def nthRootOfUnity (N : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))

lemma nthRootOfUnity_def (N : ℕ) :
    nthRootOfUnity N = Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) := by
  unfold nthRootOfUnity; rfl

lemma isPrimitiveRoot_nthRootOfUnity {N : ℕ} (hN : N ≠ 0) :
    IsPrimitiveRoot (nthRootOfUnity N) N :=
  Complex.isPrimitiveRoot_exp N hN

lemma nthRootOfUnity_pow_nat {N : ℕ} (hN : N ≠ 0) :
    nthRootOfUnity N ^ N = 1 :=
  (isPrimitiveRoot_nthRootOfUnity hN).pow_eq_one

lemma star_nthRootOfUnity_pow {N : ℕ} (hN : N ≠ 0) (k : ℕ) :
    star (nthRootOfUnity N ^ k) = nthRootOfUnity N ^ (N - k % N) := by
  have hprim := isPrimitiveRoot_nthRootOfUnity hN
  rw [star_pow, Complex.star_def]
  have hconj : starRingEnd ℂ (nthRootOfUnity N) = (nthRootOfUnity N)⁻¹ := by
    rw [nthRootOfUnity_def, ← Complex.exp_conj]
    have harg : starRingEnd ℂ (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ)) =
        -(2 * (Real.pi : ℂ) * Complex.I / (N : ℂ)) := by
      simp [div_eq_mul_inv, Complex.conj_ofNat]
    rw [harg, Complex.exp_neg]
  rw [hconj, inv_pow, ← pow_mod_orderOf]
  have hord : orderOf (nthRootOfUnity N) = N := hprim.eq_orderOf.symm
  rw [hord]
  have hlt : k % N < N := Nat.mod_lt k (Nat.pos_of_ne_zero hN)
  have hpow : nthRootOfUnity N ^ (k % N) * nthRootOfUnity N ^ (N - k % N) = 1 := by
    rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
    exact nthRootOfUnity_pow_nat hN
  exact inv_eq_of_mul_eq_one_right hpow

/-- Complex form of the closed-form solution $M_j(t)$ for stage $j$. -/
noncomputable def stageMeanComplex (N : ℕ) (C0 lam mu t : ℝ) (j : Fin N) : ℂ :=
  (((2 : ℝ) ^ (-((j.1 : ℝ) / (N : ℝ))) * C0 / (N : ℝ) : ℝ) : ℂ) *
    ∑ k ∈ Finset.range N,
      nthRootOfUnity N ^ (-(j.1 : ℤ) * (k : ℤ)) *
        Complex.exp
          ((((((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) : ℝ) : ℂ) * nthRootOfUnity N ^ k - 1) *
              (lam : ℂ) - (mu : ℂ)) * (t : ℂ))

/-- Closed-form analytical solution $M_j(t)$ for the expected number of cells in stage
$j \in \{1, \dots, N\}$ under identical birth rates $\lambda$ and death rate $\mu$. -/
noncomputable def stageMean (N : ℕ) (C0 lam mu t : ℝ) (j : Fin N) : ℝ :=
  (stageMeanComplex N C0 lam mu t j).re

lemma stageMean_def (N : ℕ) (C0 lam mu t : ℝ) (j : Fin N) :
    stageMean N C0 lam mu t j = (stageMeanComplex N C0 lam mu t j).re := by
  unfold stageMean; rfl

private lemma stageMeanComplex_term_conj {N : ℕ} (hN : 0 < N) (lam mu t : ℝ) (j : Fin N)
    {k : ℕ} (hk2 : k < N) :
    starRingEnd ℂ
      (nthRootOfUnity N ^ (-(j.1 : ℤ) * (k : ℤ)) *
        Complex.exp
          ((((((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) : ℝ) : ℂ) * nthRootOfUnity N ^ k - 1) *
              (lam : ℂ) - (mu : ℂ)) * (t : ℂ))) =
    nthRootOfUnity N ^ (-(j.1 : ℤ) * ((N - k : ℕ) : ℤ)) *
      Complex.exp
        ((((((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) : ℝ) : ℂ) * nthRootOfUnity N ^ (N - k) - 1) *
            (lam : ℂ) - (mu : ℂ)) * (t : ℂ)) := by
  have hN0 : N ≠ 0 := Nat.ne_of_gt hN
  have hmod : k % N = k := Nat.mod_eq_of_lt hk2
  have hstar_pow : starRingEnd ℂ (nthRootOfUnity N ^ k) = nthRootOfUnity N ^ (N - k) := by
    have hs := star_nthRootOfUnity_pow hN0 k
    rwa [hmod, Complex.star_def] at hs
  have hzpow : starRingEnd ℂ (nthRootOfUnity N ^ (-(j.1 : ℤ) * (k : ℤ))) =
      nthRootOfUnity N ^ (-(j.1 : ℤ) * ((N - k : ℕ) : ℤ)) := by
    have h1 : (-(j.1 : ℤ) * (k : ℤ)) = -((j.1 * k : ℕ) : ℤ) := by push_cast; ring
    have h2 : (-(j.1 : ℤ) * ((N - k : ℕ) : ℤ)) = -((j.1 * (N - k) : ℕ) : ℤ) := by
      push_cast; ring
    rw [h1, h2, _root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast, map_inv₀,
      ← Complex.star_def, star_nthRootOfUnity_pow hN0]
    have hle : (j.1 * k) % N ≤ N := le_of_lt (Nat.mod_lt _ hN)
    have hmodeq : (N - (j.1 * k) % N) + (j.1 * k) % N ≡ j.1 * (N - k) + j.1 * k [MOD N] := by
      rw [Nat.sub_add_cancel hle, ← Nat.mul_add, Nat.add_comm (N - k) k,
        Nat.add_sub_of_le (le_of_lt hk2)]
      exact (Nat.modEq_zero_iff_dvd.mpr dvd_rfl).trans
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left N j.1)).symm
    have hmod' : (N - (j.1 * k) % N) % N = (j.1 * (N - k)) % N :=
      Nat.ModEq.add_right_cancel' ((j.1 * k) % N)
        (hmodeq.trans (Nat.ModEq.add_left _ (Nat.mod_modEq _ _).symm))
    have hpow_eq : ∀ a b : ℕ, a % N = b % N → nthRootOfUnity N ^ a = nthRootOfUnity N ^ b := by
      intro a b hab
      have hord : orderOf (nthRootOfUnity N) = N :=
        (isPrimitiveRoot_nthRootOfUnity hN0).eq_orderOf.symm
      rw [← pow_mod_orderOf (nthRootOfUnity N) a, ← pow_mod_orderOf (nthRootOfUnity N) b,
        hord, hab]
    congr 1
    exact hpow_eq _ _ hmod'
  rw [map_mul, hzpow, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_sub, map_one, Complex.conj_ofReal, hstar_pow]

/-- The complex series in `stageMeanComplex` has vanishing imaginary part, so `stageMean`
coincides with `stageMeanComplex` without taking real parts. -/
theorem stageMeanComplex_im_eq_zero {N : ℕ} (hN : 0 < N) (C0 lam mu t : ℝ) (j : Fin N) :
    (stageMeanComplex N C0 lam mu t j).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  simp only [stageMeanComplex, map_mul, Complex.conj_ofReal]
  congr 1
  have hsplit : Finset.range N = insert 0 (Finset.Ico 1 N) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hsplit, Finset.sum_insert (by simp), map_add]
  congr 1
  · simp [← Complex.exp_conj]
  · rw [map_sum]
    refine Finset.sum_bij (fun k _ ↦ N - k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Ico] at hk ⊢
      omega
    · intro k1 hk1 k2 hk2 h
      simp only [Finset.mem_Ico] at hk1 hk2
      omega
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      refine ⟨N - k, ?_, by omega⟩
      simp only [Finset.mem_Ico]
      omega
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      exact stageMeanComplex_term_conj hN lam mu t j hk.2

@[simp]
theorem ofReal_stageMean {N : ℕ} (hN : 0 < N) (C0 lam mu t : ℝ) (j : Fin N) :
    (stageMean N C0 lam mu t j : ℂ) = stageMeanComplex N C0 lam mu t j := by
  apply Complex.ext
  · rfl
  · simp [stageMeanComplex_im_eq_zero hN]

/-- Initial condition at $t = 0$: $M_1(0) = C_0$ and $M_j(0) = 0$ for $j \ge 2$. -/
theorem stageMean_zero {N : ℕ} (hN : 0 < N) (C0 lam mu : ℝ) (j : Fin N) :
    stageMean N C0 lam mu 0 j = if j.1 = 0 then C0 else 0 := by
  have hN0 : N ≠ 0 := Nat.ne_of_gt hN
  rw [stageMean_def, stageMeanComplex]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  by_cases hj : j.1 = 0
  · simp only [hj, Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, one_mul, zero_mul,
      zpow_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, ↓reduceIte]
    have hNreal : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
    calc (((C0 / (N : ℝ) : ℝ) : ℂ) * (N : ℂ)).re
        = (C0 / (N : ℝ)) * (N : ℝ) := by simp
      _ = C0 := div_mul_cancel₀ C0 hNreal
  · simp only [hj, ↓reduceIte]
    have hsum : (∑ k ∈ Finset.range N, nthRootOfUnity N ^ (-(j.1 : ℤ) * (k : ℤ))) = 0 := by
      let q : ℂ := nthRootOfUnity N ^ (-(j.1 : ℤ))
      have hrew : ∀ k : ℕ, nthRootOfUnity N ^ (-(j.1 : ℤ) * (k : ℤ)) = q ^ k := by
        intro k
        dsimp [q]
        rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm]
      simp_rw [hrew]
      have hroot : IsPrimitiveRoot (nthRootOfUnity N) N := isPrimitiveRoot_nthRootOfUnity hN0
      have hne1 : q ≠ 1 := by
        intro heq
        dsimp [q] at heq
        have h1 : (-(j.1 : ℤ)) = -((j.1 : ℕ) : ℤ) := by ring
        rw [h1, _root_.zpow_neg, zpow_natCast, inv_eq_one] at heq
        have hdvd := hroot.dvd_of_pow_eq_one j.1 heq
        exact hj (Nat.eq_zero_of_dvd_of_lt hdvd j.2)
      have hpowN : q ^ N = 1 := by
        dsimp [q]
        rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast,
          hroot.pow_eq_one, one_zpow]
      have hgeom := geom_sum_mul q N
      rw [hpowN, sub_self, mul_eq_zero] at hgeom
      exact hgeom.resolve_right (sub_ne_zero.mpr hne1)
    rw [hsum, mul_zero, Complex.zero_re]

/-- At $t = 0$, the stage population vector equals $C_0 \boldsymbol{\tau}$ (`initialStageVec`). -/
theorem stageMean_zero_eq_smul_initialStageVec {N : ℕ} (hN : 0 < N) (C0 lam mu : ℝ) :
    stageMean N C0 lam mu 0 = C0 • initialStageVec N := by
  ext j
  rw [stageMean_zero hN, Pi.smul_apply, initialStageVec_apply, smul_eq_mul]
  split_ifs <;> ring

private lemma stageMeanComplex_hasDerivAt (N : ℕ) (C0 lam mu t : ℝ) (j : Fin N) :
    HasDerivAt (fun s ↦ stageMeanComplex N C0 lam mu s j)
      ((((2 : ℝ) ^ (-((j.1 : ℝ) / (N : ℝ))) * C0 / (N : ℝ) : ℝ) : ℂ) *
        ∑ k ∈ Finset.range N,
          nthRootOfUnity N ^ (-(j.1 : ℤ) * (k : ℤ)) *
            (Complex.exp
              ((((((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) : ℝ) : ℂ) * nthRootOfUnity N ^ k - 1) *
                  (lam : ℂ) - (mu : ℂ)) * (t : ℂ)) *
              ((((((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) : ℝ) : ℂ) * nthRootOfUnity N ^ k - 1) *
                  (lam : ℂ) - (mu : ℂ))))) t := by
  unfold stageMeanComplex
  apply HasDerivAt.const_mul
  refine HasDerivAt.fun_sum fun k _ ↦ ?_
  apply HasDerivAt.const_mul
  have hlin : HasDerivAt
      (fun s : ℝ ↦
        ((((((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) : ℝ) : ℂ) * nthRootOfUnity N ^ k - 1) *
            (lam : ℂ) - (mu : ℂ)) * (s : ℂ)))
      ((((((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) : ℝ) : ℂ) * nthRootOfUnity N ^ k - 1) *
          (lam : ℂ) - (mu : ℂ)) * 1) t := by
    exact (Complex.ofRealCLM.hasDerivAt).const_mul _
  simpa using hlin.cexp

/-- Closed-form `stageMean` satisfies the identical-rate ODE system for all $t \in \mathbb{R}$. -/
theorem stageMean_isIdenticalRateODESol {N : ℕ} (hN : 0 < N) (C0 lam mu : ℝ) :
    IsIdenticalRateODESol lam mu (stageMean N C0 lam mu) := by
  intro t j
  have hN0 : N ≠ 0 := Nat.ne_of_gt hN
  have hderivC := stageMeanComplex_hasDerivAt N C0 lam mu t j
  have hderivR : HasDerivAt (fun s ↦ stageMean N C0 lam mu s j)
      ((((2 : ℝ) ^ (-((j.1 : ℝ) / (N : ℝ))) * C0 / (N : ℝ) : ℝ) : ℂ) *
        ∑ k ∈ Finset.range N,
          nthRootOfUnity N ^ (-(j.1 : ℤ) * (k : ℤ)) *
            (Complex.exp
              ((((((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) : ℝ) : ℂ) * nthRootOfUnity N ^ k - 1) *
                  (lam : ℂ) - (mu : ℂ)) * (t : ℂ)) *
              ((((((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) : ℝ) : ℂ) * nthRootOfUnity N ^ k - 1) *
                  (lam : ℂ) - (mu : ℂ))))).re t := by
    have hcomp := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hderivC
    exact hcomp
  have hrel :
      ((((2 : ℝ) ^ (-((j.1 : ℝ) / (N : ℝ))) * C0 / (N : ℝ) : ℝ) : ℂ) *
        ∑ k ∈ Finset.range N,
          nthRootOfUnity N ^ (-(j.1 : ℤ) * (k : ℤ)) *
            (Complex.exp
              ((((((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) : ℝ) : ℂ) * nthRootOfUnity N ^ k - 1) *
                  (lam : ℂ) - (mu : ℂ)) * (t : ℂ)) *
              ((((((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) : ℝ) : ℂ) * nthRootOfUnity N ^ k - 1) *
                  (lam : ℂ) - (mu : ℂ))))) =
      if hj : j.1 = 0 then
        ((2 * lam * stageMean N C0 lam mu t ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ -
          (lam + mu) * stageMean N C0 lam mu t j : ℝ) : ℂ)
      else
        ((lam * stageMean N C0 lam mu t ⟨j.1 - 1, by omega⟩ -
          (lam + mu) * stageMean N C0 lam mu t j : ℝ) : ℂ) := by
    have hrpow : ∀ (a b : ℝ), ((2 : ℝ) ^ a * (2 : ℝ) ^ b : ℝ) = (2 : ℝ) ^ (a + b) := fun a b ↦
      (Real.rpow_add two_pos a b).symm
    by_cases hj : j.1 = 0
    · simp only [hj, ↓reduceDIte, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_add,
        Complex.ofReal_ofNat, ofReal_stageMean hN, stageMeanComplex, Nat.cast_zero, neg_zero,
        zero_div]
      have hcoeff : 2 * ((2 : ℝ) ^ (-(((N - 1 : ℕ) : ℝ) / (N : ℝ))) * C0 / (N : ℝ)) =
          ((2 : ℝ) ^ (0 : ℝ) * C0 / (N : ℝ)) * (2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) := by
        have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by simp [Nat.cast_sub hN]
        have hexp : (1 : ℝ) + -(((N - 1 : ℕ) : ℝ) / (N : ℝ)) = (1 : ℝ) / (N : ℝ) := by
          rw [hcast]; field_simp; ring
        calc 2 * ((2 : ℝ) ^ (-(((N - 1 : ℕ) : ℝ) / (N : ℝ))) * C0 / (N : ℝ))
            = ((2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(((N - 1 : ℕ) : ℝ) / (N : ℝ)))) *
                (C0 / (N : ℝ)) := by rw [Real.rpow_one]; ring
          _ = (2 : ℝ) ^ ((1 : ℝ) + -(((N - 1 : ℕ) : ℝ) / (N : ℝ))) *
                (C0 / (N : ℝ)) := by rw [hrpow]
          _ = (2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) * (C0 / (N : ℝ)) := by rw [hexp]
          _ = ((2 : ℝ) ^ (0 : ℝ) * C0 / (N : ℝ)) * (2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) := by
              rw [Real.rpow_zero]; ring
      rw [Finset.mul_sum]
      conv_rhs =>
        rw [← mul_assoc, ← mul_assoc, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      congr 1
      ext k
      have hz : nthRootOfUnity N ^ (-((N - 1 : ℕ) : ℤ) * (k : ℤ)) =
          nthRootOfUnity N ^ (0 : ℤ) * nthRootOfUnity N ^ k := by
        have hcast : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := Int.ofNat_sub hN
        have hexp : -((N - 1 : ℕ) : ℤ) * (k : ℤ) = (k : ℤ) - (N : ℤ) * (k : ℤ) := by
          rw [hcast]; ring
        rw [hexp, zpow_sub₀ ((isPrimitiveRoot_nthRootOfUnity hN0).ne_zero hN0), _root_.zpow_mul,
          zpow_natCast, zpow_natCast, zpow_natCast, nthRootOfUnity_pow_nat hN0, one_pow, div_one,
          zpow_zero, one_mul]
      rw [hz]
      simp only [zero_mul, zpow_zero, one_mul]
      have hcoeffC : (2 : ℂ) *
          (((2 : ℝ) ^ (-(((N - 1 : ℕ) : ℝ) / (N : ℝ))) * C0 / (N : ℝ) : ℝ) : ℂ) =
          (((2 : ℝ) ^ (0 : ℝ) * C0 / (N : ℝ) : ℝ) : ℂ) *
            (((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) : ℝ) : ℂ) := by
        exact_mod_cast hcoeff
      linear_combination -hcoeffC *
        (nthRootOfUnity N ^ k * (lam : ℂ) *
          Complex.exp
            ((((((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) : ℝ) : ℂ) * nthRootOfUnity N ^ k - 1) *
                (lam : ℂ) - (mu : ℂ)) * (t : ℂ)))
    · simp only [hj, ↓reduceDIte, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_add,
        ofReal_stageMean hN, stageMeanComplex]
      have hcoeff : ((2 : ℝ) ^ (-(((j.1 - 1 : ℕ) : ℝ) / (N : ℝ))) * C0 / (N : ℝ)) =
          ((2 : ℝ) ^ (-((j.1 : ℝ) / (N : ℝ))) * C0 / (N : ℝ)) *
            (2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) := by
        have hj1 : 1 ≤ j.1 := Nat.one_le_iff_ne_zero.mpr hj
        have hcast : ((j.1 - 1 : ℕ) : ℝ) = (j.1 : ℝ) - 1 := by simp [Nat.cast_sub hj1]
        have hexp : -(((j.1 - 1 : ℕ) : ℝ) / (N : ℝ)) =
            -((j.1 : ℝ) / (N : ℝ)) + (1 : ℝ) / (N : ℝ) := by
          rw [hcast]; field_simp; ring
        calc ((2 : ℝ) ^ (-(((j.1 - 1 : ℕ) : ℝ) / (N : ℝ))) * C0 / (N : ℝ))
            = (2 : ℝ) ^ (-((j.1 : ℝ) / (N : ℝ)) + (1 : ℝ) / (N : ℝ)) *
                (C0 / (N : ℝ)) := by rw [hexp]; ring
          _ = ((2 : ℝ) ^ (-((j.1 : ℝ) / (N : ℝ))) * (2 : ℝ) ^ ((1 : ℝ) / (N : ℝ))) *
                (C0 / (N : ℝ)) := by rw [hrpow]
          _ = ((2 : ℝ) ^ (-((j.1 : ℝ) / (N : ℝ))) * C0 / (N : ℝ)) *
                (2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) := by ring
      rw [Finset.mul_sum]
      conv_rhs =>
        rw [← mul_assoc, ← mul_assoc, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      congr 1
      ext k
      have hz : nthRootOfUnity N ^ (-((j.1 - 1 : ℕ) : ℤ) * (k : ℤ)) =
          nthRootOfUnity N ^ (-(j.1 : ℤ) * (k : ℤ)) * nthRootOfUnity N ^ k := by
        have hj1 : 1 ≤ j.1 := Nat.one_le_iff_ne_zero.mpr hj
        have hcast : ((j.1 - 1 : ℕ) : ℤ) = (j.1 : ℤ) - 1 := Int.ofNat_sub hj1
        have hexp : -((j.1 - 1 : ℕ) : ℤ) * (k : ℤ) =
            -(j.1 : ℤ) * (k : ℤ) + (k : ℤ) := by rw [hcast]; ring
        rw [hexp, zpow_add₀ ((isPrimitiveRoot_nthRootOfUnity hN0).ne_zero hN0), zpow_natCast]
      rw [hz]
      have hcoeffC : (((2 : ℝ) ^ (-(((j.1 - 1 : ℕ) : ℝ) / (N : ℝ))) * C0 / (N : ℝ) : ℝ) : ℂ) =
          (((2 : ℝ) ^ (-((j.1 : ℝ) / (N : ℝ))) * C0 / (N : ℝ) : ℝ) : ℂ) *
            (((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) : ℝ) : ℂ) := by
        exact_mod_cast hcoeff
      linear_combination -hcoeffC *
        (nthRootOfUnity N ^ (-(j.1 : ℤ) * (k : ℤ)) * nthRootOfUnity N ^ k * (lam : ℂ) *
          Complex.exp
            ((((((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) : ℝ) : ℂ) * nthRootOfUnity N ^ k - 1) *
                (lam : ℂ) - (mu : ℂ)) * (t : ℂ)))
  convert hderivR using 1
  rw [hrel]
  split_ifs <;> simp

/-- Global uniqueness: any solution $M(t)$ to the identical-rate ODE system starting with $C_0$
cells in stage $1$ and $0$ in stages
$2, \dots, N$ coincides with `stageMean N C0 lam mu` on all of $\mathbb{R}$. -/
theorem eq_stageMean_of_isIdenticalRateODESol {N : ℕ} (hN : 0 < N) (C0 lam mu : ℝ)
    {M : ℝ → Fin N → ℝ} (hM : IsIdenticalRateODESol lam mu M)
    (h0 : ∀ j : Fin N, M 0 j = if j.1 = 0 then C0 else 0) :
    M = stageMean N C0 lam mu := by
  ext t j
  let A := multiStageGenerator (fun _ : Fin N ↦ lam) mu
  let D : ℝ → Fin N → ℝ := fun s k ↦ M s k - stageMean N C0 lam mu s k
  have hD_ode : ∀ s : ℝ, HasDerivAt D (Matrix.mulVec A (D s)) s := by
    rw [hasDerivAt_multiStageGenerator_iff_isMultiStageODESol]
    intro s k
    have h1 := hM s k
    have h2 := stageMean_isIdenticalRateODESol hN C0 lam mu s k
    by_cases hk : k.1 = 0
    · simp only [hk, ↓reduceDIte] at h1 h2 ⊢
      convert h1.sub h2 using 1
      dsimp [D]
      ring
    · simp only [hk, ↓reduceDIte] at h1 h2 ⊢
      convert h1.sub h2 using 1
      dsimp [D]
      ring
  have hD0 : ∀ k : Fin N, D 0 k = 0 := by
    intro k
    dsimp [D]
    rw [h0 k, stageMean_zero hN, sub_self]
  let E : ℝ → ℝ := fun s ↦ ∑ k : Fin N, (D s k) ^ 2
  let C : ℝ := 2 * (N : ℝ) * (2 * |lam| + |lam + mu|) + 1
  have hC_pos : 0 < C := by
    dsimp [C]
    positivity
  have hE_nonneg : ∀ s : ℝ, 0 ≤ E s := fun s ↦
    Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  have hE_deriv : ∀ s : ℝ, HasDerivAt E (∑ k : Fin N, 2 * D s k * Matrix.mulVec A (D s) k) s := by
    intro s
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have hDk : HasDerivAt (fun u ↦ D u k) (Matrix.mulVec A (D s) k) s :=
      hasDerivAt_pi.mp (hD_ode s) k
    convert hDk.pow 2 using 1
    ring
  let C' : ℝ := (N : ℝ) * C
  have hE_abs_bound : ∀ s : ℝ, |deriv E s| ≤ C' * E s := by
    intro s
    rw [(hE_deriv s).deriv]
    have hcomp : ∀ i : Fin N, |2 * D s i * Matrix.mulVec A (D s) i| ≤ C * E s := by
      intro i
      have hAi : Matrix.mulVec A (D s) i =
          if hi : i.1 = 0 then
            2 * lam * D s ⟨N - 1, Nat.sub_lt (Fin.pos i) zero_lt_one⟩ - (lam + mu) * D s i
          else
            lam * D s ⟨i.1 - 1, by omega⟩ - (lam + mu) * D s i := by
        simpa [A] using multiStageGenerator_mulVec (fun _ : Fin N ↦ lam) mu (D s) i
      have hsq_le : ∀ k : Fin N, (D s k) ^ 2 ≤ E s := fun k ↦
        Finset.single_le_sum (fun m _ ↦ sq_nonneg (D s m)) (Finset.mem_univ k)
      have habs_prod : ∀ k : Fin N, |D s i| * |D s k| ≤ E s := by
        intro k
        calc |D s i| * |D s k|
            ≤ ((D s i) ^ 2 + (D s k) ^ 2) / 2 := by
              have hnn : 0 ≤ (|D s i| - |D s k|) ^ 2 := sq_nonneg _
              nlinarith [sq_abs (D s i), sq_abs (D s k)]
          _ ≤ (E s + E s) / 2 := by linarith [hsq_le i, hsq_le k]
          _ = E s := by ring
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
      by_cases hi : i.1 = 0
      · rw [hAi]
        simp only [hi, ↓reduceDIte]
        let k0 : Fin N := ⟨N - 1, Nat.sub_lt (Fin.pos i) zero_lt_one⟩
        calc |2 * D s i * (2 * lam * D s k0 - (lam + mu) * D s i)|
            = 2 * |D s i| * |2 * lam * D s k0 - (lam + mu) * D s i| := by
              rw [abs_mul, abs_mul, Nat.abs_ofNat]
          _ ≤ 2 * |D s i| * (2 * |lam| * |D s k0| + |lam + mu| * |D s i|) := by
              gcongr
              calc |2 * lam * D s k0 - (lam + mu) * D s i|
                  ≤ |2 * lam * D s k0| + |(lam + mu) * D s i| := abs_sub _ _
                _ = 2 * |lam| * |D s k0| + |lam + mu| * |D s i| := by
                  rw [abs_mul, abs_mul, abs_mul, Nat.abs_ofNat]
          _ = 2 * (2 * |lam| * (|D s i| * |D s k0|) + |lam + mu| * (|D s i| * |D s i|)) := by
              ring
          _ ≤ 2 * (2 * |lam| * E s + |lam + mu| * E s) := by
              gcongr
              · exact habs_prod k0
              · exact habs_prod i
          _ ≤ C * E s := by
              have hX : 0 ≤ 2 * |lam| + |lam + mu| := by positivity
              have hNX : 2 * |lam| + |lam + mu| ≤ (N : ℝ) * (2 * |lam| + |lam + mu|) := by
                simpa using mul_le_mul_of_nonneg_right hN1 hX
              have hcoeff : 2 * (2 * |lam| + |lam + mu|) ≤ C := by
                dsimp [C]; linarith
              calc 2 * (2 * |lam| * E s + |lam + mu| * E s)
                  = (2 * (2 * |lam| + |lam + mu|)) * E s := by ring
                _ ≤ C * E s := mul_le_mul_of_nonneg_right hcoeff (hE_nonneg s)
      · rw [hAi]
        simp only [hi, ↓reduceDIte]
        let k0 : Fin N := ⟨i.1 - 1, by omega⟩
        calc |2 * D s i * (lam * D s k0 - (lam + mu) * D s i)|
            = 2 * |D s i| * |lam * D s k0 - (lam + mu) * D s i| := by
              rw [abs_mul, abs_mul, Nat.abs_ofNat]
          _ ≤ 2 * |D s i| * (|lam| * |D s k0| + |lam + mu| * |D s i|) := by
              gcongr
              calc |lam * D s k0 - (lam + mu) * D s i|
                  ≤ |lam * D s k0| + |(lam + mu) * D s i| := abs_sub _ _
                _ = |lam| * |D s k0| + |lam + mu| * |D s i| := by
                  rw [abs_mul, abs_mul]
          _ = 2 * (|lam| * (|D s i| * |D s k0|) + |lam + mu| * (|D s i| * |D s i|)) := by
              ring
          _ ≤ 2 * (|lam| * E s + |lam + mu| * E s) := by
              gcongr
              · exact habs_prod k0
              · exact habs_prod i
          _ ≤ C * E s := by
              have hX' : 0 ≤ |lam| + |lam + mu| := by positivity
              have hNX' : |lam| + |lam + mu| ≤ (N : ℝ) * (|lam| + |lam + mu|) := by
                simpa using mul_le_mul_of_nonneg_right hN1 hX'
              have hNX2 : (N : ℝ) * (|lam| + |lam + mu|) ≤
                  (N : ℝ) * (2 * |lam| + |lam + mu|) :=
                mul_le_mul_of_nonneg_left (by linarith [abs_nonneg lam]) (Nat.cast_nonneg N)
              have hcoeff : 2 * (|lam| + |lam + mu|) ≤ C := by
                dsimp [C]; linarith
              calc 2 * (|lam| * E s + |lam + mu| * E s)
                  = (2 * (|lam| + |lam + mu|)) * E s := by ring
                _ ≤ C * E s := mul_le_mul_of_nonneg_right hcoeff (hE_nonneg s)
    calc |∑ i : Fin N, 2 * D s i * Matrix.mulVec A (D s) i|
        ≤ ∑ i : Fin N, |2 * D s i * Matrix.mulVec A (D s) i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin N, C * E s := Finset.sum_le_sum fun i _ ↦ hcomp i
      _ = C' * E s := by dsimp [C']; simp [mul_assoc]
  have hE0 : E 0 = 0 := by
    dsimp [E]
    simp [hD0]
  have hEt : E t = 0 := by
    rcases le_total 0 t with ht | ht
    · let f1 : ℝ → ℝ := fun s ↦ Real.exp (-C' * s) * E s
      have hf1 : ∀ s : ℝ,
          HasDerivAt f1 (Real.exp (-C' * s) * (deriv E s - C' * E s)) s := by
        intro s
        have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-C' * u))
            (Real.exp (-C' * s) * (-C')) s := by
          simpa using ((hasDerivAt_id s).const_mul (-C')).exp
        have hE' : HasDerivAt E (deriv E s) s := (hE_deriv s).differentiableAt.hasDerivAt
        convert hexp.mul hE' using 1
        ring
      have hf1_anti : AntitoneOn f1 (Set.Ici 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
          (fun s _ ↦ (hf1 s).continuousAt.continuousWithinAt)
          (fun s _ ↦ (hf1 s).differentiableAt.differentiableWithinAt) ?_
        intro s _
        rw [(hf1 s).deriv]
        have hle : deriv E s ≤ C' * E s := (abs_le.mp (hE_abs_bound s)).2
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hle)
      have hle0 : f1 t ≤ f1 0 := hf1_anti le_rfl ht ht
      have hge0 : 0 ≤ f1 t := mul_nonneg (Real.exp_pos _).le (hE_nonneg t)
      have hf10 : f1 0 = 0 := by simp [f1, hE0]
      have hf1t : f1 t = 0 := le_antisymm (hle0.trans_eq hf10) hge0
      exact (mul_eq_zero.mp hf1t).resolve_left (Real.exp_pos _).ne'
    · let f2 : ℝ → ℝ := fun s ↦ Real.exp (C' * s) * E s
      have hf2 : ∀ s : ℝ,
          HasDerivAt f2 (Real.exp (C' * s) * (deriv E s + C' * E s)) s := by
        intro s
        have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (C' * u))
            (Real.exp (C' * s) * C') s := by
          simpa using ((hasDerivAt_id s).const_mul C').exp
        have hE' : HasDerivAt E (deriv E s) s := (hE_deriv s).differentiableAt.hasDerivAt
        convert hexp.mul hE' using 1
        ring
      have hf2_mono : MonotoneOn f2 (Set.Iic 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Iic 0)
          (fun s _ ↦ (hf2 s).continuousAt.continuousWithinAt)
          (fun s _ ↦ (hf2 s).differentiableAt.differentiableWithinAt) ?_
        intro s _
        rw [(hf2 s).deriv]
        have hge : -(C' * E s) ≤ deriv E s := (abs_le.mp (hE_abs_bound s)).1
        exact mul_nonneg (Real.exp_pos _).le (by linarith)
      have hle0 : f2 t ≤ f2 0 := hf2_mono ht le_rfl ht
      have hge0 : 0 ≤ f2 t := mul_nonneg (Real.exp_pos _).le (hE_nonneg t)
      have hf20 : f2 0 = 0 := by simp [f2, hE0]
      have hf2t : f2 t = 0 := le_antisymm (hle0.trans_eq hf20) hge0
      exact (mul_eq_zero.mp hf2t).resolve_left (Real.exp_pos _).ne'
  have hsq0 : (D t j) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (D t i)).mp hEt j (Finset.mem_univ j)
  have hDj0 : D t j = 0 := sq_eq_zero_iff.mp hsq0
  exact sub_eq_zero.mp hDj0

/-- Expected total number of cells $M(t) = \sum_{j=1}^N M_j(t)$ across all $N$ stages. -/
noncomputable def totalMean (N : ℕ) (C0 lam mu t : ℝ) : ℝ :=
  ∑ j : Fin N, stageMean N C0 lam mu t j

lemma totalMean_def (N : ℕ) (C0 lam mu t : ℝ) :
    totalMean N C0 lam mu t = ∑ j : Fin N, stageMean N C0 lam mu t j := by
  unfold totalMean; rfl

lemma twoPowInv_mul_root_sub_one_ne_zero {N : ℕ} (hN : 0 < N) (k : ℕ) :
    (((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) : ℝ) : ℂ) * nthRootOfUnity N ^ k - 1 ≠ 0 := by
  intro h
  have heq : (((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) : ℝ) : ℂ) * nthRootOfUnity N ^ k = 1 :=
    sub_eq_zero.mp h
  have hnorm := congr_arg (fun z : ℂ ↦ ‖z‖) heq
  have hrpos : 0 < (2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) := Real.rpow_pos_of_pos two_pos _
  have hz1 : ‖nthRootOfUnity N‖ = 1 := by
    rw [nthRootOfUnity_def]
    have harg : (2 : ℂ) * Real.pi * Complex.I / (N : ℂ) =
        ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hrpos), norm_pow,
    hz1, one_pow, mul_one, norm_one] at hnorm
  have hgt : 1 < (2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) :=
    Real.one_lt_rpow one_lt_two (one_div_pos.mpr (Nat.cast_pos.mpr hN))
  linarith

/-- Closed-form root-of-unity sum for the expected total number of cells $M(t)$. -/
theorem totalMean_eq_rootSum {N : ℕ} (hN : 0 < N) (C0 lam mu t : ℝ) :
    totalMean N C0 lam mu t =
      ((((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) * C0 / (2 * (N : ℝ)) : ℝ) : ℂ) *
        ∑ k ∈ Finset.range N,
          (nthRootOfUnity N ^ k /
            ((((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) : ℝ) : ℂ) * nthRootOfUnity N ^ k - 1)) *
            Complex.exp
              ((((((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) : ℝ) : ℂ) * nthRootOfUnity N ^ k - 1) *
                  (lam : ℂ) - (mu : ℂ)) * (t : ℂ))).re := by
  have hN0 : N ≠ 0 := Nat.ne_of_gt hN
  rw [totalMean_def]
  have hre : (∑ j : Fin N, stageMean N C0 lam mu t j) =
      (∑ j : Fin N, (stageMean N C0 lam mu t j : ℂ)).re := by
    rw [Complex.re_sum]
    simp
  rw [hre]
  congr 1
  simp_rw [ofReal_stageMean hN, stageMeanComplex]
  have hmul_in : (∑ j : Fin N,
      (((2 : ℝ) ^ (-((j.1 : ℝ) / (N : ℝ))) * C0 / (N : ℝ) : ℝ) : ℂ) *
        ∑ k ∈ Finset.range N,
          nthRootOfUnity N ^ (-(j.1 : ℤ) * (k : ℤ)) *
            Complex.exp
              ((((((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) : ℝ) : ℂ) * nthRootOfUnity N ^ k - 1) *
                  (lam : ℂ) - (mu : ℂ)) * (t : ℂ))) =
      ∑ j : Fin N, ∑ k ∈ Finset.range N,
        (((2 : ℝ) ^ (-((j.1 : ℝ) / (N : ℝ))) * C0 / (N : ℝ) : ℝ) : ℂ) *
          (nthRootOfUnity N ^ (-(j.1 : ℤ) * (k : ℤ)) *
            Complex.exp
              ((((((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) : ℝ) : ℂ) * nthRootOfUnity N ^ k - 1) *
                  (lam : ℂ) - (mu : ℂ)) * (t : ℂ))) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
  rw [hmul_in, Finset.sum_comm]
  have hNreal : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
  have hfactor : (((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) * C0 / (2 * (N : ℝ)) : ℝ) : ℂ) =
      (((C0 / (N : ℝ) : ℝ) : ℂ) * (((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) : ℝ) : ℂ) / 2) := by
    push_cast; ring
  rw [hfactor, Finset.mul_sum]
  congr 1
  ext k
  let r : ℂ := (((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) : ℝ) : ℂ)
  let q : ℂ := (r * nthRootOfUnity N ^ k)⁻¹
  have hq_ne : q ≠ 1 := by
    intro hq1
    have hinv : r * nthRootOfUnity N ^ k = 1 := inv_eq_one.mp hq1
    exact twoPowInv_mul_root_sub_one_ne_zero hN k (sub_eq_zero.mpr hinv)
  have hterm : ∀ j : Fin N,
      (((2 : ℝ) ^ (-((j.1 : ℝ) / (N : ℝ))) * C0 / (N : ℝ) : ℝ) : ℂ) *
        (nthRootOfUnity N ^ (-(j.1 : ℤ) * (k : ℤ)) *
          Complex.exp (((r * nthRootOfUnity N ^ k - 1) * (lam : ℂ) - (mu : ℂ)) * (t : ℂ))) =
      ((C0 / (N : ℝ) : ℝ) : ℂ) *
        Complex.exp (((r * nthRootOfUnity N ^ k - 1) * (lam : ℂ) - (mu : ℂ)) * (t : ℂ)) *
        q ^ j.1 := by
    intro j
    have hrpow : (((2 : ℝ) ^ (-((j.1 : ℝ) / (N : ℝ))) : ℝ) : ℂ) = r ^ (-(j.1 : ℤ)) := by
      have h1 : -((j.1 : ℝ) / (N : ℝ)) =
          (Int.cast (-(j.1 : ℤ)) : ℝ) * ((1 : ℝ) / (N : ℝ)) := by
        push_cast; ring
      dsimp [r]
      rw [h1, mul_comm, Real.rpow_mul two_pos.le, Real.rpow_intCast]
      exact Complex.ofReal_zpow ((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ))) (-(j.1 : ℤ))
    have hzpow : nthRootOfUnity N ^ (-(j.1 : ℤ) * (k : ℤ)) =
        (nthRootOfUnity N ^ k) ^ (-(j.1 : ℤ)) := by
      rw [mul_comm, _root_.zpow_mul, zpow_natCast]
    have hqpow : q ^ j.1 = r ^ (-(j.1 : ℤ)) * (nthRootOfUnity N ^ k) ^ (-(j.1 : ℤ)) := by
      dsimp [q]
      rw [mul_inv, mul_pow, _root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast,
        inv_pow, inv_pow]
    have hsplit_c : (((2 : ℝ) ^ (-((j.1 : ℝ) / (N : ℝ))) * C0 / (N : ℝ) : ℝ) : ℂ) =
        ((C0 / (N : ℝ) : ℝ) : ℂ) * (((2 : ℝ) ^ (-((j.1 : ℝ) / (N : ℝ))) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hsplit_c, hrpow, hzpow]
    calc ((C0 / (N : ℝ) : ℝ) : ℂ) * r ^ (-(j.1 : ℤ)) *
          ((nthRootOfUnity N ^ k) ^ (-(j.1 : ℤ)) *
            Complex.exp (((r * nthRootOfUnity N ^ k - 1) * (lam : ℂ) - (mu : ℂ)) * (t : ℂ)))
        = ((C0 / (N : ℝ) : ℝ) : ℂ) *
            Complex.exp (((r * nthRootOfUnity N ^ k - 1) * (lam : ℂ) - (mu : ℂ)) * (t : ℂ)) *
            (r ^ (-(j.1 : ℤ)) * (nthRootOfUnity N ^ k) ^ (-(j.1 : ℤ))) := by ring
      _ = ((C0 / (N : ℝ) : ℝ) : ℂ) *
            Complex.exp (((r * nthRootOfUnity N ^ k - 1) * (lam : ℂ) - (mu : ℂ)) * (t : ℂ)) *
            q ^ j.1 := by rw [← hqpow]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.mul_sum,
    Finset.sum_fin_eq_sum_range (n := N)]
  have hsum_range : ∑ x ∈ Finset.range N, (if h : x < N then q ^ x else 0) =
      ∑ x ∈ Finset.range N, q ^ x := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    split_ifs with hlt
    · rfl
    · exact False.elim (hlt (Finset.mem_range.mp hx))
  rw [hsum_range, geom_sum_eq hq_ne]
  have hqN : q ^ N = (2 : ℂ)⁻¹ := by
    dsimp [q, r]
    rw [mul_inv, mul_pow, inv_pow, inv_pow, ← pow_mul, mul_comm k N, pow_mul,
      nthRootOfUnity_pow_nat hN0, one_pow, inv_one, mul_one, ← Complex.ofReal_pow,
      ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, one_div_mul_cancel hNreal,
      Real.rpow_one, Complex.ofReal_ofNat]
  rw [hqN]
  have hr_ne : r ≠ 0 := by
    dsimp [r]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.rpow_pos_of_pos two_pos _))
  have hz_ne : nthRootOfUnity N ^ k ≠ 0 :=
    pow_ne_zero k ((isPrimitiveRoot_nthRootOfUnity hN0).ne_zero hN0)
  have hden : r * nthRootOfUnity N ^ k - 1 ≠ 0 := twoPowInv_mul_root_sub_one_ne_zero hN k
  have hden' : 1 - r * nthRootOfUnity N ^ k ≠ 0 := by
    intro h; apply hden; linear_combination -h
  have hq_sub : q - 1 = (1 - r * nthRootOfUnity N ^ k) / (r * nthRootOfUnity N ^ k) := by
    dsimp [q]
    field_simp
  rw [hq_sub]
  have halg : ((2 : ℂ)⁻¹ - 1) / ((1 - r * nthRootOfUnity N ^ k) / (r * nthRootOfUnity N ^ k)) =
      (r / 2) * (nthRootOfUnity N ^ k / (r * nthRootOfUnity N ^ k - 1)) := by
    field_simp
    ring
  calc ((C0 / (N : ℝ) : ℝ) : ℂ) *
        Complex.exp (((r * nthRootOfUnity N ^ k - 1) * (lam : ℂ) - (mu : ℂ)) * (t : ℂ)) *
        (((2 : ℂ)⁻¹ - 1) / ((1 - r * nthRootOfUnity N ^ k) / (r * nthRootOfUnity N ^ k)))
      = ((C0 / (N : ℝ) : ℝ) : ℂ) *
          Complex.exp (((r * nthRootOfUnity N ^ k - 1) * (lam : ℂ) - (mu : ℂ)) * (t : ℂ)) *
          ((r / 2) * (nthRootOfUnity N ^ k / (r * nthRootOfUnity N ^ k - 1))) := by rw [halg]
    _ = ((C0 / (N : ℝ) : ℝ) : ℂ) * r / 2 *
          (nthRootOfUnity N ^ k / (r * nthRootOfUnity N ^ k - 1) *
            Complex.exp (((r * nthRootOfUnity N ^ k - 1) * (lam : ℂ) - (mu : ℂ)) * (t : ℂ))) := by
        ring

/-- Differential equation for the expected total population:
$\frac{dM(t)}{dt} = \lambda M_N(t) - \mu M(t)$. -/
theorem hasDerivAt_totalMean {N : ℕ} (hN : 0 < N) (C0 lam mu t : ℝ) :
    HasDerivAt (totalMean N C0 lam mu)
      (lam * stageMean N C0 lam mu t ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ -
        mu * totalMean N C0 lam mu t) t := by
  have hsum : HasDerivAt (fun s ↦ ∑ j : Fin N, stageMean N C0 lam mu s j)
      (∑ j : Fin N,
        if hj : j.1 = 0 then
          2 * lam * stageMean N C0 lam mu t ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ -
            (lam + mu) * stageMean N C0 lam mu t j
        else
          lam * stageMean N C0 lam mu t ⟨j.1 - 1, by omega⟩ -
            (lam + mu) * stageMean N C0 lam mu t j) t :=
    HasDerivAt.fun_sum fun j _ ↦ stageMean_isIdenticalRateODESol hN C0 lam mu t j
  have hfun : totalMean N C0 lam mu = fun s ↦ ∑ j : Fin N, stageMean N C0 lam mu s j := by
    ext s; exact totalMean_def N C0 lam mu s
  rw [hfun]
  convert hsum using 1
  have hsplit : (∑ j : Fin N,
      if hj : j.1 = 0 then
        2 * lam * stageMean N C0 lam mu t ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ -
          (lam + mu) * stageMean N C0 lam mu t j
      else
        lam * stageMean N C0 lam mu t ⟨j.1 - 1, by omega⟩ -
          (lam + mu) * stageMean N C0 lam mu t j) =
      (∑ j : Fin N,
        if hj : j.1 = 0 then
          2 * lam * stageMean N C0 lam mu t ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
        else
          lam * stageMean N C0 lam mu t ⟨j.1 - 1, by omega⟩) -
      (lam + mu) * ∑ j : Fin N, stageMean N C0 lam mu t j := by
    have hite_sub : ∀ j : Fin N,
        (if hj : j.1 = 0 then
          2 * lam * stageMean N C0 lam mu t ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ -
            (lam + mu) * stageMean N C0 lam mu t j
        else
          lam * stageMean N C0 lam mu t ⟨j.1 - 1, by omega⟩ -
            (lam + mu) * stageMean N C0 lam mu t j) =
        (if hj : j.1 = 0 then
          2 * lam * stageMean N C0 lam mu t ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
        else
          lam * stageMean N C0 lam mu t ⟨j.1 - 1, by omega⟩) -
        (lam + mu) * stageMean N C0 lam mu t j := fun j ↦ by split_ifs <;> rfl
    rw [Finset.sum_congr rfl fun j _ ↦ hite_sub j, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hsplit]
  have htel : (∑ j : Fin N,
      if hj : j.1 = 0 then
        2 * lam * stageMean N C0 lam mu t ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
      else
        lam * stageMean N C0 lam mu t ⟨j.1 - 1, by omega⟩) =
      lam * stageMean N C0 lam mu t ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ +
        lam * ∑ j : Fin N, stageMean N C0 lam mu t j := by
    rw [Finset.mul_sum]
    have hshift : (∑ j : Fin N, lam * stageMean N C0 lam mu t j) =
        ∑ j : Fin N,
          if hj : j.1 = 0 then
            lam * stageMean N C0 lam mu t ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
          else
            lam * stageMean N C0 lam mu t ⟨j.1 - 1, by omega⟩ := by
      refine Finset.sum_bij
        (fun (j : Fin N) _ ↦ if hj : j.1 + 1 = N then ⟨0, hN⟩ else ⟨j.1 + 1, by omega⟩)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro j1 _ j2 _ h
        split_ifs at h with h1 h2 h2
        · ext; omega
        · have hv := congr_arg Fin.val h; simp at hv
        · have hv := congr_arg Fin.val h; simp at hv
        · have hv := congr_arg Fin.val h; simp at hv; ext; omega
      · intro j _
        by_cases hj : j.1 = 0
        · refine ⟨⟨N - 1, Nat.sub_lt hN zero_lt_one⟩, Finset.mem_univ _, ?_⟩
          have hN1 : N - 1 + 1 = N := Nat.sub_add_cancel hN
          simp only [hN1, ↓reduceDIte]
          ext; exact hj.symm
        · refine ⟨⟨j.1 - 1, by omega⟩, Finset.mem_univ _, ?_⟩
          have hne : j.1 - 1 + 1 ≠ N := by omega
          simp only [hne, ↓reduceDIte]
          ext; simp; omega
      · intro j _
        by_cases hj : j.1 + 1 = N
        · simp only [hj, ↓reduceDIte]
          have hlast : j = ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ := by ext; simp; omega
          rw [hlast]
        · simp only [hj, ↓reduceDIte]
          have hne0 : j.1 + 1 ≠ 0 := by omega
          simp only [hne0, ↓reduceDIte]
          have hprev : (⟨j.1 + 1 - 1, by omega⟩ : Fin N) = j := by ext; simp
          rw [hprev]
    rw [hshift]
    have hsingle : lam * stageMean N C0 lam mu t ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ =
        ∑ j : Fin N,
          if hj : j.1 = 0 then
            lam * stageMean N C0 lam mu t ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
          else 0 := by
      have h0 : (⟨0, hN⟩ : Fin N) ∈ Finset.univ := Finset.mem_univ _
      rw [← Finset.add_sum_erase _ _ h0]
      simp only [↓reduceDIte]
      have hrest : ∑ x ∈ Finset.univ.erase (⟨0, hN⟩ : Fin N),
          (if hx : x.1 = 0 then lam * stageMean N C0 lam mu t ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
            else 0) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hx0 : x.1 ≠ 0 := by
          intro h; apply (Finset.mem_erase.mp hx).1; ext; exact h
        simp [hx0]
      rw [hrest, add_zero]
    have hsum_eq :
        (∑ j : Fin N,
          ((if hj : j.1 = 0 then
              lam * stageMean N C0 lam mu t ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
            else 0) +
            (if hj : j.1 = 0 then
              lam * stageMean N C0 lam mu t ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
            else
              lam * stageMean N C0 lam mu t ⟨j.1 - 1, by omega⟩))) =
        ∑ j : Fin N,
          if hj : j.1 = 0 then
            2 * lam * stageMean N C0 lam mu t ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
          else
            lam * stageMean N C0 lam mu t ⟨j.1 - 1, by omega⟩ := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j.1 = 0
      · simp [hj]; ring
      · simp [hj]
    rw [← hsum_eq, Finset.sum_add_distrib, ← hsingle]
  rw [htel]
  ring

end Papers.arxiv_2112_00371
