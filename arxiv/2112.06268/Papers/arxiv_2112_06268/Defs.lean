module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Fadis, B. Hebri, S. Khelifa,
   "Identification of a reversible catenary system by the measure of one compartment",
   arXiv:2112.06268, https://arxiv.org/abs/2112.06268. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Catenary Compartmental Systems: Definitions and Modal Equations

This module introduces the foundational definitions and modal-algebra bridge for $n$-compartment
open catenary systems ($n > 3$) from `arXiv:2112.06268`:

1. **Compartmental catenary matrices**: `IsCatenaryMatrix`, `IsReversibleCatenary`,
   `IsIrreversibleCatenary`, and `IsOpenPositiveCatenary`, encoding the tridiagonal exchange
   structure $k_{ij} = 0$ for $|i - j| \ge 2$, nonvanishing forward transfers $k_{i(i+1)} \ne 0$,
   diagonal compartmental balance relations with environment outflow $k_{1e}$, and the
   reversible/irreversible dichotomy.
2. **Differential system `(S1)` and exponential modal solutions**: `IsCatenaryODESolution`,
   `IsModalRepresentation`, `HasPrimaryInjection`, and `IsCatenaryModalSystem`, together with
   their equivalence to matrix-vector form $x'(t) = k^T x(t)$ and modal eigenvector equations
   $k^T \beta_i = \lambda_i \beta_i$, and the moment quantities `delta`
   ($\Delta_j^l = \sum_i \lambda_i^l \beta_i^j$).
3. **Half-line exponential linear independence**: `eq_zero_of_sum_mul_rexp_eq_zero_on_Ici`,
   `modal_params_unique_up_to_perm`, and `isCatenaryModalSystem_of_ode`, deriving the algebraic
   system `(2.2)` and parameter uniqueness from `(S1)` on $[0, \infty)$ whenever the eigenvalues
   $\lambda_i$ are pairwise distinct.

## Main declarations

* `Papers.arxiv_2112_06268.IsCatenaryMatrix`
* `Papers.arxiv_2112_06268.IsReversibleCatenary`
* `Papers.arxiv_2112_06268.IsIrreversibleCatenary`
* `Papers.arxiv_2112_06268.IsOpenPositiveCatenary`
* `Papers.arxiv_2112_06268.IsCatenaryODESolution`
* `Papers.arxiv_2112_06268.IsModalRepresentation`
* `Papers.arxiv_2112_06268.HasPrimaryInjection`
* `Papers.arxiv_2112_06268.IsCatenaryModalSystem`
* `Papers.arxiv_2112_06268.delta`
* `Papers.arxiv_2112_06268.isReversibleCatenary_iff_not_isIrreversibleCatenary`
* `Papers.arxiv_2112_06268.isCatenaryODESolution_iff_transpose_mulVec`
* `Papers.arxiv_2112_06268.isCatenaryModalSystem_iff_transpose_mulVec`
* `Papers.arxiv_2112_06268.isCatenaryODESolution_of_modal`
* `Papers.arxiv_2112_06268.hasPrimaryInjection_iff_sum_beta`
* `Papers.arxiv_2112_06268.eq_zero_of_sum_mul_rexp_eq_zero_on_Ici`
* `Papers.arxiv_2112_06268.modal_params_unique_up_to_perm`
* `Papers.arxiv_2112_06268.isCatenaryModalSystem_of_ode`

## Source correspondence

* Section 2.1 of `arXiv:2112.06268` (`main.tex`, lines 48–181):
  exchange-coefficient characterization, reversible/irreversible classification, differential
  system `\eqref{0}` (`(S1)`), initial conditions `\eqref{1}` (`(2.1)`), modal equations `(2.2)`,
  and $\Delta_j^l$.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2112_06268

/-! ### 1. Catenary Compartmental Matrix Predicates -/

/-- An $n \times n$ real matrix $k$ (with $n > 3$) and environment outflow rate $k_{1e}$ form an
open catenary compartmental matrix if $k_{ij} = 0$ whenever $|i - j| \ge 2$, every forward
exchange rate $k_{i, i+1}$ is nonzero, and the diagonal entries satisfy the compartmental balance
laws $k_{0,0} = -(k_{0,1} + k_{1e})$, $k_{j,j} = -(k_{j,j-1} + k_{j,j+1})$ for $0 < j < n - 1$,
and $k_{n-1,n-1} = -k_{n-1,n-2}$. -/
structure IsCatenaryMatrix {n : ℕ} (k : Matrix (Fin n) (Fin n) ℝ) (k1e : ℝ) : Prop where
  /-- The number of compartments satisfies $n > 3$. -/
  three_lt : 3 < n
  /-- Non-adjacent compartments have zero exchange rate: $k_{ij} = 0$ for $|i - j| \ge 2$. -/
  tridiag : ∀ i j : Fin n, 2 ≤ Int.natAbs ((i : ℤ) - j) → k i j = 0
  /-- Every forward exchange rate $k_{i, i+1}$ is nonzero. -/
  forward_ne_zero : ∀ i : Fin n, ∀ hi : i.val + 1 < n, k i ⟨i.val + 1, hi⟩ ≠ 0
  /-- Outflow balance at the primary compartment: $k_{0,0} = -(k_{0,1} + k_{1e})$. -/
  diag_zero : k ⟨0, by omega⟩ ⟨0, by omega⟩ = -(k ⟨0, by omega⟩ ⟨1, by omega⟩ + k1e)
  /-- Balance at interior compartments: $k_{j,j} = -(k_{j,j-1} + k_{j,j+1})$. -/
  diag_mid : ∀ j : Fin n, 0 < j.val → ∀ hj : j.val + 1 < n,
    k j j = -(k j ⟨j.val - 1, by omega⟩ + k j ⟨j.val + 1, hj⟩)
  /-- Balance at the terminal compartment: $k_{n-1,n-1} = -k_{n-1,n-2}$. -/
  diag_last : k ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ =
    -k ⟨n - 1, by omega⟩ ⟨n - 2, by omega⟩

/-- A catenary compartmental matrix $(k, k_{1e})$ is reversible if every backward exchange rate
$k_{j+1, j}$ is nonzero. -/
structure IsReversibleCatenary {n : ℕ} (k : Matrix (Fin n) (Fin n) ℝ) (k1e : ℝ) : Prop extends
    IsCatenaryMatrix k k1e where
  /-- Every backward exchange rate $k_{j+1, j}$ is nonzero. -/
  backward_ne_zero : ∀ j : Fin n, ∀ hj : j.val + 1 < n, k ⟨j.val + 1, hj⟩ j ≠ 0

/-- A catenary compartmental matrix $(k, k_{1e})$ is irreversible if at least one backward
exchange rate $k_{j_0+1, j_0}$ vanishes. -/
def IsIrreversibleCatenary {n : ℕ} (k : Matrix (Fin n) (Fin n) ℝ) (k1e : ℝ) : Prop :=
  IsCatenaryMatrix k k1e ∧ ∃ j : Fin n, ∃ hj : j.val + 1 < n, k ⟨j.val + 1, hj⟩ j = 0

/-- Definitional unfolding of `IsIrreversibleCatenary`. -/
theorem isIrreversibleCatenary_def {n : ℕ} (k : Matrix (Fin n) (Fin n) ℝ) (k1e : ℝ) :
    IsIrreversibleCatenary k k1e ↔
      IsCatenaryMatrix k k1e ∧ ∃ j : Fin n, ∃ hj : j.val + 1 < n, k ⟨j.val + 1, hj⟩ j = 0 :=
  Iff.rfl

/-- Characterization of `IsIrreversibleCatenary`. -/
@[simp, grind =]
theorem isIrreversibleCatenary_iff {n : ℕ} {k : Matrix (Fin n) (Fin n) ℝ} {k1e : ℝ} :
    IsIrreversibleCatenary k k1e ↔
      IsCatenaryMatrix k k1e ∧ ∃ j : Fin n, ∃ hj : j.val + 1 < n, k ⟨j.val + 1, hj⟩ j = 0 :=
  Iff.rfl

/-- Characterization of `IsReversibleCatenary` as an irreversible-free catenary matrix. -/
theorem isReversibleCatenary_iff_not_isIrreversibleCatenary {n : ℕ}
    (k : Matrix (Fin n) (Fin n) ℝ) (k1e : ℝ) :
    IsReversibleCatenary k k1e ↔ IsCatenaryMatrix k k1e ∧ ¬ IsIrreversibleCatenary k k1e := by
  constructor
  · intro h
    refine ⟨h.toIsCatenaryMatrix, fun hirr ↦ ?_⟩
    rcases hirr.2 with ⟨j, hj, h0⟩
    exact h.backward_ne_zero j hj h0
  · rintro ⟨hc, hnirr⟩
    refine ⟨hc, fun j hj h0 ↦ hnirr ⟨hc, j, hj, h0⟩⟩

/-- Physical positive open reversible catenary system: $n > 3$, tridiagonal exchange structure,
strictly positive environment outflow $k_{1e} > 0$, strictly positive forward and backward
exchange rates $k_{i, i+1} > 0$ and $k_{j+1, j} > 0$, and compartmental diagonal balance. -/
structure IsOpenPositiveCatenary {n : ℕ} (k : Matrix (Fin n) (Fin n) ℝ) (k1e : ℝ) : Prop where
  /-- The number of compartments satisfies $n > 3$. -/
  three_lt : 3 < n
  /-- Non-adjacent compartments have zero exchange rate. -/
  tridiag : ∀ i j : Fin n, 2 ≤ Int.natAbs ((i : ℤ) - j) → k i j = 0
  /-- Strict positivity of the environment outflow rate $k_{1e}$. -/
  k1e_pos : 0 < k1e
  /-- Strict positivity of all forward exchange rates $k_{i, i+1}$. -/
  forward_pos : ∀ i : Fin n, ∀ hi : i.val + 1 < n, 0 < k i ⟨i.val + 1, hi⟩
  /-- Strict positivity of all backward exchange rates $k_{j+1, j}$. -/
  backward_pos : ∀ j : Fin n, ∀ hj : j.val + 1 < n, 0 < k ⟨j.val + 1, hj⟩ j
  /-- Outflow balance at the primary compartment. -/
  diag_zero : k ⟨0, by omega⟩ ⟨0, by omega⟩ = -(k ⟨0, by omega⟩ ⟨1, by omega⟩ + k1e)
  /-- Balance at interior compartments. -/
  diag_mid : ∀ j : Fin n, 0 < j.val → ∀ hj : j.val + 1 < n,
    k j j = -(k j ⟨j.val - 1, by omega⟩ + k j ⟨j.val + 1, hj⟩)
  /-- Balance at the terminal compartment. -/
  diag_last : k ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ =
    -k ⟨n - 1, by omega⟩ ⟨n - 2, by omega⟩

/-- Every positive open catenary compartmental matrix is a reversible catenary matrix. -/
theorem IsOpenPositiveCatenary.toIsReversibleCatenary {n : ℕ} {k : Matrix (Fin n) (Fin n) ℝ}
    {k1e : ℝ} (h : IsOpenPositiveCatenary k k1e) : IsReversibleCatenary k k1e where
  three_lt := h.three_lt
  tridiag := h.tridiag
  forward_ne_zero i hi := (h.forward_pos i hi).ne'
  diag_zero := h.diag_zero
  diag_mid := h.diag_mid
  diag_last := h.diag_last
  backward_ne_zero j hj := (h.backward_pos j hj).ne'

/-! ### 2. Differential System, Modal Expansion, Initial Conditions, and Moments -/

/-- The tridiagonal compartmental ODE system on $[0, \infty)$:
$x_0'(t) = k_{0,0} x_0(t) + k_{1,0} x_1(t)$,
$x_j'(t) = k_{j-1,j} x_{j-1}(t) + k_{j,j} x_j(t) + k_{j+1,j} x_{j+1}(t)$ for $0 < j < n - 1$,
and $x_{n-1}'(t) = k_{n-2,n-1} x_{n-2}(t) + k_{n-1,n-1} x_{n-1}(t)$. -/
structure IsCatenaryODESolution {n : ℕ} (hn : 3 < n) (k : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ → ℝ) : Prop where
  /-- Derivative equation at the primary compartment $j = 0$. -/
  deriv_zero : ∀ t : ℝ, 0 ≤ t →
    HasDerivWithinAt (x ⟨0, by omega⟩)
      (k ⟨0, by omega⟩ ⟨0, by omega⟩ * x ⟨0, by omega⟩ t +
        k ⟨1, by omega⟩ ⟨0, by omega⟩ * x ⟨1, by omega⟩ t) (Set.Ici 0) t
  /-- Derivative equations at interior compartments $0 < j < n - 1$. -/
  deriv_mid : ∀ j : Fin n, 0 < j.val → ∀ hj : j.val + 1 < n, ∀ t : ℝ, 0 ≤ t →
    HasDerivWithinAt (x j)
      (k ⟨j.val - 1, by omega⟩ j * x ⟨j.val - 1, by omega⟩ t + k j j * x j t +
        k ⟨j.val + 1, hj⟩ j * x ⟨j.val + 1, hj⟩ t) (Set.Ici 0) t
  /-- Derivative equation at the terminal compartment $j = n - 1$. -/
  deriv_last : ∀ t : ℝ, 0 ≤ t →
    HasDerivWithinAt (x ⟨n - 1, by omega⟩)
      (k ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ * x ⟨n - 2, by omega⟩ t +
        k ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ * x ⟨n - 1, by omega⟩ t) (Set.Ici 0) t

private lemma sum_tridiag_mul_zero {n : ℕ} (hn : 3 < n) (k : Matrix (Fin n) (Fin n) ℝ)
    (htri : ∀ i j : Fin n, 2 ≤ Int.natAbs ((i : ℤ) - j) → k i j = 0) (v : Fin n → ℝ) :
    ∑ i : Fin n, k i ⟨0, by omega⟩ * v i =
      k ⟨0, by omega⟩ ⟨0, by omega⟩ * v ⟨0, by omega⟩ +
        k ⟨1, by omega⟩ ⟨0, by omega⟩ * v ⟨1, by omega⟩ := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩)]
  have hrest : ∑ i ∈ (Finset.univ.erase i0).erase i1, k i i0 * v i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi1 : i ≠ i1 := (Finset.mem_erase.mp hi).1
    have hi0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have h2 : 2 ≤ Int.natAbs ((i : ℤ) - (i0 : ℤ)) := by
      have h0v : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h)
      have h1v : i.val ≠ 1 := fun h ↦ hi1 (Fin.ext h)
      dsimp [i0]; omega
    rw [htri i i0 h2, zero_mul]
  rw [hrest, add_zero]

private lemma sum_tridiag_mul_mid {n : ℕ} (k : Matrix (Fin n) (Fin n) ℝ)
    (htri : ∀ i j : Fin n, 2 ≤ Int.natAbs ((i : ℤ) - j) → k i j = 0)
    (j : Fin n) (hj0 : 0 < j.val) (hj1 : j.val + 1 < n) (v : Fin n → ℝ) :
    ∑ i : Fin n, k i j * v i =
      k ⟨j.val - 1, by omega⟩ j * v ⟨j.val - 1, by omega⟩ + k j j * v j +
        k ⟨j.val + 1, hj1⟩ j * v ⟨j.val + 1, hj1⟩ := by
  let jm : Fin n := ⟨j.val - 1, by omega⟩
  let jp : Fin n := ⟨j.val + 1, hj1⟩
  have hm_ne : jm ≠ j := by simp [jm, Fin.ext_iff]; omega
  have hp_ne : jp ≠ j := by simp [jp, Fin.ext_iff]
  have hp_nem : jp ≠ jm := by simp [jp, jm, Fin.ext_iff]; omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jm),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hm_ne.symm, Finset.mem_univ j⟩),
    ← Finset.add_sum_erase _ _
      (Finset.mem_erase.mpr ⟨hp_ne, Finset.mem_erase.mpr ⟨hp_nem, Finset.mem_univ jp⟩⟩)]
  have hrest : ∑ i ∈ ((Finset.univ.erase jm).erase j).erase jp, k i j * v i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hip : i ≠ jp := (Finset.mem_erase.mp hi).1
    have hij : i ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have him : i ≠ jm :=
      (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2).1
    have h2 : 2 ≤ Int.natAbs ((i : ℤ) - (j : ℤ)) := by
      have hmv : i.val ≠ j.val - 1 := fun h ↦ him (Fin.ext h)
      have hjv : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
      have hpv : i.val ≠ j.val + 1 := fun h ↦ hip (Fin.ext h)
      omega
    rw [htri i j h2, zero_mul]
  rw [hrest, add_zero]; ring

private lemma sum_tridiag_mul_last {n : ℕ} (hn : 3 < n) (k : Matrix (Fin n) (Fin n) ℝ)
    (htri : ∀ i j : Fin n, 2 ≤ Int.natAbs ((i : ℤ) - j) → k i j = 0) (v : Fin n → ℝ) :
    ∑ i : Fin n, k i ⟨n - 1, by omega⟩ * v i =
      k ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ * v ⟨n - 2, by omega⟩ +
        k ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ * v ⟨n - 1, by omega⟩ := by
  let jl : Fin n := ⟨n - 1, by omega⟩
  let jm : Fin n := ⟨n - 2, by omega⟩
  have hml : jm ≠ jl := by simp [jm, jl, Fin.ext_iff]; omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jm),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hml.symm, Finset.mem_univ jl⟩)]
  have hrest : ∑ i ∈ (Finset.univ.erase jm).erase jl, k i jl * v i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hil : i ≠ jl := (Finset.mem_erase.mp hi).1
    have him : i ≠ jm := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have h2 : 2 ≤ Int.natAbs ((i : ℤ) - (jl : ℤ)) := by
      have hlv : i.val ≠ n - 1 := fun h ↦ hil (Fin.ext h)
      have hmv : i.val ≠ n - 2 := fun h ↦ him (Fin.ext h)
      have hi_lt : i.val < n := i.isLt
      dsimp [jl]; omega
    rw [htri i jl h2, zero_mul]
  rw [hrest, add_zero]

/-- For any catenary matrix `k`, the componentwise differential system `IsCatenaryODESolution` is
equivalent to the matrix-vector ODE $x'(t) = k^T x(t)$ on $[0, \infty)$. -/
theorem isCatenaryODESolution_iff_transpose_mulVec {n : ℕ} {k : Matrix (Fin n) (Fin n) ℝ}
    {k1e : ℝ} (hc : IsCatenaryMatrix k k1e) (x : Fin n → ℝ → ℝ) :
    IsCatenaryODESolution hc.three_lt k x ↔
      ∀ j : Fin n, ∀ t : ℝ, 0 ≤ t →
        HasDerivWithinAt (x j) ((kᵀ *ᵥ (fun i ↦ x i t)) j) (Set.Ici 0) t := by
  have hn := hc.three_lt
  constructor
  · intro hode j t ht
    rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
    · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
      rw [hj_eq]
      have hsum : (kᵀ *ᵥ (fun i ↦ x i t)) ⟨0, by omega⟩ =
          k ⟨0, by omega⟩ ⟨0, by omega⟩ * x ⟨0, by omega⟩ t +
            k ⟨1, by omega⟩ ⟨0, by omega⟩ * x ⟨1, by omega⟩ t := by
        simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using
          sum_tridiag_mul_zero hn k hc.tridiag (fun i ↦ x i t)
      rw [hsum]
      exact hode.deriv_zero t ht
    · by_cases hj1 : j.val + 1 < n
      · have hsum : (kᵀ *ᵥ (fun i ↦ x i t)) j =
            k ⟨j.val - 1, by omega⟩ j * x ⟨j.val - 1, by omega⟩ t + k j j * x j t +
              k ⟨j.val + 1, hj1⟩ j * x ⟨j.val + 1, hj1⟩ t := by
          simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using
            sum_tridiag_mul_mid k hc.tridiag j hjpos hj1 (fun i ↦ x i t)
        rw [hsum]
        exact hode.deriv_mid j hjpos hj1 t ht
      · have hj_lt : j.val < n := j.isLt
        have hj_eq : j = ⟨n - 1, by omega⟩ := Fin.ext (show j.val = n - 1 by omega)
        rw [hj_eq]
        have hsum : (kᵀ *ᵥ (fun i ↦ x i t)) ⟨n - 1, by omega⟩ =
            k ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ * x ⟨n - 2, by omega⟩ t +
              k ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ * x ⟨n - 1, by omega⟩ t := by
          simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using
            sum_tridiag_mul_last hn k hc.tridiag (fun i ↦ x i t)
        rw [hsum]
        exact hode.deriv_last t ht
  · intro hmat
    refine ⟨fun t ht ↦ ?_, fun j hj0 hj1 t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have hsum : (kᵀ *ᵥ (fun i ↦ x i t)) ⟨0, by omega⟩ =
          k ⟨0, by omega⟩ ⟨0, by omega⟩ * x ⟨0, by omega⟩ t +
            k ⟨1, by omega⟩ ⟨0, by omega⟩ * x ⟨1, by omega⟩ t := by
        simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using
          sum_tridiag_mul_zero hn k hc.tridiag (fun i ↦ x i t)
      rw [← hsum]
      exact hmat ⟨0, by omega⟩ t ht
    · have hsum : (kᵀ *ᵥ (fun i ↦ x i t)) j =
          k ⟨j.val - 1, by omega⟩ j * x ⟨j.val - 1, by omega⟩ t + k j j * x j t +
            k ⟨j.val + 1, hj1⟩ j * x ⟨j.val + 1, hj1⟩ t := by
        simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using
          sum_tridiag_mul_mid k hc.tridiag j hj0 hj1 (fun i ↦ x i t)
      rw [← hsum]
      exact hmat j t ht
    · have hsum : (kᵀ *ᵥ (fun i ↦ x i t)) ⟨n - 1, by omega⟩ =
          k ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ * x ⟨n - 2, by omega⟩ t +
            k ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ * x ⟨n - 1, by omega⟩ t := by
        simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using
          sum_tridiag_mul_last hn k hc.tridiag (fun i ↦ x i t)
      rw [← hsum]
      exact hmat ⟨n - 1, by omega⟩ t ht

/-- Modal exponential representation of compartment trajectories
$x_j(t) = \sum_{i} \beta_i^j \exp(\lambda_i t)$ for $t \ge 0$. -/
def IsModalRepresentation {n : ℕ} (lam : Fin n → ℝ) (β : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ → ℝ) : Prop :=
  ∀ j : Fin n, ∀ t : ℝ, 0 ≤ t → x j t = ∑ i : Fin n, β i j * Real.exp (lam i * t)

/-- Definitional unfolding of `IsModalRepresentation`. -/
theorem isModalRepresentation_def {n : ℕ} (lam : Fin n → ℝ) (β : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ → ℝ) :
    IsModalRepresentation lam β x ↔
      ∀ j : Fin n, ∀ t : ℝ, 0 ≤ t →
        x j t = ∑ i : Fin n, β i j * Real.exp (lam i * t) :=
  Iff.rfl

/-- Characterization of `IsModalRepresentation`. -/
@[simp, grind =]
theorem isModalRepresentation_iff {n : ℕ} {lam : Fin n → ℝ} {β : Matrix (Fin n) (Fin n) ℝ}
    {x : Fin n → ℝ → ℝ} :
    IsModalRepresentation lam β x ↔
      ∀ j : Fin n, ∀ t : ℝ, 0 ≤ t →
        x j t = ∑ i : Fin n, β i j * Real.exp (lam i * t) :=
  Iff.rfl

/-- Bolus injection initial conditions $x_0(0) = a$ and $x_j(0) = 0$ for all $j > 0$. -/
def HasPrimaryInjection {n : ℕ} (hn : 0 < n) (a : ℝ) (x : Fin n → ℝ → ℝ) : Prop :=
  x ⟨0, hn⟩ 0 = a ∧ ∀ j : Fin n, 0 < j.val → x j 0 = 0

/-- Definitional unfolding of `HasPrimaryInjection`. -/
theorem hasPrimaryInjection_def {n : ℕ} (hn : 0 < n) (a : ℝ) (x : Fin n → ℝ → ℝ) :
    HasPrimaryInjection hn a x ↔ x ⟨0, hn⟩ 0 = a ∧ ∀ j : Fin n, 0 < j.val → x j 0 = 0 :=
  Iff.rfl

/-- Characterization of `HasPrimaryInjection`. -/
@[simp, grind =]
theorem hasPrimaryInjection_iff {n : ℕ} {hn : 0 < n} {a : ℝ} {x : Fin n → ℝ → ℝ} :
    HasPrimaryInjection hn a x ↔
      x ⟨0, hn⟩ 0 = a ∧ ∀ j : Fin n, 0 < j.val → x j 0 = 0 :=
  Iff.rfl

/-- Under a modal representation, initial bolus injection $x_0(0) = a$ and $x_j(0) = 0$ ($j > 0$)
is equivalent to $\sum_i \beta_i^0 = a$ and $\sum_i \beta_i^j = 0$ for $j > 0$. -/
theorem hasPrimaryInjection_iff_sum_beta {n : ℕ} {hn : 0 < n} {a : ℝ}
    {lam : Fin n → ℝ} {β : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ → ℝ}
    (hx : IsModalRepresentation lam β x) :
    HasPrimaryInjection hn a x ↔
      (∑ i : Fin n, β i ⟨0, hn⟩ = a) ∧ (∀ j : Fin n, 0 < j.val → ∑ i : Fin n, β i j = 0) := by
  simp only [hasPrimaryInjection_iff, hx _ 0 le_rfl, mul_zero, Real.exp_zero, mul_one]

/-- The modal algebraic equations for each mode $i \in \mathrm{Fin}\, n$:
$\lambda_i \beta_i^0 = k_{0,0} \beta_i^0 + k_{1,0} \beta_i^1$,
$\lambda_i \beta_i^j = k_{j-1,j} \beta_i^{j-1} + k_{j,j} \beta_i^j + k_{j+1,j} \beta_i^{j+1}$
for $0 < j < n - 1$, and
$\lambda_i \beta_i^{n-1} = k_{n-2,n-1} \beta_i^{n-2} + k_{n-1,n-1} \beta_i^{n-1}$. -/
structure IsCatenaryModalSystem {n : ℕ} (hn : 3 < n) (k : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → ℝ) (β : Matrix (Fin n) (Fin n) ℝ) : Prop where
  /-- Mode equation at compartment $j = 0$. -/
  mode_zero : ∀ i : Fin n,
    lam i * β i ⟨0, by omega⟩ =
      k ⟨0, by omega⟩ ⟨0, by omega⟩ * β i ⟨0, by omega⟩ +
        k ⟨1, by omega⟩ ⟨0, by omega⟩ * β i ⟨1, by omega⟩
  /-- Mode equation at interior compartments $0 < j < n - 1$. -/
  mode_mid : ∀ j : Fin n, 0 < j.val → ∀ hj : j.val + 1 < n, ∀ i : Fin n,
    lam i * β i j =
      k ⟨j.val - 1, by omega⟩ j * β i ⟨j.val - 1, by omega⟩ + k j j * β i j +
        k ⟨j.val + 1, hj⟩ j * β i ⟨j.val + 1, hj⟩
  /-- Mode equation at the terminal compartment $j = n - 1$. -/
  mode_last : ∀ i : Fin n,
    lam i * β i ⟨n - 1, by omega⟩ =
      k ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ * β i ⟨n - 2, by omega⟩ +
        k ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ * β i ⟨n - 1, by omega⟩

/-- For any catenary matrix `k`, `IsCatenaryModalSystem` is equivalent to every row of `β` being
an eigenvector of $k^T$ with eigenvalue $\lambda_i$. -/
theorem isCatenaryModalSystem_iff_transpose_mulVec {n : ℕ} {k : Matrix (Fin n) (Fin n) ℝ}
    {k1e : ℝ} (hc : IsCatenaryMatrix k k1e) (lam : Fin n → ℝ) (β : Matrix (Fin n) (Fin n) ℝ) :
    IsCatenaryModalSystem hc.three_lt k lam β ↔
      ∀ i : Fin n, kᵀ *ᵥ (fun j ↦ β i j) = lam i • (fun j ↦ β i j) := by
  have hn := hc.three_lt
  constructor
  · intro hm i
    ext j
    simp only [Pi.smul_apply, smul_eq_mul]
    rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
    · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
      rw [hj_eq]
      have hsum : (kᵀ *ᵥ (fun r ↦ β i r)) ⟨0, by omega⟩ =
          k ⟨0, by omega⟩ ⟨0, by omega⟩ * β i ⟨0, by omega⟩ +
            k ⟨1, by omega⟩ ⟨0, by omega⟩ * β i ⟨1, by omega⟩ := by
        simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using
          sum_tridiag_mul_zero hn k hc.tridiag (fun r ↦ β i r)
      rw [hsum, ← hm.mode_zero i]
    · by_cases hj1 : j.val + 1 < n
      · have hsum : (kᵀ *ᵥ (fun r ↦ β i r)) j =
            k ⟨j.val - 1, by omega⟩ j * β i ⟨j.val - 1, by omega⟩ + k j j * β i j +
              k ⟨j.val + 1, hj1⟩ j * β i ⟨j.val + 1, hj1⟩ := by
          simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using
            sum_tridiag_mul_mid k hc.tridiag j hjpos hj1 (fun r ↦ β i r)
        rw [hsum, ← hm.mode_mid j hjpos hj1 i]
      · have hj_lt : j.val < n := j.isLt
        have hj_eq : j = ⟨n - 1, by omega⟩ := Fin.ext (show j.val = n - 1 by omega)
        rw [hj_eq]
        have hsum : (kᵀ *ᵥ (fun r ↦ β i r)) ⟨n - 1, by omega⟩ =
            k ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ * β i ⟨n - 2, by omega⟩ +
              k ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ * β i ⟨n - 1, by omega⟩ := by
          simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using
            sum_tridiag_mul_last hn k hc.tridiag (fun r ↦ β i r)
        rw [hsum, ← hm.mode_last i]
  · intro heig
    refine ⟨fun i ↦ ?_, fun j hj0 hj1 i ↦ ?_, fun i ↦ ?_⟩
    · have hj := congr_fun (heig i) ⟨0, by omega⟩
      have hsum : (kᵀ *ᵥ (fun r ↦ β i r)) ⟨0, by omega⟩ =
          k ⟨0, by omega⟩ ⟨0, by omega⟩ * β i ⟨0, by omega⟩ +
            k ⟨1, by omega⟩ ⟨0, by omega⟩ * β i ⟨1, by omega⟩ := by
        simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using
          sum_tridiag_mul_zero hn k hc.tridiag (fun r ↦ β i r)
      simpa [hsum, Pi.smul_apply, smul_eq_mul] using hj.symm
    · have hj := congr_fun (heig i) j
      have hsum : (kᵀ *ᵥ (fun r ↦ β i r)) j =
          k ⟨j.val - 1, by omega⟩ j * β i ⟨j.val - 1, by omega⟩ + k j j * β i j +
            k ⟨j.val + 1, hj1⟩ j * β i ⟨j.val + 1, hj1⟩ := by
        simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using
          sum_tridiag_mul_mid k hc.tridiag j hj0 hj1 (fun r ↦ β i r)
      simpa [hsum, Pi.smul_apply, smul_eq_mul] using hj.symm
    · have hj := congr_fun (heig i) ⟨n - 1, by omega⟩
      have hsum : (kᵀ *ᵥ (fun r ↦ β i r)) ⟨n - 1, by omega⟩ =
          k ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ * β i ⟨n - 2, by omega⟩ +
            k ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ * β i ⟨n - 1, by omega⟩ := by
        simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using
          sum_tridiag_mul_last hn k hc.tridiag (fun r ↦ β i r)
      simpa [hsum, Pi.smul_apply, smul_eq_mul] using hj.symm

/-- Moments $\Delta_j^l = \sum_i \lambda_i^l \beta_i^j$ associated to eigenvalues `lam` and
elementary mass matrix `β`. -/
def delta {n : ℕ} (lam : Fin n → ℝ) (β : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) (l : ℕ) : ℝ :=
  ∑ i : Fin n, lam i ^ l * β i j

/-- Definitional unfolding of `delta`. -/
theorem delta_def {n : ℕ} (lam : Fin n → ℝ) (β : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) (l : ℕ) :
    delta lam β j l = ∑ i : Fin n, lam i ^ l * β i j := by rfl

/-- Evaluation of `delta` at $(j, l)$. -/
@[simp, grind =]
theorem delta_apply {n : ℕ} (lam : Fin n → ℝ) (β : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) (l : ℕ) :
    delta lam β j l = ∑ i : Fin n, lam i ^ l * β i j := by rfl

/-- Permuting the mode index leaves every moment $\Delta_j^l$ invariant. -/
theorem delta_reindex {n : ℕ} (σ : Equiv.Perm (Fin n)) (lam : Fin n → ℝ)
    (β : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) (l : ℕ) :
    delta (fun i ↦ lam (σ i)) (Matrix.of fun i r ↦ β (σ i) r) j l = delta lam β j l := by
  simp only [delta_apply, Matrix.of_apply]
  exact Equiv.sum_comp σ (fun i ↦ lam i ^ l * β i j)

/-! ### 3. Half-Line Exponential Linear Independence and Modal Bridge -/

private lemma iteratedDeriv_rexp_const_mul (r x : ℝ) (m : ℕ) :
    iteratedDeriv m (fun t : ℝ ↦ Real.exp (r * t)) x = r ^ m * Real.exp (r * x) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    have hfun : deriv (fun t : ℝ ↦ Real.exp (r * t)) = fun t : ℝ ↦ r * Real.exp (r * t) := by
      ext t
      have hl : HasDerivAt (fun s : ℝ ↦ r * s) r t := by
        simpa only [mul_one] using (hasDerivAt_id' t).const_mul r
      exact ((hl.exp).congr_deriv (mul_comm _ _)).deriv
    rw [iteratedDeriv_succ', hfun]
    have hcd : ContDiff ℝ m (fun t : ℝ ↦ Real.exp (r * t)) :=
      ((contDiff_id.const_smul r).exp).of_le le_top
    rw [iteratedDeriv_const_mul_field, ih x]
    ring

/-- Half-line exponential linear independence: if `lam : Fin n → ℝ` is injective and a finite
exponential sum $\sum_i c_i \exp(\lambda_i t)$ vanishes for all $t \ge 0$, then $c = 0$. -/
theorem eq_zero_of_sum_mul_rexp_eq_zero_on_Ici {n : ℕ} {lam c : Fin n → ℝ}
    (hlam : Function.Injective lam)
    (h : ∀ t : ℝ, 0 ≤ t → ∑ i : Fin n, c i * Real.exp (lam i * t) = 0) :
    c = 0 := by
  have hscaled : (fun i : Fin n ↦ c i * Real.exp (lam i)) = 0 := by
    refine Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hlam fun m ↦ ?_
    have hev : (fun t : ℝ ↦ ∑ i : Fin n, c i * Real.exp (lam i * t)) =ᶠ[nhds (1 : ℝ)]
        (fun _ : ℝ ↦ (0 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
      exact h t ht.le
    have hderiv0 : iteratedDeriv (m : ℕ)
        (fun t : ℝ ↦ ∑ i : Fin n, c i * Real.exp (lam i * t)) 1 = 0 := by
      rw [hev.iteratedDeriv_eq, iteratedDeriv_fun_const_zero]
    have hcd : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        ContDiffAt ℝ (m : ℕ) (fun t : ℝ ↦ c i * Real.exp (lam i * t)) 1 :=
      fun i _ ↦ ((((contDiff_id.const_smul (lam i)).exp).const_smul (c i)).of_le le_top).contDiffAt
    rw [iteratedDeriv_fun_sum hcd] at hderiv0
    have hterm : ∑ i : Fin n,
        iteratedDeriv (m : ℕ) (fun t : ℝ ↦ c i * Real.exp (lam i * t)) 1 =
        ∑ i : Fin n, (c i * Real.exp (lam i)) * lam i ^ (m : ℕ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_rexp_const_mul, mul_one]
      ring
    rwa [hterm] at hderiv0
  ext i
  have hi := congr_fun hscaled i
  exact (mul_eq_zero.mp hi).resolve_right (Real.exp_ne_zero _)

/-- Uniqueness of modal parameters up to a unique mode permutation: if two $n$-term exponential
sums with pairwise distinct exponents agree on $[0, \infty)$ and the first sum has all nonzero
coefficients, then their exponents and coefficients agree up to a unique permutation of
`Fin n`. -/
theorem modal_params_unique_up_to_perm {n : ℕ} {lam₁ lam₂ c₁ c₂ : Fin n → ℝ}
    (hlam₁ : Function.Injective lam₁) (hlam₂ : Function.Injective lam₂)
    (hc₁ : ∀ i : Fin n, c₁ i ≠ 0)
    (heq : ∀ t : ℝ, 0 ≤ t →
      ∑ i : Fin n, c₁ i * Real.exp (lam₁ i * t) =
        ∑ i : Fin n, c₂ i * Real.exp (lam₂ i * t)) :
    ∃! σ : Equiv.Perm (Fin n),
      (∀ i : Fin n, lam₂ (σ i) = lam₁ i) ∧ ∀ i : Fin n, c₂ (σ i) = c₁ i := by
  classical
  let S : Finset ℝ := Finset.univ.image lam₁ ∪ Finset.univ.image lam₂
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let μ : Fin S.card → ℝ := fun r ↦ (e r : ℝ)
  have hμ_inj : Function.Injective μ := Subtype.val_injective.comp e.injective
  let w : Fin S.card → ℝ := fun r ↦
    (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ lam₁ i = μ r), c₁ i) -
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ lam₂ j = μ r), c₂ j)
  have hsum_zero : ∀ t : ℝ, 0 ≤ t → ∑ r : Fin S.card, w r * Real.exp (μ r * t) = 0 := by
    intro t ht
    have hsplit : ∑ r : Fin S.card, w r * Real.exp (μ r * t) =
        (∑ r : Fin S.card,
          (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ lam₁ i = μ r), c₁ i) *
            Real.exp (μ r * t)) -
        (∑ r : Fin S.card,
          (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ lam₂ j = μ r), c₂ j) *
            Real.exp (μ r * t)) := by
      simp only [w, sub_mul, Finset.sum_sub_distrib]
    have hpart (lam c : Fin n → ℝ) (hsub : ∀ i : Fin n, lam i ∈ S) :
        ∑ r : Fin S.card,
          (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ lam i = μ r), c i) *
            Real.exp (μ r * t) =
          ∑ i : Fin n, c i * Real.exp (lam i * t) := by
      have h1 : ∀ r : Fin S.card,
          (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ lam i = μ r), c i) *
            Real.exp (μ r * t) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ lam i = μ r),
            c i * Real.exp (lam i * t) := by
        intro r
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [(Finset.mem_filter.mp hi).2]
      simp_rw [h1]
      have h2 := (Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin S.card)))
        (g := fun i : Fin n ↦ e.symm ⟨lam i, hsub i⟩)
        (f := fun i : Fin n ↦ c i * Real.exp (lam i * t))
        (fun _ _ ↦ Finset.mem_univ _))
      refine Eq.trans ?_ h2
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, μ]
      constructor
      · intro h
        apply e.injective
        apply Subtype.ext
        simpa only [Equiv.apply_symm_apply] using h
      · intro h
        have h' := congrArg (fun x : Fin S.card ↦ (e x : ℝ)) h
        simpa only [Equiv.apply_symm_apply] using h'
    have hsub₁ : ∀ i : Fin n, lam₁ i ∈ S := fun i ↦
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hsub₂ : ∀ i : Fin n, lam₂ i ∈ S := fun i ↦
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    rw [hsplit, hpart lam₁ c₁ hsub₁, hpart lam₂ c₂ hsub₂, heq t ht, sub_self]
  have hw_zero : ∀ r : Fin S.card, w r = 0 :=
    fun r ↦ congr_fun (eq_zero_of_sum_mul_rexp_eq_zero_on_Ici hμ_inj hsum_zero) r
  have hexists : ∀ i : Fin n, ∃ j : Fin n, lam₂ j = lam₁ i ∧ c₂ j = c₁ i := by
    intro i
    let r : Fin S.card := e.symm ⟨lam₁ i,
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
    have hμr : μ r = lam₁ i := by simp [μ, r]
    have hf1 : Finset.univ.filter (fun k : Fin n ↦ lam₁ k = μ r) = {i} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hμr]
      exact ⟨fun h ↦ hlam₁ h, fun h ↦ h ▸ rfl⟩
    have hsum_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ lam₂ j = lam₁ i), c₂ j = c₁ i := by
      have hw0 := hw_zero r
      dsimp [w] at hw0
      rw [hf1, Finset.sum_singleton, hμr] at hw0
      linarith
    have hne : (Finset.univ.filter (fun j : Fin n ↦ lam₂ j = lam₁ i)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty] at hsum_eq
      exact hc₁ i hsum_eq.symm
    rcases hne with ⟨j, hj⟩
    have hj_eq : lam₂ j = lam₁ i := (Finset.mem_filter.mp hj).2
    have hf2 : Finset.univ.filter (fun k : Fin n ↦ lam₂ k = lam₁ i) = {j} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ hlam₂ (h.trans hj_eq.symm), fun h ↦ h ▸ hj_eq⟩
    rw [hf2, Finset.sum_singleton] at hsum_eq
    exact ⟨j, hj_eq, hsum_eq⟩
  let f : Fin n → Fin n := fun i ↦ (hexists i).choose
  have hf_lam : ∀ i : Fin n, lam₂ (f i) = lam₁ i := fun i ↦ (hexists i).choose_spec.1
  have hf_c : ∀ i : Fin n, c₂ (f i) = c₁ i := fun i ↦ (hexists i).choose_spec.2
  have hf_inj : Function.Injective f := fun i₁ i₂ h ↦
    hlam₁ (by rw [← hf_lam i₁, ← hf_lam i₂, h])
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨σ, ⟨hf_lam, hf_c⟩, fun τ hτ ↦ ?_⟩
  exact Equiv.ext fun i ↦ hlam₂ ((hτ.1 i).trans (hf_lam i).symm)

private lemma hasDerivWithinAt_modal_sum {n : ℕ} (lam : Fin n → ℝ) (w : Fin n → ℝ)
    (t : ℝ) :
    HasDerivWithinAt (fun s : ℝ ↦ ∑ i : Fin n, w i * Real.exp (lam i * s))
      (∑ i : Fin n, (lam i * w i) * Real.exp (lam i * t)) (Set.Ici 0) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ ∑ i : Fin n, w i * Real.exp (lam i * s))
      (∑ i : Fin n, (lam i * w i) * Real.exp (lam i * t)) t := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hl : HasDerivAt (fun s : ℝ ↦ lam i * s) (lam i) t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (lam i)
    exact ((hl.exp).const_mul (w i)).congr_deriv (by ring)
  exact hd.hasDerivWithinAt

/-- Any modal representation whose mode rows satisfy `IsCatenaryModalSystem` is a solution of
the catenary differential system `IsCatenaryODESolution` on $[0, \infty)$. -/
theorem isCatenaryODESolution_of_modal {n : ℕ} {hn : 3 < n} {k : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} {β : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ → ℝ}
    (hx : IsModalRepresentation lam β x) (hm : IsCatenaryModalSystem hn k lam β) :
    IsCatenaryODESolution hn k x := by
  have hcongr (j : Fin n) : Set.EqOn (x j) (fun s : ℝ ↦ ∑ i : Fin n, β i j * Real.exp (lam i * s))
      (Set.Ici 0) :=
    fun s hs ↦ hx j s hs
  have hmul (c : ℝ) (f : Fin n → ℝ) (t : ℝ) :
      c * ∑ i : Fin n, f i * Real.exp (lam i * t) =
        ∑ i : Fin n, (c * f i) * Real.exp (lam i * t) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  refine ⟨fun t ht ↦ ?_, fun j hj0 hj1 t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have h1 := (hasDerivWithinAt_modal_sum lam (fun i ↦ β i ⟨0, by omega⟩) t).congr
      (hcongr ⟨0, by omega⟩) (hcongr ⟨0, by omega⟩ ht)
    convert h1 using 1
    rw [hx ⟨0, by omega⟩ t ht, hx ⟨1, by omega⟩ t ht, hmul, hmul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hm.mode_zero i]; ring
  · have h1 := (hasDerivWithinAt_modal_sum lam (fun i ↦ β i j) t).congr
      (hcongr j) (hcongr j ht)
    convert h1 using 1
    rw [hx ⟨j.val - 1, by omega⟩ t ht, hx j t ht, hx ⟨j.val + 1, hj1⟩ t ht, hmul, hmul, hmul,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hm.mode_mid j hj0 hj1 i]; ring
  · have h1 := (hasDerivWithinAt_modal_sum lam (fun i ↦ β i ⟨n - 1, by omega⟩) t).congr
      (hcongr ⟨n - 1, by omega⟩) (hcongr ⟨n - 1, by omega⟩ ht)
    convert h1 using 1
    rw [hx ⟨n - 2, by omega⟩ t ht, hx ⟨n - 1, by omega⟩ t ht, hmul, hmul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hm.mode_last i]; ring

private lemma modal_deriv_eq_of_hasDerivWithinAt {n : ℕ} {lam : Fin n → ℝ}
    {β : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ → ℝ}
    (hx : IsModalRepresentation lam β x) {j : Fin n} {g : ℝ → ℝ}
    (hode : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt (x j) (g t) (Set.Ici 0) t)
    {t : ℝ} (ht : 0 < t) :
    ∑ i : Fin n, (lam i * β i j) * Real.exp (lam i * t) = g t := by
  have h1 : HasDerivWithinAt (fun s : ℝ ↦ ∑ i : Fin n, β i j * Real.exp (lam i * s))
      (∑ i : Fin n, (lam i * β i j) * Real.exp (lam i * t)) (Set.Ici 0) t :=
    hasDerivWithinAt_modal_sum lam (fun i ↦ β i j) t
  have hcongr : Set.EqOn (x j) (fun s : ℝ ↦ ∑ i : Fin n, β i j * Real.exp (lam i * s))
      (Set.Ici 0) :=
    fun s hs ↦ hx j s hs
  have h2 : HasDerivWithinAt (x j)
      (∑ i : Fin n, (lam i * β i j) * Real.exp (lam i * t)) (Set.Ici 0) t :=
    h1.congr hcongr (hcongr ht.le)
  exact (h2.hasDerivAt (Ici_mem_nhds ht)).unique
    ((hode t ht.le).hasDerivAt (Ici_mem_nhds ht))

/-- Derivation of the modal algebraic system `IsCatenaryModalSystem` from the differential system
`IsCatenaryODESolution` and pairwise distinctness of eigenvalues `Function.Injective lam`. -/
theorem isCatenaryModalSystem_of_ode {n : ℕ} {hn : 3 < n} {k : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} {β : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ → ℝ}
    (hlam : Function.Injective lam) (hx : IsModalRepresentation lam β x)
    (hode : IsCatenaryODESolution hn k x) :
    IsCatenaryModalSystem hn k lam β := by
  have hextract : ∀ (c : Fin n → ℝ),
      (∀ t : ℝ, 0 < t → ∑ i : Fin n, c i * Real.exp (lam i * t) = 0) →
      ∀ i : Fin n, c i = 0 := by
    intro c hc i
    have hshift : ∀ s : ℝ, 0 ≤ s →
        ∑ r : Fin n, (c r * Real.exp (lam r)) * Real.exp (lam r * s) = 0 := by
      intro s hs
      have hs1 : 0 < s + 1 := by linarith
      have h0 := hc (s + 1) hs1
      refine Eq.trans ?_ h0
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [mul_add, mul_one, Real.exp_add]
      ring
    have hz := congr_fun (eq_zero_of_sum_mul_rexp_eq_zero_on_Ici hlam hshift) i
    exact (mul_eq_zero.mp hz).resolve_right (Real.exp_ne_zero _)
  have hmul (c : ℝ) (f : Fin n → ℝ) (t : ℝ) :
      ∑ r : Fin n, (c * f r) * Real.exp (lam r * t) =
        c * ∑ r : Fin n, f r * Real.exp (lam r * t) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by ring
  refine ⟨fun i ↦ ?_, fun j hj0 hj1 i ↦ ?_, fun i ↦ ?_⟩
  · have hzero : ∀ t : ℝ, 0 < t →
        ∑ r : Fin n, (lam r * β r ⟨0, by omega⟩ -
          (k ⟨0, by omega⟩ ⟨0, by omega⟩ * β r ⟨0, by omega⟩ +
            k ⟨1, by omega⟩ ⟨0, by omega⟩ * β r ⟨1, by omega⟩)) *
          Real.exp (lam r * t) = 0 := by
      intro t ht
      have hd := modal_deriv_eq_of_hasDerivWithinAt hx hode.deriv_zero ht
      rw [hx ⟨0, by omega⟩ t ht.le, hx ⟨1, by omega⟩ t ht.le] at hd
      simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [hmul, hmul, hd, sub_self]
    exact sub_eq_zero.mp (hextract _ hzero i)
  · have hzero : ∀ t : ℝ, 0 < t →
        ∑ r : Fin n, (lam r * β r j -
          (k ⟨j.val - 1, by omega⟩ j * β r ⟨j.val - 1, by omega⟩ + k j j * β r j +
            k ⟨j.val + 1, hj1⟩ j * β r ⟨j.val + 1, hj1⟩)) *
          Real.exp (lam r * t) = 0 := by
      intro t ht
      have hd := modal_deriv_eq_of_hasDerivWithinAt hx (hode.deriv_mid j hj0 hj1) ht
      rw [hx ⟨j.val - 1, by omega⟩ t ht.le, hx j t ht.le, hx ⟨j.val + 1, hj1⟩ t ht.le] at hd
      simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [hmul, hmul, hmul, hd, sub_self]
    exact sub_eq_zero.mp (hextract _ hzero i)
  · have hzero : ∀ t : ℝ, 0 < t →
        ∑ r : Fin n, (lam r * β r ⟨n - 1, by omega⟩ -
          (k ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ * β r ⟨n - 2, by omega⟩ +
            k ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ * β r ⟨n - 1, by omega⟩)) *
          Real.exp (lam r * t) = 0 := by
      intro t ht
      have hd := modal_deriv_eq_of_hasDerivWithinAt hx hode.deriv_last ht
      rw [hx ⟨n - 2, by omega⟩ t ht.le, hx ⟨n - 1, by omega⟩ t ht.le] at hd
      simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [hmul, hmul, hd, sub_self]
    exact sub_eq_zero.mp (hextract _ hzero i)

end Papers.arxiv_2112_06268
