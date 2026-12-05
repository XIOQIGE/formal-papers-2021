module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian R. La Cour, James E. Troupe, Hans M.
   Mark, "Classical Simulated Annealing Using Quantum Analogues", arXiv:2104.14502,
   https://arxiv.org/abs/2104.14502, DOI: https://doi.org/10.1007/s10955-016-1570-4. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2104_14502.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Benchmark Ising Problem Classes and Time-to-Solution Metric (`arXiv:2104.14502`)

This module formalizes the exact mathematical structure of the four Ising problem families and
the time-to-solution (TTS) metric from Sections 3.1–3.5 of Brian R. La Cour, James E. Troupe,
and Hans M. Mark, *Classical Simulated Annealing Using Quantum Analogues* (`arXiv:2104.14502`,
`paper.md`, lines 78–137):

* **False minimum problem (Section 3.1, `paper.md:78–83`)**: external field `falseMinField n ε`,
  the coupling-independent energy gap `E(allUp) - E(allDown) = n * ε` for even `n`, sufficient
  ferromagnetic conditions making `allUp` a strict single-spin-flip local minimum, and an
  explicit `n = 4 * m` weak-strong `K_{2,2}` cluster realization (`falseMinClusterCoupling m`)
  whose unique global minimum is `allDown` (`x = 0`) and whose strict false local minimum is
  `allUp` (`x = 2^(4m) - 1`).
* **Zero coupling problem (Section 3.2, `paper.md:84–99`)**: exact global minimizer
  `zeroCouplingOpt h`, `T_0 = ∑ |h_i|` (`= n` when `h_i = ±1`), Hamming-distance energy formula
  `E(s) = 2 d(s, s*) - n` for `h_i = ±1`, and absence of false local minima.
* **Uniform and Gaussian spin-glass problems (Sections 3.3–3.4, `paper.md:100–129`)**: `ℤ₂`
  spin-flip symmetry `E(-s) = E(s)` yielding at least two global minima for `n ≥ 1`, quadratic
  initial temperature `T_0 = n(n - 1)` for uniform `±1` couplings, and energy-gap quantization
  in integer multiples of `4`.
* **Time to solution (Section 3.5, `paper.md:135`)**: `timeToSolution q p_s t_a` and
  `timeToSolution99`, exact cumulative success identity `1 - (1 - p_s)^(TTS / t_a) = q`,
  positivity, and strict antitonicity in `p_s ∈ (0, 1)`.
-/

public section

namespace Papers.arxiv_2104_14502

/-! ### Section 3.1: False Minimum Problem (`paper.md:78–83`) -/

/-- External magnetic fields for the false minimum ("weak-strong cluster networks") problem
(`paper.md:80`): `h_i = 1 - ε` on the first half `i < n / 2` and `h_i = -1` on the second half. -/
def falseMinField (n : ℕ) (ε : ℝ) : Fin n → ℝ :=
  fun i ↦ if (i : ℕ) < n / 2 then 1 - ε else -1

/-- On the weak half `i < n / 2`, `falseMinField n ε i = 1 - ε`. -/
theorem falseMinField_of_lt {n : ℕ} {ε : ℝ} {i : Fin n} (hi : (i : ℕ) < n / 2) :
    falseMinField n ε i = 1 - ε := by
  unfold falseMinField
  exact ite_eq_left hi

/-- On the strong half `n / 2 ≤ i`, `falseMinField n ε i = -1`. -/
theorem falseMinField_of_ge {n : ℕ} {ε : ℝ} {i : Fin n} (hi : n / 2 ≤ (i : ℕ)) :
    falseMinField n ε i = -1 := by
  unfold falseMinField
  exact ite_eq_right (not_lt.mpr hi)

/-- Energy gap between the all-up false minimum (`x = N - 1`) and the all-down global minimum
(`x = 0`) for the false minimum problem (`paper.md:80`): `ΔE = n * ε` for any even `n` and any
coupling matrix `J`. -/
theorem falseMin_energy_gap {n : ℕ} (hn : Even n) (ε : ℝ) (J : Matrix (Fin n) (Fin n) ℝ) :
    (IsingInstance.mk (falseMinField n ε) J).energy (allUp n) -
      (IsingInstance.mk (falseMinField n ε) J).energy (allDown n) = (n : ℝ) * ε := by
  rw [IsingInstance.energy_allUp_sub_allDown]
  have hsum : ∑ i : Fin n, falseMinField n ε i = -((n / 2 : ℕ) : ℝ) * ε := by
    unfold falseMinField
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hcard1 : (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < n / 2).card = n / 2 := by
      have heq :
          (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < n / 2) =
            (Finset.univ : Finset (Fin (n / 2))).map
              ⟨fun j ↦ ⟨j.val, by omega⟩, fun a b hab ↦ Fin.ext (Fin.mk.inj hab)⟩ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · intro hi
          exact ⟨⟨i.val, hi⟩, rfl⟩
        · rintro ⟨j, rfl⟩
          exact j.isLt
      rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hcard2 : (Finset.univ.filter fun i : Fin n ↦ ¬ (i : ℕ) < n / 2).card = n / 2 := by
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n))) (p := fun i : Fin n ↦ (i : ℕ) < n / 2)
      rw [Finset.card_univ, Fintype.card_fin, hcard1] at htot
      obtain ⟨k, rfl⟩ := hn
      omega
    rw [hcard1, hcard2]
    ring
  rw [hsum]
  obtain ⟨k, rfl⟩ := hn
  have hk : (k + k) / 2 = k := by omega
  rw [hk]
  push_cast
  ring

/-- Whenever a symmetric zero-diagonal coupling matrix `J` has ferromagnetic row sums exceeding
`1 / 2`, the all-up state `allUp n` is a strict single-spin-flip local minimum of the false
minimum problem for `ε < 1` (`paper.md:80`). -/
theorem falseMin_allUp_isStrictLocalMin {n : ℕ} {ε : ℝ} (hε1 : ε < 1)
    {J : Matrix (Fin n) (Fin n) ℝ} (hsymm : J.IsSymm) (hdiag : ∀ i, J i i = 0)
    (hdeg : ∀ i : Fin n, (1 / 2 : ℝ) < ∑ j : Fin n, J i j) :
    (IsingInstance.mk (falseMinField n ε) J).IsStrictLocalMin (allUp n) := by
  rw [IsingInstance.isStrictLocalMin_iff]
  intro k
  have hsub := (IsingInstance.mk (falseMinField n ε) J).energy_flipSpin_sub_of_symm
    hsymm hdiag (allUp n) k
  simp only [allUp_apply, Units.val_one, Int.cast_one, mul_one] at hsub
  have hdk := hdeg k
  have hfield : -1 ≤ falseMinField n ε k := by
    unfold falseMinField
    by_cases hk : (k : ℕ) < n / 2
    · rw [ite_eq_left hk]; linarith
    · rw [ite_eq_right hk]
  linarith

/-- Explicit ferromagnetic weak-strong `K_{2,2}` cluster coupling on `n = 4 * m` spins
(`paper.md:80`): pairs `{2b, 2b + 1}` in the weak half (`i < 2m`) are coupled with weight `1`
to pairs `{2m + 2b, 2m + 2b + 1}` in the strong half (`i ≥ 2m`). -/
def falseMinClusterCoupling (m : ℕ) : Matrix (Fin (4 * m)) (Fin (4 * m)) ℝ :=
  Matrix.of fun i j ↦
    if ((i : ℕ) < 2 * m ∧ 2 * m ≤ (j : ℕ) ∧ (i : ℕ) / 2 = ((j : ℕ) - 2 * m) / 2) ∨
        (2 * m ≤ (i : ℕ) ∧ (j : ℕ) < 2 * m ∧ ((i : ℕ) - 2 * m) / 2 = (j : ℕ) / 2) then 1
    else 0

/-- `falseMinClusterCoupling m` is symmetric. -/
theorem falseMinClusterCoupling_isSymm (m : ℕ) : (falseMinClusterCoupling m).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, falseMinClusterCoupling, Matrix.of_apply]
  congr 1
  apply propext
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact Or.inr ⟨h2, h1, h3.symm⟩
    · exact Or.inl ⟨h2, h1, h3.symm⟩
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact Or.inr ⟨h2, h1, h3.symm⟩
    · exact Or.inl ⟨h2, h1, h3.symm⟩

/-- `falseMinClusterCoupling m` has zero diagonal. -/
theorem falseMinClusterCoupling_diag (m : ℕ) (i : Fin (4 * m)) :
    falseMinClusterCoupling m i i = 0 := by
  simp only [falseMinClusterCoupling, Matrix.of_apply]
  have h : ¬ (((i : ℕ) < 2 * m ∧ 2 * m ≤ (i : ℕ) ∧ (i : ℕ) / 2 = ((i : ℕ) - 2 * m) / 2) ∨
      (2 * m ≤ (i : ℕ) ∧ (i : ℕ) < 2 * m ∧ ((i : ℕ) - 2 * m) / 2 = (i : ℕ) / 2)) := by
    omega
  exact ite_eq_right h

/-- Every spin in `falseMinClusterCoupling m` has coupling row sum `2`. -/
theorem falseMinClusterCoupling_row_sum (m : ℕ) (i : Fin (4 * m)) :
    ∑ j : Fin (4 * m), falseMinClusterCoupling m i j = 2 := by
  have hi := i.isLt
  by_cases hlt : (i : ℕ) < 2 * m
  · set b : ℕ := (i : ℕ) / 2
    have hb : b < m := by omega
    let j₁ : Fin (4 * m) := ⟨2 * m + 2 * b, by omega⟩
    let j₂ : Fin (4 * m) := ⟨2 * m + 2 * b + 1, by omega⟩
    have hjne : j₁ ≠ j₂ := by
      intro h
      have := congrArg Fin.val h
      simp only [j₁, j₂] at this
      omega
    have hfilt : (Finset.univ.filter fun j : Fin (4 * m) ↦
        ((i : ℕ) < 2 * m ∧ 2 * m ≤ (j : ℕ) ∧ (i : ℕ) / 2 = ((j : ℕ) - 2 * m) / 2) ∨
        (2 * m ≤ (i : ℕ) ∧ (j : ℕ) < 2 * m ∧ ((i : ℕ) - 2 * m) / 2 = (j : ℕ) / 2)) = {j₁, j₂} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff, j₁, j₂]
      omega
    calc
      ∑ j : Fin (4 * m), falseMinClusterCoupling m i j
          = ((Finset.univ.filter fun j : Fin (4 * m) ↦
              ((i : ℕ) < 2 * m ∧ 2 * m ≤ (j : ℕ) ∧ (i : ℕ) / 2 = ((j : ℕ) - 2 * m) / 2) ∨
              (2 * m ≤ (i : ℕ) ∧ (j : ℕ) < 2 * m ∧
                ((i : ℕ) - 2 * m) / 2 = (j : ℕ) / 2)).card : ℝ) := by
            rw [← Finset.sum_boole]; rfl
      _ = 2 := by rw [hfilt, Finset.card_pair hjne]; norm_num
  · set b : ℕ := ((i : ℕ) - 2 * m) / 2
    have hb : b < m := by omega
    let j₁ : Fin (4 * m) := ⟨2 * b, by omega⟩
    let j₂ : Fin (4 * m) := ⟨2 * b + 1, by omega⟩
    have hjne : j₁ ≠ j₂ := by
      intro h
      have := congrArg Fin.val h
      simp only [j₁, j₂] at this
      omega
    have hfilt : (Finset.univ.filter fun j : Fin (4 * m) ↦
        ((i : ℕ) < 2 * m ∧ 2 * m ≤ (j : ℕ) ∧ (i : ℕ) / 2 = ((j : ℕ) - 2 * m) / 2) ∨
        (2 * m ≤ (i : ℕ) ∧ (j : ℕ) < 2 * m ∧ ((i : ℕ) - 2 * m) / 2 = (j : ℕ) / 2)) = {j₁, j₂} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff, j₁, j₂]
      omega
    calc
      ∑ j : Fin (4 * m), falseMinClusterCoupling m i j
          = ((Finset.univ.filter fun j : Fin (4 * m) ↦
              ((i : ℕ) < 2 * m ∧ 2 * m ≤ (j : ℕ) ∧ (i : ℕ) / 2 = ((j : ℕ) - 2 * m) / 2) ∨
              (2 * m ≤ (i : ℕ) ∧ (j : ℕ) < 2 * m ∧
                ((i : ℕ) - 2 * m) / 2 = (j : ℕ) / 2)).card : ℝ) := by
            rw [← Finset.sum_boole]; rfl
      _ = 2 := by rw [hfilt, Finset.card_pair hjne]; norm_num

/-- Energy of a single 4-spin weak-strong `K_{2,2}` cluster block. -/
private def blockEnergy (ε : ℝ) (a₁ a₂ b₁ b₂ : ℤˣ) : ℝ :=
  -((1 - ε) * ((a₁ : ℝ) + (a₂ : ℝ)) - ((b₁ : ℝ) + (b₂ : ℝ)) +
    2 * ((a₁ : ℝ) + (a₂ : ℝ)) * ((b₁ : ℝ) + (b₂ : ℝ)))

/-- On a single 4-spin block with `0 < ε < 1`, `(-1, -1, -1, -1)` is the unique minimizer of
`blockEnergy ε`. -/
private theorem blockEnergy_min {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (a₁ a₂ b₁ b₂ : ℤˣ) :
    blockEnergy ε (-1) (-1) (-1) (-1) ≤ blockEnergy ε a₁ a₂ b₁ b₂ ∧
      (blockEnergy ε a₁ a₂ b₁ b₂ = blockEnergy ε (-1) (-1) (-1) (-1) →
        a₁ = -1 ∧ a₂ = -1 ∧ b₁ = -1 ∧ b₂ = -1) := by
  unfold blockEnergy
  rcases Int.units_eq_one_or a₁ with rfl | rfl <;>
    rcases Int.units_eq_one_or a₂ with rfl | rfl <;>
    rcases Int.units_eq_one_or b₁ with rfl | rfl <;>
    rcases Int.units_eq_one_or b₂ with rfl | rfl <;>
    simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg] <;>
    constructor
  all_goals first
    | linarith
    | (intro h; linarith)
    | (intro _; simp)

/-- Helper indexing a `4 * m`-spin configuration into `m` blocks of `4` spins. -/
private def blockEquiv (m : ℕ) : Fin m × Fin 4 ≃ Fin (4 * m) where
  toFun p :=
    match p.2 with
    | ⟨0, _⟩ => ⟨2 * p.1.val, by omega⟩
    | ⟨1, _⟩ => ⟨2 * p.1.val + 1, by omega⟩
    | ⟨2, _⟩ => ⟨2 * m + 2 * p.1.val, by omega⟩
    | ⟨3, _⟩ => ⟨2 * m + 2 * p.1.val + 1, by omega⟩
  invFun i :=
    if h : (i : ℕ) < 2 * m then
      (⟨(i : ℕ) / 2, by omega⟩, if (i : ℕ) % 2 = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩)
    else
      (⟨((i : ℕ) - 2 * m) / 2, by have := i.isLt; omega⟩,
        if ((i : ℕ) - 2 * m) % 2 = 0 then ⟨2, by decide⟩ else ⟨3, by decide⟩)
  left_inv p := by
    rcases p with ⟨b, r⟩
    have hb := b.isLt
    fin_cases r
    · dsimp only
      rw [dite_eq_left (by omega : 2 * b.val < 2 * m),
        ite_eq_left (by omega : 2 * b.val % 2 = 0)]
      exact Prod.ext (Fin.ext (by dsimp only; omega)) rfl
    · dsimp only
      rw [dite_eq_left (by omega : 2 * b.val + 1 < 2 * m),
        ite_eq_right (by omega : ¬ (2 * b.val + 1) % 2 = 0)]
      exact Prod.ext (Fin.ext (by dsimp only; omega)) rfl
    · dsimp only
      rw [dite_eq_right (by omega : ¬ 2 * m + 2 * b.val < 2 * m),
        ite_eq_left (by omega : (2 * m + 2 * b.val - 2 * m) % 2 = 0)]
      exact Prod.ext (Fin.ext (by dsimp only; omega)) rfl
    · dsimp only
      rw [dite_eq_right (by omega : ¬ 2 * m + 2 * b.val + 1 < 2 * m),
        ite_eq_right (by omega : ¬ (2 * m + 2 * b.val + 1 - 2 * m) % 2 = 0)]
      exact Prod.ext (Fin.ext (by dsimp only; omega)) rfl
  right_inv i := by
    have hi := i.isLt
    dsimp only
    by_cases h : (i : ℕ) < 2 * m
    · rw [dite_eq_left h]
      by_cases hp : (i : ℕ) % 2 = 0
      · rw [ite_eq_left hp]; exact Fin.ext (by dsimp only; omega)
      · rw [ite_eq_right hp]; exact Fin.ext (by dsimp only; omega)
    · rw [dite_eq_right h]
      by_cases hp : ((i : ℕ) - 2 * m) % 2 = 0
      · rw [ite_eq_left hp]; exact Fin.ext (by dsimp only; omega)
      · rw [ite_eq_right hp]; exact Fin.ext (by dsimp only; omega)

/-- Block decomposition of the Ising energy on `falseMinClusterCoupling m`. -/
private theorem energy_falseMinCluster_eq_sum (m : ℕ) (ε : ℝ) (s : SpinConfig (4 * m)) :
    (IsingInstance.mk (falseMinField (4 * m) ε) (falseMinClusterCoupling m)).energy s =
      ∑ b : Fin m,
        blockEnergy ε (s (blockEquiv m (b, 0))) (s (blockEquiv m (b, 1)))
          (s (blockEquiv m (b, 2))) (s (blockEquiv m (b, 3))) := by
  rw [IsingInstance.energy_mk]
  have hfield :
      ∑ i : Fin (4 * m), falseMinField (4 * m) ε i * (s i : ℝ) =
        ∑ b : Fin m,
          ((1 - ε) * ((s (blockEquiv m (b, 0)) : ℝ) + (s (blockEquiv m (b, 1)) : ℝ)) -
            ((s (blockEquiv m (b, 2)) : ℝ) + (s (blockEquiv m (b, 3)) : ℝ))) := by
    rw [← Equiv.sum_comp (blockEquiv m), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Fin.sum_univ_four]
    have hb := b.isLt
    have h0 : falseMinField (4 * m) ε (blockEquiv m (b, 0)) = 1 - ε := by
      simp only [falseMinField, blockEquiv, Equiv.coe_fn_mk]
      exact ite_eq_left (by omega)
    have h1 : falseMinField (4 * m) ε (blockEquiv m (b, 1)) = 1 - ε := by
      simp only [falseMinField, blockEquiv, Equiv.coe_fn_mk]
      exact ite_eq_left (by omega)
    have h2 : falseMinField (4 * m) ε (blockEquiv m (b, 2)) = -1 := by
      simp only [falseMinField, blockEquiv, Equiv.coe_fn_mk]
      exact ite_eq_right (by omega)
    have h3 : falseMinField (4 * m) ε (blockEquiv m (b, 3)) = -1 := by
      simp only [falseMinField, blockEquiv, Equiv.coe_fn_mk]
      exact ite_eq_right (by omega)
    rw [h0, h1, h2, h3]
    ring
  have hcoup :
      ∑ i : Fin (4 * m), ∑ j : Fin (4 * m),
          falseMinClusterCoupling m i j * (s i : ℝ) * (s j : ℝ) =
        ∑ b : Fin m,
          2 * ((s (blockEquiv m (b, 0)) : ℝ) + (s (blockEquiv m (b, 1)) : ℝ)) *
            ((s (blockEquiv m (b, 2)) : ℝ) + (s (blockEquiv m (b, 3)) : ℝ)) := by
    rw [← Equiv.sum_comp (blockEquiv m), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hb := b.isLt
    have hpair : ∀ (r : Fin 4),
        (∑ j : Fin (4 * m),
          falseMinClusterCoupling m (blockEquiv m (b, r)) j *
            (s (blockEquiv m (b, r)) : ℝ) * (s j : ℝ)) =
        ∑ c : Fin m, ∑ t : Fin 4,
          falseMinClusterCoupling m (blockEquiv m (b, r)) (blockEquiv m (c, t)) *
            (s (blockEquiv m (b, r)) : ℝ) * (s (blockEquiv m (c, t)) : ℝ) := fun r ↦ by
      rw [← Equiv.sum_comp (blockEquiv m), Fintype.sum_prod_type]
    simp_rw [hpair]
    have hzero : ∀ (r t : Fin 4) (c : Fin m), c ≠ b →
        falseMinClusterCoupling m (blockEquiv m (b, r)) (blockEquiv m (c, t)) = 0 := by
      intro r t c hcb
      have hc := c.isLt
      have hval : (c : ℕ) ≠ (b : ℕ) := fun h ↦ hcb (Fin.ext h)
      fin_cases r <;> fin_cases t <;>
        simp only [falseMinClusterCoupling, Matrix.of_apply, blockEquiv, Equiv.coe_fn_mk] <;>
        exact ite_eq_right (by omega)
    have hsingle : ∀ (r : Fin 4),
        (∑ c : Fin m, ∑ t : Fin 4,
          falseMinClusterCoupling m (blockEquiv m (b, r)) (blockEquiv m (c, t)) *
            (s (blockEquiv m (b, r)) : ℝ) * (s (blockEquiv m (c, t)) : ℝ)) =
        ∑ t : Fin 4,
          falseMinClusterCoupling m (blockEquiv m (b, r)) (blockEquiv m (b, t)) *
            (s (blockEquiv m (b, r)) : ℝ) * (s (blockEquiv m (b, t)) : ℝ) := fun r ↦ by
      rw [Finset.sum_eq_single b]
      · intro c _ hcb
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        rw [hzero r t c hcb]; ring
      · intro h; exact absurd (Finset.mem_univ b) h
    simp_rw [hsingle, Fin.sum_univ_four]
    have hentry : ∀ (r t : Fin 4),
        falseMinClusterCoupling m (blockEquiv m (b, r)) (blockEquiv m (b, t)) =
          if (r.val < 2 ∧ 2 ≤ t.val) ∨ (2 ≤ r.val ∧ t.val < 2) then 1 else 0 := by
      intro r t
      fin_cases r <;> fin_cases t <;>
        simp only [falseMinClusterCoupling, Matrix.of_apply, blockEquiv, Equiv.coe_fn_mk] <;>
        first
        | (rw [ite_eq_left (by omega), ite_eq_left (by decide)])
        | (rw [ite_eq_right (by omega), ite_eq_right (by decide)])
    simp_rw [hentry]
    norm_num
    ring
  rw [hfield, hcoup, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  unfold blockEnergy
  ring

/-- Complete characterization of the `4 * m`-spin false minimum cluster realization (`paper.md:80`):
for `0 < ε < 1`, `allDown (4 * m)` (`x = 0`) is the unique global minimum, `allUp (4 * m)`
(`x = 2^(4m) - 1`) is a strict single-spin-flip local minimum, and the energy gap is `4 * m * ε`. -/
theorem falseMinCluster_globalMin_and_falseMin {m : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let I := IsingInstance.mk (falseMinField (4 * m) ε) (falseMinClusterCoupling m)
    I.IsGlobalMin (allDown (4 * m)) ∧
      (∀ s, I.IsGlobalMin s → s = allDown (4 * m)) ∧
      I.IsStrictLocalMin (allUp (4 * m)) ∧
      I.energy (allUp (4 * m)) - I.energy (allDown (4 * m)) = ((4 * m : ℕ) : ℝ) * ε := by
  intro I
  have hglobal : I.IsGlobalMin (allDown (4 * m)) := by
    rw [IsingInstance.isGlobalMin_iff]
    intro s
    rw [energy_falseMinCluster_eq_sum, energy_falseMinCluster_eq_sum]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    simp only [allDown_apply]
    exact (blockEnergy_min hε0 hε1 _ _ _ _).1
  have huniq : ∀ s, I.IsGlobalMin s → s = allDown (4 * m) := by
    intro s hs
    have heq : I.energy s = I.energy (allDown (4 * m)) :=
      le_antisymm (hs.le (allDown (4 * m))) (hglobal.le s)
    rw [energy_falseMinCluster_eq_sum, energy_falseMinCluster_eq_sum] at heq
    have hblocks : ∀ b ∈ (Finset.univ : Finset (Fin m)),
        blockEnergy ε (s (blockEquiv m (b, 0))) (s (blockEquiv m (b, 1)))
          (s (blockEquiv m (b, 2))) (s (blockEquiv m (b, 3))) =
        blockEnergy ε (-1) (-1) (-1) (-1) := by
      have hle : ∀ b ∈ (Finset.univ : Finset (Fin m)),
          blockEnergy ε (-1) (-1) (-1) (-1) ≤
            blockEnergy ε (s (blockEquiv m (b, 0))) (s (blockEquiv m (b, 1)))
              (s (blockEquiv m (b, 2))) (s (blockEquiv m (b, 3))) := fun b _ ↦
        (blockEnergy_min hε0 hε1 _ _ _ _).1
      have hsum_eq :
          ∑ b : Fin m, blockEnergy ε (-1) (-1) (-1) (-1) =
            ∑ b : Fin m, blockEnergy ε (s (blockEquiv m (b, 0))) (s (blockEquiv m (b, 1)))
              (s (blockEquiv m (b, 2))) (s (blockEquiv m (b, 3))) := by
        simpa only [allDown_apply] using heq.symm
      intro b hb
      exact ((Finset.sum_eq_sum_iff_of_le hle).mp hsum_eq b hb).symm
    funext i
    obtain ⟨⟨b, r⟩, hbr⟩ := (blockEquiv m).surjective i
    subst hbr
    obtain ⟨h0, h1, h2, h3⟩ := (blockEnergy_min hε0 hε1 _ _ _ _).2 (hblocks b (Finset.mem_univ b))
    fin_cases r <;> simp [allDown_apply, h0, h1, h2, h3]
  have hlocal : I.IsStrictLocalMin (allUp (4 * m)) :=
    falseMin_allUp_isStrictLocalMin hε1 (falseMinClusterCoupling_isSymm m)
      (falseMinClusterCoupling_diag m) (fun i ↦ by rw [falseMinClusterCoupling_row_sum]; norm_num)
  have hgap : I.energy (allUp (4 * m)) - I.energy (allDown (4 * m)) = ((4 * m : ℕ) : ℝ) * ε :=
    falseMin_energy_gap ⟨2 * m, by omega⟩ ε (falseMinClusterCoupling m)
  exact ⟨hglobal, huniq, hlocal, hgap⟩

/-! ### Section 3.2: Zero Coupling Problem (`paper.md:84–99`) -/

/-- Zero-coupling Ising instance (`J_{ij} = 0`, `paper.md:86–96`). -/
def zeroCouplingInstance {n : ℕ} (h : Fin n → ℝ) : IsingInstance n := ⟨h, 0⟩

/-- Optimal spin configuration for a zero-coupling instance: align each spin with `h_i`. -/
noncomputable def zeroCouplingOpt {n : ℕ} (h : Fin n → ℝ) : SpinConfig n :=
  fun i ↦ if 0 ≤ h i then 1 else -1

/-- Energy of a zero-coupling instance simplifies to `-∑_i h_i s_i`. -/
theorem energy_zeroCoupling {n : ℕ} (h : Fin n → ℝ) (s : SpinConfig n) :
    (zeroCouplingInstance h).energy s = -∑ i : Fin n, h i * (s i : ℝ) := by
  simp [zeroCouplingInstance, IsingInstance.energy_mk]

/-- Initial temperature of a zero-coupling instance equals `∑_i |h_i|`. -/
theorem initialTemp_zeroCoupling {n : ℕ} (h : Fin n → ℝ) :
    (zeroCouplingInstance h).initialTemp = ∑ i : Fin n, |h i| := by
  simp [zeroCouplingInstance, IsingInstance.initialTemp_mk]

/-- For the `±1` zero-coupling problem (`paper.md:96`), `T_0 = n`. -/
theorem initialTemp_zeroCoupling_pmOne {n : ℕ} {h : Fin n → ℝ} (hh : ∀ i, |h i| = 1) :
    (zeroCouplingInstance h).initialTemp = (n : ℝ) := by
  rw [initialTemp_zeroCoupling]
  simp [hh]

/-- `zeroCouplingOpt h` attains energy `-T_0 = -∑_i |h_i|`. -/
theorem energy_zeroCoupling_opt {n : ℕ} (h : Fin n → ℝ) :
    (zeroCouplingInstance h).energy (zeroCouplingOpt h) =
      -(zeroCouplingInstance h).initialTemp := by
  rw [energy_zeroCoupling, initialTemp_zeroCoupling]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  unfold zeroCouplingOpt
  by_cases hi : 0 ≤ h i
  · rw [ite_eq_left hi, abs_of_nonneg hi]; simp
  · rw [ite_eq_right hi, abs_of_neg (not_le.mp hi)]; simp

/-- `zeroCouplingOpt h` is a global minimizer of `zeroCouplingInstance h`. -/
theorem isGlobalMin_zeroCouplingOpt {n : ℕ} (h : Fin n → ℝ) :
    (zeroCouplingInstance h).IsGlobalMin (zeroCouplingOpt h) := by
  rw [IsingInstance.isGlobalMin_iff]
  intro s
  rw [energy_zeroCoupling_opt]
  have hle := (zeroCouplingInstance h).abs_energy_le_initialTemp s
  linarith [neg_abs_le ((zeroCouplingInstance h).energy s)]

/-- When all external fields are nonzero, `zeroCouplingOpt h` is the unique global minimizer. -/
theorem isGlobalMin_zeroCoupling_iff {n : ℕ} {h : Fin n → ℝ} (hne : ∀ i, h i ≠ 0)
    (s : SpinConfig n) :
    (zeroCouplingInstance h).IsGlobalMin s ↔ s = zeroCouplingOpt h := by
  constructor
  · intro hs
    have heq : (zeroCouplingInstance h).energy s =
        (zeroCouplingInstance h).energy (zeroCouplingOpt h) :=
      le_antisymm (hs.le (zeroCouplingOpt h)) ((isGlobalMin_zeroCouplingOpt h).le s)
    rw [energy_zeroCoupling, energy_zeroCoupling_opt, initialTemp_zeroCoupling] at heq
    have hsum : ∑ i : Fin n, h i * (s i : ℝ) = ∑ i : Fin n, |h i| := by linarith
    have hle : ∀ i ∈ (Finset.univ : Finset (Fin n)), h i * (s i : ℝ) ≤ |h i| := fun i _ ↦ by
      have := le_abs_self (h i * (s i : ℝ))
      rwa [abs_mul, abs_spin_val, mul_one] at this
    funext i
    have hi : h i * (s i : ℝ) = |h i| :=
      (Finset.sum_eq_sum_iff_of_le hle).mp hsum i (Finset.mem_univ i)
    unfold zeroCouplingOpt
    rcases lt_or_gt_of_ne (hne i) with hneg | hpos
    · rw [abs_of_neg hneg] at hi
      rw [ite_eq_right (not_le.mpr hneg)]
      rcases Int.units_eq_one_or (s i) with h1 | h1
      · rw [h1] at hi; simp at hi; linarith
      · exact h1
    · rw [abs_of_pos hpos] at hi
      rw [ite_eq_left (le_of_lt hpos)]
      rcases Int.units_eq_one_or (s i) with h1 | h1
      · exact h1
      · rw [h1] at hi; simp at hi; linarith
  · rintro rfl
    exact isGlobalMin_zeroCouplingOpt h

/-- For `h_i ∈ {-1, +1}` (`paper.md:96`), the zero-coupling energy is an exact affine function of
the Hamming distance to the unique global minimum: `E(s) = 2 * d(s, s*) - n`. -/
theorem energy_zeroCoupling_pmOne_eq_hammingDist {n : ℕ} {h : Fin n → ℝ}
    (hh : ∀ i, h i = 1 ∨ h i = -1) (s : SpinConfig n) :
    (zeroCouplingInstance h).energy s =
      2 * (hammingDist s (zeroCouplingOpt h) : ℝ) - (n : ℝ) := by
  rw [energy_zeroCoupling]
  have hterm : ∀ i : Fin n,
      h i * (s i : ℝ) = if s i ≠ zeroCouplingOpt h i then -1 else 1 := by
    intro i
    unfold zeroCouplingOpt
    rcases hh i with h1 | h1 <;> rw [h1]
    · rw [ite_eq_left (by norm_num : (0 : ℝ) ≤ 1)]
      rcases Int.units_eq_one_or (s i) with hs | hs <;> rw [hs]
      · simp
      · have hne : (-1 : ℤˣ) ≠ 1 := neg_spin_ne_self 1
        simp [hne]
    · rw [ite_eq_right (by norm_num : ¬ (0 : ℝ) ≤ -1)]
      rcases Int.units_eq_one_or (s i) with hs | hs <;> rw [hs]
      · have hne : (1 : ℤˣ) ≠ -1 := (neg_spin_ne_self 1).symm
        simp [hne]
      · simp
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hcompl :
      (Finset.univ.filter fun i : Fin n ↦ ¬ s i ≠ zeroCouplingOpt h i).card +
        hammingDist s (zeroCouplingOpt h) = n := by
    have hcard := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (p := fun i : Fin n ↦ s i ≠ zeroCouplingOpt h i)
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    change hammingDist s (zeroCouplingOpt h) + _ = n at hcard
    omega
  have hcomplR :
      ((Finset.univ.filter fun i : Fin n ↦ ¬ s i ≠ zeroCouplingOpt h i).card : ℝ) =
        (n : ℝ) - (hammingDist s (zeroCouplingOpt h) : ℝ) := by
    have : ((Finset.univ.filter fun i : Fin n ↦ ¬ s i ≠ zeroCouplingOpt h i).card : ℝ) +
        (hammingDist s (zeroCouplingOpt h) : ℝ) = (n : ℝ) := by exact_mod_cast hcompl
    linarith
  change -((hammingDist s (zeroCouplingOpt h) : ℝ) * -1 +
      ((Finset.univ.filter fun i : Fin n ↦ ¬ s i ≠ zeroCouplingOpt h i).card : ℝ) * 1) = _
  rw [hcomplR]
  ring

/-- In the zero-coupling problem with nonzero fields, every single-spin-flip local minimum is the
unique global minimum (no false local minima, `paper.md:86`). -/
theorem isLocalMin_iff_isGlobalMin_zeroCoupling {n : ℕ} {h : Fin n → ℝ} (hne : ∀ i, h i ≠ 0)
    (s : SpinConfig n) :
    (zeroCouplingInstance h).IsLocalMin s ↔ (zeroCouplingInstance h).IsGlobalMin s := by
  constructor
  · intro hloc
    rw [isGlobalMin_zeroCoupling_iff hne]
    funext k
    have hk := hloc.le k
    have hdiff := (zeroCouplingInstance h).energy_flipSpin_sub_of_symm
      (by simp [zeroCouplingInstance, Matrix.IsSymm]) (fun _ ↦ rfl) s k
    have hdiff' : (zeroCouplingInstance h).energy (flipSpin s k) -
        (zeroCouplingInstance h).energy s = 2 * h k * (s k : ℝ) := by
      simpa [zeroCouplingInstance] using hdiff
    have hprod : 0 ≤ h k * (s k : ℝ) := by linarith
    unfold zeroCouplingOpt
    rcases lt_or_gt_of_ne (hne k) with hneg | hpos
    · rw [ite_eq_right (not_le.mpr hneg)]
      rcases Int.units_eq_one_or (s k) with hs | hs
      · rw [hs] at hprod; simp at hprod; linarith
      · exact hs
    · rw [ite_eq_left (le_of_lt hpos)]
      rcases Int.units_eq_one_or (s k) with hs | hs
      · exact hs
      · rw [hs] at hprod; simp at hprod; linarith
  · exact IsingInstance.IsGlobalMin.isLocalMin

/-! ### Sections 3.3–3.4: Spin-Glass Problems (`paper.md:100–129`) -/

/-- Zero-field spin-glass Ising instance (`h_i = 0`, `paper.md:102, 115`). -/
def spinGlassInstance {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) : IsingInstance n := ⟨0, J⟩

/-- Global spin negation `s ↦ -s`. -/
def negSpin {n : ℕ} (s : SpinConfig n) : SpinConfig n := fun i ↦ -s i

/-- Pointwise evaluation of `negSpin`. -/
@[simp]
theorem negSpin_apply {n : ℕ} (s : SpinConfig n) (i : Fin n) : negSpin s i = -s i := by
  rfl

/-- Negating all spins twice recovers `s`. -/
@[simp]
theorem negSpin_negSpin {n : ℕ} (s : SpinConfig n) : negSpin (negSpin s) = s := by
  funext i; simp [negSpin]

/-- When `n ≥ 1`, `negSpin s` is strictly distinct from `s`. -/
theorem negSpin_ne_self {n : ℕ} (hn : 0 < n) (s : SpinConfig n) : negSpin s ≠ s := by
  intro h
  have h0 := congrFun h ⟨0, hn⟩
  exact neg_spin_ne_self (s ⟨0, hn⟩) h0

/-- `ℤ₂` spin-flip symmetry of zero-field spin-glass energy (`paper.md:102, 159`):
`E(-s) = E(s)`. -/
theorem energy_spinGlass_negSpin {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (s : SpinConfig n) :
    (spinGlassInstance J).energy (negSpin s) = (spinGlassInstance J).energy s := by
  simp only [spinGlassInstance, IsingInstance.energy_mk, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, zero_add, negSpin_apply, neg_spin_val]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Global minimizers of any spin-glass instance come in `ℤ₂` spin-flip pairs. -/
theorem isGlobalMin_spinGlass_negSpin {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ} {s : SpinConfig n}
    (hs : (spinGlassInstance J).IsGlobalMin s) :
    (spinGlassInstance J).IsGlobalMin (negSpin s) := by
  rw [IsingInstance.isGlobalMin_iff]
  intro s'
  rw [energy_spinGlass_negSpin]
  exact hs.le s'

/-- Every spin-glass instance on `n ≥ 1` spins has at least two distinct global minimizers
(`paper.md:159`). -/
theorem exists_two_globalMins_spinGlass {n : ℕ} (hn : 0 < n) (J : Matrix (Fin n) (Fin n) ℝ) :
    ∃ s₁ s₂ : SpinConfig n, s₁ ≠ s₂ ∧
      (spinGlassInstance J).IsGlobalMin s₁ ∧ (spinGlassInstance J).IsGlobalMin s₂ := by
  obtain ⟨s₀, hs₀⟩ := (spinGlassInstance J).exists_globalMin
  exact ⟨s₀, negSpin s₀, (negSpin_ne_self hn s₀).symm, hs₀, isGlobalMin_spinGlass_negSpin hs₀⟩

/-- The cardinality of the set of global minimizers of a spin-glass instance on `n ≥ 1` spins is
at least `2` (`paper.md:159`). -/
theorem two_le_ncard_globalMins_spinGlass {n : ℕ} (hn : 0 < n) (J : Matrix (Fin n) (Fin n) ℝ) :
    2 ≤ Nat.card {s : SpinConfig n // (spinGlassInstance J).IsGlobalMin s} := by
  obtain ⟨s₀, hs₀⟩ := (spinGlassInstance J).exists_globalMin
  let f : Bool → {s : SpinConfig n // (spinGlassInstance J).IsGlobalMin s} :=
    fun b ↦ if b then ⟨s₀, hs₀⟩ else ⟨negSpin s₀, isGlobalMin_spinGlass_negSpin hs₀⟩
  have hinj : Function.Injective f := by
    intro a b hab
    cases a <;> cases b
    · rfl
    · have hval : negSpin s₀ = s₀ := congrArg Subtype.val hab
      exact absurd hval (negSpin_ne_self hn s₀)
    · have hval : s₀ = negSpin s₀ := congrArg Subtype.val hab
      exact absurd hval.symm (negSpin_ne_self hn s₀)
    · rfl
  have hle := Nat.card_le_card_of_injective f hinj
  simpa using hle

/-- For a uniform fully-connected `±1` spin glass (`J_{ii} = 0`, `|J_{ij}| = 1` for `i ≠ j`,
`paper.md:102`), `T_0 = n (n - 1)` (quadratic scaling in `n`, `paper.md:56`). -/
theorem initialTemp_uniformSpinGlass {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}
    (hdiag : ∀ i, J i i = 0) (hoff : ∀ i j, i ≠ j → |J i j| = 1) :
    (spinGlassInstance J).initialTemp = (n : ℝ) * ((n : ℝ) - 1) := by
  rw [spinGlassInstance, IsingInstance.initialTemp_mk]
  simp only [Pi.zero_apply, abs_zero, Finset.sum_const_zero, zero_add]
  have hrow : ∀ i : Fin n, ∑ j : Fin n, |J i j| = (n : ℝ) - 1 := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag i, abs_zero, zero_add]
    have hconst : ∑ j ∈ Finset.univ.erase i, |J i j| = ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) :=
      Finset.sum_congr rfl fun j hj ↦ hoff i j (Finset.ne_of_mem_erase hj).symm
    rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have hpos : 1 ≤ n := by have := i.isLt; omega
    rw [Nat.cast_sub hpos, Nat.cast_one]
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Energy-level quantization for the uniform `±1` spin glass (`paper.md:102, 115`): every energy
difference `E(s') - E(s)` is an integer multiple of `4`. -/
theorem energy_sub_uniformSpinGlass_dvd_four {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}
    (hsymm : J.IsSymm) (hdiag : ∀ i, J i i = 0) (hoff : ∀ i j, i ≠ j → J i j = 1 ∨ J i j = -1)
    (s s' : SpinConfig n) :
    ∃ k : ℤ, (spinGlassInstance J).energy s' - (spinGlassInstance J).energy s = 4 * (k : ℝ) := by
  have hsymm' : ∀ i j : Fin n, J j i = J i j := fun i j ↦ by
    have h := congrFun (congrFun hsymm.eq i) j
    simpa [Matrix.transpose_apply] using h
  have hdouble : ∀ u : SpinConfig n,
      (spinGlassInstance J).energy u =
        -2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
          J i j * (u i : ℝ) * (u j : ℝ) := by
    intro u
    rw [spinGlassInstance, IsingInstance.energy_mk]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
    have hsplit :
        ∑ i : Fin n, ∑ j : Fin n, J i j * (u i : ℝ) * (u j : ℝ) =
          (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
            J i j * (u i : ℝ) * (u j : ℝ)) +
          (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i),
            J i j * (u i : ℝ) * (u j : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hdisj : Disjoint (Finset.univ.filter fun j : Fin n ↦ i < j)
          (Finset.univ.filter fun j : Fin n ↦ j < i) := by
        rw [Finset.disjoint_filter]
        intro j _ h1 h2; exact lt_asymm h1 h2
      rw [← Finset.sum_union hdisj]
      have hunion :
          (Finset.univ.filter fun j : Fin n ↦ i < j) ∪
            (Finset.univ.filter fun j : Fin n ↦ j < i) = Finset.univ.erase i := by
        ext j
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase, and_true, ne_comm]
        exact (ne_iff_lt_or_gt (a := i) (b := j)).symm
      rw [hunion, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag i]
      simp
    have hswap :
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i),
            J i j * (u i : ℝ) * (u j : ℝ)) =
          ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
            J i j * (u i : ℝ) * (u j : ℝ) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h : i < j
      · rw [ite_eq_left h, ite_eq_left h, hsymm' i j]; ring
      · rw [ite_eq_right h, ite_eq_right h]
    rw [hsplit, hswap]
    ring
  rw [hdouble s', hdouble s]
  have hpair : ∀ i : Fin n, ∀ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
      ∃ m : ℤ, J i j * (s i : ℝ) * (s j : ℝ) - J i j * (s' i : ℝ) * (s' j : ℝ) =
        2 * (m : ℝ) := by
    intro i j hj
    have hij : i ≠ j := ne_of_lt (Finset.mem_filter.mp hj).2
    have hprod_pm : ∀ u v : ℤˣ, (u : ℝ) * (v : ℝ) = 1 ∨ (u : ℝ) * (v : ℝ) = -1 := fun u v ↦ by
      rcases Int.units_eq_one_or u with rfl | rfl <;>
        rcases Int.units_eq_one_or v with rfl | rfl <;> simp
    have hre : J i j * (s i : ℝ) * (s j : ℝ) - J i j * (s' i : ℝ) * (s' j : ℝ) =
        J i j * ((s i : ℝ) * (s j : ℝ) - (s' i : ℝ) * (s' j : ℝ)) := by ring
    rw [hre]
    rcases hoff i j hij with hJ | hJ <;>
      rcases hprod_pm (s i) (s j) with hs | hs <;>
      rcases hprod_pm (s' i) (s' j) with hs' | hs' <;>
      rw [hJ, hs, hs']
    · exact ⟨0, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨-1, by push_cast; norm_num⟩
    · exact ⟨0, by norm_num⟩
    · exact ⟨0, by norm_num⟩
    · exact ⟨-1, by push_cast; norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨0, by norm_num⟩
  classical
  let m : Fin n → Fin n → ℤ := fun i j ↦
    if h : j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j) then
      (hpair i j h).choose
    else 0
  refine ⟨∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), m i j, ?_⟩
  have hdiff :
      -2 * (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
          J i j * (s' i : ℝ) * (s' j : ℝ)) -
        (-2 * (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
          J i j * (s i : ℝ) * (s j : ℝ))) =
      2 * (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
          (J i j * (s i : ℝ) * (s j : ℝ) - J i j * (s' i : ℝ) * (s' j : ℝ))) := by
    simp_rw [Finset.sum_sub_distrib]
    ring
  rw [hdiff]
  have hsum_m :
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
          (J i j * (s i : ℝ) * (s j : ℝ) - J i j * (s' i : ℝ) * (s' j : ℝ))) =
        2 * (((∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), m i j) : ℤ) : ℝ) := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [m, dite_eq_left hj]
    exact (hpair i j hj).choose_spec
  rw [hsum_m]
  ring

/-! ### Section 3.5: Time to Solution (`paper.md:135`) -/

/-- Time to solution for target success probability `q`, single-anneal success probability `p_s`,
and single-anneal time `t_a` (`paper.md:135`):
`TTS(q, p_s, t_a) = t_a * log(1 - q) / log(1 - p_s)`. -/
noncomputable def timeToSolution (q p_s t_a : ℝ) : ℝ :=
  t_a * (Real.log (1 - q) / Real.log (1 - p_s))

/-- The 99% time-to-solution metric `t_a * log(1 - 0.99) / log(1 - p_s)` (`paper.md:135`). -/
noncomputable def timeToSolution99 (p_s t_a : ℝ) : ℝ :=
  timeToSolution (99 / 100) p_s t_a

/-- For `q, p_s ∈ (0, 1)` and `t_a > 0`, `timeToSolution q p_s t_a > 0`. -/
theorem timeToSolution_pos {q p_s t_a : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp0 : 0 < p_s) (hp1 : p_s < 1) (ht : 0 < t_a) :
    0 < timeToSolution q p_s t_a := by
  unfold timeToSolution
  have hlogq : Real.log (1 - q) < 0 := Real.log_neg (by linarith) (by linarith)
  have hlogp : Real.log (1 - p_s) < 0 := Real.log_neg (by linarith) (by linarith)
  exact mul_pos ht (div_pos_of_neg_of_neg hlogq hlogp)

/-- Exact defining property of `timeToSolution` (`paper.md:135`): with
`r = TTS(q, p_s, t_a) / t_a` repetitions, the cumulative probability of success is `q`:
`1 - (1 - p_s) ^ r = q`. -/
theorem one_sub_rpow_timeToSolution_div {q p_s t_a : ℝ} (hq1 : q < 1)
    (hp0 : 0 < p_s) (hp1 : p_s < 1) (ht : 0 < t_a) :
    1 - (1 - p_s) ^ (timeToSolution q p_s t_a / t_a) = q := by
  unfold timeToSolution
  have hlogp : Real.log (1 - p_s) ≠ 0 :=
    ne_of_lt (Real.log_neg (by linarith) (by linarith))
  rw [mul_div_cancel_left₀ _ (ne_of_gt ht), Real.rpow_def_of_pos (by linarith : 0 < 1 - p_s),
    mul_div_cancel₀ _ hlogp, Real.exp_log (by linarith : 0 < 1 - q)]
  ring

/-- For fixed `q ∈ (0, 1)` and `t_a > 0`, `timeToSolution q p_s t_a` is strictly decreasing in
the single-run success probability `p_s ∈ (0, 1)`. -/
theorem timeToSolution_strictAntiOn {q t_a : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ht : 0 < t_a) :
    StrictAntiOn (fun p_s ↦ timeToSolution q p_s t_a) (Set.Ioo 0 1) := by
  intro p₁ hp₁ p₂ hp₂ hlt
  unfold timeToSolution
  have hlogq : Real.log (1 - q) < 0 := Real.log_neg (by linarith) (by linarith)
  have hlog1 : Real.log (1 - p₁) < 0 := Real.log_neg (by linarith [hp₁.2]) (by linarith [hp₁.1])
  have hlog2 : Real.log (1 - p₂) < 0 := Real.log_neg (by linarith [hp₂.2]) (by linarith [hp₂.1])
  have hlog_lt : Real.log (1 - p₂) < Real.log (1 - p₁) :=
    Real.log_lt_log (by linarith [hp₂.2]) (by linarith)
  refine mul_lt_mul_of_pos_left ?_ ht
  have hpos1 : 0 < -Real.log (1 - p₁) := by linarith
  have hpos2 : 0 < -Real.log (1 - p₂) := by linarith
  have hposq : 0 < -Real.log (1 - q) := by linarith
  have hrewrite1 : Real.log (1 - q) / Real.log (1 - p₁) =
      (-Real.log (1 - q)) / (-Real.log (1 - p₁)) := by rw [neg_div_neg_eq]
  have hrewrite2 : Real.log (1 - q) / Real.log (1 - p₂) =
      (-Real.log (1 - q)) / (-Real.log (1 - p₂)) := by rw [neg_div_neg_eq]
  rw [hrewrite1, hrewrite2]
  exact div_lt_div_of_pos_left hposq hpos1 (by linarith)

end Papers.arxiv_2104_14502
