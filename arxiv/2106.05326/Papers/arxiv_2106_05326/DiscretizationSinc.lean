module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guido Germano, Carolyn E Phelan, Daniele
   Marazzina, Gianluca Fusai, "Solution of Wiener-Hopf and Fredholm integral equations by fast
   Hilbert and Fourier transforms", arXiv:2106.05326, https://arxiv.org/abs/2106.05326. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic

/-!
# Discrete Fourier Grids, Spectral Filters, and Sinc Hilbert Basis

This module formalizes the uniform spatial and frequency discretization grids, the discrete
forward and inverse Fourier transforms and their exact inversion theorem, the exponential and
Planck-taper spectral filters for mitigating the Gibbs phenomenon, and the sinc basis and its
exact Hilbert transform for fast sinc-based Hilbert quadrature under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_05326.gridStepX`, `Papers.arxiv_2106_05326.gridPointX`,
  `Papers.arxiv_2106_05326.gridStepXi`, `Papers.arxiv_2106_05326.gridMaxXi`,
  `Papers.arxiv_2106_05326.gridPointXi`: centered spatial and frequency grids and Nyquist
  relations (`gridStepX_mul_gridStepXi`, `gridPointXi_mul_gridPointX`, `gridMaxXi_eq`).
- `Papers.arxiv_2106_05326.dftFwd`, `Papers.arxiv_2106_05326.dftInv`,
  `Papers.arxiv_2106_05326.dftInv_dftFwd`: discrete forward and inverse Fourier transforms on
  even grids `N = 2 * M` and exact discrete Fourier inversion.
- `Papers.arxiv_2106_05326.expFilter`, `Papers.arxiv_2106_05326.planckTaper`:
  exponential spectral filter and smooth compactly supported Planck taper, together with
  positivity, symmetry, unit-interval bounds, flat-top plateau, and machine-precision decay.
- `Papers.arxiv_2106_05326.sincBasis`, `Papers.arxiv_2106_05326.sincHilbertBasis`,
  `Papers.arxiv_2106_05326.sincHilbertPartialSum`, `Papers.arxiv_2106_05326.sincHilbertSeries`:
  shifted cardinal sinc functions, their exact Hilbert transforms, cardinal interpolation and
  even/odd grid evaluations, uniform bounds, and discrete/infinite Hilbert expansions.

## Source correspondence

- Spatial and frequency grids and Nyquist step relations: `arXiv:2106.05326`, Section 2.2
  (`sec:Gibbs_phenom`), `eq:xGrid` and `eq:xiGrid`.
- Discrete forward and inverse Fourier transforms and exact discrete inversion:
  `arXiv:2106.05326`, Section 2.2, `eq:DFT1` and `eq:revDFT1`.
- Exponential spectral filter and machine-precision threshold: `arXiv:2106.05326`, Section 2.2,
  `eq:expFilt`.
- Piecewise smooth Planck taper filter: `arXiv:2106.05326`, Section 2.2 (`planckTaper`).
- Shifted sinc basis, Hilbert transform of sinc functions, and sinc-based Hilbert expansion:
  `arXiv:2106.05326`, Section 2.4 (`sec:HilbertSinc`), including `eq:Hilbfinal`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2106_05326

/-! ### Uniform spatial and frequency grids and Nyquist relations -/

/-- Spatial grid step `Δx = 2 x_max / N` for a centered truncation `[-x_max, x_max]` of size `N`. -/
noncomputable def gridStepX (xMax : ℝ) (N : ℕ) : ℝ := 2 * xMax / N

lemma gridStepX_def (xMax : ℝ) (N : ℕ) : gridStepX xMax N = 2 * xMax / N := rfl

@[simp, grind =]
lemma gridStepX_zero_left (N : ℕ) : gridStepX 0 N = 0 := by simp [gridStepX]

lemma gridStepX_pos {xMax : ℝ} {N : ℕ} (hx : 0 < xMax) (hN : 0 < N) :
    0 < gridStepX xMax N := by
  rw [gridStepX_def]; positivity

lemma gridStepX_ne_zero {xMax : ℝ} {N : ℕ} (hx : xMax ≠ 0) (hN : N ≠ 0) :
    gridStepX xMax N ≠ 0 := by
  rw [gridStepX_def]
  exact div_ne_zero (mul_ne_zero two_ne_zero hx) (Nat.cast_ne_zero.mpr hN)

/-- Spatial grid point `x_n = n Δx` for `n ∈ ℤ`. -/
noncomputable def gridPointX (xMax : ℝ) (N : ℕ) (n : ℤ) : ℝ := n * gridStepX xMax N

lemma gridPointX_def (xMax : ℝ) (N : ℕ) (n : ℤ) :
    gridPointX xMax N n = n * gridStepX xMax N := rfl

@[simp, grind =]
lemma gridPointX_zero (xMax : ℝ) (N : ℕ) : gridPointX xMax N 0 = 0 := by simp [gridPointX]

@[simp, grind =]
lemma gridPointX_neg (xMax : ℝ) (N : ℕ) (n : ℤ) :
    gridPointX xMax N (-n) = -gridPointX xMax N n := by simp [gridPointX, neg_mul]

/-- Frequency grid step `Δξ = π / x_max` determined by the Nyquist relation. -/
noncomputable def gridStepXi (xMax : ℝ) : ℝ := Real.pi / xMax

lemma gridStepXi_def (xMax : ℝ) : gridStepXi xMax = Real.pi / xMax := rfl

lemma gridStepXi_pos {xMax : ℝ} (hx : 0 < xMax) : 0 < gridStepXi xMax := by
  rw [gridStepXi_def]; exact div_pos Real.pi_pos hx

lemma gridStepXi_ne_zero {xMax : ℝ} (hx : xMax ≠ 0) : gridStepXi xMax ≠ 0 := by
  rw [gridStepXi_def]; exact div_ne_zero Real.pi_ne_zero hx

/-- Frequency domain truncation `ξ_max = π / Δx`. -/
noncomputable def gridMaxXi (xMax : ℝ) (N : ℕ) : ℝ := Real.pi / gridStepX xMax N

lemma gridMaxXi_def (xMax : ℝ) (N : ℕ) : gridMaxXi xMax N = Real.pi / gridStepX xMax N := rfl

/-- Frequency grid point `ξ_m = m Δξ` for `m ∈ ℤ`. -/
noncomputable def gridPointXi (xMax : ℝ) (m : ℤ) : ℝ := m * gridStepXi xMax

lemma gridPointXi_def (xMax : ℝ) (m : ℤ) : gridPointXi xMax m = m * gridStepXi xMax := rfl

@[simp, grind =]
lemma gridPointXi_zero (xMax : ℝ) : gridPointXi xMax 0 = 0 := by simp [gridPointXi]

@[simp, grind =]
lemma gridPointXi_neg (xMax : ℝ) (m : ℤ) :
    gridPointXi xMax (-m) = -gridPointXi xMax m := by simp [gridPointXi, neg_mul]

/-- Nyquist step relation `Δx Δξ = 2π / N` for `x_max ≠ 0` and `N ≠ 0`. -/
theorem gridStepX_mul_gridStepXi {xMax : ℝ} {N : ℕ} (hx : xMax ≠ 0) (hN : N ≠ 0) :
    gridStepX xMax N * gridStepXi xMax = 2 * Real.pi / N := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [gridStepX_def, gridStepXi_def, div_mul_div_comm, div_eq_div_iff (mul_ne_zero hN' hx) hN']
  ring

/-- Equivalent Nyquist relation `Δξ = 2π / (N Δx)` for `x_max ≠ 0` and `N ≠ 0`. -/
theorem gridStepXi_eq_two_pi_div {xMax : ℝ} {N : ℕ} (hx : xMax ≠ 0) (hN : N ≠ 0) :
    gridStepXi xMax = 2 * Real.pi / (N * gridStepX xMax N) := by
  have hStep : gridStepX xMax N ≠ 0 := gridStepX_ne_zero hx hN
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [eq_div_iff (mul_ne_zero hN' hStep)]
  calc
    gridStepXi xMax * (N * gridStepX xMax N)
      = N * (gridStepX xMax N * gridStepXi xMax) := by ring
    _ = N * (2 * Real.pi / N) := by rw [gridStepX_mul_gridStepXi hx hN]
    _ = 2 * Real.pi := mul_div_cancel₀ _ hN'

/-- Product of frequency and spatial grid points `ξ_m x_n = 2π m n / N` for `x_max ≠ 0` and
`N ≠ 0`. -/
theorem gridPointXi_mul_gridPointX {xMax : ℝ} {N : ℕ} (hx : xMax ≠ 0) (hN : N ≠ 0) (m n : ℤ) :
    gridPointXi xMax m * gridPointX xMax N n = 2 * Real.pi * m * n / N := by
  calc
    gridPointXi xMax m * gridPointX xMax N n
      = (m : ℝ) * (n : ℝ) * (gridStepX xMax N * gridStepXi xMax) := by
          rw [gridPointXi_def, gridPointX_def]; ring
    _ = (m : ℝ) * (n : ℝ) * (2 * Real.pi / N) := by rw [gridStepX_mul_gridStepXi hx hN]
    _ = 2 * Real.pi * m * n / N := by ring

/-- Relation between the maximum frequency and frequency step: `ξ_max = N Δξ / 2`. -/
@[simp, grind =]
theorem gridMaxXi_eq (xMax : ℝ) (N : ℕ) :
    gridMaxXi xMax N = (N : ℝ) * gridStepXi xMax / 2 := by
  rw [gridMaxXi_def, gridStepX_def, gridStepXi_def]
  by_cases hx : xMax = 0
  · simp [hx]
  · by_cases hN : (N : ℝ) = 0
    · simp [hN]
    · field_simp

/-! ### Discrete forward and inverse Fourier transforms and exact inversion -/

/-- Discrete forward Fourier transform on an even centered grid of size `N = 2 M`, summing over
`n ∈ {-M, ..., M - 1}`. -/
noncomputable def dftFwd (xMax : ℝ) (M : ℕ) (f : ℝ → ℂ) (m : ℤ) : ℂ :=
  (gridStepX xMax (2 * M) : ℂ) *
    ∑ n ∈ Finset.Ico (-(M : ℤ)) (M : ℤ),
      f (gridPointX xMax (2 * M) n) *
        Complex.exp (Complex.I * gridPointXi xMax m * gridPointX xMax (2 * M) n)

lemma dftFwd_def (xMax : ℝ) (M : ℕ) (f : ℝ → ℂ) (m : ℤ) :
    dftFwd xMax M f m =
      (gridStepX xMax (2 * M) : ℂ) *
        ∑ n ∈ Finset.Ico (-(M : ℤ)) (M : ℤ),
          f (gridPointX xMax (2 * M) n) *
            Complex.exp (Complex.I * gridPointXi xMax m * gridPointX xMax (2 * M) n) := rfl

/-- Discrete inverse Fourier transform on an even centered grid of size `N = 2 M`, summing over
`m ∈ {-M, ..., M - 1}`. -/
noncomputable def dftInv (xMax : ℝ) (M : ℕ) (F : ℤ → ℂ) (n : ℤ) : ℂ :=
  ((gridStepXi xMax / (2 * Real.pi) : ℝ) : ℂ) *
    ∑ m ∈ Finset.Ico (-(M : ℤ)) (M : ℤ),
      F m * Complex.exp (-Complex.I * gridPointX xMax (2 * M) n * gridPointXi xMax m)

lemma dftInv_def (xMax : ℝ) (M : ℕ) (F : ℤ → ℂ) (n : ℤ) :
    dftInv xMax M F n =
      ((gridStepXi xMax / (2 * Real.pi) : ℝ) : ℂ) *
        ∑ m ∈ Finset.Ico (-(M : ℤ)) (M : ℤ),
          F m * Complex.exp (-Complex.I * gridPointX xMax (2 * M) n * gridPointXi xMax m) := rfl

@[simp, grind =]
lemma dftFwd_zero_fun (xMax : ℝ) (M : ℕ) (m : ℤ) :
    dftFwd xMax M (fun _ => 0) m = 0 := by simp [dftFwd]

@[simp, grind =]
lemma dftInv_zero_fun (xMax : ℝ) (M : ℕ) (n : ℤ) :
    dftInv xMax M (fun _ => 0) n = 0 := by simp [dftInv]

lemma dftFwd_add (xMax : ℝ) (M : ℕ) (f g : ℝ → ℂ) (m : ℤ) :
    dftFwd xMax M (fun x => f x + g x) m = dftFwd xMax M f m + dftFwd xMax M g m := by
  simp only [dftFwd, add_mul, Finset.sum_add_distrib, mul_add]

lemma dftFwd_smul (xMax : ℝ) (M : ℕ) (c : ℂ) (f : ℝ → ℂ) (m : ℤ) :
    dftFwd xMax M (fun x => c * f x) m = c * dftFwd xMax M f m := by
  simp only [dftFwd, mul_assoc, ← Finset.mul_sum]; ring

lemma dftInv_add (xMax : ℝ) (M : ℕ) (F G : ℤ → ℂ) (n : ℤ) :
    dftInv xMax M (fun m => F m + G m) n = dftInv xMax M F n + dftInv xMax M G n := by
  simp only [dftInv, add_mul, Finset.sum_add_distrib, mul_add]

lemma dftInv_smul (xMax : ℝ) (M : ℕ) (c : ℂ) (F : ℤ → ℂ) (n : ℤ) :
    dftInv xMax M (fun m => c * F m) n = c * dftInv xMax M F n := by
  simp only [dftInv, mul_assoc, ← Finset.mul_sum]; ring

/-- Orthogonality of discrete complex exponentials summed over `{-M, ..., M - 1}`. -/
private lemma sum_Ico_exp_orthog {M : ℕ} (hM : 0 < M) {d : ℤ} (hd : |d| < (2 * M : ℤ)) :
    (∑ m ∈ Finset.Ico (-(M : ℤ)) (M : ℤ),
      Complex.exp (2 * Real.pi * Complex.I * d * m / (2 * M : ℕ))) =
      if d = 0 then (2 * M : ℂ) else 0 := by
  by_cases hd0 : d = 0
  · subst hd0
    have hcard : (Finset.Ico (-(M : ℤ)) (M : ℤ)).card = 2 * M := by
      rw [Int.card_Ico]; omega
    simp [hcard, Nat.cast_mul]
  · rw [ite_eq_right_iff.mpr fun h => (hd0 h).elim]
    let θ : ℂ := 2 * Real.pi * Complex.I * d / (2 * M : ℕ)
    let w : ℂ := Complex.exp θ
    have h2M_ne : ((2 * M : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hw_zpow : ∀ m : ℤ,
        Complex.exp (2 * Real.pi * Complex.I * d * m / (2 * M : ℕ)) = w ^ m := by
      intro m
      rw [← Complex.exp_int_mul]
      congr 1; dsimp [θ]; ring
    simp_rw [hw_zpow]
    have hbij :
        (∑ m ∈ Finset.Ico (-(M : ℤ)) (M : ℤ), w ^ m) =
          ∑ j ∈ Finset.range (2 * M), w ^ (-(M : ℤ) + (j : ℤ)) := by
      refine Finset.sum_bij (fun m _ => (m + M).toNat) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_Ico] at hm; rw [Finset.mem_range]; omega
      · intro m₁ hm₁ m₂ hm₂ _; rw [Finset.mem_Ico] at hm₁ hm₂; omega
      · intro j hj
        rw [Finset.mem_range] at hj
        exact ⟨-(M : ℤ) + (j : ℤ), Finset.mem_Ico.mpr (by omega), by omega⟩
      · intro m hm
        rw [Finset.mem_Ico] at hm
        have hm' : -(M : ℤ) + ((m + M).toNat : ℤ) = m := by omega
        rw [hm']
    rw [hbij]
    have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
    have hfactor :
        (∑ j ∈ Finset.range (2 * M), w ^ (-(M : ℤ) + (j : ℤ))) =
          w ^ (-(M : ℤ)) * ∑ j ∈ Finset.range (2 * M), w ^ j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [zpow_add₀ hw_ne, zpow_natCast]
    rw [hfactor]
    have hw_ne_one : w ≠ 1 := by
      intro hw1
      rcases Complex.exp_eq_one_iff.mp hw1 with ⟨k, hk⟩
      have hpiI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hk'' : (d : ℂ) / (2 * M : ℕ) = k := by
        apply mul_left_cancel₀ hpiI
        calc
          2 * Real.pi * Complex.I * ((d : ℂ) / (2 * M : ℕ))
            = 2 * Real.pi * Complex.I * d / (2 * M : ℕ) := by ring
          _ = k * (2 * Real.pi * Complex.I) := hk
          _ = 2 * Real.pi * Complex.I * k := by ring
      have hd_int : d = k * (2 * M : ℤ) := by
        exact_mod_cast (div_eq_iff h2M_ne).mp hk''
      have hk0 : k = 0 := by
        by_contra hk_ne
        have hk_abs : 1 ≤ |k| := Int.one_le_abs hk_ne
        have h2M_pos : (0 : ℤ) < 2 * M := by omega
        have hge : (2 * M : ℤ) ≤ |d| := by
          rw [hd_int, abs_mul, abs_of_pos h2M_pos]; nlinarith
        omega
      rw [hk0, zero_mul] at hd_int
      exact hd0 hd_int
    have hw_pow : w ^ (2 * M) = 1 := by
      dsimp [w, θ]
      rw [← Complex.exp_nat_mul]
      have hcancel :
          ((2 * M : ℕ) : ℂ) * (2 * Real.pi * Complex.I * d / (2 * M : ℕ)) =
            d * (2 * Real.pi * Complex.I) := by
        rw [mul_div_cancel₀ _ h2M_ne]
        ring
      rw [hcancel]
      exact Complex.exp_int_mul_two_pi_mul_I d
    rw [geom_sum_eq hw_ne_one, hw_pow, sub_self, zero_div, mul_zero]

/-- Exact discrete Fourier inversion: applying `dftInv` to `dftFwd` recovers `f` at every grid
point `x_n` for `n ∈ {-M, ..., M - 1}`. -/
theorem dftInv_dftFwd {xMax : ℝ} {M : ℕ} (hx : xMax ≠ 0) (hM : 0 < M) (f : ℝ → ℂ)
    {n : ℤ} (hn : n ∈ Finset.Ico (-(M : ℤ)) (M : ℤ)) :
    dftInv xMax M (dftFwd xMax M f) n = f (gridPointX xMax (2 * M) n) := by
  have h2M : 2 * M ≠ 0 := by omega
  have h2M_c : ((2 * M : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h2M
  rw [dftInv_def]
  simp_rw [dftFwd_def]
  have hscale :
      ((gridStepXi xMax / (2 * Real.pi) : ℝ) : ℂ) * (gridStepX xMax (2 * M) : ℂ) =
        (1 : ℂ) / (2 * M : ℕ) := by
    have hreal : gridStepXi xMax / (2 * Real.pi) * gridStepX xMax (2 * M) = 1 / (2 * M : ℕ) := by
      calc
        gridStepXi xMax / (2 * Real.pi) * gridStepX xMax (2 * M)
          = (gridStepX xMax (2 * M) * gridStepXi xMax) / (2 * Real.pi) := by ring
        _ = (2 * Real.pi / (2 * M : ℕ)) / (2 * Real.pi) := by
              rw [gridStepX_mul_gridStepXi hx h2M]
        _ = 1 / (2 * M : ℕ) := by
              have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
              field_simp
    rw [← Complex.ofReal_mul, hreal]; push_cast; rfl
  have hsum :
      (∑ m ∈ Finset.Ico (-(M : ℤ)) (M : ℤ),
          ((gridStepX xMax (2 * M) : ℂ) *
            ∑ k ∈ Finset.Ico (-(M : ℤ)) (M : ℤ),
              f (gridPointX xMax (2 * M) k) *
                Complex.exp (Complex.I * gridPointXi xMax m * gridPointX xMax (2 * M) k)) *
            Complex.exp (-Complex.I * gridPointX xMax (2 * M) n * gridPointXi xMax m)) =
        (gridStepX xMax (2 * M) : ℂ) *
          ∑ k ∈ Finset.Ico (-(M : ℤ)) (M : ℤ),
            f (gridPointX xMax (2 * M) k) *
              ∑ m ∈ Finset.Ico (-(M : ℤ)) (M : ℤ),
                Complex.exp (2 * Real.pi * Complex.I * (k - n : ℤ) * m / (2 * M : ℕ)) := by
    trans (gridStepX xMax (2 * M) : ℂ) *
      ∑ m ∈ Finset.Ico (-(M : ℤ)) (M : ℤ),
        ∑ k ∈ Finset.Ico (-(M : ℤ)) (M : ℤ),
          f (gridPointX xMax (2 * M) k) *
            Complex.exp (2 * Real.pi * Complex.I * (k - n : ℤ) * m / (2 * M : ℕ))
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [mul_assoc]; congr 1; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_assoc, ← Complex.exp_add]; congr 1; congr 1
      have hkm_c :
          (gridPointXi xMax m : ℂ) * (gridPointX xMax (2 * M) k : ℂ) =
            2 * Real.pi * m * k / (2 * M : ℕ) := by
        exact_mod_cast gridPointXi_mul_gridPointX hx h2M m k
      have hnm_c :
          (gridPointXi xMax m : ℂ) * (gridPointX xMax (2 * M) n : ℂ) =
            2 * Real.pi * m * n / (2 * M : ℕ) := by
        exact_mod_cast gridPointXi_mul_gridPointX hx h2M m n
      calc
        Complex.I * gridPointXi xMax m * gridPointX xMax (2 * M) k +
            -Complex.I * gridPointX xMax (2 * M) n * gridPointXi xMax m
          = Complex.I * ((gridPointXi xMax m : ℂ) * gridPointX xMax (2 * M) k) -
              Complex.I * ((gridPointXi xMax m : ℂ) * gridPointX xMax (2 * M) n) := by ring
        _ = Complex.I * (2 * Real.pi * m * k / (2 * M : ℕ)) -
              Complex.I * (2 * Real.pi * m * n / (2 * M : ℕ)) := by rw [hkm_c, hnm_c]
        _ = 2 * Real.pi * Complex.I * (k - n : ℤ) * m / (2 * M : ℕ) := by push_cast; ring
    · rw [Finset.sum_comm]; congr 1
      exact Finset.sum_congr rfl fun k _ => by rw [← Finset.mul_sum]
  rw [hsum, ← mul_assoc, hscale]
  have hinner :
      (∑ k ∈ Finset.Ico (-(M : ℤ)) (M : ℤ),
          f (gridPointX xMax (2 * M) k) *
            ∑ m ∈ Finset.Ico (-(M : ℤ)) (M : ℤ),
              Complex.exp (2 * Real.pi * Complex.I * (k - n : ℤ) * m / (2 * M : ℕ))) =
        f (gridPointX xMax (2 * M) n) * ((2 * M : ℕ) : ℂ) := by
    have hcongr :
        (∑ k ∈ Finset.Ico (-(M : ℤ)) (M : ℤ),
            f (gridPointX xMax (2 * M) k) *
              ∑ m ∈ Finset.Ico (-(M : ℤ)) (M : ℤ),
                Complex.exp (2 * Real.pi * Complex.I * (k - n : ℤ) * m / (2 * M : ℕ))) =
          ∑ k ∈ Finset.Ico (-(M : ℤ)) (M : ℤ),
            if k = n then f (gridPointX xMax (2 * M) k) * ((2 * M : ℕ) : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hd : |k - n| < (2 * M : ℤ) := by
        rw [Finset.mem_Ico] at hk hn; rw [abs_lt]; omega
      rw [sum_Ico_exp_orthog hM hd]
      by_cases hkn : k = n
      · subst hkn; simp [Nat.cast_mul]
      · simp [hkn, sub_ne_zero.mpr hkn]
    rw [hcongr, Finset.sum_ite_eq' _ _ _, ite_eq_left_iff.mpr fun h => (h hn).elim]
  rw [hinner]
  calc
    (1 : ℂ) / (2 * M : ℕ) * (f (gridPointX xMax (2 * M) n) * (2 * M : ℕ))
      = f (gridPointX xMax (2 * M) n) * (((2 * M : ℕ) : ℂ) / (2 * M : ℕ)) := by ring
    _ = f (gridPointX xMax (2 * M) n) := by rw [div_self h2M_c, mul_one]

/-! ### Exponential spectral filter and Planck taper -/

/-- Exponential spectral filter `σ(η) = exp(-ϑ η^p)` of order `p` for Gibbs mitigation. -/
noncomputable def expFilter (theta : ℝ) (p : ℕ) (eta : ℝ) : ℝ :=
  Real.exp (-theta * eta ^ p)

lemma expFilter_def (theta : ℝ) (p : ℕ) (eta : ℝ) :
    expFilter theta p eta = Real.exp (-theta * eta ^ p) := rfl

/-- The exponential filter is strictly positive everywhere. -/
theorem expFilter_pos (theta : ℝ) (p : ℕ) (eta : ℝ) : 0 < expFilter theta p eta :=
  Real.exp_pos _

/-- At zero frequency `η = 0`, the exponential filter of positive order `p > 0` equals `1`. -/
@[simp, grind =]
theorem expFilter_zero (theta : ℝ) {p : ℕ} (hp : 0 < p) : expFilter theta p 0 = 1 := by
  rw [expFilter_def, zero_pow hp.ne', mul_zero, Real.exp_zero]

@[simp, grind =]
theorem expFilter_one_right (theta : ℝ) (p : ℕ) :
    expFilter theta p 1 = Real.exp (-theta) := by simp [expFilter]

/-- When `p` is even, `expFilter` is an even function of the normalized frequency `η`. -/
theorem expFilter_even (theta : ℝ) {p : ℕ} (hp : Even p) (eta : ℝ) :
    expFilter theta p (-eta) = expFilter theta p eta := by
  rw [expFilter_def, expFilter_def, hp.neg_pow]

/-- For `ϑ ≥ 0` and even order `p`, `expFilter` is bounded above by `1`. -/
theorem expFilter_le_one {theta : ℝ} (htheta : 0 ≤ theta) {p : ℕ} (hp : Even p) (eta : ℝ) :
    expFilter theta p eta ≤ 1 := by
  rw [expFilter_def, Real.exp_le_one_iff]
  rcases hp with ⟨k, rfl⟩
  have hpow : 0 ≤ eta ^ (k + k) := by
    rw [← two_mul, pow_mul]; exact pow_nonneg (sq_nonneg eta) k
  nlinarith

/-- Machine-precision bound at `η = 1`: if `ϑ ≥ -log ε` for `ε > 0`, then `σ(1) ≤ ε`. -/
theorem expFilter_at_one_le {theta eps : ℝ} (heps : 0 < eps) (htheta : -Real.log eps ≤ theta)
    (p : ℕ) : expFilter theta p 1 ≤ eps := by
  rw [expFilter_one_right, ← Real.exp_log heps]
  exact Real.exp_le_exp.mpr (by linarith)

/-- Strict machine-precision bound at `η = 1`: if `ϑ > -log ε` for `ε > 0`, then `σ(1) < ε`. -/
theorem expFilter_at_one_lt {theta eps : ℝ} (heps : 0 < eps) (htheta : -Real.log eps < theta)
    (p : ℕ) : expFilter theta p 1 < eps := by
  rw [expFilter_one_right, ← Real.exp_log heps]
  exact Real.exp_lt_exp.mpr (by linarith)

/-- Piecewise Planck taper spectral filter `σ(η)` with slope-proportion parameter `ε`. -/
noncomputable def planckTaper (eps : ℝ) (eta : ℝ) : ℝ :=
  if eta ≤ -1 then 0
  else if eta < eps - 1 then (Real.exp (eps / (eta + 1) + eps / (eta + 1 - eps)) + 1)⁻¹
  else if eta ≤ 1 - eps then 1
  else if eta < 1 then (Real.exp (-eps / (eta - 1) - eps / (eta - 1 + eps)) + 1)⁻¹
  else 0

lemma planckTaper_def (eps : ℝ) (eta : ℝ) :
    planckTaper eps eta =
      if eta ≤ -1 then 0
      else if eta < eps - 1 then (Real.exp (eps / (eta + 1) + eps / (eta + 1 - eps)) + 1)⁻¹
      else if eta ≤ 1 - eps then 1
      else if eta < 1 then (Real.exp (-eps / (eta - 1) - eps / (eta - 1 + eps)) + 1)⁻¹
      else 0 := rfl

/-- Left exterior support condition: `planckTaper eps eta = 0` for `eta ≤ -1`. -/
@[simp, grind =]
theorem planckTaper_eq_zero_of_le_neg_one {eps eta : ℝ} (h : eta ≤ -1) :
    planckTaper eps eta = 0 := by
  rw [planckTaper_def, ite_eq_left_iff.mpr fun hc => (hc h).elim]

/-- Right exterior support condition: `planckTaper eps eta = 0` for `1 ≤ eta` and `0 < eps < 1`. -/
@[simp, grind =]
theorem planckTaper_eq_zero_of_one_le {eps eta : ℝ} (heps0 : 0 < eps) (heps1 : eps < 1)
    (h : 1 ≤ eta) : planckTaper eps eta = 0 := by
  rw [planckTaper_def]
  rw [ite_eq_right_iff.mpr (by intro hc; linarith)]
  rw [ite_eq_right_iff.mpr (by intro hc; linarith)]
  rw [ite_eq_right_iff.mpr (by intro hc; linarith)]
  rw [ite_eq_right_iff.mpr (by intro hc; linarith)]

/-- Left slope formula for `-1 < eta < eps - 1`, matching `(η₂ - η₁)/(η - η₁) + (η₂ - η₁)/(η - η₂)`
for `η₁ = -1` and `η₂ = ε - 1`. -/
theorem planckTaper_eq_of_mem_left_slope {eps eta : ℝ} (h1 : -1 < eta) (h2 : eta < eps - 1) :
    planckTaper eps eta = (Real.exp (eps / (eta + 1) + eps / (eta + 1 - eps)) + 1)⁻¹ := by
  rw [planckTaper_def]
  rw [ite_eq_right_iff.mpr (by intro hc; linarith)]
  rw [ite_eq_left_iff.mpr fun hc => (hc h2).elim]

/-- Right slope formula for `1 - eps < eta < 1`, matching `(η₃ - η₄)/(η - η₃) + (η₃ - η₄)/(η - η₄)`
for `η₃ = 1 - ε` and `η₄ = 1`. -/
theorem planckTaper_eq_of_mem_right_slope {eps eta : ℝ} (heps : eps < 1)
    (h3 : 1 - eps < eta) (h4 : eta < 1) :
    planckTaper eps eta = (Real.exp (-eps / (eta - 1) - eps / (eta - 1 + eps)) + 1)⁻¹ := by
  rw [planckTaper_def]
  rw [ite_eq_right_iff.mpr (by intro hc; linarith)]
  rw [ite_eq_right_iff.mpr (by intro hc; linarith)]
  rw [ite_eq_right_iff.mpr (by intro hc; linarith)]
  rw [ite_eq_left_iff.mpr fun hc => (hc h4).elim]

/-- Flat central plateau: `planckTaper eps eta = 1` on `[eps - 1, 1 - eps]` for `0 < eps`. -/
theorem planckTaper_eq_one_of_mem_Icc {eps eta : ℝ} (heps0 : 0 < eps)
    (heta : eta ∈ Set.Icc (eps - 1) (1 - eps)) :
    planckTaper eps eta = 1 := by
  rcases heta with ⟨hL, hR⟩
  rw [planckTaper_def]
  rw [ite_eq_right_iff.mpr (by intro hc; linarith)]
  rw [ite_eq_right_iff.mpr (by intro hc; linarith)]
  rw [ite_eq_left_iff.mpr fun hc => (hc hR).elim]

/-- Nonnegativity of `planckTaper` for all `eta : ℝ`. -/
theorem planckTaper_nonneg (eps eta : ℝ) : 0 ≤ planckTaper eps eta := by
  rw [planckTaper_def]
  split_ifs
  · exact le_rfl
  · exact inv_nonneg.mpr (by positivity)
  · exact zero_le_one
  · exact inv_nonneg.mpr (by positivity)
  · exact le_rfl

/-- Upper unit bound `planckTaper eps eta ≤ 1` for all `eta : ℝ`. -/
theorem planckTaper_le_one (eps eta : ℝ) : planckTaper eps eta ≤ 1 := by
  rw [planckTaper_def]
  split_ifs
  · exact zero_le_one
  · exact inv_le_one_of_one_le₀
      (by linarith [Real.exp_pos (eps / (eta + 1) + eps / (eta + 1 - eps))])
  · exact le_rfl
  · exact inv_le_one_of_one_le₀
      (by linarith [Real.exp_pos (-eps / (eta - 1) - eps / (eta - 1 + eps))])
  · exact zero_le_one

/-- Even symmetry `planckTaper eps (-eta) = planckTaper eps eta` for `0 < eps < 1`. -/
theorem planckTaper_neg {eps : ℝ} (heps0 : 0 < eps) (heps1 : eps < 1) (eta : ℝ) :
    planckTaper eps (-eta) = planckTaper eps eta := by
  by_cases h1 : eta ≤ -1
  · rw [planckTaper_eq_zero_of_le_neg_one h1,
      planckTaper_eq_zero_of_one_le heps0 heps1 (by linarith)]
  · push Not at h1
    by_cases h2 : eta < eps - 1
    · rw [planckTaper_eq_of_mem_left_slope h1 h2,
        planckTaper_eq_of_mem_right_slope heps1 (by linarith) (by linarith)]
      congr 3
      have ha : eta + 1 ≠ 0 := by linarith
      have hb : eta + 1 - eps ≠ 0 := by linarith
      have hc : -eta - 1 ≠ 0 := by linarith
      have hd : -eta - 1 + eps ≠ 0 := by linarith
      field_simp; ring
    · push Not at h2
      by_cases h3 : eta ≤ 1 - eps
      · rw [planckTaper_eq_one_of_mem_Icc heps0 ⟨h2, h3⟩,
          planckTaper_eq_one_of_mem_Icc heps0 ⟨by linarith, by linarith⟩]
      · push Not at h3
        by_cases h4 : eta < 1
        · rw [planckTaper_eq_of_mem_right_slope heps1 h3 h4,
            planckTaper_eq_of_mem_left_slope (by linarith) (by linarith)]
          congr 3
          have ha : eta - 1 ≠ 0 := by linarith
          have hb : eta - 1 + eps ≠ 0 := by linarith
          have hc : -eta + 1 ≠ 0 := by linarith
          have hd : -eta + 1 - eps ≠ 0 := by linarith
          field_simp; ring
        · push Not at h4
          rw [planckTaper_eq_zero_of_one_le heps0 heps1 h4,
            planckTaper_eq_zero_of_le_neg_one (by linarith)]

/-! ### Sinc basis and Hilbert transform of sinc functions -/

/-- Shifted cardinal sinc basis function `S_n(x, h) = sinc(π (x - n h) / h)`. -/
noncomputable def sincBasis (n : ℤ) (h : ℝ) (x : ℝ) : ℝ :=
  Real.sinc (Real.pi * (x - n * h) / h)

lemma sincBasis_def (n : ℤ) (h : ℝ) (x : ℝ) :
    sincBasis n h x = Real.sinc (Real.pi * (x - n * h) / h) := rfl

/-- Explicit quotient form `S_n(x, h) = sin(π (x - n h) / h) / (π (x - n h) / h)` away from the
node `x = n h`. -/
theorem sincBasis_eq_sin_div {n : ℤ} {h x : ℝ} (hh : h ≠ 0) (hx : x ≠ n * h) :
    sincBasis n h x =
      Real.sin (Real.pi * (x - n * h) / h) / (Real.pi * (x - n * h) / h) := by
  rw [sincBasis_def, Real.sinc_of_ne_zero]
  exact div_ne_zero (mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr hx)) hh

/-- Cardinal property on the grid: `S_n(n h, h) = 1`. -/
@[simp, grind =]
theorem sincBasis_grid_self (n : ℤ) (h : ℝ) :
    sincBasis n h (n * h) = 1 := by simp [sincBasis]

/-- Cardinal orthogonality on the grid: `S_n(m h, h) = 0` for `m ≠ n` and `h ≠ 0`. -/
theorem sincBasis_grid_ne {m n : ℤ} {h : ℝ} (hh : h ≠ 0) (hmn : m ≠ n) :
    sincBasis n h (m * h) = 0 := by
  have hx : (m : ℝ) * h ≠ (n : ℝ) * h := fun heq =>
    hmn (Int.cast_inj.mp (mul_right_cancel₀ hh heq))
  rw [sincBasis_eq_sin_div hh hx]
  have harg : Real.pi * ((m : ℝ) * h - (n : ℝ) * h) / h = ((m - n : ℤ) : ℝ) * Real.pi := by
    push_cast; field_simp
  rw [harg, Real.sin_int_mul_pi, zero_div]

/-- Uniform bound `|S_n(x, h)| ≤ 1` for all `n, h, x`. -/
theorem abs_sincBasis_le_one (n : ℤ) (h x : ℝ) : |sincBasis n h x| ≤ 1 :=
  Real.abs_sinc_le_one _

/-- Exact Hilbert transform `(1 - cos(π (ξ - n h) / h)) / (π (ξ - n h) / h)` of `S_n(·, h)`,
extended continuously by `0` at `ξ = n h`. -/
noncomputable def sincHilbertBasis (n : ℤ) (h : ℝ) (xi : ℝ) : ℝ :=
  if xi = n * h then 0
  else (1 - Real.cos (Real.pi * (xi - n * h) / h)) / (Real.pi * (xi - n * h) / h)

lemma sincHilbertBasis_def (n : ℤ) (h : ℝ) (xi : ℝ) :
    sincHilbertBasis n h xi =
      if xi = n * h then 0
      else (1 - Real.cos (Real.pi * (xi - n * h) / h)) / (Real.pi * (xi - n * h) / h) := rfl

lemma sincHilbertBasis_of_ne {n : ℤ} {h xi : ℝ} (hxi : xi ≠ n * h) :
    sincHilbertBasis n h xi =
      (1 - Real.cos (Real.pi * (xi - n * h) / h)) / (Real.pi * (xi - n * h) / h) := by
  rw [sincHilbertBasis_def, ite_eq_right_iff.mpr fun h => (hxi h).elim]

/-- At its own grid node `ξ = n h`, the Hilbert transform of `S_n` vanishes. -/
@[simp, grind =]
theorem sincHilbertBasis_grid (n : ℤ) (h : ℝ) : sincHilbertBasis n h (n * h) = 0 := by
  simp [sincHilbertBasis]

/-- At grid points `m h` with `m - n` even, the Hilbert transform of `S_n` vanishes; this is the
mathematical reason the discrete sinc-Hilbert sum skips even-offset nodes. -/
theorem sincHilbertBasis_even_grid {m n : ℤ} {h : ℝ} (hh : h ≠ 0) (hmn : m ≠ n)
    (heven : Even (m - n)) :
    sincHilbertBasis n h (m * h) = 0 := by
  have hx : (m : ℝ) * h ≠ (n : ℝ) * h := fun heq =>
    hmn (Int.cast_inj.mp (mul_right_cancel₀ hh heq))
  rw [sincHilbertBasis_of_ne hx]
  rcases heven with ⟨k, hk⟩
  have harg : Real.pi * ((m : ℝ) * h - (n : ℝ) * h) / h = (k : ℝ) * (2 * Real.pi) := by
    have hmn_cast : (m : ℝ) - (n : ℝ) = 2 * (k : ℝ) := by
      have hk' : ((m - n : ℤ) : ℝ) = ((k + k : ℤ) : ℝ) := by rw [hk]
      push_cast at hk'; linarith
    calc
      Real.pi * ((m : ℝ) * h - (n : ℝ) * h) / h
        = Real.pi * ((m : ℝ) - (n : ℝ)) := by field_simp
      _ = (k : ℝ) * (2 * Real.pi) := by rw [hmn_cast]; ring
  rw [harg, Real.cos_int_mul_two_pi, sub_self, zero_div]

/-- At grid points `m h` with `m - n` odd, `sincHilbertBasis n h (m * h) = 2 / (π (m - n))`. -/
theorem sincHilbertBasis_odd_grid {m n : ℤ} {h : ℝ} (hh : h ≠ 0) (hodd : Odd (m - n)) :
    sincHilbertBasis n h (m * h) = 2 / (Real.pi * (m - n)) := by
  have hmn : m ≠ n := by intro heq; subst heq; simp at hodd
  have hx : (m : ℝ) * h ≠ (n : ℝ) * h := fun heq =>
    hmn (Int.cast_inj.mp (mul_right_cancel₀ hh heq))
  rw [sincHilbertBasis_of_ne hx]
  rcases hodd with ⟨k, hk⟩
  have harg : Real.pi * ((m : ℝ) * h - (n : ℝ) * h) / h = Real.pi * ((m : ℝ) - (n : ℝ)) := by
    field_simp
  have hcos : Real.cos (Real.pi * ((m : ℝ) - (n : ℝ))) = -1 := by
    have hsplit : Real.pi * ((m : ℝ) - (n : ℝ)) = Real.pi + (k : ℝ) * (2 * Real.pi) := by
      have hk' : ((m - n : ℤ) : ℝ) = ((2 * k + 1 : ℤ) : ℝ) := by rw [hk]
      push_cast at hk'
      calc
        Real.pi * ((m : ℝ) - (n : ℝ)) = Real.pi * (2 * (k : ℝ) + 1) := by rw [hk']
        _ = Real.pi + (k : ℝ) * (2 * Real.pi) := by ring
    rw [hsplit, Real.cos_add_int_mul_two_pi Real.pi k, Real.cos_pi]
  rw [harg, hcos]; norm_num

/-- Uniform bound `|sincHilbertBasis n h xi| ≤ 1` for all `n, h, xi`. -/
theorem abs_sincHilbertBasis_le_one (n : ℤ) (h xi : ℝ) :
    |sincHilbertBasis n h xi| ≤ 1 := by
  rw [sincHilbertBasis_def]
  split_ifs with hxi
  · simp
  · set t : ℝ := Real.pi * (xi - n * h) / h
    by_cases ht : t = 0
    · simp [ht]
    · have hhalf : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
        have hc := Real.cos_two_mul' (t / 2)
        have h2 : 2 * (t / 2) = t := by ring
        rw [h2] at hc
        linarith [Real.sin_sq_add_cos_sq (t / 2)]
      have hnum_nonneg : 0 ≤ 1 - Real.cos t := by rw [hhalf]; positivity
      have hnum_le : 1 - Real.cos t ≤ |t| := by
        have hsq : Real.sin (t / 2) ^ 2 ≤ |t / 2| := by
          calc
            Real.sin (t / 2) ^ 2 = |Real.sin (t / 2)| * |Real.sin (t / 2)| := by
              rw [← sq_abs, sq]
            _ ≤ 1 * |t / 2| :=
              mul_le_mul (Real.abs_sin_le_one _) Real.abs_sin_le_abs (abs_nonneg _) zero_le_one
            _ = |t / 2| := one_mul _
        calc
          1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := hhalf
          _ ≤ 2 * |t / 2| := by linarith
          _ = |t| := by rw [abs_div, abs_of_pos (zero_lt_two' ℝ)]; ring
      rw [abs_div, abs_of_nonneg hnum_nonneg]
      exact (div_le_one (abs_pos.mpr ht)).mpr hnum_le

/-- Truncated sinc-Hilbert quadrature sum over `n ∈ {-M, ..., M}`. -/
noncomputable def sincHilbertPartialSum (f : ℝ → ℝ) (h : ℝ) (M : ℕ) (xi : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f (n * h) * sincHilbertBasis n h xi

lemma sincHilbertPartialSum_def (f : ℝ → ℝ) (h : ℝ) (M : ℕ) (xi : ℝ) :
    sincHilbertPartialSum f h M xi =
      ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f (n * h) * sincHilbertBasis n h xi := rfl

@[simp, grind =]
lemma sincHilbertPartialSum_zero_fun (h : ℝ) (M : ℕ) (xi : ℝ) :
    sincHilbertPartialSum (fun _ => 0) h M xi = 0 := by simp [sincHilbertPartialSum]

/-- Full infinite sinc-Hilbert expansion `∑_{n ∈ ℤ} f(n h) H(S_n)(ξ)`. -/
noncomputable def sincHilbertSeries (f : ℝ → ℝ) (h : ℝ) (xi : ℝ) : ℝ :=
  ∑' n : ℤ, f (n * h) * sincHilbertBasis n h xi

lemma sincHilbertSeries_def (f : ℝ → ℝ) (h : ℝ) (xi : ℝ) :
    sincHilbertSeries f h xi = ∑' n : ℤ, f (n * h) * sincHilbertBasis n h xi := rfl

@[simp, grind =]
lemma sincHilbertSeries_zero_fun (h : ℝ) (xi : ℝ) :
    sincHilbertSeries (fun _ => 0) h xi = 0 := by simp [sincHilbertSeries]

/-- If the grid samples `(f(n h))_{n ∈ ℤ}` are absolutely summable, then the sinc-Hilbert series
is absolutely summable at every `ξ ∈ ℝ`. -/
theorem summable_sincHilbertSeries {f : ℝ → ℝ} {h : ℝ}
    (hf : Summable (fun n : ℤ => |f (n * h)|)) (xi : ℝ) :
    Summable (fun n : ℤ => f (n * h) * sincHilbertBasis n h xi) := by
  refine Summable.of_norm_bounded hf fun n => ?_
  rw [Real.norm_eq_abs, abs_mul]
  calc
    |f (n * h)| * |sincHilbertBasis n h xi| ≤ |f (n * h)| * 1 :=
      mul_le_mul_of_nonneg_left (abs_sincHilbertBasis_le_one n h xi) (abs_nonneg _)
    _ = |f (n * h)| := mul_one _

/-- At a grid point `ξ = m h`, every even-offset term (including the diagonal `n = m`) in
`sincHilbertPartialSum` vanishes, leaving only odd offsets `m - n` with weight `2 / (π (m - n))`. -/
theorem sincHilbertPartialSum_at_grid {f : ℝ → ℝ} {h : ℝ} (hh : h ≠ 0) (M : ℕ) (m : ℤ) :
    sincHilbertPartialSum f h M (m * h) =
      ∑ n ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun n => Odd (m - n)),
        f (n * h) * (2 / (Real.pi * (m - n))) := by
  rw [sincHilbertPartialSum_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hodd : Odd (m - n)
  · rw [ite_eq_left_iff.mpr fun h => (h hodd).elim, sincHilbertBasis_odd_grid hh hodd]
  · rw [ite_eq_right_iff.mpr fun h => (hodd h).elim]
    have heven : Even (m - n) := Int.not_odd_iff_even.mp hodd
    by_cases hmn : m = n
    · subst hmn; simp
    · rw [sincHilbertBasis_even_grid hh hmn heven, mul_zero]

end Papers.arxiv_2106_05326
