module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Yoav A. Gath, "Distribution and Moments of the Error Term in the Lattice Point Counting Problem
for 3-Dimensional Cygan-Korányi Balls", arXiv:2110.10796 (v1), https://arxiv.org/abs/2110.10796.
Original paper copyright (c) 2021 Yoav A. Gath, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2110_10796/README.md.
-/

public import PaperLib.Analysis.Asymptotics.EulerMaclaurin

import PaperLib.NumberTheory.Analytic.VaalerApproximation
import PaperLib.NumberTheory.Analytic.WeightedHilbert.Inequality

/-!
# Vaaler Trigonometric Approximation and Montgomery–Vaughan Hilbert Inequality

This module isolates the harmonic-analytic and bilinear-form inequalities used in Sections 3 and 5
of `arXiv:2110.10796v1`:

1. **Vaaler's trigonometric approximation** for the sawtooth function
   `Asymptotics.periodicBernoulli 1` in explicit real sine and cosine polynomial form.
2. **Montgomery–Vaughan generalized Hilbert inequality** on a finite set `Λ : Finset ℝ` with
   local spacing `finsetMinSpacing`, together with its specialization to square-root frequencies
   `√m` for `m ∈ Finset.Icc 1 N`.

## Main declarations

- `Papers.arxiv_2110_10796.exists_vaaler_trig_approx`: Vaaler's real sine/cosine approximation of
  the sawtooth function with Fejér cosine majorant.
- `Papers.arxiv_2110_10796.finsetMinSpacing`, `finsetMinSpacing_def`,
  `finsetMinSpacing_nonneg`, `finsetMinSpacing_pos`, `finsetMinSpacing_le_abs_sub`:
  local minimum spacing on `Finset ℝ`.
- `Papers.arxiv_2110_10796.norm_offDiag_hilbert_finset_le`,
  `Papers.arxiv_2110_10796.norm_offDiag_sqrt_hilbert_le`: generalized Montgomery–Vaughan Hilbert
  inequalities on `Finset ℝ` and for square-root frequencies.

## Source correspondence

- `main.tex` (`arXiv:2110.10796v1`):
  - Vaaler's trigonometric approximation (Section 3, Vaaler's Lemma): `exists_vaaler_trig_approx`.
  - Generalized Hilbert's inequality (Section 3, Hilbert's inequality): `finsetMinSpacing`,
    `norm_offDiag_hilbert_finset_le`, `norm_offDiag_sqrt_hilbert_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_10796

/-! ### 1. Vaaler's Lemma in Real Sine/Cosine Form -/

/-- Vaaler's trigonometric polynomial approximation of the sawtooth function
`Asymptotics.periodicBernoulli 1` in real sine/cosine form with a Fejér-type cosine majorant. -/
theorem exists_vaaler_trig_approx :
    ∃ C > 0, ∀ H : ℝ, 1 ≤ H → ∃ ν νStar : ℕ → ℝ,
      (∀ h ∈ Finset.Icc 1 ⌊H⌋₊, |ν h| ≤ C / (h : ℝ) ∧ |νStar h| ≤ C / (h : ℝ)) ∧
      ∀ ω : ℝ,
        |Asymptotics.periodicBernoulli 1 ω -
          ∑ h ∈ Finset.Icc 1 ⌊H⌋₊, ν h * Real.sin (2 * Real.pi * (h : ℝ) * ω)| ≤
        (∑ h ∈ Finset.Icc 1 ⌊H⌋₊, νStar h * Real.cos (2 * Real.pi * (h : ℝ) * ω)) +
          1 / (2 * (⌊H⌋ : ℝ) + 2) := by
  refine ⟨1, one_pos, fun H hH ↦ ?_⟩
  set J : ℕ := ⌊H⌋₊
  have hH0 : 0 ≤ H := by linarith
  have hJ_int : (⌊H⌋ : ℤ) = (J : ℤ) := by
    rw [Int.floor_eq_iff]
    refine ⟨?_, ?_⟩
    · exact_mod_cast Nat.floor_le hH0
    · exact_mod_cast Nat.lt_floor_add_one H
  have hJ_real : (⌊H⌋ : ℝ) = (J : ℝ) := by exact_mod_cast hJ_int
  let ν : ℕ → ℝ := fun h ↦
    -(1 / Real.pi) * (1 / (h : ℝ)) * CircleMethod.vaalerWeight ((h : ℝ) / ((J : ℝ) + 1))
  let νStar : ℕ → ℝ := fun h ↦
    (1 / ((J : ℝ) + 1)) * (1 - (h : ℝ) / ((J : ℝ) + 1))
  refine ⟨ν, νStar, fun h hh ↦ ?_, fun ω ↦ ?_⟩
  · rw [Finset.mem_Icc] at hh
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh.1
    have hJ1_pos : (0 : ℝ) < (J : ℝ) + 1 := by positivity
    have h_le_J1 : (h : ℝ) ≤ (J : ℝ) + 1 := by exact_mod_cast (by omega : h ≤ J + 1)
    have ht_nn : 0 ≤ (h : ℝ) / ((J : ℝ) + 1) := div_nonneg hh_pos.le hJ1_pos.le
    have ht_le : (h : ℝ) / ((J : ℝ) + 1) ≤ 1 := (div_le_one hJ1_pos).mpr h_le_J1
    have ht_abs : |(h : ℝ) / ((J : ℝ) + 1)| ≤ 1 := by rwa [abs_of_nonneg ht_nn]
    have hW_nn : 0 ≤ CircleMethod.vaalerWeight ((h : ℝ) / ((J : ℝ) + 1)) :=
      CircleMethod.vaalerWeight_nonneg ht_abs
    have hW_le : CircleMethod.vaalerWeight ((h : ℝ) / ((J : ℝ) + 1)) ≤ 1 :=
      CircleMethod.vaalerWeight_le_one ht_abs
    constructor
    · simp only [ν, abs_mul, abs_neg, abs_one, abs_div, abs_of_pos Real.pi_pos,
        abs_of_pos hh_pos, abs_of_nonneg hW_nn]
      have hpi_ge : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
      calc (1 / Real.pi) * (1 / (h : ℝ)) * CircleMethod.vaalerWeight ((h : ℝ) / ((J : ℝ) + 1))
          ≤ 1 * (1 / (h : ℝ)) * 1 := by
            gcongr
            exact div_le_one_of_le₀ hpi_ge (by positivity)
        _ = 1 / (h : ℝ) := by ring
    · have h1sub_nn : 0 ≤ 1 - (h : ℝ) / ((J : ℝ) + 1) := sub_nonneg.mpr ht_le
      simp only [νStar, abs_mul, abs_div, abs_one, abs_of_pos hJ1_pos, abs_of_nonneg h1sub_nn]
      calc (1 / ((J : ℝ) + 1)) * (1 - (h : ℝ) / ((J : ℝ) + 1))
          ≤ (1 / ((J : ℝ) + 1)) * 1 := by gcongr; linarith
        _ = 1 / ((J : ℝ) + 1) := mul_one _
        _ ≤ 1 / (h : ℝ) := one_div_le_one_div_of_le hh_pos h_le_J1
  · have hsaw : ∑ h ∈ Finset.Icc 1 J, ν h * Real.sin (2 * Real.pi * (h : ℝ) * ω) =
        CircleMethod.vaalerSawtooth J ω := by
      rw [CircleMethod.vaalerSawtooth_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      dsimp [ν]
      ring
    have herr : (∑ h ∈ Finset.Icc 1 J, νStar h * Real.cos (2 * Real.pi * (h : ℝ) * ω)) +
          1 / (2 * (⌊H⌋ : ℝ) + 2) =
        CircleMethod.vaalerError J ω := by
      rw [CircleMethod.vaalerError_def, hJ_real]
      have hconst : (1 / (2 * ((J : ℝ) + 1))) * (2 * ∑ h ∈ Finset.Icc 1 J,
          (1 - (h : ℝ) / ((J : ℝ) + 1)) * Real.cos (2 * Real.pi * (h : ℝ) * ω)) =
          ∑ h ∈ Finset.Icc 1 J, νStar h * Real.cos (2 * Real.pi * (h : ℝ) * ω) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        dsimp [νStar]
        have hJ1 : (J : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hJ1]
      rw [mul_add, mul_one, hconst, add_comm]
      congr 1
      ring_nf
    rw [hsaw, herr, abs_sub_comm]
    exact CircleMethod.abs_vaalerSawtooth_sub_periodicBernoulli_le J ω

/-! ### 2. Montgomery–Vaughan Generalized Hilbert's Inequality on `Finset ℝ` -/

/-- Local minimum spacing $\min_{y \in \Lambda \setminus \{x\}} |x - y|$ on a finite set
`Λ : Finset ℝ`, guarded to `0` when `Λ.erase x` is empty. -/
noncomputable def finsetMinSpacing (Λ : Finset ℝ) (x : ℝ) : ℝ := by
  classical exact if h : (Λ.erase x).Nonempty then (Λ.erase x).inf' h (fun y ↦ |x - y|) else 0

/-- Definitional expansion of `finsetMinSpacing`. -/
theorem finsetMinSpacing_def (Λ : Finset ℝ) (x : ℝ) :
    finsetMinSpacing Λ x =
      if h : (Λ.erase x).Nonempty then (Λ.erase x).inf' h (fun y ↦ |x - y|) else 0 := by
  classical simp only [finsetMinSpacing]

/-- Nonnegativity of `finsetMinSpacing`. -/
theorem finsetMinSpacing_nonneg (Λ : Finset ℝ) (x : ℝ) : 0 ≤ finsetMinSpacing Λ x := by
  classical
  rw [finsetMinSpacing_def]
  split_ifs with h
  · exact Finset.le_inf' h _ fun _ _ ↦ abs_nonneg _
  · exact le_rfl

/-- Positivity of `finsetMinSpacing Λ x` whenever `x ∈ Λ` and `2 ≤ Λ.card`. -/
theorem finsetMinSpacing_pos {Λ : Finset ℝ} {x : ℝ} (hx : x ∈ Λ) (hcard : 2 ≤ Λ.card) :
    0 < finsetMinSpacing Λ x := by
  classical
  have herase_card : 1 ≤ (Λ.erase x).card := by
    rw [Finset.card_erase_of_mem hx]
    omega
  have hne : (Λ.erase x).Nonempty := Finset.card_pos.mp herase_card
  simp only [finsetMinSpacing_def, hne, ↓reduceDIte, Finset.lt_inf'_iff]
  intro y hy
  exact abs_sub_pos.mpr (Finset.ne_of_mem_erase hy).symm

/-- Lower spacing bound `finsetMinSpacing Λ x ≤ |x - y|` for distinct `y ∈ Λ`, `y ≠ x`. -/
theorem finsetMinSpacing_le_abs_sub {Λ : Finset ℝ} {x y : ℝ} (hy : y ∈ Λ) (hyx : y ≠ x) :
    finsetMinSpacing Λ x ≤ |x - y| := by
  classical
  have hy_mem : y ∈ Λ.erase x := Finset.mem_erase.mpr ⟨hyx, hy⟩
  have hne : (Λ.erase x).Nonempty := ⟨y, hy_mem⟩
  simp only [finsetMinSpacing_def, hne, ↓reduceDIte]
  exact Finset.inf'_le _ hy_mem

/-- **Generalized Montgomery–Vaughan Hilbert inequality on `Finset ℝ`**: for any finite set
`Λ : Finset ℝ` and complex sequences `α, β : ℝ → ℂ`,
$$\|\sum_{x \in \Lambda} \sum_{y \in \Lambda \setminus \{x\}}
  \frac{\alpha(x)\overline{\beta(y)}}{x - y}\| \le
  \frac{3\pi}{2} \left(\sum_{x \in \Lambda} \|\alpha(x)\|^2 \delta_x^{-1}\right)^{1/2}
  \left(\sum_{y \in \Lambda} \|\beta(y)\|^2 \delta_y^{-1}\right)^{1/2},$$
where $\delta_x = \mathrm{finsetMinSpacing}\;\Lambda\;x$. -/
theorem norm_offDiag_hilbert_finset_le (Λ : Finset ℝ) (α β : ℝ → ℂ) :
    ‖∑ x ∈ Λ, ∑ y ∈ Λ.erase x, α x * starRingEnd ℂ (β y) / ((x : ℂ) - (y : ℂ))‖ ≤
      (3 * Real.pi / 2) *
        (∑ x ∈ Λ, ‖α x‖ ^ 2 * (finsetMinSpacing Λ x)⁻¹) ^ (1 / 2 : ℝ) *
        (∑ y ∈ Λ, ‖β y‖ ^ 2 * (finsetMinSpacing Λ y)⁻¹) ^ (1 / 2 : ℝ) := by
  classical
  by_cases hcard : Λ.card ≤ 1
  · have hzero : ∑ x ∈ Λ, ∑ y ∈ Λ.erase x,
        α x * starRingEnd ℂ (β y) / ((x : ℂ) - (y : ℂ)) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y hy ↦ by
        exfalso
        exact Finset.ne_of_mem_erase hy
          (Finset.card_le_one.mp hcard y (Finset.mem_of_mem_erase hy) x hx)
    rw [hzero, norm_zero]
    have h1 : 0 ≤ ∑ x ∈ Λ, ‖α x‖ ^ 2 * (finsetMinSpacing Λ x)⁻¹ :=
      Finset.sum_nonneg fun x _ ↦
        mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (finsetMinSpacing_nonneg Λ x))
    have h2 : 0 ≤ ∑ y ∈ Λ, ‖β y‖ ^ 2 * (finsetMinSpacing Λ y)⁻¹ :=
      Finset.sum_nonneg fun y _ ↦
        mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (finsetMinSpacing_nonneg Λ y))
    have hpi : 0 ≤ 3 * Real.pi / 2 := by positivity
    exact mul_nonneg (mul_nonneg hpi (Real.rpow_nonneg h1 _)) (Real.rpow_nonneg h2 _)
  · have hcard2 : 2 ≤ Λ.card := by omega
    let f : ↥Λ → ℝ := Subtype.val
    let δ : ↥Λ → ℝ := fun u ↦ finsetMinSpacing Λ u.1
    have hspaced : AnalyticNumberTheory.IsMinSpacedBy f δ := by
      rw [AnalyticNumberTheory.isMinSpacedBy_iff]
      refine ⟨fun u ↦ finsetMinSpacing_pos u.2 hcard2, fun u v huv ↦ ?_⟩
      have hne : u.1 ≠ v.1 := Subtype.coe_ne_coe.mpr huv
      rw [abs_sub_comm]
      exact finsetMinSpacing_le_abs_sub u.2 hne
    have hmv := AnalyticNumberTheory.norm_sum_weighted_hilbert_complex_conj_le hspaced
      (fun u : ↥Λ ↦ α u.1) (fun v : ↥Λ ↦ β v.1)
    have hlhs : ∑ u : ↥Λ, ∑ v : ↥Λ,
          α u.1 * star (β v.1) * (AnalyticNumberTheory.hilbertKernel f u v : ℂ) =
        ∑ x ∈ Λ, ∑ y ∈ Λ.erase x, α x * starRingEnd ℂ (β y) / ((x : ℂ) - (y : ℂ)) := by
      have hinner (x : ℝ) (hx : x ∈ Λ) :
          (∑ y ∈ Λ.erase x, α x * starRingEnd ℂ (β y) / ((x : ℂ) - (y : ℂ))) =
          ∑ y ∈ Λ, if y = x then 0 else α x * starRingEnd ℂ (β y) / ((x : ℂ) - (y : ℂ)) := by
        rw [← Finset.add_sum_erase Λ _ hx]
        simp only [↓reduceIte, zero_add]
        exact Finset.sum_congr rfl fun y hy ↦ by
          simp [Finset.ne_of_mem_erase hy]
      let G : ℝ → ℂ := fun x ↦ if hx : x ∈ Λ then
        ∑ v : ↥Λ, α x * star (β v.1) * (AnalyticNumberTheory.hilbertKernel f ⟨x, hx⟩ v : ℂ)
        else 0
      calc ∑ u : ↥Λ, ∑ v : ↥Λ,
            α u.1 * star (β v.1) * (AnalyticNumberTheory.hilbertKernel f u v : ℂ)
          = ∑ u : ↥Λ, G u.1 := Finset.sum_congr rfl fun ⟨x, hx⟩ _ ↦ by simp [G, hx]
        _ = ∑ x ∈ Λ, G x := Finset.sum_coe_sort Λ G
        _ = ∑ x ∈ Λ, ∑ y ∈ Λ.erase x, α x * starRingEnd ℂ (β y) / ((x : ℂ) - (y : ℂ)) := by
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            simp only [G, hx, ↓reduceDIte]
            let H : ℝ → ℂ := fun y ↦ if hy : y ∈ Λ then
              α x * star (β y) *
                (AnalyticNumberTheory.hilbertKernel f ⟨x, hx⟩ ⟨y, hy⟩ : ℂ) else 0
            calc ∑ v : ↥Λ, α x * star (β v.1) *
                  (AnalyticNumberTheory.hilbertKernel f ⟨x, hx⟩ v : ℂ)
                = ∑ v : ↥Λ, H v.1 := Finset.sum_congr rfl fun ⟨y, hy⟩ _ ↦ by simp [H, hy]
              _ = ∑ y ∈ Λ, H y := Finset.sum_coe_sort Λ H
              _ = ∑ y ∈ Λ.erase x, α x * starRingEnd ℂ (β y) / ((x : ℂ) - (y : ℂ)) := by
                  rw [hinner x hx]
                  refine Finset.sum_congr rfl fun y hy ↦ ?_
                  simp only [H, hy, ↓reduceDIte]
                  by_cases hyx : y = x
                  · subst hyx; simp [AnalyticNumberTheory.hilbertKernel_self]
                  · have hne : (⟨x, hx⟩ : ↥Λ) ≠ ⟨y, hy⟩ := fun h ↦
                      hyx (congrArg Subtype.val h).symm
                    rw [AnalyticNumberTheory.hilbertKernel_of_ne f hne]
                    simp only [f, Complex.ofReal_inv, Complex.ofReal_sub, Complex.star_def,
                      div_eq_mul_inv, hyx, ↓reduceIte]
    have hrhs_a : ∑ u : ↥Λ, ‖α u.1‖ ^ 2 / δ u =
        ∑ x ∈ Λ, ‖α x‖ ^ 2 * (finsetMinSpacing Λ x)⁻¹ := by
      rw [Finset.sum_coe_sort Λ (fun x ↦ ‖α x‖ ^ 2 / finsetMinSpacing Λ x)]
      exact Finset.sum_congr rfl fun x _ ↦ div_eq_mul_inv _ _
    have hrhs_b : ∑ v : ↥Λ, ‖β v.1‖ ^ 2 / δ v =
        ∑ y ∈ Λ, ‖β y‖ ^ 2 * (finsetMinSpacing Λ y)⁻¹ := by
      rw [Finset.sum_coe_sort Λ (fun y ↦ ‖β y‖ ^ 2 / finsetMinSpacing Λ y)]
      exact Finset.sum_congr rfl fun y _ ↦ div_eq_mul_inv _ _
    rw [hlhs, hrhs_a, hrhs_b] at hmv
    exact hmv

private lemma inv_three_mul_sqrt_le_abs_sub_sqrt {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmn : m ≠ n) :
    1 / (3 * Real.sqrt (m : ℝ)) ≤ |Real.sqrt (m : ℝ) - Real.sqrt (n : ℝ)| := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hsqrt_m_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  rcases Nat.lt_or_gt_of_ne hmn with hlt | hgt
  · have hsucc : m + 1 ≤ n := hlt
    have hsqrt_le : Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hsucc)
    have hlt_sqrt : Real.sqrt (m : ℝ) < Real.sqrt (n : ℝ) :=
      Real.sqrt_lt_sqrt hm_pos.le (by exact_mod_cast hlt)
    rw [abs_of_neg (sub_neg.mpr hlt_sqrt), neg_sub]
    have hsum_pos : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ) := by positivity
    have hdiff : Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ) =
        1 / (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) := by
      rw [eq_div_iff hsum_pos.ne']
      nlinarith [Real.sq_sqrt hm_pos.le,
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ)),
        show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring]
    have hden_le : Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ) ≤ 3 * Real.sqrt (m : ℝ) := by
      have hm1 : ((m + 1 : ℕ) : ℝ) ≤ 4 * (m : ℝ) := by
        push_cast
        linarith [show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm]
      have hsq : Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by
        calc Real.sqrt ((m + 1 : ℕ) : ℝ)
            ≤ Real.sqrt (4 * (m : ℝ)) := Real.sqrt_le_sqrt hm1
          _ = Real.sqrt (2 ^ 2 * (m : ℝ)) := by norm_num
          _ = 2 * Real.sqrt (m : ℝ) := by
              rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      linarith
    calc 1 / (3 * Real.sqrt (m : ℝ))
        ≤ 1 / (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) :=
          one_div_le_one_div_of_le hsum_pos hden_le
      _ = Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ) := hdiff.symm
      _ ≤ Real.sqrt (n : ℝ) - Real.sqrt (m : ℝ) := by linarith
  · have hpred : n ≤ m - 1 := Nat.le_sub_one_of_lt hgt
    have hm2 : 2 ≤ m := by omega
    have hsqrt_le : Real.sqrt (n : ℝ) ≤ Real.sqrt ((m - 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hpred)
    have hgt_sqrt : Real.sqrt (n : ℝ) < Real.sqrt (m : ℝ) :=
      Real.sqrt_lt_sqrt (by positivity) (by exact_mod_cast hgt)
    rw [abs_of_pos (sub_pos.mpr hgt_sqrt)]
    have hm1_nn : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by positivity
    have hsum_pos : 0 < Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ) := by positivity
    have hm1_real : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    have hdiff : Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ) =
        1 / (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ)) := by
      rw [eq_div_iff hsum_pos.ne']
      nlinarith [Real.sq_sqrt hm_pos.le, Real.sq_sqrt hm1_nn, hm1_real]
    have hden_le : Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ) ≤ 3 * Real.sqrt (m : ℝ) := by
      have hle_m : Real.sqrt ((m - 1 : ℕ) : ℝ) ≤ Real.sqrt (m : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le m 1)
      linarith
    calc 1 / (3 * Real.sqrt (m : ℝ))
        ≤ 1 / (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ)) :=
          one_div_le_one_div_of_le hsum_pos hden_le
      _ = Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ) := hdiff.symm
      _ ≤ Real.sqrt (m : ℝ) - Real.sqrt (n : ℝ) := by linarith

/-- **Montgomery–Vaughan Hilbert inequality for square-root frequencies**: for any `N : ℕ` and
complex sequences `a, b : ℕ → ℂ`,
$$\|\sum_{m=1}^N \sum_{\substack{n=1 \\ n \neq m}}^N
  \frac{a(m)\overline{b(n)}}{\sqrt{m} - \sqrt{n}}\| \le
  \frac{9\pi}{2} \left(\sum_{m=1}^N \|a(m)\|^2 \sqrt{m}\right)^{1/2}
  \left(\sum_{n=1}^N \|b(n)\|^2 \sqrt{n}\right)^{1/2}.$$ -/
theorem norm_offDiag_sqrt_hilbert_le (N : ℕ) (a b : ℕ → ℂ) :
    ‖∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).erase m,
        a m * starRingEnd ℂ (b n) / ((Real.sqrt (m : ℝ) : ℂ) - (Real.sqrt (n : ℝ) : ℂ))‖ ≤
      (9 * Real.pi / 2) *
        (∑ m ∈ Finset.Icc 1 N, ‖a m‖ ^ 2 * Real.sqrt (m : ℝ)) ^ (1 / 2 : ℝ) *
        (∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2 * Real.sqrt (n : ℝ)) ^ (1 / 2 : ℝ) := by
  classical
  let s : Finset ℕ := Finset.Icc 1 N
  let Λ : Finset ℝ := s.image (fun m : ℕ ↦ Real.sqrt (m : ℝ))
  let α : ℝ → ℂ := fun x ↦ a ⌊x ^ 2⌋₊
  let β : ℝ → ℂ := fun y ↦ b ⌊y ^ 2⌋₊
  have hinj : Function.Injective (fun m : ℕ ↦ Real.sqrt (m : ℝ)) := fun m n h ↦ by
    have hsq := congrArg (· ^ 2) h
    rw [Real.sq_sqrt (Nat.cast_nonneg m), Real.sq_sqrt (Nat.cast_nonneg n)] at hsq
    exact Nat.cast_injective hsq
  have hα_eval (m : ℕ) : α (Real.sqrt (m : ℝ)) = a m := by
    simp [α, Real.sq_sqrt (Nat.cast_nonneg m)]
  have hβ_eval (n : ℕ) : β (Real.sqrt (n : ℝ)) = b n := by
    simp [β, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hlhs_eq : ∑ x ∈ Λ, ∑ y ∈ Λ.erase x,
        α x * starRingEnd ℂ (β y) / ((x : ℂ) - (y : ℂ)) =
      ∑ m ∈ s, ∑ n ∈ s.erase m,
        a m * starRingEnd ℂ (b n) / ((Real.sqrt (m : ℝ) : ℂ) - (Real.sqrt (n : ℝ) : ℂ)) := by
    dsimp only [Λ]
    rw [Finset.sum_image fun _ _ _ _ h ↦ hinj h]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.image_erase hinj, Finset.sum_image fun _ _ _ _ h ↦ hinj h]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [hα_eval m, hβ_eval n]
  have hmain := norm_offDiag_hilbert_finset_le Λ α β
  rw [hlhs_eq] at hmain
  have hspacing (m : ℕ) (hm : m ∈ s) :
      (finsetMinSpacing Λ (Real.sqrt (m : ℝ)))⁻¹ ≤ 3 * Real.sqrt (m : ℝ) := by
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hm1)
    by_cases hne : (Λ.erase (Real.sqrt (m : ℝ))).Nonempty
    · have hle_inf : 1 / (3 * Real.sqrt (m : ℝ)) ≤ finsetMinSpacing Λ (Real.sqrt (m : ℝ)) := by
        simp only [finsetMinSpacing_def, hne, ↓reduceDIte, Finset.le_inf'_iff]
        intro y hy
        obtain ⟨hn_ne, hy_mem⟩ := Finset.mem_erase.mp hy
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hy_mem
        have hmn : m ≠ n := fun h ↦ hn_ne (by rw [h])
        exact inv_three_mul_sqrt_le_abs_sub_sqrt hm1 (Finset.mem_Icc.mp hn).1 hmn
      have hpos_den : 0 < 1 / (3 * Real.sqrt (m : ℝ)) := by positivity
      calc (finsetMinSpacing Λ (Real.sqrt (m : ℝ)))⁻¹
          ≤ (1 / (3 * Real.sqrt (m : ℝ)))⁻¹ := inv_anti₀ hpos_den hle_inf
        _ = 3 * Real.sqrt (m : ℝ) := by rw [one_div, inv_inv]
    · simp only [finsetMinSpacing_def, hne, ↓reduceDIte, inv_zero]
      positivity
  have hsum_le_a : ∑ x ∈ Λ, ‖α x‖ ^ 2 * (finsetMinSpacing Λ x)⁻¹ ≤
      3 * ∑ m ∈ s, ‖a m‖ ^ 2 * Real.sqrt (m : ℝ) := by
    dsimp only [Λ]
    rw [Finset.sum_image fun _ _ _ _ h ↦ hinj h, Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    rw [hα_eval m]
    calc ‖a m‖ ^ 2 * (finsetMinSpacing Λ (Real.sqrt (m : ℝ)))⁻¹
        ≤ ‖a m‖ ^ 2 * (3 * Real.sqrt (m : ℝ)) :=
          mul_le_mul_of_nonneg_left (hspacing m hm) (sq_nonneg _)
      _ = 3 * (‖a m‖ ^ 2 * Real.sqrt (m : ℝ)) := by ring
  have hsum_le_b : ∑ y ∈ Λ, ‖β y‖ ^ 2 * (finsetMinSpacing Λ y)⁻¹ ≤
      3 * ∑ n ∈ s, ‖b n‖ ^ 2 * Real.sqrt (n : ℝ) := by
    dsimp only [Λ]
    rw [Finset.sum_image fun _ _ _ _ h ↦ hinj h, Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    rw [hβ_eval n]
    calc ‖b n‖ ^ 2 * (finsetMinSpacing Λ (Real.sqrt (n : ℝ)))⁻¹
        ≤ ‖b n‖ ^ 2 * (3 * Real.sqrt (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (hspacing n hn) (sq_nonneg _)
      _ = 3 * (‖b n‖ ^ 2 * Real.sqrt (n : ℝ)) := by ring
  have hSa_nn : 0 ≤ ∑ m ∈ s, ‖a m‖ ^ 2 * Real.sqrt (m : ℝ) :=
    Finset.sum_nonneg fun m _ ↦ mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
  have hSb_nn : 0 ≤ ∑ n ∈ s, ‖b n‖ ^ 2 * Real.sqrt (n : ℝ) :=
    Finset.sum_nonneg fun n _ ↦ mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
  have hrpow_a : (∑ x ∈ Λ, ‖α x‖ ^ 2 * (finsetMinSpacing Λ x)⁻¹) ^ (1 / 2 : ℝ) ≤
      (3 : ℝ) ^ (1 / 2 : ℝ) * (∑ m ∈ s, ‖a m‖ ^ 2 * Real.sqrt (m : ℝ)) ^ (1 / 2 : ℝ) := by
    calc (∑ x ∈ Λ, ‖α x‖ ^ 2 * (finsetMinSpacing Λ x)⁻¹) ^ (1 / 2 : ℝ)
        ≤ (3 * ∑ m ∈ s, ‖a m‖ ^ 2 * Real.sqrt (m : ℝ)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun x _ ↦
            mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (finsetMinSpacing_nonneg Λ x)))
            hsum_le_a (by norm_num)
      _ = (3 : ℝ) ^ (1 / 2 : ℝ) * (∑ m ∈ s, ‖a m‖ ^ 2 * Real.sqrt (m : ℝ)) ^ (1 / 2 : ℝ) :=
          Real.mul_rpow (by norm_num) hSa_nn
  have hrpow_b : (∑ y ∈ Λ, ‖β y‖ ^ 2 * (finsetMinSpacing Λ y)⁻¹) ^ (1 / 2 : ℝ) ≤
      (3 : ℝ) ^ (1 / 2 : ℝ) * (∑ n ∈ s, ‖b n‖ ^ 2 * Real.sqrt (n : ℝ)) ^ (1 / 2 : ℝ) := by
    calc (∑ y ∈ Λ, ‖β y‖ ^ 2 * (finsetMinSpacing Λ y)⁻¹) ^ (1 / 2 : ℝ)
        ≤ (3 * ∑ n ∈ s, ‖b n‖ ^ 2 * Real.sqrt (n : ℝ)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun y _ ↦
            mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (finsetMinSpacing_nonneg Λ y)))
            hsum_le_b (by norm_num)
      _ = (3 : ℝ) ^ (1 / 2 : ℝ) * (∑ n ∈ s, ‖b n‖ ^ 2 * Real.sqrt (n : ℝ)) ^ (1 / 2 : ℝ) :=
          Real.mul_rpow (by norm_num) hSb_nn
  have h3sq : (3 : ℝ) ^ (1 / 2 : ℝ) * (3 : ℝ) ^ (1 / 2 : ℝ) = 3 := by
    rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt (by norm_num)]
  calc ‖∑ m ∈ s, ∑ n ∈ s.erase m,
        a m * starRingEnd ℂ (b n) / ((Real.sqrt (m : ℝ) : ℂ) - (Real.sqrt (n : ℝ) : ℂ))‖
      ≤ (3 * Real.pi / 2) *
          (∑ x ∈ Λ, ‖α x‖ ^ 2 * (finsetMinSpacing Λ x)⁻¹) ^ (1 / 2 : ℝ) *
          (∑ y ∈ Λ, ‖β y‖ ^ 2 * (finsetMinSpacing Λ y)⁻¹) ^ (1 / 2 : ℝ) := hmain
    _ ≤ (3 * Real.pi / 2) *
          ((3 : ℝ) ^ (1 / 2 : ℝ) * (∑ m ∈ s, ‖a m‖ ^ 2 * Real.sqrt (m : ℝ)) ^ (1 / 2 : ℝ)) *
          ((3 : ℝ) ^ (1 / 2 : ℝ) * (∑ n ∈ s, ‖b n‖ ^ 2 * Real.sqrt (n : ℝ)) ^ (1 / 2 : ℝ)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hrpow_a (by positivity)) hrpow_b ?_
            (by positivity)
          exact Real.rpow_nonneg (Finset.sum_nonneg fun y _ ↦
            mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (finsetMinSpacing_nonneg Λ y))) _
    _ = (9 * Real.pi / 2) *
          (∑ m ∈ s, ‖a m‖ ^ 2 * Real.sqrt (m : ℝ)) ^ (1 / 2 : ℝ) *
          (∑ n ∈ s, ‖b n‖ ^ 2 * Real.sqrt (n : ℝ)) ^ (1 / 2 : ℝ) := by
          calc (3 * Real.pi / 2) *
                ((3 : ℝ) ^ (1 / 2 : ℝ) * (∑ m ∈ s, ‖a m‖ ^ 2 * Real.sqrt (m : ℝ)) ^ (1 / 2 : ℝ)) *
                ((3 : ℝ) ^ (1 / 2 : ℝ) * (∑ n ∈ s, ‖b n‖ ^ 2 * Real.sqrt (n : ℝ)) ^ (1 / 2 : ℝ))
              = (3 * Real.pi / 2) * ((3 : ℝ) ^ (1 / 2 : ℝ) * (3 : ℝ) ^ (1 / 2 : ℝ)) *
                  (∑ m ∈ s, ‖a m‖ ^ 2 * Real.sqrt (m : ℝ)) ^ (1 / 2 : ℝ) *
                  (∑ n ∈ s, ‖b n‖ ^ 2 * Real.sqrt (n : ℝ)) ^ (1 / 2 : ℝ) := by ring
            _ = (9 * Real.pi / 2) *
                  (∑ m ∈ s, ‖a m‖ ^ 2 * Real.sqrt (m : ℝ)) ^ (1 / 2 : ℝ) *
                  (∑ n ∈ s, ‖b n‖ ^ 2 * Real.sqrt (n : ℝ)) ^ (1 / 2 : ℝ) := by
                  rw [h3sq]; ring

end Papers.arxiv_2110_10796
