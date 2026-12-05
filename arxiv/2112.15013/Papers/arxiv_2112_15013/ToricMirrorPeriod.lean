module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Gerasimov, D. R. Lebedev, S. V.
   Oblezin, "On a matrix element representation of special functions associated with toric
   varieties", arXiv:2112.15013, https://arxiv.org/abs/2112.15013. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: A. A. Gerasimov, D. R. Lebedev, and
S. V. Oblezin, "On a matrix element representation of special functions associated with toric
varieties", arXiv:2112.15013 (v1), https://arxiv.org/abs/2112.15013. Original paper copyright (c)
2021 A. A. Gerasimov, D. R. Lebedev, and S. V. Oblezin, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2112_15013.ToricReduction
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Equivariant Mirror Potential and Givental Mirror Periods

Formalization of the $T^N$-equivariant Landau--Ginzburg mirror potential, Givental mirror period
integral, smoothness, nascent Dirac-delta convergence, and positivity at $\lambda = 0$ from
A. A. Gerasimov, D. R. Lebedev, and S. V. Oblezin, *On a matrix element representation of special
functions associated with toric varieties* (`arXiv:2112.15013v1`).

## Main declarations

* `Papers.arxiv_2112_15013.sum_abs_le_two_mul_sum_max_of_mem_ker`,
  `Papers.arxiv_2112_15013.exp_neg_norm_mul_exp_le_sum_exp_of_mem_ker`:
  kernel coercivity and exponential growth bounds under column positivity of the charge matrix $m$.
* `Papers.arxiv_2112_15013.mirrorPotential`,
  `Papers.arxiv_2112_15013.giventalIntegrand`: the Givental mirror potential
  $\mathcal{F}(t, \lambda) = \sum_{j=1}^N (-t_j + \mathrm{i}\lambda_j \log t_j)$ and integrand.
* `Papers.arxiv_2112_15013.integrable_log_pow_mul_pow_mul_giventalIntegrand`,
  `Papers.arxiv_2112_15013.integrable_giventalIntegrand`: Bochner integrability
  against `toricDeltaMeasure m x`.
* `Papers.arxiv_2112_15013.toricReducedWavefunction`,
  `Papers.arxiv_2112_15013.mirrorPeriod`,
  `Papers.arxiv_2112_15013.contDiff_toricReducedWavefunction`: the reduced toric
  wavefunction $\Psi_\lambda(e^x)$, mirror period $\Psi_\lambda(q)$, and $C^\infty$ smoothness.
* `Papers.arxiv_2112_15013.tendsto_nascentDelta_mirrorPeriod`,
  `Papers.arxiv_2112_15013.toricReducedWavefunction_zero_re_pos`: nascent
  Dirac-delta convergence on `posOrthantHaar N` and strict positivity at $\lambda = 0$.

## Source correspondence

* Equivariant mirror potential , reduced wavefunction , and
  positivity  (`main.tex`, lines 393--414): `mirrorPotential`,
  `giventalIntegrand`, `toricReducedWavefunction`, `mirrorPeriod`,
  `contDiff_toricReducedWavefunction`, `tendsto_nascentDelta_mirrorPeriod`,
  `toricReducedWavefunction_zero_re_pos`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Measure Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace Matrix ContDiff

namespace Papers.arxiv_2112_15013

section MirrorPeriod

/-- **Linear coercivity on `ker (toricProj m)`.** Under column positivity `∀ j, ∃ α, 0 < m α j`,
every `u ∈ ker (toricProj m)` satisfies
`∑ j, |u j| ≤ 2 * (∑ j, ∑ α, m α j) * ∑ j, max (u j) 0`. -/
theorem sum_abs_le_two_mul_sum_max_of_mem_ker {n N : ℕ} {m : Matrix (Fin n) (Fin N) ℕ}
    (hm_pos : ∀ j, ∃ α, 0 < m α j) {u : Fin N → ℝ} (hu : u ∈ LinearMap.ker (toricProj m)) :
    ∑ j, |u j| ≤ 2 * (∑ j, ∑ α, (m α j : ℝ)) * ∑ j, max (u j) 0 := by
  by_cases hN : N = 0
  · subst hN; simp
  let S : ℝ := ∑ j : Fin N, ∑ α : Fin n, (m α j : ℝ)
  let up (j : Fin N) : ℝ := max (u j) 0
  let um (j : Fin N) : ℝ := max (-u j) 0
  have hcol (j : Fin N) : 1 ≤ ∑ α, (m α j : ℝ) := by
    obtain ⟨α, hα⟩ := hm_pos j
    exact (by exact_mod_cast hα : (1 : ℝ) ≤ (m α j : ℝ)).trans
      (Finset.single_le_sum (f := fun β : Fin n ↦ (m β j : ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ α))
  have hcol_le (j : Fin N) : ∑ α, (m α j : ℝ) ≤ S :=
    Finset.single_le_sum (f := fun i : Fin N ↦ ∑ α : Fin n, (m α i : ℝ))
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ j)
  have hS1 : 1 ≤ S := (hcol ⟨0, Nat.pos_of_ne_zero hN⟩).trans (hcol_le _)
  have hsplit (j : Fin N) : u j = up j - um j := by
    rcases le_total 0 (u j) with h | h
    · simp [up, um, h, neg_nonpos.mpr h]
    · simp [up, um, h, neg_nonneg.mpr h]
  have habs (j : Fin N) : |u j| = up j + um j := by
    rcases le_total 0 (u j) with h | h
    · simp [up, um, abs_of_nonneg h, h, neg_nonpos.mpr h]
    · simp [up, um, abs_of_nonpos h, h, neg_nonneg.mpr h]
  have hrel (α : Fin n) : ∑ j, (m α j : ℝ) * um j = ∑ j, (m α j : ℝ) * up j := by
    have h0 := (mem_ker_toricProj_iff m).mp hu α
    have hsub : ∑ j, (m α j : ℝ) * u j =
        ∑ j, (m α j : ℝ) * up j - ∑ j, (m α j : ℝ) * um j := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hsplit j, mul_sub]
    linarith
  have hum_le : ∑ j, um j ≤ S * ∑ j, up j := by
    calc ∑ j, um j
        ≤ ∑ j, (∑ α, (m α j : ℝ)) * um j :=
          Finset.sum_le_sum fun j _ ↦ le_mul_of_one_le_left (le_max_right _ _) (hcol j)
      _ = ∑ α, ∑ j, (m α j : ℝ) * um j := by simp_rw [Finset.sum_mul]; exact Finset.sum_comm
      _ = ∑ α, ∑ j, (m α j : ℝ) * up j := Finset.sum_congr rfl fun α _ ↦ hrel α
      _ = ∑ j, (∑ α, (m α j : ℝ)) * up j := by rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
      _ ≤ ∑ j, S * up j :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hcol_le j) (le_max_right _ _)
      _ = S * ∑ j, up j := (Finset.mul_sum _ _ _).symm
  have hup_nonneg : 0 ≤ ∑ j, up j := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hsum_abs : ∑ j, |u j| = ∑ j, up j + ∑ j, um j := by simp_rw [habs, Finset.sum_add_distrib]
  change ∑ j, |u j| ≤ 2 * S * ∑ j, up j
  nlinarith

/-- Exponential growth lower bound `exp (-‖s₀‖) * exp (δ * ‖u‖) ≤ ∑ j, exp (s₀ j + u j)` along
`ker (toricEuclidProj m)` when `0 < N` and every column of `m` has a positive entry. -/
theorem exp_neg_norm_mul_exp_le_sum_exp_of_mem_ker {n N : ℕ} {m : Matrix (Fin n) (Fin N) ℕ}
    (hN : 0 < N) (hm_pos : ∀ j, ∃ α, 0 < m α j) (s₀ : Fin N → ℝ)
    (u : LinearMap.ker (toricEuclidProj m :
        EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))) :
    Real.exp (-‖s₀‖) * Real.exp ((2 * (N : ℝ) * ∑ j, ∑ α, (m α j : ℝ))⁻¹ * ‖u‖) ≤
      ∑ j, Real.exp (s₀ j + u.1.ofLp j) := by
  let S : ℝ := ∑ j : Fin N, ∑ α : Fin n, (m α j : ℝ)
  have hS1 : 1 ≤ S := by
    obtain ⟨α, hα⟩ := hm_pos ⟨0, hN⟩
    exact (by exact_mod_cast hα : (1 : ℝ) ≤ (m α ⟨0, hN⟩ : ℝ)).trans <|
      (Finset.single_le_sum (f := fun β : Fin n ↦ (m β ⟨0, hN⟩ : ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ α)).trans <|
      Finset.single_le_sum (f := fun j : Fin N ↦ ∑ β : Fin n, (m β j : ℝ))
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ _)
  have hdenom : 0 < 2 * (N : ℝ) * S := by positivity
  have huker : u.1.ofLp ∈ LinearMap.ker (toricProj m) := by
    rw [LinearMap.mem_ker, ← ofLp_toricEuclidProj]
    exact congrArg WithLp.ofLp (u.2 : (toricEuclidProj m :
      EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) u.1 = 0)
  have hnorm_le : ‖u‖ ≤ ∑ j, |u.1.ofLp j| := by
    have hsq : ‖u‖ ^ 2 ≤ (∑ j, |u.1.ofLp j|) ^ 2 := by
      change ‖u.1‖ ^ 2 ≤ (∑ j, |u.1.ofLp j|) ^ 2; rw [EuclideanSpace.norm_sq_eq]
      calc ∑ j, ‖u.1.ofLp j‖ ^ 2
          = ∑ j, |u.1.ofLp j| * |u.1.ofLp j| :=
            Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq]
        _ ≤ ∑ j, |u.1.ofLp j| * ∑ k, |u.1.ofLp k| := Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun k : Fin N ↦ |u.1.ofLp k|)
              (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)) (abs_nonneg _)
        _ = (∑ j, |u.1.ofLp j|) ^ 2 := by rw [← Finset.sum_mul, sq]
    have hsum_nn : 0 ≤ ∑ j, |u.1.ofLp j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    nlinarith [norm_nonneg u]
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) fun j ↦ max (u.1.ofLp j) 0
  have hmax_sum : ∑ j, max (u.1.ofLp j) 0 ≤ (N : ℝ) * max (u.1.ofLp j₀) 0 := by
    calc ∑ j, max (u.1.ofLp j) 0
        ≤ ∑ _j : Fin N, max (u.1.ofLp j₀) 0 := Finset.sum_le_sum fun j _ ↦
          hj₀ ▸ Finset.le_sup' (fun k ↦ max (u.1.ofLp k) 0) (Finset.mem_univ j)
      _ = (N : ℝ) * max (u.1.ofLp j₀) 0 := by simp
  have hcoerc := sum_abs_le_two_mul_sum_max_of_mem_ker hm_pos huker
  have hbound : ‖u‖ ≤ (2 * (N : ℝ) * S) * max (u.1.ofLp j₀) 0 := by nlinarith
  have hδ_u : (2 * (N : ℝ) * S)⁻¹ * ‖u‖ ≤ u.1.ofLp j₀ := by
    rcases le_total (u.1.ofLp j₀) 0 with hj | hj
    · have hmax0 : max (u.1.ofLp j₀) 0 = 0 := max_eq_right hj
      have hu0 : u = 0 := norm_eq_zero.mp (le_antisymm (by nlinarith) (norm_nonneg u))
      subst hu0; simp
    · simpa [max_eq_left hj] using (inv_mul_le_iff₀ hdenom).mpr hbound
  rw [← Real.exp_add]
  exact (Real.exp_le_exp.mpr (add_le_add (neg_le_of_abs_le (norm_le_pi_norm s₀ j₀)) hδ_u)).trans
    (Finset.single_le_sum (f := fun j : Fin N ↦ Real.exp (s₀ j + u.1.ofLp j))
      (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ j₀))

/-- Uniform integrable majorant on `ker (toricEuclidProj m)` for exponential-growth weights times
the doubly-exponential cutoff `exp (-∑ j, exp (s₀ j + u j))`. -/
private theorem exists_integrable_majorant_ker {n N : ℕ} {m : Matrix (Fin n) (Fin N) ℕ}
    (hm_pos : ∀ j, ∃ α, 0 < m α j) (R : ℝ) (A : ℝ) :
    ∃ B : LinearMap.ker (toricEuclidProj m :
        EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) → ℝ,
      Integrable B volume ∧
      ∀ (s₀ : Fin N → ℝ), ‖s₀‖ ≤ R →
        ∀ u : LinearMap.ker (toricEuclidProj m :
            EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)),
          Real.exp (A * ‖s₀ + u.1.ofLp‖) * Real.exp (-∑ j, Real.exp (s₀ j + u.1.ofLp j)) ≤
            B u := by
  let K := LinearMap.ker (toricEuclidProj m :
    EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
  by_cases hN : N = 0
  · subst hN
    have : CompactSpace K := Finite.compactSpace
    refine ⟨fun _ ↦ 1, integrable_const 1, fun s₀ _ u ↦ ?_⟩
    have h0 : s₀ + u.1.ofLp = 0 := Subsingleton.elim _ _
    rw [h0, norm_zero, mul_zero, Real.exp_zero, one_mul]; simp
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
    let S : ℝ := ∑ j : Fin N, ∑ α : Fin n, (m α j : ℝ)
    have hS1 : 1 ≤ S := by
      obtain ⟨α, hα⟩ := hm_pos ⟨0, hNpos⟩
      exact (by exact_mod_cast hα : (1 : ℝ) ≤ (m α ⟨0, hNpos⟩ : ℝ)).trans <|
        (Finset.single_le_sum (f := fun β : Fin n ↦ (m β ⟨0, hNpos⟩ : ℝ))
          (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ α)).trans <|
        Finset.single_le_sum (f := fun j : Fin N ↦ ∑ β : Fin n, (m β j : ℝ))
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ _)
    let δ : ℝ := (2 * (N : ℝ) * S)⁻¹
    let c : ℝ := Real.exp (-R) * (δ ^ 2 / 2)
    have hc : 0 < c := by positivity
    let A' : ℝ := max A 0
    let C : ℝ := Real.exp (A' * R + (A' + 1) ^ 2 / (4 * c))
    refine ⟨fun u : K ↦ C * Real.exp (-(1 * ‖u‖)),
      (TauCeti.integrable_exp_neg_mul_norm (μ := (volume : Measure K)) one_pos).const_mul C,
      fun s₀ hs₀ u ↦ ?_⟩
    have hu_sup : ‖u.1.ofLp‖ ≤ ‖u‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr fun j ↦ PiLp.norm_apply_le u.1 j
    have hA_le : A * ‖s₀ + u.1.ofLp‖ ≤ A' * R + A' * ‖u‖ := by
      calc A * ‖s₀ + u.1.ofLp‖
          ≤ A' * ‖s₀ + u.1.ofLp‖ := mul_le_mul_of_nonneg_right (le_max_left A 0) (norm_nonneg _)
        _ ≤ A' * (R + ‖u‖) := mul_le_mul_of_nonneg_left
            ((norm_add_le _ _).trans (add_le_add hs₀ hu_sup)) (le_max_right A 0)
        _ = A' * R + A' * ‖u‖ := mul_add _ _ _
    have hquad_exp : (δ * ‖u‖) ^ 2 / 2 ≤ Real.exp (δ * ‖u‖) := by
      have hδ : 0 ≤ δ := by positivity
      have hsum := Real.sum_le_exp_of_nonneg (mul_nonneg hδ (norm_nonneg u)) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
        Nat.cast_one, pow_zero, pow_one, div_one] at hsum
      norm_num at hsum
      have hnorm_u : ‖(u : EuclideanSpace ℝ (Fin N))‖ = ‖u‖ := rfl
      rw [hnorm_u] at hsum
      linarith [mul_nonneg hδ (norm_nonneg u)]
    have hsum_exp : c * ‖u‖ ^ 2 ≤ ∑ j, Real.exp (s₀ j + u.1.ofLp j) := by
      calc c * ‖u‖ ^ 2
          = Real.exp (-R) * ((δ * ‖u‖) ^ 2 / 2) := by ring
        _ ≤ Real.exp (-‖s₀‖) * Real.exp (δ * ‖u‖) := mul_le_mul
            (Real.exp_le_exp.mpr (neg_le_neg hs₀)) hquad_exp (by positivity) (Real.exp_pos _).le
        _ ≤ ∑ j, Real.exp (s₀ j + u.1.ofLp j) :=
            exp_neg_norm_mul_exp_le_sum_exp_of_mem_ker hNpos hm_pos s₀ u
    have hsq_comp : (A' + 1) * ‖u‖ - c * ‖u‖ ^ 2 ≤ (A' + 1) ^ 2 / (4 * c) := by
      rw [le_div_iff₀ (by positivity : 0 < 4 * c)]; nlinarith [sq_nonneg (2 * c * ‖u‖ - (A' + 1))]
    dsimp only [C]; rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)

/-- The $T^N$-equivariant Landau--Ginzburg mirror potential
`ℱ(t, λ) = ∑ i, (-t_i + i λ_i log t_i)`. -/
def mirrorPotential {N : ℕ} (t lam : Fin N → ℝ) : ℂ :=
  ∑ i, (-(t i : ℂ) + Complex.I * (lam i : ℂ) * (Real.log (t i) : ℂ))

theorem mirrorPotential_def {N : ℕ} (t lam : Fin N → ℝ) :
    mirrorPotential t lam =
      ∑ i, (-(t i : ℂ) + Complex.I * (lam i : ℂ) * (Real.log (t i) : ℂ)) := by rfl

@[simp, grind =]
theorem mirrorPotential_apply {N : ℕ} (t lam : Fin N → ℝ) :
    mirrorPotential t lam =
      ∑ i, (-(t i : ℂ) + Complex.I * (lam i : ℂ) * (Real.log (t i) : ℂ)) := by rfl

/-- Givental mirror period integrand `∏ j, t_j ^ (i λ_j) exp (-t_j)`. -/
def giventalIntegrand {N : ℕ} (lam : Fin N → ℝ) (t : Fin N → ℝ) : ℂ :=
  ∏ j, ((t j : ℂ) ^ (Complex.I * (lam j : ℂ)) * Complex.exp (-(t j : ℂ)))

theorem giventalIntegrand_def {N : ℕ} (lam : Fin N → ℝ) (t : Fin N → ℝ) :
    giventalIntegrand lam t =
      ∏ j, ((t j : ℂ) ^ (Complex.I * (lam j : ℂ)) * Complex.exp (-(t j : ℂ))) := by rfl

@[simp, grind =]
theorem giventalIntegrand_apply {N : ℕ} (lam : Fin N → ℝ) (t : Fin N → ℝ) :
    giventalIntegrand lam t =
      ∏ j, ((t j : ℂ) ^ (Complex.I * (lam j : ℂ)) * Complex.exp (-(t j : ℂ))) := by rfl

/-- On the positive orthant `∀ j, 0 < t j`, `exp (mirrorPotential t lam)` agrees with
`giventalIntegrand lam t`. -/
theorem exp_mirrorPotential_eq_giventalIntegrand {N : ℕ} {t : Fin N → ℝ}
    (ht : ∀ j, 0 < t j) (lam : Fin N → ℝ) :
    Complex.exp (mirrorPotential t lam) = giventalIntegrand lam t := by
  rw [mirrorPotential_def, giventalIntegrand_def, Complex.exp_sum]
  exact Finset.prod_congr rfl fun j _ ↦ by
    rw [add_comm, Complex.exp_add,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (ht j).ne'),
      ← Complex.ofReal_log (ht j).le, mul_comm (Complex.I * (lam j : ℂ))]

/-- Pullback of `giventalIntegrand lam` along `orthantExp N` as a single complex exponential. -/
theorem giventalIntegrand_orthantExp {N : ℕ} (lam s : Fin N → ℝ) :
    giventalIntegrand lam (orthantExp N s) =
      Complex.exp (∑ j, (Complex.I * (lam j : ℂ) * (s j : ℂ) - (Real.exp (s j) : ℂ))) := by
  rw [← exp_mirrorPotential_eq_giventalIntegrand (orthantExp_pos N s) lam, mirrorPotential_def]
  exact congrArg Complex.exp <| Finset.sum_congr rfl fun j _ ↦ by
    simp only [orthantExp_apply, Real.log_exp]; ring

/-- Pointwise norm of `giventalIntegrand lam (orthantExp N s)`. -/
theorem norm_giventalIntegrand_orthantExp {N : ℕ} (lam s : Fin N → ℝ) :
    ‖giventalIntegrand lam (orthantExp N s)‖ = Real.exp (-∑ j, Real.exp (s j)) := by
  rw [giventalIntegrand_orthantExp, Complex.norm_exp]
  congr 1; rw [Complex.re_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [Complex.exp_ofReal_re]

/-- **Integrability of polynomial-logarithmic weights against `giventalIntegrand`.** Under
surjectivity of `toricProj m` and column positivity `∀ j, ∃ α, 0 < m α j`, every monomial in
`log t` and `t` multiplied by `giventalIntegrand lam t` is integrable with respect to
`toricDeltaMeasure m x`. -/
theorem integrable_log_pow_mul_pow_mul_giventalIntegrand {n N : ℕ} {m : Matrix (Fin n) (Fin N) ℕ}
    (hm : Function.Surjective (toricProj m)) (hm_pos : ∀ j, ∃ α, 0 < m α j)
    (lam : Fin N → ℝ) (x : Fin n → ℝ) (p d : Fin N → ℕ) :
    Integrable
      (fun t ↦ (∏ j, (Real.log (t j) : ℂ) ^ (p j) * (t j : ℂ) ^ (d j)) * giventalIntegrand lam t)
      (toricDeltaMeasure m x) := by
  let s₀ : Fin N → ℝ := toricRightInv m x
  rw [integrable_toricDeltaMeasure_iff_ker hm (toricProj_toricRightInv hm x)]
  let A : ℝ := ∑ j, ((p j : ℝ) + (d j : ℝ))
  obtain ⟨B, hB_int, hB⟩ := exists_integrable_majorant_ker hm_pos ‖s₀‖ A
  let C : ℝ := ∏ j, ((p j).factorial : ℝ)
  have hcont : Continuous
      (fun u : LinearMap.ker (toricEuclidProj m :
          EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ↦
        (∏ j, (Real.log (orthantExp N (s₀ + u.1.ofLp) j) : ℂ) ^ (p j) *
            (orthantExp N (s₀ + u.1.ofLp) j : ℂ) ^ (d j)) *
          giventalIntegrand lam (orthantExp N (s₀ + u.1.ofLp))) := by
    simp only [orthantExp_apply, Real.log_exp, giventalIntegrand_orthantExp]
    change Continuous (fun u : LinearMap.ker (toricEuclidProj m :
        EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ↦
      (∏ j, (((s₀ + WithLp.ofLp u.1) j : ℂ) ^ p j *
          (Real.exp ((s₀ + WithLp.ofLp u.1) j) : ℂ) ^ d j)) *
        Complex.exp (∑ j, (Complex.I * (lam j : ℂ) * ((s₀ + WithLp.ofLp u.1) j : ℂ) -
          (Real.exp ((s₀ + WithLp.ofLp u.1) j) : ℂ))))
    fun_prop
  refine (hB_int.const_mul C).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun u ↦ ?_)
  set s : Fin N → ℝ := s₀ + u.1.ofLp
  rw [norm_mul, norm_giventalIntegrand_orthantExp, norm_prod]
  have hprod_le :
      ∏ j, ‖(Real.log (orthantExp N s j) : ℂ) ^ (p j) * (orthantExp N s j : ℂ) ^ (d j)‖ ≤
        C * Real.exp (A * ‖s‖) := by
    have hfac (j : Fin N) :
        ‖(Real.log (orthantExp N s j) : ℂ) ^ (p j) * (orthantExp N s j : ℂ) ^ (d j)‖ ≤
          ((p j).factorial : ℝ) * Real.exp (((p j : ℝ) + (d j : ℝ)) * ‖s‖) := by
      simp only [orthantExp_apply, Real.log_exp, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
      have hsj : |s j| ≤ ‖s‖ := norm_le_pi_norm s j
      have hpow : |s j| ^ (p j) ≤ ((p j).factorial : ℝ) * Real.exp ((p j : ℝ) * ‖s‖) := by
        have h1 := Real.pow_div_factorial_le_exp |s j| (abs_nonneg (s j)) (p j)
        have hfac_pos : (0 : ℝ) < (p j).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
        rcases Nat.eq_zero_or_pos (p j) with hp0 | hp_pos
        · rw [hp0]; simp
        · have h1' : |s j| ^ (p j) ≤ ((p j).factorial : ℝ) * Real.exp |s j| := by
            rw [div_le_iff₀ hfac_pos] at h1; linarith
          have hp1 : (1 : ℝ) ≤ (p j : ℝ) := by exact_mod_cast hp_pos
          exact h1'.trans (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr <| hsj.trans <| le_mul_of_one_le_left (norm_nonneg s) hp1)
            hfac_pos.le)
      have hd_le : Real.exp ((d j : ℝ) * s j) ≤ Real.exp ((d j : ℝ) * ‖s‖) :=
        Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hsj) (Nat.cast_nonneg _))
      calc |s j| ^ p j * Real.exp ((d j : ℝ) * s j)
          ≤ (((p j).factorial : ℝ) * Real.exp ((p j : ℝ) * ‖s‖)) * Real.exp ((d j : ℝ) * ‖s‖) :=
            mul_le_mul hpow hd_le (Real.exp_pos _).le (by positivity)
        _ = ((p j).factorial : ℝ) * Real.exp (((p j : ℝ) + (d j : ℝ)) * ‖s‖) := by
            rw [mul_assoc, ← Real.exp_add, add_mul]
    calc ∏ j, ‖(Real.log (orthantExp N s j) : ℂ) ^ (p j) * (orthantExp N s j : ℂ) ^ (d j)‖
        ≤ ∏ j, (((p j).factorial : ℝ) * Real.exp (((p j : ℝ) + (d j : ℝ)) * ‖s‖)) := by
          gcongr with j; exact hfac j
      _ = C * Real.exp (A * ‖s‖) := by rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_mul]
  calc (∏ j, ‖(Real.log (orthantExp N s j) : ℂ) ^ (p j) * (orthantExp N s j : ℂ) ^ (d j)‖) *
        Real.exp (-∑ j, Real.exp (s j))
      ≤ C * (Real.exp (A * ‖s‖) * Real.exp (-∑ j, Real.exp (s j))) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hprod_le (Real.exp_pos _).le
    _ ≤ C * B u := mul_le_mul_of_nonneg_left (hB s₀ le_rfl u)
        (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)

/-- **Integrability of `giventalIntegrand`.** Under surjectivity of `toricProj m` and column
positivity `∀ j, ∃ α, 0 < m α j`, `giventalIntegrand lam` is Bochner-integrable with respect to
`toricDeltaMeasure m x` for every `lam` and `x`. -/
theorem integrable_giventalIntegrand {n N : ℕ} {m : Matrix (Fin n) (Fin N) ℕ}
    (hm : Function.Surjective (toricProj m)) (hm_pos : ∀ j, ∃ α, 0 < m α j)
    (lam : Fin N → ℝ) (x : Fin n → ℝ) :
    Integrable (giventalIntegrand lam) (toricDeltaMeasure m x) :=
  (integrable_log_pow_mul_pow_mul_giventalIntegrand hm hm_pos lam x 0 0).congr
    (Eventually.of_forall fun t ↦ by simp)

/-- Reduced toric wavefunction `Ψ_λ(e^x) = ∫_{ℝ_+^N} giventalIntegrand λ t d(toricDeltaMeasure m x)`
associated with `(m, λ)` in logarithmic quantum coordinates `x : Fin n → ℝ`. -/
def toricReducedWavefunction {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) (lam : Fin N → ℝ)
    (x : Fin n → ℝ) : ℂ := ∫ t, giventalIntegrand lam t ∂(toricDeltaMeasure m x)

theorem toricReducedWavefunction_def {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) (lam : Fin N → ℝ)
    (x : Fin n → ℝ) :
    toricReducedWavefunction m lam x = ∫ t, giventalIntegrand lam t ∂(toricDeltaMeasure m x) := by
  rfl

/-- Mirror period `Ψ_λ(q_1, ..., q_n)` in multiplicative quantum coordinates `q_α = exp (x_α)`. -/
def mirrorPeriod {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) (lam : Fin N → ℝ)
    (q : Fin n → ℝ) : ℂ :=
  ∫ t, giventalIntegrand lam t ∂(toricDeltaMeasure m (fun α ↦ Real.log (q α)))

theorem mirrorPeriod_def {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) (lam : Fin N → ℝ)
    (q : Fin n → ℝ) : mirrorPeriod m lam q =
      ∫ t, giventalIntegrand lam t ∂(toricDeltaMeasure m (fun α ↦ Real.log (q α))) := by rfl

@[simp]
theorem mirrorPeriod_exp {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) (lam : Fin N → ℝ)
    (x : Fin n → ℝ) :
    mirrorPeriod m lam (fun α ↦ Real.exp (x α)) = toricReducedWavefunction m lam x := by
  simp [mirrorPeriod_def, toricReducedWavefunction_def, Real.log_exp]

/-- Monomial-weighted mirror integral parameterized by ambient logarithmic coordinates
`y : Fin N → ℝ`. -/
def toricMonomialWave {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) (lam : Fin N → ℝ)
    (d : Fin N → ℕ) (y : Fin N → ℝ) : ℂ :=
  ∫ t, (∏ j, (t j : ℂ) ^ (d j)) * giventalIntegrand lam t ∂(toricDeltaMeasure m (toricProj m y))

theorem toricMonomialWave_def {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) (lam : Fin N → ℝ)
    (d : Fin N → ℕ) (y : Fin N → ℝ) : toricMonomialWave m lam d y =
      ∫ t, (∏ j, (t j : ℂ) ^ (d j)) * giventalIntegrand lam t
        ∂(toricDeltaMeasure m (toricProj m y)) := by rfl

@[simp, grind =]
theorem toricMonomialWave_zero {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) (lam : Fin N → ℝ)
    (y : Fin N → ℝ) :
    toricMonomialWave m lam 0 y = toricReducedWavefunction m lam (toricProj m y) := by
  simp [toricMonomialWave_def, toricReducedWavefunction_def]

/-- Logarithmic monomial kernel `exp (∑ j, ((e_j + i λ_j)(y_j + u_j) - exp(y_j + u_j)))` on
`ker (toricEuclidProj m)`. -/
private def mirrorKernel {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) (lam : Fin N → ℝ)
    (e : Fin N → ℕ) (y : Fin N → ℝ)
    (u : LinearMap.ker (toricEuclidProj m :
      EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))) : ℂ :=
  Complex.exp (∑ j, (((e j : ℂ) + Complex.I * (lam j : ℂ)) * ((y j + u.1.ofLp j : ℝ) : ℂ) -
    (Real.exp (y j + u.1.ofLp j) : ℂ)))

private theorem mirrorKernel_eq {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) (lam : Fin N → ℝ)
    (e : Fin N → ℕ) (y : Fin N → ℝ)
    (u : LinearMap.ker (toricEuclidProj m :
      EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))) :
    mirrorKernel m lam e y u = (∏ j, (orthantExp N (y + u.1.ofLp) j : ℂ) ^ (e j)) *
      giventalIntegrand lam (orthantExp N (y + u.1.ofLp)) := by
  have hprod : (∏ j, (orthantExp N (y + u.1.ofLp) j : ℂ) ^ (e j)) =
      Complex.exp (∑ j, (e j : ℂ) * ((y j + u.1.ofLp j : ℝ) : ℂ)) := by
    rw [Complex.exp_sum]
    exact Finset.prod_congr rfl fun j _ ↦ by
      rw [orthantExp_apply, Pi.add_apply, Complex.ofReal_exp, ← Complex.exp_nat_mul]
  dsimp only [mirrorKernel]
  rw [hprod, giventalIntegrand_orthantExp, ← Complex.exp_add, ← Finset.sum_add_distrib]
  exact congrArg Complex.exp <| Finset.sum_congr rfl fun j _ ↦ by simp only [Pi.add_apply]; ring

private theorem mirrorKernel_succ {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) (lam : Fin N → ℝ)
    (d : Fin N → ℕ) (j : Fin N) (y : Fin N → ℝ)
    (u : LinearMap.ker (toricEuclidProj m :
      EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))) :
    mirrorKernel m lam (d + Pi.single j 1) y u =
      (Real.exp (y j + u.1.ofLp j) : ℂ) * mirrorKernel m lam d y u := by
  rw [mirrorKernel_eq, mirrorKernel_eq, ← mul_assoc]
  congr 1
  have hsplit : (∏ i, (orthantExp N (y + u.1.ofLp) i : ℂ) ^ ((d + (Pi.single j 1 : Fin N → ℕ)) i)) =
      (orthantExp N (y + u.1.ofLp) j : ℂ) *
        ∏ i, (orthantExp N (y + u.1.ofLp) i : ℂ) ^ (d i) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      Pi.add_apply, Pi.single_eq_same, pow_add, pow_one,
      mul_comm _ (orthantExp N (y + u.1.ofLp) j : ℂ), mul_assoc]
    congr 2
    exact Finset.prod_congr rfl fun i hi ↦ by
      rw [Pi.add_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi), add_zero]
  simpa [orthantExp_apply, Pi.add_apply] using hsplit

private theorem hasFDerivAt_mirrorKernel {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ)
    (lam : Fin N → ℝ) (d : Fin N → ℕ) (y : Fin N → ℝ)
    (u : LinearMap.ker (toricEuclidProj m :
      EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))) :
    HasFDerivAt (fun z ↦ mirrorKernel m lam d z u)
      (∑ j, (ContinuousLinearMap.proj (R := ℝ) j).smulRight
        (((d j : ℂ) + Complex.I * (lam j : ℂ)) * mirrorKernel m lam d y u -
          mirrorKernel m lam (d + Pi.single j 1) y u)) y := by
  let projR (j : Fin N) : (Fin N → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have hterm (j : Fin N) : HasFDerivAt
      (fun z : Fin N → ℝ ↦ ((d j : ℂ) + Complex.I * (lam j : ℂ)) *
        ((z j + u.1.ofLp j : ℝ) : ℂ) - (Real.exp (z j + u.1.ofLp j) : ℂ))
      ((projR j).smulRight
        (((d j : ℂ) + Complex.I * (lam j : ℂ)) - (Real.exp (y j + u.1.ofLp j) : ℂ))) y := by
    have hz : HasFDerivAt (fun z : Fin N → ℝ ↦ z j + u.1.ofLp j) (projR j) y :=
      (projR j).hasFDerivAt.add_const (u.1.ofLp j)
    have h1 : HasFDerivAt
        (fun z : Fin N → ℝ ↦
          ((d j : ℂ) + Complex.I * (lam j : ℂ)) * Complex.ofRealCLM (z j + u.1.ofLp j))
        ((projR j).smulRight ((d j : ℂ) + Complex.I * (lam j : ℂ))) y :=
      ((Complex.ofRealCLM.hasFDerivAt.comp y hz).const_mul
        ((d j : ℂ) + Complex.I * (lam j : ℂ))).congr_fderiv (by
          ext v
          simp only [projR, smul_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.proj_apply, ContinuousLinearMap.smulRight_apply,
            Complex.ofRealCLM_apply, smul_eq_mul, Complex.real_smul]
          ring)
    have h2 : HasFDerivAt
        (fun z : Fin N → ℝ ↦ Complex.ofRealCLM (Real.exp (z j + u.1.ofLp j)))
        ((projR j).smulRight (Real.exp (y j + u.1.ofLp j) : ℂ)) y := by
      have hexp := hz.exp
      exact (Complex.ofRealCLM.hasFDerivAt.comp y hexp).congr_fderiv (by
        ext v
        simp only [projR, smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.proj_apply, ContinuousLinearMap.smulRight_apply,
          Complex.ofRealCLM_apply, smul_eq_mul, Complex.ofReal_mul, Complex.real_smul]
        ring)
    exact (h1.sub h2).congr_fderiv (by
      ext v
      simp only [projR, _root_.sub_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.proj_apply, smul_sub])
  refine ((Complex.hasDerivAt_exp _).comp_hasFDerivAt y
    (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm j)).congr_fderiv ?_
  ext v
  simp only [projR, smul_apply, sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, mirrorKernel_succ]
  change mirrorKernel m lam d y u * ∑ i, v i • (((d i : ℂ) + Complex.I * (lam i : ℂ)) -
    (Real.exp (y i + u.1.ofLp i) : ℂ)) = _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [Complex.real_smul]; ring

/-- Explicit Fréchet derivative of `toricMonomialWave m lam d`, expressing each partial derivative
`∂_{y_j}` as `(d_j + i λ_j) I_d(y) - I_{d + e_j}(y)`. -/
theorem hasFDerivAt_toricMonomialWave {n N : ℕ} {m : Matrix (Fin n) (Fin N) ℕ}
    (hm : Function.Surjective (toricProj m)) (hm_pos : ∀ j, ∃ α, 0 < m α j)
    (lam : Fin N → ℝ) (d : Fin N → ℕ) (y₀ : Fin N → ℝ) :
    HasFDerivAt (toricMonomialWave m lam d)
      (∑ j, (ContinuousLinearMap.proj (R := ℝ) j).smulRight
        (((d j : ℂ) + Complex.I * (lam j : ℂ)) * toricMonomialWave m lam d y₀ -
          toricMonomialWave m lam (d + Pi.single j 1) y₀)) y₀ := by
  let K := LinearMap.ker (toricEuclidProj m :
    EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
  have hwave_eq (e : Fin N → ℕ) (y : Fin N → ℝ) :
      toricMonomialWave m lam e y =
        (toricJacobian m)⁻¹ • ∫ u : K, mirrorKernel m lam e y u ∂volume := by
    rw [toricMonomialWave_def,
      integral_toricDeltaMeasure_eq_ker hm (x := toricProj m y) (s₀ := y) rfl]
    exact congrArg (fun z : ℂ ↦ (toricJacobian m)⁻¹ • z)
      (integral_congr_ae (Eventually.of_forall fun u ↦ (mirrorKernel_eq m lam e y u).symm))
  have hΦ_int (e : Fin N → ℕ) (y : Fin N → ℝ) : Integrable (mirrorKernel m lam e y) volume := by
    refine ((integrable_toricDeltaMeasure_iff_ker hm (s₀ := y) rfl _).mp
      (integrable_log_pow_mul_pow_mul_giventalIntegrand hm hm_pos lam (toricProj m y) 0 e)).congr
      (Eventually.of_forall fun u ↦ ?_)
    dsimp only; rw [mirrorKernel_eq]; congr 1
    exact Finset.prod_congr rfl fun j _ ↦ by simp only [Pi.zero_apply, pow_zero, one_mul]
  let F' (y : Fin N → ℝ) (u : K) : (Fin N → ℝ) →L[ℝ] ℂ :=
    ∑ j, (ContinuousLinearMap.proj (R := ℝ) j).smulRight
      (((d j : ℂ) + Complex.I * (lam j : ℂ)) * mirrorKernel m lam d y u -
        mirrorKernel m lam (d + Pi.single j 1) y u)
  obtain ⟨B, hB_int, hB⟩ := exists_integrable_majorant_ker hm_pos (‖y₀‖ + 1) (1 + ∑ j, (d j : ℝ))
  let C : ℝ := ∑ j, (‖(d j : ℂ) + Complex.I * (lam j : ℂ)‖ + 1)
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hF'_bound : ∀ᵐ u ∂(volume : Measure K), ∀ y ∈ Metric.ball y₀ 1, ‖F' y u‖ ≤ C * B u := by
    refine Eventually.of_forall fun u y hy ↦ ?_
    have hyR : ‖y‖ ≤ ‖y₀‖ + 1 := by
      have : ‖y - y₀‖ < 1 := by simpa [dist_eq_norm] using hy
      linarith [norm_sub_norm_le y y₀]
    set s : Fin N → ℝ := y + u.1.ofLp
    have hΦ_norm : ‖mirrorKernel m lam d y u‖ ≤
        Real.exp ((∑ j, (d j : ℝ)) * ‖s‖) * Real.exp (-∑ j, Real.exp (s j)) := by
      rw [mirrorKernel_eq, norm_mul, norm_giventalIntegrand_orthantExp, norm_prod]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      calc ∏ j, ‖(orthantExp N s j : ℂ) ^ (d j)‖
          = Real.exp (∑ j, (d j : ℝ) * s j) := by
            rw [Real.exp_sum]
            exact Finset.prod_congr rfl fun j _ ↦ by simp [orthantExp_apply, ← Real.exp_nat_mul]
        _ ≤ Real.exp ((∑ j, (d j : ℝ)) * ‖s‖) := by
            rw [Finset.sum_mul]
            exact Real.exp_le_exp.mpr <| Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left ((le_abs_self _).trans (norm_le_pi_norm s j))
                (Nat.cast_nonneg _)
    have hop : ‖F' y u‖ ≤ ∑ j, ‖((d j : ℂ) + Complex.I * (lam j : ℂ)) *
        mirrorKernel m lam d y u - mirrorKernel m lam (d + Pi.single j 1) y u‖ :=
      (norm_sum_le _ _).trans <|
        Finset.sum_le_sum fun j _ ↦ ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
          rw [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (norm_nonneg _)
    calc ‖F' y u‖
        ≤ ∑ j, (‖(d j : ℂ) + Complex.I * (lam j : ℂ)‖ + 1) *
            (Real.exp ‖s‖ * ‖mirrorKernel m lam d y u‖) := by
          refine hop.trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [mirrorKernel_succ]
          have htri : ‖((d j : ℂ) + Complex.I * (lam j : ℂ)) * mirrorKernel m lam d y u -
              (Real.exp (s j) : ℂ) * mirrorKernel m lam d y u‖ ≤
              (‖(d j : ℂ) + Complex.I * (lam j : ℂ)‖ + Real.exp (s j)) *
                ‖mirrorKernel m lam d y u‖ := by
            rw [← sub_mul, norm_mul]
            exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (by simp)) (norm_nonneg _)
          have hexp1 : 1 ≤ Real.exp ‖s‖ := Real.one_le_exp (norm_nonneg s)
          have hexps : Real.exp (s j) ≤ Real.exp ‖s‖ :=
            Real.exp_le_exp.mpr ((le_abs_self _).trans (norm_le_pi_norm s j))
          have hm1 := mul_le_mul_of_nonneg_left hexp1
            (norm_nonneg ((d j : ℂ) + Complex.I * (lam j : ℂ)))
          exact htri.trans (by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
      _ = C * (Real.exp ‖s‖ * ‖mirrorKernel m lam d y u‖) := (Finset.sum_mul _ _ _).symm
      _ ≤ C * (Real.exp ((1 + ∑ j, (d j : ℝ)) * ‖s‖) * Real.exp (-∑ j, Real.exp (s j))) :=
          mul_le_mul_of_nonneg_left (by
            calc Real.exp ‖s‖ * ‖mirrorKernel m lam d y u‖
                ≤ Real.exp ‖s‖ * (Real.exp ((∑ j, (d j : ℝ)) * ‖s‖) *
                    Real.exp (-∑ j, Real.exp (s j))) :=
                  mul_le_mul_of_nonneg_left hΦ_norm (Real.exp_pos _).le
              _ = Real.exp ((1 + ∑ j, (d j : ℝ)) * ‖s‖) * Real.exp (-∑ j, Real.exp (s j)) := by
                  rw [← mul_assoc, ← Real.exp_add]; congr 2; ring) hC_nn
      _ ≤ C * B u := mul_le_mul_of_nonneg_left (hB y hyR u) hC_nn
  have hΦ_cont (e : Fin N → ℕ) : Continuous (mirrorKernel m lam e y₀) := by
    change Continuous (fun u : K ↦ Complex.exp (∑ i, (((e i : ℂ) + Complex.I * (lam i : ℂ)) *
      ((y₀ i + WithLp.ofLp u.1 i : ℝ) : ℂ) - (Real.exp (y₀ i + WithLp.ofLp u.1 i) : ℂ))))
    fun_prop
  have hF'_meas : AEStronglyMeasurable (F' y₀) volume := by
    classical
    let projR (j : Fin N) : (Fin N → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
    have hcont_s : ∀ s : Finset (Fin N), Continuous (fun u : K ↦ ∑ j ∈ s, (projR j).smulRight
        (((d j : ℂ) + Complex.I * (lam j : ℂ)) * mirrorKernel m lam d y₀ u -
          mirrorKernel m lam (d + Pi.single j 1) y₀ u)) := by
      intro s; induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert j s hj ih =>
        simp_rw [Finset.sum_insert hj]
        exact ((ContinuousLinearMap.smulRightL ℝ (Fin N → ℝ) ℂ (projR j)).continuous.comp
          ((continuous_const.mul (hΦ_cont d)).sub (hΦ_cont (d + Pi.single j 1)))).add ih
    exact (hcont_s Finset.univ).aestronglyMeasurable
  have hint_fderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds y₀ one_pos) (Eventually.of_forall fun y ↦ (hΦ_int d y).1)
    (hΦ_int d y₀) hF'_meas hF'_bound (hB_int.const_mul C)
    (Eventually.of_forall fun u y _ ↦ hasFDerivAt_mirrorKernel m lam d y u)
  have hF'_int : Integrable (F' y₀) volume :=
    (hB_int.const_mul C).mono' hF'_meas
      (hF'_bound.mono fun u hu ↦ hu y₀ (Metric.mem_ball_self one_pos))
  refine ((hint_fderiv.const_smul (toricJacobian m)⁻¹).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ hwave_eq d y)).congr_fderiv ?_
  ext v
  have happ : (∫ a : K, F' y₀ a ∂volume) v = ∫ a : K, F' y₀ a v ∂volume :=
    ((ContinuousLinearMap.apply ℝ ℂ v).integral_comp_comm hF'_int).symm
  rw [smul_apply, happ]
  simp only [F', sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
  have hterm_int (j : Fin N) : Integrable (fun u : K ↦ v j •
      (((d j : ℂ) + Complex.I * (lam j : ℂ)) * mirrorKernel m lam d y₀ u -
        mirrorKernel m lam (d + Pi.single j 1) y₀ u)) volume :=
    (((hΦ_int d y₀).const_mul _).sub (hΦ_int (d + Pi.single j 1) y₀)).smul (v j)
  have hsum_int :
      (∫ a : K, ∑ j, v j • (((d j : ℂ) + Complex.I * (lam j : ℂ)) * mirrorKernel m lam d y₀ a -
          mirrorKernel m lam (d + Pi.single j 1) y₀ a) ∂volume) =
        ∑ j, ∫ a : K, v j • (((d j : ℂ) + Complex.I * (lam j : ℂ)) * mirrorKernel m lam d y₀ a -
          mirrorKernel m lam (d + Pi.single j 1) y₀ a) ∂volume := by
    classical
    have hind : ∀ s : Finset (Fin N), Integrable (fun a : K ↦ ∑ j ∈ s, v j •
        (((d j : ℂ) + Complex.I * (lam j : ℂ)) * mirrorKernel m lam d y₀ a -
          mirrorKernel m lam (d + Pi.single j 1) y₀ a)) volume ∧
        (∫ a : K, ∑ j ∈ s, v j • (((d j : ℂ) + Complex.I * (lam j : ℂ)) *
            mirrorKernel m lam d y₀ a - mirrorKernel m lam (d + Pi.single j 1) y₀ a) ∂volume) =
          ∑ j ∈ s, ∫ a : K, v j • (((d j : ℂ) + Complex.I * (lam j : ℂ)) *
            mirrorKernel m lam d y₀ a - mirrorKernel m lam (d + Pi.single j 1) y₀ a) ∂volume := by
      intro s; induction s using Finset.induction_on with
      | empty => exact ⟨integrable_zero _ _ _, by simp⟩
      | insert j s hj ih =>
        simp_rw [Finset.sum_insert hj]
        exact ⟨(hterm_int j).add ih.1, by rw [integral_add (hterm_int j) ih.1, ih.2]⟩
    exact (hind Finset.univ).2
  rw [hsum_int, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_smul, integral_sub ((hΦ_int d y₀).const_mul _) (hΦ_int (d + Pi.single j 1) y₀),
    integral_const_mul, smul_comm, smul_sub, hwave_eq d y₀, hwave_eq (d + Pi.single j 1) y₀]
  simp only [Complex.real_smul]; ring

/-- Smoothness (`C^∞`) of `toricMonomialWave m lam d` on `ℝ^N`. -/
theorem contDiff_toricMonomialWave {n N : ℕ} {m : Matrix (Fin n) (Fin N) ℕ}
    (hm : Function.Surjective (toricProj m)) (hm_pos : ∀ j, ∃ α, 0 < m α j)
    (lam : Fin N → ℝ) (d : Fin N → ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (toricMonomialWave m lam d) := by
  rw [contDiff_infty]
  intro k
  induction k generalizing d with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact Differentiable.continuous fun y ↦
      (hasFDerivAt_toricMonomialWave hm hm_pos lam d y).differentiableAt
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv_apply]
    refine ⟨fun y ↦ (hasFDerivAt_toricMonomialWave hm hm_pos lam d y).differentiableAt,
      by simp, fun v ↦ ?_⟩
    have hfd (y : Fin N → ℝ) : fderiv ℝ (toricMonomialWave m lam d) y v = ∑ j, (v j : ℂ) *
        (((d j : ℂ) + Complex.I * (lam j : ℂ)) * toricMonomialWave m lam d y -
          toricMonomialWave m lam (d + Pi.single j 1) y) := by
      rw [(hasFDerivAt_toricMonomialWave hm hm_pos lam d y).fderiv]
      simp [sum_apply, Complex.real_smul]
    simp_rw [hfd]
    exact ContDiff.sum fun j _ ↦ contDiff_const.mul ((contDiff_const.mul (ih d)).sub
      (ih (d + Pi.single j 1)))

/-- **Smoothness (`C^∞`) of `toricReducedWavefunction m lam`.** Under surjectivity of `toricProj m`
and column positivity `∀ j, ∃ α, 0 < m α j`, `toricReducedWavefunction m lam` is `C^∞` on `ℝ^n`. -/
theorem contDiff_toricReducedWavefunction {n N : ℕ} {m : Matrix (Fin n) (Fin N) ℕ}
    (hm : Function.Surjective (toricProj m)) (hm_pos : ∀ j, ∃ α, 0 < m α j)
    (lam : Fin N → ℝ) : ContDiff ℝ (⊤ : ℕ∞) (toricReducedWavefunction m lam) := by
  have heq : toricReducedWavefunction m lam = toricMonomialWave m lam 0 ∘ toricRightInv m := by
    ext x; simp [toricProj_toricRightInv hm x]
  rw [heq]; exact (contDiff_toricMonomialWave hm hm_pos lam 0).comp (toricRightInv m).contDiff

/-- Integrability of the nascent Dirac-delta integrand on `posOrthantHaar N`. -/
private theorem integrable_nascentDelta_haar {n N : ℕ} {m : Matrix (Fin n) (Fin N) ℕ}
    (hm : Function.Surjective (toricProj m)) (hm_pos : ∀ j, ∃ α, 0 < m α j)
    (lam : Fin N → ℝ) (x : Fin n → ℝ) {ρ : (Fin n → ℝ) → ℝ} (hρ_cont : Continuous ρ)
    {M Cρ ε : ℝ} (hε : ε ∈ Ioo 0 (2 * M)⁻¹)
    (hsupp : ∀ w, ρ w ≠ 0 → w ∈ Metric.closedBall (0 : Fin n → ℝ) M)
    (hρ_le : ∀ w, |ρ w| ≤ Cρ) (hCρ_nn : 0 ≤ Cρ)
    (hψ_ball : ∀ w ∈ Metric.closedBall (0 : Fin n → ℝ) M,
      (fun α ↦ x α + Real.log (1 + ε * w α)) ∈ Metric.closedBall x (Real.log 2)) :
    Integrable (fun t ↦ (ρ (fun α ↦ toricConstraint m x t α / ε) : ℂ) * giventalIntegrand lam t)
      (posOrthantHaar N) := by
  rw [integrable_posOrthantHaar_iff]
  let K := LinearMap.ker (toricEuclidProj m :
    EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
  let e := toricSplitEquiv hm
  have he_emb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have hvol : Measure.map e (ENNReal.ofReal (toricJacobian m)⁻¹ • (volume.prod volume)) = volume :=
    map_toricSplit_volume hm
  have hc0 : ENNReal.ofReal (toricJacobian m)⁻¹ ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr ((toricJacobian_pos_iff m).mpr hm))
  rw [← hvol, he_emb.integrable_map_iff,
    integrable_smul_measure hc0 ENNReal.ofReal_ne_top]
  let Rz : ℝ := ‖toricRightInv m‖ * (‖x‖ + Real.log 2)
  obtain ⟨B, hB_int, hB⟩ := exists_integrable_majorant_ker hm_pos Rz 0
  have hind_int : Integrable (fun p : (Fin n → ℝ) × K ↦
      (Metric.closedBall x (Real.log 2)).indicator (fun _ ↦ Cρ) p.1 * B p.2)
      (volume.prod volume) :=
    ((integrableOn_const
      (isCompact_closedBall x (Real.log 2)).measure_lt_top.ne).integrable_indicator
        Metric.isClosed_closedBall.measurableSet).mul_prod hB_int
  have hcont_p : Continuous (fun p : (Fin n → ℝ) × K ↦
      (ρ (fun α ↦ toricConstraint m x (orthantExp N (e p)) α / ε) : ℂ) *
        giventalIntegrand lam (orthantExp N (e p))) := by
    simp only [toricConstraint_orthantExp, giventalIntegrand_orthantExp]; fun_prop
  refine hind_int.mono' hcont_p.aestronglyMeasurable (Eventually.of_forall fun ⟨z, u⟩ ↦ ?_)
  have hep : e (z, u) = toricRightInv m z + u.1.ofLp := toricSplitEquiv_apply hm z u
  have hproj_ep : toricProj m (e (z, u)) = z := by
    have hu : toricProj m u.1.ofLp = 0 := by
      rw [← ofLp_toricEuclidProj]
      exact congrArg WithLp.ofLp (u.2 : (toricEuclidProj m :
        EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) u.1 = 0)
    simp [hep, map_add, toricProj_toricRightInv hm z, hu]
  let wz : Fin n → ℝ := fun α ↦ (Real.exp (z α - x α) - 1) / ε
  have hcon_eq : (fun α ↦ toricConstraint m x (orthantExp N (e (z, u))) α / ε) = wz := by
    ext α; rw [toricConstraint_orthantExp, hproj_ep]
  dsimp only [Function.comp_apply]
  rw [hcon_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    norm_giventalIntegrand_orthantExp, hep]
  by_cases hwz : ρ wz = 0
  · rw [hwz, abs_zero, zero_mul]
    exact mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ hCρ_nn) z)
      ((hB 0 (by rw [norm_zero]; positivity) u).trans' (by positivity))
  · have hz_psi : (fun α ↦ x α + Real.log (1 + ε * wz α)) = z := by
      ext α; dsimp [wz]
      rw [show 1 + ε * ((Real.exp (z α - x α) - 1) / ε) = Real.exp (z α - x α) by
        field_simp [hε.1.ne']; ring, Real.log_exp]; ring
    have hz_ball : z ∈ Metric.closedBall x (Real.log 2) := hz_psi ▸ hψ_ball wz (hsupp wz hwz)
    have hRz : ‖toricRightInv m z‖ ≤ Rz := by
      refine ((toricRightInv m).le_opNorm z).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      have hdist : ‖z - x‖ ≤ Real.log 2 := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hz_ball
      linarith [norm_sub_norm_le z x]
    rw [Set.indicator_of_mem hz_ball]
    have hB' := hB (toricRightInv m z) hRz u
    simp only [zero_mul, Real.exp_zero, one_mul] at hB'
    exact mul_le_mul (hρ_le wz) hB' (Real.exp_pos _).le hCρ_nn

/-- **Nascent Dirac-delta convergence to the mirror period.** For any continuous compactly
supported bump `ρ : (Fin n → ℝ) → ℝ` with unit integral `∫ u, ρ u = 1`, as `ε → 0⁺`,
`ε ^ (-n) • ∫ t, ρ(f(t) / ε) giventalIntegrand λ t d(posOrthantHaar N)` converges to
`∫ t, giventalIntegrand λ t d(toricDeltaMeasure m x)`. -/
theorem tendsto_nascentDelta_mirrorPeriod {n N : ℕ} {m : Matrix (Fin n) (Fin N) ℕ}
    (hm : Function.Surjective (toricProj m)) (hm_pos : ∀ j, ∃ α, 0 < m α j)
    (lam : Fin N → ℝ) (x : Fin n → ℝ) {ρ : (Fin n → ℝ) → ℝ}
    (hρ_cont : Continuous ρ) (hρ_supp : HasCompactSupport ρ)
    (hρ_int : ∫ u, ρ u ∂volume = 1) :
    Tendsto (fun ε : ℝ ↦ (ε ^ (-(n : ℤ))) •
        ∫ t, (ρ (fun α ↦ toricConstraint m x t α / ε) : ℂ) * giventalIntegrand lam t
          ∂(posOrthantHaar N))
      (𝓝[>] 0) (𝓝 (∫ t, giventalIntegrand lam t ∂(toricDeltaMeasure m x))) := by
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp hρ_supp.isCompact.isBounded
  let M : ℝ := max M₀ 0 + 1
  have hM1 : 1 ≤ M := by linarith [le_max_right M₀ 0]
  have hsupp_ball : ∀ w, ρ w ≠ 0 → w ∈ Metric.closedBall (0 : Fin n → ℝ) M := fun w hw ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hM₀ w (subset_tsupport ρ hw)).trans (by linarith [le_max_left M₀ 0])
  obtain ⟨C₀, hC₀⟩ := isBounded_iff_forall_norm_le.mp (hρ_supp.isCompact.image hρ_cont).isBounded
  let Cρ : ℝ := max C₀ 0
  have hCρ_nn : 0 ≤ Cρ := le_max_right C₀ 0
  have hρ_le (w : Fin n → ℝ) : |ρ w| ≤ Cρ := by
    by_cases hw : w ∈ tsupport ρ
    · exact (Real.norm_eq_abs _ ▸ hC₀ (ρ w) ⟨w, hw, rfl⟩).trans (le_max_left C₀ 0)
    · rw [image_eq_zero_of_notMem_tsupport hw, abs_zero]; exact hCρ_nn
  let F : (Fin n → ℝ) → ℂ := toricReducedWavefunction m lam
  have hF_cont : Continuous F := (contDiff_toricReducedWavefunction hm hm_pos lam).continuous
  obtain ⟨CF₀, hCF₀⟩ := isBounded_iff_forall_norm_le.mp
    ((isCompact_closedBall x (Real.log 2)).image hF_cont).isBounded
  let CF : ℝ := max CF₀ 0
  have hF_le {z : Fin n → ℝ} (hz : z ∈ Metric.closedBall x (Real.log 2)) : ‖F z‖ ≤ CF :=
    (hCF₀ (F z) ⟨z, hz, rfl⟩).trans (le_max_left CF₀ 0)
  let ε₀ : ℝ := (2 * M)⁻¹
  have hε₀ : 0 < ε₀ := by positivity
  let ψ (ε : ℝ) (w : Fin n → ℝ) : Fin n → ℝ := fun α ↦ x α + Real.log (1 + ε * w α)
  have hψ_ball {ε : ℝ} (hε : ε ∈ Ioo 0 ε₀) {w : Fin n → ℝ}
      (hw : w ∈ Metric.closedBall (0 : Fin n → ℝ) M) :
      (∀ α, 1 / 2 ≤ 1 + ε * w α ∧ 1 + ε * w α ≤ 3 / 2) ∧
        ψ ε w ∈ Metric.closedBall x (Real.log 2) := by
    have hεM : ε * M < 1 / 2 := by
      have hmul : ε * (2 * M) < ε₀ * (2 * M) := mul_lt_mul_of_pos_right hε.2 (by positivity)
      have h1 : ε₀ * (2 * M) = 1 := inv_mul_cancel₀ (by positivity)
      linarith
    have hwM : ‖w‖ ≤ M := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    have hbnd (α : Fin n) : 1 / 2 ≤ 1 + ε * w α ∧ 1 + ε * w α ≤ 3 / 2 := by
      have hwα : |w α| ≤ M := (norm_le_pi_norm w α).trans hwM
      constructor <;> nlinarith [neg_abs_le (w α), le_abs_self (w α), hε.1]
    refine ⟨hbnd, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm,
      pi_norm_le_iff_of_nonneg (Real.log_nonneg (by norm_num))]
    intro α; simp only [ψ, Pi.sub_apply, add_sub_cancel_left, Real.norm_eq_abs, abs_le]
    exact ⟨(Real.log_inv (2 : ℝ) ▸ Real.log_le_log (by norm_num) (by linarith [(hbnd α).1])),
      Real.log_le_log (by linarith [(hbnd α).1]) (by linarith [(hbnd α).2])⟩
  have heq_on (ε : ℝ) (hε : ε ∈ Ioo 0 ε₀) :
      (ε ^ (-(n : ℤ))) •
        ∫ t, (ρ (fun α ↦ toricConstraint m x t α / ε) : ℂ) * giventalIntegrand lam t
          ∂(posOrthantHaar N) =
      ∫ w in Metric.closedBall (0 : Fin n → ℝ) M,
        ((∏ α, (1 + ε * w α)⁻¹ : ℝ) : ℂ) * (ρ w : ℂ) * F (ψ ε w) ∂volume := by
    have hε_pos : 0 < ε := hε.1
    rw [integral_posOrthantHaar_eq_integral_toricDeltaMeasure hm
      (integrable_nascentDelta_haar hm hm_pos lam x hρ_cont hε hsupp_ball hρ_le hCρ_nn
        fun w hw ↦ (hψ_ball hε hw).2)]
    have hfib_eq (z : Fin n → ℝ) :
        ∫ t, (ρ (fun α ↦ toricConstraint m x t α / ε) : ℂ) * giventalIntegrand lam t
          ∂(toricDeltaMeasure m z) =
        (ρ (fun α ↦ (Real.exp (z α - x α) - 1) / ε) : ℂ) * F z := by
      have hae : (fun t ↦ (ρ (fun α ↦ toricConstraint m x t α / ε) : ℂ) * giventalIntegrand lam t)
          =ᵐ[toricDeltaMeasure m z]
          fun t ↦ (ρ (fun α ↦ (Real.exp (z α - x α) - 1) / ε) : ℂ) * giventalIntegrand lam t := by
        filter_upwards [ae_toricDeltaMeasure m z] with t ⟨_, hprod⟩
        rw [show (fun α ↦ toricConstraint m x t α / ε) = fun α ↦ (Real.exp (z α - x α) - 1) / ε by
          ext α; rw [toricConstraint_apply, hprod α, ← Real.exp_add]; ring_nf]
      rw [integral_congr_ae hae, integral_const_mul]; rfl
    simp_rw [hfib_eq]
    set U : Set (Fin n → ℝ) := {w | ∀ α, 0 < 1 + ε * w α}
    have hU_open : IsOpen U := isOpen_pi_iff.mpr fun w hw ↦
      ⟨Finset.univ, fun _ ↦ (fun t : ℝ ↦ 1 + ε * t) ⁻¹' Ioi 0,
        fun α _ ↦ ⟨isOpen_Ioi.preimage (by fun_prop), hw α⟩, fun y hy α ↦ hy α (by simp)⟩
    let projRn (α : Fin n) : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj α
    let ψ' (w : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
      ContinuousLinearMap.pi fun α ↦ (ε * (1 + ε * w α)⁻¹) • projRn α
    have hψ' : ∀ w ∈ U, HasFDerivWithinAt (ψ ε) (ψ' w) U w := fun w hw ↦ by
      refine (hasFDerivAt_pi.mpr fun α ↦ ?_).hasFDerivWithinAt
      have hlin : HasFDerivAt (fun y : Fin n → ℝ ↦ 1 + ε * y α) (ε • projRn α) w :=
        (((projRn α).hasFDerivAt.const_mul ε).const_add 1).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
      have hlog := (Real.hasDerivAt_log (hw α).ne').comp_hasFDerivAt w hlin
      exact (hlog.const_add (x α)).congr_fderiv (by
        ext v; simp only [projRn, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]; ring)
    have hinj : InjOn (ψ ε) U := fun w₁ hw₁ w₂ hw₂ heq ↦ by
      ext α
      have hlog : Real.log (1 + ε * w₁ α) = Real.log (1 + ε * w₂ α) := by
        linarith [congrFun heq α]
      have hexp : 1 + ε * w₁ α = 1 + ε * w₂ α := by
        rw [← Real.exp_log (hw₁ α), ← Real.exp_log (hw₂ α), hlog]
      exact mul_left_cancel₀ hε_pos.ne' (by linarith)
    have himg : ψ ε '' U = univ := by
      ext z; refine ⟨fun _ ↦ mem_univ z, fun _ ↦ ⟨fun α ↦ (Real.exp (z α - x α) - 1) / ε, ?_, ?_⟩⟩
      · intro α; dsimp
        rw [show 1 + ε * ((Real.exp (z α - x α) - 1) / ε) = Real.exp (z α - x α) by
          field_simp [hε_pos.ne']; ring]
        exact Real.exp_pos _
      · ext α; dsimp [ψ]
        rw [show 1 + ε * ((Real.exp (z α - x α) - 1) / ε) = Real.exp (z α - x α) by
          field_simp [hε_pos.ne']; ring, Real.log_exp]
        ring
    have hdet (w : Fin n → ℝ) (hw : w ∈ U) : |(ψ' w).det| = ε ^ n * ∏ α, (1 + ε * w α)⁻¹ := by
      have hlin : (ψ' w).toLinearMap = LinearMap.pi (fun α : Fin n ↦
          ((ε * (1 + ε * w α)⁻¹) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).comp (LinearMap.proj α)) := by
        ext v α; simp [ψ', projRn]
      have hd : (ψ' w).det = ε ^ n * ∏ α, (1 + ε * w α)⁻¹ := by
        rw [ContinuousLinearMap.det, hlin, LinearMap.det_pi]
        calc ∏ α : Fin n, ((ε * (1 + ε * w α)⁻¹) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).det
            = ∏ α : Fin n, (ε * (1 + ε * w α)⁻¹) := Finset.prod_congr rfl fun α _ ↦ by simp
          _ = ε ^ n * ∏ α, (1 + ε * w α)⁻¹ := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hd, abs_of_pos (mul_pos (pow_pos hε_pos n)
        (Finset.prod_pos fun α _ ↦ inv_pos.mpr (hw α)))]
    have hball_sub : Metric.closedBall (0 : Fin n → ℝ) M ⊆ U :=
      fun w hw α ↦ by linarith [((hψ_ball hε hw).1 α).1]
    have hjac := integral_image_eq_integral_abs_det_fderiv_smul
      (μ := (volume : Measure (Fin n → ℝ))) hU_open.measurableSet hψ' hinj
      (fun z ↦ (ρ (fun α ↦ (Real.exp (z α - x α) - 1) / ε) : ℂ) * F z)
    rw [himg, Measure.restrict_univ] at hjac; rw [hjac]
    have hset_congr :
        (∫ w in U, |(ψ' w).det| •
            ((ρ (fun α ↦ (Real.exp (ψ ε w α - x α) - 1) / ε) : ℂ) * F (ψ ε w)) ∂volume) =
          ∫ w in U, (ε ^ n : ℝ) • (((∏ α, (1 + ε * w α)⁻¹ : ℝ) : ℂ) * (ρ w : ℂ) * F (ψ ε w))
            ∂volume := by
      refine setIntegral_congr_fun hU_open.measurableSet fun w hw ↦ ?_
      rw [hdet w hw, show (fun α ↦ (Real.exp (ψ ε w α - x α) - 1) / ε) = w by
        ext α; dsimp [ψ]; rw [add_sub_cancel_left, Real.exp_log (hw α)]
        field_simp [hε_pos.ne']; ring]
      simp [Complex.real_smul, mul_assoc]
    rw [hset_congr, integral_smul, smul_smul, show ε ^ (-(n : ℤ)) * ε ^ n = 1 by
      rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero n hε_pos.ne')], one_smul]
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      hU_open.measurableSet.nullMeasurableSet
      hball_sub (Eventually.of_forall fun w ⟨_, hw_not⟩ ↦ ?_)
    have hρ0 : ρ w = 0 := by by_contra hne; exact hw_not (hsupp_ball w hne)
    simp [hρ0]
  have hlim_ball : Tendsto (fun ε : ℝ ↦ ∫ w in Metric.closedBall (0 : Fin n → ℝ) M,
      ((∏ α, (1 + ε * w α)⁻¹ : ℝ) : ℂ) * (ρ w : ℂ) * F (ψ ε w) ∂volume) (𝓝[>] 0)
      (𝓝 (∫ w in Metric.closedBall (0 : Fin n → ℝ) M, (ρ w : ℂ) * F x ∂volume)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ : Fin n → ℝ ↦ ((2 : ℝ) ^ n * Cρ * CF)) ?_ ?_
      (integrableOn_const (isCompact_closedBall (0 : Fin n → ℝ) M).measure_lt_top.ne) ?_
    · filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
      have hprod_cont : ContinuousOn (fun w : Fin n → ℝ ↦ ∏ α, (1 + ε * w α)⁻¹)
          (Metric.closedBall 0 M) := by
        classical
        have hind : ∀ s : Finset (Fin n), ContinuousOn
            (fun w : Fin n → ℝ ↦ ∏ α ∈ s, (1 + ε * w α)⁻¹) (Metric.closedBall 0 M) := by
          intro s; induction s using Finset.induction_on with
          | empty => simpa using continuousOn_const
          | insert α s hα ih =>
            simp_rw [Finset.prod_insert hα]
            exact (ContinuousOn.inv₀ (by fun_prop) fun w hw ↦ by
              linarith [((hψ_ball hε hw).1 α).1]).mul ih
        exact hind Finset.univ
      refine (ContinuousOn.mul (ContinuousOn.mul
        (Complex.continuous_ofReal.comp_continuousOn hprod_cont) (by fun_prop))
        (hF_cont.comp_continuousOn (continuousOn_pi.mpr fun α ↦ continuousOn_const.add
          (ContinuousOn.log (by fun_prop) fun w hw ↦ by linarith [((hψ_ball hε hw).1 α).1])))
        ).aestronglyMeasurable Metric.isClosed_closedBall.measurableSet
    · filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
      refine ae_restrict_of_forall_mem Metric.isClosed_closedBall.measurableSet fun w hw ↦ ?_
      obtain ⟨hbnd, hψw⟩ := hψ_ball hε hw
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
        Real.norm_eq_abs]
      have hprod_le : |∏ α, (1 + ε * w α)⁻¹| ≤ (2 : ℝ) ^ n := by
        rw [abs_of_pos (Finset.prod_pos fun α _ ↦ inv_pos.mpr (by linarith [(hbnd α).1]))]
        calc ∏ α, (1 + ε * w α)⁻¹ ≤ ∏ _α : Fin n, (2 : ℝ) := by
              gcongr with α
              · intro β _; exact inv_nonneg.mpr (by linarith [(hbnd β).1])
              · rw [inv_le_comm₀ (by linarith [(hbnd α).1]) (by norm_num)]; linarith [(hbnd α).1]
          _ = (2 : ℝ) ^ n := by simp
      calc |∏ α, (1 + ε * w α)⁻¹| * |ρ w| * ‖F (ψ ε w)‖
          ≤ (2 : ℝ) ^ n * Cρ * ‖F (ψ ε w)‖ := mul_le_mul_of_nonneg_right
            (mul_le_mul hprod_le (hρ_le w) (abs_nonneg _) (by positivity)) (norm_nonneg _)
        _ ≤ (2 : ℝ) ^ n * Cρ * CF := mul_le_mul_of_nonneg_left (hF_le hψw) (by positivity)
    · refine ae_restrict_of_forall_mem Metric.isClosed_closedBall.measurableSet fun w _ ↦ ?_
      have h1 : Tendsto (fun ε : ℝ ↦ ((∏ α, (1 + ε * w α)⁻¹ : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 1) := by
        have hc : ContinuousAt (fun ε : ℝ ↦ (∏ α, (1 + ε * w α)⁻¹ : ℝ)) 0 := by
          classical
          have hind : ∀ s : Finset (Fin n), ContinuousAt
              (fun ε : ℝ ↦ ∏ α ∈ s, (1 + ε * w α)⁻¹) 0 := by
            intro s; induction s using Finset.induction_on with
            | empty => simpa using continuousAt_const
            | insert α s hα ih =>
              simp_rw [Finset.prod_insert hα]
              exact (ContinuousAt.inv₀ (by fun_prop) (by simp)).mul ih
          exact hind Finset.univ
        have hcomp : Tendsto (fun ε : ℝ ↦ ((∏ α, (1 + ε * w α)⁻¹ : ℝ) : ℂ)) (𝓝 0) (𝓝 1) := by
          have hc0 : (∏ α : Fin n, (1 + (0 : ℝ) * w α)⁻¹ : ℝ) = 1 := by simp
          simpa [Function.comp_def, hc0] using
            (Complex.continuous_ofReal.continuousAt.tendsto.comp hc.tendsto)
        exact hcomp.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun ε : ℝ ↦ F (ψ ε w)) (𝓝[>] 0) (𝓝 (F x)) :=
        hF_cont.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr fun α ↦ by
          have hcα : ContinuousAt (fun ε : ℝ ↦ x α + Real.log (1 + ε * w α)) 0 :=
            continuousAt_const.add ((Real.continuousAt_log (by norm_num)).comp (by fun_prop))
          simpa using hcα.tendsto.mono_left nhdsWithin_le_nhds)
      simpa using ((h1.mul tendsto_const_nhds).mul h2)
  have hball_eq_univ :
      (∫ w in Metric.closedBall (0 : Fin n → ℝ) M, (ρ w : ℂ) * F x ∂volume) = F x := by
    have hset : (∫ w in Metric.closedBall (0 : Fin n → ℝ) M, (ρ w : ℂ) * F x ∂volume) =
        ∫ w, (ρ w : ℂ) * F x ∂volume :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ by
        have hρ0 : ρ w = 0 := by by_contra hne; exact hw (hsupp_ball w hne)
        simp [hρ0]
    rw [hset, integral_mul_const, integral_complex_ofReal, hρ_int, Complex.ofReal_one, one_mul]
  rw [hball_eq_univ] at hlim_ball
  exact hlim_ball.congr' <| by
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε; exact (heq_on ε hε).symm

/-- **Strict positivity of the real part of `toricReducedWavefunction m 0 x`.** At `λ = 0`, the
reduced wavefunction is real and strictly positive for every `x : Fin n → ℝ`. -/
theorem toricReducedWavefunction_zero_re_pos {n N : ℕ} {m : Matrix (Fin n) (Fin N) ℕ}
    (hm : Function.Surjective (toricProj m)) (hm_pos : ∀ j, ∃ α, 0 < m α j)
    (x : Fin n → ℝ) : 0 < (toricReducedWavefunction m 0 x).re := by
  let K := LinearMap.ker (toricEuclidProj m :
    EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
  let s₀ : Fin N → ℝ := toricRightInv m x
  have hint0 : Integrable
      (fun u : K ↦ giventalIntegrand (0 : Fin N → ℝ) (orthantExp N (s₀ + u.1.ofLp))) volume :=
    (integrable_toricDeltaMeasure_iff_ker hm (toricProj_toricRightInv hm x) _).mp
      (integrable_giventalIntegrand hm hm_pos 0 x)
  have hval (u : K) : giventalIntegrand (0 : Fin N → ℝ) (orthantExp N (s₀ + u.1.ofLp)) =
      (Real.exp (-∑ j, Real.exp ((s₀ + u.1.ofLp) j)) : ℂ) := by
    rw [giventalIntegrand_orthantExp, Complex.ofReal_exp]; congr 1; simp [Complex.ofReal_sum]
  have hint_real : Integrable
      (fun u : K ↦ Real.exp (-∑ j, Real.exp ((s₀ + u.1.ofLp) j))) volume :=
    (Complex.reCLM.integrable_comp hint0).congr (Eventually.of_forall fun u ↦ by
      dsimp only; rw [Complex.reCLM_apply, hval u, Complex.ofReal_re])
  rw [toricReducedWavefunction_def,
    integral_toricDeltaMeasure_eq_ker hm (toricProj_toricRightInv hm x),
    Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    show (∫ u : K, giventalIntegrand 0 (orthantExp N (s₀ + u.1.ofLp)) ∂volume).re =
      ∫ u : K, Real.exp (-∑ j, Real.exp ((s₀ + u.1.ofLp) j)) ∂volume by
      simp_rw [hval]; rw [integral_complex_ofReal, Complex.ofReal_re]]
  exact mul_pos (inv_pos.mpr ((toricJacobian_pos_iff m).mpr hm)) (integral_exp_pos hint_real)

/-- Nonvanishing of `toricReducedWavefunction m 0 x` for every `x : Fin n → ℝ`. -/
theorem toricReducedWavefunction_zero_ne_zero {n N : ℕ} {m : Matrix (Fin n) (Fin N) ℕ}
    (hm : Function.Surjective (toricProj m)) (hm_pos : ∀ j, ∃ α, 0 < m α j)
    (x : Fin n → ℝ) : toricReducedWavefunction m 0 x ≠ 0 := fun h0 ↦
  lt_irrefl 0 (h0 ▸ toricReducedWavefunction_zero_re_pos hm hm_pos x)

end MirrorPeriod

end Papers.arxiv_2112_15013
