module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pouria Behnoudfar, Gabriele Loli, Alessandro Reali, Giancarlo Sangalli, Victor M. Calo,
"Explicit high-order generalized-alpha methods for isogeometric analysis of structural dynamics",
arXiv:2102.11536 (v1), https://arxiv.org/abs/2102.11536, DOI: 10.1016/j.cma.2021.114344.
Original paper copyright (c) 2021 Pouria Behnoudfar, Gabriele Loli, Alessandro Reali,
Giancarlo Sangalli, Victor M. Calo, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2102_11536.Defs
public import Papers.arxiv_2102_11536.MultiPatchPreconditioner

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 6 Initial-Boundary Value Problem Witnesses

This module connects the Section 6 analytical manufactured wave solutions
(`manufacturedDispersion1D`, `manufacturedWave2D`, and `manufacturedWave3D` from
`MultiPatchPreconditioner.lean`) to the continuous hyperbolic initial-boundary value problem
predicate `IsWaveIBVPSolution` (`Explicitrev4.tex`, Eq. (1) and Section 6,
Eq. (54)), providing explicit non-vacuity witnesses for `WaveIBVPData` and
`IsWaveIBVPSolution` in 1D and 2D on $(0, 1)^d$ and in 3D on $(0, \pi)^3$ with homogeneous
Dirichlet boundary conditions.

## Main declarations

- `unitOpenIntervalCube`, `frontier_unitOpenIntervalCube`
- `manufacturedDispersion1D_isWaveIBVPSolution`
- `manufacturedWave2D_isWaveIBVPSolution`
- `manufacturedWave3D_isWaveIBVPSolution`
-/

@[expose] public section

namespace Papers.arxiv_2102_11536

/-- Open unit hypercube $(0, 1)^d \subset \mathbb{R}^d$ used as the spatial domain $\Omega$ in the
Section 6 wave equation benchmarks (`Explicitrev4.tex`, Section 6.1–6.2). -/
def unitOpenIntervalCube (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun _ : Fin d ↦ Set.Ioo (0 : ℝ) 1

/-- Every point on the topological boundary $\partial((0, 1)^d)$ has at least one coordinate equal
to $0$ or $1$. -/
theorem frontier_unitOpenIntervalCube {d : ℕ} {x : Fin d → ℝ}
    (hx : x ∈ frontier (unitOpenIntervalCube d)) :
    ∃ k : Fin d, x k = 0 ∨ x k = 1 := by
  have hopen : IsOpen (unitOpenIntervalCube d) :=
    isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  rw [hopen.frontier_eq, Set.mem_sdiff, unitOpenIntervalCube, closure_pi_set,
    closure_Ioo zero_ne_one] at hx
  rcases hx with ⟨hclosed, hnotopen⟩
  simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hclosed hnotopen
  obtain ⟨k, hk⟩ := hnotopen
  refine ⟨k, ?_⟩
  rcases eq_or_lt_of_le (hclosed k).1 with h0 | h0
  · exact Or.inl h0.symm
  · rcases eq_or_lt_of_le (hclosed k).2 with h1 | h1
    · exact Or.inr h1
    · exact absurd ⟨h0, h1⟩ hk

/-- **Section 6.2 1D Wave IBVP Witness (`Explicitrev4.tex`, Eq. (55))**:
$u(x, t) = \sin(j \pi x) \cos(\pi t)$ solves `IsWaveIBVPSolution` on $\Omega = (0, 1)$ with wave
speed $\omega = 1 / j$, zero damping, zero source, and homogeneous Dirichlet boundary condition
$u_D = 0$ on $\partial\Omega$. -/
theorem manufacturedDispersion1D_isWaveIBVPSolution {j : ℕ} (hj : j ≠ 0) (T : ℝ) :
    let prob : WaveIBVPData 1 :=
      { domain := unitOpenIntervalCube 1
        finalTime := T
        waveSpeed := 1 / (j : ℝ)
        damping := 0
        source := fun _ _ ↦ 0
        dirichletData := fun _ ↦ 0
        initDispl := fun x ↦ manufacturedDispersion1D j (x 0) 0
        initVel := fun x ↦ deriv (fun s ↦ manufacturedDispersion1D j (x 0) s) 0 }
    IsWaveIBVPSolution prob (fun t x ↦ manufacturedDispersion1D j (x 0) t) := by
  intro prob
  refine ⟨fun x _ t _ ↦ ?_, fun x hx t _ ↦ ?_, fun x _ ↦ ⟨rfl, rfl⟩⟩
  · have hsum : (∑ k : Fin 1,
        iteratedDeriv 2 (fun ξ ↦ manufacturedDispersion1D j (Function.update x k ξ 0) t)
          (x k)) =
        iteratedDeriv 2 (fun ξ ↦ manufacturedDispersion1D j ξ t) (x 0) := by
      rw [Fin.sum_univ_one]
      have hfn : (fun ξ ↦ manufacturedDispersion1D j (Function.update x 0 ξ 0) t) =
          fun ξ ↦ manufacturedDispersion1D j ξ t := by
        ext ξ; simp
      rw [hfn]
    simp only [prob, hsum, zero_mul, add_zero]
    exact manufacturedDispersion1D_wave_eq hj (x 0) t
  · obtain ⟨k, hk⟩ := frontier_unitOpenIntervalCube hx
    fin_cases k
    change x 0 = 0 ∨ x 0 = 1 at hk
    rcases hk with h0 | h1
    · simp [prob, h0]
    · simp [prob, h1, Real.sin_nat_mul_pi]

/-- **Section 6.1 2D Wave IBVP Witness (`Explicitrev4.tex`, line 976 repaired)**:
$u(x, y, t) = \sin(10\pi x)\sin(10\pi y)[\cos(10\sqrt{2}\pi t) + \sin(10\sqrt{2}\pi t)]$ solves
`IsWaveIBVPSolution` on $\Omega = (0, 1)^2$ with wave speed $\omega = 1$, zero damping, zero
source, and homogeneous Dirichlet boundary condition $u_D = 0$ on $\partial\Omega$. -/
theorem manufacturedWave2D_isWaveIBVPSolution (T : ℝ) :
    let prob : WaveIBVPData 2 :=
      { domain := unitOpenIntervalCube 2
        finalTime := T
        waveSpeed := 1
        damping := 0
        source := fun _ _ ↦ 0
        dirichletData := fun _ ↦ 0
        initDispl := fun x ↦ manufacturedWave2D (x 0) (x 1) 0
        initVel := fun x ↦ deriv (fun s ↦ manufacturedWave2D (x 0) (x 1) s) 0 }
    IsWaveIBVPSolution prob (fun t x ↦ manufacturedWave2D (x 0) (x 1) t) := by
  intro prob
  refine ⟨fun x _ t _ ↦ ?_, fun x hx t _ ↦ ?_, fun x _ ↦ ⟨rfl, rfl⟩⟩
  · have hsum : (∑ k : Fin 2,
        iteratedDeriv 2
          (fun ξ ↦ manufacturedWave2D (Function.update x k ξ 0) (Function.update x k ξ 1) t)
          (x k)) =
        iteratedDeriv 2 (fun ξ ↦ manufacturedWave2D ξ (x 1) t) (x 0) +
          iteratedDeriv 2 (fun η ↦ manufacturedWave2D (x 0) η t) (x 1) := by
      rw [Fin.sum_univ_two]
      have hfn0 : (fun ξ ↦
          manufacturedWave2D (Function.update x 0 ξ 0) (Function.update x 0 ξ 1) t) =
          fun ξ ↦ manufacturedWave2D ξ (x 1) t := by
        ext ξ; simp
      have hfn1 : (fun η ↦
          manufacturedWave2D (Function.update x 1 η 0) (Function.update x 1 η 1) t) =
          fun η ↦ manufacturedWave2D (x 0) η t := by
        ext η; simp
      rw [hfn0, hfn1]
    simp only [prob, hsum, one_pow, one_mul, zero_mul, add_zero]
    exact manufacturedWave2D_wave_eq (x 0) (x 1) t
  · obtain ⟨k, hk⟩ := frontier_unitOpenIntervalCube hx
    have h10 : Real.sin (10 * Real.pi) = 0 := by
      simpa using Real.sin_nat_mul_pi 10
    fin_cases k
    · change x 0 = 0 ∨ x 0 = 1 at hk
      rcases hk with h0 | h1
      · simp [prob, h0]
      · simp [prob, h1, h10]
    · change x 1 = 0 ∨ x 1 = 1 at hk
      rcases hk with h0 | h1
      · simp [prob, h0]
      · simp [prob, h1, h10]

private lemma frontier_openIntervalCube {d : ℕ} {a b : ℝ} (hab : a ≠ b) {x : Fin d → ℝ}
    (hx : x ∈ frontier (Set.pi Set.univ fun _ : Fin d ↦ Set.Ioo a b)) :
    ∃ k : Fin d, x k = a ∨ x k = b := by
  have hopen : IsOpen (Set.pi Set.univ fun _ : Fin d ↦ Set.Ioo a b) :=
    isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  rw [hopen.frontier_eq, Set.mem_sdiff, closure_pi_set, closure_Ioo hab] at hx
  rcases hx with ⟨hclosed, hnotopen⟩
  simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hclosed hnotopen
  obtain ⟨k, hk⟩ := hnotopen
  refine ⟨k, ?_⟩
  rcases eq_or_lt_of_le (hclosed k).1 with ha | ha
  · exact Or.inl ha.symm
  · rcases eq_or_lt_of_le (hclosed k).2 with hb | hb
    · exact Or.inr hb
    · exact absurd ⟨ha, hb⟩ hk

/-- **Section 6.3 3D Wave IBVP Witness (`Explicitrev4.tex`, line 1010)**:
$u(x_1, x_2, x_3, t) = \sin(x_1)\sin(x_2)\sin(x_3)[\cos(20\pi t) + \sin(20\pi t)]$ solves
`IsWaveIBVPSolution` on $\Omega = (0, \pi)^3$ with wave speed $\omega = 20\pi / \sqrt{3}$,
zero damping, zero source, and homogeneous Dirichlet boundary condition $u_D = 0$ on
$\partial\Omega$. -/
theorem manufacturedWave3D_isWaveIBVPSolution (T : ℝ) :
    let prob : WaveIBVPData 3 :=
      { domain := Set.pi Set.univ fun _ : Fin 3 ↦ Set.Ioo (0 : ℝ) Real.pi
        finalTime := T
        waveSpeed := 20 * Real.pi / Real.sqrt 3
        damping := 0
        source := fun _ _ ↦ 0
        dirichletData := fun _ ↦ 0
        initDispl := fun x ↦ manufacturedWave3D (x 0) (x 1) (x 2) 0
        initVel := fun x ↦ deriv (fun s ↦ manufacturedWave3D (x 0) (x 1) (x 2) s) 0 }
    IsWaveIBVPSolution prob (fun t x ↦ manufacturedWave3D (x 0) (x 1) (x 2) t) := by
  intro prob
  refine ⟨fun x _ t _ ↦ ?_, fun x hx t _ ↦ ?_, fun x _ ↦ ⟨rfl, rfl⟩⟩
  · have hsum : (∑ k : Fin 3,
        iteratedDeriv 2
          (fun ξ ↦ manufacturedWave3D (Function.update x k ξ 0)
            (Function.update x k ξ 1) (Function.update x k ξ 2) t)
          (x k)) =
        iteratedDeriv 2 (fun ξ ↦ manufacturedWave3D ξ (x 1) (x 2) t) (x 0) +
          iteratedDeriv 2 (fun η ↦ manufacturedWave3D (x 0) η (x 2) t) (x 1) +
          iteratedDeriv 2 (fun ζ ↦ manufacturedWave3D (x 0) (x 1) ζ t) (x 2) := by
      rw [Fin.sum_univ_three]
      have hfn0 : (fun ξ ↦
          manufacturedWave3D (Function.update x 0 ξ 0)
            (Function.update x 0 ξ 1) (Function.update x 0 ξ 2) t) =
          fun ξ ↦ manufacturedWave3D ξ (x 1) (x 2) t := by
        ext ξ; simp
      have hfn1 : (fun η ↦
          manufacturedWave3D (Function.update x 1 η 0)
            (Function.update x 1 η 1) (Function.update x 1 η 2) t) =
          fun η ↦ manufacturedWave3D (x 0) η (x 2) t := by
        ext η; simp
      have hfn2 : (fun ζ ↦
          manufacturedWave3D (Function.update x 2 ζ 0)
            (Function.update x 2 ζ 1) (Function.update x 2 ζ 2) t) =
          fun ζ ↦ manufacturedWave3D (x 0) (x 1) ζ t := by
        ext ζ; simp
      rw [hfn0, hfn1, hfn2]
    simp only [prob, hsum, zero_mul, add_zero]
    exact manufacturedWave3D_wave_eq (x 0) (x 1) (x 2) t
  · obtain ⟨k, hk⟩ := frontier_openIntervalCube Real.pi_ne_zero.symm hx
    fin_cases k
    · change x 0 = 0 ∨ x 0 = Real.pi at hk
      rcases hk with h0 | hpi
      · simp [prob, h0]
      · simp [prob, hpi]
    · change x 1 = 0 ∨ x 1 = Real.pi at hk
      rcases hk with h0 | hpi
      · simp [prob, h0]
      · simp [prob, hpi]
    · change x 2 = 0 ∨ x 2 = Real.pi at hk
      rcases hk with h0 | hpi
      · simp [prob, h0]
      · simp [prob, hpi]

end Papers.arxiv_2102_11536
