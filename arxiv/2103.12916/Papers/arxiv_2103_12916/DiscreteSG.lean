module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivani Sickotra, "Solitons: Kinks,
   Collisions and Breathers", arXiv:2103.12916 (v1), https://arxiv.org/abs/2103.12916. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Topology.Basic
public import Papers.arxiv_2103_12916.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Discrete Sine–Gordon Model: Frenkel–Kontorova Lattice, Dispersion, and Discrete Breathers

This module formalizes Section 6 (*Discrete Sine-Gordon Model*) of *Solitons: Kinks, Collisions
and Breathers* (`arXiv:2103.12916v1`), covering the Frenkel–Kontorova crystal-lattice Hamiltonian,
Hamilton's equations of motion, the discrete Sine–Gordon equation, its continuum limit as the
lattice spacing `h → 0`, the linearised discrete dispersion relation and phonon band, the
long-wave continuum limit, and the discrete breather discreteness threshold `h > √2 / 2`.

## Main declarations

* `Papers.arxiv_2103_12916.fkSiteEnergy`, `Papers.arxiv_2103_12916.fkWindowHamiltonian`:
  Frenkel–Kontorova lattice site energy and finite-window Hamiltonian (eq. \eqref{sgham}).
* `Papers.arxiv_2103_12916.hasDerivAt_fkWindowHamiltonian_P`,
  `Papers.arxiv_2103_12916.hasDerivAt_fkWindowHamiltonian_u`: Hamilton's partial derivatives
  (eqs. \eqref{motion1}–\eqref{motion2}).
* `Papers.arxiv_2103_12916.IsDiscreteSGSol`,
  `Papers.arxiv_2103_12916.discreteSG_at_site_of_hamiltonEquations`,
  `Papers.arxiv_2103_12916.isDiscreteSGSol_of_hamiltonEquations`,
  `Papers.arxiv_2103_12916.isDiscreteSGSol_of_hamiltonEquations_witness`,
  `Papers.arxiv_2103_12916.isDiscreteSGSol_const_two_pi`: discrete Sine–Gordon equation
  (eq. \eqref{discsg}) and non-vacuity witness.
* `Papers.arxiv_2103_12916.tendsto_discreteSecondDiff_at_zero`,
  `Papers.arxiv_2103_12916.tendsto_discreteSG_residual_at_zero`: continuum limit `h → 0`.
* `Papers.arxiv_2103_12916.IsLinearizedDiscreteSGSol`,
  `Papers.arxiv_2103_12916.discrete_sg_dispersion_iff`: linearised discrete SG dispersion
  relation (eqs. \eqref{phonon}–\eqref{dispersion}).
* `Papers.arxiv_2103_12916.discretePhononFreq`,
  `Papers.arxiv_2103_12916.discretePhononFreq_periodic`,
  `Papers.arxiv_2103_12916.discretePhononFreq_mem_band`,
  `Papers.arxiv_2103_12916.tendsto_discretePhononFreq_sq_longWave`: phonon band and long-wave
  expansion (eq. \eqref{phofreq}).
* `Papers.arxiv_2103_12916.discrete_breather_discreteness_bound`,
  `Papers.arxiv_2103_12916.lt_of_discrete_breather_band`: Boesch–Peyrard discrete breather band
  bound (eqs. \eqref{maxlifeb}–\eqref{hvalue}).

## Source correspondence

* `solitons_project_sickotra_arXiv.tex`, Section 6.2 (`L1106–1144`), Section 6.3 (`L1145–1166`),
  and Section 6.4 (`L1167–1204`).
-/

public section

noncomputable section

namespace Papers.arxiv_2103_12916

open Filter Topology
open scoped Topology

/-! ### §6.2 Frenkel–Kontorova Model & Discrete Sine–Gordon Equation -/

section FrenkelKontorova

/-- On-site plus nearest-neighbour contribution at lattice site `n` in the Frenkel–Kontorova
Sine–Gordon Hamiltonian (eq. \eqref{sgham}):
`H_n = (1 / 2) * P_n^2 + (1 / (2 * h^2)) * (u_{n + 1} - u_n)^2 + (1 - cos u_n)`. -/
def fkSiteEnergy (h : ℝ) (u P : ℤ → ℝ) (n : ℤ) : ℝ :=
  (1 / 2 : ℝ) * P n ^ 2 + (1 / (2 * h ^ 2)) * (u (n + 1) - u n) ^ 2 + sgPotential (u n)

/-- Finite-window Frenkel–Kontorova Hamiltonian `H_s = ∑ n ∈ s, H_n` over a finite lattice
window `s : Finset ℤ` (truncation of eq. \eqref{sgham} making all partial derivatives
well-defined without infinite-sum convergence hypotheses). -/
def fkWindowHamiltonian (h : ℝ) (s : Finset ℤ) (u P : ℤ → ℝ) : ℝ :=
  ∑ n ∈ s, fkSiteEnergy h u P n

/-- Hamilton's momentum derivative `∂H_s / ∂P_k = P_k` on any window `s` containing `k`
(eq. \eqref{motion1}). -/
theorem hasDerivAt_fkWindowHamiltonian_P {h : ℝ} {s : Finset ℤ} {k : ℤ} (hk : k ∈ s)
    (u P : ℤ → ℝ) :
    HasDerivAt (fun p ↦ fkWindowHamiltonian h s u (Function.update P k p)) (P k) (P k) := by
  have hfun : (fun p ↦ fkWindowHamiltonian h s u (Function.update P k p)) =
      fun p ↦ ∑ n ∈ s, ((1 / 2 : ℝ) * Function.update P k p n ^ 2 +
        (1 / (2 * h ^ 2)) * (u (n + 1) - u n) ^ 2 + sgPotential (u n)) := by
    ext p
    simp [fkWindowHamiltonian, fkSiteEnergy]
  rw [hfun]
  have hterm : ∀ n ∈ s,
      HasDerivAt (fun p : ℝ ↦ (1 / 2 : ℝ) * Function.update P k p n ^ 2 +
        (1 / (2 * h ^ 2)) * (u (n + 1) - u n) ^ 2 + sgPotential (u n))
        (if n = k then P k else 0) (P k) := by
    intro n _
    by_cases hnk : n = k
    · subst hnk
      have hsq : HasDerivAt (fun p : ℝ ↦ p ^ 2) (2 * P n) (P n) := by
        convert hasDerivAt_pow 2 (P n) using 1
        ring
      have hlin : HasDerivAt (fun p : ℝ ↦ (1 / 2 : ℝ) * p ^ 2 +
          (1 / (2 * h ^ 2)) * (u (n + 1) - u n) ^ 2 + sgPotential (u n)) (P n) (P n) := by
        convert (((hsq.const_mul (1 / 2 : ℝ)).add_const _).add_const _) using 1
        ring
      simpa [Function.update_self] using hlin
    · have hconst : (fun p : ℝ ↦ (1 / 2 : ℝ) * Function.update P k p n ^ 2 +
          (1 / (2 * h ^ 2)) * (u (n + 1) - u n) ^ 2 + sgPotential (u n)) =
          fun _ ↦ (1 / 2 : ℝ) * P n ^ 2 +
            (1 / (2 * h ^ 2)) * (u (n + 1) - u n) ^ 2 + sgPotential (u n) := by
        ext p
        rw [Function.update_of_ne hnk]
      rw [hconst, ite_eq_right_iff.mpr (fun heq ↦ absurd heq hnk)]
      exact hasDerivAt_const (P k) _
  convert HasDerivAt.fun_sum hterm using 1
  simp [hk]

/-- Hamilton's coordinate derivative `∂H_s / ∂u_k` on any window `s` containing `k - 1` and `k`
(eq. \eqref{motion2}, written in the signed form whose negative is
`(u_{k-1} - 2 u_k + u_{k+1}) / h^2 - sin(u_k)`). -/
theorem hasDerivAt_fkWindowHamiltonian_u {h : ℝ} (hh : h ≠ 0) {s : Finset ℤ} {k : ℤ}
    (hk1 : k - 1 ∈ s) (hk : k ∈ s) (u P : ℤ → ℝ) :
    HasDerivAt (fun q ↦ fkWindowHamiltonian h s (Function.update u k q) P)
      (-((u (k - 1) - 2 * u k + u (k + 1)) / h ^ 2 - Real.sin (u k))) (u k) := by
  have hfun : (fun q ↦ fkWindowHamiltonian h s (Function.update u k q) P) =
      fun q ↦ ∑ n ∈ s, ((1 / 2 : ℝ) * P n ^ 2 +
        (1 / (2 * h ^ 2)) * (Function.update u k q (n + 1) - Function.update u k q n) ^ 2 +
        sgPotential (Function.update u k q n)) := by
    ext q
    simp [fkWindowHamiltonian, fkSiteEnergy]
  rw [hfun]
  have hkne1 : k - 1 ≠ k := by omega
  have hk1ne : k + 1 ≠ k := by omega
  have hterm : ∀ n ∈ s,
      HasDerivAt (fun q : ℝ ↦ (1 / 2 : ℝ) * P n ^ 2 +
        (1 / (2 * h ^ 2)) * (Function.update u k q (n + 1) - Function.update u k q n) ^ 2 +
        sgPotential (Function.update u k q n))
        ((if n = k - 1 then (u k - u (k - 1)) / h ^ 2 else 0) +
          (if n = k then -(u (k + 1) - u k) / h ^ 2 + Real.sin (u k) else 0)) (u k) := by
    intro n _
    by_cases hnk1 : n = k - 1
    · have heq : (fun q : ℝ ↦ (1 / 2 : ℝ) * P n ^ 2 +
          (1 / (2 * h ^ 2)) *
            (Function.update u k q (n + 1) - Function.update u k q n) ^ 2 +
          sgPotential (Function.update u k q n)) =
          fun q ↦ (1 / 2 : ℝ) * P (k - 1) ^ 2 +
            (1 / (2 * h ^ 2)) * (q - u (k - 1)) ^ 2 + sgPotential (u (k - 1)) := by
        ext q
        have hnp1 : n + 1 = k := by omega
        rw [hnp1, hnk1, Function.update_self, Function.update_of_ne hkne1]
      rw [heq, ite_eq_left_iff.mpr (fun hne ↦ absurd hnk1 hne),
        ite_eq_right_iff.mpr (fun heq2 ↦ absurd (hnk1.symm.trans heq2) hkne1), add_zero]
      have hsub : HasDerivAt (fun q : ℝ ↦ q - u (k - 1)) 1 (u k) :=
        (hasDerivAt_id (u k)).sub_const (u (k - 1))
      have hsq : HasDerivAt (fun q : ℝ ↦ (q - u (k - 1)) ^ 2)
          (2 * (u k - u (k - 1)) * 1) (u k) := by
        convert hsub.pow 2 using 1
        ring
      convert ((hasDerivAt_const (u k) _).add (hsq.const_mul (1 / (2 * h ^ 2)))).add_const _
        using 1
      field_simp
      ring
    · by_cases hnk : n = k
      · have heq : (fun q : ℝ ↦ (1 / 2 : ℝ) * P n ^ 2 +
            (1 / (2 * h ^ 2)) *
              (Function.update u k q (n + 1) - Function.update u k q n) ^ 2 +
            sgPotential (Function.update u k q n)) =
            fun q ↦ (1 / 2 : ℝ) * P k ^ 2 +
              (1 / (2 * h ^ 2)) * (u (k + 1) - q) ^ 2 + sgPotential q := by
          ext q
          rw [hnk, Function.update_self, Function.update_of_ne hk1ne]
        rw [heq, ite_eq_right_iff.mpr (fun heq2 ↦ absurd heq2 hnk1),
          ite_eq_left_iff.mpr (fun hne ↦ absurd hnk hne), zero_add]
        have hsub : HasDerivAt (fun q : ℝ ↦ u (k + 1) - q) (0 - 1) (u k) :=
          (hasDerivAt_const (u k) (u (k + 1))).sub (hasDerivAt_id (u k))
        have hsq : HasDerivAt (fun q : ℝ ↦ (u (k + 1) - q) ^ 2)
            (2 * (u (k + 1) - u k) * (-1)) (u k) := by
          convert hsub.pow 2 using 1
          ring
        have hV : HasDerivAt sgPotential (Real.sin (u k)) (u k) := hasDerivAt_sgPotential (u k)
        convert ((hasDerivAt_const (u k) _).add (hsq.const_mul (1 / (2 * h ^ 2)))).add hV
          using 1
        field_simp
        ring
      · have hn1 : n + 1 ≠ k := by omega
        have heq : (fun q : ℝ ↦ (1 / 2 : ℝ) * P n ^ 2 +
            (1 / (2 * h ^ 2)) *
              (Function.update u k q (n + 1) - Function.update u k q n) ^ 2 +
            sgPotential (Function.update u k q n)) =
            fun _ ↦ (1 / 2 : ℝ) * P n ^ 2 +
              (1 / (2 * h ^ 2)) * (u (n + 1) - u n) ^ 2 + sgPotential (u n) := by
          ext q
          rw [Function.update_of_ne hn1, Function.update_of_ne hnk]
        rw [heq, ite_eq_right_iff.mpr (fun heq1 ↦ absurd heq1 hnk1),
          ite_eq_right_iff.mpr (fun heq2 ↦ absurd heq2 hnk), add_zero]
        exact hasDerivAt_const (u k) _
  convert HasDerivAt.fun_sum hterm using 1
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', hk1, hk, ↓reduceIte]
  field_simp
  ring

/-- Classical solution of the discrete Sine–Gordon equation (eq. \eqref{discsg}):
`ü_n - (u_{n-1} - 2 u_n + u_{n+1}) / h^2 + sin u_n = 0` for all `n ∈ ℤ` and `t ∈ ℝ`. -/
def IsDiscreteSGSol (h : ℝ) (u : ℤ → ℝ → ℝ) : Prop :=
  ∀ n : ℤ, ∀ t : ℝ,
    DifferentiableAt ℝ (u n) t ∧
    DifferentiableAt ℝ (fun s ↦ deriv (u n) s) t ∧
    deriv (fun s ↦ deriv (u n) s) t -
      (u (n - 1) t - 2 * u n t + u (n + 1) t) / h ^ 2 + Real.sin (u n t) = 0

theorem isDiscreteSGSol_iff (h : ℝ) (u : ℤ → ℝ → ℝ) :
    IsDiscreteSGSol h u ↔
      ∀ n : ℤ, ∀ t : ℝ,
        DifferentiableAt ℝ (u n) t ∧
        DifferentiableAt ℝ (fun s ↦ deriv (u n) s) t ∧
        deriv (fun s ↦ deriv (u n) s) t -
          (u (n - 1) t - 2 * u n t + u (n + 1) t) / h ^ 2 + Real.sin (u n t) = 0 := (Iff.rfl)

/-- Local sitewise Hamilton-to-Sine–Gordon implication: on any fixed finite lattice window
`s : Finset ℤ` containing `k - 1` and `k`, Hamilton's equations for `fkWindowHamiltonian h s` at
site `k` imply the discrete Sine–Gordon equation at `(k, t)` (eqs.
\eqref{motion1}–\eqref{discsg}). -/
theorem discreteSG_at_site_of_hamiltonEquations {h : ℝ} (hh : h ≠ 0) (s : Finset ℤ) (k : ℤ)
    (hk1 : k - 1 ∈ s) (hk : k ∈ s) {u P : ℤ → ℝ → ℝ}
    (hu : ∀ r, HasDerivAt (u k)
      (deriv (fun p ↦ fkWindowHamiltonian h s
        (fun m ↦ u m r) (Function.update (fun m ↦ P m r) k p)) (P k r)) r)
    {t : ℝ}
    (hP : HasDerivAt (P k)
      (-deriv (fun q ↦ fkWindowHamiltonian h s
        (Function.update (fun m ↦ u m t) k q) (fun m ↦ P m t)) (u k t)) t) :
    DifferentiableAt ℝ (u k) t ∧
    DifferentiableAt ℝ (fun r ↦ deriv (u k) r) t ∧
    deriv (fun r ↦ deriv (u k) r) t -
      (u (k - 1) t - 2 * u k t + u (k + 1) t) / h ^ 2 + Real.sin (u k t) = 0 := by
  have hderiv_u : (fun r ↦ deriv (u k) r) = P k := by
    ext r
    rw [(hu r).deriv,
      (hasDerivAt_fkWindowHamiltonian_P hk (fun m ↦ u m r) (fun m ↦ P m r)).deriv]
  have hderiv_H :
      deriv (fun q ↦ fkWindowHamiltonian h s
        (Function.update (fun m ↦ u m t) k q) (fun m ↦ P m t)) (u k t) =
        -((u (k - 1) t - 2 * u k t + u (k + 1) t) / h ^ 2 - Real.sin (u k t)) :=
    (hasDerivAt_fkWindowHamiltonian_u hh hk1 hk
      (fun m ↦ u m t) (fun m ↦ P m t)).deriv
  have hPt : HasDerivAt (fun r ↦ deriv (u k) r)
      ((u (k - 1) t - 2 * u k t + u (k + 1) t) / h ^ 2 - Real.sin (u k t)) t := by
    rw [hderiv_u]
    have hPkt := hP
    rw [hderiv_H, neg_neg] at hPkt
    exact hPkt
  refine ⟨(hu t).differentiableAt, hPt.differentiableAt, ?_⟩
  rw [hPt.deriv]
  ring

/-- Hamilton's equations for a per-site family of finite Frenkel–Kontorova lattice windows
`s : ℤ → Finset ℤ` (with `n - 1, n ∈ s n`) imply the discrete Sine–Gordon equation
(eqs. \eqref{motion1}–\eqref{discsg}). -/
theorem isDiscreteSGSol_of_hamiltonEquations {h : ℝ} (hh : h ≠ 0) (s : ℤ → Finset ℤ)
    (hs : ∀ n : ℤ, n - 1 ∈ s n ∧ n ∈ s n) {u P : ℤ → ℝ → ℝ}
    (hu : ∀ n t, HasDerivAt (u n)
      (deriv (fun p ↦ fkWindowHamiltonian h (s n)
        (fun m ↦ u m t) (Function.update (fun m ↦ P m t) n p)) (P n t)) t)
    (hP : ∀ n t, HasDerivAt (P n)
      (-deriv (fun q ↦ fkWindowHamiltonian h (s n)
        (Function.update (fun m ↦ u m t) n q) (fun m ↦ P m t)) (u n t)) t) :
    IsDiscreteSGSol h u := by
  rw [isDiscreteSGSol_iff]
  intro n t
  exact discreteSG_at_site_of_hamiltonEquations hh (s n) n (hs n).1 (hs n).2 (hu n) (hP n t)

/-- Standing-hypothesis non-vacuity witness for `isDiscreteSGSol_of_hamiltonEquations` with
`h = 1`, `s n = {n - 1, n}`, `u n t = 2π n`, and `P n t = 0`: the inter-site difference
`u (n + 1) t - u n t = 2π ≠ 0` gives strictly positive spring energy while all hypotheses
(`hh`, `hs`, `hu`, `hP`) hold simultaneously and yield `IsDiscreteSGSol 1 u`. -/
theorem isDiscreteSGSol_of_hamiltonEquations_witness :
    let h : ℝ := 1
    let s : ℤ → Finset ℤ := fun n ↦ {n - 1, n}
    let u : ℤ → ℝ → ℝ := fun n _ ↦ 2 * Real.pi * (n : ℝ)
    let P : ℤ → ℝ → ℝ := fun _ _ ↦ 0
    h ≠ 0 ∧
    (∀ n : ℤ, n - 1 ∈ s n ∧ n ∈ s n) ∧
    (∀ n t, HasDerivAt (u n)
      (deriv (fun p ↦ fkWindowHamiltonian h (s n)
        (fun m ↦ u m t) (Function.update (fun m ↦ P m t) n p)) (P n t)) t) ∧
    (∀ n t, HasDerivAt (P n)
      (-deriv (fun q ↦ fkWindowHamiltonian h (s n)
        (Function.update (fun m ↦ u m t) n q) (fun m ↦ P m t)) (u n t)) t) ∧
    IsDiscreteSGSol h u := by
  intro h s u P
  have hh : h ≠ 0 := one_ne_zero
  have hs : ∀ n : ℤ, n - 1 ∈ s n ∧ n ∈ s n := by
    intro n
    simp [s]
  have hu : ∀ n t, HasDerivAt (u n)
      (deriv (fun p ↦ fkWindowHamiltonian h (s n)
        (fun m ↦ u m t) (Function.update (fun m ↦ P m t) n p)) (P n t)) t := by
    intro n t
    rw [(hasDerivAt_fkWindowHamiltonian_P (hs n).2
      (fun m ↦ u m t) (fun m ↦ P m t)).deriv]
    exact hasDerivAt_const (x := t) (c := 2 * Real.pi * (n : ℝ))
  have hP : ∀ n t, HasDerivAt (P n)
      (-deriv (fun q ↦ fkWindowHamiltonian h (s n)
        (Function.update (fun m ↦ u m t) n q) (fun m ↦ P m t)) (u n t)) t := by
    intro n t
    rw [(hasDerivAt_fkWindowHamiltonian_u hh (hs n).1 (hs n).2
      (fun m ↦ u m t) (fun m ↦ P m t)).deriv, neg_neg]
    have hdiff : (u (n - 1) t - 2 * u n t + u (n + 1) t) / h ^ 2 - Real.sin (u n t) = 0 := by
      have hlin : u (n - 1) t - 2 * u n t + u (n + 1) t = 0 := by
        simp only [u]
        push_cast
        ring
      have hsin : Real.sin (u n t) = 0 := by
        have hsin_eq : u n t = ((2 * n : ℤ) : ℝ) * Real.pi := by
          simp only [u]
          push_cast
          ring
        rw [hsin_eq, Real.sin_int_mul_pi]
      rw [hlin, hsin]
      ring
    rw [hdiff]
    exact hasDerivAt_const (x := t) (c := 0)
  exact ⟨hh, hs, hu, hP, isDiscreteSGSol_of_hamiltonEquations hh s hs hu hP⟩

/-- Static lattice vacuum witness `u_n(t) = 2π` solving the discrete Sine–Gordon equation for every
non-zero lattice spacing `h ≠ 0`. -/
theorem isDiscreteSGSol_const_two_pi {h : ℝ} (hh : h ≠ 0) :
    IsDiscreteSGSol h (fun _ _ ↦ 2 * Real.pi) := by
  rw [isDiscreteSGSol_iff]
  intro n t
  refine ⟨differentiableAt_const _, ?_, ?_⟩
  · simp
  · have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
    simp only [deriv_const, Real.sin_two_pi]
    field_simp
    ring

/-- Second-order Taylor continuum limit for the symmetric finite difference:
if `f` is `C²` at `x`, then `(f (x - h) - 2 f x + f (x + h)) / h^2 → f''(x)` as `h → 0`
along `𝓝[≠] 0` (Section 6.2, line 1143). -/
theorem tendsto_discreteSecondDiff_at_zero {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    Filter.Tendsto (fun h : ℝ ↦ (f (x - h) - 2 * f x + f (x + h)) / h ^ 2)
      (𝓝[≠] 0) (nhds (deriv (deriv f) x)) := by
  obtain ⟨U, hU, hfU⟩ := hf.contDiffOn (m := (2 : ℕ)) le_rfl (by simp)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  let s : Set ℝ := Metric.ball x r
  have hsconv : Convex ℝ s := convex_ball x r
  have hxs : x ∈ s := Metric.mem_ball_self hr
  have hf_on : ContDiffOn ℝ (2 : ℕ) f s := hfU.mono hball
  have htay : Filter.Tendsto (fun y ↦ (f y - taylorWithinEval f 2 s x y) / (y - x) ^ 2)
      (𝓝[s] x) (nhds 0) :=
    Real.taylor_tendsto hsconv hxs hf_on
  have hs_nhds : s ∈ 𝓝 x := Metric.ball_mem_nhds x hr
  have hnhds_eq : 𝓝[s] x = 𝓝 x := nhdsWithin_eq_nhds.mpr hs_nhds
  have htay_nhds : Filter.Tendsto
      (fun y ↦ (f y - taylorWithinEval f 2 s x y) / (y - x) ^ 2) (𝓝 x) (nhds 0) := by
    rwa [← hnhds_eq]
  have hplus : Filter.Tendsto (fun h : ℝ ↦ x + h) (𝓝[≠] 0) (𝓝 x) := by
    have hcont : ContinuousAt (fun h : ℝ ↦ x + h) 0 := by fun_prop
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hminus : Filter.Tendsto (fun h : ℝ ↦ x - h) (𝓝[≠] 0) (𝓝 x) := by
    have hcont : ContinuousAt (fun h : ℝ ↦ x - h) 0 := by fun_prop
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have ht_p : Filter.Tendsto (fun h : ℝ ↦ (f (x + h) - taylorWithinEval f 2 s x (x + h)) / h ^ 2)
      (𝓝[≠] 0) (nhds 0) := by
    simpa [Function.comp_def, add_sub_cancel_left] using htay_nhds.comp hplus
  have ht_m : Filter.Tendsto (fun h : ℝ ↦ (f (x - h) - taylorWithinEval f 2 s x (x - h)) / h ^ 2)
      (𝓝[≠] 0) (nhds 0) := by
    simpa [Function.comp_def, sub_sub_cancel_left, neg_sq] using htay_nhds.comp hminus
  have hsum : Filter.Tendsto
      (fun h : ℝ ↦ (f (x + h) - taylorWithinEval f 2 s x (x + h)) / h ^ 2 +
        (f (x - h) - taylorWithinEval f 2 s x (x - h)) / h ^ 2)
      (𝓝[≠] 0) (nhds (0 + 0)) := ht_p.add ht_m
  have hsum_add : Filter.Tendsto
      (fun h : ℝ ↦ ((f (x + h) - taylorWithinEval f 2 s x (x + h)) / h ^ 2 +
        (f (x - h) - taylorWithinEval f 2 s x (x - h)) / h ^ 2) + deriv (deriv f) x)
      (𝓝[≠] 0) (nhds (0 + 0 + deriv (deriv f) x)) := hsum.add tendsto_const_nhds
  have huniq : UniqueDiffOn ℝ s := Metric.isOpen_ball.uniqueDiffOn
  have hid0 : iteratedDerivWithin 0 f s x = f x := by simp
  have hid1 : iteratedDerivWithin 1 f s x = deriv f x := by
    rw [iteratedDerivWithin_eq_iteratedDeriv huniq (hf.of_le (by norm_num)) hxs, iteratedDeriv_one]
  have hid2 : iteratedDerivWithin 2 f s x = deriv (deriv f) x := by
    rw [iteratedDerivWithin_eq_iteratedDeriv huniq hf hxs, iteratedDeriv_succ, iteratedDeriv_one]
  have htay_eval (y : ℝ) : taylorWithinEval f 2 s x y =
      f x + (y - x) * deriv f x + (1 / 2 : ℝ) * (y - x) ^ 2 * deriv (deriv f) x := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, smul_eq_mul,
      Nat.factorial_one, pow_one, Nat.factorial_two, Nat.cast_ofNat]
    rw [hid0, hid1, hid2]
    ring
  have hev : (fun h : ℝ ↦ ((f (x + h) - taylorWithinEval f 2 s x (x + h)) / h ^ 2 +
      (f (x - h) - taylorWithinEval f 2 s x (x - h)) / h ^ 2) + deriv (deriv f) x) =ᶠ[𝓝[≠] 0]
      (fun h : ℝ ↦ (f (x - h) - 2 * f x + f (x + h)) / h ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    rw [htay_eval (x + h), htay_eval (x - h)]
    field_simp
    ring
  rw [zero_add, zero_add] at hsum_add
  exact hsum_add.congr' hev

/-- Continuum limit of the discrete Sine–Gordon operator (Section 6.2, line 1143):
for `u_cont` twice continuously differentiable in space, the discrete residual converges to
the continuous Sine–Gordon residual `u_tt - u_xx + sin u` as `h → 0` along `𝓝[≠] 0`. -/
theorem tendsto_discreteSG_residual_at_zero {u_cont : ℝ → ℝ → ℝ} (x t : ℝ)
    (hx : ContDiff ℝ 2 (fun y ↦ u_cont y t)) :
    Filter.Tendsto
      (fun h : ℝ ↦ deriv (fun s ↦ deriv (u_cont x) s) t -
        (u_cont (x - h) t - 2 * u_cont x t + u_cont (x + h) t) / h ^ 2 +
        Real.sin (u_cont x t))
      (𝓝[≠] 0)
      (nhds (deriv (fun s ↦ deriv (u_cont x) s) t -
        deriv (fun y ↦ deriv (fun z ↦ u_cont z t) y) x + Real.sin (u_cont x t))) := by
  have h2 := tendsto_discreteSecondDiff_at_zero (f := fun y ↦ u_cont y t) (x := x) hx.contDiffAt
  exact (tendsto_const_nhds.sub h2).add tendsto_const_nhds

/-- If `u_cont` is a classical Sine–Gordon solution that is `C²` in space, the discrete
Sine–Gordon residual vanishes in the continuum limit `h → 0` along `𝓝[≠] 0`. -/
theorem tendsto_discreteSG_residual_zero_of_isSineGordonSol {u_cont : ℝ → ℝ → ℝ}
    (hsol : IsSineGordonSol u_cont) (x t : ℝ) (hx : ContDiff ℝ 2 (fun y ↦ u_cont y t)) :
    Filter.Tendsto
      (fun h : ℝ ↦ deriv (fun s ↦ deriv (u_cont x) s) t -
        (u_cont (x - h) t - 2 * u_cont x t + u_cont (x + h) t) / h ^ 2 +
        Real.sin (u_cont x t))
      (𝓝[≠] 0) (nhds 0) := by
  have hpde := ((isSineGordonSolOn_iff _ _).mp ((isSineGordonSol_iff _).mp hsol) x t
    (Set.mem_univ (x, t))).2.2.2.2
  simpa [hpde] using tendsto_discreteSG_residual_at_zero x t hx

end FrenkelKontorova

/-! ### §6.3 Linearised Discrete SG Equation & Phonon Band -/

section LinearisedDiscreteSG

/-- Classical solution of the linearised discrete Sine–Gordon equation
`ü_n - (u_{n-1} - 2 u_n + u_{n+1}) / h^2 + u_n = 0` for complex-valued lattice fields
`u : ℤ → ℝ → ℂ` (Section 6.3, lines 1147–1151). -/
def IsLinearizedDiscreteSGSol (h : ℝ) (u : ℤ → ℝ → ℂ) : Prop :=
  ∀ n : ℤ, ∀ t : ℝ,
    DifferentiableAt ℝ (u n) t ∧
    DifferentiableAt ℝ (fun s ↦ deriv (u n) s) t ∧
    deriv (fun s ↦ deriv (u n) s) t -
      (u (n - 1) t - 2 * u n t + u (n + 1) t) / ((h : ℂ) ^ 2) + u n t = 0

theorem isLinearizedDiscreteSGSol_iff (h : ℝ) (u : ℤ → ℝ → ℂ) :
    IsLinearizedDiscreteSGSol h u ↔
      ∀ n : ℤ, ∀ t : ℝ,
        DifferentiableAt ℝ (u n) t ∧
        DifferentiableAt ℝ (fun s ↦ deriv (u n) s) t ∧
        deriv (fun s ↦ deriv (u n) s) t -
          (u (n - 1) t - 2 * u n t + u (n + 1) t) / ((h : ℂ) ^ 2) + u n t = 0 := (Iff.rfl)

/-- **Discrete Sine–Gordon dispersion relation** (eqs. \eqref{phonon}–\eqref{dispersion}):
for `A ≠ 0` and `h ≠ 0`, the lattice plane wave `u_n(t) = A exp(i (κ n - ω t))` solves the
linearised discrete Sine–Gordon equation iff `ω² = 1 + (4 / h²) sin²(κ / 2)`. -/
theorem discrete_sg_dispersion_iff {A : ℂ} (hA : A ≠ 0) {h : ℝ} (hh : h ≠ 0) (κ ω : ℝ) :
    IsLinearizedDiscreteSGSol h
      (fun n t ↦ A * Complex.exp (Complex.I * (κ * n - ω * t))) ↔
      ω ^ 2 = 1 + (4 / h ^ 2) * Real.sin (κ / 2) ^ 2 := by
  let u : ℤ → ℝ → ℂ := fun n t ↦ A * Complex.exp (Complex.I * (κ * n - ω * t))
  have harg (n : ℤ) (s : ℝ) :
      HasDerivAt (fun r : ℝ ↦ Complex.I * (κ * (n : ℂ) - ω * r)) (-Complex.I * ω) s := by
    have hr : HasDerivAt (fun r : ℝ ↦ (r : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
    convert (((hasDerivAt_const s ((κ : ℂ) * n)).sub (hr.const_mul (ω : ℂ))).const_mul
      Complex.I) using 1
    simp [mul_comm]
  have hut (n : ℤ) (s : ℝ) :
      HasDerivAt (fun r ↦ u n r) (-Complex.I * ω * u n s) s := by
    have hcexp := ((harg n s).cexp).const_mul A
    convert hcexp using 1
    simp only [u]
    ring
  have hut_eq (n : ℤ) :
      (fun s ↦ deriv (fun r ↦ u n r) s) = fun s ↦ -Complex.I * ω * u n s :=
    funext fun s ↦ (hut n s).deriv
  have hutt (n : ℤ) (t : ℝ) :
      HasDerivAt (fun s ↦ deriv (fun r ↦ u n r) s) (-(ω : ℂ) ^ 2 * u n t) t := by
    rw [hut_eq n]
    convert (hut n t).const_mul (-Complex.I * ω) using 1
    symm
    calc -Complex.I * ω * (-Complex.I * ω * u n t)
        = Complex.I ^ 2 * ω ^ 2 * u n t := by ring
      _ = -(ω : ℂ) ^ 2 * u n t := by rw [Complex.I_sq]; ring
  have hshift (n : ℤ) (t : ℝ) :
      u (n - 1) t - 2 * u n t + u (n + 1) t =
        -(4 * (Real.sin (κ / 2) : ℂ) ^ 2) * u n t := by
    have hm : Complex.exp (Complex.I * (κ * ((n - 1 : ℤ) : ℂ) - ω * t)) =
        Complex.exp (-(Complex.I * κ)) *
          Complex.exp (Complex.I * (κ * (n : ℂ) - ω * t)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hp : Complex.exp (Complex.I * (κ * ((n + 1 : ℤ) : ℂ) - ω * t)) =
        Complex.exp (Complex.I * κ) *
          Complex.exp (Complex.I * (κ * (n : ℂ) - ω * t)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hcos_sum : Complex.exp (-(Complex.I * κ)) + Complex.exp (Complex.I * κ) =
        2 * (Real.cos κ : ℂ) := by
      rw [Complex.ofReal_cos, Complex.cos, mul_comm Complex.I (κ : ℂ)]
      ring_nf
    have htrig : (Real.cos κ : ℝ) - 1 = -2 * Real.sin (κ / 2) ^ 2 := by
      have h2 := Real.cos_two_mul (κ / 2)
      have hsq : Real.cos (κ / 2) ^ 2 = 1 - Real.sin (κ / 2) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq (κ / 2)]
      have hκ : 2 * (κ / 2) = κ := by ring
      rw [hκ, hsq] at h2
      linarith
    have htrigC : (Real.cos κ : ℂ) - 1 = -(2 * (Real.sin (κ / 2) : ℂ) ^ 2) := by
      calc (Real.cos κ : ℂ) - 1
          = ((Real.cos κ - 1 : ℝ) : ℂ) := by push_cast; rfl
        _ = ((-2 * Real.sin (κ / 2) ^ 2 : ℝ) : ℂ) := by rw [htrig]
        _ = -(2 * (Real.sin (κ / 2) : ℂ) ^ 2) := by push_cast; ring
    calc u (n - 1) t - 2 * u n t + u (n + 1) t
        = (Complex.exp (-(Complex.I * κ)) + Complex.exp (Complex.I * κ) - 2) * u n t := by
            simp only [u, hm, hp]
            ring
      _ = (2 * ((Real.cos κ : ℂ) - 1)) * u n t := by
            rw [hcos_sum]
            ring
      _ = -(4 * (Real.sin (κ / 2) : ℂ) ^ 2) * u n t := by
            rw [htrigC]
            ring
  have hu_ne (n : ℤ) (t : ℝ) : u n t ≠ 0 :=
    mul_ne_zero hA (Complex.exp_ne_zero _)
  change IsLinearizedDiscreteSGSol h u ↔ ω ^ 2 = 1 + (4 / h ^ 2) * Real.sin (κ / 2) ^ 2
  rw [isLinearizedDiscreteSGSol_iff]
  constructor
  · intro hsol
    have h0 := (hsol 0 0).2.2
    rw [(hutt 0 0).deriv, hshift 0 0] at h0
    have hfac : (-((ω : ℂ) ^ 2) + (4 * (Real.sin (κ / 2) : ℂ) ^ 2) / (h : ℂ) ^ 2 + 1) *
        u 0 0 = 0 := by
      linear_combination h0
    rcases mul_eq_zero.mp hfac with hc | hzero
    · have hh2 : (h : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hh)
      have hc' : ((ω ^ 2 : ℝ) : ℂ) = ((1 + (4 / h ^ 2) * Real.sin (κ / 2) ^ 2 : ℝ) : ℂ) := by
        simp only [Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_one,
          Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
        field_simp at hc ⊢
        linear_combination -hc
      exact Complex.ofReal_injective hc'
    · exact absurd hzero (hu_ne 0 0)
  · intro hdisp n t
    refine ⟨(hut n t).differentiableAt, (hutt n t).differentiableAt, ?_⟩
    rw [(hutt n t).deriv, hshift n t]
    have hdispC : ((ω : ℂ) ^ 2) = 1 + (4 / (h : ℂ) ^ 2) * (Real.sin (κ / 2) : ℂ) ^ 2 := by
      exact_mod_cast hdisp
    linear_combination -u n t * hdispC

/-- Discrete phonon frequency `ω_κ = √(1 + (4 / h²) sin²(κ / 2))` (eq. \eqref{phofreq}). -/
def discretePhononFreq (h κ : ℝ) : ℝ :=
  Real.sqrt (1 + (4 / h ^ 2) * Real.sin (κ / 2) ^ 2)

/-- Periodicity of the discrete phonon frequency `ω_{κ + 2π} = ω_κ` (Section 6.3, line 1154). -/
theorem discretePhononFreq_periodic (h κ : ℝ) :
    discretePhononFreq h (κ + 2 * Real.pi) = discretePhononFreq h κ := by
  rw [discretePhononFreq, discretePhononFreq,
    show (κ + 2 * Real.pi) / 2 = κ / 2 + Real.pi by ring, Real.sin_add_pi, neg_sq]

/-- Minimum phonon frequency `ω_0 = 1` (Section 6.3, line 1162). -/
theorem discretePhononFreq_zero (h : ℝ) : discretePhononFreq h 0 = 1 := by
  simp [discretePhononFreq]

/-- Debye cutoff (maximum phonon) frequency `ω_π = √(1 + 4 / h²)` (Section 6.3, line 1162). -/
theorem discretePhononFreq_pi (h : ℝ) :
    discretePhononFreq h Real.pi = Real.sqrt (1 + 4 / h ^ 2) := by
  simp [discretePhononFreq]

/-- Phonon band containment `ω_0 ≤ ω_κ ≤ ω_π` for all `κ : ℝ` (Section 6.3, line 1160). -/
theorem discretePhononFreq_mem_band (h κ : ℝ) :
    discretePhononFreq h 0 ≤ discretePhononFreq h κ ∧
      discretePhononFreq h κ ≤ discretePhononFreq h Real.pi := by
  rw [discretePhononFreq_zero, discretePhononFreq_pi, discretePhononFreq]
  have hnonneg : 0 ≤ (4 / h ^ 2) * Real.sin (κ / 2) ^ 2 := by positivity
  have hsin_sq : Real.sin (κ / 2) ^ 2 ≤ 1 := Real.sin_sq_le_one (κ / 2)
  have hcoeff : 0 ≤ 4 / h ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · exact Real.le_sqrt_of_sq_le (by linarith)
  · exact Real.sqrt_le_sqrt (by nlinarith)

/-- Long-wave continuum limit of the discrete dispersion relation (Section 6.3, line 1165):
setting `κ = k * h`, `1 + (4 / h²) sin²(k h / 2) → 1 + k²` as `h → 0` along `𝓝[≠] 0`. -/
theorem tendsto_discretePhononFreq_sq_longWave (k : ℝ) :
    Filter.Tendsto (fun h : ℝ ↦ 1 + (4 / h ^ 2) * Real.sin (k * h / 2) ^ 2)
      (𝓝[≠] 0) (nhds (1 + k ^ 2)) := by
  have hsinc : Filter.Tendsto (fun x : ℝ ↦ Real.sin x / x) (𝓝[≠] 0) (𝓝 1) :=
    Real.tendsto_sin_div_nhdsNE_zero
  by_cases hk : k = 0
  · subst hk
    simp
  · have hlin : Filter.Tendsto (fun h : ℝ ↦ k * h / 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hcont : ContinuousAt (fun h : ℝ ↦ k * h / 2) 0 := by fun_prop
        simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
        simp [mul_ne_zero hk hh]
    have hratio : Filter.Tendsto (fun h : ℝ ↦ Real.sin (k * h / 2) / (k * h / 2))
        (𝓝[≠] 0) (𝓝 1) := hsinc.comp hlin
    have hsq : Filter.Tendsto (fun h : ℝ ↦ (Real.sin (k * h / 2) / (k * h / 2)) ^ 2)
        (𝓝[≠] 0) (𝓝 (1 ^ 2)) := hratio.pow 2
    have hlim : Filter.Tendsto
        (fun h : ℝ ↦ 1 + k ^ 2 * (Real.sin (k * h / 2) / (k * h / 2)) ^ 2)
        (𝓝[≠] 0) (𝓝 (1 + k ^ 2 * 1 ^ 2)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul hsq)
    have hev : (fun h : ℝ ↦ 1 + k ^ 2 * (Real.sin (k * h / 2) / (k * h / 2)) ^ 2) =ᶠ[𝓝[≠] 0]
        (fun h : ℝ ↦ 1 + (4 / h ^ 2) * Real.sin (k * h / 2) ^ 2) := by
      filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
      field_simp
      ring
    simpa using hlim.congr' hev

end LinearisedDiscreteSG

/-! ### §6.4 Discrete Breathers & Discreteness Bound -/

section DiscreteBreathers

/-- **Boesch–Peyrard discrete breather discreteness threshold** (eqs.
\eqref{maxlifeb}–\eqref{hvalue}): for `h > 0`, there exists a frequency `ω` lying strictly in the
uncoupled breather band `(ω_π / 3, 1)` if and only if `h > √2 / 2`. -/
theorem discrete_breather_discreteness_bound {h : ℝ} (hh : 0 < h) :
    (∃ ω : ℝ, (1 / 3 : ℝ) * discretePhononFreq h Real.pi < ω ∧ ω < 1) ↔
      Real.sqrt 2 / 2 < h := by
  rw [discretePhononFreq_pi]
  constructor
  · rintro ⟨ω, hlow, hhigh⟩
    have hlt3 : Real.sqrt (1 + 4 / h ^ 2) < 3 := by linarith
    have hsq : 1 + 4 / h ^ 2 < 9 := by
      have := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3)).mp hlt3
      linarith
    have h4 : 4 / h ^ 2 < 8 := by linarith
    have hh2_pos : 0 < h ^ 2 := sq_pos_of_pos hh
    have h12 : (1 / 2 : ℝ) < h ^ 2 := by
      rw [div_lt_iff₀ hh2_pos] at h4
      linarith
    have hsqrt : Real.sqrt (1 / 2 : ℝ) < Real.sqrt (h ^ 2) := Real.sqrt_lt_sqrt (by norm_num) h12
    rw [Real.sqrt_sq hh.le] at hsqrt
    have hsqrt_eq : Real.sqrt (1 / 2 : ℝ) = Real.sqrt 2 / 2 := by
      rw [show (1 / 2 : ℝ) = 2 / 2 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
        Real.sqrt_sq (by norm_num)]
    linarith
  · intro hhgt
    have hsqrt_pos : 0 ≤ Real.sqrt 2 / 2 := by positivity
    have hsq : (Real.sqrt 2 / 2) ^ 2 < h ^ 2 := by nlinarith
    have hh2_gt : (1 / 2 : ℝ) < h ^ 2 := by
      have hs : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      linarith
    have hh2_pos : 0 < h ^ 2 := by linarith
    have h4 : 4 / h ^ 2 < 8 := by
      rw [div_lt_iff₀ hh2_pos]
      linarith
    have hlt3 : Real.sqrt (1 + 4 / h ^ 2) < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith
    refine ⟨((1 / 3 : ℝ) * Real.sqrt (1 + 4 / h ^ 2) + 1) / 2, ?_, ?_⟩ <;> linarith

/-- Direct sufficiency form: any breather frequency `ω` satisfying `(1 / 3) * ω_π < ω < 1`
forces the lattice spacing to satisfy `√2 / 2 < h`. -/
theorem lt_of_discrete_breather_band {h ω : ℝ} (hh : 0 < h)
    (hlow : (1 / 3 : ℝ) * discretePhononFreq h Real.pi < ω) (hhigh : ω < 1) :
    Real.sqrt 2 / 2 < h :=
  (discrete_breather_discreteness_bound hh).mp ⟨ω, hlow, hhigh⟩

end DiscreteBreathers

end Papers.arxiv_2103_12916
