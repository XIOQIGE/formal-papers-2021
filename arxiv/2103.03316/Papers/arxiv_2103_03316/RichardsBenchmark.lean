module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramakrishna Tipireddy, Panos Stinis,
   Alexandre M. Tartakovsky, "Time-dependent stochastic basis adaptation for uncertainty
   quantification", arXiv:2103.03316 (v1, 2021-03-04), https://arxiv.org/abs/2103.03316.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Process.LaplaceMixtureCovariance
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2103_03316.RichardsEquation

import Mathlib.Topology.Order.DenselyOrdered

/-!
# Richards Iterative Domain Decomposition and Benchmark Process (`arXiv:2103.03316`, §4.2 & §5.2)

Formalization of the Section 4.2 iterative domain-decomposition interface matching characterization
and the Section 5.2 numerical test-problem specification (including the exponential-covariance
Gaussian log-conductivity field and its log-normal saturated hydraulic conductivity process) from
Ramakrishna Tipireddy, Panos Stinis, and Alexandre M. Tartakovsky, *Time-dependent stochastic basis
adaptation for uncertainty quantification* (`arXiv:2103.03316`, 2021-03-04):

- **Section 4.2 iterative domain decomposition** (line 263): `IsRichardsSolOn` on arbitrary
  subintervals `(xL, xR)`, interface trace extension `richardsInterfaceTrace`, subdomain matching
  predicate `IsRichardsInterfaceMatched` (continuity `ψ_i(t, x_i) = ψ_{i+1}(t, x_i) = α_i(t)` and
  Darcy–Buckingham flux continuity across `nodes : Fin (m + 2) → ℝ`), fixed-point characterization
  `isRichardsInterfaceMatched_fixedPoint_iff`, restriction
  `IsRichardsSol.toIsRichardsInterfaceMatched`, and piecewise gluing (`glueRichardsSubdomains`)
  with global continuity on `[0, L]`, outer Dirichlet boundary values, and interior subdomain PDE
  satisfaction.
- **Section 5.2 numerical test problem** (lines 402–406): `L = 10`, `ψ₀ = 0`, `ψ_L = -0.35`, linear
  initial profile `ψ(0, x) = ((ψ_L - ψ₀) / L) * x`, exponential covariance kernel
  `richardsBenchmarkExpCorr` proved positive semidefinite
  (`isCovarianceKernel_richardsBenchmarkExpCorr`), log-normal moments
  (`richards_benchmark_lognormal_moments`), and construction of the full Gaussian/log-normal
  saturated conductivity process (`exists_richardsBenchmark_lognormal_process`).

## Main declarations

- `Papers.arxiv_2103_03316.IsRichardsSolOn`, `isRichardsSol_iff_isRichardsSolOn`,
  `Papers.arxiv_2103_03316.richardsFluxWithin`
- `Papers.arxiv_2103_03316.richardsInterfaceTrace`,
  `Papers.arxiv_2103_03316.IsRichardsInterfaceMatched`,
  `Papers.arxiv_2103_03316.isRichardsInterfaceMatched_fixedPoint_iff`,
  `Papers.arxiv_2103_03316.IsRichardsSol.toIsRichardsInterfaceMatched`,
  `Papers.arxiv_2103_03316.glueRichardsSubdomains`,
  `Papers.arxiv_2103_03316.IsRichardsInterfaceMatched.glue_continuousOn`,
  `Papers.arxiv_2103_03316.IsRichardsInterfaceMatched.glue_global_properties`
- `Papers.arxiv_2103_03316.richardsBenchmarkL`, `richardsBenchmarkLeftBC`,
  `richardsBenchmarkRightBC`, `richardsBenchmarkMeanK`, `richardsBenchmarkStdK`,
  `richardsBenchmarkInit`, `richardsBenchmarkExpCorr`,
  `isCovarianceKernel_richardsBenchmarkExpCorr`, `richardsBenchmark_params`,
  `richards_benchmark_lognormal_moments`, `exists_richardsBenchmark_lognormal_process`

## Source correspondence

- `main.tex`:
  - Section 4.2 (`main.tex` line 263): iterative domain-decomposition interface
    condition for the nonlinear Richards equation.
  - Section 5.2 (`main.tex` lines 402–406): Richards benchmark parameters $L = 10$, $\psi_0 = 0$,
    $\psi_L = -0.35$, linear initial profile, $\mu_k = 5$, $\sigma_k = 0.5$, CV $= 0.1$,
    exponential covariance with correlation length $L / 4$.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2103_03316

/-! ### Section 4.2 iterative domain decomposition for 1D Richards equation -/

section RichardsDD

/-- Classical 1D nonlinear Richards equation on an arbitrary interval `(xL, xR)` for `t ∈ I`
with time-dependent boundary traces `gL, gR : ℝ → ℝ`:
`∂_t ψ - ∂_x [ K(x, ψ) (∂_x ψ + 1) ] = 0`, spatial continuity on `[xL, xR]`, temporal
continuity at `t = 0`, `ψ(t, xL) = gL t`, `ψ(t, xR) = gR t`, and `ψ(0, x) = ψInit x` on
`(xL, xR)` (equations `(22)`–`(23)` on a subdomain). -/
def IsRichardsSolOn (I : Set ℝ) (xL xR : ℝ) (K : ℝ → ℝ → ℝ)
    (gL gR : ℝ → ℝ) (ψInit : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ I, ContinuousOn (ψ t) (Icc xL xR)) ∧
  (∀ x ∈ Ioo xL xR, ContinuousWithinAt (fun s ↦ ψ s x) (insert 0 I) 0) ∧
  (∀ t ∈ I, ∀ x ∈ Ioo xL xR,
    DifferentiableAt ℝ (fun s ↦ ψ s x) t ∧
    DifferentiableAt ℝ (ψ t) x ∧
    DifferentiableAt ℝ (fun y ↦ richardsFlux K ψ t y) x ∧
    deriv (fun s ↦ ψ s x) t - deriv (fun y ↦ richardsFlux K ψ t y) x = 0) ∧
  (∀ t ∈ I, ψ t xL = gL t ∧ ψ t xR = gR t) ∧
  (∀ x ∈ Ioo xL xR, ψ 0 x = ψInit x)

theorem isRichardsSolOn_def (I : Set ℝ) (xL xR : ℝ) (K : ℝ → ℝ → ℝ)
    (gL gR : ℝ → ℝ) (ψInit : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ) :
    IsRichardsSolOn I xL xR K gL gR ψInit ψ ↔
      (∀ t ∈ I, ContinuousOn (ψ t) (Icc xL xR)) ∧
      (∀ x ∈ Ioo xL xR, ContinuousWithinAt (fun s ↦ ψ s x) (insert 0 I) 0) ∧
      (∀ t ∈ I, ∀ x ∈ Ioo xL xR,
        DifferentiableAt ℝ (fun s ↦ ψ s x) t ∧
        DifferentiableAt ℝ (ψ t) x ∧
        DifferentiableAt ℝ (fun y ↦ richardsFlux K ψ t y) x ∧
        deriv (fun s ↦ ψ s x) t - deriv (fun y ↦ richardsFlux K ψ t y) x = 0) ∧
      (∀ t ∈ I, ψ t xL = gL t ∧ ψ t xR = gR t) ∧
      (∀ x ∈ Ioo xL xR, ψ 0 x = ψInit x) :=
  Iff.rfl

@[simp, grind =]
theorem isRichardsSolOn_iff (I : Set ℝ) (xL xR : ℝ) (K : ℝ → ℝ → ℝ)
    (gL gR : ℝ → ℝ) (ψInit : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ) :
    IsRichardsSolOn I xL xR K gL gR ψInit ψ ↔
      (∀ t ∈ I, ContinuousOn (ψ t) (Icc xL xR)) ∧
      (∀ x ∈ Ioo xL xR, ContinuousWithinAt (fun s ↦ ψ s x) (insert 0 I) 0) ∧
      (∀ t ∈ I, ∀ x ∈ Ioo xL xR,
        DifferentiableAt ℝ (fun s ↦ ψ s x) t ∧
        DifferentiableAt ℝ (ψ t) x ∧
        DifferentiableAt ℝ (fun y ↦ richardsFlux K ψ t y) x ∧
        deriv (fun s ↦ ψ s x) t - deriv (fun y ↦ richardsFlux K ψ t y) x = 0) ∧
      (∀ t ∈ I, ψ t xL = gL t ∧ ψ t xR = gR t) ∧
      (∀ x ∈ Ioo xL xR, ψ 0 x = ψInit x) :=
  Iff.rfl

/-- Equivalence between `IsRichardsSol` on `(0, L)` and `IsRichardsSolOn` with constant boundary
traces `fun _ ↦ ψ₀` and `fun _ ↦ ψL`. -/
theorem isRichardsSol_iff_isRichardsSolOn (I : Set ℝ) (L : ℝ) (K : ℝ → ℝ → ℝ)
    (ψ₀ ψL : ℝ) (ψInit : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ) :
    IsRichardsSol I L K ψ₀ ψL ψInit ψ ↔
      IsRichardsSolOn I 0 L K (fun _ ↦ ψ₀) (fun _ ↦ ψL) ψInit ψ := by
  rw [isRichardsSol_iff, isRichardsSolOn_iff]

/-- Full boundary/interface trace family extending interior interface values `α : Fin m → ℝ → ℝ`
by the outer Dirichlet values `ψ₀` (at index `0`) and `ψL` (at index `m + 1`). -/
def richardsInterfaceTrace {m : ℕ} (ψ₀ ψL : ℝ) (α : Fin m → ℝ → ℝ)
    (k : Fin (m + 2)) (t : ℝ) : ℝ :=
  if _ : k.val = 0 then ψ₀
  else if _ : k.val = m + 1 then ψL
  else α ⟨k.val - 1, by omega⟩ t

theorem richardsInterfaceTrace_def {m : ℕ} (ψ₀ ψL : ℝ) (α : Fin m → ℝ → ℝ)
    (k : Fin (m + 2)) (t : ℝ) :
    richardsInterfaceTrace ψ₀ ψL α k t =
      if _ : k.val = 0 then ψ₀
      else if _ : k.val = m + 1 then ψL
      else α ⟨k.val - 1, by omega⟩ t := by
  rfl

@[simp, grind =]
theorem richardsInterfaceTrace_zero {m : ℕ} (ψ₀ ψL : ℝ) (α : Fin m → ℝ → ℝ) (t : ℝ) :
    richardsInterfaceTrace ψ₀ ψL α 0 t = ψ₀ := by
  simp [richardsInterfaceTrace]

@[simp, grind =]
theorem richardsInterfaceTrace_last {m : ℕ} (ψ₀ ψL : ℝ) (α : Fin m → ℝ → ℝ) (t : ℝ) :
    richardsInterfaceTrace ψ₀ ψL α (Fin.last (m + 1)) t = ψL := by
  simp [richardsInterfaceTrace]

@[simp, grind =]
theorem richardsInterfaceTrace_castSucc_succ {m : ℕ} (ψ₀ ψL : ℝ) (α : Fin m → ℝ → ℝ)
    (i : Fin m) (t : ℝ) :
    richardsInterfaceTrace ψ₀ ψL α i.castSucc.succ t = α i t := by
  dsimp only [richardsInterfaceTrace]
  split_ifs with h0 h1
  · simp at h0
  · simp at h1; omega
  · congr 1

theorem richardsInterfaceTrace_succ_castSucc {m : ℕ} (ψ₀ ψL : ℝ) (α : Fin m → ℝ → ℝ)
    (i : Fin m) (t : ℝ) :
    richardsInterfaceTrace ψ₀ ψL α i.succ.castSucc t = α i t := by
  have h : (i.succ.castSucc : Fin (m + 2)) = i.castSucc.succ := Fin.ext rfl
  rw [h, richardsInterfaceTrace_castSucc_succ]

/-- Subdomain Darcy–Buckingham flux using the within-domain spatial derivative on `s`:
`q_s(t, x) = K(x, \psi(t, x)) * (derivWithin (\psi t) s x + 1)`. On an open interior `Ioo xL xR`,
this coincides with `richardsFlux`, and on `[xL, xR]` (`xL < xR`) it evaluates the genuine
one-sided boundary derivative rather than an unguarded ambient `deriv`. -/
noncomputable def richardsFluxWithin (s : Set ℝ) (K : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ → ℝ)
    (t x : ℝ) : ℝ :=
  K x (ψ t x) * (derivWithin (ψ t) s x + 1)

theorem richardsFluxWithin_def (s : Set ℝ) (K : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ → ℝ) (t x : ℝ) :
    richardsFluxWithin s K ψ t x = K x (ψ t x) * (derivWithin (ψ t) s x + 1) := by
  rfl

/-- On any interval `(xL, xR)`, `richardsFluxWithin (Icc xL xR)` agrees identically with
`richardsFlux`. -/
theorem richardsFluxWithin_Icc_eq_of_mem_Ioo {xL xR : ℝ} (K : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ → ℝ)
    {t x : ℝ} (hx : x ∈ Ioo xL xR) :
    richardsFluxWithin (Icc xL xR) K ψ t x = richardsFlux K ψ t x := by
  rw [richardsFluxWithin_def, richardsFlux_def, derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]

/-- Section 4.2 domain-decomposition interface matching condition across `K = m + 1`
non-overlapping 1D subdomains `(nodes s.castSucc, nodes s.succ)` (`StrictMono nodes`) with
interior interface pressure-head traces `α : Fin m → ℝ → ℝ` (`α_i(t)` at `nodes i.castSucc.succ`).
Each subdomain piece `ψSub s` solves `IsRichardsSolOn` with outer Dirichlet BCs `(ψ₀, ψL)` and
interior traces `α`, is differentiable within `[nodes s.castSucc, nodes s.succ]` at each
interior interface endpoint, and matches the one-sided Darcy–Buckingham flux
`richardsFluxWithin` across every interior interface `nodes i.castSucc.succ`. -/
def IsRichardsInterfaceMatched {m : ℕ} (I : Set ℝ) (nodes : Fin (m + 2) → ℝ)
    (K : ℝ → ℝ → ℝ) (ψ₀ ψL : ℝ) (ψInit : ℝ → ℝ)
    (α : Fin m → ℝ → ℝ) (ψSub : Fin (m + 1) → ℝ → ℝ → ℝ) : Prop :=
  StrictMono nodes ∧
  (∀ s : Fin (m + 1), IsRichardsSolOn I (nodes s.castSucc) (nodes s.succ) K
    (richardsInterfaceTrace ψ₀ ψL α s.castSucc)
    (richardsInterfaceTrace ψ₀ ψL α s.succ) ψInit (ψSub s)) ∧
  (∀ t ∈ I, ∀ i : Fin m,
    DifferentiableWithinAt ℝ (ψSub i.castSucc t)
      (Icc (nodes i.castSucc.castSucc) (nodes i.castSucc.succ)) (nodes i.castSucc.succ) ∧
    DifferentiableWithinAt ℝ (ψSub i.succ t)
      (Icc (nodes i.succ.castSucc) (nodes i.succ.succ)) (nodes i.succ.castSucc) ∧
    richardsFluxWithin (Icc (nodes i.castSucc.castSucc) (nodes i.castSucc.succ)) K
      (ψSub i.castSucc) t (nodes i.castSucc.succ) =
    richardsFluxWithin (Icc (nodes i.succ.castSucc) (nodes i.succ.succ)) K
      (ψSub i.succ) t (nodes i.succ.castSucc))

theorem isRichardsInterfaceMatched_def {m : ℕ} (I : Set ℝ) (nodes : Fin (m + 2) → ℝ)
    (K : ℝ → ℝ → ℝ) (ψ₀ ψL : ℝ) (ψInit : ℝ → ℝ)
    (α : Fin m → ℝ → ℝ) (ψSub : Fin (m + 1) → ℝ → ℝ → ℝ) :
    IsRichardsInterfaceMatched I nodes K ψ₀ ψL ψInit α ψSub ↔
      StrictMono nodes ∧
      (∀ s : Fin (m + 1), IsRichardsSolOn I (nodes s.castSucc) (nodes s.succ) K
        (richardsInterfaceTrace ψ₀ ψL α s.castSucc)
        (richardsInterfaceTrace ψ₀ ψL α s.succ) ψInit (ψSub s)) ∧
      (∀ t ∈ I, ∀ i : Fin m,
        DifferentiableWithinAt ℝ (ψSub i.castSucc t)
          (Icc (nodes i.castSucc.castSucc) (nodes i.castSucc.succ)) (nodes i.castSucc.succ) ∧
        DifferentiableWithinAt ℝ (ψSub i.succ t)
          (Icc (nodes i.succ.castSucc) (nodes i.succ.succ)) (nodes i.succ.castSucc) ∧
        richardsFluxWithin (Icc (nodes i.castSucc.castSucc) (nodes i.castSucc.succ)) K
          (ψSub i.castSucc) t (nodes i.castSucc.succ) =
        richardsFluxWithin (Icc (nodes i.succ.castSucc) (nodes i.succ.succ)) K
          (ψSub i.succ) t (nodes i.succ.castSucc)) :=
  Iff.rfl

@[simp, grind =]
theorem isRichardsInterfaceMatched_iff {m : ℕ} (I : Set ℝ) (nodes : Fin (m + 2) → ℝ)
    (K : ℝ → ℝ → ℝ) (ψ₀ ψL : ℝ) (ψInit : ℝ → ℝ)
    (α : Fin m → ℝ → ℝ) (ψSub : Fin (m + 1) → ℝ → ℝ → ℝ) :
    IsRichardsInterfaceMatched I nodes K ψ₀ ψL ψInit α ψSub ↔
      StrictMono nodes ∧
      (∀ s : Fin (m + 1), IsRichardsSolOn I (nodes s.castSucc) (nodes s.succ) K
        (richardsInterfaceTrace ψ₀ ψL α s.castSucc)
        (richardsInterfaceTrace ψ₀ ψL α s.succ) ψInit (ψSub s)) ∧
      (∀ t ∈ I, ∀ i : Fin m,
        DifferentiableWithinAt ℝ (ψSub i.castSucc t)
          (Icc (nodes i.castSucc.castSucc) (nodes i.castSucc.succ)) (nodes i.castSucc.succ) ∧
        DifferentiableWithinAt ℝ (ψSub i.succ t)
          (Icc (nodes i.succ.castSucc) (nodes i.succ.succ)) (nodes i.succ.castSucc) ∧
        richardsFluxWithin (Icc (nodes i.castSucc.castSucc) (nodes i.castSucc.succ)) K
          (ψSub i.castSucc) t (nodes i.castSucc.succ) =
        richardsFluxWithin (Icc (nodes i.succ.castSucc) (nodes i.succ.succ)) K
          (ψSub i.succ) t (nodes i.succ.castSucc)) :=
  Iff.rfl

/-- Adjacent subdomain solutions in `IsRichardsInterfaceMatched` match the common interface
pressure head `ψ_i(t, x_i) = ψ_{i+1}(t, x_i) = α_i(t)`. -/
theorem IsRichardsInterfaceMatched.interface_val_eq {m : ℕ} {I : Set ℝ}
    {nodes : Fin (m + 2) → ℝ} {K : ℝ → ℝ → ℝ} {ψ₀ ψL : ℝ} {ψInit : ℝ → ℝ}
    {α : Fin m → ℝ → ℝ} {ψSub : Fin (m + 1) → ℝ → ℝ → ℝ}
    (hMatch : IsRichardsInterfaceMatched I nodes K ψ₀ ψL ψInit α ψSub)
    {t : ℝ} (ht : t ∈ I) (i : Fin m) :
    ψSub i.castSucc t (nodes i.castSucc.succ) = α i t ∧
    ψSub i.succ t (nodes i.succ.castSucc) = α i t :=
  ⟨((hMatch.2.1 i.castSucc).2.2.2.1 t ht).2.trans
      (richardsInterfaceTrace_castSucc_succ ψ₀ ψL α i t),
    ((hMatch.2.1 i.succ).2.2.2.1 t ht).1.trans
      (richardsInterfaceTrace_succ_castSucc ψ₀ ψL α i t)⟩

/-- Fixed-point characterization of Section 4.2's iterative domain-decomposition algorithm
(line 263): for a strictly increasing partition `nodes`, any candidate interior interface trace
`α : Fin m → ℝ → ℝ`, and subdomain solutions `ψSub` satisfying `IsRichardsSolOn` with the
induced boundary traces and one-sided endpoint differentiability on
`[nodes s.castSucc, nodes s.succ]`, `(α, ψSub)` is interface-matched if and only if the
one-sided Darcy–Buckingham interface flux residual vanishes at every interior node
`nodes i.castSucc.succ`. -/
theorem isRichardsInterfaceMatched_fixedPoint_iff {m : ℕ} (I : Set ℝ)
    (nodes : Fin (m + 2) → ℝ) (hMono : StrictMono nodes)
    (K : ℝ → ℝ → ℝ) (ψ₀ ψL : ℝ) (ψInit : ℝ → ℝ)
    (α : Fin m → ℝ → ℝ) (ψSub : Fin (m + 1) → ℝ → ℝ → ℝ)
    (hSub : ∀ s : Fin (m + 1),
      IsRichardsSolOn I (nodes s.castSucc) (nodes s.succ) K
        (richardsInterfaceTrace ψ₀ ψL α s.castSucc)
        (richardsInterfaceTrace ψ₀ ψL α s.succ) ψInit (ψSub s))
    (hEnd : ∀ t ∈ I, ∀ i : Fin m,
      DifferentiableWithinAt ℝ (ψSub i.castSucc t)
        (Icc (nodes i.castSucc.castSucc) (nodes i.castSucc.succ)) (nodes i.castSucc.succ) ∧
      DifferentiableWithinAt ℝ (ψSub i.succ t)
        (Icc (nodes i.succ.castSucc) (nodes i.succ.succ)) (nodes i.succ.castSucc)) :
    IsRichardsInterfaceMatched I nodes K ψ₀ ψL ψInit α ψSub ↔
    (∀ t ∈ I, ∀ i : Fin m,
      richardsFluxWithin (Icc (nodes i.castSucc.castSucc) (nodes i.castSucc.succ)) K
        (ψSub i.castSucc) t (nodes i.castSucc.succ) -
      richardsFluxWithin (Icc (nodes i.succ.castSucc) (nodes i.succ.succ)) K
        (ψSub i.succ) t (nodes i.succ.castSucc) = 0) := by
  rw [isRichardsInterfaceMatched_iff]
  constructor
  · intro ⟨_, _, hFlux⟩ t ht i
    exact sub_eq_zero.mpr (hFlux t ht i).2.2
  · intro hRes
    refine ⟨hMono, hSub, fun t ht i ↦
      ⟨(hEnd t ht i).1, (hEnd t ht i).2, sub_eq_zero.mp (hRes t ht i)⟩⟩

/-- A global Richards solution `IsRichardsSol` on `(0, L)` restricts across any strictly
increasing partition `nodes : Fin (m + 2) → ℝ` (`nodes 0 = 0`, `nodes (m + 1) = L`) to a matched
collection of subdomain `IsRichardsSolOn` pieces with interface trace `α i t = ψ t (nodes (i+1))`.
-/
theorem IsRichardsSol.toIsRichardsInterfaceMatched {m : ℕ} {I : Set ℝ} {L : ℝ}
    {K : ℝ → ℝ → ℝ} {ψ₀ ψL : ℝ} {ψInit : ℝ → ℝ} {ψ : ℝ → ℝ → ℝ}
    (hSol : IsRichardsSol I L K ψ₀ ψL ψInit ψ)
    {nodes : Fin (m + 2) → ℝ} (hMono : StrictMono nodes)
    (hLeft : nodes 0 = 0) (hRight : nodes (Fin.last (m + 1)) = L) :
    IsRichardsInterfaceMatched I nodes K ψ₀ ψL ψInit
      (fun i t ↦ ψ t (nodes i.castSucc.succ)) (fun _ ↦ ψ) := by
  rw [isRichardsSol_iff] at hSol
  refine ⟨hMono, fun s ↦ ?_, fun t ht i ↦ ?_⟩
  · have hSubIcc : Icc (nodes s.castSucc) (nodes s.succ) ⊆ Icc 0 L := fun x hx ↦
      ⟨hLeft ▸ (hMono.monotone (Fin.zero_le _)).trans hx.1,
        hx.2.trans ((hMono.monotone (Fin.le_last _)).trans hRight.le)⟩
    have hSubIoo : Ioo (nodes s.castSucc) (nodes s.succ) ⊆ Ioo 0 L := fun x hx ↦
      ⟨lt_of_le_of_lt (hLeft ▸ hMono.monotone (Fin.zero_le _)) hx.1,
        lt_of_lt_of_le hx.2 ((hMono.monotone (Fin.le_last _)).trans hRight.le)⟩
    refine ⟨fun t ht ↦ (hSol.1 t ht).mono hSubIcc, fun x hx ↦ hSol.2.1 x (hSubIoo hx),
      fun t ht x hx ↦ hSol.2.2.1 t ht x (hSubIoo hx), fun t ht ↦ ⟨?_, ?_⟩,
      fun x hx ↦ hSol.2.2.2.2 x (hSubIoo hx)⟩
    · by_cases hs0 : s.castSucc.val = 0
      · have hk : s.castSucc = 0 := Fin.ext hs0
        rw [hk, richardsInterfaceTrace_zero, hLeft]
        exact (hSol.2.2.2.1 t ht).1
      · simp only [Fin.val_castSucc] at hs0
        have hsLt : s.val < m + 1 := s.isLt
        let i : Fin m := ⟨s.val - 1, by omega⟩
        have hk : s.castSucc = i.castSucc.succ := Fin.ext (by simp [i]; omega)
        rw [hk, richardsInterfaceTrace_castSucc_succ]
    · by_cases hsLast : s.succ.val = m + 1
      · have hk : s.succ = Fin.last (m + 1) := Fin.ext hsLast
        rw [hk, richardsInterfaceTrace_last, hRight]
        exact (hSol.2.2.2.1 t ht).2
      · simp only [Fin.val_succ] at hsLast
        have hsLt : s.val < m + 1 := s.isLt
        let i : Fin m := ⟨s.val, by omega⟩
        have hk : s.succ = i.castSucc.succ := Fin.ext (by simp [i])
        rw [hk, richardsInterfaceTrace_castSucc_succ]
  · have hiIoo : nodes i.castSucc.succ ∈ Ioo 0 L :=
      ⟨hLeft ▸ hMono (by simp [Fin.lt_def]),
        hRight ▸ hMono (by simp [Fin.lt_def, Fin.last])⟩
    have hDiff : DifferentiableAt ℝ (ψ t) (nodes i.castSucc.succ) :=
      (hSol.2.2.1 t ht (nodes i.castSucc.succ) hiIoo).2.1
    have hin : (i.castSucc.succ : Fin (m + 2)) = i.succ.castSucc := Fin.ext rfl
    have hUDL : UniqueDiffWithinAt ℝ
        (Icc (nodes i.castSucc.castSucc) (nodes i.castSucc.succ)) (nodes i.castSucc.succ) :=
      uniqueDiffOn_Icc (hMono i.castSucc.castSucc_lt_succ) _
        ⟨(hMono i.castSucc.castSucc_lt_succ).le, le_rfl⟩
    have hUDR : UniqueDiffWithinAt ℝ
        (Icc (nodes i.succ.castSucc) (nodes i.succ.succ)) (nodes i.succ.castSucc) :=
      uniqueDiffOn_Icc (hMono i.succ.castSucc_lt_succ) _
        ⟨le_rfl, (hMono i.succ.castSucc_lt_succ).le⟩
    have hDiffR : DifferentiableAt ℝ (ψ t) (nodes i.succ.castSucc) := hin ▸ hDiff
    refine ⟨hDiff.differentiableWithinAt, hDiffR.differentiableWithinAt, ?_⟩
    rw [richardsFluxWithin_def, richardsFluxWithin_def, hDiff.derivWithin hUDL,
      hDiffR.derivWithin hUDR, hin]

/-- Glue subdomain fields `ψSub : Fin (m + 1) → ℝ → ℝ → ℝ` along `nodes : Fin (m + 2) → ℝ` by
evaluating the first subdomain index `s` with `x ≤ nodes s.succ` (defaulting to `Fin.last m` for
`x > nodes (m + 1)`). -/
noncomputable def glueRichardsSubdomains {m : ℕ} (nodes : Fin (m + 2) → ℝ)
    (ψSub : Fin (m + 1) → ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := by
  classical
  exact if h : ∃ s : Fin (m + 1), x ≤ nodes s.succ then
    ψSub (Fin.find (fun s : Fin (m + 1) ↦ x ≤ nodes s.succ) h) t x
  else ψSub (Fin.last m) t x

theorem glueRichardsSubdomains_def {m : ℕ} (nodes : Fin (m + 2) → ℝ)
    (ψSub : Fin (m + 1) → ℝ → ℝ → ℝ) (t x : ℝ) :
    glueRichardsSubdomains nodes ψSub t x =
      (by
        classical
        exact if h : ∃ s : Fin (m + 1), x ≤ nodes s.succ then
          ψSub (Fin.find (fun s : Fin (m + 1) ↦ x ≤ nodes s.succ) h) t x
        else ψSub (Fin.last m) t x) := by
  rfl

/-- On each closed subdomain `[nodes s.castSucc, nodes s.succ]`, a matched piecewise solution
agrees identically with `glueRichardsSubdomains` for every `t ∈ I`. -/
theorem glueRichardsSubdomains_eq_of_mem_Icc {m : ℕ} {I : Set ℝ} {nodes : Fin (m + 2) → ℝ}
    {K : ℝ → ℝ → ℝ} {ψ₀ ψL : ℝ} {ψInit : ℝ → ℝ} {α : Fin m → ℝ → ℝ}
    {ψSub : Fin (m + 1) → ℝ → ℝ → ℝ} (hMono : StrictMono nodes)
    (hMatch : IsRichardsInterfaceMatched I nodes K ψ₀ ψL ψInit α ψSub)
    {t : ℝ} (ht : t ∈ I) {s : Fin (m + 1)} {x : ℝ}
    (hx : x ∈ Icc (nodes s.castSucc) (nodes s.succ)) :
    glueRichardsSubdomains nodes ψSub t x = ψSub s t x := by
  classical
  have hex : ∃ r : Fin (m + 1), x ≤ nodes r.succ := ⟨s, hx.2⟩
  rw [glueRichardsSubdomains_def]
  split_ifs
  set r : Fin (m + 1) := Fin.find (fun r : Fin (m + 1) ↦ x ≤ nodes r.succ) hex
  have hr_spec : x ≤ nodes r.succ := Fin.find_spec hex
  have hr_le : r ≤ s := by_contra fun hlt ↦ Fin.find_min hex (not_le.mp hlt) hx.2
  rcases eq_or_lt_of_le hr_le with rfl | hrs
  · rfl
  · have hrs_val : r.val + 1 ≤ s.val := hrs
    have hnode_le : nodes r.succ ≤ nodes s.castSucc :=
      hMono.monotone (show (r.succ : Fin (m + 2)) ≤ s.castSucc from hrs_val)
    have hx_eq_r : x = nodes r.succ := le_antisymm hr_spec (hnode_le.trans hx.1)
    have hnode_eq : nodes r.succ = nodes s.castSucc := le_antisymm hnode_le (hx_eq_r ▸ hx.1)
    have hfin_eq : (r.succ : Fin (m + 2)) = s.castSucc := hMono.injective hnode_eq
    have hs_val : s.val = r.val + 1 := by simpa using congrArg Fin.val hfin_eq.symm
    let i : Fin m := ⟨r.val, by omega⟩
    have hi_cast : i.castSucc = r := Fin.ext rfl
    have hi_succ : i.succ = s := Fin.ext (by simp [i, hs_val])
    have hx_i : x = nodes i.castSucc.succ := by rw [hx_eq_r, hi_cast]
    have hval := hMatch.interface_val_eq ht i
    have hx_i' : x = nodes i.succ.castSucc := by
      rw [hx_i, show (i.castSucc.succ : Fin (m + 2)) = i.succ.castSucc from Fin.ext rfl]
    rw [← hi_cast, ← hi_succ, hx_i, hval.1, ← hx_i, hx_i', hval.2]

/-- On every open subdomain interior `Ioo (nodes s.castSucc) (nodes s.succ)`,
`glueRichardsSubdomains` equals `ψSub s` for all `t : ℝ` (regardless of `t ∈ I`). -/
theorem glueRichardsSubdomains_eq_of_mem_Ioo {m : ℕ} {nodes : Fin (m + 2) → ℝ}
    (ψSub : Fin (m + 1) → ℝ → ℝ → ℝ) (hMono : StrictMono nodes)
    {s : Fin (m + 1)} {t x : ℝ} (hx : x ∈ Ioo (nodes s.castSucc) (nodes s.succ)) :
    glueRichardsSubdomains nodes ψSub t x = ψSub s t x := by
  classical
  have hex : ∃ r : Fin (m + 1), x ≤ nodes r.succ := ⟨s, hx.2.le⟩
  rw [glueRichardsSubdomains_def]
  split_ifs
  set r : Fin (m + 1) := Fin.find (fun r : Fin (m + 1) ↦ x ≤ nodes r.succ) hex
  have hr_spec : x ≤ nodes r.succ := Fin.find_spec hex
  have hr_le : r ≤ s := by_contra fun hlt ↦ Fin.find_min hex (not_le.mp hlt) hx.2.le
  rcases eq_or_lt_of_le hr_le with rfl | hrs
  · rfl
  · exfalso
    have hrs_val : r.val + 1 ≤ s.val := hrs
    have hnode_le : nodes r.succ ≤ nodes s.castSucc :=
      hMono.monotone (show (r.succ : Fin (m + 2)) ≤ s.castSucc from hrs_val)
    linarith [hx.1, hr_spec, hnode_le]

/-- Converse gluing continuity: any interface-matched collection of subdomain solutions glues to a
globally continuous field on `[0, L]` for every `t ∈ I`. -/
theorem IsRichardsInterfaceMatched.glue_continuousOn {m : ℕ} {I : Set ℝ} {L : ℝ}
    {nodes : Fin (m + 2) → ℝ} {K : ℝ → ℝ → ℝ} {ψ₀ ψL : ℝ} {ψInit : ℝ → ℝ}
    {α : Fin m → ℝ → ℝ} {ψSub : Fin (m + 1) → ℝ → ℝ → ℝ}
    (hMono : StrictMono nodes) (hLeft : nodes 0 = 0) (hRight : nodes (Fin.last (m + 1)) = L)
    (hMatch : IsRichardsInterfaceMatched I nodes K ψ₀ ψL ψInit α ψSub)
    {t : ℝ} (ht : t ∈ I) :
    ContinuousOn (glueRichardsSubdomains nodes ψSub t) (Icc 0 L) := by
  have hprefix : ∀ k : ℕ, (hk : k ≤ m + 1) →
      ContinuousOn (glueRichardsSubdomains nodes ψSub t) (Icc (nodes 0) (nodes ⟨k, by omega⟩)) := by
    intro k hk
    induction k with
    | zero =>
      simp
    | succ k ih =>
      have hk' : k ≤ m + 1 := Nat.le_of_succ_le hk
      let s : Fin (m + 1) := ⟨k, by omega⟩
      have hsub : ContinuousOn (glueRichardsSubdomains nodes ψSub t)
          (Icc (nodes s.castSucc) (nodes s.succ)) :=
        ((hMatch.2.1 s).1 t ht).congr
          (fun x hx ↦ glueRichardsSubdomains_eq_of_mem_Icc hMono hMatch ht hx)
      have hleft_le : nodes 0 ≤ nodes s.castSucc := hMono.monotone (Fin.zero_le _)
      have hright_le : nodes s.castSucc ≤ nodes s.succ := hMono.monotone s.castSucc_le_succ
      have hunion : Icc (nodes 0) (nodes s.castSucc) ∪ Icc (nodes s.castSucc) (nodes s.succ) =
          Icc (nodes 0) (nodes s.succ) :=
        Icc_union_Icc_eq_Icc hleft_le hright_le
      have hcast : (⟨k, by omega⟩ : Fin (m + 2)) = s.castSucc := Fin.ext rfl
      have hsucc : (⟨k + 1, by omega⟩ : Fin (m + 2)) = s.succ := Fin.ext rfl
      rw [hsucc, ← hunion]
      exact (hcast ▸ ih hk').union_of_isClosed hsub isClosed_Icc isClosed_Icc
  have hfin : (⟨m + 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) := rfl
  have hres := hprefix (m + 1) le_rfl
  rwa [hLeft, hfin, hRight] at hres

/-- Converse boundary and interior consistency: any interface-matched collection of subdomain
solutions glues to a globally continuous field on `[0, L]` satisfying the outer Dirichlet BCs
`(ψ₀, ψL)`, matching the interface values `α i t` and one-sided Darcy–Buckingham fluxes across every
interior interface `nodes i.castSucc.succ`, and solving the Richards PDE, temporal continuity at
`t = 0`, and initial data on every subdomain interior `(nodes s.castSucc, nodes s.succ)`. -/
theorem IsRichardsInterfaceMatched.glue_global_properties {m : ℕ} {I : Set ℝ} {L : ℝ}
    {nodes : Fin (m + 2) → ℝ} {K : ℝ → ℝ → ℝ} {ψ₀ ψL : ℝ} {ψInit : ℝ → ℝ}
    {α : Fin m → ℝ → ℝ} {ψSub : Fin (m + 1) → ℝ → ℝ → ℝ}
    (hMono : StrictMono nodes) (hLeft : nodes 0 = 0) (hRight : nodes (Fin.last (m + 1)) = L)
    (hMatch : IsRichardsInterfaceMatched I nodes K ψ₀ ψL ψInit α ψSub) :
    (∀ t ∈ I, ContinuousOn (glueRichardsSubdomains nodes ψSub t) (Icc 0 L)) ∧
    (∀ t ∈ I,
      glueRichardsSubdomains nodes ψSub t 0 = ψ₀ ∧
      glueRichardsSubdomains nodes ψSub t L = ψL) ∧
    (∀ t ∈ I, ∀ i : Fin m,
      glueRichardsSubdomains nodes ψSub t (nodes i.castSucc.succ) = α i t ∧
      richardsFluxWithin (Icc (nodes i.castSucc.castSucc) (nodes i.castSucc.succ)) K
        (ψSub i.castSucc) t (nodes i.castSucc.succ) =
      richardsFluxWithin (Icc (nodes i.succ.castSucc) (nodes i.succ.succ)) K
        (ψSub i.succ) t (nodes i.succ.castSucc)) ∧
    (∀ s : Fin (m + 1), IsRichardsSolOn I (nodes s.castSucc) (nodes s.succ) K
      (richardsInterfaceTrace ψ₀ ψL α s.castSucc)
      (richardsInterfaceTrace ψ₀ ψL α s.succ) ψInit
      (glueRichardsSubdomains nodes ψSub)) := by
  refine ⟨fun t ht ↦ hMatch.glue_continuousOn hMono hLeft hRight ht, fun t ht ↦ ⟨?_, ?_⟩,
    fun t ht i ↦ ⟨?_, (hMatch.2.2 t ht i).2.2⟩, fun s ↦ ?_⟩
  · have hmem0 : (0 : ℝ) ∈ Icc (nodes (0 : Fin (m + 1)).castSucc) (nodes (0 : Fin (m + 1)).succ) :=
      ⟨by simp [hLeft], by simpa [hLeft] using hMono.monotone (Fin.zero_le _)⟩
    rw [glueRichardsSubdomains_eq_of_mem_Icc hMono hMatch ht hmem0]
    have hbc := ((hMatch.2.1 0).2.2.2.1 t ht).1
    simpa [hLeft] using hbc
  · have hmemL : L ∈ Icc (nodes (Fin.last m).castSucc) (nodes (Fin.last m).succ) := by
      have hle : nodes (Fin.last m).castSucc ≤ nodes (Fin.last (m + 1)) :=
        hMono.monotone (Fin.le_last _)
      have hsucc : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext (by simp)
      exact ⟨hRight ▸ hle, by simp [hsucc, hRight]⟩
    rw [glueRichardsSubdomains_eq_of_mem_Icc hMono hMatch ht hmemL]
    have hbc := ((hMatch.2.1 (Fin.last m)).2.2.2.1 t ht).2
    have hsucc : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext (by simp)
    simpa [hsucc, hRight] using hbc
  · have hmemi : nodes i.castSucc.succ ∈
        Icc (nodes i.castSucc.castSucc) (nodes i.castSucc.succ) :=
      ⟨hMono.monotone i.castSucc.castSucc_le_succ, le_rfl⟩
    rw [glueRichardsSubdomains_eq_of_mem_Icc hMono hMatch ht hmemi]
    exact (hMatch.interface_val_eq ht i).1
  · have hs := hMatch.2.1 s
    have hEqIoo : ∀ τ, EqOn (glueRichardsSubdomains nodes ψSub τ) (ψSub s τ)
        (Ioo (nodes s.castSucc) (nodes s.succ)) := fun τ x hx ↦
      glueRichardsSubdomains_eq_of_mem_Ioo ψSub hMono hx
    refine ⟨fun t ht ↦ (hs.1 t ht).congr (fun x hx ↦
        glueRichardsSubdomains_eq_of_mem_Icc hMono hMatch ht hx),
      fun x hx ↦ ?_, fun t ht x hx ↦ ?_, fun t ht ↦ ⟨?_, ?_⟩, fun x hx ↦ ?_⟩
    · refine (hs.2.1 x hx).congr_of_eventuallyEq ?_ (hEqIoo 0 hx)
      exact Filter.Eventually.of_forall fun τ ↦ hEqIoo τ hx
    · rcases hs.2.2.1 t ht x hx with ⟨hdt, hdx, hfq, hpde⟩
      have hnhds : Ioo (nodes s.castSucc) (nodes s.succ) ∈ 𝓝 x := isOpen_Ioo.mem_nhds hx
      have hEvSpatial : glueRichardsSubdomains nodes ψSub t =ᶠ[𝓝 x] ψSub s t :=
        Filter.eventually_of_mem hnhds fun y hy ↦ hEqIoo t hy
      have hEvTime : (fun τ ↦ glueRichardsSubdomains nodes ψSub τ x) =
          fun τ ↦ ψSub s τ x := funext fun τ ↦ hEqIoo τ hx
      have hEvFlux : (fun y ↦ richardsFlux K (glueRichardsSubdomains nodes ψSub) t y) =ᶠ[𝓝 x]
          fun y ↦ richardsFlux K (ψSub s) t y := by
        filter_upwards [isOpen_Ioo.eventually_mem hx] with y hy
        have hloc : glueRichardsSubdomains nodes ψSub t =ᶠ[𝓝 y] ψSub s t :=
          Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hy) fun z hz ↦ hEqIoo t hz
        simp only [richardsFlux_def, hEqIoo t hy, hloc.deriv_eq]
      refine ⟨hEvTime ▸ hdt, hEvSpatial.differentiableAt_iff.mpr hdx,
        hEvFlux.differentiableAt_iff.mpr hfq, ?_⟩
      rw [hEvTime, hEvFlux.deriv_eq]
      exact hpde
    · have hmemL : nodes s.castSucc ∈ Icc (nodes s.castSucc) (nodes s.succ) :=
        ⟨le_rfl, hMono.monotone s.castSucc_le_succ⟩
      rw [glueRichardsSubdomains_eq_of_mem_Icc hMono hMatch ht hmemL]
      exact (hs.2.2.2.1 t ht).1
    · have hmemR : nodes s.succ ∈ Icc (nodes s.castSucc) (nodes s.succ) :=
        ⟨hMono.monotone s.castSucc_le_succ, le_rfl⟩
      rw [glueRichardsSubdomains_eq_of_mem_Icc hMono hMatch ht hmemR]
      exact (hs.2.2.2.1 t ht).2
    · rw [hEqIoo 0 hx, hs.2.2.2.2 x hx]

end RichardsDD

/-! ### Section 5.2 Richards benchmark parameters and log-normal Gaussian field -/

section RichardsBenchmark

/-- Spatial domain length `L = 10` in Section 5.2 (line 403). -/
def richardsBenchmarkL : ℝ := 10

theorem richardsBenchmarkL_def : richardsBenchmarkL = 10 := by
  rfl

/-- Left Dirichlet boundary condition `\psi_0 = 0` in Section 5.2 (line 403). -/
def richardsBenchmarkLeftBC : ℝ := 0

theorem richardsBenchmarkLeftBC_def : richardsBenchmarkLeftBC = 0 := by
  rfl

/-- Right Dirichlet boundary condition `\psi_L = -0.35` in Section 5.2 (line 403). -/
noncomputable def richardsBenchmarkRightBC : ℝ := -0.35

theorem richardsBenchmarkRightBC_def : richardsBenchmarkRightBC = -0.35 := by
  rfl

/-- Mean `\mu_k = 5.0` of the log-conductivity Gaussian field `g_s` in Section 5.2 (line 403). -/
def richardsBenchmarkMeanK : ℝ := 5

theorem richardsBenchmarkMeanK_def : richardsBenchmarkMeanK = 5 := by
  rfl

/-- Standard deviation `\sigma_k = 0.5` of the log-conductivity Gaussian field `g_s` in Section
5.2 (line 403). -/
noncomputable def richardsBenchmarkStdK : ℝ := 0.5

theorem richardsBenchmarkStdK_def : richardsBenchmarkStdK = 0.5 := by
  rfl

/-- Linear initial pressure head profile for the Section 5.2 Richards test problem
(line 403): `\psi(0, x) = ((\psi_L - \psi_0) / L) * x` with `L = 10`, `\psi_0 = 0`,
`\psi_L = -0.35`. -/
noncomputable def richardsBenchmarkInit (x : ℝ) : ℝ :=
  ((-0.35 - 0) / richardsBenchmarkL) * x

theorem richardsBenchmarkInit_def (x : ℝ) :
    richardsBenchmarkInit x = ((-0.35 - 0) / richardsBenchmarkL) * x := by
  rfl

/-- Left boundary value `\psi(0, 0) = 0 = \psi_0` of `richardsBenchmarkInit`. -/
@[simp]
theorem richardsBenchmarkInit_zero : richardsBenchmarkInit 0 = richardsBenchmarkLeftBC := by
  simp [richardsBenchmarkInit, richardsBenchmarkLeftBC]

/-- Right boundary value `\psi(0, 10) = -0.35 = \psi_L` of `richardsBenchmarkInit`. -/
theorem richardsBenchmarkInit_ten :
    richardsBenchmarkInit richardsBenchmarkL = richardsBenchmarkRightBC := by
  norm_num [richardsBenchmarkInit, richardsBenchmarkL, richardsBenchmarkRightBC]

/-- Exponential correlation kernel `C_k(x_1, x_2) = \sigma_k^2 \exp(-|x_1 - x_2| / \ell)`
used in Section 5.2 (line 403) with `\sigma_k = 0.5` and correlation length `\ell = L / 4 = 2.5`.
-/
noncomputable def richardsBenchmarkExpCorr (σk corrLen x₁ x₂ : ℝ) : ℝ :=
  σk ^ 2 * Real.exp (-|x₁ - x₂| / corrLen)

theorem richardsBenchmarkExpCorr_def (σk corrLen x₁ x₂ : ℝ) :
    richardsBenchmarkExpCorr σk corrLen x₁ x₂ =
      σk ^ 2 * Real.exp (-|x₁ - x₂| / corrLen) := by
  rfl

/-- Symmetry of the exponential correlation kernel. -/
theorem richardsBenchmarkExpCorr_symm (σk corrLen x₁ x₂ : ℝ) :
    richardsBenchmarkExpCorr σk corrLen x₁ x₂ =
      richardsBenchmarkExpCorr σk corrLen x₂ x₁ := by
  simp [richardsBenchmarkExpCorr, abs_sub_comm]

/-- Diagonal evaluation `C_k(x, x) = \sigma_k^2` of the exponential correlation kernel. -/
@[simp]
theorem richardsBenchmarkExpCorr_diag (σk corrLen x : ℝ) :
    richardsBenchmarkExpCorr σk corrLen x x = σk ^ 2 := by
  simp [richardsBenchmarkExpCorr]

/-- Positive semidefiniteness (`IsCovarianceKernel`) of the exponential correlation kernel
`C_k(x_1, x_2) = \sigma_k^2 \exp(-|x_1 - x_2| / \ell)` for every `\ell > 0`. -/
theorem isCovarianceKernel_richardsBenchmarkExpCorr (σk : ℝ) {corrLen : ℝ}
    (hcorr : 0 < corrLen) :
    IsCovarianceKernel (richardsBenchmarkExpCorr σk corrLen) := by
  have h1 : IsCovarianceKernel (fun x₁ x₂ : ℝ ↦ Real.exp (-corrLen⁻¹ * |x₁ - x₂|)) :=
    isCovarianceKernel_exp_neg_mul_abs_sub (inv_nonneg.mpr hcorr.le)
  have h2 : (fun x₁ x₂ : ℝ ↦ σk ^ 2 * Real.exp (-corrLen⁻¹ * |x₁ - x₂|)) =
      richardsBenchmarkExpCorr σk corrLen := by
    ext x₁ x₂
    simp only [richardsBenchmarkExpCorr, neg_mul, div_eq_mul_inv, mul_comm |x₁ - x₂|]
  rw [← h2]
  exact h1.smul (sq_nonneg σk)

/-- Exact Section 5.2 benchmark parameter relations (lines 403–404): coefficient of variation
`richardsBenchmarkStdK / richardsBenchmarkMeanK = 0.1`, correlation length
`richardsBenchmarkL / 4 = 2.5`, and diagonal covariance `0.25`. -/
theorem richardsBenchmark_params :
    richardsBenchmarkStdK / richardsBenchmarkMeanK = 0.1 ∧
    richardsBenchmarkL / 4 = 2.5 ∧
    richardsBenchmarkExpCorr richardsBenchmarkStdK (richardsBenchmarkL / 4) 0 0 = 0.25 := by
  norm_num [richardsBenchmarkStdK, richardsBenchmarkMeanK, richardsBenchmarkL,
    richardsBenchmarkExpCorr]

/-- Exact expectation and variance of the Section 5.2 log-normal saturated hydraulic conductivity
`K_s(x, \omega) = \exp(g_s(x, \omega))` (`lognormalField gs x`) when `g_s(x, \cdot)` is Gaussian
with mean `\mu_k = 5.0` (`richardsBenchmarkMeanK`) and variance `\sigma_k^2 = 0.25`
(`richardsBenchmarkStdK ^ 2`): `\mathbb{E}[K_s(x)] = \exp(5 + 0.25 / 2)` and
`\mathrm{Var}[K_s(x)] = (\exp(0.25) - 1) \exp(10 + 0.25)` (lines 402–406). -/
theorem richards_benchmark_lognormal_moments {Ω X : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {gs : X → Ω → ℝ} {x : X}
    (hgs : HasLaw (fun ω ↦ gs x ω)
      (gaussianReal richardsBenchmarkMeanK ⟨richardsBenchmarkStdK ^ 2, sq_nonneg _⟩) P) :
    (∫ ω, lognormalField gs x ω ∂P = Real.exp (5 + 0.25 / 2)) ∧
    (Var[lognormalField gs x; P] = (Real.exp 0.25 - 1) * Real.exp (10 + 0.25)) := by
  have hint : ∫ ω, lognormalField gs x ω ∂P =
      Real.exp (richardsBenchmarkMeanK + richardsBenchmarkStdK ^ 2 / 2) :=
    integral_lognormalField hgs
  have hvar : Var[lognormalField gs x; P] =
      (Real.exp (richardsBenchmarkStdK ^ 2) - 1) *
        Real.exp (2 * richardsBenchmarkMeanK + richardsBenchmarkStdK ^ 2) :=
    variance_lognormalField hgs
  exact ⟨by rw [hint]; norm_num [richardsBenchmarkMeanK, richardsBenchmarkStdK],
    by rw [hvar]; norm_num [richardsBenchmarkMeanK, richardsBenchmarkStdK]⟩

/-- Existence of the Section 5.2 Gaussian log-conductivity field `g_s` and log-normal saturated
hydraulic conductivity field `K_s(x, ω) = exp(g_s(x, ω))` (`lognormalField gs`) on a genuine
probability space `(Ω, P)`, realizing `gaussianProcessLaw` with mean `μ_k = 5.0`, exponential
covariance `C_k(x₁, x₂) = 0.25 * exp(-|x₁ - x₂| / 2.5)`, pointwise log-normal marginal law
`logNormalMeasure 5 0.25`, expectation `exp(5 + 0.25 / 2)`, and variance
`(exp 0.25 - 1) * exp(10 + 0.25)`. -/
theorem exists_richardsBenchmark_lognormal_process :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (gs : ℝ → Ω → ℝ),
      IsGaussianProcess gs P ∧
      (∀ x, ∫ ω, gs x ω ∂P = richardsBenchmarkMeanK) ∧
      (∀ x₁ x₂, cov[gs x₁, gs x₂; P] =
        richardsBenchmarkExpCorr richardsBenchmarkStdK (richardsBenchmarkL / 4) x₁ x₂) ∧
      (∀ x, HasLaw (lognormalField gs x)
        (TauCeti.Probability.logNormalMeasure 5 ⟨0.25, by norm_num⟩) P) ∧
      (∀ x,
        (∫ ω, lognormalField gs x ω ∂P = Real.exp (5 + 0.25 / 2)) ∧
        (Var[lognormalField gs x; P] = (Real.exp 0.25 - 1) * Real.exp (10 + 0.25))) := by
  have hcorr : 0 < richardsBenchmarkL / 4 := by norm_num [richardsBenchmarkL]
  let hCov := isCovarianceKernel_richardsBenchmarkExpCorr richardsBenchmarkStdK hcorr
  let P : Measure (ℝ → ℝ) :=
    gaussianProcessLaw (fun _ ↦ richardsBenchmarkMeanK)
      (richardsBenchmarkExpCorr richardsBenchmarkStdK (richardsBenchmarkL / 4)) hCov
  let gs : ℝ → (ℝ → ℝ) → ℝ := fun x ω ↦ ω x
  have hlaw : HasLaw (fun (ω : ℝ → ℝ) y ↦ gs y ω) P P :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hv : ∀ x,
      (richardsBenchmarkExpCorr richardsBenchmarkStdK (richardsBenchmarkL / 4) x x).toNNReal =
        ⟨0.25, by norm_num⟩ := fun x ↦ NNReal.eq <| by
    rw [richardsBenchmarkExpCorr_diag, Real.coe_toNNReal _ (sq_nonneg _)]
    change _ = (0.25 : ℝ)
    norm_num [richardsBenchmarkStdK]
  have hmean : richardsBenchmarkMeanK = 5 := rfl
  refine ⟨ℝ → ℝ, inferInstance, P, inferInstance, gs,
    isGaussianProcess_eval_gaussianProcessLaw _ _ hCov,
    fun x ↦ integral_eval_gaussianProcessLaw _ _ hCov x,
    fun x₁ x₂ ↦ covariance_eval_gaussianProcessLaw _ _ hCov x₁ x₂,
    fun x ↦ ?_, fun x ↦ ?_⟩
  · have hln := hasLaw_lognormalField_of_gaussianProcess hlaw x
    rwa [hmean, hv x] at hln
  · have hg := hasLaw_eval_gaussianProcessLaw (fun _ ↦ richardsBenchmarkMeanK)
      (richardsBenchmarkExpCorr richardsBenchmarkStdK (richardsBenchmarkL / 4)) hCov x
    have hv' : (richardsBenchmarkExpCorr richardsBenchmarkStdK
          (richardsBenchmarkL / 4) x x).toNNReal =
        ⟨richardsBenchmarkStdK ^ 2, sq_nonneg _⟩ := by
      ext
      simp only [richardsBenchmarkExpCorr_diag]
      exact Real.coe_toNNReal _ (sq_nonneg _)
    rw [hv'] at hg
    exact richards_benchmark_lognormal_moments hg

end RichardsBenchmark

end Papers.arxiv_2103_03316

