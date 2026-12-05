module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Nunes da Silva, Keti Tenenblat,
   "Soliton Solutions to the Curve Shortening Flow on the 2-dimensional hyperbolic plane",
   arXiv:2101.07916, https://arxiv.org/abs/2101.07916. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07916.MinkowskiFrame
import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Soliton ODE System `\eqref{s1}`, Invariant Sets `\eqref{c}`, and Trivial Solutions (Lemma `l1`)

This module defines the canonical causal vectors `e₁, e₂, e₃` (`\eqref{e}`), the invariant causal
sets `H, C, S` (`\eqref{c}`), the autonomous soliton ODE system `\eqref{s1}` (`solitonODE`), its
solutions (`IsSolitonODESol`) and maximal solutions (`IsMaximalSolitonODESol`), maximal existence,
uniqueness, finite-endpoint compact escape, spatial reflection and time-reversal symmetries,
equilibrium-limit lemmas, invariance of `H, C, S`, and the classification of trivial (constant-`τ`)
solutions in Lemma `l1` together with genuine-carrier counterexamples for its two compiled-source
discrepancies.

## Main declarations

- `Papers.«arxiv-2101.07916».canonVec1`, `Papers.«arxiv-2101.07916».canonVec2`,
  `Papers.«arxiv-2101.07916».canonVec3`, `Papers.«arxiv-2101.07916».canonVec`: canonical vectors
  `e₁ = (-1, 0, 0)`, `e₂ = (-1, 1, 0)`, `e₃ = (0, 0, 1)` (`\eqref{e}`).
- `Papers.«arxiv-2101.07916».invariantH`, `Papers.«arxiv-2101.07916».invariantC`,
  `Papers.«arxiv-2101.07916».invariantS`: invariant causal manifolds `\eqref{c}`.
- `Papers.«arxiv-2101.07916».solitonODE`, `Papers.«arxiv-2101.07916».IsSolitonODESol`,
  `Papers.«arxiv-2101.07916».IsMaximalSolitonODESol`,
  `Papers.«arxiv-2101.07916».exists_isMaximalSolitonODESol`: autonomous system `\eqref{s1}` and
  maximal open-interval existence/uniqueness/escape.
- `Papers.«arxiv-2101.07916».solitonReflect`, `Papers.«arxiv-2101.07916».solitonTimeRev`:
  spatial reflection and time-reversal symmetries of `\eqref{s1}`.
- `Papers.«arxiv-2101.07916».IsTrivialSolitonODESol`,
  `Papers.«arxiv-2101.07916».lemma_l1_trivial_iff`: trivial solution predicate and Lemma `l1`
  classification of constant-`τ` maximal solutions.

## Source correspondence

- `soliton_v2.tex` (`arXiv:2101.07916`), Section 3 (`\eqref{e}` at
  L254-L256, `\eqref{eq3}`/`\eqref{eq4}` at L264-L282, `\eqref{s1}`/`\eqref{c}` at L382-L398,
  Lemma `\ref{l1}` and trivial solutions at L403-L425).

## Formalization notes

- Lemma `\ref{l1}` (`soliton_v2.tex`, L405-L408): (a) the literal converse `"τ(s) = b iff
  b ∈ {-1, 0, 1}, I = ℝ and ψ(s) ∈ S"` omits the linear explicit formulas from items i)-ii) (not
  every solution on `ℝ` in `S` has constant `τ`, and `(0, 0, 1)` does not have `τ = 1`); (b) item
  ii) (`L408`) prints `(-s ± α(0))` instead of `(-s ∓ α(0))` (`ψ(s) = (b s + α(0), b, -s - b α(0))`
  for `b = ±1`, `a = 1`). Repaired in `lemma_l1_trivial_iff` with counterexamples in
  `erratum_lemma_l1_converse_counterexample` and `erratum_lemma_l1_sign_counterexample`; see
  `README.md#formalization-notes`.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace Papers.arxiv_2101_07916

public noncomputable section

/-! ### Canonical Causal Vectors `\eqref{e}` and Invariant Manifolds `\eqref{c}` -/

/-- Canonical timelike vector `e₁ = (-1, 0, 0)` from `\eqref{e}`. -/
def canonVec1 : Minkowski3 := mkMinkowski3 (-1) 0 0

lemma canonVec1_def : canonVec1 = mkMinkowski3 (-1) 0 0 := by rfl

@[simp] theorem canonVec1_fst : canonVec1.1 = -1 := by rfl
@[simp] theorem canonVec1_snd_zero : canonVec1.2 0 = 0 := by rfl
@[simp] theorem canonVec1_snd_one : canonVec1.2 1 = 0 := by rfl

/-- Canonical lightlike vector `e₂ = (-1, 1, 0)` from `\eqref{e}`. -/
def canonVec2 : Minkowski3 := mkMinkowski3 (-1) 1 0

lemma canonVec2_def : canonVec2 = mkMinkowski3 (-1) 1 0 := by rfl

@[simp] theorem canonVec2_fst : canonVec2.1 = -1 := by rfl
@[simp] theorem canonVec2_snd_zero : canonVec2.2 0 = 1 := by rfl
@[simp] theorem canonVec2_snd_one : canonVec2.2 1 = 0 := by rfl

/-- Canonical spacelike vector `e₃ = (0, 0, 1)` from `\eqref{e}`. -/
def canonVec3 : Minkowski3 := mkMinkowski3 0 0 1

lemma canonVec3_def : canonVec3 = mkMinkowski3 0 0 1 := by rfl

@[simp] theorem canonVec3_fst : canonVec3.1 = 0 := by rfl
@[simp] theorem canonVec3_snd_zero : canonVec3.2 0 = 0 := by rfl
@[simp] theorem canonVec3_snd_one : canonVec3.2 1 = 1 := by rfl

/-- Indexed canonical vectors `e₁, e₂, e₃` (`0 ↦ e₁`, `1 ↦ e₂`, `2 ↦ e₃`). -/
def canonVec : Fin 3 → Minkowski3 := ![canonVec1, canonVec2, canonVec3]

@[simp]
theorem canonVec_zero : canonVec 0 = canonVec1 := by rfl

@[simp]
theorem canonVec_one : canonVec 1 = canonVec2 := by rfl

@[simp]
theorem canonVec_two : canonVec 2 = canonVec3 := by rfl

theorem lorentzForm_canonVec1_self : TauCeti.lorentzForm canonVec1 canonVec1 = -1 := by
  rw [canonVec1, lorentzForm_mkMinkowski3]; norm_num

theorem lorentzForm_canonVec2_self : TauCeti.lorentzForm canonVec2 canonVec2 = 0 := by
  rw [canonVec2, lorentzForm_mkMinkowski3]; norm_num

theorem lorentzForm_canonVec3_self : TauCeti.lorentzForm canonVec3 canonVec3 = 1 := by
  rw [canonVec3, lorentzForm_mkMinkowski3]; norm_num

theorem lorentzForm_canonVec_self (i : Fin 3) :
    TauCeti.lorentzForm (canonVec i) (canonVec i) = ![(-1 : ℝ), 0, 1] i := by
  fin_cases i
  · exact lorentzForm_canonVec1_self
  · exact lorentzForm_canonVec2_self
  · exact lorentzForm_canonVec3_self

/-- Invariant hyperbolic sheet `H = {(α, τ, η) ∈ ℝ³ : -α² + τ² + η² = -1, α > 0}` (`\eqref{c}`). -/
def invariantH : Set (ℝ × ℝ × ℝ) :=
  {p | -p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = -1 ∧ 0 < p.1}

/-- Invariant lightlike cone `C = {(α, τ, η) ∈ ℝ³ \ {0} : -α² + τ² + η² = 0, α > 0}`
(`\eqref{c}`). -/
def invariantC : Set (ℝ × ℝ × ℝ) :=
  {p | p ≠ 0 ∧ -p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 0 ∧ 0 < p.1}

/-- Invariant de Sitter hyperboloid `S = {(α, τ, η) ∈ ℝ³ : -α² + τ² + η² = 1}` (`\eqref{c}`). -/
def invariantS : Set (ℝ × ℝ × ℝ) :=
  {p | -p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1}

@[simp]
theorem mem_invariantH_iff (p : ℝ × ℝ × ℝ) :
    p ∈ invariantH ↔ -p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = -1 ∧ 0 < p.1 := Iff.rfl

@[simp]
theorem mem_invariantC_iff (p : ℝ × ℝ × ℝ) :
    p ∈ invariantC ↔ p ≠ 0 ∧ -p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 0 ∧ 0 < p.1 := Iff.rfl

@[simp]
theorem mem_invariantS_iff (p : ℝ × ℝ × ℝ) :
    p ∈ invariantS ↔ -p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1 := Iff.rfl

theorem disjoint_invariantH_invariantC : Disjoint invariantH invariantC := by
  rw [Set.disjoint_left]
  rintro p ⟨hH, _⟩ ⟨_, hC, _⟩
  linarith

theorem disjoint_invariantH_invariantS : Disjoint invariantH invariantS := by
  rw [Set.disjoint_left]
  rintro p ⟨hH, _⟩ hS
  rw [mem_invariantS_iff] at hS
  linarith

theorem disjoint_invariantC_invariantS : Disjoint invariantC invariantS := by
  rw [Set.disjoint_left]
  rintro p ⟨_, hC, _⟩ hS
  rw [mem_invariantS_iff] at hS
  linarith

/-! ### Autonomous ODE System `\eqref{s1}`, Maximal Existence, Uniqueness, and Escape -/

/-- Autonomous vector field of system `\eqref{s1}`:
`Φ(α, τ, η) = (τ, a τ η + α, -a τ²)`. -/
def solitonODE (a : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.2.1, a * p.2.1 * p.2.2 + p.1, -a * p.2.1 ^ 2)

lemma solitonODE_def (a : ℝ) (p : ℝ × ℝ × ℝ) :
    solitonODE a p = (p.2.1, a * p.2.1 * p.2.2 + p.1, -a * p.2.1 ^ 2) := by rfl

@[simp]
theorem solitonODE_fst (a : ℝ) (p : ℝ × ℝ × ℝ) : (solitonODE a p).1 = p.2.1 := by rfl

@[simp]
theorem solitonODE_snd_fst (a : ℝ) (p : ℝ × ℝ × ℝ) :
    (solitonODE a p).2.1 = a * p.2.1 * p.2.2 + p.1 := by rfl

@[simp]
theorem solitonODE_snd_snd (a : ℝ) (p : ℝ × ℝ × ℝ) :
    (solitonODE a p).2.2 = -a * p.2.1 ^ 2 := by rfl

/-- Smoothness (`C^∞`) of the polynomial vector field `solitonODE a`. -/
theorem contDiff_solitonODE {n : WithTop ℕ∞} (a : ℝ) : ContDiff ℝ n (solitonODE a) := by
  have c1 : ContDiff ℝ n (fun p : ℝ × ℝ × ℝ ↦ p.1) := contDiff_fst
  have c2 : ContDiff ℝ n (fun p : ℝ × ℝ × ℝ ↦ p.2.1) := contDiff_fst.comp contDiff_snd
  have c3 : ContDiff ℝ n (fun p : ℝ × ℝ × ℝ ↦ p.2.2) := contDiff_snd.comp contDiff_snd
  exact c2.prodMk (((contDiff_const.mul c2).mul c3 |>.add c1).prodMk
    (contDiff_const.mul (c2.pow 2)))

theorem continuous_solitonODE (a : ℝ) : Continuous (solitonODE a) :=
  (contDiff_solitonODE (n := 1) a).continuous

/-- Coordinate derivative characterization for curves in `ℝ × ℝ × ℝ`. -/
theorem hasDerivAt_prod3_iff {u : ℝ → ℝ × ℝ × ℝ} {u' : ℝ × ℝ × ℝ} {s : ℝ} :
    HasDerivAt u u' s ↔
      HasDerivAt (fun r ↦ (u r).1) u'.1 s ∧
        HasDerivAt (fun r ↦ (u r).2.1) u'.2.1 s ∧
        HasDerivAt (fun r ↦ (u r).2.2) u'.2.2 s := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · exact (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s h
    · exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt s h
    · exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt s h
  · rintro ⟨h1, h2, h3⟩
    exact h1.prodMk (h2.prodMk h3)

/-- A differentiable curve `ψ : ℝ → ℝ × ℝ × ℝ` solves `\eqref{s1}` on an open convex interval `I`
containing `0`. -/
def IsSolitonODESol (a : ℝ) (ψ : ℝ → ℝ × ℝ × ℝ) (I : Set ℝ) : Prop :=
  IsOpen I ∧ Convex ℝ I ∧ (0 : ℝ) ∈ I ∧
    ∀ s ∈ I, HasDerivAt ψ (solitonODE a (ψ s)) s

lemma isSolitonODESol_def (a : ℝ) (ψ : ℝ → ℝ × ℝ × ℝ) (I : Set ℝ) :
    IsSolitonODESol a ψ I =
      (IsOpen I ∧ Convex ℝ I ∧ (0 : ℝ) ∈ I ∧
        ∀ s ∈ I, HasDerivAt ψ (solitonODE a (ψ s)) s) := by rfl

/-- A solution `ψ` on `I` is maximal if every solution `φ` on an open convex interval `J ∋ 0`
with `φ 0 = ψ 0` satisfies `J ⊆ I` and agrees with `ψ` on `J`. -/
def IsMaximalSolitonODESol (a : ℝ) (ψ : ℝ → ℝ × ℝ × ℝ) (I : Set ℝ) : Prop :=
  IsSolitonODESol a ψ I ∧
    ∀ (J : Set ℝ) (φ : ℝ → ℝ × ℝ × ℝ),
      IsSolitonODESol a φ J → φ 0 = ψ 0 → J ⊆ I ∧ EqOn φ ψ J

lemma isMaximalSolitonODESol_def (a : ℝ) (ψ : ℝ → ℝ × ℝ × ℝ) (I : Set ℝ) :
    IsMaximalSolitonODESol a ψ I =
      (IsSolitonODESol a ψ I ∧
        ∀ (J : Set ℝ) (φ : ℝ → ℝ × ℝ × ℝ),
          IsSolitonODESol a φ J → φ 0 = ψ 0 → J ⊆ I ∧ EqOn φ ψ J) := by rfl

theorem IsSolitonODESol.isOpen {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSolitonODESol a ψ I) : IsOpen I := hψ.1

theorem IsSolitonODESol.convex {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSolitonODESol a ψ I) : Convex ℝ I := hψ.2.1

theorem IsSolitonODESol.ordConnected {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSolitonODESol a ψ I) : I.OrdConnected :=
  convex_iff_ordConnected.mp hψ.convex

theorem IsSolitonODESol.zero_mem {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSolitonODESol a ψ I) : (0 : ℝ) ∈ I := hψ.2.2.1

theorem IsSolitonODESol.hasDerivAt {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSolitonODESol a ψ I) {s : ℝ} (hs : s ∈ I) :
    HasDerivAt ψ (solitonODE a (ψ s)) s := hψ.2.2.2 s hs

theorem IsSolitonODESol.hasDerivAt_alpha {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSolitonODESol a ψ I) {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (fun r ↦ (ψ r).1) (ψ s).2.1 s :=
  (hasDerivAt_prod3_iff.mp (hψ.hasDerivAt hs)).1

theorem IsSolitonODESol.hasDerivAt_tau {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSolitonODESol a ψ I) {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (fun r ↦ (ψ r).2.1) (a * (ψ s).2.1 * (ψ s).2.2 + (ψ s).1) s :=
  (hasDerivAt_prod3_iff.mp (hψ.hasDerivAt hs)).2.1

theorem IsSolitonODESol.hasDerivAt_eta {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSolitonODESol a ψ I) {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (fun r ↦ (ψ r).2.2) (-a * (ψ s).2.1 ^ 2) s :=
  (hasDerivAt_prod3_iff.mp (hψ.hasDerivAt hs)).2.2

theorem IsSolitonODESol.continuousOn {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSolitonODESol a ψ I) : ContinuousOn ψ I := fun _ hs ↦
  (hψ.hasDerivAt hs).continuousAt.continuousWithinAt

/-- Existence of a maximal open-interval solution to `solitonODE a` for every initial state
`p₀ ∈ ℝ × ℝ × ℝ`, together with compact-set escape at finite `sSup I`. -/
theorem exists_isMaximalSolitonODESol (a : ℝ) (p₀ : ℝ × ℝ × ℝ) :
    ∃ (I : Set ℝ) (ψ : ℝ → ℝ × ℝ × ℝ),
      ψ 0 = p₀ ∧ IsMaximalSolitonODESol a ψ I ∧
        (BddAbove I → ∀ K : Set (ℝ × ℝ × ℝ), IsCompact K → ∀ᶠ s in 𝓝[<] (sSup I), ψ s ∉ K) := by
  obtain ⟨I, ψ, hI_open, hI_ord, h0I, hψ0, hψ_sol, huniq, _, hescape⟩ :=
    ODE.exists_maximalSolutionOn_open isOpen_univ (contDiff_solitonODE (n := 1) a).contDiffOn
      (mem_univ p₀)
  refine ⟨I, ψ, hψ0, ⟨⟨hI_open, convex_iff_ordConnected.mpr hI_ord, h0I, fun s hs ↦
    (hψ_sol s hs).2⟩, fun J φ hφ hφ0 ↦ huniq J φ hφ.isOpen hφ.ordConnected hφ.zero_mem
      (hφ0.trans hψ0) (fun t ht ↦ ⟨mem_univ _, hφ.hasDerivAt ht⟩)⟩,
    fun hbdd K hK ↦ hescape hbdd K hK (subset_univ K)⟩

/-- Uniqueness of solutions to `\eqref{s1}` on `I` given matching initial values at `0`. -/
theorem IsSolitonODESol.eqOn_of_eq_zero {a : ℝ} {ψ φ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSolitonODESol a ψ I) (hφ : IsSolitonODESol a φ I) (h0 : φ 0 = ψ 0) :
    EqOn φ ψ I := by
  obtain ⟨J, γ, hγ0, hmax, _⟩ := exists_isMaximalSolitonODESol a (ψ 0)
  have h1 := (hmax.2 I φ hφ (h0.trans hγ0.symm)).2
  have h2 := (hmax.2 I ψ hψ hγ0.symm).2
  exact fun s hs ↦ (h1 hs).trans (h2 hs).symm

/-- Any two maximal solutions with the same initial state have identical domains and agree on it. -/
theorem IsMaximalSolitonODESol.domain_eq_and_eqOn {a : ℝ} {ψ φ : ℝ → ℝ × ℝ × ℝ} {I J : Set ℝ}
    (hψ : IsMaximalSolitonODESol a ψ I) (hφ : IsMaximalSolitonODESol a φ J) (h0 : φ 0 = ψ 0) :
    I = J ∧ EqOn φ ψ I := by
  obtain ⟨hJI, hφψ⟩ := hψ.2 J φ hφ.1 h0
  obtain ⟨hIJ, _⟩ := hφ.2 I ψ hψ.1 h0.symm
  have hEq : I = J := Subset.antisymm hIJ hJI
  exact ⟨hEq, hEq ▸ hφψ⟩

/-- If `I` is bounded above, then `0 < sSup I` and `Ioo 0 (sSup I) ⊆ I`. -/
theorem IsSolitonODESol.Ioo_zero_sSup_subset {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSolitonODESol a ψ I) (hbdd : BddAbove I) :
    0 < sSup I ∧ Ioo 0 (sSup I) ⊆ I := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hψ.isOpen 0 hψ.zero_mem
  have hmem : ε / 2 ∈ I := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    linarith)
  have hpos : 0 < sSup I := lt_of_lt_of_le (half_pos hε) (le_csSup hbdd hmem)
  refine ⟨hpos, fun t ht ↦ ?_⟩
  obtain ⟨r, hrI, htr⟩ := exists_lt_of_lt_csSup ⟨0, hψ.zero_mem⟩ ht.2
  exact hψ.ordConnected.out hψ.zero_mem hrI ⟨ht.1.le, htr.le⟩

/-- Compact escape at `sSup I` for any maximal solution of `\eqref{s1}`. -/
theorem IsMaximalSolitonODESol.eventually_notMem_compact_at_sSup {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ}
    {I : Set ℝ} (hψ : IsMaximalSolitonODESol a ψ I) (hbdd : BddAbove I)
    {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) :
    ∀ᶠ s in 𝓝[<] (sSup I), ψ s ∉ K := by
  obtain ⟨J, γ, hγ0, hmax, hescape⟩ := exists_isMaximalSolitonODESol a (ψ 0)
  obtain ⟨hIJ, hγψ⟩ := hψ.domain_eq_and_eqOn hmax hγ0
  subst hIJ
  obtain ⟨hpos, hsub⟩ := hψ.1.Ioo_zero_sSup_subset hbdd
  filter_upwards [hescape hbdd K hK, Ioo_mem_nhdsLT hpos] with s hsK hsIoo
  have hsI : s ∈ I := hsub hsIoo
  rw [← hγψ hsI]
  exact hsK

/-- If `¬ BddAbove I`, then `[0, ∞) ⊆ I`. -/
theorem IsSolitonODESol.Ici_zero_subset_of_not_bddAbove {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSolitonODESol a ψ I) (hunb : ¬ BddAbove I) : Ici (0 : ℝ) ⊆ I := by
  intro s hs
  rw [not_bddAbove_iff] at hunb
  obtain ⟨r, hrI, hsr⟩ := hunb s
  exact hψ.ordConnected.out hψ.zero_mem hrI ⟨hs, hsr.le⟩

/-- If `¬ BddBelow I`, then `(-∞, 0] ⊆ I`. -/
theorem IsSolitonODESol.Iic_zero_subset_of_not_bddBelow {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSolitonODESol a ψ I) (hunb : ¬ BddBelow I) : Iic (0 : ℝ) ⊆ I := by
  intro s hs
  rw [not_bddBelow_iff] at hunb
  obtain ⟨r, hrI, hrs⟩ := hunb s
  exact hψ.ordConnected.out hrI hψ.zero_mem ⟨hrs.le, hs⟩

/-- A maximal solution bounded on `I ∩ [0, ∞)` cannot have `I` bounded above. -/
theorem IsMaximalSolitonODESol.not_bddAbove_of_bounded_Ici {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ}
    {I : Set ℝ} (hψ : IsMaximalSolitonODESol a ψ I)
    (hbd : ∃ R : ℝ, ∀ s ∈ I, 0 ≤ s → ‖ψ s‖ ≤ R) : ¬ BddAbove I := by
  intro hbdd
  obtain ⟨R, hR⟩ := hbd
  obtain ⟨hpos, hsub⟩ := hψ.1.Ioo_zero_sSup_subset hbdd
  have hev := hψ.eventually_notMem_compact_at_sSup hbdd (isCompact_closedBall 0 R)
  have hmem : ∀ᶠ s in 𝓝[<] (sSup I), ψ s ∈ Metric.closedBall (0 : ℝ × ℝ × ℝ) R := by
    filter_upwards [Ioo_mem_nhdsLT hpos] with s hs
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hR s (hsub hs) hs.1.le
  exact (hev.and hmem).exists.elim fun s ⟨h1, h2⟩ ↦ h1 h2

/-! ### Conservation Laws, Monotonicity, Symmetries, and Equilibrium Limits -/

/-- Conservation of the Lorentz quadratic form `-\alpha^2 + \tau^2 + \eta^2` along solutions of
`\eqref{s1}`. -/
theorem IsSolitonODESol.quad_invariant {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSolitonODESol a ψ I) {s : ℝ} (hs : s ∈ I) :
    -(ψ s).1 ^ 2 + (ψ s).2.1 ^ 2 + (ψ s).2.2 ^ 2 =
      -(ψ 0).1 ^ 2 + (ψ 0).2.1 ^ 2 + (ψ 0).2.2 ^ 2 := by
  let Q : ℝ → ℝ := fun r ↦ -(ψ r).1 ^ 2 + (ψ r).2.1 ^ 2 + (ψ r).2.2 ^ 2
  have hQ : ∀ r ∈ I, HasDerivWithinAt Q 0 I r := fun r hr ↦ by
    have h1 := ((hψ.hasDerivAt_alpha hr).pow 2).neg
    have h2 := (hψ.hasDerivAt_tau hr).pow 2
    have h3 := (hψ.hasDerivAt_eta hr).pow 2
    refine (((h1.add h2).add h3).congr_deriv ?_).hasDerivWithinAt
    ring
  exact hψ.convex.is_const_of_fderivWithin_eq_zero
    (fun r hr ↦ (hQ r hr).differentiableWithinAt)
    (fun r hr ↦ by
      rw [(hQ r hr).hasFDerivWithinAt.fderivWithin (hψ.isOpen.uniqueDiffWithinAt hr)]
      simp) hs hψ.zero_mem

/-- For `a ≥ 0`, `η(s)` is antitone (non-increasing) on `I`. -/
theorem IsSolitonODESol.eta_antitoneOn {a : ℝ} (ha : 0 ≤ a) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSolitonODESol a ψ I) : AntitoneOn (fun s ↦ (ψ s).2.2) I :=
  antitoneOn_of_deriv_nonpos hψ.convex
    (fun s hs ↦ (hψ.hasDerivAt_eta hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hψ.hasDerivAt_eta (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by
      rw [(hψ.hasDerivAt_eta (interior_subset hs)).deriv]
      nlinarith [sq_nonneg (ψ s).2.1])

/-- Time-shift invariance of `IsSolitonODESol`: if `ψ` solves `\eqref{s1}` on `I` and `s₀ ∈ I`,
then `r ↦ ψ (r + s₀)` solves `\eqref{s1}` on `(· + s₀) ⁻¹' I`. -/
theorem IsSolitonODESol.shift {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSolitonODESol a ψ I) {s₀ : ℝ} (hs₀ : s₀ ∈ I) :
    IsSolitonODESol a (fun r ↦ ψ (r + s₀)) ((fun r ↦ r + s₀) ⁻¹' I) := by
  refine ⟨hψ.isOpen.preimage (continuous_add_const s₀), ?_, ?_, ?_⟩
  · intro x hx y hy c d hc hd hcd
    change (c * x + d * y) + s₀ ∈ I
    have heq : (c * x + d * y) + s₀ = c * (x + s₀) + d * (y + s₀) := by
      linear_combination -s₀ * hcd
    rw [heq]
    exact hψ.convex hx hy hc hd hcd
  · change 0 + s₀ ∈ I
    simpa using hs₀
  · intro r hr
    have hr' : r + s₀ ∈ I := hr
    have hd : HasDerivAt (fun t : ℝ ↦ t + s₀) 1 r := (hasDerivAt_id' r).add_const s₀
    exact ((hψ.hasDerivAt hr').scomp r hd).congr_deriv (one_smul ℝ _)

/-- Spatial reflection `(α, τ, η) ↦ (-α, -τ, η)` preserving `\eqref{s1}` and `invariantS`. -/
def solitonReflect (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (-p.1, -p.2.1, p.2.2)

lemma solitonReflect_def (p : ℝ × ℝ × ℝ) : solitonReflect p = (-p.1, -p.2.1, p.2.2) := by rfl

@[simp]
theorem solitonReflect_apply (p : ℝ × ℝ × ℝ) : solitonReflect p = (-p.1, -p.2.1, p.2.2) := by rfl

theorem solitonReflect_involutive (p : ℝ × ℝ × ℝ) : solitonReflect (solitonReflect p) = p := by
  rcases p with ⟨α, τ, η⟩
  simp

theorem solitonReflect_mem_invariantS {p : ℝ × ℝ × ℝ} :
    solitonReflect p ∈ invariantS ↔ p ∈ invariantS := by
  simp [mem_invariantS_iff]

theorem IsSolitonODESol.reflect {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSolitonODESol a ψ I) :
    IsSolitonODESol a (fun s ↦ solitonReflect (ψ s)) I := by
  refine ⟨hψ.isOpen, hψ.convex, hψ.zero_mem, fun s hs ↦ ?_⟩
  rw [hasDerivAt_prod3_iff]
  refine ⟨(hψ.hasDerivAt_alpha hs).neg, ?_, ?_⟩
  · refine (hψ.hasDerivAt_tau hs).neg.congr_deriv ?_
    simp; ring
  · refine (hψ.hasDerivAt_eta hs).congr_deriv ?_
    simp

theorem IsMaximalSolitonODESol.reflect {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsMaximalSolitonODESol a ψ I) :
    IsMaximalSolitonODESol a (fun s ↦ solitonReflect (ψ s)) I := by
  refine ⟨hψ.1.reflect, fun J φ hφ hφ0 ↦ ?_⟩
  have h := hψ.2 J (fun s ↦ solitonReflect (φ s)) hφ.reflect
    (by rw [hφ0, solitonReflect_involutive])
  refine ⟨h.1, fun s hs ↦ ?_⟩
  have hs' := congrArg solitonReflect (h.2 hs)
  simpa [solitonReflect_involutive] using hs'

/-- Time-reversal symmetry `ψ̃(s) = (α(-s), -τ(-s), -η(-s))` preserving `\eqref{s1}`. -/
def solitonTimeRev (ψ : ℝ → ℝ × ℝ × ℝ) (s : ℝ) : ℝ × ℝ × ℝ :=
  ((ψ (-s)).1, -(ψ (-s)).2.1, -(ψ (-s)).2.2)

lemma solitonTimeRev_def (ψ : ℝ → ℝ × ℝ × ℝ) (s : ℝ) :
    solitonTimeRev ψ s = ((ψ (-s)).1, -(ψ (-s)).2.1, -(ψ (-s)).2.2) := by rfl

@[simp]
theorem solitonTimeRev_apply (ψ : ℝ → ℝ × ℝ × ℝ) (s : ℝ) :
    solitonTimeRev ψ s = ((ψ (-s)).1, -(ψ (-s)).2.1, -(ψ (-s)).2.2) := by rfl

theorem solitonTimeRev_involutive (ψ : ℝ → ℝ × ℝ × ℝ) :
    solitonTimeRev (solitonTimeRev ψ) = ψ := by
  funext s
  rcases h : ψ s with ⟨α, τ, η⟩
  simp [h]

theorem IsSolitonODESol.timeRev {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSolitonODESol a ψ I) :
    IsSolitonODESol a (solitonTimeRev ψ) ((Neg.neg) ⁻¹' I) := by
  refine ⟨hψ.isOpen.preimage continuous_neg, hψ.convex.neg, by simpa using hψ.zero_mem,
    fun s hs ↦ ?_⟩
  have hs' : -s ∈ I := hs
  have hneg : HasDerivAt (fun r : ℝ ↦ -r) (-1) s := hasDerivAt_neg s
  rw [hasDerivAt_prod3_iff]
  refine ⟨?_, ?_, ?_⟩
  · refine ((hψ.hasDerivAt_alpha hs').comp s hneg).congr_deriv ?_
    simp [solitonTimeRev]
  · refine (((hψ.hasDerivAt_tau hs').comp s hneg).neg).congr_deriv ?_
    simp [solitonTimeRev]
  · refine (((hψ.hasDerivAt_eta hs').comp s hneg).neg).congr_deriv ?_
    simp [solitonTimeRev]

theorem IsMaximalSolitonODESol.timeRev {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsMaximalSolitonODESol a ψ I) :
    IsMaximalSolitonODESol a (solitonTimeRev ψ) ((Neg.neg) ⁻¹' I) := by
  refine ⟨hψ.1.timeRev, fun J φ hφ hφ0 ↦ ?_⟩
  have h0' : solitonTimeRev φ 0 = ψ 0 := by
    have h := congrArg (fun p : ℝ × ℝ × ℝ ↦ (p.1, -p.2.1, -p.2.2)) hφ0
    simpa [solitonTimeRev] using h
  obtain ⟨hsub, heq⟩ := hψ.2 ((Neg.neg) ⁻¹' J) (solitonTimeRev φ) hφ.timeRev h0'
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · change -s ∈ I
    exact hsub (show - -s ∈ J by simpa using hs)
  · have hms := heq (show - -s ∈ J by simpa using hs)
    have h1 := congrArg (fun p : ℝ × ℝ × ℝ ↦ (p.1, -p.2.1, -p.2.2)) hms
    simpa [solitonTimeRev] using h1

/-- A maximal solution bounded on `I ∩ (-∞, 0]` cannot have `I` bounded below. -/
theorem IsMaximalSolitonODESol.not_bddBelow_of_bounded_Iic {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ}
    {I : Set ℝ} (hψ : IsMaximalSolitonODESol a ψ I)
    (hbd : ∃ R : ℝ, ∀ s ∈ I, s ≤ 0 → ‖ψ s‖ ≤ R) : ¬ BddBelow I := by
  intro hbdd
  obtain ⟨R, hR⟩ := hbd
  have hbdd' : BddAbove ((Neg.neg) ⁻¹' I) := by
    obtain ⟨m, hm⟩ := hbdd
    exact ⟨-m, fun s hs ↦ by linarith [hm (show -s ∈ I from hs)]⟩
  refine hψ.timeRev.not_bddAbove_of_bounded_Ici ⟨R, fun s hs hs0 ↦ ?_⟩ hbdd'
  have hms : -s ≤ 0 := by linarith
  have hnorm : ‖solitonTimeRev ψ s‖ = ‖ψ (-s)‖ := by
    simp [solitonTimeRev, Prod.norm_def]
  rw [hnorm]
  exact hR (-s) hs hms

/-- Compact escape at `sInf I` when `BddBelow I`. -/
theorem IsMaximalSolitonODESol.eventually_notMem_compact_at_sInf {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ}
    {I : Set ℝ} (hψ : IsMaximalSolitonODESol a ψ I) (hbdd : BddBelow I)
    {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) :
    ∀ᶠ s in 𝓝[>] (sInf I), ψ s ∉ K := by
  have hbdd' : BddAbove ((Neg.neg) ⁻¹' I) := by
    obtain ⟨m, hm⟩ := hbdd
    exact ⟨-m, fun s hs ↦ by linarith [hm (show -s ∈ I from hs)]⟩
  let f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p ↦ (p.1, -p.2.1, -p.2.2)
  have hf_cont : Continuous f :=
    continuous_fst.prodMk ((continuous_fst.comp continuous_snd).neg.prodMk
      (continuous_snd.comp continuous_snd).neg)
  have hev := hψ.timeRev.eventually_notMem_compact_at_sSup hbdd' (hK.image hf_cont)
  have hsSup : sSup ((Neg.neg) ⁻¹' I) = -sInf I := by
    exact Real.sSup_neg I
  rw [hsSup] at hev
  have htend : Tendsto (fun s : ℝ ↦ -s) (𝓝[>] (sInf I)) (𝓝[<] (-sInf I)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_neg (sInf I) |>.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun s (hs : sInf I < s) ↦ neg_lt_neg hs⟩
  filter_upwards [htend.eventually hev] with s hs hsK
  apply hs
  exact ⟨ψ s, hsK, by simp [f, solitonTimeRev]⟩

/-- Scalar helper: if `g : ℝ → ℝ` has `g → c` and `g' → L` as `s → +∞`, then `L = 0`. -/
private theorem deriv_limit_eq_zero_atTop {g g' : ℝ → ℝ} {S c L : ℝ}
    (hg : ∀ s ≥ S, HasDerivAt g (g' s) s) (hgc : Tendsto g atTop (𝓝 c))
    (hg' : Tendsto g' atTop (𝓝 L)) : L = 0 := by
  by_contra hne
  have hpos : 0 < |L| / 2 := half_pos (abs_pos.mpr hne)
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hg' (|L| / 2) hpos
  let T := max S T₁
  have hdiff : Tendsto (fun n : ℕ ↦ g (T + (n : ℝ)) - g T) atTop (𝓝 (c - g T)) :=
    (hgc.comp (tendsto_atTop_add_const_left atTop T tendsto_natCast_atTop_atTop)).sub_const (g T)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdiff 1 zero_lt_one
  let M : ℕ := max N (Nat.ceil ((|c - g T| + 2) / (|L| / 2)) + 1)
  have hM_nonneg : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hTM_ge_S : ∀ x ∈ Icc T (T + (M : ℝ)), S ≤ x := fun x hx ↦
    le_trans (le_max_left S T₁) hx.1
  have hTM_ge_T1 : ∀ x ∈ Icc T (T + (M : ℝ)), T₁ ≤ x := fun x hx ↦
    le_trans (le_max_right S T₁) hx.1
  have hbound : |L| / 2 * (M : ℝ) ≤ |g (T + (M : ℝ)) - g T| := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · let F : ℝ → ℝ := fun x ↦ g x + (|L| / 2) * x
      have hFd : ∀ x ∈ Icc T (T + (M : ℝ)), HasDerivAt F (g' x + |L| / 2) x := fun x hx ↦
        ((hg x (hTM_ge_S x hx)).add ((hasDerivAt_id' x).const_mul (|L| / 2))).congr_deriv (by ring)
      have hanti : AntitoneOn F (Icc T (T + (M : ℝ))) :=
        antitoneOn_of_deriv_nonpos (convex_Icc T (T + (M : ℝ)))
          (fun x hx ↦ (hFd x hx).continuousAt.continuousWithinAt)
          (fun x hx ↦ (hFd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
          (fun x hx ↦ by
            have hxI := interior_subset hx
            rw [(hFd x hxI).deriv]
            have hd := Real.dist_eq (g' x) L ▸ hT₁ x (hTM_ge_T1 x hxI)
            rw [abs_of_neg hlt] at hd ⊢
            linarith [abs_lt.mp hd])
      have hFT := hanti ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
      have hle : |L| / 2 * (M : ℝ) ≤ -(g (T + (M : ℝ)) - g T) := by
        dsimp [F] at hFT; linarith
      exact le_trans hle (neg_le_abs _)
    · let F : ℝ → ℝ := fun x ↦ g x - (|L| / 2) * x
      have hFd : ∀ x ∈ Icc T (T + (M : ℝ)), HasDerivAt F (g' x - |L| / 2) x := fun x hx ↦
        ((hg x (hTM_ge_S x hx)).sub ((hasDerivAt_id' x).const_mul (|L| / 2))).congr_deriv (by ring)
      have hmono : MonotoneOn F (Icc T (T + (M : ℝ))) :=
        monotoneOn_of_deriv_nonneg (convex_Icc T (T + (M : ℝ)))
          (fun x hx ↦ (hFd x hx).continuousAt.continuousWithinAt)
          (fun x hx ↦ (hFd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
          (fun x hx ↦ by
            have hxI := interior_subset hx
            rw [(hFd x hxI).deriv]
            have hd := Real.dist_eq (g' x) L ▸ hT₁ x (hTM_ge_T1 x hxI)
            rw [abs_of_pos hgt] at hd ⊢
            linarith [abs_lt.mp hd])
      have hFT := hmono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
      have hle : |L| / 2 * (M : ℝ) ≤ g (T + (M : ℝ)) - g T := by
        dsimp [F] at hFT; linarith
      exact le_trans hle (le_abs_self _)
  have hclose : |g (T + (M : ℝ)) - g T| < |c - g T| + 1 := by
    have h := Real.dist_eq (g (T + (M : ℝ)) - g T) (c - g T) ▸ hN M (le_max_left _ _)
    linarith [abs_sub_abs_le_abs_sub (g (T + (M : ℝ)) - g T) (c - g T)]
  have hM_gt : (|c - g T| + 2) / (|L| / 2) < (M : ℝ) := by
    have h1 : Nat.ceil ((|c - g T| + 2) / (|L| / 2)) + 1 ≤ M := le_max_right _ _
    have h2 : (|c - g T| + 2) / (|L| / 2) ≤ Nat.ceil ((|c - g T| + 2) / (|L| / 2)) :=
      Nat.le_ceil _
    exact lt_of_le_of_lt h2 (by exact_mod_cast Nat.lt_of_succ_le h1)
  have hbig : |c - g T| + 2 < |L| / 2 * (M : ℝ) := (div_lt_iff₀' hpos).mp hM_gt
  linarith

/-- If `[0, ∞) ⊆ I` and `ψ(s) → q` as `s → +∞`, then `q` is an equilibrium
(`solitonODE a q = 0`). -/
theorem IsSolitonODESol.solitonODE_eq_zero_of_tendsto_atTop {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ}
    {I : Set ℝ} {q : ℝ × ℝ × ℝ} (hψ : IsSolitonODESol a ψ I) (hI : Ici (0 : ℝ) ⊆ I)
    (hq : Tendsto ψ atTop (𝓝 q)) : solitonODE a q = 0 := by
  have hode : Tendsto (fun s ↦ solitonODE a (ψ s)) atTop (𝓝 (solitonODE a q)) :=
    (continuous_solitonODE a).continuousAt.tendsto.comp hq
  have h1 : (solitonODE a q).1 = 0 :=
    deriv_limit_eq_zero_atTop (g' := fun s ↦ (solitonODE a (ψ s)).1) (S := 0)
      (fun s hs ↦ hψ.hasDerivAt_alpha (hI hs))
      ((continuous_fst.tendsto q).comp hq)
      ((continuous_fst.tendsto (solitonODE a q)).comp hode)
  have h2 : (solitonODE a q).2.1 = 0 :=
    deriv_limit_eq_zero_atTop (g' := fun s ↦ (solitonODE a (ψ s)).2.1) (S := 0)
      (fun s hs ↦ hψ.hasDerivAt_tau (hI hs))
      (((continuous_fst.comp continuous_snd).tendsto q).comp hq)
      (((continuous_fst.comp continuous_snd).tendsto (solitonODE a q)).comp hode)
  have h3 : (solitonODE a q).2.2 = 0 :=
    deriv_limit_eq_zero_atTop (g' := fun s ↦ (solitonODE a (ψ s)).2.2) (S := 0)
      (fun s hs ↦ hψ.hasDerivAt_eta (hI hs))
      (((continuous_snd.comp continuous_snd).tendsto q).comp hq)
      (((continuous_snd.comp continuous_snd).tendsto (solitonODE a q)).comp hode)
  exact Prod.ext h1 (Prod.ext h2 h3)

/-- If `(-∞, 0] ⊆ I` and `ψ(s) → q` as `s → -∞`, then `q` is an equilibrium
(`solitonODE a q = 0`). -/
theorem IsSolitonODESol.solitonODE_eq_zero_of_tendsto_atBot {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ}
    {I : Set ℝ} {q : ℝ × ℝ × ℝ} (hψ : IsSolitonODESol a ψ I) (hI : Iic (0 : ℝ) ⊆ I)
    (hq : Tendsto ψ atBot (𝓝 q)) : solitonODE a q = 0 := by
  let q' : ℝ × ℝ × ℝ := (q.1, -q.2.1, -q.2.2)
  have hI' : Ici (0 : ℝ) ⊆ (Neg.neg) ⁻¹' I := fun s hs ↦ hI (neg_nonpos.mpr hs)
  have hq' : Tendsto (solitonTimeRev ψ) atTop (𝓝 q') := by
    have hneg : Tendsto (fun s : ℝ ↦ -s) atTop atBot := tendsto_neg_atTop_atBot
    have hc : Continuous (fun p : ℝ × ℝ × ℝ ↦ (p.1, -p.2.1, -p.2.2)) :=
      continuous_fst.prodMk ((continuous_fst.comp continuous_snd).neg.prodMk
        (continuous_snd.comp continuous_snd).neg)
    exact (hc.continuousAt.tendsto.comp hq).comp hneg
  have h0' := hψ.timeRev.solitonODE_eq_zero_of_tendsto_atTop hI' hq'
  have h1 : q.2.1 = 0 := by
    have := congrArg Prod.fst h0'
    dsimp [solitonODE, q'] at this
    linarith
  have h2 : a * q.2.1 * q.2.2 + q.1 = 0 := by
    have := congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.1) h0'
    dsimp [solitonODE, q'] at this
    linarith
  have h3 : -a * q.2.1 ^ 2 = 0 := by simp [h1]
  exact Prod.ext h1 (Prod.ext h2 h3)

/-! ### Invariance of `H`, `C`, and `S` -/

/-- Invariance of `H` along solutions of `\eqref{s1}`. -/
theorem IsSolitonODESol.mem_invariantH_of_zero {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSolitonODESol a ψ I) (h0 : ψ 0 ∈ invariantH) {s : ℝ} (hs : s ∈ I) :
    ψ s ∈ invariantH := by
  have hq : -(ψ s).1 ^ 2 + (ψ s).2.1 ^ 2 + (ψ s).2.2 ^ 2 = -1 :=
    (hψ.quad_invariant hs).trans h0.1
  refine ⟨hq, ?_⟩
  by_contra hle
  push Not at hle
  have hsub : uIcc 0 s ⊆ I := hψ.ordConnected.uIcc_subset hψ.zero_mem hs
  have hcont : ContinuousOn (fun r ↦ (ψ r).1) (uIcc 0 s) :=
    continuous_fst.comp_continuousOn (hψ.continuousOn.mono hsub)
  have hmem0 : (0 : ℝ) ∈ Icc (ψ s).1 (ψ 0).1 := ⟨hle, h0.2.le⟩
  have hivt : ∃ r ∈ uIcc 0 s, (ψ r).1 = 0 := by
    rcases le_total 0 s with h0s | hs0
    · rw [uIcc_of_le h0s] at hcont ⊢
      exact intermediate_value_Icc' h0s hcont hmem0
    · rw [uIcc_of_ge hs0] at hcont ⊢
      exact intermediate_value_Icc hs0 hcont hmem0
  obtain ⟨r, hr, hr0⟩ := hivt
  have hqr := (hψ.quad_invariant (hsub hr)).trans h0.1
  rw [hr0] at hqr
  nlinarith [sq_nonneg (ψ r).2.1, sq_nonneg (ψ r).2.2]

/-- Constant `(0, 0, c)` solves `solitonODE a` on any open convex interval `J ∋ 0`. -/
theorem isSolitonODESol_const_eta (a c : ℝ) {J : Set ℝ} (hJo : IsOpen J) (hJc : Convex ℝ J)
    (hJ0 : (0 : ℝ) ∈ J) : IsSolitonODESol a (fun _ ↦ (0, 0, c)) J := by
  refine ⟨hJo, hJc, hJ0, fun r _ ↦ hasDerivAt_prod3_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · simpa [solitonODE] using hasDerivAt_const r (0 : ℝ)
  · simpa [solitonODE] using hasDerivAt_const r (0 : ℝ)
  · simpa [solitonODE] using hasDerivAt_const r c

/-- Invariance of `C` along solutions of `\eqref{s1}`. -/
theorem IsSolitonODESol.mem_invariantC_of_zero {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSolitonODESol a ψ I) (h0 : ψ 0 ∈ invariantC) {s : ℝ} (hs : s ∈ I) :
    ψ s ∈ invariantC := by
  have hq : -(ψ s).1 ^ 2 + (ψ s).2.1 ^ 2 + (ψ s).2.2 ^ 2 = 0 :=
    (hψ.quad_invariant hs).trans h0.2.1
  have hshift := hψ.shift hs
  have hzero : IsSolitonODESol a (fun _ ↦ (0, 0, 0)) ((fun r ↦ r + s) ⁻¹' I) :=
    isSolitonODESol_const_eta a 0 hshift.isOpen hshift.convex hshift.zero_mem
  have hne_s : ψ s ≠ 0 := by
    intro hps
    have hps0 : (ψ (0 + s) : ℝ × ℝ × ℝ) = (0, 0, 0) := by
      rw [zero_add, hps]; rfl
    have heq := hzero.eqOn_of_eq_zero hshift hps0
    have hz0 := heq (show -s + s ∈ I by simpa using hψ.zero_mem)
    simp only [neg_add_cancel] at hz0
    exact h0.1 hz0
  refine ⟨hne_s, hq, ?_⟩
  by_contra hle
  push Not at hle
  have hsub : uIcc 0 s ⊆ I := hψ.ordConnected.uIcc_subset hψ.zero_mem hs
  have hcont : ContinuousOn (fun r ↦ (ψ r).1) (uIcc 0 s) :=
    continuous_fst.comp_continuousOn (hψ.continuousOn.mono hsub)
  have hmem0 : (0 : ℝ) ∈ Icc (ψ s).1 (ψ 0).1 := ⟨hle, h0.2.2.le⟩
  have hivt : ∃ r ∈ uIcc 0 s, (ψ r).1 = 0 := by
    rcases le_total 0 s with h0s | hs0
    · rw [uIcc_of_le h0s] at hcont ⊢
      exact intermediate_value_Icc' h0s hcont hmem0
    · rw [uIcc_of_ge hs0] at hcont ⊢
      exact intermediate_value_Icc hs0 hcont hmem0
  obtain ⟨r, hr, hr0⟩ := hivt
  have hqr := (hψ.quad_invariant (hsub hr)).trans h0.2.1
  rw [hr0] at hqr
  have hτ0 : (ψ r).2.1 = 0 := by nlinarith [sq_nonneg (ψ r).2.1, sq_nonneg (ψ r).2.2]
  have hη0 : (ψ r).2.2 = 0 := by nlinarith
  have hpr : (ψ (0 + r) : ℝ × ℝ × ℝ) = (0, 0, 0) := by
    rw [zero_add]; exact Prod.ext hr0 (Prod.ext hτ0 hη0)
  have hshift_r := hψ.shift (hsub hr)
  have hzero_r : IsSolitonODESol a (fun _ ↦ (0, 0, 0)) ((fun t ↦ t + r) ⁻¹' I) :=
    isSolitonODESol_const_eta a 0 hshift_r.isOpen hshift_r.convex hshift_r.zero_mem
  have heq_r := hzero_r.eqOn_of_eq_zero hshift_r hpr
  have hz0 := heq_r (show -r + r ∈ I by simpa using hψ.zero_mem)
  simp only [neg_add_cancel] at hz0
  exact h0.1 hz0

/-- Invariance of `S` along solutions of `\eqref{s1}`. -/
theorem IsSolitonODESol.mem_invariantS_of_zero {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSolitonODESol a ψ I) (h0 : ψ 0 ∈ invariantS) {s : ℝ} (hs : s ∈ I) :
    ψ s ∈ invariantS :=
  (hψ.quad_invariant hs).trans h0

/-! ### Trivial Solutions and Lemma `l1` (`soliton_v2.tex`, L403–L425) -/

/-- A solution `ψ` of `\eqref{s1}` on `I` is **trivial** (`soliton_v2.tex`, L424) if `τ(s)` is
constant on `I`. -/
def IsTrivialSolitonODESol (ψ : ℝ → ℝ × ℝ × ℝ) (I : Set ℝ) : Prop :=
  ∃ b : ℝ, ∀ s ∈ I, (ψ s).2.1 = b

lemma isTrivialSolitonODESol_def (ψ : ℝ → ℝ × ℝ × ℝ) (I : Set ℝ) :
    IsTrivialSolitonODESol ψ I = (∃ b : ℝ, ∀ s ∈ I, (ψ s).2.1 = b) := by rfl

/-- Explicit global solution `ψ(s) = (0, 0, c)` for `c = ±1` on `S`. -/
theorem isMaximalSolitonODESol_const_eta (a c : ℝ) :
    IsMaximalSolitonODESol a (fun _ ↦ (0, 0, c)) univ :=
  ⟨isSolitonODESol_const_eta a c isOpen_univ convex_univ (mem_univ 0),
    fun J _ hφ hφ0 ↦ ⟨subset_univ J,
      (isSolitonODESol_const_eta a c hφ.isOpen hφ.convex hφ.zero_mem).eqOn_of_eq_zero hφ hφ0⟩⟩

/-- Explicit global linear horocycle-type solution `ψ(s) = (b s + α₀, b, -s - b α₀)` for
`b = ±1`, `a = 1`. -/
theorem isMaximalSolitonODESol_linear {b : ℝ} (hb : b = 1 ∨ b = -1) (α₀ : ℝ) :
    IsMaximalSolitonODESol 1 (fun s ↦ (b * s + α₀, b, -s - b * α₀)) univ := by
  have hbsq : b ^ 2 = 1 := by rcases hb with rfl | rfl <;> norm_num
  have hsol_on : ∀ J : Set ℝ, IsOpen J → Convex ℝ J → (0 : ℝ) ∈ J →
      IsSolitonODESol 1 (fun s ↦ (b * s + α₀, b, -s - b * α₀)) J := by
    intro J hJo hJc hJ0
    refine ⟨hJo, hJc, hJ0, fun s _ ↦ ?_⟩
    rw [hasDerivAt_prod3_iff]
    refine ⟨?_, ?_, ?_⟩
    · simpa using ((hasDerivAt_id' s).const_mul b).add_const α₀
    · refine (hasDerivAt_const s b).congr_deriv ?_
      dsimp [solitonODE]
      rcases hb with rfl | rfl <;> ring
    · refine ((hasDerivAt_id' s).neg.sub_const (b * α₀)).congr_deriv ?_
      dsimp [solitonODE]
      linarith [hbsq]
  exact ⟨hsol_on univ isOpen_univ convex_univ (mem_univ 0), fun J _ hφ hφ0 ↦
    ⟨subset_univ J, (hsol_on J hφ.isOpen hφ.convex hφ.zero_mem).eqOn_of_eq_zero hφ hφ0⟩⟩

/-- **Lemma `l1`** (`soliton_v2.tex`, L403–L410, repaired): for `a > 0` and any maximal solution
`ψ` of `\eqref{s1}` on `I` with `ψ(0) ∈ H ∪ C ∪ S`, `τ(s) = b` for all `s ∈ I` holds if and only
if `I = ℝ`, `ψ(s) ∈ S` for all `s ∈ ℝ`, and either:
1. `b = 0` and `(∀ s, ψ s = (0, 0, 1)) ∨ (∀ s, ψ s = (0, 0, -1))`; or
2. `(b = 1 ∨ b = -1) ∧ a = 1 ∧ ∀ s, ψ s = (b * s + (ψ 0).1, b, -s - b * (ψ 0).1)`. -/
theorem lemma_l1_trivial_iff {a b : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsMaximalSolitonODESol a ψ I)
    (h0 : ψ 0 ∈ invariantH ∪ invariantC ∪ invariantS) :
    (∀ s ∈ I, (ψ s).2.1 = b) ↔
      I = univ ∧ (∀ s, ψ s ∈ invariantS) ∧
        ((b = 0 ∧ ((∀ s, ψ s = (0, 0, 1)) ∨ (∀ s, ψ s = (0, 0, -1)))) ∨
          ((b = 1 ∨ b = -1) ∧ a = 1 ∧
            ∀ s, ψ s = (b * s + (ψ 0).1, b, -s - b * (ψ 0).1))) := by
  constructor
  · intro hτ
    have hτ_deriv0 : ∀ s ∈ I, a * b * (ψ s).2.2 + (ψ s).1 = 0 := by
      intro s hs
      have hconst : (fun r ↦ (ψ r).2.1) =ᶠ[𝓝 s] fun _ ↦ b :=
        Filter.eventually_of_mem (hψ.1.isOpen.mem_nhds hs) hτ
      have hd0 : HasDerivAt (fun r ↦ (ψ r).2.1) 0 s :=
        (hasDerivAt_const s b).congr_of_eventuallyEq hconst
      have hd1 := hψ.1.hasDerivAt_tau hs
      rw [hτ s hs] at hd1
      exact (hd1.unique hd0)
    by_cases hb0 : b = 0
    · subst hb0
      have hα0 : ∀ s ∈ I, (ψ s).1 = 0 := fun s hs ↦ by simpa using hτ_deriv0 s hs
      have h0S : ψ 0 ∈ invariantS := by
        rcases h0 with (hH | hC) | hS
        · exfalso; linarith [hH.2, hα0 0 hψ.1.zero_mem]
        · exfalso; linarith [hC.2.2, hα0 0 hψ.1.zero_mem]
        · exact hS
      have hηsq : (ψ 0).2.2 ^ 2 = 1 := by
        have hq := h0S.out
        rw [hα0 0 hψ.1.zero_mem, hτ 0 hψ.1.zero_mem] at hq
        linarith
      have hη_pm : (ψ 0).2.2 = 1 ∨ (ψ 0).2.2 = -1 := sq_eq_one_iff.mp hηsq
      have hp0 : ψ 0 = (0, 0, (ψ 0).2.2) :=
        Prod.ext (hα0 0 hψ.1.zero_mem) (Prod.ext (hτ 0 hψ.1.zero_mem) rfl)
      obtain ⟨hI_eq, heq⟩ := hψ.domain_eq_and_eqOn (isMaximalSolitonODESol_const_eta a (ψ 0).2.2)
        hp0.symm
      refine ⟨hI_eq, ?_, Or.inl ⟨rfl, ?_⟩⟩
      · intro s
        have hs : s ∈ I := hI_eq ▸ mem_univ s
        exact hψ.1.mem_invariantS_of_zero h0S hs
      · rcases hη_pm with h1 | hm1
        · left; intro s; simpa [h1] using (heq (hI_eq ▸ mem_univ s)).symm
        · right; intro s; simpa [hm1] using (heq (hI_eq ▸ mem_univ s)).symm
    · have hη_aff : ∀ s ∈ I, (ψ s).2.2 = -a * b ^ 2 * s + (ψ 0).2.2 := by
        intro s hs
        let f : ℝ → ℝ := fun r ↦ (ψ r).2.2 - (-a * b ^ 2 * r)
        have hf : ∀ r ∈ I, HasDerivWithinAt f 0 I r := fun r hr ↦ by
          have hd : HasDerivAt f (-a * (ψ r).2.1 ^ 2 - (-a * b ^ 2 * 1)) r :=
            (hψ.1.hasDerivAt_eta hr).sub ((hasDerivAt_id' r).const_mul (-a * b ^ 2))
          refine (hd.congr_deriv ?_).hasDerivWithinAt
          rw [hτ r hr]; ring
        have hc := hψ.1.convex.is_const_of_fderivWithin_eq_zero
          (fun r hr ↦ (hf r hr).differentiableWithinAt)
          (fun r hr ↦ by
            rw [(hf r hr).hasFDerivWithinAt.fderivWithin (hψ.1.isOpen.uniqueDiffWithinAt hr)]
            simp) hs hψ.1.zero_mem
        dsimp [f] at hc
        linarith
      let γ : ℝ := -(ψ 0).1 ^ 2 + (ψ 0).2.1 ^ 2 + (ψ 0).2.2 ^ 2
      have hγ_cases : γ = -1 ∨ γ = 0 ∨ γ = 1 := by
        rcases h0 with (hH | hC) | hS
        · exact Or.inl hH.1
        · exact Or.inr (Or.inl hC.2.1)
        · exact Or.inr (Or.inr hS)
      have hpoly : ∀ s ∈ I, (1 - a ^ 2 * b ^ 2) * (ψ s).2.2 ^ 2 = γ - b ^ 2 := by
        intro s hs
        have hq : -(ψ s).1 ^ 2 + (ψ s).2.1 ^ 2 + (ψ s).2.2 ^ 2 = γ := hψ.1.quad_invariant hs
        have hαs : (ψ s).1 = -a * b * (ψ s).2.2 := by linarith [hτ_deriv0 s hs]
        rw [hαs, hτ s hs] at hq
        linarith [show (-a * b * (ψ s).2.2) ^ 2 = a ^ 2 * b ^ 2 * (ψ s).2.2 ^ 2 by ring]
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hψ.1.isOpen 0 hψ.1.zero_mem
      have hmem1 : ε / 2 ∈ I := hball (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith)
      have hmem2 : ε / 4 ∈ I := hball (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
      have hab_eq : 1 - a ^ 2 * b ^ 2 = 0 := by
        by_contra hne
        have hsq1 : (ψ (ε / 2)).2.2 ^ 2 = (ψ 0).2.2 ^ 2 :=
          mul_left_cancel₀ hne ((hpoly (ε / 2) hmem1).trans (hpoly 0 hψ.1.zero_mem).symm)
        have hsq2 : (ψ (ε / 4)).2.2 ^ 2 = (ψ 0).2.2 ^ 2 :=
          mul_left_cancel₀ hne ((hpoly (ε / 4) hmem2).trans (hpoly 0 hψ.1.zero_mem).symm)
        rw [hη_aff (ε / 2) hmem1] at hsq1
        rw [hη_aff (ε / 4) hmem2] at hsq2
        set m := -a * b ^ 2
        have hm_ne : m ≠ 0 := by
          dsimp [m]
          exact mul_ne_zero (neg_ne_zero.mpr ha.ne') (pow_ne_zero 2 hb0)
        have hd1 : m * (ε / 2) * (m * (ε / 2) + 2 * (ψ 0).2.2) = 0 := by linarith
        have hd2 : m * (ε / 4) * (m * (ε / 4) + 2 * (ψ 0).2.2) = 0 := by linarith
        have he1 : m * (ε / 2) ≠ 0 := mul_ne_zero hm_ne (by linarith)
        have he2 : m * (ε / 4) ≠ 0 := mul_ne_zero hm_ne (by linarith)
        have hz1 : m * (ε / 2) + 2 * (ψ 0).2.2 = 0 := (mul_eq_zero.mp hd1).resolve_left he1
        have hz2 : m * (ε / 4) + 2 * (ψ 0).2.2 = 0 := (mul_eq_zero.mp hd2).resolve_left he2
        have hm0 : m * (ε / 4) = 0 := by linarith
        exact he2 hm0
      have hγ_eq : γ = b ^ 2 := by
        have hp0 := hpoly 0 hψ.1.zero_mem
        rw [hab_eq, zero_mul] at hp0
        linarith
      have hbsq_pos : 0 < b ^ 2 := sq_pos_of_ne_zero hb0
      have hγ1 : γ = 1 := by
        rcases hγ_cases with h | h | h <;> linarith
      have hbsq1 : b ^ 2 = 1 := by linarith
      have hb_pm : b = 1 ∨ b = -1 := sq_eq_one_iff.mp hbsq1
      have ha1 : a = 1 := by
        have hasq : a ^ 2 = 1 := by nlinarith [hab_eq, hbsq1]
        nlinarith [ha]
      subst ha1
      have hη0_eq : (ψ 0).2.2 = -b * (ψ 0).1 := by
        have h0d := hτ_deriv0 0 hψ.1.zero_mem
        rcases hb_pm with rfl | rfl <;> linarith [h0d]
      have hp0 : ψ 0 = (b * 0 + (ψ 0).1, b, -0 - b * (ψ 0).1) :=
        Prod.ext (by ring) (Prod.ext (hτ 0 hψ.1.zero_mem) (by linarith))
      obtain ⟨hI_eq, heq⟩ := hψ.domain_eq_and_eqOn
        (isMaximalSolitonODESol_linear hb_pm (ψ 0).1) hp0.symm
      refine ⟨hI_eq, ?_, Or.inr ⟨hb_pm, rfl, fun s ↦ ?_⟩⟩
      · intro s
        have h0S : ψ 0 ∈ invariantS := hγ1
        exact hψ.1.mem_invariantS_of_zero h0S (hI_eq ▸ mem_univ s)
      · exact (heq (hI_eq ▸ mem_univ s)).symm
  · rintro ⟨rfl, _, (⟨rfl, hpm⟩ | ⟨hb_pm, rfl, hlin⟩)⟩
    · intro s _
      rcases hpm with h1 | hm1
      · simp [h1]
      · simp [hm1]
    · intro s _
      simp [hlin s]

/-- Corollary of Lemma `l1` (`soliton_v2.tex`, L425): there are no trivial solutions of
`\eqref{s1}` in `H ∪ C`. -/
theorem not_isTrivialSolitonODESol_of_mem_HC {a : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ}
    {I : Set ℝ} (hψ : IsMaximalSolitonODESol a ψ I) (h0 : ψ 0 ∈ invariantH ∪ invariantC) :
    ¬ IsTrivialSolitonODESol ψ I := by
  rintro ⟨b, hb⟩
  obtain ⟨_, hS, _⟩ := (lemma_l1_trivial_iff ha hψ (Or.inl h0)).mp hb
  rcases h0 with hH | hC
  · exact Set.disjoint_left.mp disjoint_invariantH_invariantS hH (hS 0)
  · exact Set.disjoint_left.mp disjoint_invariantC_invariantS hC (hS 0)

/-- **Erratum counterexample for Lemma `l1` literal converse** (`soliton_v2.tex`, L405):
`ψ(s) = (s, 1, -s)` is a non-null maximal solution of `\eqref{s1}` (`a = 1`) on `I = ℝ` with
`ψ(s) ∈ S` for all `s ∈ ℝ`, and `b = 0 ∈ {-1, 0, 1}`, yet `τ(s) ≠ b`. -/
theorem erratum_lemma_l1_converse_counterexample :
    let ψ : ℝ → ℝ × ℝ × ℝ := fun s ↦ (s, 1, -s)
    IsMaximalSolitonODESol 1 ψ univ ∧ ψ 0 ≠ 0 ∧ (∀ s, ψ s ∈ invariantS) ∧
      (0 : ℝ) ∈ ({-1, 0, 1} : Set ℝ) ∧ ¬ ∀ s ∈ (univ : Set ℝ), (ψ s).2.1 = 0 := by
  intro ψ
  have hmax := isMaximalSolitonODESol_linear (Or.inl rfl) 0
  have heq : (fun s : ℝ ↦ ((1 : ℝ) * s + 0, (1 : ℝ), -s - 1 * 0)) = ψ := by
    funext s; simp [ψ]
  rw [heq] at hmax
  refine ⟨hmax, ?_, ?_, by simp, ?_⟩
  · intro h0
    have := congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.1) h0
    norm_num [ψ] at this
  · intro s
    simp [ψ, mem_invariantS_iff]
  · intro h
    have h0 := h 0 (mem_univ 0)
    norm_num [ψ] at h0

/-- **Erratum counterexample for Lemma `l1` ii) sign typo** (`soliton_v2.tex`, L408):
for `a = 1`, `b = 1`, `α₀ = 1`, the printed formula `(s + α₀, 1, -s + α₀)` starts in `S` at
`(1, 1, 1)`, yet fails `\eqref{s1}` (`τ'(0) = 0 ≠ 1 · 1 · 1 + 1 = 2`). -/
theorem erratum_lemma_l1_sign_counterexample :
    let ψ_typo : ℝ → ℝ × ℝ × ℝ := fun s ↦ (s + 1, 1, -s + 1)
    ψ_typo 0 ∈ invariantS ∧ ¬ IsSolitonODESol 1 ψ_typo univ := by
  intro ψ_typo
  refine ⟨by simp [ψ_typo, mem_invariantS_iff], ?_⟩
  intro hsol
  have hd := hsol.hasDerivAt_tau (mem_univ 0)
  have hd0 : HasDerivAt (fun r ↦ (ψ_typo r).2.1) 0 0 := hasDerivAt_const 0 1
  have heq := hd.unique hd0
  norm_num [ψ_typo] at heq

end

end Papers.arxiv_2101_07916
