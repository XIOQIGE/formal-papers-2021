module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasilii V. Kurta, "A Liouville comparison
   principle for solutions of semilinear elliptic second-order partial differential
   inequalities", arXiv:2106.08866 (v1), https://arxiv.org/abs/2106.08866. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_08866.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Condensers, Variational `(L, p)`-Capacities, and Asymptotic Capacity Estimates

This module formalizes locally Lipschitz functions, condensers, variational `(L, p)`-capacities,
nonlinear `p`-capacities, and all eight capacity Propositions (Propositions 1--8) of
`arXiv:2106.08866v1`.

## Main declarations

* `Papers.arxiv_2106_08866.IsLocLipschitz`: locally Lipschitz functions
  `\mathrm{Lip}_{\mathrm{loc}}(\mathbb{R}^n)`.
* `Papers.arxiv_2106_08866.IsCondenser`: condensers
  `(\mathcal{D}, \mathcal{G}; \mathbb{R}^n)` consisting of two non-overlapping closed subsets
  of `\mathbb{R}^n`.
* `Papers.arxiv_2106_08866.eCondenserCap`, `Papers.arxiv_2106_08866.condenserCap`:
  variational `(L, p)`-capacity `\mathrm{cap}_{L,p}(\mathcal{D}, \mathcal{G}; \mathbb{R}^n)`.
* `Papers.arxiv_2106_08866.eLaplacianCap`, `Papers.arxiv_2106_08866.laplacianCap`:
  nonlinear `p`-capacity `\mathrm{cap}_p(\mathcal{D}, \mathcal{G}; \mathbb{R}^n)`.
* `Papers.arxiv_2106_08866.condenserCapProduct`,
  `Papers.arxiv_2106_08866.realCondenserCapProduct`:
  two-scale capacity functional `\mathfrak{C}_{L,p_1,p_2}(R)`.
* `Papers.arxiv_2106_08866.proposition_1` through `Papers.arxiv_2106_08866.proposition_8`:
  capacity comparison and decay estimates under coefficient growth bounds.

## Source correspondence

* `main.tex` (`arXiv:2106.08866v1`), Section 1 (Definitions 4--6,
  Propositions 1--2), Section 2 (Propositions 3--8), and Section 3 (proofs of Propositions 1--8).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace MatrixOrder NNReal Topology

namespace Papers.arxiv_2106_08866

/-! ### Locally Lipschitz functions and condensers -/

/-- A function `\varphi : \mathbb{R}^n \to \mathbb{R}` belongs to
`\mathrm{Lip}_{\mathrm{loc}}(\mathbb{R}^n)` if it is Lipschitz continuous on every compact subset
of `\mathbb{R}^n`. -/
@[expose] def IsLocLipschitz {n : ℕ} (φ : E n → ℝ) : Prop :=
  ∀ K : Set (E n), IsCompact K → ∃ C : ℝ≥0, LipschitzOnWith C φ K

/-- Definitional equality unfolding `IsLocLipschitz`. -/
theorem isLocLipschitz_def {n : ℕ} {φ : E n → ℝ} :
    IsLocLipschitz φ = (∀ K : Set (E n), IsCompact K → ∃ C : ℝ≥0, LipschitzOnWith C φ K) :=
  rfl

theorem isLocLipschitz_of_contDiff {n : ℕ} {φ : E n → ℝ} (hφ : ContDiff ℝ 1 φ) :
    IsLocLipschitz φ := fun K hK ↦ by
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : E n)
  have hB : IsCompact (Metric.closedBall (0 : E n) R) := isCompact_closedBall (0 : E n) R
  obtain ⟨M, hM⟩ := hB.exists_bound_of_continuousOn (hφ.continuous_fderiv (by simp)).continuousOn
  refine ⟨⟨max M 0, le_max_right M 0⟩, ?_⟩
  have hconv := (convex_closedBall (0 : E n) R).lipschitzOnWith_of_nnNorm_fderiv_le
    (C := ⟨max M 0, le_max_right M 0⟩)
    (fun x _ ↦ hφ.differentiable (by simp) x)
    (fun x hx ↦ (hM x hx).trans (le_max_left M 0))
  exact hconv.mono hKR

theorem isLocLipschitz_one_sub {n : ℕ} {φ : E n → ℝ} (hφ : IsLocLipschitz φ) :
    IsLocLipschitz (fun x ↦ 1 - φ x) := fun K hK ↦ by
  obtain ⟨C, hC⟩ := hφ K hK
  refine ⟨C, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  have heq : (1 - φ x) - (1 - φ y) = -(φ x - φ y) := by ring
  rw [Real.dist_eq, heq, abs_neg]
  exact hC.dist_le_mul x hx y hy

theorem isLocLipschitz_id (n : ℕ) : IsLocLipschitz (fun x : E n ↦ ‖x‖) := fun _ _ ↦
  ⟨1, LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ by
    simp [dist_eq_norm, abs_norm_sub_norm_le]⟩

theorem isLocLipschitz_const {n : ℕ} (c : ℝ) : IsLocLipschitz (fun _ : E n ↦ c) := fun _ _ ↦
  ⟨0, (LipschitzWith.const c).lipschitzOnWith⟩

/-- A pair `(D, G)` of subsets of `\mathbb{R}^n` is a **condenser** `(D, G; \mathbb{R}^n)` if `D`
and `G` are non-overlapping and closed in `\mathbb{R}^n`. -/
structure IsCondenser {n : ℕ} (D G : Set (E n)) : Prop where
  /-- Disjointness of `D` and `G`. -/
  disjoint : Disjoint D G
  /-- Closedness of `D` in `\mathbb{R}^n`. -/
  isClosed_D : IsClosed D
  /-- Closedness of `G` in `\mathbb{R}^n`. -/
  isClosed_G : IsClosed G

/-- Equivalence unfolding `IsCondenser`. -/
theorem isCondenser_iff {n : ℕ} {D G : Set (E n)} :
    IsCondenser D G ↔ Disjoint D G ∧ IsClosed D ∧ IsClosed G :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Definitional equality unfolding `IsCondenser`. -/
theorem isCondenser_def {n : ℕ} {D G : Set (E n)} :
    IsCondenser D G = (Disjoint D G ∧ IsClosed D ∧ IsClosed G) :=
  propext isCondenser_iff

/-- Concentric-ball condenser `(\overline{B}(0, r), \mathbb{R}^n \setminus B(0, R); \mathbb{R}^n)`
for `r < R`. -/
theorem isCondenser_concentric (n : ℕ) {r R : ℝ} (hrR : r < R) :
    IsCondenser (Metric.closedBall (0 : E n) r) (Metric.ball (0 : E n) R)ᶜ :=
  ⟨Set.disjoint_compl_right_iff_subset.2 (Metric.closedBall_subset_ball hrR),
    Metric.isClosed_closedBall, Metric.isOpen_ball.isClosed_compl⟩

/-- Admissible function for the `(L, p)`-capacity of a condenser `(D, G; \mathbb{R}^n)`:
`\varphi \in \mathrm{Lip}_{\mathrm{loc}}(\mathbb{R}^n)` satisfies `\varphi = 1` on `D`,
`\varphi = 0` on `G`, and `0 \le \varphi \le 1` in `\mathbb{R}^n`. -/
structure IsCapAdmissible {n : ℕ} (D G : Set (E n)) (φ : E n → ℝ) : Prop where
  /-- Local Lipschitz regularity `\varphi \in \mathrm{Lip}_{\mathrm{loc}}(\mathbb{R}^n)`. -/
  locLipschitz : IsLocLipschitz φ
  /-- `\varphi(x) = 1` on `D`. -/
  eq_one_on_D : ∀ x ∈ D, φ x = 1
  /-- `\varphi(x) = 0` on `G`. -/
  eq_zero_on_G : ∀ x ∈ G, φ x = 0
  /-- Lower bound `0 \le \varphi(x)` on `\mathbb{R}^n`. -/
  nonneg : ∀ x : E n, 0 ≤ φ x
  /-- Upper bound `\varphi(x) \le 1` on `\mathbb{R}^n`. -/
  le_one : ∀ x : E n, φ x ≤ 1

/-- Equivalence unfolding `IsCapAdmissible`. -/
theorem isCapAdmissible_iff {n : ℕ} {D G : Set (E n)} {φ : E n → ℝ} :
    IsCapAdmissible D G φ ↔
      IsLocLipschitz φ ∧ (∀ x ∈ D, φ x = 1) ∧ (∀ x ∈ G, φ x = 0) ∧
        (∀ x : E n, 0 ≤ φ x) ∧ (∀ x : E n, φ x ≤ 1) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Definitional equality unfolding `IsCapAdmissible`. -/
theorem isCapAdmissible_def {n : ℕ} {D G : Set (E n)} {φ : E n → ℝ} :
    IsCapAdmissible D G φ =
      (IsLocLipschitz φ ∧ (∀ x ∈ D, φ x = 1) ∧ (∀ x ∈ G, φ x = 0) ∧
        (∀ x : E n, 0 ≤ φ x) ∧ (∀ x : E n, φ x ≤ 1)) :=
  propext isCapAdmissible_iff

theorem isCapAdmissible_of_contDiff {n : ℕ} {D G : Set (E n)} {φ : E n → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hD : ∀ x ∈ D, φ x = 1) (hG : ∀ x ∈ G, φ x = 0)
    (h0 : ∀ x, 0 ≤ φ x) (h1 : ∀ x, φ x ≤ 1) :
    IsCapAdmissible D G φ :=
  ⟨isLocLipschitz_of_contDiff hφ, hD, hG, h0, h1⟩

/-- Extended nonnegative integrand `(\sum_{i,j=1}^n a_{ij}(x) \partial_i \varphi(x)
\partial_j \varphi(x))^{p/2}` for variational `(L, p)`-capacity. -/
@[expose] def capIntegrand {n : ℕ} (a : E n → Matrix (Fin n) (Fin n) ℝ)
    (p : ℝ) (φ : E n → ℝ) (x : E n) : ℝ≥0∞ :=
  ENNReal.ofReal ((energyDensity a φ x) ^ (p / 2))

/-- Definitional equality unfolding `capIntegrand`. -/
theorem capIntegrand_def {n : ℕ} (a : E n → Matrix (Fin n) (Fin n) ℝ)
    (p : ℝ) (φ : E n → ℝ) (x : E n) :
    capIntegrand a p φ x = ENNReal.ofReal ((energyDensity a φ x) ^ (p / 2)) :=
  rfl

/-- Extended nonnegative variational `(L, p)`-capacity
`\mathrm{cap}_{L,p}(D, G; \mathbb{R}^n) := \inf \int_{\mathbb{R}^n} (\sum_{i,j} a_{ij} \partial_i
\varphi \partial_j \varphi)^{p/2} dx`. -/
@[expose] def eCondenserCap {n : ℕ} (a : E n → Matrix (Fin n) (Fin n) ℝ)
    (p : ℝ) (D G : Set (E n)) : ℝ≥0∞ :=
  ⨅ (φ : E n → ℝ) (_ : IsCapAdmissible D G φ), ∫⁻ x, capIntegrand a p φ x

/-- Definitional equality unfolding `eCondenserCap`. -/
theorem eCondenserCap_def {n : ℕ} (a : E n → Matrix (Fin n) (Fin n) ℝ)
    (p : ℝ) (D G : Set (E n)) :
    eCondenserCap a p D G =
      ⨅ (φ : E n → ℝ) (_ : IsCapAdmissible D G φ), ∫⁻ x, capIntegrand a p φ x :=
  rfl

/-- Real-valued variational `(L, p)`-capacity `\mathrm{cap}_{L,p}(D, G; \mathbb{R}^n)`. -/
@[expose] def condenserCap {n : ℕ} (a : E n → Matrix (Fin n) (Fin n) ℝ)
    (p : ℝ) (D G : Set (E n)) : ℝ :=
  (eCondenserCap a p D G).toReal

/-- Definitional equality unfolding `condenserCap`. -/
theorem condenserCap_def {n : ℕ} (a : E n → Matrix (Fin n) (Fin n) ℝ)
    (p : ℝ) (D G : Set (E n)) :
    condenserCap a p D G = (eCondenserCap a p D G).toReal :=
  rfl

/-- Extended nonnegative nonlinear `p`-capacity
`\mathrm{cap}_p(D, G; \mathbb{R}^n) := \inf \int_{\mathbb{R}^n} |\nabla \varphi|^p dx`. -/
@[expose] def eLaplacianCap (n : ℕ) (p : ℝ) (D G : Set (E n)) : ℝ≥0∞ :=
  eCondenserCap (fun _ : E n ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) p D G

/-- Definitional equality unfolding `eLaplacianCap`. -/
theorem eLaplacianCap_def (n : ℕ) (p : ℝ) (D G : Set (E n)) :
    eLaplacianCap n p D G =
      eCondenserCap (fun _ : E n ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) p D G :=
  rfl

/-- Real-valued nonlinear `p`-capacity `\mathrm{cap}_p(D, G; \mathbb{R}^n)`. -/
@[expose] def laplacianCap (n : ℕ) (p : ℝ) (D G : Set (E n)) : ℝ :=
  (eLaplacianCap n p D G).toReal

/-- Definitional equality unfolding `laplacianCap`. -/
theorem laplacianCap_def (n : ℕ) (p : ℝ) (D G : Set (E n)) :
    laplacianCap n p D G = (eLaplacianCap n p D G).toReal :=
  rfl

/-- Two-scale capacity functional
`\mathfrak{C}_{L,p_1,p_2}(R) := (\mathrm{cap}_{L,p_1}(\overline{B}_R, \mathbb{R}^n \setminus B_{2R};
\mathbb{R}^n))^{1/2} (\mathrm{cap}_{L,p_2}(\overline{B}_{R/2}, \mathbb{R}^n \setminus B_R;
\mathbb{R}^n))^{1/p_2}` in `ℝ≥0∞`. -/
@[expose] def condenserCapProduct {n : ℕ} (a : E n → Matrix (Fin n) (Fin n) ℝ)
    (p₁ p₂ R : ℝ) : ℝ≥0∞ :=
  (eCondenserCap a p₁ (Metric.closedBall (0 : E n) R) (Metric.ball (0 : E n) (2 * R))ᶜ) ^
      (1 / 2 : ℝ) *
    (eCondenserCap a p₂ (Metric.closedBall (0 : E n) (R / 2)) (Metric.ball (0 : E n) R)ᶜ) ^
      (1 / p₂)

/-- Definitional equality unfolding `condenserCapProduct`. -/
theorem condenserCapProduct_def {n : ℕ} (a : E n → Matrix (Fin n) (Fin n) ℝ)
    (p₁ p₂ R : ℝ) :
    condenserCapProduct a p₁ p₂ R =
      (eCondenserCap a p₁ (Metric.closedBall (0 : E n) R) (Metric.ball (0 : E n) (2 * R))ᶜ) ^
          (1 / 2 : ℝ) *
        (eCondenserCap a p₂ (Metric.closedBall (0 : E n) (R / 2)) (Metric.ball (0 : E n) R)ᶜ) ^
          (1 / p₂) :=
  rfl

/-- Real-valued two-scale capacity functional `\mathfrak{C}_{L,p_1,p_2}(R)`. -/
@[expose] def realCondenserCapProduct {n : ℕ} (a : E n → Matrix (Fin n) (Fin n) ℝ)
    (p₁ p₂ R : ℝ) : ℝ :=
  (condenserCapProduct a p₁ p₂ R).toReal

/-- Definitional equality unfolding `realCondenserCapProduct`. -/
theorem realCondenserCapProduct_def {n : ℕ} (a : E n → Matrix (Fin n) (Fin n) ℝ)
    (p₁ p₂ R : ℝ) :
    realCondenserCapProduct a p₁ p₂ R = (condenserCapProduct a p₁ p₂ R).toReal :=
  rfl

theorem condenserCap_nonneg {n : ℕ} (a : E n → Matrix (Fin n) (Fin n) ℝ)
    (p : ℝ) (D G : Set (E n)) : 0 ≤ condenserCap a p D G :=
  ENNReal.toReal_nonneg

theorem eCondenserCap_le_eCondenserCap_of_subset {n : ℕ}
    (a : E n → Matrix (Fin n) (Fin n) ℝ) (p : ℝ) {D₁ D₂ G₁ G₂ : Set (E n)}
    (hD : D₁ ⊆ D₂) (hG : G₁ ⊆ G₂) :
    eCondenserCap a p D₁ G₁ ≤ eCondenserCap a p D₂ G₂ := by
  refine le_iInf fun φ ↦ le_iInf fun hφ ↦ ?_
  have hφ' : IsCapAdmissible D₁ G₁ φ :=
    ⟨hφ.locLipschitz, fun x hx ↦ hφ.eq_one_on_D x (hD hx),
      fun x hx ↦ hφ.eq_zero_on_G x (hG hx), hφ.nonneg, hφ.le_one⟩
  exact iInf₂_le φ hφ'

theorem condenserCap_le_condenserCap_of_subset {n : ℕ}
    (a : E n → Matrix (Fin n) (Fin n) ℝ) (p : ℝ) {D₁ D₂ G₁ G₂ : Set (E n)}
    (hD : D₁ ⊆ D₂) (hG : G₁ ⊆ G₂) (hfin : eCondenserCap a p D₂ G₂ ≠ ⊤) :
    condenserCap a p D₁ G₁ ≤ condenserCap a p D₂ G₂ :=
  ENNReal.toReal_mono hfin (eCondenserCap_le_eCondenserCap_of_subset a p hD hG)

theorem exists_seq_lt_of_liminf_lt {f : ℝ → ℝ≥0∞} {M : ℝ≥0∞}
    (h : Filter.liminf f Filter.atTop < M) :
    ∃ R : ℕ → ℝ, StrictMono R ∧ Filter.Tendsto R Filter.atTop Filter.atTop ∧
      (∀ k : ℕ, 1 ≤ R k) ∧ ∀ k : ℕ, f (R k) < M := by
  have hfreq : ∃ᶠ x in Filter.atTop, f x < M :=
    frequently_lt_of_liminf_lt (h := h)
  have hfreq_ge : ∀ N : ℝ, ∃ x : ℝ, N ≤ x ∧ f x < M := fun N ↦
    let ⟨x, hxM, hxN⟩ := (hfreq.and_eventually (eventually_ge_atTop N)).exists
    ⟨x, hxN, hxM⟩
  let step : ℕ → Σ' x : ℝ, f x < M := Nat.rec
    (⟨(hfreq_ge 1).choose, (hfreq_ge 1).choose_spec.2⟩)
    (fun _ prev ↦ ⟨(hfreq_ge (prev.1 + 1)).choose, (hfreq_ge (prev.1 + 1)).choose_spec.2⟩)
  let R : ℕ → ℝ := fun k ↦ (step k).1
  have hstep_succ : ∀ k : ℕ, R k + 1 ≤ R (k + 1) := fun k ↦
    (hfreq_ge ((step k).1 + 1)).choose_spec.1
  have hR_strict : StrictMono R := strictMono_nat_of_lt_succ fun k ↦ by linarith [hstep_succ k]
  have hR_ge : ∀ k : ℕ, (k : ℝ) + 1 ≤ R k := by
    intro k
    induction k with
    | zero => simpa [R, step] using (hfreq_ge 1).choose_spec.1
    | succ k ih => push_cast; linarith [hstep_succ k]
  refine ⟨R, hR_strict, ?_, fun k ↦ by linarith [hR_ge k], fun k ↦ (step k).2⟩
  refine tendsto_atTop_atTop.2 fun b ↦ ⟨Nat.ceil b, fun k hk ↦ ?_⟩
  have hkb : b ≤ (k : ℝ) := (Nat.le_ceil b).trans (by exact_mod_cast hk)
  linarith [hR_ge k]

/-! ### Coefficient growth condition and Propositions 1--8 -/

/-- Coefficient decay condition `\sum_{i,j=1}^n a_{ij}(x)^2 \le A R^{-2\sigma}` for all
`x \in B_R \setminus B_{R/2}` and all sufficiently large `R`, with constants `A > 0` and
`\sigma \in \mathbb{R}`. -/
@[expose] def HasCoeffDecay {n : ℕ} (a : E n → Matrix (Fin n) (Fin n) ℝ)
    (A σ : ℝ) : Prop :=
  ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
    ∀ x ∈ Metric.ball (0 : E n) R \ Metric.ball (0 : E n) (R / 2),
      ∑ i : Fin n, ∑ j : Fin n, a x i j ^ 2 ≤ A * R ^ (-2 * σ)

/-- Definitional equality unfolding `HasCoeffDecay`. -/
theorem hasCoeffDecay_def {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ} {A σ : ℝ} :
    HasCoeffDecay a A σ =
      (∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
        ∀ x ∈ Metric.ball (0 : E n) R \ Metric.ball (0 : E n) (R / 2),
          ∑ i : Fin n, ∑ j : Fin n, a x i j ^ 2 ≤ A * R ^ (-2 * σ)) :=
  rfl

private theorem energyDensity_id {n : ℕ} (φ : E n → ℝ) (x : E n) :
    energyDensity (fun _ : E n ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) φ x =
      ∑ i : Fin n, (fderiv ℝ φ x (EuclideanSpace.single i 1)) ^ 2 := by
  rw [energyDensity_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, sq]

private theorem energyDensity_le_frobenius_mul {n : ℕ} (a : E n → Matrix (Fin n) (Fin n) ℝ)
    (x : E n) (ξ : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, a x i j * ξ i * ξ j) ≤
      Real.sqrt (∑ i : Fin n, ∑ j : Fin n, a x i j ^ 2) * (∑ i : Fin n, ξ i ^ 2) := by
  have hX0 : 0 ≤ ∑ i : Fin n, ξ i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hA0 : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, a x i j ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  rw [← Real.sqrt_sq hX0, ← Real.sqrt_mul hA0]
  refine Real.le_sqrt_of_sq_le ?_
  have hpair : (∑ i : Fin n, ∑ j : Fin n, a x i j * ξ i * ξ j) ^ 2 =
      (∑ p : Fin n × Fin n, a x p.1 p.2 * (ξ p.1 * ξ p.2)) ^ 2 := by
    rw [Fintype.sum_prod_type' (fun i j ↦ a x i j * (ξ i * ξ j))]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n))
    (fun p ↦ a x p.1 p.2) (fun p ↦ ξ p.1 * ξ p.2)
  have hA : (∑ p : Fin n × Fin n, a x p.1 p.2 ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n, a x i j ^ 2 :=
    Fintype.sum_prod_type' (fun i j ↦ a x i j ^ 2)
  have hX : (∑ p : Fin n × Fin n, (ξ p.1 * ξ p.2) ^ 2) = (∑ i : Fin n, ξ i ^ 2) ^ 2 := by
    rw [Fintype.sum_prod_type' (fun i j ↦ (ξ i * ξ j) ^ 2), sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  rw [← hpair, hA, hX] at hcs
  exact hcs

private theorem energyDensity_nonneg_of_coeff {n : ℕ}
    {a : E n → Matrix (Fin n) (Fin n) ℝ} (ha : IsNonnegEllipticCoeff a)
    (φ : E n → ℝ) : ∀ᵐ x ∂volume, 0 ≤ energyDensity a φ x := by
  filter_upwards [ha.quadForm_nonneg] with x hx
  simpa [energyDensity_def] using
    hx ((WithLp.equiv 2 (Fin n → ℝ)).symm fun i ↦ fderiv ℝ φ x (EuclideanSpace.single i 1))

private theorem capIntegrand_eq_zero_of_eventuallyEq_const {n : ℕ}
    (a : E n → Matrix (Fin n) (Fin n) ℝ) {p : ℝ} (hp : 0 < p) {φ : E n → ℝ} {x : E n} {c : ℝ}
    (hev : φ =ᶠ[𝓝 x] fun _ ↦ c) : capIntegrand a p φ x = 0 := by
  simp [capIntegrand_def, energyDensity_def, hev.fderiv_eq, Real.zero_rpow (half_pos hp).ne']

private def cutoffFun (n : ℕ) (r R : ℝ) (x : E n) : ℝ :=
  max 0 (min 1 ((R - ‖x‖) / (R - r)))

private theorem isCapAdmissible_cutoffFun {n : ℕ} {r R : ℝ} (hrR : r < R) :
    IsCapAdmissible (Metric.closedBall (0 : E n) r) (Metric.ball (0 : E n) R)ᶜ
      (cutoffFun n r R) := by
  have hRr : 0 < R - r := sub_pos.2 hrR
  have hlip : LipschitzWith ⟨(R - r)⁻¹, inv_nonneg.2 hRr.le⟩ (cutoffFun n r R) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq]
    set u := (R - ‖x‖) / (R - r)
    set v := (R - ‖y‖) / (R - r)
    have hmin : |min (1 : ℝ) u - min (1 : ℝ) v| ≤ |u - v| := by
      rcases le_total 1 u with hu | hu <;> rcases le_total 1 v with hv | hv
      · rw [min_eq_left hu, min_eq_left hv, sub_self, abs_zero]; exact abs_nonneg _
      · rw [min_eq_left hu, min_eq_right hv, abs_of_nonneg (sub_nonneg.2 hv)]
        exact le_trans (sub_le_sub_right hu v) (le_abs_self _)
      · rw [min_eq_right hu, min_eq_left hv, abs_of_nonpos (sub_nonpos.2 hu), neg_sub]
        exact le_trans (sub_le_sub_right hv u) (abs_sub_comm u v ▸ le_abs_self _)
      · rw [min_eq_right hu, min_eq_right hv]
    have hmax : |cutoffFun n r R x - cutoffFun n r R y| ≤ |min (1 : ℝ) u - min (1 : ℝ) v| := by
      simp only [cutoffFun, u, v]
      rw [max_comm (0 : ℝ) (min 1 u), max_comm (0 : ℝ) (min 1 v)]
      exact abs_max_sub_max_le_abs (min 1 u) (min 1 v) (0 : ℝ)
    calc |cutoffFun n r R x - cutoffFun n r R y|
        ≤ |min (1 : ℝ) u - min (1 : ℝ) v| := hmax
      _ ≤ |u - v| := hmin
      _ = (R - r)⁻¹ * |‖y‖ - ‖x‖| := by
          have heq : u - v = (‖y‖ - ‖x‖) / (R - r) := by simp only [u, v]; ring
          rw [heq, abs_div, abs_of_pos hRr, div_eq_inv_mul]
      _ ≤ (R - r)⁻¹ * dist x y :=
          mul_le_mul_of_nonneg_left (dist_comm x y ▸ abs_norm_sub_norm_le y x) (inv_nonneg.2 hRr.le)
  refine ⟨fun _ _ ↦ ⟨_, hlip.lipschitzOnWith⟩, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [mem_closedBall_zero_iff] at hx
    have hge : 1 ≤ (R - ‖x‖) / (R - r) := (one_le_div hRr).2 (by linarith)
    simp [cutoffFun, min_eq_left hge]
  · intro x hx
    rw [Set.mem_compl_iff, mem_ball_zero_iff, not_lt] at hx
    have hle : (R - ‖x‖) / (R - r) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hRr.le
    simp [cutoffFun, max_eq_left (le_trans (min_le_right _ _) hle)]
  · exact fun x ↦ le_max_left _ _
  · exact fun x ↦ max_le zero_le_one (min_le_left _ _)

/-- Pointwise-bound form of the comparison between `(L, p)`-capacity and nonlinear `p`-capacity on
concentric condensers `(closedBall 0 r, (ball 0 R)ᶜ)` with `0 < r < R`. -/
theorem proposition_1_of_bound {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    (ha : IsNonnegEllipticCoeff a) {p r R M : ℝ} (hp : 0 < p) (hr : 0 < r) (hrR : r < R)
    (hM_nonneg : 0 ≤ M)
    (hM : ∀ x ∈ Metric.ball (0 : E n) R \ Metric.ball (0 : E n) r,
      ∑ i : Fin n, ∑ j : Fin n, a x i j ^ 2 ≤ M) :
    eCondenserCap a p (Metric.closedBall (0 : E n) r) (Metric.ball (0 : E n) R)ᶜ ≤
      ENNReal.ofReal (M ^ (p / 4)) *
        eLaplacianCap n p (Metric.closedBall (0 : E n) r) (Metric.ball (0 : E n) R)ᶜ := by
  have hpt : ∀ φ : E n → ℝ,
      IsCapAdmissible (Metric.closedBall (0 : E n) r) (Metric.ball (0 : E n) R)ᶜ φ →
      ∫⁻ x, capIntegrand a p φ x ≤
        ENNReal.ofReal (M ^ (p / 4)) *
          ∫⁻ x, capIntegrand (fun _ : E n ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) p φ x := by
    intro φ hφ
    have hmeas : Measurable
        (fun x ↦ capIntegrand (fun _ : E n ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) p φ x) := by
      simp only [capIntegrand_def, energyDensity_def]
      exact ENNReal.measurable_ofReal.comp
        ((Finset.measurable_sum Finset.univ fun i _ ↦
          Finset.measurable_sum Finset.univ fun j _ ↦
            ((measurable_const.mul (measurable_fderiv_apply_const ℝ φ _)).mul
              (measurable_fderiv_apply_const ℝ φ _))).pow_const _)
    rw [← lintegral_const_mul _ hmeas]
    refine lintegral_mono_ae ?_
    have hs₁ : (Metric.sphere (0 : E n) r)ᶜ ∈ ae volume :=
      compl_mem_ae_iff.2 (volume.addHaar_sphere_of_ne_zero (0 : E n) hr.ne')
    have hs₂ : (Metric.sphere (0 : E n) R)ᶜ ∈ ae volume :=
      compl_mem_ae_iff.2 (volume.addHaar_sphere_of_ne_zero (0 : E n) (hr.trans hrR).ne')
    filter_upwards [hs₁, hs₂, energyDensity_nonneg_of_coeff ha φ] with x hx_sr hx_sR hed_nonneg
    by_cases hx_ann : x ∈ Metric.ball (0 : E n) R \ Metric.ball (0 : E n) r
    · simp only [capIntegrand_def, energyDensity_id]
      have h1 : energyDensity a φ x ≤
          Real.sqrt (∑ i : Fin n, ∑ j : Fin n, a x i j ^ 2) *
            (∑ i : Fin n, (fderiv ℝ φ x (EuclideanSpace.single i 1)) ^ 2) := by
        simpa only [energyDensity_def] using
          energyDensity_le_frobenius_mul a x (fun i ↦ fderiv ℝ φ x (EuclideanSpace.single i 1))
      have h2 : Real.sqrt (∑ i : Fin n, ∑ j : Fin n, a x i j ^ 2) ≤ Real.sqrt M :=
        Real.sqrt_le_sqrt (hM x hx_ann)
      have hsum_nonneg : 0 ≤ ∑ i : Fin n, (fderiv ℝ φ x (EuclideanSpace.single i 1)) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have h3 : energyDensity a φ x ≤
          Real.sqrt M * ∑ i : Fin n, (fderiv ℝ φ x (EuclideanSpace.single i 1)) ^ 2 :=
        h1.trans (mul_le_mul_of_nonneg_right h2 hsum_nonneg)
      have hp2 : 0 ≤ p / 2 := by positivity
      have h4 : (energyDensity a φ x) ^ (p / 2) ≤
          (Real.sqrt M * ∑ i : Fin n, (fderiv ℝ φ x (EuclideanSpace.single i 1)) ^ 2) ^ (p / 2) :=
        Real.rpow_le_rpow hed_nonneg h3 hp2
      have h5 : (Real.sqrt M * ∑ i : Fin n, (fderiv ℝ φ x (EuclideanSpace.single i 1)) ^ 2) ^
          (p / 2) = M ^ (p / 4) *
            (∑ i : Fin n, (fderiv ℝ φ x (EuclideanSpace.single i 1)) ^ 2) ^ (p / 2) := by
        rw [Real.mul_rpow (Real.sqrt_nonneg M) hsum_nonneg, Real.sqrt_eq_rpow,
          ← Real.rpow_mul hM_nonneg]
        congr 2; ring
      rw [h5] at h4
      exact (ENNReal.ofReal_le_ofReal h4).trans_eq
        (ENNReal.ofReal_mul (Real.rpow_nonneg hM_nonneg _))
    · have hzero : capIntegrand a p φ x = 0 := by
        rcases lt_trichotomy ‖x‖ r with hlt_r | heq_r | hgt_r
        · exact capIntegrand_eq_zero_of_eventuallyEq_const a hp
            (Filter.eventuallyEq_iff_exists_mem.2 ⟨Metric.ball (0 : E n) r,
              Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hlt_r),
              fun y hy ↦ hφ.eq_one_on_D y (Metric.ball_subset_closedBall hy)⟩)
        · exact absurd (mem_sphere_zero_iff_norm.2 heq_r) hx_sr
        · have hge_R : R ≤ ‖x‖ := by
            by_contra hlt_R
            push Not at hlt_R
            exact hx_ann ⟨mem_ball_zero_iff.2 hlt_R, fun hy ↦ not_lt.2 hgt_r.le
              (mem_ball_zero_iff.1 hy)⟩
          have hgt_R : R < ‖x‖ := lt_of_le_of_ne hge_R
            (fun heq ↦ hx_sR (mem_sphere_zero_iff_norm.2 heq.symm))
          exact capIntegrand_eq_zero_of_eventuallyEq_const a hp
            (Filter.eventuallyEq_iff_exists_mem.2 ⟨(Metric.closedBall (0 : E n) R)ᶜ,
              Metric.isClosed_closedBall.isOpen_compl.mem_nhds
                (by simpa [mem_closedBall_zero_iff] using hgt_R),
              fun y hy ↦ hφ.eq_zero_on_G y fun hy' ↦ hy (Metric.ball_subset_closedBall hy')⟩)
      rw [hzero]; exact bot_le
  set c : ℝ≥0∞ := ENNReal.ofReal (M ^ (p / 4))
  by_cases hc0 : c = 0
  · rw [hc0, zero_mul, le_zero_iff, eCondenserCap_def]
    refine le_antisymm ?_ bot_le
    refine le_trans (iInf₂_le (cutoffFun n r R) (isCapAdmissible_cutoffFun hrR)) ?_
    simpa only [hc0, zero_mul] using hpt (cutoffFun n r R) (isCapAdmissible_cutoffFun hrR)
  · rw [mul_comm, ← ENNReal.div_le_iff hc0 ENNReal.ofReal_ne_top]
    rw [eLaplacianCap_def, eCondenserCap_def]
    refine le_iInf fun φ ↦ le_iInf fun hφ ↦ ?_
    rw [ENNReal.div_le_iff hc0 ENNReal.ofReal_ne_top, mul_comm]
    exact le_trans (iInf₂_le φ hφ) (hpt φ hφ)

/-- Comparison between `(L, p)`-capacity and nonlinear `p`-capacity for any concentric condenser
`(\overline{B}_r, \mathbb{R}^n \setminus B_R; \mathbb{R}^n)` with `0 < r < R`. -/
theorem proposition_1 {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    (ha : IsNonnegEllipticCoeff a) {p r R : ℝ} (hp : 0 < p) (hr : 0 < r) (hrR : r < R) :
    eCondenserCap a p (Metric.closedBall (0 : E n) r) (Metric.ball (0 : E n) R)ᶜ ≤
      ENNReal.ofReal ((sSup ((fun x ↦ ∑ i : Fin n, ∑ j : Fin n, a x i j ^ 2) ''
        (Metric.ball (0 : E n) R \ Metric.ball (0 : E n) r))) ^ (p / 4)) *
        eLaplacianCap n p (Metric.closedBall (0 : E n) r) (Metric.ball (0 : E n) R)ᶜ := by
  let S : Set ℝ := (fun x ↦ ∑ i : Fin n, ∑ j : Fin n, a x i j ^ 2) ''
    (Metric.ball (0 : E n) R \ Metric.ball (0 : E n) r)
  have hS_nonneg : 0 ≤ sSup S := Real.sSup_nonneg fun y ⟨x, _, hy⟩ ↦
    hy ▸ Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  obtain ⟨M₀, hM₀⟩ := ha.locallyBounded (Metric.closedBall (0 : E n) R)
    (isCompact_closedBall (0 : E n) R)
  have hS_bdd : BddAbove S := by
    refine ⟨(n : ℝ) ^ 2 * (max M₀ 0) ^ 2, fun y ⟨x, hx, hy⟩ ↦ ?_⟩
    rw [← hy]
    have hx_cb : x ∈ Metric.closedBall (0 : E n) R := Metric.ball_subset_closedBall hx.1
    calc ∑ i : Fin n, ∑ j : Fin n, a x i j ^ 2
        ≤ ∑ _i : Fin n, ∑ _j : Fin n, (max M₀ 0) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) ((hM₀ x hx_cb i j).trans (le_max_left _ _)) 2
      _ = (n : ℝ) ^ 2 * (max M₀ 0) ^ 2 := by simp; ring
  exact proposition_1_of_bound ha hp hr hrR hS_nonneg fun x hx ↦ le_csSup hS_bdd ⟨x, hx, rfl⟩

private theorem differentiableAt_norm_of_ne {n : ℕ} {x : E n} (hx : x ≠ 0) :
    DifferentiableAt ℝ (fun y : E n ↦ ‖y‖) x := by
  have h : (fun y : E n ↦ ‖y‖) = fun y ↦ Real.sqrt (‖y‖ ^ 2) := by
    ext y; exact (Real.sqrt_sq (norm_nonneg y)).symm
  rw [h]
  exact (hasStrictFDerivAt_norm_sq x).differentiableAt.sqrt
    (sq_pos_of_ne_zero (norm_ne_zero_iff.2 hx)).ne'

private theorem norm_fderiv_norm_le_clean {n : ℕ} {x : E n} (hx : x ≠ 0) :
    ‖fderiv ℝ (fun y : E n ↦ ‖y‖) x‖ ≤ 1 := by
  have h : (fun y : E n ↦ ‖y‖) = fun y ↦ Real.sqrt (‖y‖ ^ 2) := by
    ext y; exact (Real.sqrt_sq (norm_nonneg y)).symm
  have hd : HasFDerivAt (fun y : E n ↦ ‖y‖)
      ((1 / (2 * Real.sqrt (‖x‖ ^ 2))) • (2 • innerSL ℝ x)) x :=
    h ▸ (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt
      (sq_pos_of_ne_zero (norm_ne_zero_iff.2 hx)).ne'
  rw [hd.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    Real.norm_eq_abs, Real.sqrt_sq (norm_nonneg x), one_mul]
  have hcs : |⟪x, v⟫_ℝ| ≤ ‖x‖ * ‖v‖ := abs_real_inner_le_norm x v
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [abs_mul, abs_mul, abs_div, abs_one, abs_of_pos (by positivity), abs_of_pos two_pos]
  calc 1 / (2 * ‖x‖) * (2 * |⟪x, v⟫_ℝ|)
      = ‖x‖⁻¹ * |⟪x, v⟫_ℝ| := by field_simp [hx_pos.ne']
    _ ≤ ‖x‖⁻¹ * (‖x‖ * ‖v‖) := mul_le_mul_of_nonneg_left hcs (inv_nonneg.2 hx_pos.le)
    _ = ‖v‖ := by field_simp [hx_pos.ne']

private theorem energyDensity_cutoffFun_le {n : ℕ} {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∀ᵐ x ∂volume, energyDensity (fun _ : E n ↦ (1 : Matrix (Fin n) (Fin n) ℝ))
      (cutoffFun n r R) x ≤
      (Metric.closedBall (0 : E n) R).indicator (fun _ ↦ (n : ℝ) * (R - r)⁻¹ ^ 2) x := by
  have hs₁ : (Metric.sphere (0 : E n) r)ᶜ ∈ ae volume :=
    compl_mem_ae_iff.2 (volume.addHaar_sphere_of_ne_zero (0 : E n) hr.ne')
  have hs₂ : (Metric.sphere (0 : E n) R)ᶜ ∈ ae volume :=
    compl_mem_ae_iff.2 (volume.addHaar_sphere_of_ne_zero (0 : E n) (hr.trans hrR).ne')
  have hadm := isCapAdmissible_cutoffFun (n := n) hrR
  filter_upwards [hs₁, hs₂] with x hx_sr hx_sR
  rw [energyDensity_id]
  rcases lt_trichotomy ‖x‖ r with hlt_r | heq_r | hgt_r
  · have hev : cutoffFun n r R =ᶠ[𝓝 x] fun _ ↦ 1 := Filter.eventuallyEq_iff_exists_mem.2
      ⟨Metric.ball (0 : E n) r, Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hlt_r),
        fun y hy ↦ hadm.eq_one_on_D y (Metric.ball_subset_closedBall hy)⟩
    have hdf : fderiv ℝ (cutoffFun n r R) x = 0 := by rw [hev.fderiv_eq]; simp
    simp only [hdf, zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero]
    exact Set.indicator_nonneg (fun _ _ ↦ by positivity) x
  · exact absurd (mem_sphere_zero_iff_norm.2 heq_r) hx_sr
  · rcases lt_trichotomy ‖x‖ R with hlt_R | heq_R | hgt_R
    · have hx0 : x ≠ 0 := norm_pos_iff.1 (hr.trans hgt_r)
      have hRr : 0 < R - r := sub_pos.2 hrR
      let g : E n → ℝ := fun y ↦ (R - ‖y‖) / (R - r)
      have hev : cutoffFun n r R =ᶠ[𝓝 x] g := by
        refine Filter.eventuallyEq_iff_exists_mem.2
          ⟨Metric.ball (0 : E n) R \ Metric.closedBall (0 : E n) r,
            (Metric.isOpen_ball.sdiff Metric.isClosed_closedBall).mem_nhds
              ⟨mem_ball_zero_iff.2 hlt_R, by simpa [mem_closedBall_zero_iff] using hgt_r⟩,
            fun y hy ↦ ?_⟩
        have hy1 : (R - ‖y‖) / (R - r) ≤ 1 := (div_le_one hRr).2
          (by linarith [show r < ‖y‖ by simpa [mem_closedBall_zero_iff] using hy.2])
        have hy0 : 0 ≤ (R - ‖y‖) / (R - r) :=
          div_nonneg (by linarith [mem_ball_zero_iff.1 hy.1]) hRr.le
        simp [cutoffFun, g, min_eq_right hy1, max_eq_right hy0]
      have hg_norm : ‖fderiv ℝ g x‖ ≤ (R - r)⁻¹ := by
        have hderiv : fderiv ℝ g x = (-(R - r)⁻¹) • fderiv ℝ (fun y : E n ↦ ‖y‖) x := by
          have h1 : g = fun y : E n ↦ (R - r)⁻¹ * R + (-(R - r)⁻¹) * ‖y‖ := by
            ext y; ring
          rw [h1, fderiv_const_add, fderiv_const_mul (differentiableAt_norm_of_ne hx0)]
        rw [hderiv, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.2 hRr)]
        exact mul_le_of_le_one_right (inv_nonneg.2 hRr.le) (norm_fderiv_norm_le_clean hx0)
      have hcomp : ∀ i : Fin n,
          (fderiv ℝ (cutoffFun n r R) x (EuclideanSpace.single i 1)) ^ 2 ≤ (R - r)⁻¹ ^ 2 :=
        fun i ↦ by
          rw [hev.fderiv_eq, ← sq_abs]
          have hi : |fderiv ℝ g x (EuclideanSpace.single i 1)| ≤ (R - r)⁻¹ := by
            calc |fderiv ℝ g x (EuclideanSpace.single i 1)|
                ≤ ‖fderiv ℝ g x‖ * ‖EuclideanSpace.single (𝕜 := ℝ) i (1 : ℝ)‖ :=
                  ContinuousLinearMap.le_opNorm (fderiv ℝ g x) (EuclideanSpace.single i 1)
              _ ≤ (R - r)⁻¹ * 1 := mul_le_mul hg_norm (by simp [PiLp.norm_single])
                  (norm_nonneg _) (inv_nonneg.2 hRr.le)
              _ = (R - r)⁻¹ := mul_one _
          exact pow_le_pow_left₀ (abs_nonneg _) hi 2
      have hx_cb : x ∈ Metric.closedBall (0 : E n) R := mem_closedBall_zero_iff.2 hlt_R.le
      rw [Set.indicator_of_mem hx_cb]
      calc ∑ i : Fin n, (fderiv ℝ (cutoffFun n r R) x (EuclideanSpace.single i 1)) ^ 2
          ≤ ∑ _i : Fin n, (R - r)⁻¹ ^ 2 := Finset.sum_le_sum fun i _ ↦ hcomp i
        _ = (n : ℝ) * (R - r)⁻¹ ^ 2 := by simp
    · exact absurd (mem_sphere_zero_iff_norm.2 heq_R) hx_sR
    · have hev : cutoffFun n r R =ᶠ[𝓝 x] fun _ ↦ 0 := Filter.eventuallyEq_iff_exists_mem.2
        ⟨(Metric.closedBall (0 : E n) R)ᶜ,
          Metric.isClosed_closedBall.isOpen_compl.mem_nhds
            (by simpa [mem_closedBall_zero_iff] using hgt_R),
          fun y hy ↦ hadm.eq_zero_on_G y fun hy' ↦ hy (Metric.ball_subset_closedBall hy')⟩
      have hdf : fderiv ℝ (cutoffFun n r R) x = 0 := by rw [hev.fderiv_eq]; simp
      have hnot_cb : x ∉ Metric.closedBall (0 : E n) R := by
        simpa [mem_closedBall_zero_iff] using hgt_R
      rw [Set.indicator_of_notMem hnot_cb]
      simp [hdf]

/-- Sharp concentric-annulus nonlinear `p`-capacity upper bound: for every `n \ge 2`, `p > 0`, and
`R > 0`, `\mathrm{cap}_p(\overline{B}_{R/2}, \mathbb{R}^n \setminus B_R; \mathbb{R}^n) \le
(2 \sqrt{n})^p \, \mathrm{vol}(B_1) \, R^{n - p}`. -/
theorem eLaplacianCap_concentric_le_rpow (n : ℕ) {p R : ℝ}
    (hp : 0 < p) (hR : 0 < R) :
    eLaplacianCap n p (Metric.closedBall (0 : E n) (R / 2)) (Metric.ball (0 : E n) R)ᶜ ≤
      ENNReal.ofReal ((2 * Real.sqrt n) ^ p * R ^ ((n : ℝ) - p)) *
        volume (Metric.ball (0 : E n) 1) := by
  rw [eLaplacianCap_def, eCondenserCap_def]
  have hR2 : 0 < R / 2 := half_pos hR
  have hlt : R / 2 < R := half_lt_self hR
  refine le_trans (iInf₂_le (cutoffFun n (R / 2) R) (isCapAdmissible_cutoffFun hlt)) ?_
  let M : ℝ := ((2 * Real.sqrt n) ^ p) * R ^ (-p)
  have hM_nonneg : 0 ≤ M := mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (Real.rpow_nonneg hR.le _)
  have hint_le : ∫⁻ x, capIntegrand (fun _ : E n ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) p
      (cutoffFun n (R / 2) R) x ≤
      ∫⁻ x, (Metric.closedBall (0 : E n) R).indicator
        (fun _ ↦ ENNReal.ofReal M) x := by
    refine lintegral_mono_ae ?_
    filter_upwards [energyDensity_cutoffFun_le (n := n) hR2 hlt] with x hx
    by_cases hx_cb : x ∈ Metric.closedBall (0 : E n) R
    · rw [Set.indicator_of_mem hx_cb, capIntegrand_def]
      rw [Set.indicator_of_mem hx_cb] at hx
      refine ENNReal.ofReal_le_ofReal ?_
      have hbase : (n : ℝ) * (R - R / 2)⁻¹ ^ 2 = (2 * Real.sqrt n) ^ 2 * R ^ (-2 : ℝ) := by
        have hsub : R - R / 2 = R / 2 := by ring
        have hsqn : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
        have hR2' : (R / 2)⁻¹ ^ 2 = 4 * R ^ (-2 : ℝ) := by
          rw [inv_div, div_pow, Real.rpow_neg hR.le]; norm_num; ring
        rw [hsub, hR2', mul_pow, hsqn]; ring
      rw [hbase] at hx
      have hed0 : 0 ≤ energyDensity (fun _ : E n ↦ (1 : Matrix (Fin n) (Fin n) ℝ))
          (cutoffFun n (R / 2) R) x := by
        rw [energyDensity_id]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      refine (Real.rpow_le_rpow hed0 hx (by positivity)).trans_eq ?_
      have hterm1 : ((2 * Real.sqrt n) ^ 2) ^ (p / 2) = (2 * Real.sqrt n) ^ p := by
        have h2 : ((2 * Real.sqrt n) ^ 2 : ℝ) = (2 * Real.sqrt n) ^ (2 : ℝ) := by norm_num
        rw [h2, ← Real.rpow_mul (by positivity)]; congr 1; ring
      have hterm2 : (R ^ (-2 : ℝ)) ^ (p / 2) = R ^ (-p) := by
        rw [← Real.rpow_mul hR.le]; congr 1; ring
      rw [Real.mul_rpow (sq_nonneg _) (Real.rpow_nonneg hR.le _), hterm1, hterm2]
    · rw [Set.indicator_of_notMem hx_cb] at hx
      rw [Set.indicator_of_notMem hx_cb, capIntegrand_def]
      have hed0 : 0 ≤ energyDensity (fun _ : E n ↦ (1 : Matrix (Fin n) (Fin n) ℝ))
          (cutoffFun n (R / 2) R) x := by
        rw [energyDensity_id]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hed_eq : energyDensity (fun _ : E n ↦ (1 : Matrix (Fin n) (Fin n) ℝ))
          (cutoffFun n (R / 2) R) x = 0 := le_antisymm hx hed0
      simp [hed_eq, hp.ne']
  refine hint_le.trans_eq ?_
  rw [lintegral_indicator Metric.isClosed_closedBall.measurableSet, setLIntegral_const,
    volume.addHaar_closedBall (0 : E n) hR.le, finrank_euclideanSpace_fin, ← mul_assoc,
    ← ENNReal.ofReal_mul hM_nonneg]
  congr 2
  have hRn : R ^ n = R ^ (n : ℝ) := (Real.rpow_natCast R n).symm
  rw [hRn]
  dsimp only [M]
  rw [mul_assoc, ← Real.rpow_add hR]
  ring_nf

/-- Standard concentric nonlinear `p`-capacity estimate `(10)`: for `n \ge 2`, `p > 0`, and
`R \ge 1`, `\mathrm{cap}_p(\overline{B}_{R/2}, \mathbb{R}^n \setminus B_R; \mathbb{R}^n) \le
C(n, p) (1 + R^2)^{(n - p)/2}` with an explicit positive constant `C` depending only on
`n` and `p`. -/
theorem laplacianCap_concentric_le (n : ℕ) [NeZero n] {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
      eLaplacianCap n p (Metric.closedBall (0 : E n) (R / 2)) (Metric.ball (0 : E n) R)ᶜ ≤
        ENNReal.ofReal (C * (1 + R ^ 2) ^ (((n : ℝ) - p) / 2)) := by
  let V : ℝ := (volume (Metric.ball (0 : E n) 1)).toReal
  have hV_pos : 0 < V := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume (0 : E n) zero_lt_one).ne'
    measure_ball_lt_top.ne
  have hV_eq : ENNReal.ofReal V = volume (Metric.ball (0 : E n) 1) :=
    ENNReal.ofReal_toReal measure_ball_lt_top.ne
  let K : ℝ := (2 * Real.sqrt n) ^ p * V
  have hK_pos : 0 < K := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
    positivity
  let C : ℝ := max K (2 ^ ((p - n) / 2) * K)
  have hC_pos : 0 < C := lt_of_lt_of_le hK_pos (le_max_left _ _)
  refine ⟨C, hC_pos, fun R hR ↦ ?_⟩
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  refine (eLaplacianCap_concentric_le_rpow n hp hR_pos).trans ?_
  rw [← hV_eq, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hmul : (2 * Real.sqrt n) ^ p * R ^ ((n : ℝ) - p) * V = K * R ^ ((n : ℝ) - p) := by
    dsimp only [K]; ring
  rw [hmul]
  have h1R2 : 0 < 1 + R ^ 2 := by positivity
  by_cases hnp : 0 ≤ (n : ℝ) - p
  · have hpow : R ^ ((n : ℝ) - p) ≤ (1 + R ^ 2) ^ (((n : ℝ) - p) / 2) := by
      have hbase : R ^ 2 ≤ 1 + R ^ 2 := le_add_of_nonneg_left zero_le_one
      have h1 := Real.rpow_le_rpow (sq_nonneg R) hbase
        (mul_nonneg hnp (by norm_num : (0 : ℝ) ≤ 1 / 2))
      have hexp : ((n : ℝ) - p) * (1 / 2) = ((n : ℝ) - p) / 2 := by ring
      have h2 : (R ^ 2) ^ (((n : ℝ) - p) / 2) = R ^ ((n : ℝ) - p) := by
        have hsq : (R ^ 2 : ℝ) = R ^ (2 : ℝ) := by norm_num
        rw [hsq, ← Real.rpow_mul hR_pos.le]; congr 1; ring
      rwa [hexp, h2] at h1
    exact (mul_le_mul_of_nonneg_left hpow hK_pos.le).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg h1R2.le _))
  · push Not at hnp
    have hpn : 0 < (p - n) / 2 := by linarith
    have h1 : 1 + R ^ 2 ≤ 2 * R ^ 2 := by nlinarith
    have hinv : (2 * R ^ 2) ^ (((n : ℝ) - p) / 2) ≤ (1 + R ^ 2) ^ (((n : ℝ) - p) / 2) := by
      rw [show ((n : ℝ) - p) / 2 = -((p - n) / 2) by ring, Real.rpow_neg h1R2.le,
        Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos h1R2 _)
        (Real.rpow_le_rpow h1R2.le h1 hpn.le)
    have h2 : (2 * R ^ 2) ^ (((n : ℝ) - p) / 2) =
        (2 ^ ((p - n) / 2))⁻¹ * R ^ ((n : ℝ) - p) := by
      rw [Real.mul_rpow zero_le_two (sq_nonneg R)]
      have ha : (2 : ℝ) ^ (((n : ℝ) - p) / 2) = (2 ^ ((p - n) / 2))⁻¹ := by
        rw [← Real.rpow_neg zero_le_two]; congr 1; ring
      have hb : (R ^ 2) ^ (((n : ℝ) - p) / 2) = R ^ ((n : ℝ) - p) := by
        have hsq : (R ^ 2 : ℝ) = R ^ (2 : ℝ) := by norm_num
        rw [hsq, ← Real.rpow_mul hR_pos.le]; congr 1; ring
      rw [ha, hb]
    have h3 : R ^ ((n : ℝ) - p) ≤ 2 ^ ((p - n) / 2) * (1 + R ^ 2) ^ (((n : ℝ) - p) / 2) := by
      have h2pos : (0 : ℝ) < 2 ^ ((p - n) / 2) := Real.rpow_pos_of_pos zero_lt_two _
      rw [h2] at hinv
      calc R ^ ((n : ℝ) - p)
          = 2 ^ ((p - n) / 2) * ((2 ^ ((p - n) / 2))⁻¹ * R ^ ((n : ℝ) - p)) := by
              field_simp [h2pos.ne']
        _ ≤ 2 ^ ((p - n) / 2) * (1 + R ^ 2) ^ (((n : ℝ) - p) / 2) :=
              mul_le_mul_of_nonneg_left hinv h2pos.le
    calc K * R ^ ((n : ℝ) - p)
        ≤ K * (2 ^ ((p - n) / 2) * (1 + R ^ 2) ^ (((n : ℝ) - p) / 2)) :=
          mul_le_mul_of_nonneg_left h3 hK_pos.le
      _ = (2 ^ ((p - n) / 2) * K) * (1 + R ^ 2) ^ (((n : ℝ) - p) / 2) := by ring
      _ ≤ C * (1 + R ^ 2) ^ (((n : ℝ) - p) / 2) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg h1R2.le _)

/-- Asymptotic `(L, p)`-capacity decay estimate `(12)`: under coefficient decay condition `(11)`,
there exists a constant `Chat > 0` depending only on `n, p, A, \sigma` such that for any
nonnegative elliptic field `a` satisfying `HasCoeffDecay a A \sigma`, there exists `R_1 \ge 1`
with `\mathrm{cap}_{L,p}(\overline{B}_{R/2}, \mathbb{R}^n \setminus B_R; \mathbb{R}^n) \le
\hat{C} R^{(2n - p(\sigma + 2))/2}` for all `R \ge R_1`. -/
theorem proposition_2 {n : ℕ} [NeZero n] {p A σ : ℝ} (hp : 0 < p) (hA : 0 < A) :
    ∃ Chat : ℝ, 0 < Chat ∧
      ∀ {a : E n → Matrix (Fin n) (Fin n) ℝ}, IsNonnegEllipticCoeff a →
        HasCoeffDecay a A σ →
        ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R : ℝ, R₁ ≤ R →
          eCondenserCap a p (Metric.closedBall (0 : E n) (R / 2)) (Metric.ball (0 : E n) R)ᶜ ≤
            ENNReal.ofReal (Chat * R ^ ((2 * (n : ℝ) - p * (σ + 2)) / 2)) := by
  let V : ℝ := (volume (Metric.ball (0 : E n) 1)).toReal
  have hV_pos : 0 < V := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume (0 : E n) zero_lt_one).ne'
    measure_ball_lt_top.ne
  have hV_eq : ENNReal.ofReal V = volume (Metric.ball (0 : E n) 1) :=
    ENNReal.ofReal_toReal measure_ball_lt_top.ne
  let Chat : ℝ := A ^ (p / 4) * ((2 * Real.sqrt n) ^ p * V)
  have hChat_pos : 0 < Chat := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
    positivity
  refine ⟨Chat, hChat_pos, fun {a} ha hdec ↦ ?_⟩
  obtain ⟨R₀, hR₀, hbound⟩ := hdec
  refine ⟨max R₀ 1, le_max_right _ _, fun R hR ↦ ?_⟩
  have hRR₀ : R₀ ≤ R := (le_max_left R₀ 1).trans hR
  have hR1 : 1 ≤ R := (le_max_right R₀ 1).trans hR
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hprop1 := proposition_1_of_bound ha hp (half_pos hR_pos) (half_lt_self hR_pos)
    (mul_nonneg hA.le (Real.rpow_nonneg hR_pos.le _)) (hbound R hRR₀)
  have hlap := eLaplacianCap_concentric_le_rpow n hp hR_pos
  have hcomb : eCondenserCap a p (Metric.closedBall (0 : E n) (R / 2))
      (Metric.ball (0 : E n) R)ᶜ ≤
      ENNReal.ofReal ((A * R ^ (-2 * σ)) ^ (p / 4)) *
        (ENNReal.ofReal ((2 * Real.sqrt n) ^ p * R ^ ((n : ℝ) - p)) * ENNReal.ofReal V) := by
    rw [hV_eq]
    exact hprop1.trans (mul_le_mul' le_rfl hlap)
  refine hcomb.trans_eq ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (Real.rpow_nonneg hR_pos.le _)),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
  congr 1
  rw [Real.mul_rpow hA.le (Real.rpow_nonneg hR_pos.le _),
    ← Real.rpow_mul hR_pos.le]
  have hexp : R ^ ((-2 * σ) * (p / 4)) * R ^ ((n : ℝ) - p) =
      R ^ ((2 * (n : ℝ) - p * (σ + 2)) / 2) := by
    rw [← Real.rpow_add hR_pos]; congr 1; ring
  calc (A ^ (p / 4) * R ^ ((-2 * σ) * (p / 4))) *
        ((2 * Real.sqrt n) ^ p * R ^ ((n : ℝ) - p) * V)
      = (A ^ (p / 4) * ((2 * Real.sqrt n) ^ p * V)) *
          (R ^ ((-2 * σ) * (p / 4)) * R ^ ((n : ℝ) - p)) := by ring
    _ = Chat * R ^ ((2 * (n : ℝ) - p * (σ + 2)) / 2) := by rw [hexp]

private theorem liminf_cap_lt_top_of_nonpos {n : ℕ} [NeZero n]
    {a : E n → Matrix (Fin n) (Fin n) ℝ} (ha : IsNonnegEllipticCoeff a)
    {p A σ : ℝ} (hp : 0 < p) (hA : 0 < A) (hdec : HasCoeffDecay a A σ)
    (hnonpos : 2 * (n : ℝ) - p * (σ + 2) ≤ 0) :
    Filter.liminf (fun R : ℝ ↦
      eCondenserCap a p (Metric.closedBall (0 : E n) (R / 2)) (Metric.ball (0 : E n) R)ᶜ)
      Filter.atTop < ⊤ := by
  obtain ⟨Chat, _, hu⟩ := proposition_2 (n := n) (σ := σ) hp hA
  obtain ⟨R₁, hR₁, hbound⟩ := hu ha hdec
  have hev : ∀ᶠ R : ℝ in Filter.atTop,
      eCondenserCap a p (Metric.closedBall (0 : E n) (R / 2)) (Metric.ball (0 : E n) R)ᶜ ≤
        ENNReal.ofReal Chat := by
    refine eventually_atTop.2 ⟨R₁, fun R hR ↦ (hbound R hR).trans (ENNReal.ofReal_le_ofReal ?_)⟩
    have hR1 : 1 ≤ R := hR₁.trans hR
    have hpow : R ^ ((2 * (n : ℝ) - p * (σ + 2)) / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hR1
        (mul_nonpos_of_nonpos_of_nonneg hnonpos (by norm_num))
    exact mul_le_of_le_one_right (by positivity) hpow
  exact lt_of_le_of_lt
    (Filter.liminf_le_of_le ⟨0, Eventually.of_forall fun _ ↦ bot_le⟩
      fun _ hb ↦ (hb.and hev).exists.elim fun _ ⟨h1, h2⟩ ↦ h1.trans h2)
    ENNReal.ofReal_lt_top

/-- When the coefficients satisfy `(11)` with `A > 0` and `\sigma \ge n - 2`,
`\liminf_{R \to \infty} \mathrm{cap}_{L,2}(\overline{B}_{R/2}, \mathbb{R}^n \setminus B_R;
\mathbb{R}^n) < \infty`. -/
theorem proposition_3 {n : ℕ} [NeZero n] {a : E n → Matrix (Fin n) (Fin n) ℝ}
    (ha : IsNonnegEllipticCoeff a) {A σ : ℝ} (hA : 0 < A)
    (hdec : HasCoeffDecay a A σ) (hσ : (n : ℝ) - 2 ≤ σ) :
    Filter.liminf (fun R : ℝ ↦
      eCondenserCap a 2 (Metric.closedBall (0 : E n) (R / 2)) (Metric.ball (0 : E n) R)ᶜ)
      Filter.atTop < ⊤ :=
  liminf_cap_lt_top_of_nonpos ha zero_lt_two hA hdec (by linarith)

/-- When the coefficients satisfy `(11)` with `A > 0` and `n - 2 > \sigma > -2`, for every
`p \ge 2n / (\sigma + 2)`,
`\liminf_{R \to \infty} \mathrm{cap}_{L,p}(\overline{B}_{R/2}, \mathbb{R}^n \setminus B_R;
\mathbb{R}^n) < \infty`. -/
theorem proposition_4 {n : ℕ} [NeZero n] {a : E n → Matrix (Fin n) (Fin n) ℝ}
    (ha : IsNonnegEllipticCoeff a) {A σ p : ℝ} (hA : 0 < A)
    (hdec : HasCoeffDecay a A σ) (hσ : -2 < σ) (hp : 2 * (n : ℝ) / (σ + 2) ≤ p) :
    Filter.liminf (fun R : ℝ ↦
      eCondenserCap a p (Metric.closedBall (0 : E n) (R / 2)) (Metric.ball (0 : E n) R)ᶜ)
      Filter.atTop < ⊤ := by
  have hσ2 : 0 < σ + 2 := by linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hp_pos : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hnonpos : 2 * (n : ℝ) - p * (σ + 2) ≤ 0 := by
    have hmul : 2 * (n : ℝ) ≤ p * (σ + 2) := (div_le_iff₀ hσ2).1 hp
    linarith
  exact liminf_cap_lt_top_of_nonpos ha hp_pos hA hdec hnonpos

/-- Under `(11)` with `A > 0`, `-2 < \sigma < n - 2`, `q > 1`, `\nu \in (0, 1) \cap (0, q - 1)`,
and `q \le (n - \nu(\sigma + 2)) / (n - \sigma - 2)`, for `p = 2(q - \nu) / (q - 1)`,
`\liminf_{R \to \infty} \mathrm{cap}_{L,p}(\overline{B}_{R/2}, \mathbb{R}^n \setminus B_R;
\mathbb{R}^n) < \infty`. -/
theorem proposition_5 {n : ℕ} [NeZero n] {a : E n → Matrix (Fin n) (Fin n) ℝ}
    (ha : IsNonnegEllipticCoeff a) {A σ q ν : ℝ} (hA : 0 < A)
    (hdec : HasCoeffDecay a A σ) (hσ_low : -2 < σ) (hσ_high : σ < (n : ℝ) - 2)
    (_hq : 1 < q) (hν_pos : 0 < ν) (_ : ν < 1) (hν_q : ν < q - 1)
    (hq_up : q ≤ ((n : ℝ) - ν * (σ + 2)) / ((n : ℝ) - σ - 2)) :
    let p := 2 * (q - ν) / (q - 1)
    Filter.liminf (fun R : ℝ ↦
      eCondenserCap a p (Metric.closedBall (0 : E n) (R / 2)) (Metric.ball (0 : E n) R)ᶜ)
      Filter.atTop < ⊤ := by
  intro p
  have hσ2 : 0 < σ + 2 := by linarith
  have hnσ : 0 < (n : ℝ) - σ - 2 := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hq_nu : 0 < q - ν := by linarith
  have hp_ge : 2 * (n : ℝ) / (σ + 2) ≤ p := by
    dsimp only [p]
    rw [div_le_div_iff₀ hσ2 hq1]
    have hmul : q * ((n : ℝ) - σ - 2) ≤ (n : ℝ) - ν * (σ + 2) := (le_div_iff₀ hnσ).1 hq_up
    linarith
  exact proposition_4 ha hA hdec hσ_low hp_ge

private theorem liminf_capProduct_lt_top_of_nonpos {n : ℕ} [NeZero n]
    {a : E n → Matrix (Fin n) (Fin n) ℝ} (ha : IsNonnegEllipticCoeff a)
    {A σ p₁ p₂ : ℝ} (hA : 0 < A) (hdec : HasCoeffDecay a A σ)
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hnonpos : (2 * (n : ℝ) - p₁ * (σ + 2)) / 4 + (2 * (n : ℝ) - p₂ * (σ + 2)) / (2 * p₂) ≤ 0) :
    Filter.liminf (condenserCapProduct a p₁ p₂) Filter.atTop < ⊤ := by
  obtain ⟨Chat₁, hC₁_pos, hu₁⟩ := proposition_2 (n := n) (σ := σ) hp₁ hA
  obtain ⟨R₁, hR₁, hbound₁⟩ := hu₁ ha hdec
  obtain ⟨Chat₂, hC₂_pos, hu₂⟩ := proposition_2 (n := n) (σ := σ) hp₂ hA
  obtain ⟨R₂, hR₂, hbound₂⟩ := hu₂ ha hdec
  let Rstar : ℝ := max R₁ R₂
  have hRstar_ge₁ : 1 ≤ Rstar := hR₁.trans (le_max_left R₁ R₂)
  let e₁ : ℝ := (2 * (n : ℝ) - p₁ * (σ + 2)) / 2
  let e₂ : ℝ := (2 * (n : ℝ) - p₂ * (σ + 2)) / 2
  let M : ℝ := (Chat₁ * 2 ^ e₁) ^ (1 / 2 : ℝ) * Chat₂ ^ (1 / p₂)
  have hM_nonneg : 0 ≤ M := by positivity
  have hev : ∀ᶠ R : ℝ in Filter.atTop, condenserCapProduct a p₁ p₂ R ≤ ENNReal.ofReal M := by
    refine eventually_atTop.2 ⟨Rstar, fun R hR ↦ ?_⟩
    have hRR₁ : R₁ ≤ 2 * R := by linarith [le_max_left R₁ R₂]
    have hRR₂ : R₂ ≤ R := (le_max_right R₁ R₂).trans hR
    have hR1 : 1 ≤ R := hRstar_ge₁.trans hR
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
    have hb₁ : eCondenserCap a p₁ (Metric.closedBall (0 : E n) R)
        (Metric.ball (0 : E n) (2 * R))ᶜ ≤
        ENNReal.ofReal (Chat₁ * (2 * R) ^ e₁) := by
      have h2eq : (2 * R) / 2 = R := by ring
      simpa only [h2eq] using hbound₁ (2 * R) hRR₁
    have hb₂ : eCondenserCap a p₂ (Metric.closedBall (0 : E n) (R / 2))
        (Metric.ball (0 : E n) R)ᶜ ≤
        ENNReal.ofReal (Chat₂ * R ^ e₂) := hbound₂ R hRR₂
    rw [condenserCapProduct_def]
    have h1 : (eCondenserCap a p₁ (Metric.closedBall (0 : E n) R)
        (Metric.ball (0 : E n) (2 * R))ᶜ) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal ((Chat₁ * (2 * R) ^ e₁) ^ (1 / 2 : ℝ)) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg
        (mul_nonneg hC₁_pos.le (Real.rpow_nonneg (by positivity) _)) (by positivity)]
      exact ENNReal.rpow_le_rpow hb₁ (by positivity)
    have h2 : (eCondenserCap a p₂ (Metric.closedBall (0 : E n) (R / 2))
        (Metric.ball (0 : E n) R)ᶜ) ^ (1 / p₂) ≤
        ENNReal.ofReal ((Chat₂ * R ^ e₂) ^ (1 / p₂)) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg
        (mul_nonneg hC₂_pos.le (Real.rpow_nonneg hR_pos.le _)) (by positivity)]
      exact ENNReal.rpow_le_rpow hb₂ (by positivity)
    refine (mul_le_mul' h1 h2).trans ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg hC₁_pos.le
      (Real.rpow_nonneg (by positivity) _)) _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.mul_rpow zero_le_two hR_pos.le, ← mul_assoc (Chat₁),
      Real.mul_rpow (mul_nonneg hC₁_pos.le (Real.rpow_nonneg zero_le_two _))
        (Real.rpow_nonneg hR_pos.le _),
      Real.mul_rpow hC₂_pos.le (Real.rpow_nonneg hR_pos.le _),
      ← Real.rpow_mul hR_pos.le, ← Real.rpow_mul hR_pos.le]
    have hexp : R ^ (e₁ * (1 / 2)) * R ^ (e₂ * (1 / p₂)) =
        R ^ ((2 * (n : ℝ) - p₁ * (σ + 2)) / 4 + (2 * (n : ℝ) - p₂ * (σ + 2)) / (2 * p₂)) := by
      rw [← Real.rpow_add hR_pos]
      congr 1; dsimp only [e₁, e₂]; ring
    calc ((Chat₁ * 2 ^ e₁) ^ (1 / 2 : ℝ) * R ^ (e₁ * (1 / 2))) *
          (Chat₂ ^ (1 / p₂) * R ^ (e₂ * (1 / p₂)))
        = M * (R ^ (e₁ * (1 / 2)) * R ^ (e₂ * (1 / p₂))) := by dsimp only [M]; ring
      _ = M * R ^ ((2 * (n : ℝ) - p₁ * (σ + 2)) / 4 +
            (2 * (n : ℝ) - p₂ * (σ + 2)) / (2 * p₂)) := by rw [hexp]
      _ ≤ M * 1 := mul_le_mul_of_nonneg_left
            (Real.rpow_le_one_of_one_le_of_nonpos hR1 hnonpos) hM_nonneg
      _ = M := mul_one M
  exact lt_of_le_of_lt
    (Filter.liminf_le_of_le ⟨0, Eventually.of_forall fun _ ↦ bot_le⟩
      fun _ hb ↦ (hb.and hev).exists.elim fun _ ⟨h1, h2⟩ ↦ h1.trans h2)
    ENNReal.ofReal_lt_top

/-- Under `(11)` with `A > 0` and `-2 < \sigma < n - 2`, for `\nu \in (0, 1) \cap
(0, (\sigma + 2) / (n - \sigma - 2))` and `p_1 \ge 2(n - \nu(n - \sigma - 2)) / (\sigma + 2)`,
`p_2 \ge 2n / (\sigma + 2 - \nu(n - \sigma - 2))`,
`\liminf_{R \to \infty} \mathfrak{C}_{L,p_1,p_2}(R) < \infty`. -/
theorem proposition_6 {n : ℕ} [NeZero n] {a : E n → Matrix (Fin n) (Fin n) ℝ}
    (ha : IsNonnegEllipticCoeff a) {A σ ν p₁ p₂ : ℝ} (hA : 0 < A)
    (hdec : HasCoeffDecay a A σ) (hσ_low : -2 < σ) (hσ_high : σ < (n : ℝ) - 2)
    (_hν_pos : 0 < ν) (_ : ν < 1)
    (hν_up : ν < (σ + 2) / ((n : ℝ) - σ - 2))
    (hp₁ : 2 * ((n : ℝ) - ν * ((n : ℝ) - σ - 2)) / (σ + 2) ≤ p₁)
    (hp₂ : 2 * (n : ℝ) / (σ + 2 - ν * ((n : ℝ) - σ - 2)) ≤ p₂) :
    Filter.liminf (condenserCapProduct a p₁ p₂) Filter.atTop < ⊤ := by
  have hσ2 : 0 < σ + 2 := by linarith
  have hnσ : 0 < (n : ℝ) - σ - 2 := by linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hν_mul : ν * ((n : ℝ) - σ - 2) < σ + 2 := (lt_div_iff₀ hnσ).1 hν_up
  have hden₂ : 0 < σ + 2 - ν * ((n : ℝ) - σ - 2) := by linarith
  have hnum₁ : 0 < (n : ℝ) - ν * ((n : ℝ) - σ - 2) := by nlinarith
  have hp₁_pos : 0 < p₁ := lt_of_lt_of_le (by positivity) hp₁
  have hp₂_pos : 0 < p₂ := lt_of_lt_of_le (by positivity) hp₂
  have h1 : 2 * ((n : ℝ) - ν * ((n : ℝ) - σ - 2)) ≤ p₁ * (σ + 2) := (div_le_iff₀ hσ2).1 hp₁
  have h2 : 2 * (n : ℝ) ≤ p₂ * (σ + 2 - ν * ((n : ℝ) - σ - 2)) := (div_le_iff₀ hden₂).1 hp₂
  have hnonpos :
      (2 * (n : ℝ) - p₁ * (σ + 2)) / 4 + (2 * (n : ℝ) - p₂ * (σ + 2)) / (2 * p₂) ≤ 0 := by
    have ha' : (2 * (n : ℝ) - p₁ * (σ + 2)) / 4 ≤ ν * ((n : ℝ) - σ - 2) / 2 := by linarith
    have hb' :
        (2 * (n : ℝ) - p₂ * (σ + 2)) / (2 * p₂) ≤ -(ν * ((n : ℝ) - σ - 2) / 2) := by
      have hmul : 2 * (n : ℝ) - p₂ * (σ + 2) ≤ -p₂ * (ν * ((n : ℝ) - σ - 2)) := by linarith
      rw [div_le_iff₀ (by positivity)]
      calc 2 * (n : ℝ) - p₂ * (σ + 2)
          ≤ -p₂ * (ν * ((n : ℝ) - σ - 2)) := hmul
        _ = -(ν * ((n : ℝ) - σ - 2) / 2) * (2 * p₂) := by ring
    linarith
  exact liminf_capProduct_lt_top_of_nonpos ha hA hdec hp₁_pos hp₂_pos hnonpos

/-- Under `(11)` with `A > 0` and either (`-2 < \sigma < n - 2`, `1 < q \le n / (n - \sigma - 2)`,
`\nu \in (0, 1) \cap (0, q - 1)`) or (`n - 2 \le \sigma`, `q > 1`,
`\nu \in (0, 1) \cap (0, q - 1)`), for `p_1 = 2(q - \nu) / (q - 1)` and
`p_2 = 2q / (q - 1 - \nu)`, `\liminf_{R \to \infty} \mathfrak{C}_{L,p_1,p_2}(R) < \infty`. -/
theorem proposition_7 {n : ℕ} [NeZero n] {a : E n → Matrix (Fin n) (Fin n) ℝ}
    (ha : IsNonnegEllipticCoeff a) {A σ q ν : ℝ} (hA : 0 < A)
    (hdec : HasCoeffDecay a A σ)
    (hcase : (-2 < σ ∧ σ < (n : ℝ) - 2 ∧ 1 < q ∧
        q ≤ (n : ℝ) / ((n : ℝ) - σ - 2) ∧ 0 < ν ∧ ν < 1 ∧ ν < q - 1) ∨
      ((n : ℝ) - 2 ≤ σ ∧ 1 < q ∧ 0 < ν ∧ ν < 1 ∧ ν < q - 1)) :
    let p₁ := 2 * (q - ν) / (q - 1)
    let p₂ := 2 * q / (q - 1 - ν)
    Filter.liminf (condenserCapProduct a p₁ p₂) Filter.atTop < ⊤ := by
  intro p₁ p₂
  rcases hcase with ⟨hσ_low, hσ_high, hq, hq_crit, hν_pos, hν_one, hν_q⟩ |
    ⟨hσ_ge, hq, hν_pos, hν_one, hν_q⟩
  · have hnσ : 0 < (n : ℝ) - σ - 2 := by linarith
    have hq1 : 0 < q - 1 := by linarith
    have hqν : 0 < q - ν := by linarith
    have hq1ν : 0 < q - 1 - ν := by linarith
    have hp₁_pos : 0 < p₁ := by dsimp only [p₁]; positivity
    have hp₂_pos : 0 < p₂ := by dsimp only [p₂]; positivity
    have hnonpos :
        (2 * (n : ℝ) - p₁ * (σ + 2)) / 4 + (2 * (n : ℝ) - p₂ * (σ + 2)) / (2 * p₂) ≤ 0 := by
      have hid : (2 * (n : ℝ) - p₁ * (σ + 2)) / 4 + (2 * (n : ℝ) - p₂ * (σ + 2)) / (2 * p₂) =
          (2 * q - 1 - ν) * (((n : ℝ) - σ - 2) * q - (n : ℝ)) / (2 * q * (q - 1)) := by
        dsimp only [p₁, p₂]
        field_simp [hq.ne', hq1.ne']
        ring
      rw [hid]
      have hfac1 : 0 ≤ 2 * q - 1 - ν := by linarith
      have hfac2 : ((n : ℝ) - σ - 2) * q - (n : ℝ) ≤ 0 := by
        have hmul : q * ((n : ℝ) - σ - 2) ≤ (n : ℝ) := (le_div_iff₀ hnσ).1 hq_crit
        linarith
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hfac1 hfac2)
        (by positivity)
    exact liminf_capProduct_lt_top_of_nonpos ha hA hdec hp₁_pos hp₂_pos hnonpos
  · have hq1 : 0 < q - 1 := by linarith
    have hqν : 0 < q - ν := by linarith
    have hq1ν : 0 < q - 1 - ν := by linarith
    have hp₁_pos : 0 < p₁ := by dsimp only [p₁]; positivity
    have hp₂_pos : 0 < p₂ := by dsimp only [p₂]; positivity
    have hnonpos :
        (2 * (n : ℝ) - p₁ * (σ + 2)) / 4 + (2 * (n : ℝ) - p₂ * (σ + 2)) / (2 * p₂) ≤ 0 := by
      have hid : (2 * (n : ℝ) - p₁ * (σ + 2)) / 4 + (2 * (n : ℝ) - p₂ * (σ + 2)) / (2 * p₂) =
          (2 * q - 1 - ν) * (((n : ℝ) - σ - 2) * q - (n : ℝ)) / (2 * q * (q - 1)) := by
        dsimp only [p₁, p₂]
        field_simp [hq.ne', hq1.ne']
        ring
      rw [hid]
      have hfac1 : 0 ≤ 2 * q - 1 - ν := by linarith
      have hnσ0 : (n : ℝ) - σ - 2 ≤ 0 := by linarith
      have hfac2 : ((n : ℝ) - σ - 2) * q - (n : ℝ) ≤ 0 := by
        have h1 : ((n : ℝ) - σ - 2) * q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hnσ0 (by positivity)
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hfac1 hfac2)
        (by positivity)
    exact liminf_capProduct_lt_top_of_nonpos ha hA hdec hp₁_pos hp₂_pos hnonpos

/-- When the coefficients satisfy `(11)` with `A > 0` and `\sigma > -2`,
`\lim_{R \to \infty} \mathrm{cap}_{L,2}(\overline{B}_{R/2}, \mathbb{R}^n \setminus B_R;
\mathbb{R}^n) R^{-n} = 0` (and hence its `liminf` vanishes). -/
theorem proposition_8 {n : ℕ} [NeZero n] {a : E n → Matrix (Fin n) (Fin n) ℝ}
    (ha : IsNonnegEllipticCoeff a) {A σ : ℝ} (hA : 0 < A)
    (hdec : HasCoeffDecay a A σ) (hσ : -2 < σ) :
    Filter.Tendsto (fun R : ℝ ↦
      eCondenserCap a 2 (Metric.closedBall (0 : E n) (R / 2)) (Metric.ball (0 : E n) R)ᶜ *
        ENNReal.ofReal (R ^ (-(n : ℝ))))
      Filter.atTop (𝓝 0) := by
  obtain ⟨Chat, hChat_pos, hu⟩ := proposition_2 (n := n) (σ := σ) zero_lt_two hA
  obtain ⟨R₁, hR₁, hbound⟩ := hu ha hdec
  have htend : Tendsto (fun R : ℝ ↦ ENNReal.ofReal (Chat * R ^ (-(σ + 2)))) Filter.atTop
      (𝓝 (ENNReal.ofReal 0)) :=
    ENNReal.tendsto_ofReal
      (by simpa [mul_zero] using
        (tendsto_rpow_neg_atTop (show (0 : ℝ) < σ + 2 by linarith)).const_mul Chat)
  rw [ENNReal.ofReal_zero] at htend
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  refine eventually_atTop.2 ⟨R₁, fun R hR ↦ ?_⟩
  have hR1 : 1 ≤ R := hR₁.trans hR
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  refine (mul_le_mul' (hbound R hR) le_rfl).trans_eq ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg hChat_pos.le (Real.rpow_nonneg hR_pos.le _))]
  congr 1
  rw [mul_assoc, ← Real.rpow_add hR_pos]
  congr 2; ring

/-! ### Non-vacuity witnesses -/

/-- Non-vacuity witness for `IsCondenser`: concentric sets
`(\overline{B}(0, r), \mathbb{R}^n \setminus B(0, R))` form a condenser for every `0 < r < R`. -/
theorem exists_isCondenser_witness (n : ℕ) {r R : ℝ} (hrR : r < R) :
    IsCondenser (Metric.closedBall (0 : E n) r) (Metric.ball (0 : E n) R)ᶜ :=
  isCondenser_concentric n hrR

/-- Non-vacuity witness for `IsCapAdmissible`: explicit radial cutoff on the concentric-ball
condenser `(\overline{B}(0, r), \mathbb{R}^n \setminus B(0, R))` for every `r < R`. -/
theorem exists_isCapAdmissible_witness (n : ℕ) {r R : ℝ} (hrR : r < R) :
    ∃ φ : E n → ℝ,
      IsCapAdmissible (Metric.closedBall (0 : E n) r) (Metric.ball (0 : E n) R)ᶜ φ :=
  ⟨cutoffFun n r R, isCapAdmissible_cutoffFun hrR⟩

end Papers.arxiv_2106_08866
