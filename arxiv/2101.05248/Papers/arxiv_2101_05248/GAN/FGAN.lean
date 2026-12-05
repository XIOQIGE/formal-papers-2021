module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Lampros Flokas, Emmanouil-Vasileios Vlatakis-Gkaragkounis,
and Georgios Piliouras, "Solving Min-Max Optimization with Hidden Structure via
Gradient Descent Ascent", arXiv:2101.05248 (arXiv:2101.05248v1),
https://arxiv.org/abs/2101.05248. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.InformationTheory.FDivergence.Basic
public import PaperLib.Optimization.GameTheory.ZeroSum
public import TauCeti.Analysis.Convex.Conjugate
public import TauCeti.Analysis.Convex.StdSimplex

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.ConditionalExpectation.RadonNikodym
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Papers.arxiv_2101_05248.Background.ConvexMinimax
import TauCeti.Analysis.Convex.Subdifferential
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Min-Max and Max-Min Structure of $f$-GANs

Formalization of the operator-space convex-concave zero-sum game underlying $f$-GANs over a
finite outcome space $\mathcal{N}$, establishing best-response discriminators, best-response
generators, exact bridge to canonical Csiszár $f$-divergences `InformationTheory.fDiv`, and
unconstrained realizable min-max and max-min characterizations (Appendix D.1.2,
`appendix/gan_connections.tex`), under standard Lean axioms. Non-realizable $f$-GAN minimax
equilibria (Lemma 13) and the `Fin 2` squared Hellinger witness live in
`Papers.«arxiv-2101.05248».GAN.FGANNonRealizable`.

## Main declarations

* `fganSimplex`, `fganMeasure`: canonical probability simplex over $\mathcal{N}$ via
  `Convexity.StdSimplex` and associated discrete probability measure.
* `fganExt`, `fganConj`, `fganConjDom`, `fganConjReal`, `fganDiscDomain`, `fganPayoff`:
  extended integrand on $(0, \infty)$, canonical `TauCeti.fenchelConjugate` dual $f^*$,
  effective domain, real conjugate, convex discriminator domain, and zero-sum $f$-GAN payoff.
* `lemma_f_opt_d`: unique best-response discriminator $D_G^*(x) = f'(p_{\mathrm{data}}(x)/p_G(x))$
  and optimal value $\sum_x p_G(x) f(p_{\mathrm{data}}(x)/p_G(x))$.
* `lemma_f_opt_g`: best-response generators supported on `fganMaxDiscSet` maximizing $f^*(D(x))$.
* `lemma_f_opt_maxmin`: exact equality between worst-case discriminator payoff and
  `(InformationTheory.fDiv f (fganMeasure pData) (fganMeasure pG)).toReal`, plus unique
  realizable optimality of $p_{\mathrm{data}}$.
* `lemma_f_opt_minmax`: unique max-min constant discriminator $D^*(x) = f'(1)$ with game value $0$.

## Source correspondence

Anchored to `arXiv:2101.05248v1`, `appendix/gan_connections.tex` (Lemmas 9–12).

## Formalization notes

In `arXiv:2101.05248v1`, `appendix/gan_connections.tex` (proof of Lemma 12):
line 275 cites Lemma 5 instead of Lemma 10, and line 287
writes `D + f^*(D)` in place of `D - f^*(D)` in an intermediate display (the stated conclusion
$D^*(x) = f'(1)$ holds verbatim). Standing tacit regularity $f \in C^1((0, \infty))$ and full
support `pData, pG > 0` are made explicit in `lemma_f_opt_d` and `lemma_f_opt_maxmin` (and
`0 < pData x` in `lemma_f_opt_minmax`).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2101_05248

/-! ### 1. Simplex, Fenchel Conjugate on `(0, ∞)`, and `f`-GAN Payoff -/

/-- Canonical probability simplex over `𝒩` realized as the weight vectors of
`Convexity.StdSimplex ℝ 𝒩`. -/
abbrev fganSimplex (𝒩 : Type*) : Set (𝒩 → ℝ) :=
  Set.range fun s : Convexity.StdSimplex ℝ 𝒩 ↦ ⇑s.weights

/-- Characterization of membership in `fganSimplex 𝒩` over a `Fintype`. -/
theorem mem_fganSimplex_iff {𝒩 : Type*} [Fintype 𝒩] {p : 𝒩 → ℝ} :
    p ∈ fganSimplex 𝒩 ↔ (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1 :=
  Convexity.StdSimplex.mem_range_toFun_comp_weights_iff

/-- Convexity of `fganSimplex 𝒩`. -/
theorem convex_fganSimplex (𝒩 : Type*) : Convex ℝ (fganSimplex 𝒩) :=
  Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ 𝒩

/-- Nonemptiness of `fganSimplex 𝒩` when `𝒩` is finite and nonempty. -/
theorem nonempty_fganSimplex (𝒩 : Type*) [Finite 𝒩] [Nonempty 𝒩] :
    (fganSimplex 𝒩).Nonempty := by
  classical
  let _ := Fintype.ofFinite 𝒩
  obtain ⟨x₀⟩ := ‹Nonempty 𝒩›
  refine ⟨Pi.single x₀ 1, mem_fganSimplex_iff.mpr ⟨fun x ↦ ?_, by simp⟩⟩
  by_cases h : x = x₀ <;> simp [h]

private lemma nonempty_of_mem_fganSimplex {𝒩 : Type*} [Finite 𝒩] {p : 𝒩 → ℝ}
    (hp : p ∈ fganSimplex 𝒩) : Nonempty 𝒩 := by
  let _ := Fintype.ofFinite 𝒩
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  have hsum := (mem_fganSimplex_iff.mp hp).2
  simp at hsum

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (t : Set α) :
    (∑ i ∈ s, μ i) t = ∑ i ∈ s, μ i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, add_apply, Finset.sum_insert hi, ih]

/-- Discrete measure `∑ x, ENNReal.ofReal (p x) • Measure.dirac x` associated to `p : 𝒩 → ℝ`. -/
noncomputable def fganMeasure {𝒩 : Type*} [Fintype 𝒩] [MeasurableSpace 𝒩]
    (p : 𝒩 → ℝ) : Measure 𝒩 :=
  ∑ x, ENNReal.ofReal (p x) • Measure.dirac x

/-- Definitional formula for `fganMeasure`. -/
theorem fganMeasure_def {𝒩 : Type*} [Fintype 𝒩] [MeasurableSpace 𝒩] (p : 𝒩 → ℝ) :
    fganMeasure p = ∑ x, ENNReal.ofReal (p x) • Measure.dirac x := by
  unfold fganMeasure; rfl

@[simp]
theorem fganMeasure_singleton {𝒩 : Type*} [Fintype 𝒩] [MeasurableSpace 𝒩]
    [DiscreteMeasurableSpace 𝒩] (p : 𝒩 → ℝ) (x : 𝒩) :
    fganMeasure p {x} = ENNReal.ofReal (p x) := by
  classical
  rw [fganMeasure_def, measure_finset_sum_apply]
  have hterm : ∀ y : 𝒩,
      (ENNReal.ofReal (p y) • Measure.dirac y) ({x} : Set 𝒩) =
        if y = x then ENNReal.ofReal (p y) else 0 := fun y ↦ by
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' y (MeasurableSet.singleton x)]
    by_cases hyx : y = x
    · subst hyx; simp
    · simp [hyx]
  simp_rw [hterm]
  simp

/-- Any weight vector `p ∈ fganSimplex 𝒩` induces a probability measure `fganMeasure p`. -/
theorem isProbabilityMeasure_fganMeasure {𝒩 : Type*} [Fintype 𝒩] [MeasurableSpace 𝒩]
    {p : 𝒩 → ℝ} (hp : p ∈ fganSimplex 𝒩) :
    IsProbabilityMeasure (fganMeasure p) := by
  obtain ⟨hnn, hsum⟩ := mem_fganSimplex_iff.mp hp
  refine ⟨?_⟩
  rw [fganMeasure_def, measure_finset_sum_apply]
  have hterm : ∀ y : 𝒩,
      (ENNReal.ofReal (p y) • Measure.dirac y) Set.univ = ENNReal.ofReal (p y) := fun y ↦ by
    simp
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ hnn y), hsum, ENNReal.ofReal_one]

/-- Extended-real domain extension of `f : ℝ → ℝ` equal to `(f u : EReal)` on `(0, ∞)` and `⊤` on
`(-∞, 0]`. -/
noncomputable def fganExt (f : ℝ → ℝ) : ℝ → EReal :=
  fun u ↦ if 0 < u then (f u : EReal) else ⊤

/-- Unapplied definitional equality for `fganExt`. -/
theorem fganExt_def (f : ℝ → ℝ) :
    fganExt f = fun u ↦ if 0 < u then (f u : EReal) else ⊤ := by
  unfold fganExt; rfl

@[simp]
theorem fganExt_apply (f : ℝ → ℝ) (u : ℝ) :
    fganExt f u = if 0 < u then (f u : EReal) else ⊤ := by
  unfold fganExt; rfl

theorem fganExt_of_pos (f : ℝ → ℝ) {u : ℝ} (hu : 0 < u) :
    fganExt f u = (f u : EReal) := by
  rw [fganExt_apply, ite_eq_left_iff.mpr fun h ↦ (h hu).elim]

theorem fganExt_of_nonpos (f : ℝ → ℝ) {u : ℝ} (hu : u ≤ 0) :
    fganExt f u = ⊤ := by
  rw [fganExt_apply, ite_eq_right_iff.mpr fun h ↦ (hu.not_gt h).elim]

/-- Canonical extended-real Fenchel conjugate of `fganExt f` with respect to multiplication
`LinearMap.mul ℝ ℝ`. -/
noncomputable def fganConj (f : ℝ → ℝ) : ℝ → EReal :=
  TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fganExt f)

/-- Unapplied definitional equality for `fganConj`. -/
theorem fganConj_def (f : ℝ → ℝ) :
    fganConj f = TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fganExt f) := by
  unfold fganConj; rfl

@[simp]
theorem fganConj_apply (f : ℝ → ℝ) (v : ℝ) :
    fganConj f v = TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fganExt f) v := by
  unfold fganConj; rfl

/-- Because `fganExt f 1` is finite, `fganConj f v` is never `⊥`. -/
theorem fganConj_ne_bot (f : ℝ → ℝ) (v : ℝ) : fganConj f v ≠ ⊥ := by
  rw [fganConj_apply]
  refine TauCeti.fenchelConjugate_ne_bot (LinearMap.mul ℝ ℝ) (x := 1) ?_ v
  rw [fganExt_of_pos f one_pos]
  exact EReal.coe_ne_top _

/-- Effective domain `{v : ℝ | fganConj f v < ⊤}` of the Fenchel conjugate `fganConj f`. -/
def fganConjDom (f : ℝ → ℝ) : Set ℝ :=
  {v : ℝ | fganConj f v < ⊤}

/-- Unapplied definitional equality for `fganConjDom`. -/
theorem fganConjDom_def (f : ℝ → ℝ) :
    fganConjDom f = {v : ℝ | fganConj f v < ⊤} := by
  unfold fganConjDom; rfl

@[simp]
theorem mem_fganConjDom_iff {f : ℝ → ℝ} {v : ℝ} :
    v ∈ fganConjDom f ↔ fganConj f v < ⊤ := by
  rw [fganConjDom_def]; rfl

/-- Real-valued Fenchel conjugate `(fganConj f v).toReal`. -/
noncomputable def fganConjReal (f : ℝ → ℝ) (v : ℝ) : ℝ :=
  (fganConj f v).toReal

/-- Unapplied definitional equality for `fganConjReal`. -/
theorem fganConjReal_def (f : ℝ → ℝ) :
    fganConjReal f = fun v ↦ (fganConj f v).toReal := by
  unfold fganConjReal; rfl

@[simp]
theorem fganConjReal_apply (f : ℝ → ℝ) (v : ℝ) :
    fganConjReal f v = (fganConj f v).toReal := by
  unfold fganConjReal; rfl

/-- On `fganConjDom f`, `fganConjReal f v` coerces back to `fganConj f v` in `EReal`. -/
theorem coe_fganConjReal_of_mem {f : ℝ → ℝ} {v : ℝ} (hv : v ∈ fganConjDom f) :
    ((fganConjReal f v : ℝ) : EReal) = fganConj f v := by
  rw [fganConjReal_apply]
  exact EReal.coe_toReal (mem_fganConjDom_iff.mp hv).ne (fganConj_ne_bot f v)

/-- Characterization of `fganConjDom f` by a uniform real upper bound on `u * v - f u` over
`u > 0`. -/
theorem mem_fganConjDom_iff_exists_bound {f : ℝ → ℝ} {v : ℝ} :
    v ∈ fganConjDom f ↔ ∃ B : ℝ, ∀ u > 0, u * v - f u ≤ B := by
  constructor
  · intro hv
    refine ⟨fganConjReal f v, fun u hu ↦ ?_⟩
    have hle := TauCeti.sub_le_fenchelConjugate (B := LinearMap.mul ℝ ℝ) (fganExt f) u v
    rw [← fganConj_apply, ← coe_fganConjReal_of_mem hv, fganExt_of_pos f hu] at hle
    have hsub : ((LinearMap.mul ℝ ℝ u v : ℝ) : EReal) - (f u : EReal) =
        ((u * v - f u : ℝ) : EReal) := by
      simp [EReal.coe_sub]
    rw [hsub] at hle
    exact EReal.coe_le_coe_iff.mp hle
  · rintro ⟨B, hB⟩
    rw [mem_fganConjDom_iff, fganConj_apply]
    refine (TauCeti.fenchelConjugate_le (LinearMap.mul ℝ ℝ) fun u ↦ ?_).trans_lt
      (EReal.coe_lt_top B)
    rcases lt_or_ge 0 u with hu | hu
    · rw [fganExt_of_pos f hu]
      have hsub : ((LinearMap.mul ℝ ℝ u v : ℝ) : EReal) - (f u : EReal) =
          ((u * v - f u : ℝ) : EReal) := by
        simp [EReal.coe_sub]
      rw [hsub]
      exact EReal.coe_le_coe_iff.mpr (hB u hu)
    · rw [fganExt_of_nonpos f hu]
      simp

/-- Young–Fenchel inequality on `(0, ∞)`: for `v ∈ fganConjDom f` and `u > 0`,
`u * v - fganConjReal f v ≤ f u`. -/
theorem mul_sub_fganConjReal_le {f : ℝ → ℝ} {v : ℝ} (hv : v ∈ fganConjDom f)
    {u : ℝ} (hu : 0 < u) :
    u * v - fganConjReal f v ≤ f u := by
  have h := TauCeti.le_toReal_add_toReal_fenchelConjugate (B := LinearMap.mul ℝ ℝ)
    (f := fganExt f) (x := u) (y := v)
    (by rw [fganExt_of_pos f hu]; exact EReal.coe_ne_top _)
    (by rw [← fganConj_apply]; exact (mem_fganConjDom_iff.mp hv).ne)
  rw [fganExt_of_pos f hu, EReal.toReal_coe, ← fganConj_apply, ← fganConjReal_apply] at h
  simp only [LinearMap.mul_apply'] at h
  linarith

/-- Convexity of the effective conjugate domain `fganConjDom f`. -/
theorem convex_fganConjDom (f : ℝ → ℝ) : Convex ℝ (fganConjDom f) := by
  have hepi := TauCeti.convex_epigraph_fenchelConjugate (LinearMap.mul ℝ ℝ) (fganExt f)
  intro v₁ hv₁ v₂ hv₂ a b ha hb hab
  have hp₁ : (v₁, fganConjReal f v₁) ∈
      {p : ℝ × ℝ | TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fganExt f) p.1 ≤ p.2} := by
    change fganConj f v₁ ≤ (fganConjReal f v₁ : EReal)
    rw [coe_fganConjReal_of_mem hv₁]
  have hp₂ : (v₂, fganConjReal f v₂) ∈
      {p : ℝ × ℝ | TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fganExt f) p.1 ≤ p.2} := by
    change fganConj f v₂ ≤ (fganConjReal f v₂ : EReal)
    rw [coe_fganConjReal_of_mem hv₂]
  have hp := hepi hp₁ hp₂ ha hb hab
  change fganConj f (a • v₁ + b • v₂) ≤
      ((a • fganConjReal f v₁ + b • fganConjReal f v₂ : ℝ) : EReal) at hp
  exact mem_fganConjDom_iff.mpr (hp.trans_lt (EReal.coe_lt_top _))

/-- Convexity of `fganConjReal f` on `fganConjDom f`. -/
theorem convexOn_fganConjReal (f : ℝ → ℝ) :
    ConvexOn ℝ (fganConjDom f) (fganConjReal f) := by
  have hepi := TauCeti.convex_epigraph_fenchelConjugate (LinearMap.mul ℝ ℝ) (fganExt f)
  refine ⟨convex_fganConjDom f, fun v₁ hv₁ v₂ hv₂ a b ha hb hab ↦ ?_⟩
  have hmem : a • v₁ + b • v₂ ∈ fganConjDom f := convex_fganConjDom f hv₁ hv₂ ha hb hab
  have hp₁ : (v₁, fganConjReal f v₁) ∈
      {p : ℝ × ℝ | TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fganExt f) p.1 ≤ p.2} := by
    change fganConj f v₁ ≤ (fganConjReal f v₁ : EReal)
    rw [coe_fganConjReal_of_mem hv₁]
  have hp₂ : (v₂, fganConjReal f v₂) ∈
      {p : ℝ × ℝ | TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fganExt f) p.1 ≤ p.2} := by
    change fganConj f v₂ ≤ (fganConjReal f v₂ : EReal)
    rw [coe_fganConjReal_of_mem hv₂]
  have hp := hepi hp₁ hp₂ ha hb hab
  change fganConj f (a • v₁ + b • v₂) ≤
      ((a * fganConjReal f v₁ + b * fganConjReal f v₂ : ℝ) : EReal) at hp
  rw [← coe_fganConjReal_of_mem hmem] at hp
  exact EReal.coe_le_coe_iff.mp hp

/-- Coordinatewise feasible discriminator domain `{D : 𝒩 → ℝ | ∀ x, D x ∈ fganConjDom f}`. -/
def fganDiscDomain (f : ℝ → ℝ) (𝒩 : Type*) : Set (𝒩 → ℝ) :=
  {D | ∀ x, D x ∈ fganConjDom f}

/-- Unapplied definitional equality for `fganDiscDomain`. -/
theorem fganDiscDomain_def (f : ℝ → ℝ) (𝒩 : Type*) :
    fganDiscDomain f 𝒩 = {D | ∀ x, D x ∈ fganConjDom f} := by
  unfold fganDiscDomain; rfl

@[simp]
theorem mem_fganDiscDomain_iff {f : ℝ → ℝ} {𝒩 : Type*} {D : 𝒩 → ℝ} :
    D ∈ fganDiscDomain f 𝒩 ↔ ∀ x, D x ∈ fganConjDom f := by
  rw [fganDiscDomain_def]; rfl

/-- Convexity of `fganDiscDomain f 𝒩`. -/
theorem convex_fganDiscDomain (f : ℝ → ℝ) (𝒩 : Type*) :
    Convex ℝ (fganDiscDomain f 𝒩) := by
  intro D₁ hD₁ D₂ hD₂ a b ha hb hab
  rw [mem_fganDiscDomain_iff] at hD₁ hD₂ ⊢
  intro x
  exact convex_fganConjDom f (hD₁ x) (hD₂ x) ha hb hab

/-- Zero-sum operator-space $f$-GAN payoff
`V(G, D) = (∑ x, pData x * D x) - (∑ x, pG x * fganConjReal f (D x))`. -/
noncomputable def fganPayoff {𝒩 : Type*} [Fintype 𝒩] (f : ℝ → ℝ)
    (pData pG D : 𝒩 → ℝ) : ℝ :=
  (∑ x, pData x * D x) - ∑ x, pG x * fganConjReal f (D x)

/-- Unapplied definitional equality for `fganPayoff`. -/
theorem fganPayoff_def {𝒩 : Type*} [Fintype 𝒩] (f : ℝ → ℝ) :
    fganPayoff (𝒩 := 𝒩) f =
      fun pData pG D ↦ (∑ x, pData x * D x) - ∑ x, pG x * fganConjReal f (D x) := by
  unfold fganPayoff; rfl

@[simp]
theorem fganPayoff_apply {𝒩 : Type*} [Fintype 𝒩] (f : ℝ → ℝ)
    (pData pG D : 𝒩 → ℝ) :
    fganPayoff f pData pG D = (∑ x, pData x * D x) - ∑ x, pG x * fganConjReal f (D x) := by
  unfold fganPayoff; rfl

theorem fganPayoff_eq_sum_sub {𝒩 : Type*} [Fintype 𝒩] (f : ℝ → ℝ)
    (pData pG D : 𝒩 → ℝ) :
    fganPayoff f pData pG D = ∑ x, (pData x * D x - pG x * fganConjReal f (D x)) := by
  rw [fganPayoff_apply, ← Finset.sum_sub_distrib]

/-- Continuity of `pG ↦ fganPayoff f pData pG D` for fixed `pData` and `D`. -/
theorem continuous_fganPayoff_left {𝒩 : Type*} [Fintype 𝒩] (f : ℝ → ℝ)
    (pData D : 𝒩 → ℝ) :
    Continuous (fun pG ↦ fganPayoff f pData pG D) := by
  simp_rw [fganPayoff_apply]
  fun_prop

/-- Convexity of `pG ↦ fganPayoff f pData pG D` on any convex set `s ⊆ 𝒩 → ℝ`. -/
theorem convexOn_fganPayoff_left {𝒩 : Type*} [Fintype 𝒩] (f : ℝ → ℝ)
    (pData D : 𝒩 → ℝ) {s : Set (𝒩 → ℝ)} (hs : Convex ℝ s) :
    ConvexOn ℝ s (fun pG ↦ fganPayoff f pData pG D) := by
  refine ⟨hs, fun q₁ _ q₂ _ a b _ _ hab ↦ ?_⟩
  simp only [fganPayoff_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hlin : ∑ x, (a * q₁ x + b * q₂ x) * fganConjReal f (D x) =
      a * (∑ x, q₁ x * fganConjReal f (D x)) + b * (∑ x, q₂ x * fganConjReal f (D x)) := by
    simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hc : (a + b) * ∑ x, pData x * D x = ∑ x, pData x * D x := by rw [hab, one_mul]
  linarith

/-- Concavity of `D ↦ fganPayoff f pData pG D` on `fganDiscDomain f 𝒩` whenever `pG ≥ 0`. -/
theorem concaveOn_fganPayoff_right {𝒩 : Type*} [Fintype 𝒩] (f : ℝ → ℝ)
    (pData pG : 𝒩 → ℝ) (hpG : ∀ x, 0 ≤ pG x) :
    ConcaveOn ℝ (fganDiscDomain f 𝒩) (fganPayoff f pData pG) := by
  refine ⟨convex_fganDiscDomain f 𝒩, fun D₁ hD₁ D₂ hD₂ a b ha hb hab ↦ ?_⟩
  simp only [fganPayoff_eq_sum_sub, smul_eq_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  have hc := (convexOn_fganConjReal f).2 (hD₁ x) (hD₂ x) ha hb hab
  simp only [smul_eq_mul] at hc
  have hmul := mul_le_mul_of_nonneg_left hc (hpG x)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith

private lemma hasGradientAt_real_of_hasDerivAt {f : ℝ → ℝ} {f' u : ℝ}
    (h : HasDerivAt f f' u) : HasGradientAt f f' u := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine h.hasFDerivAt.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun t ↦ ?_
  simp [InnerProductSpace.toDual_apply_apply, mul_comm]

private lemma tangent_le_of_convexOn_Ioi {f : ℝ → ℝ} (hf_conv : ConvexOn ℝ (Set.Ioi 0) f)
    (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0)) {u u' : ℝ} (hu : 0 < u) (hu' : 0 < u') :
    f u + deriv f u * (u' - u) ≤ f u' := by
  have hg : ∀ z ∈ Set.Ioi (0 : ℝ), HasGradientAt f (deriv f z) z := fun z hz ↦
    hasGradientAt_real_of_hasDerivAt (hf_diff.differentiableAt (isOpen_Ioi.mem_nhds hz)).hasDerivAt
  have h := (convexOn_iff_tangent_le (convex_Ioi (0 : ℝ)) hg).mp hf_conv u hu u' hu'
  simpa [real_inner_eq_re_inner, mul_comm] using h

private lemma tangent_lt_of_strictConvexOn_Ioi {f : ℝ → ℝ}
    (hf_sc : StrictConvexOn ℝ (Set.Ioi 0) f) (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0))
    {u u' : ℝ} (hu : 0 < u) (hu' : 0 < u') (hne : u ≠ u') :
    f u + deriv f u * (u' - u) < f u' := by
  have hg : ∀ z ∈ Set.Ioi (0 : ℝ), HasGradientAt f (deriv f z) z := fun z hz ↦
    hasGradientAt_real_of_hasDerivAt (hf_diff.differentiableAt (isOpen_Ioi.mem_nhds hz)).hasDerivAt
  have h := (strictConvexOn_iff_tangent_lt (convex_Ioi (0 : ℝ)) hg).mp hf_sc u hu u' hu' hne
  simpa [real_inner_eq_re_inner, mul_comm] using h

private lemma deriv_mem_subdifferential_fganExt {f : ℝ → ℝ} (hf_conv : ConvexOn ℝ (Set.Ioi 0) f)
    (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0)) {u : ℝ} (hu : 0 < u) :
    deriv f u ∈ TauCeti.subdifferential (LinearMap.mul ℝ ℝ) (fganExt f) u := by
  have hite : fganExt f = fun x ↦ if x ∈ Set.Ioi (0 : ℝ) then (f x : EReal) else ⊤ := by
    ext x; simp [fganExt_apply, Set.mem_Ioi]
  rw [hite, TauCeti.mem_subdifferential_ite_iff (hx := hu)]
  intro u' hu'
  have htan := tangent_le_of_convexOn_Ioi hf_conv hf_diff hu hu'
  simp only [LinearMap.mul_apply']
  linarith

/-- **Legendre–Fenchel identity on `(0, ∞)`**: for convex differentiable `f` on `(0, ∞)` and
`u > 0`, `deriv f u ∈ fganConjDom f` and `fganConjReal f (deriv f u) = u * deriv f u - f u`. -/
theorem deriv_mem_fganConjDom_and_eq {f : ℝ → ℝ} (hf_conv : ConvexOn ℝ (Set.Ioi 0) f)
    (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0)) {u : ℝ} (hu : 0 < u) :
    deriv f u ∈ fganConjDom f ∧ fganConjReal f (deriv f u) = u * deriv f u - f u := by
  have hsub := deriv_mem_subdifferential_fganExt hf_conv hf_diff hu
  have hntop := TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential (LinearMap.mul ℝ ℝ) hsub
  have hmem : deriv f u ∈ fganConjDom f :=
    mem_fganConjDom_iff.mpr (lt_top_iff_ne_top.mpr (by rwa [fganConj_apply]))
  have heq :=
    TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential (LinearMap.mul ℝ ℝ) hsub
  rw [fganExt_of_pos f hu, EReal.toReal_coe, ← fganConj_apply, ← fganConjReal_apply] at heq
  simp only [LinearMap.mul_apply'] at heq
  exact ⟨hmem, by linarith⟩

/-- **Equality case of Young–Fenchel on `(0, ∞)`**: for convex differentiable `f` on `(0, ∞)`,
`u > 0`, and `v ∈ fganConjDom f`, `u * v - fganConjReal f v = f u` holds if and only if
`v = deriv f u`. -/
theorem mul_sub_fganConjReal_eq_iff {f : ℝ → ℝ} (hf_conv : ConvexOn ℝ (Set.Ioi 0) f)
    (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0)) {u v : ℝ} (hu : 0 < u)
    (hv : v ∈ fganConjDom f) :
    u * v - fganConjReal f v = f u ↔ v = deriv f u := by
  constructor
  · intro heq
    have hadd_ereal : fganExt f u + fganConj f v = ((LinearMap.mul ℝ ℝ u v : ℝ) : EReal) := by
      rw [fganExt_of_pos f hu, ← coe_fganConjReal_of_mem hv, ← EReal.coe_add]
      exact EReal.coe_eq_coe_iff.mpr (by simp only [LinearMap.mul_apply']; linarith)
    have hsub : v ∈ TauCeti.subdifferential (LinearMap.mul ℝ ℝ) (fganExt f) u :=
      (TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq (LinearMap.mul ℝ ℝ)).mpr
        (by simpa [fganConj_apply] using hadd_ereal)
    have hite : fganExt f = fun x ↦ if x ∈ Set.Ioi (0 : ℝ) then (f x : EReal) else ⊤ := by
      ext x; simp [fganExt_apply, Set.mem_Ioi]
    rw [hite, TauCeti.mem_subdifferential_ite_iff (hx := hu)] at hsub
    let g : ℝ → ℝ := fun z ↦ f z - (f u + (z - u) * v)
    have hloc : IsLocalMin g u := by
      refine Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hu) fun z hz ↦ ?_
      have hz_le := hsub z hz
      simp only [LinearMap.mul_apply'] at hz_le
      dsimp only [g]
      linarith
    have hderiv_g : HasDerivAt g (deriv f u - v) u := by
      have hf_u := (hf_diff.differentiableAt (isOpen_Ioi.mem_nhds hu)).hasDerivAt
      have hlin : HasDerivAt (fun z : ℝ ↦ f u + (z - u) * v) v u := by
        simpa using ((hasDerivAt_id u).sub_const u).mul_const v |>.const_add (f u)
      exact hf_u.sub hlin
    linarith [hloc.hasDerivAt_eq_zero hderiv_g]
  · rintro rfl
    linarith [(deriv_mem_fganConjDom_and_eq hf_conv hf_diff hu).2]

/-! ### 2. Best Responses, Csiszár `f`-Divergence Bridge, and Realizable Equilibria -/

/-- Optimal $f$-GAN discriminator `D_G^*(x) = deriv f (pData x / pG x)` for a fixed generator
`pG`. -/
noncomputable def fganOptDisc {𝒩 : Type*} (f : ℝ → ℝ) (pData pG : 𝒩 → ℝ) : 𝒩 → ℝ :=
  fun x ↦ deriv f (pData x / pG x)

/-- Unapplied definitional equality for `fganOptDisc`. -/
theorem fganOptDisc_def {𝒩 : Type*} (f : ℝ → ℝ) :
    fganOptDisc (𝒩 := 𝒩) f = fun pData pG x ↦ deriv f (pData x / pG x) := by
  unfold fganOptDisc; rfl

@[simp]
theorem fganOptDisc_apply {𝒩 : Type*} (f : ℝ → ℝ) (pData pG : 𝒩 → ℝ) (x : 𝒩) :
    fganOptDisc f pData pG x = deriv f (pData x / pG x) := by
  unfold fganOptDisc; rfl

/-- **Optimal discriminator for a fixed generator**: for strictly convex differentiable `f` on
`(0, ∞)` and strictly positive weights `pData, pG`, `fganOptDisc f pData pG` lies in
`fganDiscDomain f 𝒩`, uniquely maximizes `D ↦ fganPayoff f pData pG D` over `fganDiscDomain f 𝒩`,
and attains supremum `∑ x, pG x * f (pData x / pG x)`. -/
theorem lemma_f_opt_d {𝒩 : Type*} [Fintype 𝒩] {f : ℝ → ℝ}
    (hf_sc : StrictConvexOn ℝ (Set.Ioi 0) f) (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0))
    {pData pG : 𝒩 → ℝ} (hpData_pos : ∀ x, 0 < pData x) (hpG_pos : ∀ x, 0 < pG x) :
    fganOptDisc f pData pG ∈ fganDiscDomain f 𝒩 ∧
      fganPayoff f pData pG (fganOptDisc f pData pG) = ∑ x, pG x * f (pData x / pG x) ∧
      (∀ D ∈ fganDiscDomain f 𝒩,
        fganPayoff f pData pG D ≤ fganPayoff f pData pG (fganOptDisc f pData pG)) ∧
      (∀ D ∈ fganDiscDomain f 𝒩,
        (∀ D' ∈ fganDiscDomain f 𝒩, fganPayoff f pData pG D' ≤ fganPayoff f pData pG D) ↔
          D = fganOptDisc f pData pG) ∧
      sSup ((fganPayoff f pData pG) '' fganDiscDomain f 𝒩) =
        ∑ x, pG x * f (pData x / pG x) := by
  have hf_conv := hf_sc.convexOn
  have hmem : fganOptDisc f pData pG ∈ fganDiscDomain f 𝒩 := by
    rw [mem_fganDiscDomain_iff]
    intro x
    exact (deriv_mem_fganConjDom_and_eq hf_conv hf_diff
      (div_pos (hpData_pos x) (hpG_pos x))).1
  have hval : fganPayoff f pData pG (fganOptDisc f pData pG) =
      ∑ x, pG x * f (pData x / pG x) := by
    rw [fganPayoff_eq_sum_sub]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hLF := (deriv_mem_fganConjDom_and_eq hf_conv hf_diff
      (div_pos (hpData_pos x) (hpG_pos x))).2
    rw [fganOptDisc_apply, hLF]
    have hgx : pG x ≠ 0 := (hpG_pos x).ne'
    field_simp [hgx]
    ring
  have hcoord_le : ∀ (D : 𝒩 → ℝ), D ∈ fganDiscDomain f 𝒩 → ∀ x : 𝒩,
      pData x * D x - pG x * fganConjReal f (D x) ≤ pG x * f (pData x / pG x) := by
    intro D hD x
    have hyf := mul_sub_fganConjReal_le (hD x) (div_pos (hpData_pos x) (hpG_pos x))
    have hmul := mul_le_mul_of_nonneg_left hyf (hpG_pos x).le
    have hgx : pG x ≠ 0 := (hpG_pos x).ne'
    have hident : pG x * (pData x / pG x * D x - fganConjReal f (D x)) =
        pData x * D x - pG x * fganConjReal f (D x) := by
      field_simp [hgx]
    linarith
  have hle : ∀ D ∈ fganDiscDomain f 𝒩,
      fganPayoff f pData pG D ≤ fganPayoff f pData pG (fganOptDisc f pData pG) := by
    intro D hD
    rw [hval, fganPayoff_eq_sum_sub]
    exact Finset.sum_le_sum fun x _ ↦ hcoord_le D hD x
  have huniq : ∀ D ∈ fganDiscDomain f 𝒩,
      (∀ D' ∈ fganDiscDomain f 𝒩, fganPayoff f pData pG D' ≤ fganPayoff f pData pG D) ↔
        D = fganOptDisc f pData pG := by
    intro D hD
    constructor
    · intro hmax
      have heq_pay : fganPayoff f pData pG D = ∑ x, pG x * f (pData x / pG x) :=
        le_antisymm (hval ▸ hle D hD) (hval ▸ hmax _ hmem)
      rw [fganPayoff_eq_sum_sub] at heq_pay
      have hdiff0 : ∑ x, (pG x * f (pData x / pG x) -
          (pData x * D x - pG x * fganConjReal f (D x))) = 0 := by
        rw [Finset.sum_sub_distrib, heq_pay, sub_self]
      have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
        sub_nonneg.mpr (hcoord_le D hD x)).mp hdiff0
      ext x
      have hx0 := sub_eq_zero.mp (hall0 x (Finset.mem_univ x))
      have hgx : pG x ≠ 0 := (hpG_pos x).ne'
      have hyf_eq : pData x / pG x * D x - fganConjReal f (D x) = f (pData x / pG x) := by
        apply mul_left_cancel₀ hgx
        have hident : pG x * (pData x / pG x * D x - fganConjReal f (D x)) =
            pData x * D x - pG x * fganConjReal f (D x) := by
          field_simp [hgx]
        linarith
      exact (mul_sub_fganConjReal_eq_iff hf_conv hf_diff
        (div_pos (hpData_pos x) (hpG_pos x)) (hD x)).mp hyf_eq
    · rintro rfl
      exact hle
  have hsup : sSup ((fganPayoff f pData pG) '' fganDiscDomain f 𝒩) =
      ∑ x, pG x * f (pData x / pG x) := by
    rw [← hval]
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨_, _, hmem, rfl⟩ ?_
      rintro _ ⟨D, hD, rfl⟩
      exact hle D hD
    · exact le_csSup ⟨fganPayoff f pData pG (fganOptDisc f pData pG),
        by rintro _ ⟨D, hD, rfl⟩; exact hle D hD⟩ ⟨_, hmem, rfl⟩
  exact ⟨hmem, hval, hle, huniq, hsup⟩

/-- Subset of outcomes where `x ↦ fganConjReal f (D x)` attains its global maximum over `𝒩`. -/
def fganMaxDiscSet {𝒩 : Type*} (f : ℝ → ℝ) (D : 𝒩 → ℝ) : Set 𝒩 :=
  {x | ∀ x', fganConjReal f (D x') ≤ fganConjReal f (D x)}

/-- Unapplied definitional equality for `fganMaxDiscSet`. -/
theorem fganMaxDiscSet_def {𝒩 : Type*} (f : ℝ → ℝ) (D : 𝒩 → ℝ) :
    fganMaxDiscSet f D = {x | ∀ x', fganConjReal f (D x') ≤ fganConjReal f (D x)} := by
  unfold fganMaxDiscSet; rfl

@[simp]
theorem mem_fganMaxDiscSet_iff {𝒩 : Type*} {f : ℝ → ℝ} {D : 𝒩 → ℝ} {x : 𝒩} :
    x ∈ fganMaxDiscSet f D ↔ ∀ x', fganConjReal f (D x') ≤ fganConjReal f (D x) := by
  rw [fganMaxDiscSet_def]; rfl

/-- **Optimal generator for a fixed discriminator**: over a finite nonempty space `𝒩`, a
distribution `pG ∈ fganSimplex 𝒩` minimizes `q ↦ fganPayoff f pData q D` over `fganSimplex 𝒩` if
and only if `pG` is supported on `fganMaxDiscSet f D`, attaining minimum value
`(∑ x, pData x * D x) - Finset.univ.sup' Finset.univ_nonempty (fun x ↦ fganConjReal f (D x))`. -/
theorem lemma_f_opt_g {𝒩 : Type*} [Fintype 𝒩] [Nonempty 𝒩] (f : ℝ → ℝ)
    (pData D : 𝒩 → ℝ) :
    let FMax := Finset.univ.sup' Finset.univ_nonempty (fun x ↦ fganConjReal f (D x))
    (∀ q ∈ fganSimplex 𝒩, (∑ x, pData x * D x) - FMax ≤ fganPayoff f pData q D) ∧
      sInf ((fun q ↦ fganPayoff f pData q D) '' fganSimplex 𝒩) =
        (∑ x, pData x * D x) - FMax ∧
      ∀ pG ∈ fganSimplex 𝒩,
        IsMinOn (fun q ↦ fganPayoff f pData q D) (fganSimplex 𝒩) pG ↔
          ∀ x ∉ fganMaxDiscSet f D, pG x = 0 := by
  classical
  intro FMax
  have hle_FMax : ∀ x : 𝒩, fganConjReal f (D x) ≤ FMax := fun x ↦
    Finset.le_sup' (fun y ↦ fganConjReal f (D y)) (Finset.mem_univ x)
  have hmem_iff : ∀ x : 𝒩, x ∈ fganMaxDiscSet f D ↔ fganConjReal f (D x) = FMax := fun x ↦ by
    rw [mem_fganMaxDiscSet_iff]
    refine ⟨fun hx ↦ le_antisymm (hle_FMax x) (Finset.sup'_le _ _ fun x' _ ↦ hx x'),
      fun hx x' ↦ hx ▸ hle_FMax x'⟩
  have hlow : ∀ q ∈ fganSimplex 𝒩, (∑ x, pData x * D x) - FMax ≤ fganPayoff f pData q D := by
    intro q hq
    obtain ⟨hq_nn, hq_sum⟩ := mem_fganSimplex_iff.mp hq
    rw [fganPayoff_apply]
    have hsum_le : ∑ x, q x * fganConjReal f (D x) ≤ FMax := by
      calc ∑ x, q x * fganConjReal f (D x)
          ≤ ∑ x, q x * FMax :=
            Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hle_FMax x) (hq_nn x)
        _ = (∑ x, q x) * FMax := (Finset.sum_mul _ _ _).symm
        _ = FMax := by rw [hq_sum, one_mul]
    linarith
  obtain ⟨x₀, _, hx₀_eq⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun x ↦ fganConjReal f (D x))
  let q₀ : 𝒩 → ℝ := Pi.single x₀ 1
  have hq₀_mem : q₀ ∈ fganSimplex 𝒩 := by
    refine mem_fganSimplex_iff.mpr ⟨fun x ↦ ?_, by simp [q₀]⟩
    by_cases h : x = x₀ <;> simp [q₀, h]
  have hq₀_val : fganPayoff f pData q₀ D = (∑ x, pData x * D x) - FMax := by
    rw [fganPayoff_apply]
    have hsum_q₀ : ∑ x, q₀ x * fganConjReal f (D x) = FMax := by
      simp only [q₀, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      exact hx₀_eq.symm
    rw [hsum_q₀]
  have hinf : sInf ((fun q ↦ fganPayoff f pData q D) '' fganSimplex 𝒩) =
      (∑ x, pData x * D x) - FMax := by
    refine le_antisymm ?_ ?_
    · rw [← hq₀_val]
      exact csInf_le ⟨(∑ x, pData x * D x) - FMax,
        by rintro _ ⟨q, hq, rfl⟩; exact hlow q hq⟩ ⟨q₀, hq₀_mem, rfl⟩
    · refine le_csInf ⟨_, q₀, hq₀_mem, rfl⟩ ?_
      rintro _ ⟨q, hq, rfl⟩
      exact hlow q hq
  refine ⟨hlow, hinf, fun pG hpG ↦ ?_⟩
  obtain ⟨hpG_nn, hpG_sum⟩ := mem_fganSimplex_iff.mp hpG
  have hmin_iff_eq : IsMinOn (fun q ↦ fganPayoff f pData q D) (fganSimplex 𝒩) pG ↔
      fganPayoff f pData pG D = (∑ x, pData x * D x) - FMax := by
    constructor
    · intro hmin
      exact le_antisymm (hq₀_val ▸ hmin hq₀_mem) (hlow pG hpG)
    · intro heq q hq
      exact le_of_eq_of_le heq (hlow q hq)
  rw [hmin_iff_eq, fganPayoff_apply]
  have hgap_rewrite : (∑ x, pData x * D x) - (∑ x, pG x * fganConjReal f (D x)) =
      (∑ x, pData x * D x) - FMax ↔
      ∑ x, pG x * (FMax - fganConjReal f (D x)) = 0 := by
    have hexp : ∑ x, pG x * (FMax - fganConjReal f (D x)) =
        FMax - ∑ x, pG x * fganConjReal f (D x) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hpG_sum, one_mul]
    rw [hexp]
    constructor <;> intro h <;> linarith
  rw [hgap_rewrite, Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
    mul_nonneg (hpG_nn x) (sub_nonneg.mpr (hle_FMax x))]
  constructor
  · intro hall x hx_not
    rcases mul_eq_zero.mp (hall x (Finset.mem_univ x)) with h0 | hsub0
    · exact h0
    · exact (hx_not ((hmem_iff x).mpr (sub_eq_zero.mp hsub0).symm)).elim
  · intro hsupp x _
    by_cases hx : x ∈ fganMaxDiscSet f D
    · rw [(hmem_iff x).mp hx, sub_self, mul_zero]
    · rw [hsupp x hx, zero_mul]

/-- Exact discrete formula for canonical `InformationTheory.fDiv` between full-support simplex
measures. -/
theorem fDiv_fganMeasure_eq_of_pos {𝒩 : Type*} [Fintype 𝒩] [MeasurableSpace 𝒩]
    [DiscreteMeasurableSpace 𝒩] {f : ℝ → ℝ} (hf_conv : ConvexOn ℝ (Set.Ioi 0) f)
    (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0)) (hf1 : f 1 = 0)
    {pData pG : 𝒩 → ℝ} (hpData : pData ∈ fganSimplex 𝒩) (hpG : pG ∈ fganSimplex 𝒩)
    (hpData_pos : ∀ x, 0 < pData x) (hpG_pos : ∀ x, 0 < pG x) :
    InformationTheory.fDiv f (fganMeasure pData) (fganMeasure pG) =
      ENNReal.ofReal (∑ x, pG x * f (pData x / pG x)) ∧
    (InformationTheory.fDiv f (fganMeasure pData) (fganMeasure pG)).toReal =
      ∑ x, pG x * f (pData x / pG x) := by
  let μ := fganMeasure pData
  let ν := fganMeasure pG
  have hprob_μ : IsProbabilityMeasure μ := isProbabilityMeasure_fganMeasure hpData
  have hprob_ν : IsProbabilityMeasure ν := isProbabilityMeasure_fganMeasure hpG
  obtain ⟨hpD_nn, hpD_sum⟩ := mem_fganSimplex_iff.mp hpData
  obtain ⟨hpG_nn, hpG_sum⟩ := mem_fganSimplex_iff.mp hpG
  have hν_ne : ∀ x : 𝒩, ν {x} ≠ 0 := fun x ↦ by
    rw [fganMeasure_singleton]
    exact (ENNReal.ofReal_pos.mpr (hpG_pos x)).ne'
  have hμν : μ ≪ ν := TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hν_ne
  let a := deriv f 1
  have ha : ∀ t > 0, a * (t - 1) ≤ f t := fun t ht ↦ by
    have htan := tangent_le_of_convexOn_Ioi hf_conv hf_diff one_pos ht
    dsimp only [a]; linarith
  have hrn : ∀ x : 𝒩, (μ.rnDeriv ν x).toReal = pData x / pG x := fun x ↦ by
    rw [Measure.rnDeriv_eq_measure_singleton_div (hν_ne x) (measure_ne_top ν {x}),
      ENNReal.toReal_div, fganMeasure_singleton, fganMeasure_singleton,
      ENNReal.toReal_ofReal (hpD_nn x), ENNReal.toReal_ofReal (hpG_nn x)]
  have hfDiv : InformationTheory.fDiv f μ ν =
      ENNReal.ofReal (∑ x, pG x * f (pData x / pG x)) := by
    rw [InformationTheory.fDiv_eq_lintegral_of_subgrad hf_conv hf1 ha hμν, lintegral_fintype]
    have hterm : ∀ x : 𝒩,
        InformationTheory.fDivShifted f a (μ.rnDeriv ν x).toReal * ν {x} =
          ENNReal.ofReal (pG x * f (pData x / pG x) - a * (pData x - pG x)) := fun x ↦ by
      rw [hrn x, InformationTheory.fDivShifted_of_pos f a (div_pos (hpData_pos x) (hpG_pos x)),
        fganMeasure_singleton, ← ENNReal.ofReal_mul (sub_nonneg.mpr (ha _ (div_pos (hpData_pos x)
          (hpG_pos x))))]
      congr 1
      have hgx : pG x ≠ 0 := (hpG_pos x).ne'
      field_simp [hgx]
    simp_rw [hterm]
    have hnn_term : ∀ x ∈ (Finset.univ : Finset 𝒩),
        0 ≤ pG x * f (pData x / pG x) - a * (pData x - pG x) := fun x _ ↦ by
      have h := mul_le_mul_of_nonneg_left (ha _ (div_pos (hpData_pos x) (hpG_pos x))) (hpG_nn x)
      have hgx : pG x ≠ 0 := (hpG_pos x).ne'
      have hident : pG x * (a * (pData x / pG x - 1)) = a * (pData x - pG x) := by
        field_simp [hgx]
      linarith
    rw [← ENNReal.ofReal_sum_of_nonneg hnn_term]
    congr 1
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hpD_sum, hpG_sum,
      sub_self, mul_zero, sub_zero]
  have hsum_nn : 0 ≤ ∑ x, pG x * f (pData x / pG x) := by
    have hsub0 : ∑ x, a * (pData x - pG x) = 0 := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hpD_sum, hpG_sum, sub_self, mul_zero]
    rw [← hsub0]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    have h := mul_le_mul_of_nonneg_left (ha _ (div_pos (hpData_pos x) (hpG_pos x))) (hpG_nn x)
    have hgx : pG x ≠ 0 := (hpG_pos x).ne'
    have hident : pG x * (a * (pData x / pG x - 1)) = a * (pData x - pG x) := by
      field_simp [hgx]
    linarith
  exact ⟨hfDiv, by rw [hfDiv, ENNReal.toReal_ofReal hsum_nn]⟩

/-- Strict positivity of discrete `f`-divergence away from `pData` under strict convexity of `f`. -/
theorem sum_mul_f_div_nonneg_and_eq_zero_iff {𝒩 : Type*} [Fintype 𝒩] {f : ℝ → ℝ}
    (hf_sc : StrictConvexOn ℝ (Set.Ioi 0) f) (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0))
    (hf1 : f 1 = 0) {pData pG : 𝒩 → ℝ} (hpData : pData ∈ fganSimplex 𝒩)
    (hpG : pG ∈ fganSimplex 𝒩) (hpData_pos : ∀ x, 0 < pData x) (hpG_pos : ∀ x, 0 < pG x) :
    0 ≤ ∑ x, pG x * f (pData x / pG x) ∧
      (∑ x, pG x * f (pData x / pG x) = 0 ↔ pG = pData) := by
  obtain ⟨_, hpD_sum⟩ := mem_fganSimplex_iff.mp hpData
  obtain ⟨hpG_nn, hpG_sum⟩ := mem_fganSimplex_iff.mp hpG
  let a := deriv f 1
  have hcoord : ∀ x : 𝒩, a * (pData x - pG x) ≤ pG x * f (pData x / pG x) := fun x ↦ by
    have htan := tangent_le_of_convexOn_Ioi hf_sc.convexOn hf_diff one_pos
      (div_pos (hpData_pos x) (hpG_pos x))
    have h := mul_le_mul_of_nonneg_left (by dsimp only [a]; linarith :
      a * (pData x / pG x - 1) ≤ f (pData x / pG x)) (hpG_nn x)
    have hgx : pG x ≠ 0 := (hpG_pos x).ne'
    have hident : pG x * (a * (pData x / pG x - 1)) = a * (pData x - pG x) := by
      field_simp [hgx]
    linarith
  have hsum0 : ∑ x, a * (pData x - pG x) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hpD_sum, hpG_sum, sub_self, mul_zero]
  have hnn : 0 ≤ ∑ x, pG x * f (pData x / pG x) :=
    hsum0 ▸ Finset.sum_le_sum fun x _ ↦ hcoord x
  refine ⟨hnn, ?_⟩
  constructor
  · intro heq0
    by_contra hne
    have hex : ∃ x₀ : 𝒩, pG x₀ ≠ pData x₀ := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨x₀, hx₀⟩ := hex
    have hne_div : (1 : ℝ) ≠ pData x₀ / pG x₀ := by
      intro h1
      have hgx : pG x₀ ≠ 0 := (hpG_pos x₀).ne'
      exact hx₀ (by field_simp [hgx] at h1; linarith)
    have htan_lt := tangent_lt_of_strictConvexOn_Ioi hf_sc hf_diff one_pos
      (div_pos (hpData_pos x₀) (hpG_pos x₀)) hne_div
    have hstrict : a * (pData x₀ - pG x₀) < pG x₀ * f (pData x₀ / pG x₀) := by
      have h := mul_lt_mul_of_pos_left (by dsimp only [a]; linarith :
        a * (pData x₀ / pG x₀ - 1) < f (pData x₀ / pG x₀)) (hpG_pos x₀)
      have hgx : pG x₀ ≠ 0 := (hpG_pos x₀).ne'
      have hident : pG x₀ * (a * (pData x₀ / pG x₀ - 1)) = a * (pData x₀ - pG x₀) := by
        field_simp [hgx]
      linarith
    have hlt_sum := Finset.sum_lt_sum (fun x _ ↦ hcoord x) ⟨x₀, Finset.mem_univ x₀, hstrict⟩
    linarith
  · rintro rfl
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [div_self (hpData_pos x).ne', hf1, mul_zero]

/-- **Min-max generator characterization via Csiszár `f`-divergence**: for full-support simplex
distributions, the worst-case discriminator payoff equals
`(InformationTheory.fDiv f (fganMeasure pData) (fganMeasure pG)).toReal`; hence minimizing the
worst-case payoff over any family `𝒢` of positive-support distributions is equivalent to
minimizing `(InformationTheory.fDiv f (fganMeasure pData) (fganMeasure ·)).toReal`, and when
`pData ∈ 𝒢`, `pData` is the unique minimizer with value `0`. -/
theorem lemma_f_opt_maxmin {𝒩 : Type*} [Fintype 𝒩] [MeasurableSpace 𝒩]
    [DiscreteMeasurableSpace 𝒩] {f : ℝ → ℝ} (hf_sc : StrictConvexOn ℝ (Set.Ioi 0) f)
    (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0)) (hf1 : f 1 = 0)
    {pData : 𝒩 → ℝ} (hpData : pData ∈ fganSimplex 𝒩) (hpData_pos : ∀ x, 0 < pData x)
    {𝒢 : Set (𝒩 → ℝ)} (h𝒢 : ∀ q ∈ 𝒢, q ∈ fganSimplex 𝒩 ∧ ∀ x, 0 < q x) :
    (∀ q ∈ 𝒢, sSup ((fganPayoff f pData q) '' fganDiscDomain f 𝒩) =
      (InformationTheory.fDiv f (fganMeasure pData) (fganMeasure q)).toReal) ∧
    (∀ pGStar ∈ 𝒢,
      IsMinOn (fun q ↦ sSup ((fganPayoff f pData q) '' fganDiscDomain f 𝒩)) 𝒢 pGStar ↔
        IsMinOn (fun q ↦ (InformationTheory.fDiv f (fganMeasure pData) (fganMeasure q)).toReal)
          𝒢 pGStar) ∧
    (pData ∈ 𝒢 →
      sSup ((fganPayoff f pData pData) '' fganDiscDomain f 𝒩) = 0 ∧
      ∀ q ∈ 𝒢,
        IsMinOn (fun r ↦ sSup ((fganPayoff f pData r) '' fganDiscDomain f 𝒩)) 𝒢 q ↔
          q = pData) := by
  have hbridge : ∀ q ∈ 𝒢, sSup ((fganPayoff f pData q) '' fganDiscDomain f 𝒩) =
      (InformationTheory.fDiv f (fganMeasure pData) (fganMeasure q)).toReal := by
    intro q hq
    obtain ⟨hq_simp, hq_pos⟩ := h𝒢 q hq
    rw [(lemma_f_opt_d hf_sc hf_diff hpData_pos hq_pos).2.2.2.2,
      (fDiv_fganMeasure_eq_of_pos hf_sc.convexOn hf_diff hf1 hpData hq_simp hpData_pos hq_pos).2]
  refine ⟨hbridge, fun pGStar _ ↦ ?_, fun hpD_mem ↦ ?_⟩
  · simp only [IsMinOn, IsMinFilter, Filter.eventually_principal]
    exact forall₂_congr fun q hq ↦ by rw [hbridge q hq, hbridge pGStar ‹_›]
  · have hval0 : sSup ((fganPayoff f pData pData) '' fganDiscDomain f 𝒩) = 0 := by
      rw [(lemma_f_opt_d hf_sc hf_diff hpData_pos hpData_pos).2.2.2.2]
      exact (sum_mul_f_div_nonneg_and_eq_zero_iff hf_sc hf_diff hf1 hpData hpData
        hpData_pos hpData_pos).2.mpr rfl
    refine ⟨hval0, fun q hq ↦ ?_⟩
    obtain ⟨hq_simp, hq_pos⟩ := h𝒢 q hq
    have hq_sup := (lemma_f_opt_d hf_sc hf_diff hpData_pos hq_pos).2.2.2.2
    obtain ⟨hq_nn, hq_zero_iff⟩ := sum_mul_f_div_nonneg_and_eq_zero_iff hf_sc hf_diff hf1
      hpData hq_simp hpData_pos hq_pos
    constructor
    · intro hmin
      have hle0 : sSup ((fganPayoff f pData q) '' fganDiscDomain f 𝒩) ≤ 0 :=
        hval0 ▸ hmin hpD_mem
      exact hq_zero_iff.mp (le_antisymm (hq_sup ▸ hle0) hq_nn)
    · rintro rfl r hr
      obtain ⟨hr_simp, hr_pos⟩ := h𝒢 r hr
      refine le_of_eq_of_le hval0 ?_
      dsimp only
      rw [(lemma_f_opt_d hf_sc hf_diff hpData_pos hr_pos).2.2.2.2]
      exact (sum_mul_f_div_nonneg_and_eq_zero_iff hf_sc hf_diff hf1 hpData hr_simp
        hpData_pos hr_pos).1

/-- **Max-min discriminator over the full simplex**: when the generator may choose any distribution
in `fganSimplex 𝒩`, the constant discriminator `fun _ ↦ deriv f 1` belongs to `fganDiscDomain f 𝒩`
and is the unique maximizer of `D ↦ sInf ((fun pG ↦ fganPayoff f pData pG D) '' fganSimplex 𝒩)`
over `fganDiscDomain f 𝒩`, with max-min game value `0`. -/
theorem lemma_f_opt_minmax {𝒩 : Type*} [Fintype 𝒩] {f : ℝ → ℝ}
    (hf_sc : StrictConvexOn ℝ (Set.Ioi 0) f) (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0))
    (hf1 : f 1 = 0) {pData : 𝒩 → ℝ} (hpData : pData ∈ fganSimplex 𝒩)
    (hpData_pos : ∀ x, 0 < pData x) :
    let DStar : 𝒩 → ℝ := fun _ ↦ deriv f 1
    DStar ∈ fganDiscDomain f 𝒩 ∧
      sInf ((fun pG ↦ fganPayoff f pData pG DStar) '' fganSimplex 𝒩) = 0 ∧
      GameTheory.maximinValue (fganSimplex 𝒩) (fganDiscDomain f 𝒩) (fganPayoff f pData) = 0 ∧
      ∀ D ∈ fganDiscDomain f 𝒩,
        (∀ D' ∈ fganDiscDomain f 𝒩,
          sInf ((fun pG ↦ fganPayoff f pData pG D') '' fganSimplex 𝒩) ≤
            sInf ((fun pG ↦ fganPayoff f pData pG D) '' fganSimplex 𝒩)) ↔
          D = DStar := by
  have : Nonempty 𝒩 := nonempty_of_mem_fganSimplex hpData
  obtain ⟨hpD_nn, hpD_sum⟩ := mem_fganSimplex_iff.mp hpData
  intro DStar
  have hf_conv := hf_sc.convexOn
  obtain ⟨hd1_mem, hd1_eq⟩ := deriv_mem_fganConjDom_and_eq hf_conv hf_diff one_pos
  have hDStar_mem : DStar ∈ fganDiscDomain f 𝒩 := mem_fganDiscDomain_iff.mpr fun _ ↦ hd1_mem
  have hDStar_val : sInf ((fun pG ↦ fganPayoff f pData pG DStar) '' fganSimplex 𝒩) = 0 := by
    rw [(lemma_f_opt_g f pData DStar).2.1]
    have hsum_d : ∑ x, pData x * DStar x = deriv f 1 := by
      dsimp only [DStar]
      rw [← Finset.sum_mul, hpD_sum, one_mul]
    have hsup_d : Finset.univ.sup' Finset.univ_nonempty (fun x ↦ fganConjReal f (DStar x)) =
        fganConjReal f (deriv f 1) := by
      dsimp only [DStar]
      exact Finset.sup'_const Finset.univ_nonempty _
    rw [hsum_d, hsup_d, hd1_eq, hf1]
    ring
  have hbound : ∀ D ∈ fganDiscDomain f 𝒩,
      sInf ((fun pG ↦ fganPayoff f pData pG D) '' fganSimplex 𝒩) ≤ 0 ∧
        (sInf ((fun pG ↦ fganPayoff f pData pG D) '' fganSimplex 𝒩) = 0 → D = DStar) := by
    intro D hD
    obtain ⟨x_top, _, hx_top⟩ := Finset.exists_max_image Finset.univ D Finset.univ_nonempty
    let d_top := D x_top
    have hd_top_mem : d_top ∈ fganConjDom f := hD x_top
    let FMax := Finset.univ.sup' Finset.univ_nonempty (fun x ↦ fganConjReal f (D x))
    have hFMax_ge : fganConjReal f d_top ≤ FMax :=
      Finset.le_sup' (fun x ↦ fganConjReal f (D x)) (Finset.mem_univ x_top)
    have hsum_le : ∑ x, pData x * D x ≤ d_top := by
      calc ∑ x, pData x * D x
          ≤ ∑ x, pData x * d_top := Finset.sum_le_sum fun x _ ↦
            mul_le_mul_of_nonneg_left (hx_top x (Finset.mem_univ x)) (hpD_nn x)
        _ = (∑ x, pData x) * d_top := (Finset.sum_mul _ _ _).symm
        _ = d_top := by rw [hpD_sum, one_mul]
    have hyf1 : d_top - fganConjReal f d_top ≤ 0 := by
      have h := mul_sub_fganConjReal_le hd_top_mem one_pos
      rw [one_mul, hf1] at h
      exact h
    have hinf_eq := (lemma_f_opt_g f pData D).2.1
    change sInf ((fun q ↦ fganPayoff f pData q D) '' fganSimplex 𝒩) =
      (∑ x, pData x * D x) - FMax at hinf_eq
    have hle0 : sInf ((fun pG ↦ fganPayoff f pData pG D) '' fganSimplex 𝒩) ≤ 0 := by linarith
    refine ⟨hle0, fun heq0 ↦ ?_⟩
    have hyf1_eq : 1 * d_top - fganConjReal f d_top = f 1 := by linarith
    have hd_top_eq : d_top = deriv f 1 :=
      (mul_sub_fganConjReal_eq_iff hf_conv hf_diff one_pos hd_top_mem).mp hyf1_eq
    have hsum_eq : ∑ x, pData x * (d_top - D x) = 0 := by
      have hexp : ∑ x, pData x * (d_top - D x) = d_top - ∑ x, pData x * D x := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hpD_sum, one_mul]
      linarith
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
      mul_nonneg (hpD_nn x) (sub_nonneg.mpr (hx_top x (Finset.mem_univ x)))).mp hsum_eq
    ext x
    have hx0 := hall0 x (Finset.mem_univ x)
    rcases mul_eq_zero.mp hx0 with hp0 | hd0
    · exact ((hpData_pos x).ne' hp0).elim
    · have hDx : D x = d_top := (sub_eq_zero.mp hd0).symm
      rw [hDx, hd_top_eq]
  have hmaximin :
      GameTheory.maximinValue (fganSimplex 𝒩) (fganDiscDomain f 𝒩) (fganPayoff f pData) = 0 := by
    rw [GameTheory.maximinValue_def]
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨_, _, hDStar_mem, rfl⟩ ?_
      rintro _ ⟨D, hD, rfl⟩
      exact (hbound D hD).1
    · rw [← hDStar_val]
      exact le_csSup ⟨0, by rintro _ ⟨D, hD, rfl⟩; exact (hbound D hD).1⟩ ⟨DStar, hDStar_mem, rfl⟩
  refine ⟨hDStar_mem, hDStar_val, hmaximin, fun D hD ↦ ?_⟩
  constructor
  · intro hmax
    have hge0 : 0 ≤ sInf ((fun pG ↦ fganPayoff f pData pG D) '' fganSimplex 𝒩) :=
      hDStar_val ▸ hmax DStar hDStar_mem
    exact (hbound D hD).2 (le_antisymm (hbound D hD).1 hge0)
  · rintro rfl D' hD'
    rw [hDStar_val]
    exact (hbound D' hD').1

end Papers.arxiv_2101_05248
