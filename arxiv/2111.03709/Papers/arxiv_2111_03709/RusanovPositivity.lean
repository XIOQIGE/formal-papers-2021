module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erica R. Johnson, James A. Rossmanith,
   Christine Vaughan, "Positivity-Preserving Lax–Wendroff Discontinuous Galerkin Schemes for
   Quadrature-Based Moment-Closure Approximations of Kinetic Models", arXiv:2111.03709,
   https://arxiv.org/abs/2111.03709, DOI: https://doi.org/10.1007/s10915-023-02117-5. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_03709.HyQMOMHyperbolicity

/-!
# Positivity Preservation of the First-Order Rusanov Scheme for HyQMOM

Formalizes Section 5.1 (`limiters.tex:11-168`, Theorem `\ref{llf_pos}`) and Appendix Lemma
`\ref{lemma:convexity}` (`appendix.tex:312-368`) of Johnson, Rossmanith, and Vaughan
(`arXiv:2111.03709`), together with full 4-point errata disproofs and sharp repairs for both
`limiters.tex:53` (`\label{eqn:LLF_flux}`) and `limiters.tex:88-106`.

1. **Three-point convexity/concavity and `limiters.tex:88-106` errata disproofs**:
   `convexOn_three_combo` (`\label{lemma:convexity}`), `concaveOn_three_combo`, and explicit
   realizable counterexamples `counterexample_pressureOfCons_not_convex` and
   `counterexample_kurtosisOfCons_not_convex` refuting the claim in `limiters.tex:88-106` that
   pressure and modified kurtosis are convex functions of conservative moments.
2. **Spectral radius, Rusanov numerical flux, `limiters.tex:53` erratum disproof, and `(5.8)`**:
   `hyqmomSpectralRadius` (`hyqmomSpectralRadius_eq`, `hyqmomSpectralRadius_pos`,
   `abs_velocityOfCons_lt_hyqmomSpectralRadius`), `rusanovInterfaceSpeed`, repaired `rusanovFlux`,
   literal `rusanovFluxBuggy` and `rusanovSchemeStepBuggy` with 3-cell periodic disproof
   `counterexample_rusanovFluxBuggy_not_positivityPreserving`, auxiliary states `rusanovStatePlus`
   and `rusanovStateMinus`, `rusanovStepStencil`, `rusanovSchemeStep`, and the exact convex
   combination identity `rusanovStepStencil_eq_three_combo` (`\label{eqn:LLF_proof_1}`).
3. **Closed-form observables and realizability of `M^+` and `M^-`** (`limiters.tex:117-164`):
   exact identities `rusanovStatePlus_density`, `rusanovStateMinus_density`
   (`\label{eqn:LLF_rho_pos}`), `rusanovStatePlus_pressure`, `rusanovStateMinus_pressure`
   (`\label{eqn:LLF_press_pos}`), `rusanovStatePlus_kurtosis`, `rusanovStateMinus_kurtosis`
   (`\label{eqn:LLF_kurt_pos}`), and strict realizability `isRealizableCons_rusanovStatePlus`,
   `isRealizableCons_rusanovStateMinus` whenever `hyqmomSpectralRadius q ≤ lam`.
4. **Main positivity-preserving theorem and intended-domain non-vacuity**:
   `rusanovStepStencil_concave_lower_bounds`, `isRealizableCons_rusanovStepStencil`,
   `rusanovScheme_positivity_preserving` (`\label{llf_pos}`), and non-constant non-equilibrium
   3-cell witness `rusanovScheme_nonvacuous`.

## Main declarations

- `Papers.«arxiv-2111.03709».convexOn_three_combo`,
  `Papers.«arxiv-2111.03709».concaveOn_three_combo`,
  `Papers.«arxiv-2111.03709».counterexample_pressureOfCons_not_convex`,
  `Papers.«arxiv-2111.03709».counterexample_kurtosisOfCons_not_convex`.
- `Papers.«arxiv-2111.03709».hyqmomSpectralRadius`,
  `Papers.«arxiv-2111.03709».hyqmomSpectralRadius_eq`,
  `Papers.«arxiv-2111.03709».abs_hyqmomEigenvaluesCons_le_hyqmomSpectralRadius`,
  `Papers.«arxiv-2111.03709».abs_velocityOfCons_lt_hyqmomSpectralRadius`,
  `Papers.«arxiv-2111.03709».hyqmomSpectralRadius_pos`,
  `Papers.«arxiv-2111.03709».rusanovInterfaceSpeed`,
  `Papers.«arxiv-2111.03709».rusanovInterfaceSpeed_comm`,
  `Papers.«arxiv-2111.03709».rusanovFlux`, `Papers.«arxiv-2111.03709».rusanovFluxBuggy`,
  `Papers.«arxiv-2111.03709».rusanovSchemeStepBuggy`,
  `Papers.«arxiv-2111.03709».counterexample_rusanovFluxBuggy_not_positivityPreserving`,
  `Papers.«arxiv-2111.03709».rusanovStatePlus`, `Papers.«arxiv-2111.03709».rusanovStateMinus`,
  `Papers.«arxiv-2111.03709».rusanovStepStencil`, `Papers.«arxiv-2111.03709».rusanovSchemeStep`,
  `Papers.«arxiv-2111.03709».rusanovStepStencil_eq_three_combo`.
- `Papers.«arxiv-2111.03709».rusanovStatePlus_density`,
  `Papers.«arxiv-2111.03709».rusanovStateMinus_density`,
  `Papers.«arxiv-2111.03709».rusanovStatePlus_pressure`,
  `Papers.«arxiv-2111.03709».rusanovStateMinus_pressure`,
  `Papers.«arxiv-2111.03709».rusanovStatePlus_kurtosis`,
  `Papers.«arxiv-2111.03709».rusanovStateMinus_kurtosis`,
  `Papers.«arxiv-2111.03709».isRealizableCons_rusanovStatePlus`,
  `Papers.«arxiv-2111.03709».isRealizableCons_rusanovStateMinus`.
- `Papers.«arxiv-2111.03709».rusanovStepStencil_concave_lower_bounds`,
  `Papers.«arxiv-2111.03709».isRealizableCons_rusanovStepStencil`,
  `Papers.«arxiv-2111.03709».rusanovScheme_positivity_preserving`,
  `Papers.«arxiv-2111.03709».rusanovScheme_nonvacuous`.

## Source correspondence

- `appendix.tex` (`\label{lemma:convexity}`,
  `\label{eqn:appendix_convexity}`, lines 312–368):
  `Papers.«arxiv-2111.03709».convexOn_three_combo`,
  `Papers.«arxiv-2111.03709».concaveOn_three_combo`.
- `limiters.tex`:
  - Theorem `\label{llf_pos}`, `\label{eqn:LLF_pos_result}`, `\label{LLF_CFL_condition}`,
    `\label{eqn:lambda_plusminus}` (lines 16–42):
    `Papers.«arxiv-2111.03709».hyqmomSpectralRadius`,
    `Papers.«arxiv-2111.03709».rusanovInterfaceSpeed`,
    `Papers.«arxiv-2111.03709».rusanovScheme_positivity_preserving`,
    `Papers.«arxiv-2111.03709».rusanovScheme_nonvacuous`.
  - `\label{eqn:update_LLF}`, `\label{eqn:LLF_flux}`, `\label{eqn:LLF_proof_1}`–
    `\label{eqn:LLF_proof_4}` (lines 45–87): `Papers.«arxiv-2111.03709».rusanovFlux`,
    `Papers.«arxiv-2111.03709».rusanovStatePlus`, `Papers.«arxiv-2111.03709».rusanovStateMinus`,
    `Papers.«arxiv-2111.03709».rusanovStepStencil`, `Papers.«arxiv-2111.03709».rusanovSchemeStep`,
    `Papers.«arxiv-2111.03709».rusanovStepStencil_eq_three_combo`.
  - `\label{eqn:convex_functions}`, `\label{eqn:LLF_rho_pos}`, `\label{eqn:LLF_press_pos}`,
    `\label{eqn:LLF_kurt_pos}` (lines 88–165):
    `Papers.«arxiv-2111.03709».rusanovStatePlus_density`,
    `Papers.«arxiv-2111.03709».rusanovStateMinus_density`,
    `Papers.«arxiv-2111.03709».rusanovStatePlus_pressure`,
    `Papers.«arxiv-2111.03709».rusanovStateMinus_pressure`,
    `Papers.«arxiv-2111.03709».rusanovStatePlus_kurtosis`,
    `Papers.«arxiv-2111.03709».rusanovStateMinus_kurtosis`,
    `Papers.«arxiv-2111.03709».isRealizableCons_rusanovStatePlus`,
    `Papers.«arxiv-2111.03709».isRealizableCons_rusanovStateMinus`,
    `Papers.«arxiv-2111.03709».rusanovStepStencil_concave_lower_bounds`,
    `Papers.«arxiv-2111.03709».isRealizableCons_rusanovStepStencil`.

## Formalization Notes

1. **Reversed dissipation sign in `\label{eqn:LLF_flux}` (`limiters.tex:53`)**:
   - *Location*: `limiters.tex:53`,
     `\vec{\NF_{i\pm\frac{1}{2}}} = \frac{1}{2}[\vec{f}(\vec{Q_i^n})+\vec{f}(\vec{Q_{i\pm1}^n})]
     - \frac{1}{2}\lampm(\vec{Q_i^n}-\vec{Q^n_{i\pm1}})`.
   - *Counterexample*: At the right interface $i + 1/2$, subtracting
     $\frac{1}{2}\lambda_{i+1/2}(\vec{Q}_i^n - \vec{Q}_{i+1}^n)$ adds anti-diffusive jump
     $+\frac{1}{2}\lambda_{i+1/2}(\vec{Q}_{i+1}^n - \vec{Q}_i^n)$ (and fails conservation across
     interfaces). On a periodic 3-element mesh with $q = (1, 0, 1, 0, 2)$,
     $Q = (q, q, 10 q)$ (all strictly realizable with identical spectral radius $\lambda_{\max}$),
     $\Delta t = 1$, and $\Delta x = 2 \lambda_{\max}$ so the CFL ratio is $1/2 < 1$, cell $1$
     updates to $\rho_1^{n+1} = -5/4 < 0$.
   - *Lean disproof*:
     `Papers.«arxiv-2111.03709».counterexample_rusanovFluxBuggy_not_positivityPreserving`.
   - *Sharp repair*: Standard Rusanov numerical flux
     $\vec{\mathcal{F}}(\vec{Q}_L, \vec{Q}_R) = \frac{1}{2}(\vec{f}(\vec{Q}_L)+\vec{f}(\vec{Q}_R))
     - \frac{1}{2}\lambda(\vec{Q}_R - \vec{Q}_L)$ (`Papers.«arxiv-2111.03709».rusanovFlux`),
     which matches `(5.8)` (`Papers.«arxiv-2111.03709».rusanovStepStencil_eq_three_combo`) and
     yields `Papers.«arxiv-2111.03709».rusanovScheme_positivity_preserving`.
2. **Reversed convexity vs. concavity in `limiters.tex:88-106`**:
   - *Location*: `limiters.tex:88-106`, claiming that pressure
     $\mathcal{C}_p(\vec{q})$ and modified kurtosis $\mathcal{C}_k(\vec{q})$ are convex functions
     satisfying an upper Jensen bound $\mathcal{C}_\alpha(\vec{Q}_i^{n+1}) \le \dots$ and deducing
     positivity from positivity on $\vec{Q}_i^n, \vec{M}_i^+, \vec{M}_i^-$.
   - *Counterexample*: An upper bound cannot certify strict positivity, and $\mathcal{C}_p$,
     $\mathcal{C}_k$ are concave rather than convex. Explicitly, for realizable states
     $q_1 = \mathrm{primToCons}(1, 0, 1, 0, 1)$ and $q_2 = \mathrm{primToCons}(1, 2, 1, 0, 1)$,
     $p(q_1) = p(q_2) = 1$ while $p((q_1 + q_2)/2) = 2 > 1$; for $q_1$ and
     $q_3 = \mathrm{primToCons}(1, 0, 1, 2, 1)$, $k(q_1) = k(q_3) = 1$ while
     $k((q_1 + q_3)/2) = 2 > 1$.
   - *Lean disproofs*: `Papers.«arxiv-2111.03709».counterexample_pressureOfCons_not_convex` and
     `Papers.«arxiv-2111.03709».counterexample_kurtosisOfCons_not_convex`.
   - *Sharp repair*: Three-point concavity `Papers.«arxiv-2111.03709».concaveOn_three_combo`
     combined with `Papers.«arxiv-2111.03709».concaveOn_pressureOfCons` and
     `Papers.«arxiv-2111.03709».concaveOn_kurtosisOfCons` yields the lower bounds
     `Papers.«arxiv-2111.03709».rusanovStepStencil_concave_lower_bounds` and
     `Papers.«arxiv-2111.03709».isRealizableCons_rusanovStepStencil`.
-/

@[expose] public section

open Real
namespace Papers.arxiv_2111_03709

private lemma fin3_cases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
private lemma fin5_cases : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide

/-! ### 1. Three-Point Convexity, Concavity, and Convexity Errata Disproofs -/

section ConvexityAndErrata

/-- Three-point Jensen inequality for a convex function `f` on `D`: for nonnegative weights
`a`, `b`, `1 - a - b`, `f ((1 - a - b) • P + a • Q + b • R) ≤ (1 - a - b) * f P + a * f Q +
b * f R`. -/
theorem convexOn_three_combo {E : Type*} [AddCommGroup E] [Module ℝ E]
    {D : Set E} {f : E → ℝ} (hf : ConvexOn ℝ D f)
    {P Q R : E} (hP : P ∈ D) (hQ : Q ∈ D) (hR : R ∈ D)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 ≤ 1 - a - b) :
    f ((1 - a - b) • P + a • Q + b • R) ≤
      (1 - a - b) * f P + a * f Q + b * f R := by
  by_cases hab0 : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0 hb0; simp
  · have hab_pos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab0)
    have hwa : 0 ≤ a / (a + b) := div_nonneg ha hab_pos.le
    have hwb : 0 ≤ b / (a + b) := div_nonneg hb hab_pos.le
    have hwsum : a / (a + b) + b / (a + b) = 1 := by rw [← add_div, div_self hab_pos.ne']
    set S : E := (a / (a + b)) • Q + (b / (a + b)) • R
    have hS_mem : S ∈ D := hf.1 hQ hR hwa hwb hwsum
    have hS_eq : (a + b) • S = a • Q + b • R := by
      simp only [S, smul_add, smul_smul, mul_div_cancel₀ _ hab_pos.ne']
    have hstep1 := hf.2 hP hS_mem hab hab_pos.le (by ring)
    have hstep2 := hf.2 hQ hR hwa hwb hwsum
    simp only [smul_eq_mul] at hstep1 hstep2
    rw [add_assoc, ← hS_eq]
    calc f ((1 - a - b) • P + (a + b) • S)
        ≤ (1 - a - b) * f P + (a + b) * f S := hstep1
      _ ≤ (1 - a - b) * f P + (a + b) * ((a / (a + b)) * f Q + (b / (a + b)) * f R) := by gcongr
      _ = (1 - a - b) * f P + a * f Q + b * f R := by field_simp [hab_pos.ne']; ring

/-- Three-point Jensen inequality for a concave function `f` on `D`: for nonnegative weights
`a`, `b`, `1 - a - b`, `(1 - a - b) * f P + a * f Q + b * f R ≤
f ((1 - a - b) • P + a • Q + b • R)`. -/
theorem concaveOn_three_combo {E : Type*} [AddCommGroup E] [Module ℝ E]
    {D : Set E} {f : E → ℝ} (hf : ConcaveOn ℝ D f)
    {P Q R : E} (hP : P ∈ D) (hQ : Q ∈ D) (hR : R ∈ D)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 ≤ 1 - a - b) :
    (1 - a - b) * f P + a * f Q + b * f R ≤
      f ((1 - a - b) • P + a • Q + b • R) := by
  have hneg : ConvexOn ℝ D (fun x ↦ -f x) := hf.neg
  have h := convexOn_three_combo hneg hP hQ hR ha hb hab
  linarith

/-- Disproof of convexity of `pressureOfCons`: two realizable conservative states
`q₁ = primToCons ![1, 0, 1, 0, 1]` and `q₂ = primToCons ![1, 2, 1, 0, 1]` satisfy
`pressureOfCons q₁ = 1` and `pressureOfCons q₂ = 1`, whereas their midpoint has pressure `2 > 1`,
so `pressureOfCons` is neither convex on `{q | IsRealizableCons q}` nor on
`{q | 0 < densityOfCons q}`. -/
theorem counterexample_pressureOfCons_not_convex :
    (∃ q₁ q₂ : Fin 5 → ℝ, IsRealizableCons q₁ ∧ IsRealizableCons q₂ ∧
      (1 / 2 : ℝ) * pressureOfCons q₁ + (1 / 2 : ℝ) * pressureOfCons q₂ <
        pressureOfCons ((1 / 2 : ℝ) • q₁ + (1 / 2 : ℝ) • q₂)) ∧
    ¬ ConvexOn ℝ {q : Fin 5 → ℝ | IsRealizableCons q} pressureOfCons ∧
    ¬ ConvexOn ℝ {q : Fin 5 → ℝ | 0 < densityOfCons q} pressureOfCons := by
  let q₁ : Fin 5 → ℝ := primToCons ![1, 0, 1, 0, 1]
  let q₂ : Fin 5 → ℝ := primToCons ![1, 2, 1, 0, 1]
  have hq₁ : IsRealizableCons q₁ := by
    rw [isRealizableCons_primToCons_iff, isRealizablePrim_iff]; norm_num
  have hq₂ : IsRealizableCons q₂ := by
    rw [isRealizableCons_primToCons_iff, isRealizablePrim_iff]; norm_num
  have hp₁ : pressureOfCons q₁ = 1 := by
    simp only [q₁, pressureOfCons_apply, primToCons_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; norm_num
  have hp₂ : pressureOfCons q₂ = 1 := by
    simp only [q₂, pressureOfCons_apply, primToCons_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; norm_num
  have hpm : pressureOfCons ((1 / 2 : ℝ) • q₁ + (1 / 2 : ℝ) • q₂) = 2 := by
    simp only [q₁, q₂, pressureOfCons_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      primToCons_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; norm_num
  have hstrict : (1 / 2 : ℝ) * pressureOfCons q₁ + (1 / 2 : ℝ) * pressureOfCons q₂ <
      pressureOfCons ((1 / 2 : ℝ) • q₁ + (1 / 2 : ℝ) • q₂) := by rw [hp₁, hp₂, hpm]; norm_num
  have hnot_real : ¬ ConvexOn ℝ {q : Fin 5 → ℝ | IsRealizableCons q} pressureOfCons :=
    fun hconv ↦ by
      have hle := hconv.2 hq₁ hq₂ (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hle; linarith
  have hnot_pos : ¬ ConvexOn ℝ {q : Fin 5 → ℝ | 0 < densityOfCons q} pressureOfCons :=
    fun hconv ↦ hnot_real
      (hconv.subset (fun q hq ↦ (isRealizableCons_iff q).mp hq |>.1) convex_isRealizableCons)
  exact ⟨⟨q₁, q₂, hq₁, hq₂, hstrict⟩, hnot_real, hnot_pos⟩

/-- Disproof of convexity of `kurtosisOfCons`: two realizable conservative states
`q₁ = primToCons ![1, 0, 1, 0, 1]` and `q₂ = primToCons ![1, 0, 1, 2, 1]` satisfy
`kurtosisOfCons q₁ = 1` and `kurtosisOfCons q₂ = 1`, whereas their midpoint has modified kurtosis
`2 > 1`, so `kurtosisOfCons` is neither convex on `{q | IsRealizableCons q}` nor on
`{q | 0 < densityOfCons q ∧ 0 < pressureOfCons q}`. -/
theorem counterexample_kurtosisOfCons_not_convex :
    (∃ q₁ q₂ : Fin 5 → ℝ, IsRealizableCons q₁ ∧ IsRealizableCons q₂ ∧
      (1 / 2 : ℝ) * kurtosisOfCons q₁ + (1 / 2 : ℝ) * kurtosisOfCons q₂ <
        kurtosisOfCons ((1 / 2 : ℝ) • q₁ + (1 / 2 : ℝ) • q₂)) ∧
    ¬ ConvexOn ℝ {q : Fin 5 → ℝ | IsRealizableCons q} kurtosisOfCons ∧
    ¬ ConvexOn ℝ {q : Fin 5 → ℝ | 0 < densityOfCons q ∧ 0 < pressureOfCons q} kurtosisOfCons := by
  let q₁ : Fin 5 → ℝ := primToCons ![1, 0, 1, 0, 1]
  let q₂ : Fin 5 → ℝ := primToCons ![1, 0, 1, 2, 1]
  have hq₁ : IsRealizableCons q₁ := by
    rw [isRealizableCons_primToCons_iff, isRealizablePrim_iff]; norm_num
  have hq₂ : IsRealizableCons q₂ := by
    rw [isRealizableCons_primToCons_iff, isRealizablePrim_iff]; norm_num
  have hk₁ : kurtosisOfCons q₁ = 1 := by
    simp only [q₁, kurtosisOfCons_apply, primToCons_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons]; norm_num
  have hk₂ : kurtosisOfCons q₂ = 1 := by
    simp only [q₂, kurtosisOfCons_apply, primToCons_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons]; norm_num
  have hkm : kurtosisOfCons ((1 / 2 : ℝ) • q₁ + (1 / 2 : ℝ) • q₂) = 2 := by
    simp only [q₁, q₂, kurtosisOfCons_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      primToCons_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]; norm_num
  have hstrict : (1 / 2 : ℝ) * kurtosisOfCons q₁ + (1 / 2 : ℝ) * kurtosisOfCons q₂ <
      kurtosisOfCons ((1 / 2 : ℝ) • q₁ + (1 / 2 : ℝ) • q₂) := by rw [hk₁, hk₂, hkm]; norm_num
  have hnot_real : ¬ ConvexOn ℝ {q : Fin 5 → ℝ | IsRealizableCons q} kurtosisOfCons :=
    fun hconv ↦ by
      have hle := hconv.2 hq₁ hq₂ (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hle; linarith
  have hnot_dom :
      ¬ ConvexOn ℝ {q : Fin 5 → ℝ | 0 < densityOfCons q ∧ 0 < pressureOfCons q} kurtosisOfCons :=
    fun hconv ↦ hnot_real (hconv.subset
      (fun q hq ↦ ⟨(isRealizableCons_iff q).mp hq |>.1, (isRealizableCons_iff q).mp hq |>.2.1⟩)
      convex_isRealizableCons)
  exact ⟨⟨q₁, q₂, hq₁, hq₂, hstrict⟩, hnot_real, hnot_dom⟩

end ConvexityAndErrata

/-! ### 2. Spectral Radius, Rusanov Flux, Buggy Flux Disproof, and Decomposition -/

section RusanovFluxAndDecomposition

/-- Exact spectral radius $\max(|\lambda_0(\vec{q})|, |\lambda_4(\vec{q})|)$ of the conservative
HyQMOM flux Jacobian at state `q`. -/
noncomputable def hyqmomSpectralRadius (q : Fin 5 → ℝ) : ℝ :=
  max |hyqmomEigenvaluesCons q 0| |hyqmomEigenvaluesCons q 4|
lemma hyqmomSpectralRadius_def (q : Fin 5 → ℝ) :
    hyqmomSpectralRadius q = max |hyqmomEigenvaluesCons q 0| |hyqmomEigenvaluesCons q 4| := rfl
@[simp, grind =] theorem hyqmomSpectralRadius_primToCons {α : Fin 5 → ℝ}
    (hρ : α 0 ≠ 0) (hp : α 2 ≠ 0) :
    hyqmomSpectralRadius (primToCons α) =
      max |hyqmomEigenvaluesPrim α 0| |hyqmomEigenvaluesPrim α 4| := by
  rw [hyqmomSpectralRadius_def, hyqmomEigenvaluesCons_primToCons hρ hp]

/-- Closed-form spectral radius formula
`|u(q) + h(q) / (2 p(q))| + √(a(consToPrim q) + b(consToPrim q))` in conservative variables. -/
theorem hyqmomSpectralRadius_eq (q : Fin 5 → ℝ) :
    hyqmomSpectralRadius q =
      |velocityOfCons q + heatFluxOfCons q / (2 * pressureOfCons q)| +
        Real.sqrt (hyqmomEigA (consToPrim q) + hyqmomEigB (consToPrim q)) := by
  rw [hyqmomSpectralRadius_def, hyqmomEigenvaluesCons_apply, hyqmomEigenvaluesCons_apply,
    hyqmom_spectralRadius_eq]
  have h1 : consToPrim q 1 = velocityOfCons q := by rw [consToPrim_def]; rfl
  have h2 : consToPrim q 2 = pressureOfCons q := by rw [consToPrim_def]; rfl
  have h3 : consToPrim q 3 = heatFluxOfCons q := by rw [consToPrim_def]; rfl
  rw [h1, h2, h3]

/-- Every conservative eigenvalue of the HyQMOM Jacobian has magnitude at most
`hyqmomSpectralRadius q` when `IsRealizableCons q`. -/
theorem abs_hyqmomEigenvaluesCons_le_hyqmomSpectralRadius {q : Fin 5 → ℝ}
    (hq : IsRealizableCons q) (i : Fin 5) :
    |hyqmomEigenvaluesCons q i| ≤ hyqmomSpectralRadius q := by
  rw [hyqmomSpectralRadius_def, hyqmomEigenvaluesCons_apply, hyqmomEigenvaluesCons_apply,
    hyqmomEigenvaluesCons_apply]
  exact abs_hyqmomEigenvaluesPrim_le_max (isRealizablePrim_consToPrim_of_isRealizableCons hq) i

/-- The fluid speed `|velocityOfCons q|` is strictly bounded above by `hyqmomSpectralRadius q`
whenever `IsRealizableCons q`. -/
theorem abs_velocityOfCons_lt_hyqmomSpectralRadius {q : Fin 5 → ℝ} (hq : IsRealizableCons q) :
    |velocityOfCons q| < hyqmomSpectralRadius q := by
  have h := abs_velocity_lt_max_hyqmomEigenvaluesPrim
    (isRealizablePrim_consToPrim_of_isRealizableCons hq)
  have h1 : consToPrim q 1 = velocityOfCons q := by rw [consToPrim_def]; rfl
  rw [h1] at h; simpa only [hyqmomSpectralRadius_def, hyqmomEigenvaluesCons_apply] using h

/-- Strict positivity `0 < hyqmomSpectralRadius q` on any realizable conservative state `q`. -/
theorem hyqmomSpectralRadius_pos {q : Fin 5 → ℝ} (hq : IsRealizableCons q) :
    0 < hyqmomSpectralRadius q :=
  (abs_nonneg (velocityOfCons q)).trans_lt (abs_velocityOfCons_lt_hyqmomSpectralRadius hq)

/-- Local Rusanov interface wave speed
`max (lambdaBound qL) (max (lambdaBound qR) (lambdaBound ((1 / 2) • (qL + qR))))`. -/
noncomputable def rusanovInterfaceSpeed (lambdaBound : (Fin 5 → ℝ) → ℝ)
    (qL qR : Fin 5 → ℝ) : ℝ :=
  max (lambdaBound qL) (max (lambdaBound qR) (lambdaBound ((1 / 2 : ℝ) • (qL + qR))))
lemma rusanovInterfaceSpeed_def (lambdaBound : (Fin 5 → ℝ) → ℝ) (qL qR : Fin 5 → ℝ) :
    rusanovInterfaceSpeed lambdaBound qL qR =
      max (lambdaBound qL) (max (lambdaBound qR) (lambdaBound ((1 / 2 : ℝ) • (qL + qR)))) := rfl
@[simp, grind =] theorem rusanovInterfaceSpeed_self (lambdaBound : (Fin 5 → ℝ) → ℝ)
    (q : Fin 5 → ℝ) : rusanovInterfaceSpeed lambdaBound q q = lambdaBound q := by
  have hmid : (1 / 2 : ℝ) • (q + q) = q := by ext j; simp; ring
  rw [rusanovInterfaceSpeed_def, hmid, max_self, max_self]

/-- Symmetry of the Rusanov interface wave speed in `(qL, qR)`. -/
theorem rusanovInterfaceSpeed_comm (lambdaBound : (Fin 5 → ℝ) → ℝ) (qL qR : Fin 5 → ℝ) :
    rusanovInterfaceSpeed lambdaBound qL qR = rusanovInterfaceSpeed lambdaBound qR qL := by
  rw [rusanovInterfaceSpeed_def, rusanovInterfaceSpeed_def, add_comm qL qR, max_left_comm]

/-- Standard conservative Rusanov (local Lax–Friedrichs) numerical flux
`(1 / 2) • (f(qL) + f(qR)) - (lam / 2) • (qR - qL)`. -/
noncomputable def rusanovFlux (lam : ℝ) (qL qR : Fin 5 → ℝ) : Fin 5 → ℝ :=
  (1 / 2 : ℝ) • (hyqmomFlux qL + hyqmomFlux qR) - (lam / 2 : ℝ) • (qR - qL)
lemma rusanovFlux_def (lam : ℝ) (qL qR : Fin 5 → ℝ) :
    rusanovFlux lam qL qR =
      (1 / 2 : ℝ) • (hyqmomFlux qL + hyqmomFlux qR) - (lam / 2 : ℝ) • (qR - qL) := rfl
@[simp, grind =] theorem rusanovFlux_apply (lam : ℝ) (qL qR : Fin 5 → ℝ) (j : Fin 5) :
    rusanovFlux lam qL qR j =
      (1 / 2 : ℝ) * (hyqmomFlux qL j + hyqmomFlux qR j) - (lam / 2 : ℝ) * (qR j - qL j) := by
  simp only [rusanovFlux_def, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- Literal numerical flux formula from the source erratum, subtracting
`(lam / 2) • (qI - qAdj)` instead of `(lam / 2) • (qR - qL)`. -/
noncomputable def rusanovFluxBuggy (lam : ℝ) (qI qAdj : Fin 5 → ℝ) : Fin 5 → ℝ :=
  (1 / 2 : ℝ) • (hyqmomFlux qI + hyqmomFlux qAdj) - (lam / 2 : ℝ) • (qI - qAdj)
lemma rusanovFluxBuggy_def (lam : ℝ) (qI qAdj : Fin 5 → ℝ) :
    rusanovFluxBuggy lam qI qAdj =
      (1 / 2 : ℝ) • (hyqmomFlux qI + hyqmomFlux qAdj) - (lam / 2 : ℝ) • (qI - qAdj) := rfl
@[simp, grind =] theorem rusanovFluxBuggy_apply (lam : ℝ) (qI qAdj : Fin 5 → ℝ) (j : Fin 5) :
    rusanovFluxBuggy lam qI qAdj j =
      (1 / 2 : ℝ) * (hyqmomFlux qI j + hyqmomFlux qAdj j) -
        (lam / 2 : ℝ) * (qI j - qAdj j) := by
  simp only [rusanovFluxBuggy_def, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- One-step update on a periodic `M_elem`-element mesh using `rusanovFluxBuggy` literally at
interfaces `i + 1/2` (`qAdj = Q (i + 1)`) and `i - 1/2` (`qAdj = Q (i - 1)`). -/
noncomputable def rusanovSchemeStepBuggy {M_elem : ℕ} [NeZero M_elem]
    (lambdaBound : (Fin 5 → ℝ) → ℝ) (dt dx : ℝ)
    (Q : Fin M_elem → Fin 5 → ℝ) (i : Fin M_elem) : Fin 5 → ℝ :=
  Q i - (dt / dx) •
    (rusanovFluxBuggy (rusanovInterfaceSpeed lambdaBound (Q i) (Q (i + 1))) (Q i) (Q (i + 1)) -
      rusanovFluxBuggy (rusanovInterfaceSpeed lambdaBound (Q i) (Q (i - 1))) (Q i) (Q (i - 1)))
lemma rusanovSchemeStepBuggy_def {M_elem : ℕ} [NeZero M_elem]
    (lambdaBound : (Fin 5 → ℝ) → ℝ) (dt dx : ℝ)
    (Q : Fin M_elem → Fin 5 → ℝ) (i : Fin M_elem) :
    rusanovSchemeStepBuggy lambdaBound dt dx Q i =
      Q i - (dt / dx) •
        (rusanovFluxBuggy (rusanovInterfaceSpeed lambdaBound (Q i) (Q (i + 1))) (Q i) (Q (i + 1)) -
          rusanovFluxBuggy (rusanovInterfaceSpeed lambdaBound (Q i) (Q (i - 1)))
            (Q i) (Q (i - 1))) := rfl
@[simp, grind =] theorem rusanovSchemeStepBuggy_apply {M_elem : ℕ} [NeZero M_elem]
    (lambdaBound : (Fin 5 → ℝ) → ℝ) (dt dx : ℝ)
    (Q : Fin M_elem → Fin 5 → ℝ) (i : Fin M_elem) (j : Fin 5) :
    rusanovSchemeStepBuggy lambdaBound dt dx Q i j =
      Q i j - (dt / dx) *
        (rusanovFluxBuggy (rusanovInterfaceSpeed lambdaBound (Q i) (Q (i + 1)))
            (Q i) (Q (i + 1)) j -
          rusanovFluxBuggy (rusanovInterfaceSpeed lambdaBound (Q i) (Q (i - 1)))
            (Q i) (Q (i - 1)) j) := by
  simp only [rusanovSchemeStepBuggy_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

private lemma consToPrim_smul_baseState {c : ℝ} (hc : c ≠ 0) :
    consToPrim (c • ![1, 0, 1, 0, 2]) = ![c, 0, c, 0, c] := by
  ext j; rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
  · simp only [consToPrim_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons]
    first | (field_simp [hc]; ring1) | field_simp [hc]

private lemma smul_baseState_realizable_and_spectralRadius {c : ℝ} (hc : 0 < c) :
    let q : Fin 5 → ℝ := ![1, 0, 1, 0, 2]
    IsRealizableCons (c • q) ∧ hyqmomSpectralRadius (c • q) = hyqmomSpectralRadius q := by
  intro q
  have hc_ne : c ≠ 0 := hc.ne'
  have hcp_c : consToPrim (c • q) = ![c, 0, c, 0, c] := consToPrim_smul_baseState hc_ne
  have hcp_1 : consToPrim q = ![1, 0, 1, 0, 1] := by
    simpa [q] using consToPrim_smul_baseState one_ne_zero
  have hreal : IsRealizableCons (c • q) := by
    rw [← isRealizablePrim_consToPrim_iff, hcp_c, isRealizablePrim_iff]
    exact ⟨hc, hc, hc⟩
  refine ⟨hreal, ?_⟩
  rw [hyqmomSpectralRadius_eq, hyqmomSpectralRadius_eq, hcp_c, hcp_1]
  have hvel_c : velocityOfCons (c • q) = 0 := by simp [q, velocityOfCons_apply]
  have hvel_1 : velocityOfCons q = 0 := by simp [q, velocityOfCons_apply]
  have hh_c : heatFluxOfCons (c • q) = 0 := by simp [q, heatFluxOfCons_apply]
  have hh_1 : heatFluxOfCons q = 0 := by simp [q, heatFluxOfCons_apply]
  have ha : hyqmomEigA ![c, 0, c, 0, c] = hyqmomEigA ![1, 0, 1, 0, 1] := by
    simp only [hyqmomEigA_def, Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
    field_simp [hc_ne]; ring
  have hb : hyqmomEigB ![c, 0, c, 0, c] = hyqmomEigB ![1, 0, 1, 0, 1] := by
    simp only [hyqmomEigB_def, Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
    congr 1; field_simp [hc_ne]
  rw [hvel_c, hvel_1, hh_c, hh_1, zero_div, zero_div, add_zero, ha, hb]

/-- Disproof of positivity preservation for the literal `rusanovFluxBuggy` formula: on a periodic
3-element mesh `Q = ![q, q, 10 • q]` with `q = ![1, 0, 1, 0, 2]`, `dt = 1`, and
`dx = 2 * hyqmomSpectralRadius q`, every cell state is realizable and the CFL product equals
`1 / 2 < 1`, yet cell `1` updates to negative density `-5 / 4 < 0` and fails `IsRealizableCons`. -/
theorem counterexample_rusanovFluxBuggy_not_positivityPreserving :
    ∃ (Q : Fin 3 → Fin 5 → ℝ) (dt dx : ℝ),
      Q = ![![1, 0, 1, 0, 2], ![1, 0, 1, 0, 2], (10 : ℝ) • ![1, 0, 1, 0, 2]] ∧
      dt = 1 ∧ dx = 2 * hyqmomSpectralRadius ![1, 0, 1, 0, 2] ∧
      0 < dt ∧ 0 < dx ∧ (∀ i : Fin 3, IsRealizableCons (Q i)) ∧
      (dt / dx) * (Finset.univ.sup' Finset.univ_nonempty fun i ↦
        rusanovInterfaceSpeed hyqmomSpectralRadius (Q i) (Q (i + 1))) = 1 / 2 ∧
      densityOfCons (rusanovSchemeStepBuggy hyqmomSpectralRadius dt dx Q 1) = -5 / 4 ∧
      ¬ IsRealizableCons (rusanovSchemeStepBuggy hyqmomSpectralRadius dt dx Q 1) := by
  let q : Fin 5 → ℝ := ![1, 0, 1, 0, 2]; let Q : Fin 3 → Fin 5 → ℝ := ![q, q, (10 : ℝ) • q]
  let lam : ℝ := hyqmomSpectralRadius q; let dt : ℝ := 1; let dx : ℝ := 2 * lam
  have hq1 := smul_baseState_realizable_and_spectralRadius one_pos
  simp only [one_smul] at hq1; have hq_real : IsRealizableCons q := hq1.1
  have hq10 := smul_baseState_realizable_and_spectralRadius (by norm_num : (0 : ℝ) < 10)
  have hq_mid := smul_baseState_realizable_and_spectralRadius (by norm_num : (0 : ℝ) < 11 / 2)
  have hlam_pos : 0 < lam := hyqmomSpectralRadius_pos hq_real
  have hdx_pos : 0 < dx := mul_pos two_pos hlam_pos
  have hQ_real : ∀ i : Fin 3, IsRealizableCons (Q i) := fun i ↦ by
    rcases fin3_cases i with rfl | rfl | rfl
    · exact hq_real
    · exact hq_real
    · exact hq10.1
  have hmid_eq1 : (1 / 2 : ℝ) • (q + (10 : ℝ) • q) = (11 / 2 : ℝ) • q := by
    ext j; simp [Pi.smul_apply, smul_eq_mul]; ring
  have hmid_eq2 : (1 / 2 : ℝ) • ((10 : ℝ) • q + q) = (11 / 2 : ℝ) • q := by
    ext j; simp [Pi.smul_apply, smul_eq_mul]; ring
  have hspeed01 : rusanovInterfaceSpeed hyqmomSpectralRadius (Q 0) (Q 1) = lam :=
    rusanovInterfaceSpeed_self hyqmomSpectralRadius q
  have hspeed12 : rusanovInterfaceSpeed hyqmomSpectralRadius (Q 1) (Q 2) = lam := by
    change rusanovInterfaceSpeed hyqmomSpectralRadius q ((10 : ℝ) • q) = lam
    rw [rusanovInterfaceSpeed_def, hmid_eq1, hq10.2, hq_mid.2, max_self, max_self]
  have hspeed20 : rusanovInterfaceSpeed hyqmomSpectralRadius (Q 2) (Q 0) = lam := by
    change rusanovInterfaceSpeed hyqmomSpectralRadius ((10 : ℝ) • q) q = lam
    rw [rusanovInterfaceSpeed_def, hmid_eq2, hq10.2, hq_mid.2, max_self, max_self]
  have hsup : (Finset.univ.sup' Finset.univ_nonempty fun i : Fin 3 ↦
      rusanovInterfaceSpeed hyqmomSpectralRadius (Q i) (Q (i + 1))) = lam := by
    apply le_antisymm
    · rw [Finset.sup'_le_iff]; intro i _; rcases fin3_cases i with rfl | rfl | rfl
      · exact hspeed01.le
      · exact hspeed12.le
      · rw [show (2 : Fin 3) + 1 = 0 by decide]; exact hspeed20.le
    · rw [← hspeed01]
      exact Finset.le_sup' (f := fun i : Fin 3 ↦
        rusanovInterfaceSpeed hyqmomSpectralRadius (Q i) (Q (i + 1))) (Finset.mem_univ 0)
  have hcfl : (dt / dx) * (Finset.univ.sup' Finset.univ_nonempty fun i : Fin 3 ↦
      rusanovInterfaceSpeed hyqmomSpectralRadius (Q i) (Q (i + 1))) = 1 / 2 := by
    rw [hsup]; dsimp [dt, dx]; field_simp [hlam_pos.ne']
  have hd_neg : densityOfCons (rusanovSchemeStepBuggy hyqmomSpectralRadius dt dx Q 1) = -5 / 4 := by
    rw [densityOfCons_apply, rusanovSchemeStepBuggy_apply,
      show (1 : Fin 3) + 1 = 2 by decide, show (1 : Fin 3) - 1 = 0 by decide, hspeed12,
      rusanovInterfaceSpeed_comm hyqmomSpectralRadius (Q 1) (Q 0), hspeed01]
    simp only [rusanovFluxBuggy_apply, hyqmomFlux_apply, Q, q, dt, dx, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    field_simp [hlam_pos.ne']; ring
  have hnot_real : ¬ IsRealizableCons (rusanovSchemeStepBuggy hyqmomSpectralRadius dt dx Q 1) :=
    fun hreal ↦ by linarith [(isRealizableCons_iff _).mp hreal |>.1]
  exact ⟨Q, dt, dx, rfl, rfl, rfl, one_pos, hdx_pos, hQ_real, hcfl, hd_neg, hnot_real⟩

/-- Auxiliary Rusanov intermediate state
$\vec{M}^+ = \vec{q}_R - \lambda^{-1} \vec{f}(\vec{q}_R)$. -/
noncomputable def rusanovStatePlus (lam : ℝ) (qR : Fin 5 → ℝ) : Fin 5 → ℝ :=
  qR - lam⁻¹ • hyqmomFlux qR
lemma rusanovStatePlus_def (lam : ℝ) (qR : Fin 5 → ℝ) :
    rusanovStatePlus lam qR = qR - lam⁻¹ • hyqmomFlux qR := rfl
@[simp, grind =] theorem rusanovStatePlus_apply (lam : ℝ) (qR : Fin 5 → ℝ) (j : Fin 5) :
    rusanovStatePlus lam qR j = qR j - lam⁻¹ * hyqmomFlux qR j := by simp [rusanovStatePlus_def]

/-- Auxiliary Rusanov intermediate state
$\vec{M}^- = \vec{q}_L + \lambda^{-1} \vec{f}(\vec{q}_L)$. -/
noncomputable def rusanovStateMinus (lam : ℝ) (qL : Fin 5 → ℝ) : Fin 5 → ℝ :=
  qL + lam⁻¹ • hyqmomFlux qL
lemma rusanovStateMinus_def (lam : ℝ) (qL : Fin 5 → ℝ) :
    rusanovStateMinus lam qL = qL + lam⁻¹ • hyqmomFlux qL := rfl
@[simp, grind =] theorem rusanovStateMinus_apply (lam : ℝ) (qL : Fin 5 → ℝ) (j : Fin 5) :
    rusanovStateMinus lam qL j = qL j + lam⁻¹ * hyqmomFlux qL j := by simp [rusanovStateMinus_def]

/-- Three-point conservative finite-volume Rusanov stencil update
`qC - (dt / dx) • (rusanovFlux lamR qC qR - rusanovFlux lamL qL qC)`. -/
noncomputable def rusanovStepStencil (dt dx lamL lamR : ℝ)
    (qL qC qR : Fin 5 → ℝ) : Fin 5 → ℝ :=
  qC - (dt / dx) • (rusanovFlux lamR qC qR - rusanovFlux lamL qL qC)
lemma rusanovStepStencil_def (dt dx lamL lamR : ℝ) (qL qC qR : Fin 5 → ℝ) :
    rusanovStepStencil dt dx lamL lamR qL qC qR =
      qC - (dt / dx) • (rusanovFlux lamR qC qR - rusanovFlux lamL qL qC) := rfl
@[simp, grind =] theorem rusanovStepStencil_apply (dt dx lamL lamR : ℝ)
    (qL qC qR : Fin 5 → ℝ) (j : Fin 5) :
    rusanovStepStencil dt dx lamL lamR qL qC qR j =
      qC j - (dt / dx) * (rusanovFlux lamR qC qR j - rusanovFlux lamL qL qC j) := by
  simp [rusanovStepStencil_def]

/-- Full periodic first-order Rusanov scheme update at cell `i : Fin M_elem`. -/
noncomputable def rusanovSchemeStep {M_elem : ℕ} [NeZero M_elem]
    (lambdaBound : (Fin 5 → ℝ) → ℝ) (dt dx : ℝ)
    (Q : Fin M_elem → Fin 5 → ℝ) (i : Fin M_elem) : Fin 5 → ℝ :=
  rusanovStepStencil dt dx
    (rusanovInterfaceSpeed lambdaBound (Q (i - 1)) (Q i))
    (rusanovInterfaceSpeed lambdaBound (Q i) (Q (i + 1)))
    (Q (i - 1)) (Q i) (Q (i + 1))
lemma rusanovSchemeStep_def {M_elem : ℕ} [NeZero M_elem]
    (lambdaBound : (Fin 5 → ℝ) → ℝ) (dt dx : ℝ)
    (Q : Fin M_elem → Fin 5 → ℝ) (i : Fin M_elem) :
    rusanovSchemeStep lambdaBound dt dx Q i =
      rusanovStepStencil dt dx
        (rusanovInterfaceSpeed lambdaBound (Q (i - 1)) (Q i))
        (rusanovInterfaceSpeed lambdaBound (Q i) (Q (i + 1)))
        (Q (i - 1)) (Q i) (Q (i + 1)) := rfl
@[simp, grind =] theorem rusanovSchemeStep_apply {M_elem : ℕ} [NeZero M_elem]
    (lambdaBound : (Fin 5 → ℝ) → ℝ) (dt dx : ℝ)
    (Q : Fin M_elem → Fin 5 → ℝ) (i : Fin M_elem) (j : Fin 5) :
    rusanovSchemeStep lambdaBound dt dx Q i j =
      rusanovStepStencil dt dx
        (rusanovInterfaceSpeed lambdaBound (Q (i - 1)) (Q i))
        (rusanovInterfaceSpeed lambdaBound (Q i) (Q (i + 1)))
        (Q (i - 1)) (Q i) (Q (i + 1)) j := rfl

/-- Exact three-state convex decomposition of `rusanovStepStencil` into `qC`,
`rusanovStatePlus lamR qR`, and `rusanovStateMinus lamL qL` when `lamL ≠ 0`, `lamR ≠ 0`,
and `dx ≠ 0`. -/
theorem rusanovStepStencil_eq_three_combo (dt : ℝ) {dx lamL lamR : ℝ}
    (hlamL : lamL ≠ 0) (hlamR : lamR ≠ 0) (hdx : dx ≠ 0)
    (qL qC qR : Fin 5 → ℝ) :
    rusanovStepStencil dt dx lamL lamR qL qC qR =
      (1 - (dt / (2 * dx)) * (lamR + lamL)) • qC +
        (dt * lamR / (2 * dx)) • rusanovStatePlus lamR qR +
        (dt * lamL / (2 * dx)) • rusanovStateMinus lamL qL := by
  ext j
  simp only [rusanovStepStencil_apply, rusanovFlux_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, rusanovStatePlus_apply, rusanovStateMinus_apply]
  field_simp [hlamL, hlamR, hdx]; ring

end RusanovFluxAndDecomposition

/-! ### 3. Closed-Form Observables and Realizability of `M^+` and `M^-` -/

section RusanovStatesPositivity

private noncomputable def rusanovStateSigned (s lam : ℝ) (q : Fin 5 → ℝ) : Fin 5 → ℝ :=
  q + (s * lam⁻¹) • hyqmomFlux q

private lemma rusanovStatePlus_eq_signed (lam : ℝ) (q : Fin 5 → ℝ) :
    rusanovStatePlus lam q = rusanovStateSigned (-1) lam q := by
  ext j; simp [rusanovStatePlus_apply, rusanovStateSigned, sub_eq_add_neg]
private lemma rusanovStateMinus_eq_signed (lam : ℝ) (q : Fin 5 → ℝ) :
    rusanovStateMinus lam q = rusanovStateSigned 1 lam q := by
  ext j; simp [rusanovStateMinus_apply, rusanovStateSigned]

private noncomputable def shiftCons (u : ℝ) (M : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![M 0, M 1 - u * M 0, M 2 - 2 * u * M 1 + u ^ 2 * M 0,
    M 3 - 3 * u * M 2 + 3 * u ^ 2 * M 1 - u ^ 3 * M 0,
    M 4 - 4 * u * M 3 + 6 * u ^ 2 * M 2 - 4 * u ^ 3 * M 1 + u ^ 4 * M 0]
private lemma kurtosisOfCons_shiftCons (u : ℝ) (M : Fin 5 → ℝ) :
    kurtosisOfCons (shiftCons u M) = kurtosisOfCons M := by
  simp only [kurtosisOfCons_apply, shiftCons, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
    Matrix.tail_cons]
  congr 1 <;> ring

private lemma rusanovStateSigned_density {s lam : ℝ} {q : Fin 5 → ℝ}
    (hρ : densityOfCons q ≠ 0) (hlam : lam ≠ 0) :
    densityOfCons (rusanovStateSigned s lam q) =
      (lam + s * velocityOfCons q) * densityOfCons q / lam := by
  rw [densityOfCons_apply, densityOfCons_apply, velocityOfCons_apply]
  simp only [rusanovStateSigned, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hyqmomFlux_apply,
    Matrix.cons_val_zero]
  rw [densityOfCons_apply] at hρ; field_simp [hρ, hlam]

private lemma rusanovStateSigned_pressure {s lam : ℝ} (hs : s = 1 ∨ s = -1) {q : Fin 5 → ℝ}
    (hρ : densityOfCons q ≠ 0) (hlam : lam ≠ 0) (hw : lam + s * velocityOfCons q ≠ 0) :
    pressureOfCons (rusanovStateSigned s lam q) =
      (pressureOfCons q * densityOfCons q * (lam + s * velocityOfCons q) ^ 2 +
        heatFluxOfCons q * densityOfCons q * (velocityOfCons q + s * lam) -
        pressureOfCons q ^ 2) /
        (lam * (lam + s * velocityOfCons q) * densityOfCons q) := by
  have hd_ne : lam * (lam + s * velocityOfCons q) * densityOfCons q ≠ 0 :=
    mul_ne_zero (mul_ne_zero hlam hw) hρ
  have hM0 : rusanovStateSigned s lam q 0 =
      (lam + s * velocityOfCons q) * densityOfCons q / lam := by
    simpa only [densityOfCons_apply] using rusanovStateSigned_density (s := s) hρ hlam
  have hM0_ne : rusanovStateSigned s lam q 0 ≠ 0 :=
    hM0 ▸ div_ne_zero (mul_ne_zero hw hρ) hlam
  have hd_eq : lam * (lam + s * velocityOfCons q) * densityOfCons q =
      lam ^ 2 * rusanovStateSigned s lam q 0 := by rw [hM0]; field_simp [hlam]
  rw [pressureOfCons_apply, eq_div_iff hd_ne]
  have hlhs : (rusanovStateSigned s lam q 2 -
        rusanovStateSigned s lam q 1 ^ 2 / rusanovStateSigned s lam q 0) *
      (lam * (lam + s * velocityOfCons q) * densityOfCons q) =
      lam ^ 2 * (rusanovStateSigned s lam q 2 * rusanovStateSigned s lam q 0 -
        rusanovStateSigned s lam q 1 ^ 2) := by rw [hd_eq]; field_simp [hM0_ne]
  rw [hlhs]
  simp only [rusanovStateSigned, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hyqmomFlux_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, densityOfCons_apply, velocityOfCons_apply, pressureOfCons_apply,
    heatFluxOfCons_apply]
  rw [densityOfCons_apply] at hρ; rcases hs with rfl | rfl <;> (field_simp [hρ, hlam]; ring)

private lemma shiftCons_rusanovStateSigned_primToCons {s lam : ℝ} (hlam : lam ≠ 0)
    {α : Fin 5 → ℝ} (hρ : α 0 ≠ 0) (hp : α 2 ≠ 0) :
    shiftCons (α 1) (rusanovStateSigned s lam (primToCons α)) =
      ![(lam + s * α 1) * α 0 / lam, s * α 2 / lam, ((lam + s * α 1) * α 2 + s * α 3) / lam,
        ((lam + s * α 1) * α 3 + s * fourthCentralOfPrim α) / lam,
        ((lam + s * α 1) * fourthCentralOfPrim α +
          s * (2 * α 3 * fourthCentralOfPrim α / α 2 - α 3 ^ 3 / α 2 ^ 2)) / lam] := by
  ext j; rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
  · simp only [shiftCons, rusanovStateSigned, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hyqmomFlux_apply, hyqmomClosureM5Cons_primToCons hρ hp, hyqmomClosureM5Prim_def,
      primToCons_apply, fourthCentralOfPrim_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
      Matrix.tail_cons]
    first | (field_simp [hlam, hρ, hp]; ring1) | field_simp [hlam, hρ, hp]

private lemma consToPrim_coords (q : Fin 5 → ℝ) :
    consToPrim q 0 = densityOfCons q ∧ consToPrim q 1 = velocityOfCons q ∧
      consToPrim q 2 = pressureOfCons q ∧ consToPrim q 3 = heatFluxOfCons q ∧
      consToPrim q 4 = kurtosisOfCons q := by
  rw [consToPrim_def]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private lemma rusanovQuadKurt_pos {s lam : ℝ} (hs : s = 1 ∨ s = -1)
    {q : Fin 5 → ℝ} (hq : IsRealizableCons q) (hlam : hyqmomSpectralRadius q ≤ lam) :
    0 < pressureOfCons q * densityOfCons q * (lam + s * velocityOfCons q) ^ 2 +
          heatFluxOfCons q * densityOfCons q * (velocityOfCons q + s * lam) -
          pressureOfCons q ^ 2 - kurtosisOfCons q * densityOfCons q := by
  have hα := isRealizablePrim_consToPrim_of_isRealizableCons hq
  have hb_pos := hyqmomEigB_pos hα; have hb_lt_a := hyqmomEigB_lt_hyqmomEigA hα
  obtain ⟨hρ, hp, _⟩ := (isRealizableCons_iff q).mp hq
  obtain ⟨hα0, _, hα2, hα3, hα4⟩ := consToPrim_coords q
  set c := velocityOfCons q + heatFluxOfCons q / (2 * pressureOfCons q)
  set R := Real.sqrt (hyqmomEigA (consToPrim q) + hyqmomEigB (consToPrim q))
  have hsr : hyqmomSpectralRadius q = |c| + R := hyqmomSpectralRadius_eq q
  have hsc : -|c| ≤ s * c := by
    rcases hs with rfl | rfl <;> [simpa using neg_abs_le c; simpa using neg_le_neg (le_abs_self c)]
  have hR_le : R ≤ lam + s * c := by linarith
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _; have harg_nn : 0 ≤ hyqmomEigA (consToPrim q) +
    hyqmomEigB (consToPrim q) := by linarith
  have hsq_ge : hyqmomEigA (consToPrim q) + hyqmomEigB (consToPrim q) ≤ (lam + s * c) ^ 2 :=
    (Real.sq_sqrt harg_nn).symm.trans_le (sq_le_sq' (by linarith) hR_le)
  have hfac : pressureOfCons q * densityOfCons q * (lam + s * velocityOfCons q) ^ 2 +
        heatFluxOfCons q * densityOfCons q * (velocityOfCons q + s * lam) -
        pressureOfCons q ^ 2 - kurtosisOfCons q * densityOfCons q =
      pressureOfCons q * densityOfCons q * ((lam + s * c) ^ 2 - hyqmomEigA (consToPrim q)) := by
    rw [hyqmomEigA_def, hα0, hα2, hα3, hα4]; dsimp only [c]
    rcases hs with rfl | rfl <;> (field_simp [hρ.ne', hp.ne']; ring)
  rw [hfac]; exact mul_pos (mul_pos hp hρ) (by linarith)

private lemma rusanovStateSigned_kurtosis {s lam : ℝ} (hs : s = 1 ∨ s = -1)
    {q : Fin 5 → ℝ} (hq : IsRealizableCons q) (hlam : hyqmomSpectralRadius q ≤ lam) :
    kurtosisOfCons (rusanovStateSigned s lam q) =
      (kurtosisOfCons q * (lam + s * velocityOfCons q) / lam) *
        ((pressureOfCons q * densityOfCons q * (lam + s * velocityOfCons q) ^ 2 +
          heatFluxOfCons q * densityOfCons q * (velocityOfCons q + s * lam) -
          pressureOfCons q ^ 2 - kurtosisOfCons q * densityOfCons q) /
        (pressureOfCons q * densityOfCons q * (lam + s * velocityOfCons q) ^ 2 +
          heatFluxOfCons q * densityOfCons q * (velocityOfCons q + s * lam) -
          pressureOfCons q ^ 2)) := by
  obtain ⟨hρ, hp, hk⟩ := (isRealizableCons_iff q).mp hq
  have hlam_pos : 0 < lam := (hyqmomSpectralRadius_pos hq).trans_le hlam
  have hnk_pos := rusanovQuadKurt_pos hs hq hlam
  have hnp_pos : 0 < pressureOfCons q * densityOfCons q * (lam + s * velocityOfCons q) ^ 2 +
      heatFluxOfCons q * densityOfCons q * (velocityOfCons q + s * lam) -
      pressureOfCons q ^ 2 := by linarith [mul_pos hk hρ]
  obtain ⟨hα0, hα1, hα2, hα3, hα4⟩ := consToPrim_coords q
  have hq_eq : primToCons (consToPrim q) = q := primToCons_consToPrim hρ.ne' hp.ne'
  conv_lhs =>
    rw [← hq_eq, ← kurtosisOfCons_shiftCons (consToPrim q 1),
      shiftCons_rusanovStateSigned_primToCons hlam_pos.ne' (hα0 ▸ hρ.ne') (hα2 ▸ hp.ne')]
  rw [kurtosisOfCons_apply, fourthCentralOfPrim_apply, hα0, hα1, hα2, hα3, hα4]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  set w := lam + s * velocityOfCons q
  have hden_eq : (s * pressureOfCons q / lam) ^ 2 -
      w * densityOfCons q / lam * ((w * pressureOfCons q + s * heatFluxOfCons q) / lam) =
      -(pressureOfCons q * densityOfCons q * w ^ 2 +
        heatFluxOfCons q * densityOfCons q * (velocityOfCons q + s * lam) -
        pressureOfCons q ^ 2) / lam ^ 2 := by
    dsimp [w]; rcases hs with rfl | rfl <;> (field_simp [hlam_pos.ne']; ring)
  rw [hden_eq]; field_simp [hlam_pos.ne', hρ.ne', hp.ne', hnp_pos.ne']
  dsimp [w]; rcases hs with rfl | rfl <;> ring

private lemma isRealizableCons_rusanovStateSigned {s lam : ℝ} (hs : s = 1 ∨ s = -1)
    {q : Fin 5 → ℝ} (hq : IsRealizableCons q) (hlam : hyqmomSpectralRadius q ≤ lam) :
    IsRealizableCons (rusanovStateSigned s lam q) := by
  obtain ⟨hρ, hp, hk⟩ := (isRealizableCons_iff q).mp hq
  have hlam_pos : 0 < lam := (hyqmomSpectralRadius_pos hq).trans_le hlam
  have hu_lt : |velocityOfCons q| < lam :=
    (abs_velocityOfCons_lt_hyqmomSpectralRadius hq).trans_le hlam
  have hw_pos : 0 < lam + s * velocityOfCons q := by
    rw [abs_lt] at hu_lt; rcases hs with rfl | rfl <;> linarith
  have hnk_pos := rusanovQuadKurt_pos hs hq hlam
  have hnp_pos : 0 < pressureOfCons q * densityOfCons q * (lam + s * velocityOfCons q) ^ 2 +
      heatFluxOfCons q * densityOfCons q * (velocityOfCons q + s * lam) -
      pressureOfCons q ^ 2 := by linarith [mul_pos hk hρ]
  rw [isRealizableCons_iff]
  exact ⟨rusanovStateSigned_density hρ.ne' hlam_pos.ne' ▸ div_pos (mul_pos hw_pos hρ) hlam_pos,
    rusanovStateSigned_pressure hs hρ.ne' hlam_pos.ne' hw_pos.ne' ▸
      div_pos hnp_pos (mul_pos (mul_pos hlam_pos hw_pos) hρ),
    rusanovStateSigned_kurtosis hs hq hlam ▸
      mul_pos (div_pos (mul_pos hk hw_pos) hlam_pos) (div_pos hnk_pos hnp_pos)⟩

/-- Closed-form density `(lam - u(q)) * ρ(q) / lam` of `rusanovStatePlus lam q` when
`densityOfCons q ≠ 0` and `lam ≠ 0`. -/
theorem rusanovStatePlus_density {q : Fin 5 → ℝ} {lam : ℝ}
    (hρ : densityOfCons q ≠ 0) (hlam : lam ≠ 0) :
    densityOfCons (rusanovStatePlus lam q) =
      (lam - velocityOfCons q) * densityOfCons q / lam := by
  rw [rusanovStatePlus_eq_signed, rusanovStateSigned_density hρ hlam]; ring

/-- Closed-form density `(lam + u(q)) * ρ(q) / lam` of `rusanovStateMinus lam q` when
`densityOfCons q ≠ 0` and `lam ≠ 0`. -/
theorem rusanovStateMinus_density {q : Fin 5 → ℝ} {lam : ℝ}
    (hρ : densityOfCons q ≠ 0) (hlam : lam ≠ 0) :
    densityOfCons (rusanovStateMinus lam q) =
      (lam + velocityOfCons q) * densityOfCons q / lam := by
  rw [rusanovStateMinus_eq_signed, rusanovStateSigned_density hρ hlam]; ring

/-- Closed-form pressure of `rusanovStatePlus lam q` as a quadratic rational function in `lam`
when `densityOfCons q ≠ 0`, `lam ≠ 0`, and `lam - velocityOfCons q ≠ 0`. -/
theorem rusanovStatePlus_pressure {q : Fin 5 → ℝ} {lam : ℝ}
    (hρ : densityOfCons q ≠ 0) (hlam : lam ≠ 0) (hu : lam - velocityOfCons q ≠ 0) :
    pressureOfCons (rusanovStatePlus lam q) =
      (pressureOfCons q * densityOfCons q * (lam - velocityOfCons q) ^ 2 +
        heatFluxOfCons q * densityOfCons q * (velocityOfCons q - lam) -
        pressureOfCons q ^ 2) /
        (lam * (lam - velocityOfCons q) * densityOfCons q) := by
  have hw : lam + (-1 : ℝ) * velocityOfCons q ≠ 0 := by simpa [sub_eq_add_neg] using hu
  rw [rusanovStatePlus_eq_signed, rusanovStateSigned_pressure (Or.inr rfl) hρ hlam hw]; ring

/-- Closed-form pressure of `rusanovStateMinus lam q` as a quadratic rational function in `lam`
when `densityOfCons q ≠ 0`, `lam ≠ 0`, and `lam + velocityOfCons q ≠ 0`. -/
theorem rusanovStateMinus_pressure {q : Fin 5 → ℝ} {lam : ℝ}
    (hρ : densityOfCons q ≠ 0) (hlam : lam ≠ 0) (hu : lam + velocityOfCons q ≠ 0) :
    pressureOfCons (rusanovStateMinus lam q) =
      (pressureOfCons q * densityOfCons q * (lam + velocityOfCons q) ^ 2 +
        heatFluxOfCons q * densityOfCons q * (velocityOfCons q + lam) -
        pressureOfCons q ^ 2) /
        (lam * (lam + velocityOfCons q) * densityOfCons q) := by
  have hw : lam + (1 : ℝ) * velocityOfCons q ≠ 0 := by simpa using hu
  rw [rusanovStateMinus_eq_signed, rusanovStateSigned_pressure (Or.inl rfl) hρ hlam hw]; ring

/-- Closed-form modified kurtosis of `rusanovStatePlus lam q` whenever `IsRealizableCons q` and
`hyqmomSpectralRadius q ≤ lam`. -/
theorem rusanovStatePlus_kurtosis {q : Fin 5 → ℝ} {lam : ℝ}
    (hq : IsRealizableCons q) (hlam : hyqmomSpectralRadius q ≤ lam) :
    kurtosisOfCons (rusanovStatePlus lam q) =
      (kurtosisOfCons q * (lam - velocityOfCons q) / lam) *
        ((pressureOfCons q * densityOfCons q * (lam - velocityOfCons q) ^ 2 +
          heatFluxOfCons q * densityOfCons q * (velocityOfCons q - lam) -
          pressureOfCons q ^ 2 - kurtosisOfCons q * densityOfCons q) /
        (pressureOfCons q * densityOfCons q * (lam - velocityOfCons q) ^ 2 +
          heatFluxOfCons q * densityOfCons q * (velocityOfCons q - lam) -
          pressureOfCons q ^ 2)) := by
  rw [rusanovStatePlus_eq_signed, rusanovStateSigned_kurtosis (Or.inr rfl) hq hlam]; ring

/-- Closed-form modified kurtosis of `rusanovStateMinus lam q` whenever `IsRealizableCons q` and
`hyqmomSpectralRadius q ≤ lam`. -/
theorem rusanovStateMinus_kurtosis {q : Fin 5 → ℝ} {lam : ℝ}
    (hq : IsRealizableCons q) (hlam : hyqmomSpectralRadius q ≤ lam) :
    kurtosisOfCons (rusanovStateMinus lam q) =
      (kurtosisOfCons q * (lam + velocityOfCons q) / lam) *
        ((pressureOfCons q * densityOfCons q * (lam + velocityOfCons q) ^ 2 +
          heatFluxOfCons q * densityOfCons q * (velocityOfCons q + lam) -
          pressureOfCons q ^ 2 - kurtosisOfCons q * densityOfCons q) /
        (pressureOfCons q * densityOfCons q * (lam + velocityOfCons q) ^ 2 +
          heatFluxOfCons q * densityOfCons q * (velocityOfCons q + lam) -
          pressureOfCons q ^ 2)) := by
  rw [rusanovStateMinus_eq_signed, rusanovStateSigned_kurtosis (Or.inl rfl) hq hlam]; ring

/-- `rusanovStatePlus lam q` (`M^+`) lies in `IsRealizableCons` whenever `IsRealizableCons q`
and `hyqmomSpectralRadius q ≤ lam`. -/
theorem isRealizableCons_rusanovStatePlus {q : Fin 5 → ℝ} {lam : ℝ}
    (hq : IsRealizableCons q) (hlam : hyqmomSpectralRadius q ≤ lam) :
    IsRealizableCons (rusanovStatePlus lam q) :=
  rusanovStatePlus_eq_signed lam q ▸ isRealizableCons_rusanovStateSigned (Or.inr rfl) hq hlam

/-- `rusanovStateMinus lam q` (`M^-`) lies in `IsRealizableCons` whenever `IsRealizableCons q`
and `hyqmomSpectralRadius q ≤ lam`. -/
theorem isRealizableCons_rusanovStateMinus {q : Fin 5 → ℝ} {lam : ℝ}
    (hq : IsRealizableCons q) (hlam : hyqmomSpectralRadius q ≤ lam) :
    IsRealizableCons (rusanovStateMinus lam q) :=
  rusanovStateMinus_eq_signed lam q ▸ isRealizableCons_rusanovStateSigned (Or.inl rfl) hq hlam

end RusanovStatesPositivity

/-! ### 4. Main Positivity-Preserving Theorem and Intended-Domain Non-Vacuity -/

section RusanovPositivityMain

private lemma pos_of_convex_combo_three {x y z a b : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 ≤ 1 - a - b) :
    0 < (1 - a - b) * x + a * y + b * z := by
  set m := min x (min y z)
  have hmx : m ≤ x := min_le_left _ _
  have hmy : m ≤ y := (min_le_right _ _).trans (min_le_left _ _)
  have hmz : m ≤ z := (min_le_right _ _).trans (min_le_right _ _)
  calc 0 < m := lt_min hx (lt_min hy hz)
    _ = (1 - a - b) * m + a * m + b * m := by ring
    _ ≤ (1 - a - b) * x + a * y + b * z := by gcongr

private lemma concaveOn_densityOfCons : ConcaveOn ℝ Set.univ densityOfCons :=
  ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by simp [densityOfCons_apply]⟩

/-- Repaired three-point concave lower bounds for density, pressure, and modified kurtosis on a
single Rusanov stencil step under `0 ≤ dt`, `0 < dx`, `hyqmomSpectralRadius qL ≤ lamL`,
`hyqmomSpectralRadius qR ≤ lamR`, and `(dt / (2 * dx)) * (lamR + lamL) ≤ 1`. -/
theorem rusanovStepStencil_concave_lower_bounds {dt dx lamL lamR : ℝ}
    (hdt : 0 ≤ dt) (hdx : 0 < dx)
    {qL qC qR : Fin 5 → ℝ}
    (hqL : IsRealizableCons qL) (hqC : IsRealizableCons qC) (hqR : IsRealizableCons qR)
    (hlamL : hyqmomSpectralRadius qL ≤ lamL) (hlamR : hyqmomSpectralRadius qR ≤ lamR)
    (hcfl : (dt / (2 * dx)) * (lamR + lamL) ≤ 1) :
    ((1 - dt * lamR / (2 * dx) - dt * lamL / (2 * dx)) * densityOfCons qC +
        (dt * lamR / (2 * dx)) * densityOfCons (rusanovStatePlus lamR qR) +
        (dt * lamL / (2 * dx)) * densityOfCons (rusanovStateMinus lamL qL) ≤
      densityOfCons (rusanovStepStencil dt dx lamL lamR qL qC qR)) ∧
    ((1 - dt * lamR / (2 * dx) - dt * lamL / (2 * dx)) * pressureOfCons qC +
        (dt * lamR / (2 * dx)) * pressureOfCons (rusanovStatePlus lamR qR) +
        (dt * lamL / (2 * dx)) * pressureOfCons (rusanovStateMinus lamL qL) ≤
      pressureOfCons (rusanovStepStencil dt dx lamL lamR qL qC qR)) ∧
    ((1 - dt * lamR / (2 * dx) - dt * lamL / (2 * dx)) * kurtosisOfCons qC +
        (dt * lamR / (2 * dx)) * kurtosisOfCons (rusanovStatePlus lamR qR) +
        (dt * lamL / (2 * dx)) * kurtosisOfCons (rusanovStateMinus lamL qL) ≤
      kurtosisOfCons (rusanovStepStencil dt dx lamL lamR qL qC qR)) := by
  have hlamL_pos : 0 < lamL := (hyqmomSpectralRadius_pos hqL).trans_le hlamL
  have hlamR_pos : 0 < lamR := (hyqmomSpectralRadius_pos hqR).trans_le hlamR
  have hplus := isRealizableCons_rusanovStatePlus hqR hlamR
  have hminus := isRealizableCons_rusanovStateMinus hqL hlamL
  set a := dt * lamR / (2 * dx); set b := dt * lamL / (2 * dx)
  have ha : 0 ≤ a := div_nonneg (mul_nonneg hdt hlamR_pos.le) (mul_pos two_pos hdx).le
  have hb : 0 ≤ b := div_nonneg (mul_nonneg hdt hlamL_pos.le) (mul_pos two_pos hdx).le
  have hw_eq : 1 - (dt / (2 * dx)) * (lamR + lamL) = 1 - a - b := by dsimp [a, b]; ring
  have hab : 0 ≤ 1 - a - b := by linarith
  have hdecomp := rusanovStepStencil_eq_three_combo dt hlamL_pos.ne' hlamR_pos.ne' hdx.ne' qL qC qR
  rw [hw_eq] at hdecomp; rw [hdecomp]
  obtain ⟨hρC, hpC, _⟩ := (isRealizableCons_iff qC).mp hqC
  obtain ⟨hρP, hpP, _⟩ := (isRealizableCons_iff _).mp hplus
  obtain ⟨hρM, hpM, _⟩ := (isRealizableCons_iff _).mp hminus
  rw [densityOfCons_apply] at hρC hρP hρM
  exact ⟨concaveOn_three_combo concaveOn_densityOfCons (Set.mem_univ _) (Set.mem_univ _)
      (Set.mem_univ _) ha hb hab,
    concaveOn_three_combo concaveOn_pressureOfCons hρC hρP hρM ha hb hab,
    concaveOn_three_combo concaveOn_kurtosisOfCons ⟨hρC, hpC⟩ ⟨hρP, hpP⟩ ⟨hρM, hpM⟩ ha hb hab⟩

/-- Single-stencil positivity preservation for `rusanovStepStencil` under `0 ≤ dt`, `0 < dx`,
realizable neighbor states `qL, qC, qR`, interface speed bounds `hyqmomSpectralRadius qL ≤ lamL`
and `hyqmomSpectralRadius qR ≤ lamR`, and `(dt / (2 * dx)) * (lamR + lamL) ≤ 1`. -/
theorem isRealizableCons_rusanovStepStencil {dt dx lamL lamR : ℝ}
    (hdt : 0 ≤ dt) (hdx : 0 < dx)
    {qL qC qR : Fin 5 → ℝ}
    (hqL : IsRealizableCons qL) (hqC : IsRealizableCons qC) (hqR : IsRealizableCons qR)
    (hlamL : hyqmomSpectralRadius qL ≤ lamL) (hlamR : hyqmomSpectralRadius qR ≤ lamR)
    (hcfl : (dt / (2 * dx)) * (lamR + lamL) ≤ 1) :
    IsRealizableCons (rusanovStepStencil dt dx lamL lamR qL qC qR) := by
  have hlamL_pos : 0 < lamL := (hyqmomSpectralRadius_pos hqL).trans_le hlamL
  have hlamR_pos : 0 < lamR := (hyqmomSpectralRadius_pos hqR).trans_le hlamR
  have hplus := isRealizableCons_rusanovStatePlus hqR hlamR
  have hminus := isRealizableCons_rusanovStateMinus hqL hlamL
  obtain ⟨hd_le, hp_le, hk_le⟩ :=
    rusanovStepStencil_concave_lower_bounds hdt hdx hqL hqC hqR hlamL hlamR hcfl
  set a := dt * lamR / (2 * dx); set b := dt * lamL / (2 * dx)
  have ha : 0 ≤ a := div_nonneg (mul_nonneg hdt hlamR_pos.le) (mul_pos two_pos hdx).le
  have hb : 0 ≤ b := div_nonneg (mul_nonneg hdt hlamL_pos.le) (mul_pos two_pos hdx).le
  have hab : 0 ≤ 1 - a - b := by
    have heq : 1 - a - b = 1 - (dt / (2 * dx)) * (lamR + lamL) := by dsimp [a, b]; ring
    linarith
  obtain ⟨hρC, hpC, hkC⟩ := (isRealizableCons_iff qC).mp hqC
  obtain ⟨hρP, hpP, hkP⟩ := (isRealizableCons_iff _).mp hplus
  obtain ⟨hρM, hpM, hkM⟩ := (isRealizableCons_iff _).mp hminus
  rw [isRealizableCons_iff]
  exact ⟨(pos_of_convex_combo_three hρC hρP hρM ha hb hab).trans_le hd_le,
    (pos_of_convex_combo_three hpC hpP hpM ha hb hab).trans_le hp_le,
    (pos_of_convex_combo_three hkC hkP hkM ha hb hab).trans_le hk_le⟩

/-- **Positivity preservation of the first-order Rusanov scheme**: on any periodic mesh of
`M_elem` elements (`[NeZero M_elem]`), if `lambdaBound` upper-bounds `hyqmomSpectralRadius` on
realizable states, `0 ≤ dt`, `0 < dx`, every element state `Q i` satisfies `IsRealizableCons`,
and the CFL condition `(dt / dx) * max_i λ_{i+1/2} < 1` holds, then every updated element state
`rusanovSchemeStep lambdaBound dt dx Q i` satisfies `IsRealizableCons`. -/
theorem rusanovScheme_positivity_preserving {M_elem : ℕ} [NeZero M_elem]
    {lambdaBound : (Fin 5 → ℝ) → ℝ}
    (hbound : ∀ q, IsRealizableCons q → hyqmomSpectralRadius q ≤ lambdaBound q)
    {dt dx : ℝ} (hdt : 0 ≤ dt) (hdx : 0 < dx)
    {Q : Fin M_elem → Fin 5 → ℝ} (hQ : ∀ i, IsRealizableCons (Q i))
    (hcfl : (dt / dx) * (Finset.univ.sup' Finset.univ_nonempty fun i ↦
      rusanovInterfaceSpeed lambdaBound (Q i) (Q (i + 1))) < 1) :
    ∀ i, IsRealizableCons (rusanovSchemeStep lambdaBound dt dx Q i) := fun i ↦ by
  set S := Finset.univ.sup' Finset.univ_nonempty fun j ↦
    rusanovInterfaceSpeed lambdaBound (Q j) (Q (j + 1))
  rw [rusanovSchemeStep_def]
  set lamL := rusanovInterfaceSpeed lambdaBound (Q (i - 1)) (Q i)
  set lamR := rusanovInterfaceSpeed lambdaBound (Q i) (Q (i + 1))
  have hlamL_bound : hyqmomSpectralRadius (Q (i - 1)) ≤ lamL :=
    (hbound (Q (i - 1)) (hQ (i - 1))).trans (le_max_left _ _)
  have hlamR_bound : hyqmomSpectralRadius (Q (i + 1)) ≤ lamR :=
    (hbound (Q (i + 1)) (hQ (i + 1))).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hlamR_le_S : lamR ≤ S :=
    Finset.le_sup' (f := fun j ↦ rusanovInterfaceSpeed lambdaBound (Q j) (Q (j + 1)))
      (Finset.mem_univ i)
  have hlamL_le_S : lamL ≤ S := by
    simpa only [sub_add_cancel] using
      Finset.le_sup' (f := fun j ↦ rusanovInterfaceSpeed lambdaBound (Q j) (Q (j + 1)))
        (Finset.mem_univ (i - 1))
  have hlocal_cfl : (dt / (2 * dx)) * (lamR + lamL) ≤ 1 := by
    have hmul : (dt / (2 * dx)) * (lamR + lamL) ≤ (dt / (2 * dx)) * (2 * S) :=
      mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hdt (mul_pos two_pos hdx).le)
    have heq : (dt / (2 * dx)) * (2 * S) = (dt / dx) * S := by field_simp [hdx.ne']
    linarith
  exact isRealizableCons_rusanovStepStencil hdt hdx (hQ (i - 1)) (hQ i) (hQ (i + 1))
    hlamL_bound hlamR_bound hlocal_cfl

private lemma hyqmomSpectralRadius_lt_ten_of_prim_bounds {q : Fin 5 → ℝ}
    (hc : |velocityOfCons q + heatFluxOfCons q / (2 * pressureOfCons q)| ≤ 3)
    (ha : hyqmomEigA (consToPrim q) ≤ 6)
    (hb2 : (consToPrim q 4) ^ 2 / (consToPrim q 2) ^ 2 + consToPrim q 4 / consToPrim q 0 < 16) :
    hyqmomSpectralRadius q < 10 := by
  have hb : hyqmomEigB (consToPrim q) < 4 := by
    rw [hyqmomEigB_def, Real.sqrt_lt' (by norm_num)]; linarith
  have hrad : Real.sqrt (hyqmomEigA (consToPrim q) + hyqmomEigB (consToPrim q)) < 4 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith
  rw [hyqmomSpectralRadius_eq]; linarith

/-- Non-vacuity witness on the intended kinetic domain: three pairwise distinct realizable states
on a periodic 3-cell mesh — including moving and skewed non-Maxwellian data (`heatFluxOfCons ≠ 0`)
— with concrete positive step sizes `dt = 1 / 20` and `dx = 1` jointly satisfy all hypotheses of
`rusanovScheme_positivity_preserving`. -/
theorem rusanovScheme_nonvacuous :
    ∃ (Q : Fin 3 → Fin 5 → ℝ) (dt dx : ℝ),
      0 < dt ∧ 0 < dx ∧ Q 0 ≠ Q 1 ∧ Q 1 ≠ Q 2 ∧
      heatFluxOfCons (Q 1) ≠ 0 ∧
      (∀ i, IsRealizableCons (Q i)) ∧
      (dt / dx) * (Finset.univ.sup' Finset.univ_nonempty fun i ↦
        rusanovInterfaceSpeed hyqmomSpectralRadius (Q i) (Q (i + 1))) < 1 ∧
      (∀ i, IsRealizableCons (rusanovSchemeStep hyqmomSpectralRadius dt dx Q i)) := by
  let q₀ : Fin 5 → ℝ := ![1, 0, 1, 0, 2]
  let q₁ : Fin 5 → ℝ := ![2, -2, 5, -10, 23]
  let q₂ : Fin 5 → ℝ := ![1, 1, 3, 6, 17]
  let Q : Fin 3 → Fin 5 → ℝ := ![q₀, q₁, q₂]
  have hsr_vec : ∀ v : Fin 5 → ℝ,
      v ∈ ({q₀, q₁, q₂, (1 / 2 : ℝ) • (q₀ + q₁), (1 / 2 : ℝ) • (q₁ + q₂),
            (1 / 2 : ℝ) • (q₂ + q₀)} : Set (Fin 5 → ℝ)) →
      IsRealizableCons v ∧ hyqmomSpectralRadius v < 10 := by
    rintro v (rfl | rfl | rfl | rfl | rfl | rfl) <;>
    · refine ⟨by
        rw [isRealizableCons_iff]
        simp only [q₀, q₁, q₂, densityOfCons_apply, pressureOfCons_apply, kurtosisOfCons_apply,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
          Matrix.tail_cons]
        norm_num, ?_⟩
      refine hyqmomSpectralRadius_lt_ten_of_prim_bounds ?_ ?_ ?_ <;>
      · simp only [q₀, q₁, q₂, velocityOfCons_apply, pressureOfCons_apply, heatFluxOfCons_apply,
          hyqmomEigA_def, consToPrim_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
        norm_num
  have hQ_real : ∀ i : Fin 3, IsRealizableCons (Q i) := fun i ↦ by
    rcases fin3_cases i with rfl | rfl | rfl
    · exact (hsr_vec q₀ (by simp)).1
    · exact (hsr_vec q₁ (by simp)).1
    · exact (hsr_vec q₂ (by simp)).1
  have hsup_lt : (Finset.univ.sup' Finset.univ_nonempty fun i : Fin 3 ↦
      rusanovInterfaceSpeed hyqmomSpectralRadius (Q i) (Q (i + 1))) < 10 := by
    rw [Finset.sup'_lt_iff]; intro i _; rw [rusanovInterfaceSpeed_def, max_lt_iff, max_lt_iff]
    rcases fin3_cases i with rfl | rfl | rfl
    · exact ⟨(hsr_vec q₀ (by simp)).2, (hsr_vec q₁ (by simp)).2,
        (hsr_vec ((1 / 2 : ℝ) • (q₀ + q₁)) (by simp)).2⟩
    · exact ⟨(hsr_vec q₁ (by simp)).2, (hsr_vec q₂ (by simp)).2,
        (hsr_vec ((1 / 2 : ℝ) • (q₁ + q₂)) (by simp)).2⟩
    · rw [show (2 : Fin 3) + 1 = 0 by decide]
      exact ⟨(hsr_vec q₂ (by simp)).2, (hsr_vec q₀ (by simp)).2,
        (hsr_vec ((1 / 2 : ℝ) • (q₂ + q₀)) (by simp)).2⟩
  have hcfl : ((1 / 20 : ℝ) / 1) * (Finset.univ.sup' Finset.univ_nonempty fun i : Fin 3 ↦
      rusanovInterfaceSpeed hyqmomSpectralRadius (Q i) (Q (i + 1))) < 1 := by linarith
  have h01 : Q 0 ≠ Q 1 := fun h ↦ by have h0 := congrFun h 0; norm_num [Q, q₀, q₁] at h0
  have h12 : Q 1 ≠ Q 2 := fun h ↦ by have h0 := congrFun h 0; norm_num [Q, q₁, q₂] at h0
  have hh1 : heatFluxOfCons (Q 1) ≠ 0 := by
    simp only [Q, q₁, heatFluxOfCons_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; norm_num
  exact ⟨Q, 1 / 20, 1, by norm_num, one_pos, h01, h12, hh1, hQ_real, hcfl,
    rusanovScheme_positivity_preserving (fun _ _ ↦ le_rfl) (by norm_num) one_pos hQ_real hcfl⟩

end RusanovPositivityMain
end Papers.arxiv_2111_03709
