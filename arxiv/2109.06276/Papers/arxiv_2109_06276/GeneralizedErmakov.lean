module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonios Mitsopoulos, Michael Tsamparlis,
   "The generalized Ermakov conservative system: A discussion", arXiv:2109.06276 (v1),
   https://arxiv.org/abs/2109.06276, DOI: https://doi.org/10.1140/epjp/s13360-021-01946-3.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Ermakov
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The 2d Generalized Ermakov System and Its Conservative Integrable Subfamily

Formalization of Sections 2 and 3 of Mitsopoulos and Tsamparlis (`arXiv:2109.06276v1`),
establishing the equivalences among the original `(f, g)` system, the rescaled `(F, G)`
representation, Leach's coordinate-time autonomization via an auxiliary 1d Hill oscillator,
non-conservativeness of the general autonomous system, the conservative integrable potential
`V(X, Y) = N(Y / X) / X ^ 2` with its Ermakov first integral `I₀` and Hamiltonian `H`, and the
harmonic-oscillator / Lewis-invariant specialization `N(u) = u ^ (-2) / 2`. All results are proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2109_06276.IsGenErmakovOrigOn`, `Papers.arxiv_2109_06276.IsGenErmakovOrig`,
  `Papers.arxiv_2109_06276.ermakovFirstIntegralOrig`,
  `Papers.arxiv_2109_06276.ermakovFirstIntegralOrigIntegral`: original `(f, g)` generalized
  Ermakov system and its antiderivative and definite-integral first integrals.
* `Papers.arxiv_2109_06276.IsGenErmakovRescaledOn`,
  `Papers.arxiv_2109_06276.IsGenErmakovRescaled`,
  `Papers.arxiv_2109_06276.isGenErmakovOrigOn_iff_rescaled`,
  `Papers.arxiv_2109_06276.ermakovFirstIntegralRescaled`,
  `Papers.arxiv_2109_06276.ermakovFirstIntegralRescaledIntegral`: rescaled `(F, G)` system,
  equivalence with the `(f, g)` system, and conservation of `I₀`.
* `Papers.arxiv_2109_06276.IsAutonomousErmakovOn`,
  `Papers.arxiv_2109_06276.IsAutonomousErmakov`,
  `Papers.arxiv_2109_06276.isGenErmakovRescaledOn_leach_iff`,
  `Papers.arxiv_2109_06276.not_forall_exists_potential_autonomousErmakov`: Leach gauge-time
  autonomization, Wronskian and ratio invariance, and non-conservativeness for general `(F, G)`.
* `Papers.arxiv_2109_06276.planarAngularMomentum`,
  `norm_sq_euclideanPlane`, `inner_euclideanPlane`,
  `Papers.arxiv_2109_06276.integrablePotentialV21`,
  `Papers.arxiv_2109_06276.firstIntegralI11`,
  `Papers.arxiv_2109_06276.ermakovPotential`,
  `Papers.arxiv_2109_06276.conservativeErmakovF`,
  `Papers.arxiv_2109_06276.conservativeErmakovG`,
  `Papers.arxiv_2109_06276.ermakovI0`,
  `Papers.arxiv_2109_06276.ermakovHamiltonian`,
  `Papers.arxiv_2109_06276.IsGenErmakovConservativeOrigOn`,
  `Papers.arxiv_2109_06276.lewisInvariant`: conservative 2d Ermakov potential on
  `EuclideanSpace ℝ (Fin 2)`, its first integrals `I₀ = I₁₁` and `H`, original-coordinate form,
  and reduction for `N(u) = u ^ (-2) / 2` to the 1d oscillator and Lewis invariant.

## Source correspondence

- `main.tex`, Section 2 (`\label{sec.erma.automous}`, lines 82–145):
  `\label{eq.erm1a}`, `\label{eq.erm1b}`, `\label{eq.erm2}`, `\label{eq.erm3a}`, `\label{eq.erm3b}`,
  `\label{eq.erm4}`, `\label{eq.erm5}`, `\label{eq.erm6}`, `\label{eq.erm7a}`, `\label{eq.erm7b}`,
  `\label{eq.erm8}`, and non-conservativeness at line 143.
- `main.tex`, Section 3 (`\label{sec.erma.integrability}`,
  lines 147–206): `\label{eq.ermint3a}`, `\label{eq.ermint3b}`, `\label{eq.ermint8a}`,
  `\label{eq.ermint8b}`, `\label{eq.ermint4b}`, `\label{eq.ermint4c}`, `\label{eq.ermint7a}`,
  `\label{eq.ermint7b}`, `\label{eq.ermint9a}`, `\label{eq.ermint9b}`, `\label{eq.ermint9c}`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2109_06276

open Filter MeasureTheory PaperLib Set
open scoped Topology

/-! ### Private Calculus and Euclidean Plane Helpers -/

private lemma eq_of_hasDerivAt_zero_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ∀ w ∈ Icc a b, HasDerivAt f 0 w) : f a = f b := by
  have hcont : ContinuousOn f (Icc a b) := fun w hw ↦ (hf w hw).continuousAt.continuousWithinAt
  obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hab hcont
    fun w hw ↦ hf w (Ioo_subset_Icc_self hw)
  have hsub := (div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hab.ne')
  linarith

private lemma eq_of_hasDerivAt_zero_on_ordConnected {J : Set ℝ} (hJ : J.OrdConnected)
    {f : ℝ → ℝ} (hf : ∀ w ∈ J, HasDerivAt f 0 w) {t t₀ : ℝ} (ht : t ∈ J) (ht₀ : t₀ ∈ J) :
    f t = f t₀ := by
  rcases lt_trichotomy t t₀ with hlt | rfl | hgt
  · exact eq_of_hasDerivAt_zero_Icc hlt fun w hw ↦ hf w (hJ.out ht ht₀ hw)
  · rfl
  · exact (eq_of_hasDerivAt_zero_Icc hgt fun w hw ↦ hf w (hJ.out ht₀ ht hw)).symm

private lemma hasDerivAt_integral_of_continuousOn_compl_zero {h : ℝ → ℝ} {u₀ b : ℝ}
    (hh : ContinuousOn h ({0}ᶜ : Set ℝ)) (hb : b ≠ 0) (h0 : (0 : ℝ) ∉ uIcc u₀ b) :
    HasDerivAt (fun u ↦ ∫ w in u₀..u, h w) (h b) b := by
  have hint : IntervalIntegrable h volume u₀ b :=
    (hh.mono fun w hw hz ↦ h0 (by simpa [mem_compl_singleton_iff] using hz ▸ hw)).intervalIntegrable
  exact intervalIntegral.integral_hasDerivAt_right hint
    (hh.stronglyMeasurableAtFilter isOpen_compl_singleton b hb)
    (hh.continuousAt (isOpen_compl_singleton.mem_nhds hb))

private lemma ext_euclideanPlane {p r : EuclideanSpace ℝ (Fin 2)}
    (h0 : p 0 = r 0) (h1 : p 1 = r 1) : p = r := by
  ext i; fin_cases i
  · exact h0
  · exact h1

private lemma hasDerivAt_coord {q : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ}
    (hq : DifferentiableAt ℝ q T) (i : Fin 2) :
    HasDerivAt (fun s ↦ q s i) (deriv q T i) T :=
  (@EuclideanSpace.proj (Fin 2) ℝ _ i).hasFDerivAt.comp_hasDerivAt T hq.hasDerivAt

private lemma hasDerivAt_plane_vec {x y : ℝ → ℝ} {dx dy s : ℝ}
    (hx : HasDerivAt x dx s) (hy : HasDerivAt y dy s) :
    HasDerivAt (fun r ↦ !₂[x r, y r]) !₂[dx, dy] s := by
  have hlin : (fun r ↦ !₂[x r, y r]) = fun r ↦
      x r • EuclideanSpace.single 0 (1 : ℝ) + y r • EuclideanSpace.single 1 (1 : ℝ) := by
    ext r i; fin_cases i <;> simp
  rw [hlin]
  refine ((hx.smul_const _).add (hy.smul_const _)).congr_deriv ?_
  ext i; fin_cases i <;> simp

private lemma hasGradientAt_of_hasFDerivAt_plane {V : EuclideanSpace ℝ (Fin 2) → ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} {g₀ g₁ : ℝ}
    (hV : HasFDerivAt V
      (g₀ • @EuclideanSpace.proj (Fin 2) ℝ _ 0 + g₁ • @EuclideanSpace.proj (Fin 2) ℝ _ 1) q) :
    HasGradientAt V !₂[g₀, g₁] q := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hV.congr_fderiv ?_
  ext w
  simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-! ### 1. The 2d Generalized Ermakov System in `(f, g)` and `(F, G)` Coordinates -/

/-- Local solution predicate for the 2d generalized Ermakov system in `(f, g)` form on `S ⊆ ℝ`. -/
def IsGenErmakovOrigOn (ω f g x y : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, x t ≠ 0 ∧ y t ≠ 0 ∧
    DifferentiableAt ℝ x t ∧ DifferentiableAt ℝ y t ∧
    DifferentiableAt ℝ (deriv x) t ∧ DifferentiableAt ℝ (deriv y) t ∧
    deriv (deriv x) t = -(ω t) ^ 2 * x t + 1 / (x t ^ 2 * y t) * f (y t / x t) ∧
    deriv (deriv y) t = -(ω t) ^ 2 * y t + 1 / (x t * y t ^ 2) * g (x t / y t)

/-- Definitional unfolding of `IsGenErmakovOrigOn`. -/
theorem isGenErmakovOrigOn_def (ω f g x y : ℝ → ℝ) (S : Set ℝ) :
    IsGenErmakovOrigOn ω f g x y S = (∀ t ∈ S, x t ≠ 0 ∧ y t ≠ 0 ∧
      DifferentiableAt ℝ x t ∧ DifferentiableAt ℝ y t ∧
      DifferentiableAt ℝ (deriv x) t ∧ DifferentiableAt ℝ (deriv y) t ∧
      deriv (deriv x) t = -(ω t) ^ 2 * x t + 1 / (x t ^ 2 * y t) * f (y t / x t) ∧
      deriv (deriv y) t = -(ω t) ^ 2 * y t + 1 / (x t * y t ^ 2) * g (x t / y t)) := by rfl

/-- Pointwise characterization of `IsGenErmakovOrigOn`. -/
@[simp, grind =]
theorem isGenErmakovOrigOn_iff {ω f g x y : ℝ → ℝ} {S : Set ℝ} :
    IsGenErmakovOrigOn ω f g x y S ↔ ∀ t ∈ S, x t ≠ 0 ∧ y t ≠ 0 ∧
      DifferentiableAt ℝ x t ∧ DifferentiableAt ℝ y t ∧
      DifferentiableAt ℝ (deriv x) t ∧ DifferentiableAt ℝ (deriv y) t ∧
      deriv (deriv x) t = -(ω t) ^ 2 * x t + 1 / (x t ^ 2 * y t) * f (y t / x t) ∧
      deriv (deriv y) t = -(ω t) ^ 2 * y t + 1 / (x t * y t ^ 2) * g (x t / y t) := Iff.rfl

/-- Global solution predicate for the 2d generalized Ermakov system in `(f, g)` form on `ℝ`. -/
def IsGenErmakovOrig (ω f g x y : ℝ → ℝ) : Prop :=
  IsGenErmakovOrigOn ω f g x y univ

/-- Definitional unfolding of `IsGenErmakovOrig`. -/
theorem isGenErmakovOrig_def (ω f g x y : ℝ → ℝ) :
    IsGenErmakovOrig ω f g x y = IsGenErmakovOrigOn ω f g x y univ := by rfl

/-- Pointwise characterization of `IsGenErmakovOrig`. -/
@[simp, grind =]
theorem isGenErmakovOrig_iff {ω f g x y : ℝ → ℝ} :
    IsGenErmakovOrig ω f g x y ↔ ∀ t : ℝ, x t ≠ 0 ∧ y t ≠ 0 ∧
      DifferentiableAt ℝ x t ∧ DifferentiableAt ℝ y t ∧
      DifferentiableAt ℝ (deriv x) t ∧ DifferentiableAt ℝ (deriv y) t ∧
      deriv (deriv x) t = -(ω t) ^ 2 * x t + 1 / (x t ^ 2 * y t) * f (y t / x t) ∧
      deriv (deriv y) t = -(ω t) ^ 2 * y t + 1 / (x t * y t ^ 2) * g (x t / y t) := by
  simp [IsGenErmakovOrig]

/-- Equivalence between `IsGenErmakovOrigOn` on `Set.univ` and `IsGenErmakovOrig`. -/
theorem isGenErmakovOrigOn_univ {ω f g x y : ℝ → ℝ} :
    IsGenErmakovOrigOn ω f g x y univ ↔ IsGenErmakovOrig ω f g x y := Iff.rfl

/-- The Ermakov first integral in `(f, g)` antiderivative form. -/
noncomputable def ermakovFirstIntegralOrig (Φf Φg : ℝ → ℝ) (x dx y dy : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x * dy - y * dx) ^ 2 + Φf (y / x) + Φg (x / y)

/-- Unapplied unfolding of `ermakovFirstIntegralOrig`. -/
theorem ermakovFirstIntegralOrig_def (Φf Φg : ℝ → ℝ) :
    ermakovFirstIntegralOrig Φf Φg =
      fun x dx y dy ↦ (1 / 2 : ℝ) * (x * dy - y * dx) ^ 2 + Φf (y / x) + Φg (x / y) := by rfl

/-- Pointwise evaluation of `ermakovFirstIntegralOrig`. -/
@[simp, grind =]
theorem ermakovFirstIntegralOrig_apply (Φf Φg : ℝ → ℝ) (x dx y dy : ℝ) :
    ermakovFirstIntegralOrig Φf Φg x dx y dy =
      (1 / 2 : ℝ) * (x * dy - y * dx) ^ 2 + Φf (y / x) + Φg (x / y) := by rfl

/-- The Ermakov first integral in `(f, g)` definite-integral form. -/
noncomputable def ermakovFirstIntegralOrigIntegral (f g : ℝ → ℝ) (u₀ v₀ x dx y dy : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x * dy - y * dx) ^ 2 + (∫ u in u₀..(y / x), f u) + (∫ v in v₀..(x / y), g v)

/-- Unapplied unfolding of `ermakovFirstIntegralOrigIntegral`. -/
theorem ermakovFirstIntegralOrigIntegral_def (f g : ℝ → ℝ) :
    ermakovFirstIntegralOrigIntegral f g = fun u₀ v₀ x dx y dy ↦
      (1 / 2 : ℝ) * (x * dy - y * dx) ^ 2 + (∫ u in u₀..(y / x), f u) +
        (∫ v in v₀..(x / y), g v) := by rfl

/-- Pointwise evaluation of `ermakovFirstIntegralOrigIntegral`. -/
@[simp, grind =]
theorem ermakovFirstIntegralOrigIntegral_apply (f g : ℝ → ℝ) (u₀ v₀ x dx y dy : ℝ) :
    ermakovFirstIntegralOrigIntegral f g u₀ v₀ x dx y dy =
      (1 / 2 : ℝ) * (x * dy - y * dx) ^ 2 + (∫ u in u₀..(y / x), f u) +
        (∫ v in v₀..(x / y), g v) := by rfl

/-- Vanishing time derivative of `ermakovFirstIntegralOrig` along any `(f, g)` Ermakov solution. -/
theorem hasDerivAt_ermakovFirstIntegralOrig {ω f g Φf Φg x y : ℝ → ℝ} {S : Set ℝ} {t : ℝ}
    (hsol : IsGenErmakovOrigOn ω f g x y S) (ht : t ∈ S)
    (hΦf : HasDerivAt Φf (f (y t / x t)) (y t / x t))
    (hΦg : HasDerivAt Φg (g (x t / y t)) (x t / y t)) :
    HasDerivAt
      (fun s ↦ ermakovFirstIntegralOrig Φf Φg (x s) (deriv x s) (y s) (deriv y s)) 0 t := by
  obtain ⟨hx0, hy0, hdx, hdy, hddx, hddy, hodex, hodey⟩ := hsol t ht
  have hw : HasDerivAt (fun s ↦ x s * deriv y s - y s * deriv x s)
      (x t * deriv (deriv y) t - y t * deriv (deriv x) t) t := by
    refine ((hdx.hasDerivAt.mul hddy.hasDerivAt).sub
      (hdy.hasDerivAt.mul hddx.hasDerivAt)).congr_deriv (by ring)
  have hw2 : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (x s * deriv y s - y s * deriv x s) ^ 2)
      ((x t * deriv y t - y t * deriv x t) *
        (x t * deriv (deriv y) t - y t * deriv (deriv x) t)) t :=
    ((hw.pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  refine ((hw2.add (hΦf.comp t (hdy.hasDerivAt.div hdx.hasDerivAt hx0))).add
    (hΦg.comp t (hdx.hasDerivAt.div hdy.hasDerivAt hy0))).congr_deriv ?_
  rw [hodex, hodey]; field_simp [hx0, hy0]; ring

/-- Constancy of `ermakovFirstIntegralOrig` on order-connected time intervals. -/
theorem ermakovFirstIntegralOrig_eq_on_ordConnected {J : Set ℝ} (hJ : J.OrdConnected)
    {ω f g Φf Φg x y : ℝ → ℝ} (hsol : IsGenErmakovOrigOn ω f g x y J)
    (hΦf : ∀ s ∈ J, HasDerivAt Φf (f (y s / x s)) (y s / x s))
    (hΦg : ∀ s ∈ J, HasDerivAt Φg (g (x s / y s)) (x s / y s))
    {t t₀ : ℝ} (ht : t ∈ J) (ht₀ : t₀ ∈ J) :
    ermakovFirstIntegralOrig Φf Φg (x t) (deriv x t) (y t) (deriv y t) =
      ermakovFirstIntegralOrig Φf Φg (x t₀) (deriv x t₀) (y t₀) (deriv y t₀) :=
  eq_of_hasDerivAt_zero_on_ordConnected hJ
    (fun s hs ↦ hasDerivAt_ermakovFirstIntegralOrig hsol hs (hΦf s hs) (hΦg s hs)) ht ht₀

/-- Vanishing time derivative of `ermakovFirstIntegralOrigIntegral` for continuous `f` and `g`. -/
theorem hasDerivAt_ermakovFirstIntegralOrigIntegral {ω f g x y : ℝ → ℝ} {S : Set ℝ}
    {u₀ v₀ t : ℝ} (hsol : IsGenErmakovOrigOn ω f g x y S) (ht : t ∈ S)
    (hf : Continuous f) (hg : Continuous g) :
    HasDerivAt
      (fun s ↦ ermakovFirstIntegralOrigIntegral f g u₀ v₀ (x s) (deriv x s) (y s) (deriv y s))
      0 t :=
  hasDerivAt_ermakovFirstIntegralOrig hsol ht
    (hf.integral_hasStrictDerivAt u₀ (y t / x t)).hasDerivAt
    (hg.integral_hasStrictDerivAt v₀ (x t / y t)).hasDerivAt

/-- Constancy of `ermakovFirstIntegralOrigIntegral` on order-connected intervals. -/
theorem ermakovFirstIntegralOrigIntegral_eq_on_ordConnected {J : Set ℝ} (hJ : J.OrdConnected)
    {ω f g x y : ℝ → ℝ} {u₀ v₀ : ℝ} (hsol : IsGenErmakovOrigOn ω f g x y J)
    (hf : Continuous f) (hg : Continuous g) {t t₀ : ℝ} (ht : t ∈ J) (ht₀ : t₀ ∈ J) :
    ermakovFirstIntegralOrigIntegral f g u₀ v₀ (x t) (deriv x t) (y t) (deriv y t) =
      ermakovFirstIntegralOrigIntegral f g u₀ v₀ (x t₀) (deriv x t₀) (y t₀) (deriv y t₀) :=
  eq_of_hasDerivAt_zero_on_ordConnected hJ
    (fun _ hs ↦ hasDerivAt_ermakovFirstIntegralOrigIntegral hsol hs hf hg) ht ht₀

/-- Local solution predicate for the rescaled `(F, G)` generalized Ermakov system on `S ⊆ ℝ`. -/
def IsGenErmakovRescaledOn (ω F G x y : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, x t ≠ 0 ∧ y t ≠ 0 ∧
    DifferentiableAt ℝ x t ∧ DifferentiableAt ℝ y t ∧
    DifferentiableAt ℝ (deriv x) t ∧ DifferentiableAt ℝ (deriv y) t ∧
    deriv (deriv x) t = -(ω t) ^ 2 * x t + 1 / x t ^ 3 * F (y t / x t) ∧
    deriv (deriv y) t = -(ω t) ^ 2 * y t + 1 / y t ^ 3 * G (y t / x t)

/-- Definitional unfolding of `IsGenErmakovRescaledOn`. -/
theorem isGenErmakovRescaledOn_def (ω F G x y : ℝ → ℝ) (S : Set ℝ) :
    IsGenErmakovRescaledOn ω F G x y S = (∀ t ∈ S, x t ≠ 0 ∧ y t ≠ 0 ∧
      DifferentiableAt ℝ x t ∧ DifferentiableAt ℝ y t ∧
      DifferentiableAt ℝ (deriv x) t ∧ DifferentiableAt ℝ (deriv y) t ∧
      deriv (deriv x) t = -(ω t) ^ 2 * x t + 1 / x t ^ 3 * F (y t / x t) ∧
      deriv (deriv y) t = -(ω t) ^ 2 * y t + 1 / y t ^ 3 * G (y t / x t)) := by rfl

/-- Pointwise characterization of `IsGenErmakovRescaledOn`. -/
@[simp, grind =]
theorem isGenErmakovRescaledOn_iff {ω F G x y : ℝ → ℝ} {S : Set ℝ} :
    IsGenErmakovRescaledOn ω F G x y S ↔ ∀ t ∈ S, x t ≠ 0 ∧ y t ≠ 0 ∧
      DifferentiableAt ℝ x t ∧ DifferentiableAt ℝ y t ∧
      DifferentiableAt ℝ (deriv x) t ∧ DifferentiableAt ℝ (deriv y) t ∧
      deriv (deriv x) t = -(ω t) ^ 2 * x t + 1 / x t ^ 3 * F (y t / x t) ∧
      deriv (deriv y) t = -(ω t) ^ 2 * y t + 1 / y t ^ 3 * G (y t / x t) := Iff.rfl

/-- Global solution predicate for the rescaled `(F, G)` generalized Ermakov system on `ℝ`. -/
def IsGenErmakovRescaled (ω F G x y : ℝ → ℝ) : Prop :=
  IsGenErmakovRescaledOn ω F G x y univ

/-- Definitional unfolding of `IsGenErmakovRescaled`. -/
theorem isGenErmakovRescaled_def (ω F G x y : ℝ → ℝ) :
    IsGenErmakovRescaled ω F G x y = IsGenErmakovRescaledOn ω F G x y univ := by rfl

/-- Pointwise characterization of `IsGenErmakovRescaled`. -/
@[simp, grind =]
theorem isGenErmakovRescaled_iff {ω F G x y : ℝ → ℝ} :
    IsGenErmakovRescaled ω F G x y ↔ ∀ t : ℝ, x t ≠ 0 ∧ y t ≠ 0 ∧
      DifferentiableAt ℝ x t ∧ DifferentiableAt ℝ y t ∧
      DifferentiableAt ℝ (deriv x) t ∧ DifferentiableAt ℝ (deriv y) t ∧
      deriv (deriv x) t = -(ω t) ^ 2 * x t + 1 / x t ^ 3 * F (y t / x t) ∧
      deriv (deriv y) t = -(ω t) ^ 2 * y t + 1 / y t ^ 3 * G (y t / x t) := by
  simp [IsGenErmakovRescaled]

/-- Equivalence between `IsGenErmakovRescaledOn` on `Set.univ` and `IsGenErmakovRescaled`. -/
theorem isGenErmakovRescaledOn_univ {ω F G x y : ℝ → ℝ} :
    IsGenErmakovRescaledOn ω F G x y univ ↔ IsGenErmakovRescaled ω F G x y := Iff.rfl

/-- Equivalence between the `(f, g)` and `(F, G)` generalized Ermakov systems under
`f(y/x) = (y/x) F(y/x)` and `g(x/y) = (x/y) G(y/x)`. -/
theorem isGenErmakovOrigOn_iff_rescaled {ω f g F G x y : ℝ → ℝ} {S : Set ℝ}
    (hf : ∀ t ∈ S, f (y t / x t) = (y t / x t) * F (y t / x t))
    (hg : ∀ t ∈ S, g (x t / y t) = (x t / y t) * G (y t / x t)) :
    IsGenErmakovOrigOn ω f g x y S ↔ IsGenErmakovRescaledOn ω F G x y S := by
  refine forall₂_congr fun t ht ↦ ?_
  by_cases hx : x t = 0
  · simp [hx]
  by_cases hy : y t = 0
  · simp [hy]
  have hxeq : 1 / (x t ^ 2 * y t) * f (y t / x t) = 1 / x t ^ 3 * F (y t / x t) := by
    rw [hf t ht]; field_simp [hx, hy]
  have hyeq : 1 / (x t * y t ^ 2) * g (x t / y t) = 1 / y t ^ 3 * G (y t / x t) := by
    rw [hg t ht]; field_simp [hx, hy]
  rw [hxeq, hyeq]

/-- The Ermakov first integral in rescaled single-antiderivative form. -/
noncomputable def ermakovFirstIntegralRescaled (Ψ : ℝ → ℝ) (x dx y dy : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x * dy - y * dx) ^ 2 + Ψ (y / x)

/-- Unapplied unfolding of `ermakovFirstIntegralRescaled`. -/
theorem ermakovFirstIntegralRescaled_def (Ψ : ℝ → ℝ) :
    ermakovFirstIntegralRescaled Ψ =
      fun x dx y dy ↦ (1 / 2 : ℝ) * (x * dy - y * dx) ^ 2 + Ψ (y / x) := by rfl

/-- Pointwise evaluation of `ermakovFirstIntegralRescaled`. -/
@[simp, grind =]
theorem ermakovFirstIntegralRescaled_apply (Ψ : ℝ → ℝ) (x dx y dy : ℝ) :
    ermakovFirstIntegralRescaled Ψ x dx y dy =
      (1 / 2 : ℝ) * (x * dy - y * dx) ^ 2 + Ψ (y / x) := by rfl

/-- The Ermakov first integral in rescaled `(F, G)` definite-integral form. -/
noncomputable def ermakovFirstIntegralRescaledIntegral (F G : ℝ → ℝ) (u₀ x dx y dy : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x * dy - y * dx) ^ 2 + ∫ u in u₀..(y / x), (u * F u - u ^ (-3 : ℤ) * G u)

/-- Unapplied unfolding of `ermakovFirstIntegralRescaledIntegral`. -/
theorem ermakovFirstIntegralRescaledIntegral_def (F G : ℝ → ℝ) :
    ermakovFirstIntegralRescaledIntegral F G = fun u₀ x dx y dy ↦
      (1 / 2 : ℝ) * (x * dy - y * dx) ^ 2 +
        ∫ u in u₀..(y / x), (u * F u - u ^ (-3 : ℤ) * G u) := by rfl

/-- Pointwise evaluation of `ermakovFirstIntegralRescaledIntegral`. -/
@[simp, grind =]
theorem ermakovFirstIntegralRescaledIntegral_apply (F G : ℝ → ℝ) (u₀ x dx y dy : ℝ) :
    ermakovFirstIntegralRescaledIntegral F G u₀ x dx y dy =
      (1 / 2 : ℝ) * (x * dy - y * dx) ^ 2 +
        ∫ u in u₀..(y / x), (u * F u - u ^ (-3 : ℤ) * G u) := by rfl

/-- Algebraic identity equating the `(f, g)` antiderivative first integral with the rescaled form
for `Ψ(u) = Φf(u) + Φg(u⁻¹)`. -/
theorem ermakovFirstIntegralOrig_eq_rescaled (Φf Φg : ℝ → ℝ) (x dx y dy : ℝ) :
    ermakovFirstIntegralOrig Φf Φg x dx y dy =
      ermakovFirstIntegralRescaled (fun u ↦ Φf u + Φg u⁻¹) x dx y dy := by
  simp [inv_div, add_assoc]

/-- Derivative of the combined antiderivative `u ↦ Φf u + Φg u⁻¹` under `f(u) = u F(u)` and
`g(u⁻¹) = u⁻¹ G(u)`. -/
theorem hasDerivAt_rescaledAntideriv {f g F G Φf Φg : ℝ → ℝ} {u : ℝ} (hu : u ≠ 0)
    (hΦf : HasDerivAt Φf (f u) u) (hΦg : HasDerivAt Φg (g u⁻¹) u⁻¹)
    (hf : f u = u * F u) (hg : g u⁻¹ = u⁻¹ * G u) :
    HasDerivAt (fun w ↦ Φf w + Φg w⁻¹) (u * F u - u ^ (-3 : ℤ) * G u) u := by
  refine (hΦf.add (hΦg.comp u (hasDerivAt_inv hu))).congr_deriv ?_
  rw [hf, hg, zpow_neg, zpow_ofNat]; field_simp [hu]; ring

/-- Vanishing time derivative of `ermakovFirstIntegralRescaled` along a rescaled `(F, G)`
solution. -/
theorem hasDerivAt_ermakovFirstIntegralRescaled {ω F G Ψ x y : ℝ → ℝ} {S : Set ℝ} {t : ℝ}
    (hsol : IsGenErmakovRescaledOn ω F G x y S) (ht : t ∈ S)
    (hΨ : HasDerivAt Ψ
      ((y t / x t) * F (y t / x t) - (y t / x t) ^ (-3 : ℤ) * G (y t / x t)) (y t / x t)) :
    HasDerivAt
      (fun s ↦ ermakovFirstIntegralRescaled Ψ (x s) (deriv x s) (y s) (deriv y s)) 0 t := by
  obtain ⟨hx0, hy0, hdx, hdy, hddx, hddy, hodex, hodey⟩ := hsol t ht
  have hw : HasDerivAt (fun s ↦ x s * deriv y s - y s * deriv x s)
      (x t * deriv (deriv y) t - y t * deriv (deriv x) t) t :=
    ((hdx.hasDerivAt.mul hddy.hasDerivAt).sub
      (hdy.hasDerivAt.mul hddx.hasDerivAt)).congr_deriv (by ring)
  have hw2 : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (x s * deriv y s - y s * deriv x s) ^ 2)
      ((x t * deriv y t - y t * deriv x t) *
        (x t * deriv (deriv y) t - y t * deriv (deriv x) t)) t :=
    ((hw.pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  refine (hw2.add (hΨ.comp t (hdy.hasDerivAt.div hdx.hasDerivAt hx0))).congr_deriv ?_
  rw [hodex, hodey, zpow_neg, zpow_ofNat]; field_simp [hx0, hy0]; ring

/-- Constancy of `ermakovFirstIntegralRescaled` on order-connected time intervals. -/
theorem ermakovFirstIntegralRescaled_eq_on_ordConnected {J : Set ℝ} (hJ : J.OrdConnected)
    {ω F G Ψ x y : ℝ → ℝ} (hsol : IsGenErmakovRescaledOn ω F G x y J)
    (hΨ : ∀ s ∈ J, HasDerivAt Ψ
      ((y s / x s) * F (y s / x s) - (y s / x s) ^ (-3 : ℤ) * G (y s / x s)) (y s / x s))
    {t t₀ : ℝ} (ht : t ∈ J) (ht₀ : t₀ ∈ J) :
    ermakovFirstIntegralRescaled Ψ (x t) (deriv x t) (y t) (deriv y t) =
      ermakovFirstIntegralRescaled Ψ (x t₀) (deriv x t₀) (y t₀) (deriv y t₀) :=
  eq_of_hasDerivAt_zero_on_ordConnected hJ
    (fun s hs ↦ hasDerivAt_ermakovFirstIntegralRescaled hsol hs (hΨ s hs)) ht ht₀

/-- Vanishing time derivative of `ermakovFirstIntegralRescaledIntegral` when `0` is outside the
integration segment `[u₀, y t / x t]`. -/
theorem hasDerivAt_ermakovFirstIntegralRescaledIntegral {ω F G x y : ℝ → ℝ} {S : Set ℝ}
    {u₀ t : ℝ} (hsol : IsGenErmakovRescaledOn ω F G x y S) (ht : t ∈ S)
    (hF : Continuous F) (hG : Continuous G) (h0 : (0 : ℝ) ∉ uIcc u₀ (y t / x t)) :
    HasDerivAt
      (fun s ↦ ermakovFirstIntegralRescaledIntegral F G u₀ (x s) (deriv x s) (y s) (deriv y s))
      0 t := by
  obtain ⟨hx0, hy0, _⟩ := hsol t ht
  have hcont : ContinuousOn (fun u : ℝ ↦ u * F u - u ^ (-3 : ℤ) * G u) ({0}ᶜ : Set ℝ) :=
    (continuousOn_id.mul hF.continuousOn).sub
      ((continuousOn_id.zpow₀ (-3) fun _ hu ↦ Or.inl hu).mul hG.continuousOn)
  exact hasDerivAt_ermakovFirstIntegralRescaled hsol ht
    (hasDerivAt_integral_of_continuousOn_compl_zero hcont (div_ne_zero hy0 hx0) h0)

/-- Constancy of `ermakovFirstIntegralRescaledIntegral` on order-connected intervals avoiding
`0`. -/
theorem ermakovFirstIntegralRescaledIntegral_eq_on_ordConnected {J : Set ℝ} (hJ : J.OrdConnected)
    {ω F G x y : ℝ → ℝ} {u₀ : ℝ} (hsol : IsGenErmakovRescaledOn ω F G x y J)
    (hF : Continuous F) (hG : Continuous G) (h0 : ∀ s ∈ J, (0 : ℝ) ∉ uIcc u₀ (y s / x s))
    {t t₀ : ℝ} (ht : t ∈ J) (ht₀ : t₀ ∈ J) :
    ermakovFirstIntegralRescaledIntegral F G u₀ (x t) (deriv x t) (y t) (deriv y t) =
      ermakovFirstIntegralRescaledIntegral F G u₀ (x t₀) (deriv x t₀) (y t₀) (deriv y t₀) :=
  eq_of_hasDerivAt_zero_on_ordConnected hJ
    (fun s hs ↦ hasDerivAt_ermakovFirstIntegralRescaledIntegral hsol hs hF hG (h0 s hs)) ht ht₀

/-! ### 2. Leach Coordinate-Time Autonomization and Non-Conservativeness -/

/-- Local solution predicate for the autonomous 2d Ermakov system on `U ⊆ ℝ`. -/
def IsAutonomousErmakovOn (F G X Y : ℝ → ℝ) (U : Set ℝ) : Prop :=
  ∀ T ∈ U, X T ≠ 0 ∧ Y T ≠ 0 ∧
    DifferentiableAt ℝ X T ∧ DifferentiableAt ℝ Y T ∧
    DifferentiableAt ℝ (deriv X) T ∧ DifferentiableAt ℝ (deriv Y) T ∧
    deriv (deriv X) T = 1 / X T ^ 3 * F (Y T / X T) ∧
    deriv (deriv Y) T = 1 / Y T ^ 3 * G (Y T / X T)

/-- Definitional unfolding of `IsAutonomousErmakovOn`. -/
theorem isAutonomousErmakovOn_def (F G X Y : ℝ → ℝ) (U : Set ℝ) :
    IsAutonomousErmakovOn F G X Y U = (∀ T ∈ U, X T ≠ 0 ∧ Y T ≠ 0 ∧
      DifferentiableAt ℝ X T ∧ DifferentiableAt ℝ Y T ∧
      DifferentiableAt ℝ (deriv X) T ∧ DifferentiableAt ℝ (deriv Y) T ∧
      deriv (deriv X) T = 1 / X T ^ 3 * F (Y T / X T) ∧
      deriv (deriv Y) T = 1 / Y T ^ 3 * G (Y T / X T)) := by rfl

/-- Pointwise characterization of `IsAutonomousErmakovOn`. -/
@[simp, grind =]
theorem isAutonomousErmakovOn_iff {F G X Y : ℝ → ℝ} {U : Set ℝ} :
    IsAutonomousErmakovOn F G X Y U ↔ ∀ T ∈ U, X T ≠ 0 ∧ Y T ≠ 0 ∧
      DifferentiableAt ℝ X T ∧ DifferentiableAt ℝ Y T ∧
      DifferentiableAt ℝ (deriv X) T ∧ DifferentiableAt ℝ (deriv Y) T ∧
      deriv (deriv X) T = 1 / X T ^ 3 * F (Y T / X T) ∧
      deriv (deriv Y) T = 1 / Y T ^ 3 * G (Y T / X T) := Iff.rfl

/-- Global solution predicate for the autonomous 2d Ermakov system on `ℝ`. -/
def IsAutonomousErmakov (F G X Y : ℝ → ℝ) : Prop :=
  IsAutonomousErmakovOn F G X Y univ

/-- Definitional unfolding of `IsAutonomousErmakov`. -/
theorem isAutonomousErmakov_def (F G X Y : ℝ → ℝ) :
    IsAutonomousErmakov F G X Y = IsAutonomousErmakovOn F G X Y univ := by rfl

/-- Pointwise characterization of `IsAutonomousErmakov`. -/
@[simp, grind =]
theorem isAutonomousErmakov_iff {F G X Y : ℝ → ℝ} :
    IsAutonomousErmakov F G X Y ↔ ∀ T : ℝ, X T ≠ 0 ∧ Y T ≠ 0 ∧
      DifferentiableAt ℝ X T ∧ DifferentiableAt ℝ Y T ∧
      DifferentiableAt ℝ (deriv X) T ∧ DifferentiableAt ℝ (deriv Y) T ∧
      deriv (deriv X) T = 1 / X T ^ 3 * F (Y T / X T) ∧
      deriv (deriv Y) T = 1 / Y T ^ 3 * G (Y T / X T) := by
  simp [IsAutonomousErmakov]

/-- Equivalence between `IsAutonomousErmakovOn` on `Set.univ` and `IsAutonomousErmakov`. -/
theorem isAutonomousErmakovOn_univ {F G X Y : ℝ → ℝ} :
    IsAutonomousErmakovOn F G X Y univ ↔ IsAutonomousErmakov F G X Y := Iff.rfl

/-- The autonomous 2d Ermakov system coincides with the zero-frequency generalized Ermakov
system. -/
theorem isAutonomousErmakovOn_iff_zero_freq {F G X Y : ℝ → ℝ} {U : Set ℝ} :
    IsAutonomousErmakovOn F G X Y U ↔ IsGenErmakovRescaledOn 0 F G X Y U := by
  simp [isAutonomousErmakovOn_iff, isGenErmakovRescaledOn_iff]

/-- Vanishing `T`-derivative of the autonomous Ermakov first integral along
`IsAutonomousErmakovOn`. -/
theorem hasDerivAt_autonomous_ermakovFirstIntegralRescaled {F G Ψ X Y : ℝ → ℝ} {U : Set ℝ} {T : ℝ}
    (hsol : IsAutonomousErmakovOn F G X Y U) (hT : T ∈ U)
    (hΨ : HasDerivAt Ψ
      ((Y T / X T) * F (Y T / X T) - (Y T / X T) ^ (-3 : ℤ) * G (Y T / X T)) (Y T / X T)) :
    HasDerivAt (fun s ↦ ermakovFirstIntegralRescaled Ψ (X s) (deriv X s) (Y s) (deriv Y s)) 0 T :=
  hasDerivAt_ermakovFirstIntegralRescaled (isAutonomousErmakovOn_iff_zero_freq.mp hsol) hT hΨ

/-- Ratio invariance `Y(τ t) / X(τ t) = y(t) / x(t)` under Leach's gauge scaling. -/
theorem leach_ratio_eq {ρ X Y τ : ℝ → ℝ} {t : ℝ} (hρ : ρ t ≠ 0) :
    (ρ t * Y (τ t)) / (ρ t * X (τ t)) = Y (τ t) / X (τ t) :=
  mul_div_mul_left (Y (τ t)) (X (τ t)) hρ

/-- Ratio invariance in `ODE.ermakovGaugeScale` form where `ρ t ≠ 0`. -/
theorem ermakovGaugeScale_div_ermakovGaugeScale {ρ x y : ℝ → ℝ} {t : ℝ} (hρ : ρ t ≠ 0) :
    ODE.ermakovGaugeScale ρ y t / ODE.ermakovGaugeScale ρ x t = y t / x t :=
  mul_div_mul_left (y t) (x t) (inv_ne_zero hρ)

/-- Wronskian invariance `x ẏ - y ẋ = X Y' - Y X'` under Leach's amplitude-time transformation. -/
theorem leach_wronskian_eq {ρ X Y τ : ℝ → ℝ} {t : ℝ} (hρ : ρ t ≠ 0)
    (hdρ : DifferentiableAt ℝ ρ t) (hτ : HasDerivAt τ ((ρ t) ^ (-2 : ℤ)) t)
    (hdX : DifferentiableAt ℝ X (τ t)) (hdY : DifferentiableAt ℝ Y (τ t)) :
    let x := fun s ↦ ρ s * X (τ s)
    let y := fun s ↦ ρ s * Y (τ s)
    x t * deriv y t - y t * deriv x t =
      X (τ t) * deriv Y (τ t) - Y (τ t) * deriv X (τ t) := by
  intro x y
  have hx : HasDerivAt x (deriv ρ t * X (τ t) + (ρ t)⁻¹ * deriv X (τ t)) t := by
    refine (hdρ.hasDerivAt.mul (hdX.hasDerivAt.comp t hτ)).congr_deriv ?_
    dsimp only [Function.comp_apply]; rw [zpow_neg, zpow_ofNat]; field_simp [hρ]
  have hy : HasDerivAt y (deriv ρ t * Y (τ t) + (ρ t)⁻¹ * deriv Y (τ t)) t := by
    refine (hdρ.hasDerivAt.mul (hdY.hasDerivAt.comp t hτ)).congr_deriv ?_
    dsimp only [Function.comp_apply]; rw [zpow_neg, zpow_ofNat]; field_simp [hρ]
  dsimp only [x, y]; rw [hx.deriv, hy.deriv]; field_simp [hρ]; ring

/-- Invariance of `ermakovFirstIntegralRescaled` under Leach's coordinate-time transformation. -/
theorem ermakovFirstIntegralRescaled_leach_eq (Ψ : ℝ → ℝ) {ρ X Y τ : ℝ → ℝ} {t : ℝ}
    (hρ : ρ t ≠ 0) (hdρ : DifferentiableAt ℝ ρ t) (hτ : HasDerivAt τ ((ρ t) ^ (-2 : ℤ)) t)
    (hdX : DifferentiableAt ℝ X (τ t)) (hdY : DifferentiableAt ℝ Y (τ t)) :
    let x := fun s ↦ ρ s * X (τ s)
    let y := fun s ↦ ρ s * Y (τ s)
    ermakovFirstIntegralRescaled Ψ (x t) (deriv x t) (y t) (deriv y t) =
      ermakovFirstIntegralRescaled Ψ (X (τ t)) (deriv X (τ t)) (Y (τ t)) (deriv Y (τ t)) := by
  intro x y
  simp only [ermakovFirstIntegralRescaled_apply]
  rw [leach_wronskian_eq hρ hdρ hτ hdX hdY, leach_ratio_eq hρ]

private lemma leach_second_deriv_open {ω ρ τ v : ℝ → ℝ} {S U : Set ℝ} (hS : IsOpen S)
    (hρ : ODE.IsHillLinearSolOn (fun s ↦ (ω s) ^ 2) ρ S) (hρ_ne : ∀ s ∈ S, ρ s ≠ 0)
    (hτ : ∀ s ∈ S, HasDerivAt τ ((ρ s) ^ (-2 : ℤ)) s) (hmaps : MapsTo τ S U)
    (hv : ∀ T ∈ U, DifferentiableAt ℝ v T) (hv' : ∀ T ∈ U, DifferentiableAt ℝ (deriv v) T)
    {t : ℝ} (ht : t ∈ S) :
    DifferentiableAt ℝ (fun s ↦ ρ s * v (τ s)) t ∧
      DifferentiableAt ℝ (deriv (fun s ↦ ρ s * v (τ s))) t ∧
      deriv (deriv (fun s ↦ ρ s * v (τ s))) t + (ω t) ^ 2 * (ρ t * v (τ t)) =
        (ρ t) ^ (-3 : ℤ) * deriv (deriv v) (τ t) := by
  have h1 : ∀ s ∈ S, HasDerivAt (fun r ↦ ρ r * v (τ r))
      (deriv ρ s * v (τ s) + (ρ s)⁻¹ * deriv v (τ s)) s := fun s hs ↦ by
    have hne := hρ_ne s hs
    refine (((hρ s hs).1.hasDerivAt).mul
      ((hv (τ s) (hmaps hs)).hasDerivAt.comp s (hτ s hs))).congr_deriv ?_
    dsimp only [Function.comp_apply]; rw [zpow_neg, zpow_ofNat]; field_simp [hne]
  have hev : deriv (fun r ↦ ρ r * v (τ r)) =ᶠ[𝓝 t]
      fun s ↦ deriv ρ s * v (τ s) + (ρ s)⁻¹ * deriv v (τ s) := by
    filter_upwards [hS.mem_nhds ht] with s hs using (h1 s hs).deriv
  obtain ⟨hdρ, hdρ', hodeρ⟩ := hρ t ht
  have hne := hρ_ne t ht
  have hp1 := hdρ'.hasDerivAt.mul ((hv (τ t) (hmaps ht)).hasDerivAt.comp t (hτ t ht))
  have hp2 := (hdρ.hasDerivAt.inv hne).mul ((hv' (τ t) (hmaps ht)).hasDerivAt.comp t (hτ t ht))
  have h2 : HasDerivAt (deriv (fun r ↦ ρ r * v (τ r)))
      (deriv (deriv ρ) t * v (τ t) + (ρ t) ^ (-3 : ℤ) * deriv (deriv v) (τ t)) t := by
    refine ((hp1.add hp2).congr_of_eventuallyEq hev).congr_deriv ?_
    dsimp only [Function.comp_apply, Pi.inv_apply]
    rw [zpow_neg, zpow_ofNat, zpow_neg, zpow_ofNat]; field_simp [hne]; ring
  exact ⟨(h1 t ht).differentiableAt, h2.differentiableAt,
    by rw [h2.deriv]; linear_combination v (τ t) * hodeρ⟩

/-- Equivalence between the rescaled generalized Ermakov system for `x(t) = ρ(t) X(τ(t))`,
`y(t) = ρ(t) Y(τ(t))` and the autonomous 2d Ermakov system for `(X, Y)` on open time domains. -/
theorem isGenErmakovRescaledOn_leach_iff {ω F G ρ X Y τ τ_inv : ℝ → ℝ} {S U : Set ℝ}
    (hS : IsOpen S) (hU : IsOpen U)
    (hρ : ODE.IsHillLinearSolOn (fun s ↦ (ω s) ^ 2) ρ S) (hρ_ne : ∀ s ∈ S, ρ s ≠ 0)
    (hτ : ∀ s ∈ S, HasDerivAt τ ((ρ s) ^ (-2 : ℤ)) s)
    (hmaps : MapsTo τ S U) (hmaps_inv : MapsTo τ_inv U S)
    (hright : ∀ T ∈ U, τ (τ_inv T) = T) (hcont_inv : ContinuousOn τ_inv U) :
    IsGenErmakovRescaledOn ω F G (fun s ↦ ρ s * X (τ s)) (fun s ↦ ρ s * Y (τ s)) S ↔
      IsAutonomousErmakovOn F G X Y U := by
  constructor
  · intro hxy
    have hd_inv : ∀ T ∈ U, HasDerivAt τ_inv ((ρ (τ_inv T)) ^ (2 : ℤ)) T := fun T hT ↦ by
      have hne : (ρ (τ_inv T)) ^ (-2 : ℤ) ≠ 0 := zpow_ne_zero (-2) (hρ_ne _ (hmaps_inv hT))
      have hev : ∀ᶠ r in 𝓝 T, τ (τ_inv r) = r := by
        filter_upwards [hU.mem_nhds hT] with r hr using hright r hr
      refine (HasDerivAt.of_local_left_inverse (hcont_inv.continuousAt (hU.mem_nhds hT))
        (hτ _ (hmaps_inv hT)) hne hev).congr_deriv ?_
      rw [← zpow_neg, neg_neg]
    let x := fun s ↦ ρ s * X (τ s)
    let y := fun s ↦ ρ s * Y (τ s)
    have hgauge : ∀ z : ℝ → ℝ, (∀ s ∈ S, DifferentiableAt ℝ z s) →
        (∀ s ∈ S, DifferentiableAt ℝ (deriv z) s) → ∀ T ∈ U,
          DifferentiableAt ℝ (fun r ↦ (ρ (τ_inv r))⁻¹ * z (τ_inv r)) T ∧
          DifferentiableAt ℝ (deriv (fun r ↦ (ρ (τ_inv r))⁻¹ * z (τ_inv r))) T ∧
          deriv (deriv (fun r ↦ (ρ (τ_inv r))⁻¹ * z (τ_inv r))) T =
            (ρ (τ_inv T)) ^ (3 : ℤ) *
              (deriv (deriv z) (τ_inv T) + (ω (τ_inv T)) ^ 2 * z (τ_inv T)) := by
      intro z hz hz' T hT
      have h1 : ∀ r ∈ U, HasDerivAt (fun w ↦ (ρ (τ_inv w))⁻¹ * z (τ_inv w))
          (-deriv ρ (τ_inv r) * z (τ_inv r) + ρ (τ_inv r) * deriv z (τ_inv r)) r := fun r hr ↦ by
        have hs := hmaps_inv hr; have hne := hρ_ne _ hs
        refine ((((hρ _ hs).1.hasDerivAt.comp r (hd_inv r hr)).inv hne).mul
          ((hz _ hs).hasDerivAt.comp r (hd_inv r hr))).congr_deriv ?_
        dsimp only [Function.comp_apply, Pi.inv_apply]; rw [zpow_ofNat]; field_simp [hne]
      have hev : deriv (fun w ↦ (ρ (τ_inv w))⁻¹ * z (τ_inv w)) =ᶠ[𝓝 T]
          fun r ↦ -deriv ρ (τ_inv r) * z (τ_inv r) + ρ (τ_inv r) * deriv z (τ_inv r) := by
        filter_upwards [hU.mem_nhds hT] with r hr using (h1 r hr).deriv
      have hs := hmaps_inv hT; have hne := hρ_ne _ hs
      have hd1 := (((hρ _ hs).2.1.hasDerivAt.comp T (hd_inv T hT)).neg).mul
        ((hz _ hs).hasDerivAt.comp T (hd_inv T hT))
      have hd2 := ((hρ _ hs).1.hasDerivAt.comp T (hd_inv T hT)).mul
        ((hz' _ hs).hasDerivAt.comp T (hd_inv T hT))
      have h2 : HasDerivAt (deriv (fun w ↦ (ρ (τ_inv w))⁻¹ * z (τ_inv w)))
          ((ρ (τ_inv T)) ^ (3 : ℤ) *
            (deriv (deriv z) (τ_inv T) + (ω (τ_inv T)) ^ 2 * z (τ_inv T))) T := by
        refine ((hd1.add hd2).congr_of_eventuallyEq hev).congr_deriv ?_
        dsimp only [Function.comp_apply, Pi.neg_apply]
        rw [hρ.deriv_deriv_eq hs, zpow_ofNat, zpow_ofNat]; field_simp [hne]; ring
      exact ⟨(h1 T hT).differentiableAt, h2.differentiableAt, h2.deriv⟩
    intro T hT
    have hs := hmaps_inv hT
    obtain ⟨hx0, hy0, _, _, _, _, hodex, hodey⟩ := hxy (τ_inv T) hs
    have hX_ev : X =ᶠ[𝓝 T] fun r ↦ (ρ (τ_inv r))⁻¹ * x (τ_inv r) := by
      filter_upwards [hU.mem_nhds hT] with r hr
      dsimp only [x]
      rw [hright r hr, inv_mul_cancel_left₀ (hρ_ne _ (hmaps_inv hr))]
    have hY_ev : Y =ᶠ[𝓝 T] fun r ↦ (ρ (τ_inv r))⁻¹ * y (τ_inv r) := by
      filter_upwards [hU.mem_nhds hT] with r hr
      dsimp only [y]
      rw [hright r hr, inv_mul_cancel_left₀ (hρ_ne _ (hmaps_inv hr))]
    obtain ⟨hdX1, hdX2, hddX⟩ := hgauge x (fun r hr ↦ (hxy r hr).2.2.1)
      (fun r hr ↦ (hxy r hr).2.2.2.2.1) T hT
    obtain ⟨hdY1, hdY2, hddY⟩ := hgauge y (fun r hr ↦ (hxy r hr).2.2.2.1)
      (fun r hr ↦ (hxy r hr).2.2.2.2.2.1) T hT
    have hXne : X T ≠ 0 := fun h0 ↦ hx0 (by simp [hright T hT, h0])
    have hYne : Y T ≠ 0 := fun h0 ↦ hy0 (by simp [hright T hT, h0])
    have hneρ := hρ_ne (τ_inv T) hs
    refine ⟨hXne, hYne, hdX1.congr_of_eventuallyEq hX_ev, hdY1.congr_of_eventuallyEq hY_ev,
      hdX2.congr_of_eventuallyEq hX_ev.deriv, hdY2.congr_of_eventuallyEq hY_ev.deriv, ?_, ?_⟩
    · rw [hX_ev.deriv.deriv_eq, hddX, hodex]; dsimp only [x, y]
      rw [hright T hT, mul_div_mul_left _ _ hneρ, zpow_ofNat]; field_simp [hneρ, hXne]; ring
    · rw [hY_ev.deriv.deriv_eq, hddY, hodey]; dsimp only [x, y]
      rw [hright T hT, mul_div_mul_left _ _ hneρ, zpow_ofNat]; field_simp [hneρ, hYne]; ring
  · intro hXY t ht
    obtain ⟨hXT, hYT, _, _, _, _, hodeX, hodeY⟩ := hXY (τ t) (hmaps ht)
    obtain ⟨hdx1, hdx2, hddx⟩ := leach_second_deriv_open hS hρ hρ_ne hτ hmaps
      (fun r hr ↦ (hXY r hr).2.2.1) (fun r hr ↦ (hXY r hr).2.2.2.2.1) ht
    obtain ⟨hdy1, hdy2, hddy⟩ := leach_second_deriv_open hS hρ hρ_ne hτ hmaps
      (fun r hr ↦ (hXY r hr).2.2.2.1) (fun r hr ↦ (hXY r hr).2.2.2.2.2.1) ht
    have hneρ := hρ_ne t ht
    refine ⟨mul_ne_zero hneρ hXT, mul_ne_zero hneρ hYT, hdx1, hdy1, hdx2, hdy2, ?_, ?_⟩
    · have h1 : deriv (deriv (fun s ↦ ρ s * X (τ s))) t =
          -(ω t) ^ 2 * (ρ t * X (τ t)) + (ρ t) ^ (-3 : ℤ) * deriv (deriv X) (τ t) := by
        linarith [hddx]
      rw [h1, hodeX, leach_ratio_eq hneρ, zpow_neg, zpow_ofNat]; field_simp [hneρ, hXT]
    · have h1 : deriv (deriv (fun s ↦ ρ s * Y (τ s))) t =
          -(ω t) ^ 2 * (ρ t * Y (τ t)) + (ρ t) ^ (-3 : ℤ) * deriv (deriv Y) (τ t) := by
        linarith [hddy]
      rw [h1, hodeY, leach_ratio_eq hneρ, zpow_neg, zpow_ofNat]; field_simp [hneρ, hYT]

/-- Explicit smooth autonomous Ermakov force `(F(u) = u, G(u) = 0)` admitting no scalar potential
on the positive quadrant `{q | 0 < q 0 ∧ 0 < q 1}`. -/
theorem not_conservative_autonomousErmakov_id_zero :
    ¬ ∃ V : EuclideanSpace ℝ (Fin 2) → ℝ, ∀ q : EuclideanSpace ℝ (Fin 2),
      0 < q 0 → 0 < q 1 → DifferentiableAt ℝ V q ∧
        gradient V q 0 = -(1 / (q 0) ^ 3 * (q 1 / q 0)) ∧
        gradient V q 1 = 0 := by
  rintro ⟨V, hV⟩
  have hhor : ∀ x y : ℝ, 0 < x → 0 < y → HasDerivAt (fun s ↦ V !₂[s, y]) (-(y / x ^ 4)) x := by
    intro x y hx hy
    obtain ⟨hd, hg0, _⟩ := hV !₂[x, y] (by simp [hx]) (by simp [hy])
    have hc := hasDerivAt_plane_vec (hasDerivAt_id x) (hasDerivAt_const x y)
    refine (hd.hasGradientAt.hasFDerivAt.comp_hasDerivAt x hc).congr_deriv ?_
    rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial]
    dsimp
    rw [hg0]; dsimp; field_simp [hx.ne']; ring
  have hvert : ∀ x y : ℝ, 0 < x → 0 < y → HasDerivAt (fun s ↦ V !₂[x, s]) 0 y := by
    intro x y hx hy
    obtain ⟨hd, _, hg1⟩ := hV !₂[x, y] (by simp [hx]) (by simp [hy])
    have hc := hasDerivAt_plane_vec (hasDerivAt_const y x) (hasDerivAt_id y)
    refine (hd.hasGradientAt.hasFDerivAt.comp_hasDerivAt y hc).congr_deriv ?_
    rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial]
    dsimp
    rw [hg1]; ring
  have heq : ∀ x : ℝ, 0 < x → V !₂[x, 1] = V !₂[x, 2] := fun x hx ↦
    eq_of_hasDerivAt_zero_Icc (by norm_num : (1 : ℝ) < 2) fun y hy ↦
      hvert x y hx (by linarith [hy.1])
  have hev : (fun s ↦ V !₂[s, 1]) =ᶠ[𝓝 (1 : ℝ)] fun s ↦ V !₂[s, 2] := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with s hs using heq s hs
  have h12 := (hhor 1 1 (by norm_num) (by norm_num)).unique
    ((hhor 1 2 (by norm_num) (by norm_num)).congr_of_eventuallyEq hev)
  norm_num at h12

/-- Non-conservativeness of the general autonomous 2d Ermakov system: smooth profile pairs `(F, G)`
need not arise from any scalar potential on the positive quadrant. -/
theorem not_forall_exists_potential_autonomousErmakov :
    ¬ ∀ F G : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) F → ContDiff ℝ (⊤ : ℕ∞) G →
      ∃ V : EuclideanSpace ℝ (Fin 2) → ℝ, ∀ q : EuclideanSpace ℝ (Fin 2),
        0 < q 0 → 0 < q 1 → DifferentiableAt ℝ V q ∧
          gradient V q 0 = -(1 / (q 0) ^ 3 * F (q 1 / q 0)) ∧
          gradient V q 1 = -(1 / (q 1) ^ 3 * G (q 1 / q 0)) := by
  intro hall
  obtain ⟨V, hV⟩ := hall id (fun _ ↦ 0) contDiff_id contDiff_const
  exact not_conservative_autonomousErmakov_id_zero
    ⟨V, fun q hq0 hq1 ↦ ⟨(hV q hq0 hq1).1, (hV q hq0 hq1).2.1, by simpa using (hV q hq0 hq1).2.2⟩⟩

/-! ### 3. Integrability and the Conservative 2d Ermakov Family -/

/-- Planar angular momentum `X Y' - Y X'` on `EuclideanSpace ℝ (Fin 2)`. -/
def planarAngularMomentum (q v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  q 0 * v 1 - q 1 * v 0

/-- Unapplied unfolding of `planarAngularMomentum`. -/
theorem planarAngularMomentum_def :
    planarAngularMomentum = fun q v : EuclideanSpace ℝ (Fin 2) ↦ q 0 * v 1 - q 1 * v 0 := by rfl

/-- Pointwise evaluation of `planarAngularMomentum`. -/
@[simp, grind =]
theorem planarAngularMomentum_apply (q v : EuclideanSpace ℝ (Fin 2)) :
    planarAngularMomentum q v = q 0 * v 1 - q 1 * v 0 := by rfl

/-- Squared Euclidean norm on `EuclideanSpace ℝ (Fin 2)` in coordinates. -/
theorem norm_sq_euclideanPlane (q : EuclideanSpace ℝ (Fin 2)) :
    ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- Euclidean inner product on `EuclideanSpace ℝ (Fin 2)` in coordinates. -/
theorem inner_euclideanPlane (q v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ q v = q 0 * v 0 + q 1 * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- The 2d integrable potential `V₂₁(X, Y) = F₁(Y / X) / (X² + Y²) + F₂(X² + Y²)`. -/
noncomputable def integrablePotentialV21 (F₁ F₂ : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  F₁ (q 1 / q 0) / (q 0 ^ 2 + q 1 ^ 2) + F₂ (q 0 ^ 2 + q 1 ^ 2)

/-- Unapplied unfolding of `integrablePotentialV21`. -/
theorem integrablePotentialV21_def (F₁ F₂ : ℝ → ℝ) :
    integrablePotentialV21 F₁ F₂ = fun q : EuclideanSpace ℝ (Fin 2) ↦
      F₁ (q 1 / q 0) / (q 0 ^ 2 + q 1 ^ 2) + F₂ (q 0 ^ 2 + q 1 ^ 2) := by rfl

/-- Pointwise evaluation of `integrablePotentialV21`. -/
@[simp, grind =]
theorem integrablePotentialV21_apply (F₁ F₂ : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    integrablePotentialV21 F₁ F₂ q =
      F₁ (q 1 / q 0) / (q 0 ^ 2 + q 1 ^ 2) + F₂ (q 0 ^ 2 + q 1 ^ 2) := by rfl

/-- The quadratic first integral `I₁₁ = (1 / 2) (X Y' - Y X')² + F₁(Y / X)` associated with
`V₂₁`. -/
noncomputable def firstIntegralI11 (F₁ : ℝ → ℝ) (q v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * planarAngularMomentum q v ^ 2 + F₁ (q 1 / q 0)

/-- Unapplied unfolding of `firstIntegralI11`. -/
theorem firstIntegralI11_def (F₁ : ℝ → ℝ) :
    firstIntegralI11 F₁ = fun q v : EuclideanSpace ℝ (Fin 2) ↦
      (1 / 2 : ℝ) * planarAngularMomentum q v ^ 2 + F₁ (q 1 / q 0) := by rfl

/-- Pointwise evaluation of `firstIntegralI11`. -/
@[simp, grind =]
theorem firstIntegralI11_apply (F₁ : ℝ → ℝ) (q v : EuclideanSpace ℝ (Fin 2)) :
    firstIntegralI11 F₁ q v =
      (1 / 2 : ℝ) * planarAngularMomentum q v ^ 2 + F₁ (q 1 / q 0) := by rfl

/-- Explicit Euclidean gradient of `integrablePotentialV21` away from `q 0 = 0`. -/
theorem hasGradientAt_integrablePotentialV21 {F₁ F₂ : ℝ → ℝ} {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q 0 ≠ 0) (hF₁ : DifferentiableAt ℝ F₁ (q 1 / q 0))
    (hF₂ : DifferentiableAt ℝ F₂ (q 0 ^ 2 + q 1 ^ 2)) :
    HasGradientAt (integrablePotentialV21 F₁ F₂)
      !₂[((-deriv F₁ (q 1 / q 0) * (q 1 / q 0 ^ 2)) * (q 0 ^ 2 + q 1 ^ 2) -
            2 * q 0 * F₁ (q 1 / q 0)) / (q 0 ^ 2 + q 1 ^ 2) ^ 2 +
          2 * q 0 * deriv F₂ (q 0 ^ 2 + q 1 ^ 2),
        ((deriv F₁ (q 1 / q 0) / q 0) * (q 0 ^ 2 + q 1 ^ 2) -
            2 * q 1 * F₁ (q 1 / q 0)) / (q 0 ^ 2 + q 1 ^ 2) ^ 2 +
          2 * q 1 * deriv F₂ (q 0 ^ 2 + q 1 ^ 2)] q := by
  have hr2 : q 0 ^ 2 + q 1 ^ 2 ≠ 0 := by
    have hpos : 0 < q 0 ^ 2 := sq_pos_of_ne_zero hq
    have hnn : 0 ≤ q 1 ^ 2 := sq_nonneg (q 1)
    linarith
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := @EuclideanSpace.proj (Fin 2) ℝ _ 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := @EuclideanSpace.proj (Fin 2) ℝ _ 1
  have hp₀ : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) p₀ q := p₀.hasFDerivAt
  have hp₁ : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) p₁ q := p₁.hasFDerivAt
  have hquot := (hp₁.fun_mul ((hasDerivAt_inv hq).comp_hasFDerivAt q hp₀)).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ div_eq_mul_inv (x 1) (x 0))
  have hsq₀ := (hp₀.fun_mul hp₀).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ sq (x 0))
  have hsq₁ := (hp₁.fun_mul hp₁).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ sq (x 1))
  have hr2_fd := hsq₀.add hsq₁
  have hf1 := ((hF₁.hasDerivAt.comp_hasFDerivAt q hquot).fun_mul
    ((hasDerivAt_inv hr2).comp_hasFDerivAt q hr2_fd)).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ div_eq_mul_inv (F₁ (x 1 / x 0)) (x 0 ^ 2 + x 1 ^ 2))
  have hf := hf1.add (hF₂.hasDerivAt.comp_hasFDerivAt q hr2_fd)
  refine hasGradientAt_of_hasFDerivAt_plane (hf.congr_fderiv ?_)
  ext w
  simp only [add_apply, smul_apply, Function.comp_apply, Pi.add_apply, EuclideanSpace.coe_proj,
    smul_eq_mul, p₀, p₁]
  field_simp [hq, hr2]
  ring

/-- Vanishing time derivative of `firstIntegralI11` along `q'' = -∇ V₂₁(q)`. -/
theorem hasDerivAt_firstIntegralI11 {F₁ F₂ : ℝ → ℝ} {q : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ}
    (hq0 : q T 0 ≠ 0) (hq : DifferentiableAt ℝ q T) (hdq : DifferentiableAt ℝ (deriv q) T)
    (hF₁ : DifferentiableAt ℝ F₁ (q T 1 / q T 0))
    (hF₂ : DifferentiableAt ℝ F₂ (q T 0 ^ 2 + q T 1 ^ 2))
    (hode : deriv (deriv q) T = -gradient (integrablePotentialV21 F₁ F₂) (q T)) :
    HasDerivAt (fun s ↦ firstIntegralI11 F₁ (q s) (deriv q s)) 0 T := by
  have hr2 : q T 0 ^ 2 + q T 1 ^ 2 ≠ 0 := by
    have hpos : 0 < q T 0 ^ 2 := sq_pos_of_ne_zero hq0
    have hnn : 0 ≤ q T 1 ^ 2 := sq_nonneg (q T 1)
    linarith
  have hgrad := (hasGradientAt_integrablePotentialV21 hq0 hF₁ hF₂).gradient
  have hdd0 : deriv (deriv q) T 0 = -gradient (integrablePotentialV21 F₁ F₂) (q T) 0 := by
    rw [hode]; rfl
  have hdd1 : deriv (deriv q) T 1 = -gradient (integrablePotentialV21 F₁ F₂) (q T) 1 := by
    rw [hode]; rfl
  rw [hgrad] at hdd0 hdd1
  dsimp at hdd0 hdd1
  have hL : HasDerivAt (fun s ↦ planarAngularMomentum (q s) (deriv q s))
      (q T 0 * deriv (deriv q) T 1 - q T 1 * deriv (deriv q) T 0) T :=
    (((hasDerivAt_coord hq 0).mul (hasDerivAt_coord hdq 1)).sub
      ((hasDerivAt_coord hq 1).mul (hasDerivAt_coord hdq 0))).congr_deriv (by ring)
  have hL2 : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * planarAngularMomentum (q s) (deriv q s) ^ 2)
      (planarAngularMomentum (q T) (deriv q T) *
        (q T 0 * deriv (deriv q) T 1 - q T 1 * deriv (deriv q) T 0)) T :=
    ((hL.pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  have hquot := (hasDerivAt_coord hq 1).div (hasDerivAt_coord hq 0) hq0
  refine (hL2.add (hF₁.hasDerivAt.comp T hquot)).congr_deriv ?_
  rw [planarAngularMomentum_apply, hdd0, hdd1]; field_simp [hq0, hr2]; ring

/-- Constancy of `firstIntegralI11` along trajectories of `V₂₁` on order-connected intervals. -/
theorem firstIntegralI11_eq_on_ordConnected {J : Set ℝ} (hJ : J.OrdConnected)
    {F₁ F₂ : ℝ → ℝ} {q : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hq0 : ∀ s ∈ J, q s 0 ≠ 0)
    (hq : ∀ s ∈ J, DifferentiableAt ℝ q s)
    (hdq : ∀ s ∈ J, DifferentiableAt ℝ (deriv q) s)
    (hF₁ : ∀ s ∈ J, DifferentiableAt ℝ F₁ (q s 1 / q s 0))
    (hF₂ : ∀ s ∈ J, DifferentiableAt ℝ F₂ (q s 0 ^ 2 + q s 1 ^ 2))
    (hode : ∀ s ∈ J, deriv (deriv q) s = -gradient (integrablePotentialV21 F₁ F₂) (q s))
    {T T₀ : ℝ} (hT : T ∈ J) (hT₀ : T₀ ∈ J) :
    firstIntegralI11 F₁ (q T) (deriv q T) = firstIntegralI11 F₁ (q T₀) (deriv q T₀) :=
  eq_of_hasDerivAt_zero_on_ordConnected hJ
    (fun s hs ↦ hasDerivAt_firstIntegralI11 (hq0 s hs) (hq s hs) (hdq s hs)
      (hF₁ s hs) (hF₂ s hs) (hode s hs)) hT hT₀

/-- The conservative 2d Ermakov potential `V(X, Y) = N(Y / X) / X²` on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def ermakovPotential (N : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  N (q 1 / q 0) / (q 0) ^ 2

/-- Unapplied unfolding of `ermakovPotential`. -/
theorem ermakovPotential_def (N : ℝ → ℝ) :
    ermakovPotential N = fun q : EuclideanSpace ℝ (Fin 2) ↦ N (q 1 / q 0) / (q 0) ^ 2 := by rfl

/-- Pointwise evaluation of `ermakovPotential`. -/
@[simp, grind =]
theorem ermakovPotential_apply (N : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    ermakovPotential N q = N (q 1 / q 0) / (q 0) ^ 2 := by rfl

/-- Specialization of `integrablePotentialV21` for `F₁(u) = (u² + 1) N(u)` and `F₂ = 0`. -/
theorem integrablePotentialV21_eq_ermakovPotential {N : ℝ → ℝ} {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q 0 ≠ 0) :
    integrablePotentialV21 (fun u ↦ (u ^ 2 + 1) * N u) 0 q = ermakovPotential N q := by
  have hr2 : q 0 ^ 2 + q 1 ^ 2 ≠ 0 := by
    have hpos : 0 < q 0 ^ 2 := sq_pos_of_ne_zero hq
    have hnn : 0 ≤ q 1 ^ 2 := sq_nonneg (q 1)
    linarith
  simp only [integrablePotentialV21_apply, Pi.zero_apply, add_zero, ermakovPotential_apply]
  field_simp [hq, hr2]; ring

/-- Fréchet derivative of `ermakovPotential N` away from `q 0 = 0`. -/
theorem hasFDerivAt_ermakovPotential {N : ℝ → ℝ} {q : EuclideanSpace ℝ (Fin 2)} (hq : q 0 ≠ 0)
    (hN : DifferentiableAt ℝ N (q 1 / q 0)) :
    HasFDerivAt (ermakovPotential N)
      ((-(2 * N (q 1 / q 0) + (q 1 / q 0) * deriv N (q 1 / q 0)) / (q 0) ^ 3) •
          @EuclideanSpace.proj (Fin 2) ℝ _ 0 +
        (deriv N (q 1 / q 0) / (q 0) ^ 3) • @EuclideanSpace.proj (Fin 2) ℝ _ 1) q := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := @EuclideanSpace.proj (Fin 2) ℝ _ 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := @EuclideanSpace.proj (Fin 2) ℝ _ 1
  have hp₀ : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) p₀ q := p₀.hasFDerivAt
  have hp₁ : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) p₁ q := p₁.hasFDerivAt
  have hquot := (hp₁.fun_mul ((hasDerivAt_inv hq).comp_hasFDerivAt q hp₀)).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ div_eq_mul_inv (x 1) (x 0))
  have hsq := (hp₀.fun_mul hp₀).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ sq (x 0))
  have hf := ((hN.hasDerivAt.comp_hasFDerivAt q hquot).fun_mul
    ((hasDerivAt_inv (pow_ne_zero 2 hq)).comp_hasFDerivAt q hsq)).congr_of_eventuallyEq
    (f₁ := ermakovPotential N)
    (Eventually.of_forall fun x ↦ by rw [ermakovPotential_apply, div_eq_mul_inv]; rfl)
  refine hf.congr_fderiv ?_
  ext w
  simp only [add_apply, smul_apply, Function.comp_apply, EuclideanSpace.coe_proj, smul_eq_mul,
    p₀, p₁]
  field_simp [hq]; ring

/-- Euclidean gradient of `ermakovPotential N` away from `q 0 = 0`. -/
theorem hasGradientAt_ermakovPotential {N : ℝ → ℝ} {q : EuclideanSpace ℝ (Fin 2)} (hq : q 0 ≠ 0)
    (hN : DifferentiableAt ℝ N (q 1 / q 0)) :
    HasGradientAt (ermakovPotential N)
      !₂[-(2 * N (q 1 / q 0) + (q 1 / q 0) * deriv N (q 1 / q 0)) / (q 0) ^ 3,
        deriv N (q 1 / q 0) / (q 0) ^ 3] q :=
  hasGradientAt_of_hasFDerivAt_plane (hasFDerivAt_ermakovPotential hq hN)

/-- First coordinate of `gradient (ermakovPotential N) q`. -/
theorem gradient_ermakovPotential_zero {N : ℝ → ℝ} {q : EuclideanSpace ℝ (Fin 2)} (hq : q 0 ≠ 0)
    (hN : DifferentiableAt ℝ N (q 1 / q 0)) :
    gradient (ermakovPotential N) q 0 =
      -(2 * N (q 1 / q 0) + (q 1 / q 0) * deriv N (q 1 / q 0)) / (q 0) ^ 3 := by
  rw [(hasGradientAt_ermakovPotential hq hN).gradient]; rfl

/-- Second coordinate of `gradient (ermakovPotential N) q`. -/
theorem gradient_ermakovPotential_one {N : ℝ → ℝ} {q : EuclideanSpace ℝ (Fin 2)} (hq : q 0 ≠ 0)
    (hN : DifferentiableAt ℝ N (q 1 / q 0)) :
    gradient (ermakovPotential N) q 1 = deriv N (q 1 / q 0) / (q 0) ^ 3 := by
  rw [(hasGradientAt_ermakovPotential hq hN).gradient]; rfl

/-- Smoothness of `ermakovPotential N` on `{q | q 0 ≠ 0}` for `C^n` profiles `N`. -/
theorem contDiffOn_ermakovPotential {n : WithTop ℕ∞} {N : ℝ → ℝ} (hN : ContDiff ℝ n N) :
    ContDiffOn ℝ n (ermakovPotential N) {q : EuclideanSpace ℝ (Fin 2) | q 0 ≠ 0} := by
  have hp₀ : ContDiffOn ℝ n (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0)
      {q : EuclideanSpace ℝ (Fin 2) | q 0 ≠ 0} :=
    (@EuclideanSpace.proj (Fin 2) ℝ _ 0).contDiff.contDiffOn
  have hp₁ : ContDiffOn ℝ n (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1)
      {q : EuclideanSpace ℝ (Fin 2) | q 0 ≠ 0} :=
    (@EuclideanSpace.proj (Fin 2) ℝ _ 1).contDiff.contDiffOn
  exact (hN.comp_contDiffOn (hp₁.div hp₀ fun _ hq ↦ hq)).div (hp₀.pow 2)
    fun _ hq ↦ pow_ne_zero 2 hq

/-- Conservative Ermakov profile `F(u) = 2 N(u) + u N'(u)`. -/
noncomputable def conservativeErmakovF (N : ℝ → ℝ) (u : ℝ) : ℝ :=
  2 * N u + u * deriv N u

/-- Unapplied unfolding of `conservativeErmakovF`. -/
theorem conservativeErmakovF_def (N : ℝ → ℝ) :
    conservativeErmakovF N = fun u ↦ 2 * N u + u * deriv N u := by rfl

/-- Pointwise evaluation of `conservativeErmakovF`. -/
@[simp, grind =]
theorem conservativeErmakovF_apply (N : ℝ → ℝ) (u : ℝ) :
    conservativeErmakovF N u = 2 * N u + u * deriv N u := by rfl

/-- Conservative Ermakov profile `G(u) = -u³ N'(u)`. -/
noncomputable def conservativeErmakovG (N : ℝ → ℝ) (u : ℝ) : ℝ :=
  -u ^ 3 * deriv N u

/-- Unapplied unfolding of `conservativeErmakovG`. -/
theorem conservativeErmakovG_def (N : ℝ → ℝ) :
    conservativeErmakovG N = fun u ↦ -u ^ 3 * deriv N u := by rfl

/-- Pointwise evaluation of `conservativeErmakovG`. -/
@[simp, grind =]
theorem conservativeErmakovG_apply (N : ℝ → ℝ) (u : ℝ) :
    conservativeErmakovG N u = -u ^ 3 * deriv N u := by rfl

/-- Exact curl-vanishing compatibility `F'(u) + u ^ (-2) * G'(u) = 0` for conservative profiles. -/
theorem deriv_conservativeErmakovF_add_zpow_deriv_conservativeErmakovG {N : ℝ → ℝ} {u : ℝ}
    (hu : u ≠ 0) (hN : DifferentiableAt ℝ N u) (hdN : DifferentiableAt ℝ (deriv N) u) :
    deriv (conservativeErmakovF N) u + u ^ (-2 : ℤ) * deriv (conservativeErmakovG N) u = 0 := by
  have hdF : HasDerivAt (conservativeErmakovF N) (3 * deriv N u + u * deriv (deriv N) u) u := by
    rw [conservativeErmakovF_def]
    refine ((hN.hasDerivAt.const_mul 2).add ((hasDerivAt_id u).mul hdN.hasDerivAt)).congr_deriv ?_
    dsimp; ring
  have hdG : HasDerivAt (conservativeErmakovG N)
      (-3 * u ^ 2 * deriv N u - u ^ 3 * deriv (deriv N) u) u := by
    rw [conservativeErmakovG_def]
    refine ((((hasDerivAt_id u).pow 3).neg).mul hdN.hasDerivAt).congr_deriv ?_
    dsimp; ring
  rw [hdF.deriv, hdG.deriv, zpow_neg, zpow_ofNat]; field_simp [hu]; ring

/-- Equivalence between `q'' = -∇(ermakovPotential N)(q)` and `IsAutonomousErmakovOn` with
`(conservativeErmakovF N, conservativeErmakovG N)` on open subsets `U ⊆ ℝ`. -/
theorem isAutonomousErmakovOn_conservative_iff {N : ℝ → ℝ} {q : ℝ → EuclideanSpace ℝ (Fin 2)}
    {U : Set ℝ} (hU : IsOpen U) (hN : ∀ T ∈ U, DifferentiableAt ℝ N (q T 1 / q T 0)) :
    (∀ T ∈ U, q T 0 ≠ 0 ∧ q T 1 ≠ 0 ∧ DifferentiableAt ℝ q T ∧
        DifferentiableAt ℝ (deriv q) T ∧
        deriv (deriv q) T = -gradient (ermakovPotential N) (q T)) ↔
      IsAutonomousErmakovOn (conservativeErmakovF N) (conservativeErmakovG N)
        (fun T ↦ q T 0) (fun T ↦ q T 1) U := by
  constructor
  · intro hq T hT
    obtain ⟨hq0, hq1, hd1, hd2, hode⟩ := hq T hT
    have hev0 : deriv (fun s ↦ q s 0) =ᶠ[𝓝 T] fun s ↦ deriv q s 0 := by
      filter_upwards [hU.mem_nhds hT] with s hs using (hasDerivAt_coord (hq s hs).2.2.1 0).deriv
    have hev1 : deriv (fun s ↦ q s 1) =ᶠ[𝓝 T] fun s ↦ deriv q s 1 := by
      filter_upwards [hU.mem_nhds hT] with s hs using (hasDerivAt_coord (hq s hs).2.2.1 1).deriv
    have hdd0 := (hasDerivAt_coord hd2 0).congr_of_eventuallyEq hev0
    have hdd1 := (hasDerivAt_coord hd2 1).congr_of_eventuallyEq hev1
    refine ⟨hq0, hq1, (hasDerivAt_coord hd1 0).differentiableAt,
      (hasDerivAt_coord hd1 1).differentiableAt, hdd0.differentiableAt, hdd1.differentiableAt,
      ?_, ?_⟩
    · rw [hdd0.deriv, show deriv (deriv q) T 0 = -gradient (ermakovPotential N) (q T) 0 by
        rw [hode]; rfl, gradient_ermakovPotential_zero hq0 (hN T hT), conservativeErmakovF_apply]
      field_simp [hq0]
    · rw [hdd1.deriv, show deriv (deriv q) T 1 = -gradient (ermakovPotential N) (q T) 1 by
        rw [hode]; rfl, gradient_ermakovPotential_one hq0 (hN T hT), conservativeErmakovG_apply]
      field_simp [hq0, hq1]
  · intro hXY T hT
    have hq_eq : q = fun s ↦ !₂[q s 0, q s 1] := by
      ext s i; fin_cases i <;> rfl
    have hdq_on : ∀ s ∈ U,
        HasDerivAt q !₂[deriv (fun r ↦ q r 0) s, deriv (fun r ↦ q r 1) s] s := fun s hs ↦ by
      refine Eq.ndrec (motive := fun f ↦ HasDerivAt f _ s) ?_ hq_eq.symm
      exact hasDerivAt_plane_vec (hXY s hs).2.2.1.hasDerivAt (hXY s hs).2.2.2.1.hasDerivAt
    have hev : deriv q =ᶠ[𝓝 T] fun s ↦ !₂[deriv (fun r ↦ q r 0) s, deriv (fun r ↦ q r 1) s] := by
      filter_upwards [hU.mem_nhds hT] with s hs using (hdq_on s hs).deriv
    obtain ⟨hq0, hq1, _, _, hdd0, hdd1, hode0, hode1⟩ := hXY T hT
    have hddq := (hasDerivAt_plane_vec hdd0.hasDerivAt hdd1.hasDerivAt).congr_of_eventuallyEq hev
    refine ⟨hq0, hq1, (hdq_on T hT).differentiableAt, hddq.differentiableAt, ?_⟩
    rw [hddq.deriv, (hasGradientAt_ermakovPotential hq0 (hN T hT)).gradient]
    refine ext_euclideanPlane ?_ ?_
    · change deriv (deriv (fun r ↦ q r 0)) T =
        -(-(2 * N (q T 1 / q T 0) + (q T 1 / q T 0) * deriv N (q T 1 / q T 0)) / (q T 0) ^ 3)
      rw [hode0, conservativeErmakovF_apply]; field_simp [hq0]
    · change deriv (deriv (fun r ↦ q r 1)) T = -(deriv N (q T 1 / q T 0) / (q T 0) ^ 3)
      rw [hode1, conservativeErmakovG_apply]; field_simp [hq0, hq1]

/-- The Ermakov first integral `I₀ = (1 / 2) (X Y' - Y X')² + ((Y / X)² + 1) N(Y / X)` of the
conservative 2d Ermakov system. -/
noncomputable def ermakovI0 (N : ℝ → ℝ) (q v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * planarAngularMomentum q v ^ 2 + ((q 1 / q 0) ^ 2 + 1) * N (q 1 / q 0)

/-- Unapplied unfolding of `ermakovI0`. -/
theorem ermakovI0_def (N : ℝ → ℝ) :
    ermakovI0 N = fun q v : EuclideanSpace ℝ (Fin 2) ↦
      (1 / 2 : ℝ) * planarAngularMomentum q v ^ 2 + ((q 1 / q 0) ^ 2 + 1) * N (q 1 / q 0) := by rfl

/-- Pointwise evaluation of `ermakovI0`. -/
@[simp, grind =]
theorem ermakovI0_apply (N : ℝ → ℝ) (q v : EuclideanSpace ℝ (Fin 2)) :
    ermakovI0 N q v =
      (1 / 2 : ℝ) * planarAngularMomentum q v ^ 2 + ((q 1 / q 0) ^ 2 + 1) * N (q 1 / q 0) := by rfl

/-- Exact equality `I₀ = I₁₁` for `F₁(u) = (u² + 1) N(u)`. -/
theorem ermakovI0_eq_firstIntegralI11 (N : ℝ → ℝ) (q v : EuclideanSpace ℝ (Fin 2)) :
    ermakovI0 N q v = firstIntegralI11 (fun u ↦ (u ^ 2 + 1) * N u) q v := by rfl

/-- Decomposition `I₀ = (1 / 2) (X Y' - Y X')² + ‖q‖² V(q)` away from `q 0 = 0`. -/
theorem ermakovI0_eq_add_norm_sq_mul_ermakovPotential {N : ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} (v : EuclideanSpace ℝ (Fin 2)) (hq : q 0 ≠ 0) :
    ermakovI0 N q v =
      (1 / 2 : ℝ) * planarAngularMomentum q v ^ 2 + ‖q‖ ^ 2 * ermakovPotential N q := by
  rw [ermakovI0_apply, norm_sq_euclideanPlane, ermakovPotential_apply]; field_simp [hq]; ring

/-- Exact equality between `ermakovI0` and `ermakovFirstIntegralRescaled` with antiderivative
`Ψ(u) = (u² + 1) N(u)`. -/
theorem ermakovI0_eq_ermakovFirstIntegralRescaled (N : ℝ → ℝ) (q v : EuclideanSpace ℝ (Fin 2)) :
    ermakovI0 N q v =
      ermakovFirstIntegralRescaled (fun u ↦ (u ^ 2 + 1) * N u) (q 0) (v 0) (q 1) (v 1) := by rfl

/-- Derivative of `u ↦ (u² + 1) N(u)` matching `u * F(u) - u ^ (-3) * G(u)` for conservative
profiles `(F, G)`. -/
theorem hasDerivAt_conservativeErmakovAntideriv {N : ℝ → ℝ} {u : ℝ} (hu : u ≠ 0)
    (hN : DifferentiableAt ℝ N u) :
    HasDerivAt (fun w ↦ (w ^ 2 + 1) * N w)
      (u * conservativeErmakovF N u - u ^ (-3 : ℤ) * conservativeErmakovG N u) u := by
  refine ((((hasDerivAt_id u).pow 2).add (hasDerivAt_const u 1)).mul hN.hasDerivAt).congr_deriv ?_
  rw [conservativeErmakovF_apply, conservativeErmakovG_apply, zpow_neg, zpow_ofNat]
  dsimp; field_simp [hu]; ring

/-- Vanishing time derivative of `ermakovI0` along trajectories of `ermakovPotential N`. -/
theorem hasDerivAt_ermakovI0 {N : ℝ → ℝ} {q : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ}
    (hq0 : q T 0 ≠ 0) (hq : DifferentiableAt ℝ q T) (hdq : DifferentiableAt ℝ (deriv q) T)
    (hN : DifferentiableAt ℝ N (q T 1 / q T 0))
    (hode : deriv (deriv q) T = -gradient (ermakovPotential N) (q T)) :
    HasDerivAt (fun s ↦ ermakovI0 N (q s) (deriv q s)) 0 T := by
  have hev : integrablePotentialV21 (fun u ↦ (u ^ 2 + 1) * N u) 0 =ᶠ[𝓝 (q T)]
      ermakovPotential N := by
    have hopen : IsOpen {p : EuclideanSpace ℝ (Fin 2) | p 0 ≠ 0} :=
      isOpen_ne.preimage (@EuclideanSpace.proj (Fin 2) ℝ _ 0).continuous
    filter_upwards [hopen.mem_nhds hq0] with p hp
      using integrablePotentialV21_eq_ermakovPotential hp
  have hF₁ : DifferentiableAt ℝ (fun u : ℝ ↦ (u ^ 2 + 1) * N u) (q T 1 / q T 0) :=
    ((differentiableAt_id.pow 2).add (differentiableAt_const 1)).mul hN
  have hF₂ : DifferentiableAt ℝ (0 : ℝ → ℝ) (q T 0 ^ 2 + q T 1 ^ 2) := differentiableAt_const 0
  exact hasDerivAt_firstIntegralI11 hq0 hq hdq hF₁ hF₂ (by rwa [hev.gradient_eq])

/-- Constancy of `ermakovI0` on order-connected time intervals. -/
theorem ermakovI0_eq_on_ordConnected {J : Set ℝ} (hJ : J.OrdConnected)
    {N : ℝ → ℝ} {q : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hq0 : ∀ s ∈ J, q s 0 ≠ 0)
    (hq : ∀ s ∈ J, DifferentiableAt ℝ q s)
    (hdq : ∀ s ∈ J, DifferentiableAt ℝ (deriv q) s)
    (hN : ∀ s ∈ J, DifferentiableAt ℝ N (q s 1 / q s 0))
    (hode : ∀ s ∈ J, deriv (deriv q) s = -gradient (ermakovPotential N) (q s))
    {T T₀ : ℝ} (hT : T ∈ J) (hT₀ : T₀ ∈ J) :
    ermakovI0 N (q T) (deriv q T) = ermakovI0 N (q T₀) (deriv q T₀) :=
  eq_of_hasDerivAt_zero_on_ordConnected hJ
    (fun s hs ↦ hasDerivAt_ermakovI0 (hq0 s hs) (hq s hs) (hdq s hs)
      (hN s hs) (hode s hs)) hT hT₀

/-- The Hamiltonian `H = (1 / 2) ‖v‖² + N(Y / X) / X²` of the conservative 2d Ermakov system. -/
noncomputable def ermakovHamiltonian (N : ℝ → ℝ) (q v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ‖v‖ ^ 2 + ermakovPotential N q

/-- Unapplied unfolding of `ermakovHamiltonian`. -/
theorem ermakovHamiltonian_def (N : ℝ → ℝ) :
    ermakovHamiltonian N = fun q v : EuclideanSpace ℝ (Fin 2) ↦
      (1 / 2 : ℝ) * ‖v‖ ^ 2 + ermakovPotential N q := by rfl

/-- Pointwise evaluation of `ermakovHamiltonian`. -/
@[simp, grind =]
theorem ermakovHamiltonian_apply (N : ℝ → ℝ) (q v : EuclideanSpace ℝ (Fin 2)) :
    ermakovHamiltonian N q v = (1 / 2 : ℝ) * ‖v‖ ^ 2 + ermakovPotential N q := by rfl

/-- Vanishing time derivative of `ermakovHamiltonian` along `q'' = -∇(ermakovPotential N)(q)`. -/
theorem hasDerivAt_ermakovHamiltonian {N : ℝ → ℝ} {q : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ}
    (hq0 : q T 0 ≠ 0) (hq : DifferentiableAt ℝ q T) (hdq : DifferentiableAt ℝ (deriv q) T)
    (hN : DifferentiableAt ℝ N (q T 1 / q T 0))
    (hode : deriv (deriv q) T = -gradient (ermakovPotential N) (q T)) :
    HasDerivAt (fun s ↦ ermakovHamiltonian N (q s) (deriv q s)) 0 T := by
  have hkin : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖deriv q s‖ ^ 2)
      (deriv q T 0 * deriv (deriv q) T 0 + deriv q T 1 * deriv (deriv q) T 1) T := by
    have hnsq : (fun s ↦ (1 / 2 : ℝ) * ‖deriv q s‖ ^ 2) =
        fun s ↦ (1 / 2 : ℝ) * (deriv q s 0 ^ 2 + deriv q s 1 ^ 2) := by
      ext s; rw [norm_sq_euclideanPlane]
    rw [hnsq]
    exact (((((hasDerivAt_coord hdq 0).pow 2).add
      ((hasDerivAt_coord hdq 1).pow 2)).const_mul (1 / 2 : ℝ))).congr_deriv (by ring)
  have hpot := (hasGradientAt_ermakovPotential hq0 hN).hasFDerivAt.comp_hasDerivAt T hq.hasDerivAt
  refine (hkin.add hpot).congr_deriv ?_
  have hdd0 : deriv (deriv q) T 0 = -gradient (ermakovPotential N) (q T) 0 := by rw [hode]; rfl
  have hdd1 : deriv (deriv q) T 1 = -gradient (ermakovPotential N) (q T) 1 := by rw [hode]; rfl
  rw [hdd0, hdd1, gradient_ermakovPotential_zero hq0 hN, gradient_ermakovPotential_one hq0 hN,
    InnerProductSpace.toDual_apply_apply, inner_euclideanPlane]
  dsimp; ring

/-- Constancy of `ermakovHamiltonian` on order-connected intervals. -/
theorem ermakovHamiltonian_eq_on_ordConnected {J : Set ℝ} (hJ : J.OrdConnected)
    {N : ℝ → ℝ} {q : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hq0 : ∀ s ∈ J, q s 0 ≠ 0)
    (hq : ∀ s ∈ J, DifferentiableAt ℝ q s)
    (hdq : ∀ s ∈ J, DifferentiableAt ℝ (deriv q) s)
    (hN : ∀ s ∈ J, DifferentiableAt ℝ N (q s 1 / q s 0))
    (hode : ∀ s ∈ J, deriv (deriv q) s = -gradient (ermakovPotential N) (q s))
    {T T₀ : ℝ} (hT : T ∈ J) (hT₀ : T₀ ∈ J) :
    ermakovHamiltonian N (q T) (deriv q T) = ermakovHamiltonian N (q T₀) (deriv q T₀) :=
  eq_of_hasDerivAt_zero_on_ordConnected hJ
    (fun s hs ↦ hasDerivAt_ermakovHamiltonian (hq0 s hs) (hq s hs) (hdq s hs)
      (hN s hs) (hode s hs)) hT hT₀

/-- Local solution predicate for the conservative 2d Ermakov system in original `(x, y)`
coordinates on `S ⊆ ℝ`. -/
def IsGenErmakovConservativeOrigOn (ω N x y : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, x t ≠ 0 ∧ y t ≠ 0 ∧
    DifferentiableAt ℝ x t ∧ DifferentiableAt ℝ y t ∧
    DifferentiableAt ℝ (deriv x) t ∧ DifferentiableAt ℝ (deriv y) t ∧
    deriv (deriv x) t =
      -(ω t) ^ 2 * x t +
        (2 * N (y t / x t) + (y t / x t) * deriv N (y t / x t)) / (x t) ^ 3 ∧
    deriv (deriv y) t = -(ω t) ^ 2 * y t - deriv N (y t / x t) / (x t) ^ 3

/-- Definitional unfolding of `IsGenErmakovConservativeOrigOn`. -/
theorem isGenErmakovConservativeOrigOn_def (ω N x y : ℝ → ℝ) (S : Set ℝ) :
    IsGenErmakovConservativeOrigOn ω N x y S = (∀ t ∈ S, x t ≠ 0 ∧ y t ≠ 0 ∧
      DifferentiableAt ℝ x t ∧ DifferentiableAt ℝ y t ∧
      DifferentiableAt ℝ (deriv x) t ∧ DifferentiableAt ℝ (deriv y) t ∧
      deriv (deriv x) t =
        -(ω t) ^ 2 * x t +
          (2 * N (y t / x t) + (y t / x t) * deriv N (y t / x t)) / (x t) ^ 3 ∧
      deriv (deriv y) t = -(ω t) ^ 2 * y t - deriv N (y t / x t) / (x t) ^ 3) := by rfl

/-- Pointwise characterization of `IsGenErmakovConservativeOrigOn`. -/
@[simp, grind =]
theorem isGenErmakovConservativeOrigOn_iff {ω N x y : ℝ → ℝ} {S : Set ℝ} :
    IsGenErmakovConservativeOrigOn ω N x y S ↔ ∀ t ∈ S, x t ≠ 0 ∧ y t ≠ 0 ∧
      DifferentiableAt ℝ x t ∧ DifferentiableAt ℝ y t ∧
      DifferentiableAt ℝ (deriv x) t ∧ DifferentiableAt ℝ (deriv y) t ∧
      deriv (deriv x) t =
        -(ω t) ^ 2 * x t +
          (2 * N (y t / x t) + (y t / x t) * deriv N (y t / x t)) / (x t) ^ 3 ∧
      deriv (deriv y) t = -(ω t) ^ 2 * y t - deriv N (y t / x t) / (x t) ^ 3 := Iff.rfl

/-- Equivalence between `IsGenErmakovConservativeOrigOn` and `IsGenErmakovRescaledOn` with
`(conservativeErmakovF N, conservativeErmakovG N)`. -/
theorem isGenErmakovConservativeOrigOn_iff_rescaled {ω N x y : ℝ → ℝ} {S : Set ℝ} :
    IsGenErmakovConservativeOrigOn ω N x y S ↔
      IsGenErmakovRescaledOn ω (conservativeErmakovF N) (conservativeErmakovG N) x y S := by
  refine forall₂_congr fun t _ ↦ ?_
  by_cases hx : x t = 0
  · simp [hx]
  by_cases hy : y t = 0
  · simp [hy]
  have hxeq : (2 * N (y t / x t) + (y t / x t) * deriv N (y t / x t)) / (x t) ^ 3 =
      1 / (x t) ^ 3 * conservativeErmakovF N (y t / x t) := by
    rw [conservativeErmakovF_apply]; field_simp [hx]
  have hyeq : -(ω t) ^ 2 * y t - deriv N (y t / x t) / (x t) ^ 3 =
      -(ω t) ^ 2 * y t + 1 / (y t) ^ 3 * conservativeErmakovG N (y t / x t) := by
    rw [conservativeErmakovG_apply]; field_simp [hx, hy]; ring
  rw [hxeq, hyeq]

/-- Equivalence between the original-coordinate conservative 2d Ermakov system and the autonomous
conservative Ermakov system under Leach's coordinate-time transformation. -/
theorem isGenErmakovConservativeOrigOn_leach_iff {ω N ρ X Y τ τ_inv : ℝ → ℝ} {S U : Set ℝ}
    (hS : IsOpen S) (hU : IsOpen U)
    (hρ : ODE.IsHillLinearSolOn (fun s ↦ (ω s) ^ 2) ρ S) (hρ_ne : ∀ s ∈ S, ρ s ≠ 0)
    (hτ : ∀ s ∈ S, HasDerivAt τ ((ρ s) ^ (-2 : ℤ)) s)
    (hmaps : MapsTo τ S U) (hmaps_inv : MapsTo τ_inv U S)
    (hright : ∀ T ∈ U, τ (τ_inv T) = T) (hcont_inv : ContinuousOn τ_inv U) :
    IsGenErmakovConservativeOrigOn ω N (fun s ↦ ρ s * X (τ s)) (fun s ↦ ρ s * Y (τ s)) S ↔
      IsAutonomousErmakovOn (conservativeErmakovF N) (conservativeErmakovG N) X Y U :=
  isGenErmakovConservativeOrigOn_iff_rescaled.trans
    (isGenErmakovRescaledOn_leach_iff hS hU hρ hρ_ne hτ hmaps hmaps_inv hright hcont_inv)

/-! ### 4. Harmonic Oscillator and Lewis Invariant Specialization `N(u) = u ^ (-2) / 2` -/

/-- Derivative of `u ↦ u ^ (-2 : ℤ) / 2` away from `0`. -/
theorem hasDerivAt_inv_sq_div_two {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (fun w : ℝ ↦ w ^ (-2 : ℤ) / 2) (-u ^ (-3 : ℤ)) u := by
  refine ((hasDerivAt_zpow (-2 : ℤ) u (Or.inl hu)).div_const 2).congr_deriv ?_
  have hsub : (-2 : ℤ) - 1 = -3 := by norm_num
  rw [hsub]; push_cast; ring

/-- Vanishing of `conservativeErmakovF` for `N(u) = u ^ (-2 : ℤ) / 2` away from `0`. -/
theorem conservativeErmakovF_inv_sq_div_two {u : ℝ} (hu : u ≠ 0) :
    conservativeErmakovF (fun w : ℝ ↦ w ^ (-2 : ℤ) / 2) u = 0 := by
  rw [conservativeErmakovF_apply, (hasDerivAt_inv_sq_div_two hu).deriv,
    zpow_neg, zpow_ofNat, zpow_neg, zpow_ofNat]
  field_simp [hu]; ring

/-- Unit value of `conservativeErmakovG` for `N(u) = u ^ (-2 : ℤ) / 2` away from `0`. -/
theorem conservativeErmakovG_inv_sq_div_two {u : ℝ} (hu : u ≠ 0) :
    conservativeErmakovG (fun w : ℝ ↦ w ^ (-2 : ℤ) / 2) u = 1 := by
  rw [conservativeErmakovG_apply, (hasDerivAt_inv_sq_div_two hu).deriv, zpow_neg, zpow_ofNat]
  field_simp [hu]

/-- Force-term identity `-deriv N (y / x) / x³ = 1 / y³` for `N(u) = u ^ (-2 : ℤ) / 2`. -/
theorem neg_deriv_inv_sq_div_two_div_cube {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    -deriv (fun w : ℝ ↦ w ^ (-2 : ℤ) / 2) (y / x) / x ^ 3 = 1 / y ^ 3 := by
  rw [(hasDerivAt_inv_sq_div_two (div_ne_zero hy hx)).deriv, zpow_neg, zpow_ofNat]
  field_simp [hx, hy]

/-- Reduction of the conservative 2d Ermakov system for `N(u) = u ^ (-2 : ℤ) / 2` to the 1d
time-dependent harmonic oscillator `x'' + ω(t)² x = 0` and auxiliary Ermakov–Pinney equation
`y'' + ω(t)² y = y ^ (-3)`. -/
theorem isGenErmakovConservativeOrigOn_inv_sq_div_two_iff {ω x y : ℝ → ℝ} {S : Set ℝ} :
    IsGenErmakovConservativeOrigOn ω (fun u : ℝ ↦ u ^ (-2 : ℤ) / 2) x y S ↔
      (∀ t ∈ S, x t ≠ 0) ∧
        ODE.IsHillLinearSolOn (fun t ↦ (ω t) ^ 2) x S ∧
        ODE.IsErmakovSolOn (fun t ↦ (ω t) ^ 2) 1 y S := by
  rw [isGenErmakovConservativeOrigOn_iff_rescaled, isGenErmakovRescaledOn_iff,
    ODE.isHillLinearSolOn_def, ODE.isErmakovSolOn_iff_div_pow_three]
  constructor
  · intro h
    refine ⟨fun t ht ↦ (h t ht).1, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · obtain ⟨hx, hy, hdx, _, hddx, _, hodex, _⟩ := h t ht
      rw [conservativeErmakovF_inv_sq_div_two (div_ne_zero hy hx), mul_zero, add_zero] at hodex
      exact ⟨hdx, hddx, by linarith⟩
    · obtain ⟨hx, hy, _, hdy, _, hddy, _, hodey⟩ := h t ht
      rw [conservativeErmakovG_inv_sq_div_two (div_ne_zero hy hx), mul_one] at hodey
      exact ⟨hy, hdy, hddy, by linarith⟩
  · rintro ⟨hxne, hxsol, hysol⟩ t ht
    have hx := hxne t ht
    obtain ⟨hdx, hddx, hodex⟩ := hxsol t ht
    obtain ⟨hy, hdy, hddy, hodey⟩ := hysol t ht
    refine ⟨hx, hy, hdx, hdy, hddx, hddy, ?_, ?_⟩
    · rw [conservativeErmakovF_inv_sq_div_two (div_ne_zero hy hx), mul_zero, add_zero]; linarith
    · rw [conservativeErmakovG_inv_sq_div_two (div_ne_zero hy hx), mul_one]; linarith

/-- The classical Lewis invariant `I₀ = (1 / 2) (x ẏ - y ẋ)² + (1 / 2) (x / y)²`. -/
noncomputable def lewisInvariant (x dx y dy : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x * dy - y * dx) ^ 2 + (1 / 2 : ℝ) * (x / y) ^ 2

/-- Unapplied unfolding of `lewisInvariant`. -/
theorem lewisInvariant_def :
    lewisInvariant = fun x dx y dy ↦
      (1 / 2 : ℝ) * (x * dy - y * dx) ^ 2 + (1 / 2 : ℝ) * (x / y) ^ 2 := by rfl

/-- Pointwise evaluation of `lewisInvariant`. -/
@[simp, grind =]
theorem lewisInvariant_apply (x dx y dy : ℝ) :
    lewisInvariant x dx y dy =
      (1 / 2 : ℝ) * (x * dy - y * dx) ^ 2 + (1 / 2 : ℝ) * (x / y) ^ 2 := by rfl

/-- Exact relation `lewisInvariant = (1 / 2) * ODE.ermakovInvariant 1`. -/
theorem lewisInvariant_eq_half_ermakovInvariant (x dx y dy : ℝ → ℝ) (t : ℝ) :
    lewisInvariant (x t) (dx t) (y t) (dy t) =
      (1 / 2 : ℝ) * ODE.ermakovInvariant 1 x dx y dy t := by
  simp only [lewisInvariant_apply, ODE.ermakovInvariant_def]; ring

/-- Relation between `lewisInvariant` and `ermakovI0` for `N(u) = u ^ (-2 : ℤ) / 2`. -/
theorem lewisInvariant_eq_ermakovI0_sub_half {x dx y dy : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    lewisInvariant x dx y dy =
      ermakovI0 (fun u : ℝ ↦ u ^ (-2 : ℤ) / 2) !₂[x, y] !₂[dx, dy] - 1 / 2 := by
  rw [lewisInvariant_apply, ermakovI0_apply, planarAngularMomentum_apply]
  dsimp
  rw [zpow_neg, zpow_ofNat]; field_simp [hx, hy]; ring

/-- Vanishing time derivative of `lewisInvariant` along any Hill–Ermakov solution pair. -/
theorem hasDerivAt_lewisInvariant {ω x y : ℝ → ℝ} {S : Set ℝ} {t : ℝ}
    (hx : ODE.IsHillLinearSolOn (fun s ↦ (ω s) ^ 2) x S)
    (hy : ODE.IsErmakovSolOn (fun s ↦ (ω s) ^ 2) 1 y S) (ht : t ∈ S) :
    HasDerivAt (fun s ↦ lewisInvariant (x s) (deriv x s) (y s) (deriv y s)) 0 t := by
  have heq : (fun s ↦ lewisInvariant (x s) (deriv x s) (y s) (deriv y s)) =
      fun s ↦ (1 / 2 : ℝ) * ODE.ermakovInvariant 1 x (deriv x) y (deriv y) s :=
    funext fun s ↦ lewisInvariant_eq_half_ermakovInvariant x (deriv x) y (deriv y) s
  rw [heq]
  simpa using (ODE.hasDerivAt_ermakovInvariant_eq_zero hx hy ht).const_mul (1 / 2 : ℝ)

/-- Constancy of `lewisInvariant` on order-connected time intervals. -/
theorem lewisInvariant_eq_on_ordConnected {J : Set ℝ} (hJ : J.OrdConnected) {ω x y : ℝ → ℝ}
    (hx : ODE.IsHillLinearSolOn (fun s ↦ (ω s) ^ 2) x J)
    (hy : ODE.IsErmakovSolOn (fun s ↦ (ω s) ^ 2) 1 y J)
    {t t₀ : ℝ} (ht : t ∈ J) (ht₀ : t₀ ∈ J) :
    lewisInvariant (x t) (deriv x t) (y t) (deriv y t) =
      lewisInvariant (x t₀) (deriv x t₀) (y t₀) (deriv y t₀) :=
  eq_of_hasDerivAt_zero_on_ordConnected hJ
    (fun _ hs ↦ hasDerivAt_lewisInvariant hx hy hs) ht ht₀

end Papers.arxiv_2109_06276
