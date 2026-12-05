module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Zwierzyński, "The Singular Evolutoids
   Set and the Extended Evolutoids Front", arXiv:2107.08605, https://arxiv.org/abs/2107.08605.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_08605.Defs
public import TauCeti.Geometry.Manifold.Instances.AddCircle
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Topology
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Strong

import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Papers.arxiv_2107_08605.Evolutoids
import Papers.arxiv_2107_08605.SingularEvolutoidsSet
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Calculus.Sard.LowDimension
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.WithSeminorms

/-!
# Whitney $C^\infty$ Density Theorems for Evolutoids and Singular Evolutoids Sets

This module formalizes the Whitney $C^\infty$ density theorems for smooth closed planar curves in
Michał Zwierzyński, *The Singular Evolutoids Set and the Extended Evolutoids Front*
(`arXiv:2107.08605`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) on `AddCircle (2 * Real.pi)` with the native Whitney $C^\infty$ topologies.

## Source correspondence

- `Z_SES_and_EEF_2021.tex` Section 2, Proposition 2.2(v) (``).
- `Z_SES_and_EEF_2021.tex` Section 3, Theorem 3.2(v) (``) and the
  genericity remark immediately following its proof.
-/

public section

open Filter Topology MeasureTheory Set EuclideanGeometry
open scoped ContDiff Real InnerProductSpace Manifold

namespace Papers.arxiv_2107_08605

local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-! ### Section 1: Smooth Closed Curves and Generic Predicates -/

section Definitions

/-- The space $C^\infty(S^1, \mathbb{R}^2)$ of smooth closed planar curves, modeled on the
compact circle manifold `AddCircle (2 * Real.pi)`. -/
abbrev SmoothClosedCurve :=
  C^∞⟮𝓘(ℝ), AddCircle (2 * Real.pi);
    𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2)⟯

/-- Lift a smooth closed curve `f : SmoothClosedCurve` to its $2\pi$-periodic smooth
parameterization `ℝ → EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def closedCurveLift (f : SmoothClosedCurve) : ℝ → EuclideanSpace ℝ (Fin 2) :=
  fun t ↦ f (t : AddCircle (2 * Real.pi))

@[simp] theorem closedCurveLift_apply (f : SmoothClosedCurve) (t : ℝ) :
    closedCurveLift f t = f (t : AddCircle (2 * Real.pi)) := by rfl

/-- The lift of a smooth closed curve is $2\pi$-periodic. -/
theorem closedCurveLift_periodic (f : SmoothClosedCurve) :
    Function.Periodic (closedCurveLift f) (2 * Real.pi) := fun t ↦ by simp [closedCurveLift_apply]

/-- The lift of a smooth closed curve is $C^\infty$ on `ℝ`. -/
theorem closedCurveLift_contDiff (f : SmoothClosedCurve) : ContDiff ℝ ∞ (closedCurveLift f) :=
  contMDiff_iff_contDiff.mp
    (f.contMDiff.comp (AddCircle.isLocalDiffeomorph_coe (p := 2 * Real.pi) (n := ∞)).contMDiff)

/-- A smooth closed curve is **regular** if its velocity never vanishes. -/
def IsRegularClosedCurve (f : SmoothClosedCurve) : Prop :=
  ∀ t : ℝ, IsRegularAt (closedCurveLift f) t

@[simp, grind =] theorem isRegularClosedCurve_iff (f : SmoothClosedCurve) :
    IsRegularClosedCurve f ↔ ∀ t : ℝ, IsRegularAt (closedCurveLift f) t := by rfl

/-- A smooth closed curve has **at most cusp singularities** if every point is regular or an
ordinary cusp. -/
def HasAtMostCuspsClosedCurve (f : SmoothClosedCurve) : Prop :=
  ∀ t : ℝ, IsAtMostCuspAt (closedCurveLift f) t

@[simp, grind =] theorem hasAtMostCuspsClosedCurve_iff (f : SmoothClosedCurve) :
    HasAtMostCuspsClosedCurve f ↔ ∀ t : ℝ, IsAtMostCuspAt (closedCurveLift f) t := by rfl

/-- Every regular smooth closed curve has at most cusp singularities. -/
theorem IsRegularClosedCurve.hasAtMostCuspsClosedCurve {f : SmoothClosedCurve}
    (hf : IsRegularClosedCurve f) : HasAtMostCuspsClosedCurve f :=
  (hasAtMostCuspsClosedCurve_iff f).mpr fun t ↦ (isAtMostCuspAt_iff _ _).mpr (Or.inl (hf t))

/-- Genericity predicate for Proposition 2.2(v): `f` is a regular smooth closed curve whose
inflection points are non-degenerate and whose $\alpha$-evolutoid has at most cusp singularities at
every non-inflection point. -/
def HasGenericAlphaEvolutoid (α : ℝ) (f : SmoothClosedCurve) : Prop :=
  IsRegularClosedCurve f ∧
    (∀ t : ℝ, planarSignedCurvature (closedCurveLift f) t = 0 →
      IsNonDegenerateInflectionAt (closedCurveLift f) t) ∧
    (∀ t : ℝ, planarSignedCurvature (closedCurveLift f) t ≠ 0 →
      IsAtMostCuspAt (evolutoid α (closedCurveLift f)) t)

/-- Definitional unfolding of `HasGenericAlphaEvolutoid`. -/
theorem hasGenericAlphaEvolutoid_def (α : ℝ) (f : SmoothClosedCurve) :
    HasGenericAlphaEvolutoid α f ↔ IsRegularClosedCurve f ∧
      (∀ t : ℝ, planarSignedCurvature (closedCurveLift f) t = 0 →
        IsNonDegenerateInflectionAt (closedCurveLift f) t) ∧
      (∀ t : ℝ, planarSignedCurvature (closedCurveLift f) t ≠ 0 →
        IsAtMostCuspAt (evolutoid α (closedCurveLift f)) t) := by rfl

/-- Genericity predicate for Theorem 3.2(v): `f` has at most cusp singularities (with
non-degenerate inflections at regular curvature zeros) and its singular evolutoids set admits a
$2\pi$-periodic $C^\infty$ parameterization `γ` extending `sesParamRational (closedCurveLift f)`
with at most cusp singularities, no undulation points, and at most non-degenerate inflection
points. -/
def HasGenericSES (f : SmoothClosedCurve) : Prop :=
  HasAtMostCuspsClosedCurve f ∧
    (∀ t : ℝ, IsRegularAt (closedCurveLift f) t → planarSignedCurvature (closedCurveLift f) t = 0 →
      IsNonDegenerateInflectionAt (closedCurveLift f) t) ∧
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2),
      ContDiff ℝ ∞ γ ∧ Function.Periodic γ (2 * Real.pi) ∧
      (∀ t : ℝ, IsRegularAt (closedCurveLift f) t →
        planarSignedCurvature (closedCurveLift f) t ≠ 0 →
        γ t = sesParamRational (closedCurveLift f) t) ∧
      (∀ t : ℝ, IsAtMostCuspAt γ t) ∧ (∀ t : ℝ, ¬ IsUndulationAt γ t) ∧
      (∀ t : ℝ, IsInflectionAt γ t → IsNonDegenerateInflectionAt γ t) ∧
      (∀ t : ℝ, IsRegularAt γ t → planarSignedCurvature γ t = 0 →
        IsNonDegenerateInflectionAt γ t)

/-- Definitional unfolding of `HasGenericSES`. -/
theorem hasGenericSES_def (f : SmoothClosedCurve) :
    HasGenericSES f ↔ HasAtMostCuspsClosedCurve f ∧
      (∀ t : ℝ, IsRegularAt (closedCurveLift f) t →
        planarSignedCurvature (closedCurveLift f) t = 0 →
        IsNonDegenerateInflectionAt (closedCurveLift f) t) ∧
      ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2),
        ContDiff ℝ ∞ γ ∧ Function.Periodic γ (2 * Real.pi) ∧
        (∀ t : ℝ, IsRegularAt (closedCurveLift f) t →
          planarSignedCurvature (closedCurveLift f) t ≠ 0 →
          γ t = sesParamRational (closedCurveLift f) t) ∧
        (∀ t : ℝ, IsAtMostCuspAt γ t) ∧ (∀ t : ℝ, ¬ IsUndulationAt γ t) ∧
        (∀ t : ℝ, IsInflectionAt γ t → IsNonDegenerateInflectionAt γ t) ∧
        (∀ t : ℝ, IsRegularAt γ t → planarSignedCurvature γ t = 0 →
          IsNonDegenerateInflectionAt γ t) := by rfl

end Definitions

/-! ### Section 2: Reparameterization Invariance and Local Arc-Length Coordinates -/

section Reparameterization

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private lemma nat_le_infty (n : ℕ) : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
private lemma diffAt_of_infty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {t : ℝ} (h : ContDiffAt ℝ ∞ f t) : DifferentiableAt ℝ f t :=
  h.differentiableAt (by norm_num)
private lemma ev_fin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {t : ℝ} (m : ℕ) (h : ContDiffAt ℝ ∞ f t) : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ m f s :=
  (h.of_le (nat_le_infty m)).eventually (by simp)
private lemma deriv_infty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {t : ℝ} (h : ContDiffAt ℝ ∞ f t) : ContDiffAt ℝ ∞ (deriv f) t :=
  h.derivWithin (by simp)
private lemma contDiffAt_iteratedDeriv_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {t : ℝ} (k : ℕ) {m n : ℕ∞ω} (hg : ContDiffAt ℝ n g t)
    (hmn : m + (k : ℕ∞ω) ≤ n) : ContDiffAt ℝ m (iteratedDeriv k g) t := by
  induction k generalizing m with
  | zero => simpa [iteratedDeriv_zero] using hg.of_le (by simpa using hmn)
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact (ih (m := m + 1) (by simpa [Nat.cast_add, add_assoc, add_comm, add_left_comm] using
      hmn)).derivWithin le_rfl
private lemma hasDerivAt_iteratedDeriv_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {t : ℝ} (k : ℕ) {n : ℕ∞ω} (hg : ContDiffAt ℝ n g t)
    (hkn : (1 : ℕ∞ω) + (k : ℕ∞ω) ≤ n) :
    HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k + 1) g t) t := by
  simpa [iteratedDeriv_succ] using
    ((contDiffAt_iteratedDeriv_local k hg hkn).differentiableAt one_ne_zero).hasDerivAt
private lemma hd1_of_cd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {t : ℝ} {n : ℕ∞ω} (hg : ContDiffAt ℝ n g t) (hn : (2 : ℕ∞ω) ≤ n) :
    HasDerivAt (deriv g) (iteratedDeriv 2 g t) t := by
  simpa [iteratedDeriv_one] using hasDerivAt_iteratedDeriv_local 1 hg (le_trans (by norm_num) hn)
private lemma contDiffAt_planarCross {u v : ℝ → E2} {t : ℝ}
    (hu : ContDiffAt ℝ ∞ u t) (hv : ContDiffAt ℝ ∞ v t) :
    ContDiffAt ℝ ∞ (fun s ↦ planarCross (u s) (v s)) t := by
  have hp : ∀ {w : ℝ → E2} (c : Fin 2), ContDiffAt ℝ ∞ w t → ContDiffAt ℝ ∞ (fun s ↦ w s c) t :=
    fun c hw ↦ by
      simpa [Function.comp_def] using (EuclideanSpace.proj c).contDiff.contDiffAt.comp t hw
  simpa only [planarCross_def] using ((hp 0 hu).mul (hp 1 hv)).sub ((hp 1 hu).mul (hp 0 hv))
private lemma hasDerivAt_planarCross_local {u v : ℝ → E2} {u' v' : E2} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ planarCross (u s) (v s))
      (planarCross u' (v t) + planarCross (u t) v') t := by
  have hp : ∀ {w : ℝ → E2} {w' : E2} (c : Fin 2), HasDerivAt w w' t →
      HasDerivAt (fun s ↦ w s c) (w' c) t := fun c hw ↦ by
    simpa [Function.comp_def] using (EuclideanSpace.proj c).hasFDerivAt.comp_hasDerivAt t hw
  simp only [planarCross_def]
  convert ((hp 0 hu).fun_mul (hp 1 hv)).fun_sub ((hp 1 hu).fun_mul (hp 0 hv)) using 1; ring
private lemma deriv_comp_chain1 {h : ℝ → E2} {L : ℝ → ℝ} {t : ℝ}
    (hh : DifferentiableAt ℝ h (L t)) (hL : DifferentiableAt ℝ L t) :
    deriv (h ∘ L) t = deriv L t • deriv h (L t) := (hh.hasDerivAt.scomp t hL.hasDerivAt).deriv
private lemma iteratedDeriv_two_comp {h : ℝ → E2} {L : ℝ → ℝ} {t : ℝ}
    (hh : ContDiffAt ℝ 2 h (L t)) (hL : ContDiffAt ℝ 2 L t) :
    iteratedDeriv 2 (h ∘ L) t =
      iteratedDeriv 2 L t • deriv h (L t) + (deriv L t) ^ 2 • iteratedDeriv 2 h (L t) := by
  have hd1 : deriv (h ∘ L) =ᶠ[𝓝 t] fun u ↦ deriv L u • (deriv h ∘ L) u := by
    filter_upwards [(hL.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num),
      (hL.continuousAt.eventually (hh.eventually (by norm_num))).mono fun _ h ↦
        h.differentiableAt (by norm_num)] with u huL huh using deriv_comp_chain1 huh huL
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1.deriv_eq,
    ((hd1_of_cd hL le_rfl).fun_smul ((hd1_of_cd hh le_rfl).scomp t
      (hL.differentiableAt (by norm_num)).hasDerivAt)).deriv,
    Function.comp_apply, smul_smul, sq, add_comm]
private lemma iteratedDeriv_three_comp {h : ℝ → E2} {L : ℝ → ℝ} {t : ℝ}
    (hh : ContDiffAt ℝ 3 h (L t)) (hL : ContDiffAt ℝ 3 L t) :
    iteratedDeriv 3 (h ∘ L) t =
      iteratedDeriv 3 L t • deriv h (L t) +
        (3 * deriv L t * iteratedDeriv 2 L t) • iteratedDeriv 2 h (L t) +
        (deriv L t) ^ 3 • iteratedDeriv 3 h (L t) := by
  have hd2 : iteratedDeriv 2 (h ∘ L) =ᶠ[𝓝 t] fun u ↦
      iteratedDeriv 2 L u • (deriv h ∘ L) u + (deriv L u) ^ 2 • (iteratedDeriv 2 h ∘ L) u := by
    filter_upwards [(hL.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).eventually (by norm_num),
      hL.continuousAt.eventually ((hh.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).eventually
        (by norm_num))] with u huL huh using iteratedDeriv_two_comp huh huL
  have hL1 := (hL.differentiableAt (by norm_num)).hasDerivAt
  have hsq : HasDerivAt (fun u ↦ (deriv L u) ^ 2) (2 * deriv L t * iteratedDeriv 2 L t) t := by
    convert (hd1_of_cd hL (by norm_num)).fun_pow 2 using 1; ring
  rw [iteratedDeriv_succ, hd2.deriv_eq,
    (((hasDerivAt_iteratedDeriv_local 2 hL (by norm_num)).fun_smul
      ((hd1_of_cd hh (by norm_num)).scomp t hL1)).fun_add
      (hsq.fun_smul ((hasDerivAt_iteratedDeriv_local 2 hh (by norm_num)).scomp t hL1))).deriv]
  simp only [Function.comp_apply, smul_smul]; module
private lemma planarCross_comp_deriv23 {h : ℝ → E2} {L : ℝ → ℝ} {t : ℝ}
    (hh : ContDiffAt ℝ 3 h (L t)) (hL : ContDiffAt ℝ 3 L t) :
    planarCross (deriv (h ∘ L) t) (iteratedDeriv 2 (h ∘ L) t) =
      deriv L t ^ 3 * planarCross (deriv h (L t)) (iteratedDeriv 2 h (L t)) ∧
    planarCross (deriv (h ∘ L) t) (iteratedDeriv 3 (h ∘ L) t) =
      3 * deriv L t ^ 2 * iteratedDeriv 2 L t *
        planarCross (deriv h (L t)) (iteratedDeriv 2 h (L t)) +
      deriv L t ^ 4 * planarCross (deriv h (L t)) (iteratedDeriv 3 h (L t)) := by
  have h1 := deriv_comp_chain1 (hh.differentiableAt (by norm_num))
    (hL.differentiableAt (by norm_num))
  have h2 := iteratedDeriv_two_comp (hh.of_le (by norm_num)) (hL.of_le (by norm_num))
  have h3 := iteratedDeriv_three_comp hh hL
  refine ⟨by rw [h1, h2, planarCross_add_right, planarCross_smul_left, planarCross_smul_right,
      planarCross_self, mul_zero, mul_zero, zero_add, planarCross_smul_left,
      planarCross_smul_right]; ring,
    by rw [h1, h3, planarCross_add_right, planarCross_add_right, planarCross_smul_left,
      planarCross_smul_right, planarCross_self, mul_zero, mul_zero, zero_add,
      planarCross_smul_left, planarCross_smul_right, planarCross_smul_left,
      planarCross_smul_right]; ring⟩
private lemma isRegularAt_comp_of_pos {h : ℝ → E2} {L : ℝ → ℝ} {t : ℝ}
    (hh : DifferentiableAt ℝ h (L t)) (hL : DifferentiableAt ℝ L t) (hL' : 0 < deriv L t) :
    IsRegularAt (h ∘ L) t ↔ IsRegularAt h (L t) := by
  rw [isRegularAt_iff, isRegularAt_iff, deriv_comp_chain1 hh hL, smul_ne_zero_iff]; simp [hL'.ne']
private lemma isAtMostCuspAt_comp_of_pos {h : ℝ → E2} {L : ℝ → ℝ} {t : ℝ}
    (hh : ContDiffAt ℝ 3 h (L t)) (hL : ContDiffAt ℝ 3 L t) (hL' : 0 < deriv L t) :
    IsAtMostCuspAt (h ∘ L) t ↔ IsAtMostCuspAt h (L t) := by
  have hd_h := hh.differentiableAt (by norm_num); have hd_L := hL.differentiableAt (by norm_num)
  rw [isAtMostCuspAt_iff, isAtMostCuspAt_iff, isRegularAt_comp_of_pos hd_h hd_L hL',
    isCuspAt_iff, isCuspAt_iff, deriv_comp_chain1 hd_h hd_L, smul_eq_zero, or_iff_right hL'.ne']
  have h2 := iteratedDeriv_two_comp (hh.of_le (by norm_num)) (hL.of_le (by norm_num))
  have h3 := iteratedDeriv_three_comp hh hL
  refine or_congr_right (and_congr_right fun h0 ↦ ?_)
  rw [h0, smul_zero, zero_add] at h2 h3
  rw [h2, h3, planarCross_add_right, planarCross_smul_left, planarCross_smul_right,
    planarCross_smul_left, planarCross_smul_right, planarCross_self, mul_zero, mul_zero, zero_add]
  exact ⟨fun hcr hc ↦ hcr (by rw [hc, mul_zero, mul_zero]),
    fun hcr ↦ mul_ne_zero (pow_ne_zero 2 hL'.ne') (mul_ne_zero (pow_ne_zero 3 hL'.ne') hcr)⟩
private lemma isNonDegenerateInflectionAt_comp_of_pos {h : ℝ → E2} {L : ℝ → ℝ} {t : ℝ}
    (hh : ContDiffAt ℝ 3 h (L t)) (hL : ContDiffAt ℝ 3 L t) (hL' : 0 < deriv L t) :
    IsNonDegenerateInflectionAt (h ∘ L) t ↔ IsNonDegenerateInflectionAt h (L t) := by
  obtain ⟨hc2, hc3⟩ := planarCross_comp_deriv23 hh hL
  rw [isNonDegenerateInflectionAt_iff, isNonDegenerateInflectionAt_iff,
    isRegularAt_comp_of_pos (hh.differentiableAt (by norm_num))
      (hL.differentiableAt (by norm_num)) hL',
    hc2, mul_eq_zero, or_iff_right (pow_ne_zero 3 hL'.ne')]
  refine and_congr_right fun _ ↦ and_congr_right fun h0 ↦ ?_
  rw [hc3, h0, mul_zero, zero_add]
  exact ⟨fun hne hc ↦ hne (by rw [hc, mul_zero]), fun hne ↦ mul_ne_zero (pow_ne_zero 4 hL'.ne') hne⟩
private lemma isAtMostCuspAt_congr {f g : ℝ → E2} {t : ℝ} (h : f =ᶠ[𝓝 t] g) :
    IsAtMostCuspAt f t ↔ IsAtMostCuspAt g t := by
  simp [isAtMostCuspAt_iff, isRegularAt_iff, isCuspAt_iff, h.deriv_eq,
    Filter.EventuallyEq.iteratedDeriv_eq 2 h, Filter.EventuallyEq.iteratedDeriv_eq 3 h]
private lemma isNonDegenerateInflectionAt_congr {f g : ℝ → E2} {t : ℝ} (h : f =ᶠ[𝓝 t] g) :
    IsNonDegenerateInflectionAt f t ↔ IsNonDegenerateInflectionAt g t := by
  simp [isNonDegenerateInflectionAt_iff, isRegularAt_iff, h.deriv_eq,
    Filter.EventuallyEq.iteratedDeriv_eq 2 h, Filter.EventuallyEq.iteratedDeriv_eq 3 h]
private lemma planarSignedCurvature_congr_comp {g h : ℝ → E2} {L : ℝ → ℝ} {v t : ℝ}
    (ht : g =ᶠ[𝓝 t] h ∘ L) (hL' : HasDerivAt L v t) (hv : 0 < v)
    (hLC : ContDiffAt ℝ 2 L t) (hhC : ContDiffAt ℝ 2 h (L t)) :
    planarSignedCurvature g t = planarSignedCurvature h (L t) := by
  have h2 : deriv (deriv g) t = deriv (deriv (h ∘ L)) t := by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using Filter.EventuallyEq.iteratedDeriv_eq 2 ht
  rw [planarSignedCurvature_def, ht.deriv_eq, h2, ← planarSignedCurvature_def]
  exact planarSignedCurvature_comp_of_pos hL' hv hLC hhC
private lemma not_isUndulationAt_of_isInflectionAt {γ : ℝ → E2} {t : ℝ}
    (hinf : IsInflectionAt γ t) : ¬ IsUndulationAt γ t := fun hund ↦ by
  rcases (isInflectionAt_def γ t).mp hinf with ⟨_, _, ⟨hlt, hgt⟩ | ⟨hlt, hgt⟩⟩ <;>
  rcases (isUndulationAt_def γ t).mp hund with ⟨_, _, hpos | hneg⟩
  · obtain ⟨_, _, _⟩ := (hlt.and (nhdsWithin_mono t (fun _ hu ↦ ne_of_lt hu) hpos)).exists; linarith
  · obtain ⟨_, _, _⟩ := (hgt.and (nhdsWithin_mono t (fun _ hu ↦ ne_of_gt hu) hneg)).exists; linarith
  · obtain ⟨_, _, _⟩ := (hgt.and (nhdsWithin_mono t (fun _ hu ↦ ne_of_gt hu) hpos)).exists; linarith
  · obtain ⟨_, _, _⟩ := (hlt.and (nhdsWithin_mono t (fun _ hu ↦ ne_of_lt hu) hneg)).exists; linarith

/-- Local arc-length reparameterization around `t₀` for any smooth regular curve `g`. -/
private lemma exists_local_unitSpeed_reparam {g : ℝ → E2} (hg : ContDiff ℝ ∞ g)
    (hreg : ∀ t : ℝ, deriv g t ≠ 0) (t₀ : ℝ) :
    ∃ (L : ℝ → ℝ) (f_arc : ℝ → E2), ContDiff ℝ ∞ L ∧ (∀ t, HasDerivAt L ‖deriv g t‖ t) ∧
      ContDiffAt ℝ ∞ f_arc (L t₀) ∧ (∀ᶠ s in 𝓝 (L t₀), IsUnitSpeedAt f_arc s) ∧
      g =ᶠ[𝓝 t₀] f_arc ∘ L := by
  let speed : ℝ → ℝ := fun u ↦ ‖deriv g u‖
  have hspeedC : ContDiff ℝ ∞ speed := contDiff_iff_contDiffAt.mpr fun t ↦
    ((contDiff_infty_iff_deriv.mp hg).2.contDiffAt).norm ℝ (hreg t)
  let L : ℝ → ℝ := fun t ↦ ∫ u in t₀..t, speed u
  have hL_deriv : ∀ t, HasDerivAt L (speed t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hspeedC.continuous.intervalIntegrable t₀ t)
      (hspeedC.continuous.stronglyMeasurableAtFilter _ _) hspeedC.continuous.continuousAt
  have hLC : ContDiff ℝ ∞ L := contDiff_infty_iff_deriv.mpr
    ⟨fun t ↦ (hL_deriv t).differentiableAt,
      by rwa [show deriv L = speed from funext fun t ↦ (hL_deriv t).deriv]⟩
  have hsp0 : speed t₀ ≠ 0 := norm_ne_zero_iff.mpr (hreg t₀)
  have hsf := (hLC.contDiffAt.hasStrictDerivAt (hL_deriv t₀) (by simp)).hasStrictFDerivAt_equiv hsp0
  let e := hsf.toOpenPartialHomeomorph L
  have ht0 := hsf.mem_toOpenPartialHomeomorph_source
  have hs0 := hsf.image_mem_toOpenPartialHomeomorph_target
  have he : (e : ℝ → ℝ) = L := hsf.toOpenPartialHomeomorph_coe
  have hsymm_eq : e.symm (L t₀) = t₀ := by have := e.left_inv ht0; rwa [he] at this
  have hsymmC : ContDiffAt ℝ ∞ e.symm (L t₀) := e.contDiffAt_symm_deriv (f₀' := speed t₀) hsp0 hs0
    (by rw [he, hsymm_eq]; exact hL_deriv t₀) (by rw [he, hsymm_eq]; exact hLC.contDiffAt)
  refine ⟨L, g ∘ e.symm, hLC, hL_deriv, hg.contDiffAt.comp (L t₀) hsymmC, ?_,
    Filter.eventually_of_mem (e.open_source.mem_nhds ht0) fun t ht ↦ by
      have := e.left_inv ht; rw [he] at this; simp [Function.comp, this]⟩
  filter_upwards [e.open_target.mem_nhds hs0,
    (ev_fin 1 hsymmC).mono fun s hs ↦ hs.differentiableAt one_ne_zero] with s hs_mem hs_diff
  have hcomp : L ∘ e.symm =ᶠ[𝓝 s] id :=
    Filter.eventually_of_mem (e.open_target.mem_nhds hs_mem) fun u hu ↦ by
      have := e.right_inv hu; rwa [he] at this
  have h1 : speed (e.symm s) * deriv e.symm s = 1 := by
    have hc := ((hL_deriv (e.symm s)).comp s hs_diff.hasDerivAt).deriv
    change deriv (L ∘ e.symm) s = _ at hc; rw [hcomp.deriv_eq, deriv_id s] at hc; exact hc.symm
  have hsymm_pos : 0 < deriv e.symm s := by nlinarith [norm_pos_iff.mpr (hreg (e.symm s))]
  rw [isUnitSpeedAt_iff, deriv_comp_chain1 (diffAt_of_infty hg.contDiffAt) hs_diff,
    norm_smul, Real.norm_of_nonneg hsymm_pos.le, mul_comm]; exact h1

private lemma evolutoid_comp_eventually {α : ℝ} {g f_arc : ℝ → E2} {L : ℝ → ℝ} {t₀ : ℝ}
    (hg_eq : g =ᶠ[𝓝 t₀] f_arc ∘ L) (hLC : ContDiff ℝ ∞ L) (hL' : ∀ t, HasDerivAt L ‖deriv g t‖ t)
    (hreg : ∀ t, deriv g t ≠ 0) (hfC : ContDiffAt ℝ ∞ f_arc (L t₀)) :
    evolutoid α g =ᶠ[𝓝 t₀] (evolutoid α f_arc) ∘ L := by
  filter_upwards [hg_eq.eventuallyEq_nhds,
    hLC.continuous.continuousAt.eventually (ev_fin 2 hfC)] with t ht hft
  have hpos : 0 < ‖deriv g t‖ := norm_pos_iff.mpr (hreg t)
  have hT : planarUnitTangent g t = planarUnitTangent f_arc (L t) := by
    rw [planarUnitTangent_def, ht.deriv_eq, ← planarUnitTangent_def]
    exact planarUnitTangent_comp_of_pos (hL' t) hpos (hft.differentiableAt (by norm_num))
  have hK := planarSignedCurvature_congr_comp ht (hL' t) hpos
    (hLC.contDiffAt.of_le (nat_le_infty 2)) hft
  simp only [Function.comp_apply, evolutoid_def, radiusOfCurvature_def, ht.self_of_nhds, hT, hK]

private lemma inner_deriv_second_eq_zero_local {f : ℝ → E2} {s : ℝ}
    (hf : ContDiffAt ℝ 3 f s) (hunit : ∀ᶠ u in 𝓝 s, IsUnitSpeedAt f u) :
    ⟪deriv f s, iteratedDeriv 2 f s⟫_ℝ = 0 := by
  have hnormsq : (fun u ↦ ⟪deriv f u, deriv f u⟫_ℝ) =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ) :=
    hunit.mono fun u hu ↦ by
      change ⟪deriv f u, deriv f u⟫_ℝ = 1
      rw [real_inner_self_eq_norm_sq, (isUnitSpeedAt_iff _ _).mp hu, one_pow]
  have hd := hd1_of_cd hf (by norm_num)
  have h0 : ⟪deriv f s, iteratedDeriv 2 f s⟫_ℝ + ⟪iteratedDeriv 2 f s, deriv f s⟫_ℝ = 0 := by
    rw [← (hd.inner ℝ hd).deriv, hnormsq.deriv_eq, deriv_const]
  linarith [real_inner_comm (deriv f s) (iteratedDeriv 2 f s)]

private lemma sesParamRational_comp_eventually {g f_arc : ℝ → E2} {L : ℝ → ℝ} {t₀ : ℝ}
    (hg_eq : g =ᶠ[𝓝 t₀] f_arc ∘ L) (hLC : ContDiff ℝ ∞ L) (hL' : ∀ t, HasDerivAt L ‖deriv g t‖ t)
    (hreg : ∀ t, deriv g t ≠ 0) (hfC : ContDiffAt ℝ ∞ f_arc (L t₀))
    (hunit : ∀ᶠ s in 𝓝 (L t₀), IsUnitSpeedAt f_arc s) :
    sesParamRational g =ᶠ[𝓝 t₀] (sesParamRational f_arc) ∘ L := by
  filter_upwards [hg_eq.eventuallyEq_nhds, hLC.continuous.continuousAt.eventually (ev_fin 3 hfC),
    hLC.continuous.continuousAt.eventually hunit.eventually_nhds] with t ht hft hut
  have hLt_pos : 0 < deriv L t := by rw [(hL' t).deriv]; exact norm_pos_iff.mpr (hreg t)
  have h1 : deriv g t = deriv L t • deriv f_arc (L t) := by
    rw [ht.deriv_eq]
    exact deriv_comp_chain1 (hft.differentiableAt (by norm_num)) (diffAt_of_infty hLC.contDiffAt)
  have h2 : iteratedDeriv 2 g t =
      iteratedDeriv 2 L t • deriv f_arc (L t) + (deriv L t) ^ 2 • iteratedDeriv 2 f_arc (L t) := by
    rw [Filter.EventuallyEq.iteratedDeriv_eq 2 ht]
    exact iteratedDeriv_two_comp (hft.of_le (by norm_num)) (hLC.contDiffAt.of_le (nat_le_infty 2))
  obtain ⟨hc2, hc3⟩ :=
    planarCross_comp_deriv23 hft ((hLC.contDiffAt (x := t)).of_le (nat_le_infty 3))
  rw [← ht.deriv_eq, ← Filter.EventuallyEq.iteratedDeriv_eq 2 ht] at hc2
  rw [← ht.deriv_eq, ← Filter.EventuallyEq.iteratedDeriv_eq 3 ht] at hc3
  have hu0 : ‖deriv f_arc (L t)‖ = 1 := (isUnitSpeedAt_iff _ _).mp hut.self_of_nhds
  have horth := inner_deriv_second_eq_zero_local hft hut
  have hv_g : ‖deriv g t‖ ^ 2 = deriv L t ^ 2 := by
    rw [h1, norm_smul, Real.norm_of_nonneg hLt_pos.le, hu0, mul_one]
  have hv'_g : 2 * ⟪deriv g t, iteratedDeriv 2 g t⟫_ℝ = 2 * deriv L t * iteratedDeriv 2 L t := by
    rw [h1, h2, inner_add_right, inner_smul_left, inner_smul_right, inner_smul_left,
      inner_smul_right, real_inner_self_eq_norm_sq, hu0, horth]; simp; ring
  have hrot1 : rot90 (deriv g t) = deriv L t • rot90 (deriv f_arc (L t)) := by
    rw [h1, ← rot90CLM_apply, map_smul, rot90CLM_apply]
  rw [Function.comp_apply, sesParamRational_def, sesParamRational_def, ht.self_of_nhds,
    hv_g, hv'_g, hc2, hc3, hrot1, h1]
  simp only [hu0, one_pow, horth, mul_zero, zero_mul, zero_sub, one_mul, neg_sq]
  rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul]
  have hv12 : deriv L t ^ 12 ≠ 0 := pow_ne_zero 12 hLt_pos.ne'
  set v := deriv L t; set aL := iteratedDeriv 2 L t
  set A := planarCross (deriv f_arc (L t)) (iteratedDeriv 2 f_arc (L t))
  set B := planarCross (deriv f_arc (L t)) (iteratedDeriv 3 f_arc (L t))
  have hden : (v ^ 3 * A) ^ 4 + (3 / 2 * (2 * v * aL) * (v ^ 3 * A) -
      v ^ 2 * (3 * v ^ 2 * aL * A + v ^ 4 * B)) ^ 2 = v ^ 12 * (A ^ 4 + B ^ 2) := by ring
  have hnum : -(3 / 2 * (2 * v * aL) * (v ^ 3 * A) -
      v ^ 2 * (3 * v ^ 2 * aL * A + v ^ 4 * B)) = v ^ 6 * B := by ring
  congr 1; congr 1 <;> congr 1
  · rw [hden, hnum, show v ^ 2 * (v ^ 3 * A) / (v ^ 12 * (A ^ 4 + B ^ 2)) * (v ^ 6 * B) * v =
      (v ^ 12 * (v ^ 12)⁻¹) * (A * B / (A ^ 4 + B ^ 2)) by rw [div_eq_mul_inv, mul_inv]; ring,
      mul_inv_cancel₀ hv12]; ring
  · rw [hden, show v ^ 2 * (v ^ 3 * A) / (v ^ 12 * (A ^ 4 + B ^ 2)) * (v ^ 3 * A) ^ 2 * v =
      (v ^ 12 * (v ^ 12)⁻¹) * (A ^ 3 / (A ^ 4 + B ^ 2)) by rw [div_eq_mul_inv, mul_inv]; ring,
      mul_inv_cancel₀ hv12]; ring

private lemma iteratedDeriv_smul_3 {a : ℝ → ℝ} {v : ℝ → E2} {s₀ : ℝ}
    (ha : ContDiffAt ℝ ∞ a s₀) (hv : ContDiffAt ℝ ∞ v s₀) :
    deriv (fun s ↦ a s • v s) s₀ = deriv a s₀ • v s₀ + a s₀ • deriv v s₀ ∧
    iteratedDeriv 2 (fun s ↦ a s • v s) s₀ =
      iteratedDeriv 2 a s₀ • v s₀ + (2 * deriv a s₀) • deriv v s₀ +
        a s₀ • iteratedDeriv 2 v s₀ ∧
    iteratedDeriv 3 (fun s ↦ a s • v s) s₀ =
      iteratedDeriv 3 a s₀ • v s₀ + (3 * iteratedDeriv 2 a s₀) • deriv v s₀ +
        (3 * deriv a s₀) • iteratedDeriv 2 v s₀ + a s₀ • iteratedDeriv 3 v s₀ := by
  have hd1_ev : deriv (fun u ↦ a u • v u) =ᶠ[𝓝 s₀] fun s ↦ deriv a s • v s + a s • deriv v s := by
    filter_upwards [ev_fin 1 ha, ev_fin 1 hv] with s has hvs
    rw [((has.differentiableAt one_ne_zero).hasDerivAt.fun_smul
      (hvs.differentiableAt one_ne_zero).hasDerivAt).deriv, add_comm]
  have hd2_ev : iteratedDeriv 2 (fun u ↦ a u • v u) =ᶠ[𝓝 s₀] fun s ↦
      iteratedDeriv 2 a s • v s + (2 * deriv a s) • deriv v s + a s • iteratedDeriv 2 v s := by
    filter_upwards [hd1_ev.eventuallyEq_nhds, ev_fin 2 ha, ev_fin 2 hv] with s h1e has hvs
    rw [iteratedDeriv_succ, iteratedDeriv_one, h1e.deriv_eq,
      (((hd1_of_cd has le_rfl).fun_smul (hvs.differentiableAt (by norm_num)).hasDerivAt).fun_add
        ((has.differentiableAt (by norm_num)).hasDerivAt.fun_smul (hd1_of_cd hvs le_rfl))).deriv]
    module
  refine ⟨hd1_ev.self_of_nhds, hd2_ev.self_of_nhds, ?_⟩
  rw [iteratedDeriv_succ, hd2_ev.deriv_eq,
    ((((hasDerivAt_iteratedDeriv_local 2 ha (by simp)).fun_smul
      (diffAt_of_infty hv).hasDerivAt).fun_add (((hd1_of_cd ha (by simp)).const_mul 2).fun_smul
        (hd1_of_cd hv (by simp)))).fun_add ((diffAt_of_infty ha).hasDerivAt.fun_smul
      (hasDerivAt_iteratedDeriv_local 2 hv (by simp)))).deriv]; module

private lemma iteratedDeriv_cube_zero {a : ℝ → ℝ} {s₀ : ℝ} (ha : ContDiffAt ℝ ∞ a s₀)
    (ha0 : a s₀ = 0) :
    deriv (fun s ↦ a s ^ 3) s₀ = 0 ∧ iteratedDeriv 2 (fun s ↦ a s ^ 3) s₀ = 0 ∧
      iteratedDeriv 3 (fun s ↦ a s ^ 3) s₀ = 6 * deriv a s₀ ^ 3 := by
  have hd1 : deriv (fun s ↦ a s ^ 3) =ᶠ[𝓝 s₀] fun s ↦ 3 * a s ^ 2 * deriv a s := by
    filter_upwards [ev_fin 1 ha] with s hs
    simpa [mul_assoc] using ((hs.differentiableAt one_ne_zero).hasDerivAt.fun_pow 3).deriv
  have hd2 : iteratedDeriv 2 (fun s ↦ a s ^ 3) =ᶠ[𝓝 s₀] fun s ↦
      6 * a s * deriv a s ^ 2 + 3 * a s ^ 2 * iteratedDeriv 2 a s := by
    filter_upwards [hd1.eventuallyEq_nhds, ev_fin 2 ha] with s h1 hs
    rw [iteratedDeriv_succ, iteratedDeriv_one, h1.deriv_eq]
    convert ((((hs.differentiableAt (by norm_num)).hasDerivAt.fun_pow 2).const_mul 3).fun_mul
      (hd1_of_cd hs le_rfl)).deriv using 1; ring
  refine ⟨by have h := hd1.self_of_nhds; dsimp only at h; rw [h, ha0]; ring,
    by have h := hd2.self_of_nhds; dsimp only at h; rw [h, ha0]; ring, ?_⟩
  rw [iteratedDeriv_succ, hd2.deriv_eq]
  have h1d := (diffAt_of_infty ha).hasDerivAt
  rw [((((h1d.const_mul 6).fun_mul ((hd1_of_cd ha (by simp)).fun_pow 2)).fun_add
    (((h1d.fun_pow 2).const_mul 3).fun_mul
      (hasDerivAt_iteratedDeriv_local 2 ha (by simp)))).deriv), ha0]; ring

/-- At a non-degenerate inflection point of a unit-speed curve `f`, `sesParamRational f` is
smooth, regular, and has a non-degenerate inflection point (`det(γ', γ''') = 20 κ'(s₀) ≠ 0`). -/
private lemma sesParamRational_at_nonDegenerateInflection {f : ℝ → E2} {s₀ : ℝ}
    (hf : ContDiffAt ℝ ∞ f s₀) (hunit : ∀ᶠ s in 𝓝 s₀, IsUnitSpeedAt f s)
    (hnd : IsNonDegenerateInflectionAt f s₀) :
    ContDiffAt ℝ ∞ (sesParamRational f) s₀ ∧ IsRegularAt (sesParamRational f) s₀ ∧
      IsNonDegenerateInflectionAt (sesParamRational f) s₀ := by
  let κ : ℝ → ℝ := fun s ↦ planarCross (deriv f s) (iteratedDeriv 2 f s)
  have h1C := deriv_infty hf
  have hκ0 : κ s₀ = 0 := ((isNonDegenerateInflectionAt_iff f s₀).mp hnd).2.1
  have hκC : ContDiffAt ℝ ∞ κ s₀ :=
    contDiffAt_planarCross h1C (contDiffAt_iteratedDeriv_local 2 hf (by simp))
  have hκ'_eq : ∀ᶠ s in 𝓝 s₀, deriv κ s = planarCross (deriv f s) (iteratedDeriv 3 f s) := by
    filter_upwards [ev_fin 3 hf] with s hs
    have h := hasDerivAt_planarCross_local (hd1_of_cd hs (by norm_num))
      (hasDerivAt_iteratedDeriv_local 2 hs (by norm_num))
    rw [planarCross_self, zero_add] at h; exact h.deriv
  have hκ'0 : deriv κ s₀ ≠ 0 := by
    rw [hκ'_eq.self_of_nhds]; exact ((isNonDegenerateInflectionAt_iff f s₀).mp hnd).2.2
  let T : ℝ → E2 := deriv f; let N : ℝ → E2 := fun s ↦ rot90 (deriv f s)
  let denom : ℝ → ℝ := fun s ↦ κ s ^ 4 + deriv κ s ^ 2
  let A : ℝ → ℝ := fun s ↦ κ s * deriv κ s / denom s
  let v : ℝ → E2 := fun s ↦ (denom s)⁻¹ • N s
  let γ : ℝ → E2 := fun s ↦ f s + A s • T s + (κ s ^ 3) • v s
  have hden0 : denom s₀ = deriv κ s₀ ^ 2 := by simp [denom, hκ0]
  have hden0_ne : denom s₀ ≠ 0 := by rw [hden0]; exact pow_ne_zero 2 hκ'0
  have hses_eq : sesParamRational f =ᶠ[𝓝 s₀] γ := by
    filter_upwards [hunit.eventually_nhds, ev_fin 3 hf, hκ'_eq] with s hs hfs hκs
    have hu0 : ‖deriv f s‖ = 1 := (isUnitSpeedAt_iff _ _).mp hs.self_of_nhds
    have horth := inner_deriv_second_eq_zero_local hfs hs
    simp only [sesParamRational_def, hu0, one_pow, horth, mul_zero, zero_mul, zero_sub, one_mul,
      neg_neg, neg_sq, γ, A, v, T, N, denom, κ, ← hκs]
    rw [smul_add, smul_smul, smul_smul, smul_smul, ← add_assoc]
    congr 1 <;> [congr 1; skip] <;> congr 1 <;> [ring; (rw [div_eq_mul_inv]; ring)]
  have hκ'C := deriv_infty hκC; have hdenC : ContDiffAt ℝ ∞ denom s₀ := (hκC.pow 4).add (hκ'C.pow 2)
  have hAC : ContDiffAt ℝ ∞ A s₀ := (hκC.mul hκ'C).div hdenC hden0_ne
  have hNC : ContDiffAt ℝ ∞ N s₀ := by
    rw [show N = fun s ↦ rot90CLM (T s) from funext fun _ ↦ (rot90CLM_apply _).symm]
    exact rot90CLM.contDiff.contDiffAt.comp s₀ h1C
  have hvC : ContDiffAt ℝ ∞ v s₀ := (hdenC.inv hden0_ne).smul hNC
  have hT_ev : ∀ᶠ s in 𝓝 s₀, HasDerivAt T (κ s • N s) s := by
    filter_upwards [hunit.eventually_nhds, ev_fin 2 hf] with s hs hfs
    have hu := (isUnitSpeedAt_iff _ _).mp hs.self_of_nhds
    have h := hasDerivAt_planarUnitTangent_of_norm_deriv_eq_one hfs hu
    rw [planarSignedCurvature_of_norm_deriv_eq_one hu, planarUnitNormal_def,
      planarUnitTangent_of_norm_deriv_eq_one hu,
      show deriv (deriv f) s = iteratedDeriv 2 f s by rw [iteratedDeriv_succ, iteratedDeriv_one]]
      at h
    exact h.congr_of_eventuallyEq (hs.mono fun _ h' ↦
      (planarUnitTangent_of_norm_deriv_eq_one ((isUnitSpeedAt_iff _ _).mp h')).symm)
  have hT'0 : deriv T s₀ = 0 := by rw [hT_ev.self_of_nhds.deriv, hκ0, zero_smul]
  have hN'0 : deriv N s₀ = 0 := by
    have h := rot90CLM.hasFDerivAt.comp_hasDerivAt s₀ hT_ev.self_of_nhds
    rw [show (rot90CLM ∘ T) = N from funext fun _ ↦ rot90CLM_apply _] at h
    rw [h.deriv, hκ0, zero_smul, map_zero]
  have hT''0 : iteratedDeriv 2 T s₀ = deriv κ s₀ • N s₀ := by
    have hd := (diffAt_of_infty hκC).hasDerivAt.fun_smul (diffAt_of_infty hNC).hasDerivAt
    have hTd : deriv T =ᶠ[𝓝 s₀] fun s ↦ κ s • N s := hT_ev.mono fun _ hs ↦ hs.deriv
    rw [hκ0, hN'0, zero_smul, zero_add] at hd
    rw [iteratedDeriv_succ, iteratedDeriv_one, hTd.deriv_eq, hd.deriv]
  have hA0 : A s₀ = 0 := by simp [A, hκ0]
  have hA'0 : deriv A s₀ = 1 := by
    have hd := ((diffAt_of_infty hκC).hasDerivAt.fun_mul
      (diffAt_of_infty hκ'C).hasDerivAt).fun_div (diffAt_of_infty hdenC).hasDerivAt hden0_ne
    rw [show A = fun s ↦ κ s * deriv κ s / denom s from rfl, hd.deriv, hκ0, hden0]
    field_simp [hκ'0]; ring
  obtain ⟨hk3_1, hk3_2, hk3_3⟩ := iteratedDeriv_cube_zero hκC hκ0
  have hAT := iteratedDeriv_smul_3 hAC h1C; have hKV := iteratedDeriv_smul_3 (hκC.pow 3) hvC
  have hadd : ∀ k : ℕ, iteratedDeriv k γ s₀ = iteratedDeriv k f s₀ +
      iteratedDeriv k (fun s ↦ A s • T s) s₀ + iteratedDeriv k (fun s ↦ κ s ^ 3 • v s) s₀ :=
    fun k ↦ by
      have hC0 : ContDiffAt ℝ k (fun s ↦ A s • T s) s₀ := (hAC.smul h1C).of_le (nat_le_infty k)
      have hC1 : ContDiffAt ℝ k (f + fun s ↦ A s • T s) s₀ := (hf.of_le (nat_le_infty k)).add hC0
      have hC2 : ContDiffAt ℝ k (fun s ↦ κ s ^ 3 • v s) s₀ :=
        ((hκC.pow 3).smul hvC).of_le (nat_le_infty k)
      change iteratedDeriv k ((f + fun s ↦ A s • T s) + fun s ↦ κ s ^ 3 • v s) s₀ = _
      rw [iteratedDeriv_add hC1 hC2, iteratedDeriv_add (hf.of_le (nat_le_infty k)) hC0]
  have hγ1 : deriv γ s₀ = (2 : ℝ) • T s₀ := by
    have h := hadd 1; simp only [iteratedDeriv_one] at h
    rw [h, hAT.1, hKV.1, hA0, hA'0, hκ0, hk3_1, hT'0]; simp [T, two_smul]
  have hγ2 : iteratedDeriv 2 γ s₀ = iteratedDeriv 2 A s₀ • T s₀ := by
    rw [hadd 2, show iteratedDeriv 2 f s₀ = 0 by simpa [iteratedDeriv_succ, iteratedDeriv_one, T]
      using hT'0, hAT.2.1, hKV.2.1, hA0, hκ0, hk3_1, hk3_2, hT'0]; simp [T]
  have hγ3 : iteratedDeriv 3 γ s₀ = iteratedDeriv 3 A s₀ • T s₀ + (10 * deriv κ s₀) • N s₀ := by
    rw [hadd 3, show iteratedDeriv 3 f s₀ = deriv κ s₀ • N s₀ by
        simpa [iteratedDeriv_succ, iteratedDeriv_one, T] using hT''0,
      hAT.2.2, hKV.2.2, hA0, hA'0, hκ0, hk3_1, hk3_2, hk3_3, hT'0, hT''0]
    simp only [v, hden0, zero_pow (by norm_num : 3 ≠ 0), zero_smul, smul_zero, add_zero, mul_zero,
      smul_smul]
    rw [show 6 * deriv κ s₀ ^ 3 * (deriv κ s₀ ^ 2)⁻¹ = 6 * deriv κ s₀ by field_simp [hκ'0]]; module
  have hT0_norm : ‖T s₀‖ = 1 := (isUnitSpeedAt_iff _ _).mp hunit.self_of_nhds
  have hcrossTN : planarCross (T s₀) (N s₀) = 1 := by
    have hsq : ‖T s₀‖ ^ 2 = 1 := by rw [hT0_norm, one_pow]
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two] at hsq
    simp only [N, T, planarCross_def, rot90_apply_zero, rot90_apply_one,
      Real.norm_eq_abs, sq_abs] at hsq ⊢; linear_combination hsq
  have hreg_γ : IsRegularAt γ s₀ := (isRegularAt_iff _ _).mpr <| by
    rw [hγ1]; exact smul_ne_zero two_ne_zero fun h ↦ by
      rw [h, norm_zero] at hT0_norm; norm_num at hT0_norm
  have hnd_γ : IsNonDegenerateInflectionAt γ s₀ := (isNonDegenerateInflectionAt_iff _ _).mpr
    ⟨hreg_γ,
      by rw [hγ1, hγ2, planarCross_smul_left, planarCross_smul_right, planarCross_self]; ring,
      by rw [hγ1, hγ3, planarCross_add_right, planarCross_smul_left, planarCross_smul_right,
          planarCross_self, mul_zero, mul_zero, zero_add, planarCross_smul_left,
          planarCross_smul_right, hcrossTN]; intro h0; apply hκ'0; linarith⟩
  refine ⟨((hf.add (hAC.smul h1C)).add ((hκC.pow 3).smul hvC)).congr_of_eventuallyEq hses_eq, ?_,
    (isNonDegenerateInflectionAt_congr hses_eq).mpr hnd_γ⟩
  rwa [isRegularAt_iff, hses_eq.deriv_eq, ← isRegularAt_iff]

end Reparameterization

/-! ### Section 3: Explicit Jet Invariants for Arc-Length Derivatives of $\rho$ -/

section JetInvariants

private noncomputable def jetU (j1 : E2) : ℝ := ‖j1‖ ^ 2
private noncomputable def jetU1 (j1 j2 : E2) : ℝ := 2 * ⟪j1, j2⟫_ℝ
private noncomputable def jetU2 (j1 j2 j3 : E2) : ℝ := 2 * (⟪j2, j2⟫_ℝ + ⟪j1, j3⟫_ℝ)
private noncomputable def jetU3 (j1 j2 j3 j4 : E2) : ℝ := 2 * (3 * ⟪j2, j3⟫_ℝ + ⟪j1, j4⟫_ℝ)
private def jetD (j1 j2 : E2) : ℝ := planarCross j1 j2
private def jetD1 (j1 j3 : E2) : ℝ := planarCross j1 j3
private def jetD2 (j1 j2 j3 j4 : E2) : ℝ := planarCross j2 j3 + planarCross j1 j4
private def jetD3 (j1 j2 j4 j5 : E2) : ℝ := 2 * planarCross j2 j4 + planarCross j1 j5
private noncomputable def jetR1 (j1 j2 j3 : E2) : ℝ :=
  (3 * jetU1 j1 j2 * jetD j1 j2 - 2 * jetU j1 * jetD1 j1 j3) / (2 * jetD j1 j2 ^ 2)
private noncomputable def jetP (j1 j2 j3 j4 : E2) : ℝ :=
  3 * jetU2 j1 j2 j3 * jetD j1 j2 ^ 2 - 5 * jetU1 j1 j2 * jetD j1 j2 * jetD1 j1 j3 -
    2 * jetU j1 * jetD j1 j2 * jetD2 j1 j2 j3 j4 + 4 * jetU j1 * jetD1 j1 j3 ^ 2
private noncomputable def jetP1 (j1 j2 j3 j4 j5 : E2) : ℝ :=
  3 * jetU3 j1 j2 j3 j4 * jetD j1 j2 ^ 2 + jetU2 j1 j2 j3 * jetD j1 j2 * jetD1 j1 j3 -
    jetU1 j1 j2 * jetD1 j1 j3 ^ 2 - 7 * jetU1 j1 j2 * jetD j1 j2 * jetD2 j1 j2 j3 j4 +
    6 * jetU j1 * jetD1 j1 j3 * jetD2 j1 j2 j3 j4 - 2 * jetU j1 * jetD j1 j2 * jetD3 j1 j2 j4 j5
private lemma hd_g {g : ℝ → E2} (hg : ContDiff ℝ ∞ g) (k : ℕ) (t : ℝ) :
    HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k + 1) g t) t :=
  hasDerivAt_iteratedDeriv_local k hg.contDiffAt (by simp)
private lemma hd_g1 {g : ℝ → E2} (hg : ContDiff ℝ ∞ g) (t : ℝ) :
    HasDerivAt (deriv g) (iteratedDeriv 2 g t) t := by simpa [iteratedDeriv_one] using hd_g hg 1 t
private lemma hasDerivAt_jet_all {g : ℝ → E2} (hg : ContDiff ℝ ∞ g) (t : ℝ) :
    HasDerivAt (fun s ↦ jetU (deriv g s)) (jetU1 (deriv g t) (iteratedDeriv 2 g t)) t ∧
    HasDerivAt (fun s ↦ jetU1 (deriv g s) (iteratedDeriv 2 g s))
      (jetU2 (deriv g t) (iteratedDeriv 2 g t) (iteratedDeriv 3 g t)) t ∧
    HasDerivAt (fun s ↦ jetU2 (deriv g s) (iteratedDeriv 2 g s) (iteratedDeriv 3 g s))
      (jetU3 (deriv g t) (iteratedDeriv 2 g t) (iteratedDeriv 3 g t) (iteratedDeriv 4 g t)) t ∧
    HasDerivAt (fun s ↦ jetD (deriv g s) (iteratedDeriv 2 g s))
      (jetD1 (deriv g t) (iteratedDeriv 3 g t)) t ∧
    HasDerivAt (fun s ↦ jetD1 (deriv g s) (iteratedDeriv 3 g s))
      (jetD2 (deriv g t) (iteratedDeriv 2 g t) (iteratedDeriv 3 g t) (iteratedDeriv 4 g t)) t ∧
    HasDerivAt (fun s ↦ jetD2 (deriv g s) (iteratedDeriv 2 g s) (iteratedDeriv 3 g s)
      (iteratedDeriv 4 g s))
      (jetD3 (deriv g t) (iteratedDeriv 2 g t) (iteratedDeriv 4 g t) (iteratedDeriv 5 g t)) t := by
  refine ⟨?_, ?_, ?_, ?_, hasDerivAt_planarCross_local (hd_g1 hg t) (hd_g hg 3 t), ?_⟩
  · rw [show (fun s ↦ jetU (deriv g s)) = fun s ↦ ⟪deriv g s, deriv g s⟫_ℝ from
      funext fun _ ↦ (real_inner_self_eq_norm_sq _).symm]
    convert (hd_g1 hg t).inner ℝ (hd_g1 hg t) using 1
    simp only [jetU1, real_inner_comm (iteratedDeriv 2 g t) (deriv g t)]; ring
  · dsimp only [jetU1, jetU2]
    convert ((hd_g1 hg t).inner ℝ (hd_g hg 2 t)).const_mul 2 using 1; ring
  · dsimp only [jetU2, jetU3]
    convert (((hd_g hg 2 t).inner ℝ (hd_g hg 2 t)).fun_add
      ((hd_g1 hg t).inner ℝ (hd_g hg 3 t))).const_mul 2 using 1
    rw [real_inner_comm (iteratedDeriv 3 g t) (iteratedDeriv 2 g t)]; ring
  · have h := hasDerivAt_planarCross_local (hd_g1 hg t) (hd_g hg 2 t)
    rwa [planarCross_self, zero_add] at h
  · dsimp only [jetD2, jetD3]
    convert (hasDerivAt_planarCross_local (hd_g hg 2 t) (hd_g hg 3 t)).fun_add
      (hasDerivAt_planarCross_local (hd_g1 hg t) (hd_g hg 4 t)) using 1
    simp only [planarCross_self]; ring
/-- Exact jet expressions for the 0th, 1st, 2nd, and 3rd arc-length derivatives of `ρ` along a
local unit-speed reparameterization `f_arc` (`g =ᶠ[𝓝 t₀] f_arc ∘ L`). -/
private lemma arcLength_rho_derivs_eq {g f_arc : ℝ → E2} {L : ℝ → ℝ} {t₀ : ℝ}
    (hg : ContDiff ℝ ∞ g) (hreg : ∀ t, deriv g t ≠ 0)
    (hg_eq : g =ᶠ[𝓝 t₀] f_arc ∘ L) (hLC : ContDiff ℝ ∞ L)
    (hL' : ∀ t, HasDerivAt L ‖deriv g t‖ t) (hfC : ContDiffAt ℝ ∞ f_arc (L t₀))
    (hκ : planarSignedCurvature g t₀ ≠ 0) :
    let j1 := deriv g t₀; let j2 := iteratedDeriv 2 g t₀; let j3 := iteratedDeriv 3 g t₀
    let j4 := iteratedDeriv 4 g t₀; let j5 := iteratedDeriv 5 g t₀
    let u := jetU j1; let u1 := jetU1 j1 j2; let D := jetD j1 j2; let D1 := jetD1 j1 j3
    let P := jetP j1 j2 j3 j4; let P1 := jetP1 j1 j2 j3 j4 j5
    radiusOfCurvature f_arc (L t₀) = ‖j1‖ ^ 3 / D ∧
    deriv (radiusOfCurvature f_arc) (L t₀) = jetR1 j1 j2 j3 ∧
    deriv (deriv (radiusOfCurvature f_arc)) (L t₀) = P / (2 * ‖j1‖ * D ^ 3) ∧
    iteratedDeriv 3 (radiusOfCurvature f_arc) (L t₀) =
      (2 * u * D * P1 - u1 * D * P - 6 * u * D1 * P) / (4 * u ^ 2 * D ^ 4) := by
  have hD0 : jetD (deriv g t₀) (iteratedDeriv 2 g t₀) ≠ 0 := fun h0 ↦ hκ (by
    rw [planarSignedCurvature_def, show deriv (deriv g) t₀ = iteratedDeriv 2 g t₀ by
      rw [iteratedDeriv_succ, iteratedDeriv_one]]
    change jetD (deriv g t₀) (iteratedDeriv 2 g t₀) / ‖deriv g t₀‖ ^ 3 = 0; rw [h0, zero_div])
  have hD_ev := (hasDerivAt_jet_all hg t₀).2.2.2.1.continuousAt.eventually_ne hD0
  have hρ_ev : (fun t ↦ radiusOfCurvature f_arc (L t)) =ᶠ[𝓝 t₀]
      fun t ↦ ‖deriv g t‖ ^ 3 / jetD (deriv g t) (iteratedDeriv 2 g t) := by
    filter_upwards [hg_eq.eventuallyEq_nhds,
      hLC.continuous.continuousAt.eventually (ev_fin 2 hfC)] with t ht hft
    have hK := planarSignedCurvature_congr_comp ht (hL' t) (norm_pos_iff.mpr (hreg t))
      (hLC.contDiffAt.of_le (nat_le_infty 2)) hft
    rw [radiusOfCurvature_def, ← hK, planarSignedCurvature_def, inv_div,
      show deriv (deriv g) t = iteratedDeriv 2 g t by rw [iteratedDeriv_succ, iteratedDeriv_one]]
    rfl
  have hρC : ContDiffAt ℝ ∞ (radiusOfCurvature f_arc) (L t₀) := by
    have hK0 : planarSignedCurvature f_arc (L t₀) ≠ 0 := fun hc ↦ by
      have h0 : radiusOfCurvature f_arc (L t₀) = _ := hρ_ev.self_of_nhds
      rw [radiusOfCurvature_def, hc, inv_zero] at h0
      exact div_ne_zero (pow_ne_zero 3 (norm_ne_zero_iff.mpr (hreg t₀))) hD0 h0.symm
    have hreg_arc : IsRegularAt f_arc (L t₀) := (isRegularAt_iff _ _).mpr fun h0 ↦ by
      have h1 := deriv_comp_chain1 (diffAt_of_infty hfC) (diffAt_of_infty hLC.contDiffAt)
      rw [← hg_eq.deriv_eq, h0, smul_zero] at h1; exact hreg t₀ h1
    exact contDiffAt_infty.mpr fun n ↦
      contDiffAt_radiusOfCurvature (n := n) (hfC.of_le (nat_le_infty (n + 2))) hreg_arc hK0
  have hnorm_d : ∀ t, HasDerivAt (fun s ↦ ‖deriv g s‖)
      (jetU1 (deriv g t) (iteratedDeriv 2 g t) / (2 * ‖deriv g t‖)) t := fun t ↦ by
    rw [show (fun s ↦ ‖deriv g s‖) = fun s ↦ Real.sqrt (jetU (deriv g s)) from
      funext fun _ ↦ (Real.sqrt_sq (norm_nonneg _)).symm]
    convert (hasDerivAt_jet_all hg t).1.sqrt (pow_pos (norm_pos_iff.mpr (hreg t)) 2).ne' using 1
    rw [show Real.sqrt (jetU (deriv g t)) = ‖deriv g t‖ from Real.sqrt_sq (norm_nonneg _)]
  have hρ1_ev : (fun t ↦ deriv (radiusOfCurvature f_arc) (L t)) =ᶠ[𝓝 t₀]
      fun t ↦ jetR1 (deriv g t) (iteratedDeriv 2 g t) (iteratedDeriv 3 g t) := by
    filter_upwards [hρ_ev.eventuallyEq_nhds, hD_ev,
      hLC.continuous.continuousAt.eventually (ev_fin 1 hρC)] with t ht hDt hρt
    have heq := ((hρt.differentiableAt one_ne_zero).hasDerivAt.comp t (hL' t)).unique
      ((((hnorm_d t).fun_pow 3).fun_div (hasDerivAt_jet_all hg t).2.2.2.1
        hDt).congr_of_eventuallyEq ht)
    have hne : ‖deriv g t‖ ≠ 0 := norm_ne_zero_iff.mpr (hreg t)
    apply mul_right_cancel₀ hne; rw [heq]; simp only [jetR1, jetU]; field_simp [hne, hDt]; ring
  have hρ2_ev : (fun t ↦ deriv (deriv (radiusOfCurvature f_arc)) (L t)) =ᶠ[𝓝 t₀] fun t ↦
      jetP (deriv g t) (iteratedDeriv 2 g t) (iteratedDeriv 3 g t) (iteratedDeriv 4 g t) /
        (2 * ‖deriv g t‖ * jetD (deriv g t) (iteratedDeriv 2 g t) ^ 3) := by
    filter_upwards [hρ1_ev.eventuallyEq_nhds, hD_ev,
      hLC.continuous.continuousAt.eventually (ev_fin 2 hρC)] with t ht hDt hρt
    obtain ⟨hu, hu1, _, hD, hD1, _⟩ := hasDerivAt_jet_all hg t
    have hRHS_d := (((hu1.const_mul 3).fun_mul hD).fun_sub
      ((hu.const_mul 2).fun_mul hD1)).fun_div ((hD.fun_pow 2).const_mul 2)
        (mul_ne_zero two_ne_zero (pow_ne_zero 2 hDt))
    have heq := (((hρt.derivWithin le_rfl).differentiableAt one_ne_zero).hasDerivAt.comp t
      (hL' t)).unique (hRHS_d.congr_of_eventuallyEq ht)
    have hne : ‖deriv g t‖ ≠ 0 := norm_ne_zero_iff.mpr (hreg t)
    apply mul_right_cancel₀ hne; rw [heq]; simp only [jetP]; field_simp [hne, hDt]; ring
  refine ⟨hρ_ev.self_of_nhds, hρ1_ev.self_of_nhds, hρ2_ev.self_of_nhds, ?_⟩
  obtain ⟨hu, hu1, hu2, hD, hD1, hD2⟩ := hasDerivAt_jet_all hg t₀
  have hPd : HasDerivAt (fun s ↦ jetP (deriv g s) (iteratedDeriv 2 g s) (iteratedDeriv 3 g s)
      (iteratedDeriv 4 g s)) (jetP1 (deriv g t₀) (iteratedDeriv 2 g t₀) (iteratedDeriv 3 g t₀)
        (iteratedDeriv 4 g t₀) (iteratedDeriv 5 g t₀)) t₀ := by
    dsimp only [jetP, jetP1]
    convert ((((hu2.const_mul 3).fun_mul (hD.fun_pow 2)).fun_sub
      (((hu1.const_mul 5).fun_mul hD).fun_mul hD1)).fun_sub
      (((hu.const_mul 2).fun_mul hD).fun_mul hD2)).fun_add
      ((hu.const_mul 4).fun_mul (hD1.fun_pow 2)) using 1; ring
  have hne : ‖deriv g t₀‖ ≠ 0 := norm_ne_zero_iff.mpr (hreg t₀)
  have hRHS_d := hPd.fun_div (((hnorm_d t₀).const_mul 2).fun_mul (hD.fun_pow 3))
    (mul_ne_zero (mul_ne_zero two_ne_zero hne) (pow_ne_zero 3 hD0))
  have hd2 : HasDerivAt (deriv (deriv (radiusOfCurvature f_arc)))
      (iteratedDeriv 3 (radiusOfCurvature f_arc) (L t₀)) (L t₀) := by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using
      hasDerivAt_iteratedDeriv_local 2 hρC (by simp)
  have heq := (hd2.comp t₀ (hL' t₀)).unique (hRHS_d.congr_of_eventuallyEq hρ2_ev)
  apply mul_right_cancel₀ hne; rw [heq]; simp only [jetU]; field_simp [hne, hD0]; ring

end JetInvariants

/-! ### Section 4: 12-Parameter Trigonometric Perturbation and Sard Nullity -/

section Perturbation

private noncomputable def smoothClosedCurveOfPeriodic (h : ℝ → E2) (hC : ContDiff ℝ ∞ h)
    (hp : Function.Periodic h (2 * Real.pi)) : SmoothClosedCurve :=
  ⟨hp.lift, fun x ↦ by
    have hloc : (hp.lift ∘ (extChartAt 𝓘(ℝ) x).symm) =ᶠ[𝓝 (extChartAt 𝓘(ℝ) x x)] h :=
      Filter.eventually_of_mem (extChartAt_target_mem_nhds (I := 𝓘(ℝ)) x) fun z hz ↦ by
        simp only [Function.comp_apply, AddCircle.extChartAt_symm_apply (p := 2 * Real.pi) x hz,
          Function.Periodic.lift_coe]
    rw [contMDiffAt_iff]
    refine ⟨((hC.continuous.continuousAt.congr hloc.symm).comp (continuousAt_extChartAt x)).congr
        (Filter.eventually_of_mem (extChartAt_source_mem_nhds (I := 𝓘(ℝ)) x) fun y hy ↦ by
          simp only [Function.comp_apply, (extChartAt 𝓘(ℝ) x).left_inv hy]),
      by simpa [writtenInExtChartAt, Function.comp] using
        (hC.contDiffAt.congr_of_eventuallyEq hloc).contDiffWithinAt⟩⟩
private noncomputable def trigScalar (k : Fin 6) (t : ℝ) : ℝ :=
  match k with
  | 0 => Real.cos t | 1 => Real.sin t | 2 => Real.cos (2 * t)
  | 3 => Real.sin (2 * t) | 4 => Real.cos (3 * t) | 5 => Real.sin (3 * t)
private lemma trigScalar_contDiff (k : Fin 6) : ContDiff ℝ ∞ (trigScalar k) := by
  fin_cases k
  · exact Real.contDiff_cos
  · exact Real.contDiff_sin
  · exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  · exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  · exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  · exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
private lemma trigScalar_periodic (k : Fin 6) : Function.Periodic (trigScalar k) (2 * Real.pi) := by
  intro t; fin_cases k <;> dsimp only [trigScalar]
  · exact Real.cos_add_two_pi t
  · exact Real.sin_add_two_pi t
  · convert Real.cos_add_nat_mul_two_pi (2 * t) 2 using 2; ring
  · convert Real.sin_add_nat_mul_two_pi (2 * t) 2 using 2; ring
  · convert Real.cos_add_nat_mul_two_pi (3 * t) 3 using 2; ring
  · convert Real.sin_add_nat_mul_two_pi (3 * t) 3 using 2; ring
private noncomputable def trigBasis (c : Fin 2) (k : Fin 6) : SmoothClosedCurve :=
  smoothClosedCurveOfPeriodic (fun t ↦ trigScalar k t • EuclideanSpace.basisFun (Fin 2) ℝ c)
    ((trigScalar_contDiff k).smul contDiff_const) (fun t ↦ by simp [trigScalar_periodic k t])
private noncomputable def trigEval (w : Fin 2 → Fin 6 → ℝ) (t : ℝ) : E2 :=
  WithLp.toLp 2 ![∑ k : Fin 6, w 0 k * trigScalar k t, ∑ k : Fin 6, w 1 k * trigScalar k t]
private noncomputable def perturbCurve (f : SmoothClosedCurve) (w : Fin 2 → Fin 6 → ℝ) :
    SmoothClosedCurve := f + ∑ c : Fin 2, ∑ k : Fin 6, w c k • trigBasis c k
private lemma closedCurveLift_perturbCurve (f : SmoothClosedCurve) (w : Fin 2 → Fin 6 → ℝ) :
    closedCurveLift (perturbCurve f w) = fun t ↦ closedCurveLift f t + trigEval w t := by
  have hsum : ∀ {ι : Type} (s : Finset ι) (g : ι → SmoothClosedCurve)
      (x : AddCircle (2 * Real.pi)), (∑ i ∈ s, g i) x = ∑ i ∈ s, g i x := fun s g x ↦ by
    classical
    refine Finset.induction_on s (by simp) fun a s ha ih ↦ ?_
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ContMDiffMap.coe_add, Pi.add_apply, ih]
  ext t c
  rw [closedCurveLift_apply, perturbCurve, ContMDiffMap.coe_add, Pi.add_apply, PiLp.add_apply,
    closedCurveLift_apply]
  congr 1; rw [hsum]; simp_rw [hsum, ContMDiffMap.coe_smul, Pi.smul_apply]
  change (EuclideanSpace.proj c)
    (∑ c' : Fin 2, ∑ k : Fin 6, w c' k • trigBasis c' k (t : AddCircle (2 * Real.pi))) = _
  rw [map_sum]; simp_rw [map_sum]
  have htb : ∀ c' k, trigBasis c' k (t : AddCircle (2 * Real.pi)) =
      trigScalar k t • EuclideanSpace.basisFun (Fin 2) ℝ c' := fun c' k ↦
    Function.Periodic.lift_coe (c := 2 * Real.pi)
      (f := fun s ↦ trigScalar k s • EuclideanSpace.basisFun (Fin 2) ℝ c')
      (fun s ↦ by simp [trigScalar_periodic k s]) t
  fin_cases c <;> simp [htb, trigEval, EuclideanSpace.basisFun_apply]
private lemma continuous_perturbCurve (f : SmoothClosedCurve) :
    @Continuous (Fin 2 → Fin 6 → ℝ) SmoothClosedCurve _
      ContMDiffMap.manifoldStrongWhitneyTopology (perturbCurve f) := by
  rw [ContMDiffMap.manifoldStrongWhitneyTopology_eq_manifoldWeakWhitneyTopology]
  let : TopologicalSpace SmoothClosedCurve := ContMDiffMap.manifoldWeakWhitneyTopology
  let : IsTopologicalAddGroup SmoothClosedCurve :=
    ContMDiffMap.isTopologicalAddGroup_manifoldWeakWhitney
  let : ContinuousSMul ℝ SmoothClosedCurve :=
    (ContMDiffMap.withSeminorms_manifoldWeakWhitney
      (I := 𝓘(ℝ)) (M := AddCircle (2 * Real.pi)) (F := E2) (n := ∞)).continuousSMul
  have hcsum : ∀ {ι : Type} (s : Finset ι) (g : ι → (Fin 2 → Fin 6 → ℝ) → SmoothClosedCurve),
      (∀ i ∈ s, Continuous (g i)) → Continuous (fun w ↦ ∑ i ∈ s, g i w) := fun s g ↦ by
    classical
    refine Finset.induction_on s (fun _ ↦ by simpa using continuous_const) fun a s ha ih hg ↦ ?_
    rw [show (fun w ↦ ∑ i ∈ insert a s, g i w) = fun w ↦ g a w + ∑ i ∈ s, g i w from
      funext fun _ ↦ Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
  refine continuous_const.add (hcsum Finset.univ _ fun c _ ↦ hcsum Finset.univ _ fun k _ ↦ ?_)
  have hc : Continuous (fun w : Fin 2 → Fin 6 → ℝ ↦ w c) := continuous_apply c
  exact ((continuous_apply k).comp hc).smul continuous_const
private lemma perturbCurve_zero (f : SmoothClosedCurve) : perturbCurve f 0 = f := by
  simp [perturbCurve]
private noncomputable def invJetScalar (t y0 y1 y2 y3 y4 y5 : ℝ) (j : Fin 6) : ℝ :=
  match j with
  | 0 => (36 * y0 + 13 * y2 + y4) / 24 * Real.cos t - (36 * y1 + 13 * y3 + y5) / 24 * Real.sin t
  | 1 => (36 * y0 + 13 * y2 + y4) / 24 * Real.sin t + (36 * y1 + 13 * y3 + y5) / 24 * Real.cos t
  | 2 => (-9 * y0 - 10 * y2 - y4) / 15 * Real.cos (2 * t) -
      (-9 * y1 - 10 * y3 - y5) / 30 * Real.sin (2 * t)
  | 3 => (-9 * y0 - 10 * y2 - y4) / 15 * Real.sin (2 * t) +
      (-9 * y1 - 10 * y3 - y5) / 30 * Real.cos (2 * t)
  | 4 => (4 * y0 + 5 * y2 + y4) / 40 * Real.cos (3 * t) -
      (4 * y1 + 5 * y3 + y5) / 120 * Real.sin (3 * t)
  | 5 => (4 * y0 + 5 * y2 + y4) / 40 * Real.sin (3 * t) +
      (4 * y1 + 5 * y3 + y5) / 120 * Real.cos (3 * t)
private lemma deriv_mul_cos_sin (b a : ℝ) :
    deriv (fun s ↦ b * Real.cos (a * s)) = (fun s ↦ -(b * a) * Real.sin (a * s)) ∧
    deriv (fun s ↦ b * Real.sin (a * s)) = (fun s ↦ (b * a) * Real.cos (a * s)) := by
  have hm : ∀ s, HasDerivAt (fun u ↦ a * u) a s := fun s ↦ by
    simpa using (hasDerivAt_id s).const_mul a
  exact ⟨funext fun s ↦ by simpa [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using
      (((Real.hasDerivAt_cos (a * s)).comp s (hm s)).const_mul b).deriv,
    funext fun s ↦ by simpa [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using
      (((Real.hasDerivAt_sin (a * s)).comp s (hm s)).const_mul b).deriv⟩
private lemma invJetScalar_self (c : Fin 6 → ℝ) (t : ℝ) :
    let F : ℝ → ℝ := fun s ↦ ∑ k : Fin 6, c k * trigScalar k s
    invJetScalar t (F t) (iteratedDeriv 1 F t) (iteratedDeriv 2 F t)
      (iteratedDeriv 3 F t) (iteratedDeriv 4 F t) (iteratedDeriv 5 F t) = c := by
  intro F
  have htrig : ∀ n : ℕ, iteratedDeriv n F t =
      iteratedDeriv n (fun s ↦ c 0 * Real.cos (1 * s)) t +
      iteratedDeriv n (fun s ↦ c 1 * Real.sin (1 * s)) t +
      iteratedDeriv n (fun s ↦ c 2 * Real.cos (2 * s)) t +
      iteratedDeriv n (fun s ↦ c 3 * Real.sin (2 * s)) t +
      iteratedDeriv n (fun s ↦ c 4 * Real.cos (3 * s)) t +
      iteratedDeriv n (fun s ↦ c 5 * Real.sin (3 * s)) t := fun n ↦ by
    rw [show F = ∑ k : Fin 6, fun s ↦ c k * trigScalar k s from by ext s; simp [F],
      iteratedDeriv_sum fun k _ ↦
        (contDiff_const.mul (trigScalar_contDiff k)).contDiffAt.of_le (nat_le_infty n),
      Fin.sum_univ_six]; simp only [trigScalar, one_mul]
  rw [show F t = iteratedDeriv 0 F t from (congrFun iteratedDeriv_zero t).symm]
  ext i; fin_cases i
  all_goals
    simp only [invJetScalar, htrig, iteratedDeriv_succ, iteratedDeriv_zero,
      (deriv_mul_cos_sin _ _).1, (deriv_mul_cos_sin _ _).2]
    simp only [one_mul]; norm_num
  · linear_combination c 0 * Real.sin_sq_add_cos_sq t
  · linear_combination c 1 * Real.sin_sq_add_cos_sq t
  · linear_combination c 2 * Real.sin_sq_add_cos_sq (2 * t)
  · linear_combination c 3 * Real.sin_sq_add_cos_sq (2 * t)
  · linear_combination c 4 * Real.sin_sq_add_cos_sq (3 * t)
  · linear_combination c 5 * Real.sin_sq_add_cos_sq (3 * t)
private noncomputable def solveParam (g : ℝ → E2) (t : ℝ) (j0 j1 j2 j3 j4 j5 : E2) :
    Fin 2 → Fin 6 → ℝ := fun c k ↦
  invJetScalar t ((j0 - g t) c) ((j1 - deriv g t) c) ((j2 - iteratedDeriv 2 g t) c)
    ((j3 - iteratedDeriv 3 g t) c) ((j4 - iteratedDeriv 4 g t) c) ((j5 - iteratedDeriv 5 g t) c) k
private lemma solveParam_self (f : SmoothClosedCurve) (w : Fin 2 → Fin 6 → ℝ) (t : ℝ) :
    let gw := closedCurveLift (perturbCurve f w)
    solveParam (closedCurveLift f) t (gw t) (deriv gw t) (iteratedDeriv 2 gw t)
      (iteratedDeriv 3 gw t) (iteratedDeriv 4 gw t) (iteratedDeriv 5 gw t) = w := by
  intro gw; have hfC := closedCurveLift_contDiff f
  have hwC : ContDiff ℝ ∞ (trigEval w) := by
    rw [show trigEval w = fun t ↦ (∑ k : Fin 6, w 0 k * trigScalar k t) •
        EuclideanSpace.basisFun (Fin 2) ℝ 0 + (∑ k : Fin 6, w 1 k * trigScalar k t) •
        EuclideanSpace.basisFun (Fin 2) ℝ 1 from by
      ext t c; fin_cases c <;> simp [trigEval, EuclideanSpace.basisFun_apply]]
    exact ((ContDiff.sum fun k _ ↦ contDiff_const.mul (trigScalar_contDiff k)).smul
      contDiff_const).add ((ContDiff.sum fun k _ ↦ contDiff_const.mul (trigScalar_contDiff k)).smul
        contDiff_const)
  have hsub : ∀ n : ℕ, iteratedDeriv n gw t - iteratedDeriv n (closedCurveLift f) t =
      iteratedDeriv n (trigEval w) t := fun n ↦ by
    change iteratedDeriv n (closedCurveLift (perturbCurve f w)) t -
      iteratedDeriv n (closedCurveLift f) t = _
    rw [closedCurveLift_perturbCurve,
      show (fun s ↦ closedCurveLift f s + trigEval w s) = closedCurveLift f + trigEval w from rfl,
      iteratedDeriv_add (hfC.contDiffAt.of_le (nat_le_infty n))
        (hwC.contDiffAt.of_le (nat_le_infty n))]; abel
  have h0 : gw t - closedCurveLift f t = trigEval w t := by simpa [iteratedDeriv_zero] using hsub 0
  have h1 : deriv gw t - deriv (closedCurveLift f) t = iteratedDeriv 1 (trigEval w) t := by
    simpa [iteratedDeriv_one] using hsub 1
  ext c k; simp only [solveParam, h0, h1, hsub 2, hsub 3, hsub 4, hsub 5]
  have hc : ∀ n, (iteratedDeriv n (trigEval w) t) c =
      iteratedDeriv n (fun s ↦ ∑ m : Fin 6, w c m * trigScalar m s) t := fun n ↦ by
    rw [show (fun s ↦ ∑ m : Fin 6, w c m * trigScalar m s) = fun s ↦ trigEval w s c by
      ext s; fin_cases c <;> rfl]
    exact ((EuclideanSpace.proj c).iteratedDeriv_comp_left
      (hwC.contDiffAt.of_le (nat_le_infty n)) le_rfl).symm
  have h0c : trigEval w t c = ∑ m : Fin 6, w c m * trigScalar m t := by fin_cases c <;> rfl
  simp only [hc, h0c]; exact congrFun (invJetScalar_self (w c) t) k
private lemma diffOn_solveParam {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E2} (hg : ContDiff ℝ ∞ g) {s : Set E} {tf : E → ℝ} {j0 j1 j2 j3 j4 j5 : E → E2}
    (ht : DifferentiableOn ℝ tf s) (h0 : DifferentiableOn ℝ j0 s) (h1 : DifferentiableOn ℝ j1 s)
    (h2 : DifferentiableOn ℝ j2 s) (h3 : DifferentiableOn ℝ j3 s) (h4 : DifferentiableOn ℝ j4 s)
    (h5 : DifferentiableOn ℝ j5 s) :
    DifferentiableOn ℝ
      (fun x ↦ solveParam g (tf x) (j0 x) (j1 x) (j2 x) (j3 x) (j4 x) (j5 x)) s := by
  have hg_d : ∀ k : ℕ, Differentiable ℝ (iteratedDeriv k g) := fun k _ ↦
    diffAt_of_infty (contDiffAt_iteratedDeriv_local k (m := ∞) hg.contDiffAt (by simp))
  have hsub : ∀ {k : ℕ} {jf : E → E2}, DifferentiableOn ℝ jf s → ∀ c : Fin 2,
      DifferentiableOn ℝ (fun x ↦ (jf x - iteratedDeriv k g (tf x)) c) s := fun {k} {_} hj c ↦ by
    simpa [Function.comp_def] using (EuclideanSpace.proj c).differentiable.comp_differentiableOn
      (hj.sub ((hg_d k).comp_differentiableOn ht))
  rw [differentiableOn_pi]; intro c; rw [differentiableOn_pi]; intro k
  have hb0 : DifferentiableOn ℝ (fun x ↦ (j0 x - g (tf x)) c) s := by
    simpa [iteratedDeriv_zero] using hsub (k := 0) h0 c
  have hb1 : DifferentiableOn ℝ (fun x ↦ (j1 x - deriv g (tf x)) c) s := by
    simpa [iteratedDeriv_one] using hsub (k := 1) h1 c
  have hb2 := hsub (k := 2) h2 c; have hb3 := hsub (k := 3) h3 c
  have hb4 := hsub (k := 4) h4 c; have hb5 := hsub (k := 5) h5 c
  fin_cases k <;> simp only [solveParam, invJetScalar] <;> fun_prop
private noncomputable def reconstructVec (j1 : E2) (a c : ℝ) : E2 :=
  a • j1 + (c / ‖j1‖ ^ 2) • rot90 j1
private lemma reconstructVec_self {j1 v : E2} (hj : j1 ≠ 0) :
    reconstructVec j1 (⟪j1, v⟫_ℝ / ‖j1‖ ^ 2) (planarCross j1 v) = v := by
  have hnorm : ‖j1‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hj)
  have hsq : j1 0 ^ 2 + j1 1 ^ 2 = ‖j1‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]; simp [Fin.sum_univ_two]
  ext i; fin_cases i
  · simp only [Fin.zero_eta, reconstructVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      rot90_apply_zero, EuclideanSpace.inner_eq_star_dotProduct, planarCross_def, star_trivial,
      dotProduct, Fin.sum_univ_two]; field_simp [hnorm]; rw [← hsq]; ring
  · simp only [Fin.mk_one, reconstructVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      rot90_apply_one, EuclideanSpace.inner_eq_star_dotProduct, planarCross_def, star_trivial,
      dotProduct, Fin.sum_univ_two]; field_simp [hnorm]; rw [← hsq]; ring
private abbrev Param11 := Fin 11 → ℝ
private abbrev Param12 := Fin 2 → Fin 6 → ℝ
private def vec2Of (x y : ℝ) : E2 := WithLp.toLp 2 ![x, y]
private lemma vec2Of_eta (v : E2) : vec2Of (v 0) (v 1) = v := by ext i; fin_cases i <;> rfl
private abbrev p11J1 (x : Param11) : E2 := vec2Of (x 3) (x 4)
private abbrev p11J2 (x : Param11) : E2 := vec2Of (x 5) (x 6)
private abbrev p11J3 (x : Param11) : E2 := vec2Of (x 7) (x 8)
private noncomputable abbrev p11U (x : Param11) : ℝ := jetU (p11J1 x)
private noncomputable abbrev p11U1 (x : Param11) : ℝ := jetU1 (p11J1 x) (p11J2 x)
private abbrev p11D (x : Param11) : ℝ := jetD (p11J1 x) (p11J2 x)
private abbrev p11D1 (x : Param11) : ℝ := jetD1 (p11J1 x) (p11J3 x)
private def mkP11 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : ℝ) : Param11 := fun i ↦
  match i with
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5
  | 6 => a6 | 7 => a7 | 8 => a8 | 9 => a9 | 10 => a10
private def U11 : Set Param11 := {x | p11J1 x ≠ 0 ∧ p11D x ≠ 0}
private lemma p11_twoUD_ne {x : Param11} (hx : x ∈ U11) : 2 * p11U x * p11D x ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx.1))) hx.2
private lemma diffOn_coord (i : Fin 11) (s : Set Param11) :
    DifferentiableOn ℝ (fun x : Param11 ↦ x i) s :=
  (differentiable_apply (𝕜 := ℝ) i).differentiableOn
private lemma diffOn_vec2 (i j : Fin 11) (s : Set Param11) :
    DifferentiableOn ℝ (fun x : Param11 ↦ vec2Of (x i) (x j)) s := by
  rw [show (fun x : Param11 ↦ vec2Of (x i) (x j)) = fun x ↦
      x i • EuclideanSpace.basisFun (Fin 2) ℝ 0 + x j • EuclideanSpace.basisFun (Fin 2) ℝ 1 from by
    ext x c; fin_cases c <;> simp [vec2Of, EuclideanSpace.basisFun_apply]]
  exact ((diffOn_coord i s).smul (differentiableOn_const _)).add
    ((diffOn_coord j s).smul (differentiableOn_const _))
private lemma diffOn_div {a b : Param11 → ℝ} {s : Set Param11}
    (ha : DifferentiableOn ℝ a s) (hb : DifferentiableOn ℝ b s) (hb0 : ∀ p ∈ s, b p ≠ 0) :
    DifferentiableOn ℝ (fun p ↦ a p / b p) s := by
  rw [show (fun p ↦ a p / b p) = a * b⁻¹ from funext fun _ ↦ div_eq_mul_inv _ _]
  exact ha.mul (hb.inv hb0)
private lemma diffOn_reconstructVec {j1 : Param11 → E2} {a c : Param11 → ℝ} {s : Set Param11}
    (hj : DifferentiableOn ℝ j1 s) (ha : DifferentiableOn ℝ a s) (hc : DifferentiableOn ℝ c s)
    (h0 : ∀ p ∈ s, j1 p ≠ 0) :
    DifferentiableOn ℝ (fun p ↦ reconstructVec (j1 p) (a p) (c p)) s := by
  have hu : DifferentiableOn ℝ (fun p ↦ ‖j1 p‖ ^ 2) s := by
    rw [show (fun p ↦ ‖j1 p‖ ^ 2) = fun p ↦ ⟪j1 p, j1 p⟫_ℝ from
      funext fun _ ↦ (real_inner_self_eq_norm_sq _).symm]
    exact hj.inner ℝ hj
  have hrot : DifferentiableOn ℝ (fun p ↦ rot90 (j1 p)) s := by
    rw [show (fun p ↦ rot90 (j1 p)) = fun p ↦ rot90CLM (j1 p) from
      funext fun _ ↦ (rot90CLM_apply _).symm]
    exact rot90CLM.differentiable.comp_differentiableOn hj
  exact (ha.smul hj).add
    ((diffOn_div hc hu fun p hp ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (h0 p hp))).smul hrot)
private lemma diffOn_planarCross {u v : Param11 → E2} {s : Set Param11}
    (hu : DifferentiableOn ℝ u s) (hv : DifferentiableOn ℝ v s) :
    DifferentiableOn ℝ (fun p ↦ planarCross (u p) (v p)) s := by
  have hp : ∀ {w : Param11 → E2} (c : Fin 2), DifferentiableOn ℝ w s →
      DifferentiableOn ℝ (fun p ↦ w p c) s := fun c hw ↦ by
    simpa [Function.comp_def] using (EuclideanSpace.proj c).differentiable.comp_differentiableOn hw
  rw [show (fun p ↦ planarCross (u p) (v p)) =
      fun p ↦ u p 0 * v p 1 - u p 1 * v p 0 from funext fun _ ↦ planarCross_def _ _]
  exact ((hp 0 hu).mul (hp 1 hv)).sub ((hp 1 hu).mul (hp 0 hv))
private lemma null_of_param11 {S : Set Param12} {U : Set Param11} {Ψ : Param11 → Param12}
    (hdiff : DifferentiableOn ℝ Ψ U) (hsub : S ⊆ Ψ '' U) : volume S = 0 :=
  measure_mono_null hsub (hdiff.addHaar_image_eq_zero_of_finrank_lt_finrank volume
    (by simp [Module.finrank_pi_fintype]))
private lemma diffOn_U11_base :
    DifferentiableOn ℝ p11U U11 ∧ DifferentiableOn ℝ p11U1 U11 ∧ DifferentiableOn ℝ p11D U11 := by
  have hj1 := diffOn_vec2 3 4 U11; have hj2 := diffOn_vec2 5 6 U11
  refine ⟨?_, (hj1.inner ℝ hj2).const_mul 2, diffOn_planarCross hj1 hj2⟩
  rw [show p11U = fun x ↦ ⟪p11J1 x, p11J1 x⟫_ℝ from
    funext fun _ ↦ (real_inner_self_eq_norm_sq _).symm]; exact hj1.inner ℝ hj1
private noncomputable def p11D2 (j3f : Param11 → E2) (Pf : Param11 → ℝ) (x : Param11) : ℝ :=
  (3 * jetU2 (p11J1 x) (p11J2 x) (j3f x) * p11D x ^ 2 -
    5 * p11U1 x * p11D x * planarCross (p11J1 x) (j3f x) +
    4 * p11U x * planarCross (p11J1 x) (j3f x) ^ 2 - Pf x) / (2 * p11U x * p11D x)
private noncomputable def p11J4 (j3f : Param11 → E2) (Pf : Param11 → ℝ) (k : Fin 11)
    (x : Param11) : E2 :=
  reconstructVec (p11J1 x) (x k) (p11D2 j3f Pf x - planarCross (p11J2 x) (j3f x))
private lemma diffOn_D2_j4 {j3f : Param11 → E2} {Pf : Param11 → ℝ}
    (hj3d : DifferentiableOn ℝ j3f U11) (hPd : DifferentiableOn ℝ Pf U11) (k : Fin 11) :
    DifferentiableOn ℝ (p11D2 j3f Pf) U11 ∧ DifferentiableOn ℝ (p11J4 j3f Pf k) U11 := by
  obtain ⟨hud, hu1d, hDd⟩ := diffOn_U11_base
  have hj1d := diffOn_vec2 3 4 U11; have hj2d := diffOn_vec2 5 6 U11
  have hD1d := diffOn_planarCross hj1d hj3d
  have hu2d : DifferentiableOn ℝ (fun x ↦ jetU2 (p11J1 x) (p11J2 x) (j3f x)) U11 :=
    ((hj2d.inner ℝ hj2d).add (hj1d.inner ℝ hj3d)).const_mul 2
  have hD2d := diffOn_div (((((hu2d.const_mul 3).mul (hDd.pow 2)).sub
      (((hu1d.const_mul 5).mul hDd).mul hD1d)).add ((hud.const_mul 4).mul (hD1d.pow 2))).sub hPd)
    ((hud.const_mul 2).mul hDd) (fun _ hx ↦ p11_twoUD_ne hx)
  exact ⟨hD2d, diffOn_reconstructVec hj1d (diffOn_coord k _)
    (hD2d.sub (diffOn_planarCross hj2d hj3d)) (fun _ hx ↦ hx.1)⟩
private def badSet1 (f : SmoothClosedCurve) : Set Param12 :=
  {w | ∃ t : ℝ, deriv (closedCurveLift (perturbCurve f w)) t = 0}
private def badSet2 (f : SmoothClosedCurve) : Set Param12 :=
  {w | ∃ t : ℝ, let g := closedCurveLift (perturbCurve f w)
    deriv g t ≠ 0 ∧ jetD (deriv g t) (iteratedDeriv 2 g t) = 0 ∧
      jetD1 (deriv g t) (iteratedDeriv 3 g t) = 0}
private def badSet3 (α : ℝ) (f : SmoothClosedCurve) : Set Param12 :=
  {w | ∃ t : ℝ, let g := closedCurveLift (perturbCurve f w)
    deriv g t ≠ 0 ∧ jetD (deriv g t) (iteratedDeriv 2 g t) ≠ 0 ∧
      jetR1 (deriv g t) (iteratedDeriv 2 g t) (iteratedDeriv 3 g t) = -Real.cos α / Real.sin α ∧
      jetP (deriv g t) (iteratedDeriv 2 g t) (iteratedDeriv 3 g t) (iteratedDeriv 4 g t) = 0}
private def badSet4 (f : SmoothClosedCurve) : Set Param12 :=
  {w | ∃ t : ℝ, let g := closedCurveLift (perturbCurve f w)
    deriv g t ≠ 0 ∧ jetD (deriv g t) (iteratedDeriv 2 g t) ≠ 0 ∧
      jetP (deriv g t) (iteratedDeriv 2 g t) (iteratedDeriv 3 g t) (iteratedDeriv 4 g t) = 0 ∧
      jetP1 (deriv g t) (iteratedDeriv 2 g t) (iteratedDeriv 3 g t)
        (iteratedDeriv 4 g t) (iteratedDeriv 5 g t) = 0}
private def badSet5 (f : SmoothClosedCurve) : Set Param12 :=
  {w | ∃ t : ℝ, let g := closedCurveLift (perturbCurve f w)
    let j1 := deriv g t; let j2 := iteratedDeriv 2 g t; let j3 := iteratedDeriv 3 g t
    let j4 := iteratedDeriv 4 g t; let j5 := iteratedDeriv 5 g t
    let u := jetU j1; let u1 := jetU1 j1 j2; let D := jetD j1 j2; let D1 := jetD1 j1 j3
    let r1 := jetR1 j1 j2 j3; let P := jetP j1 j2 j3 j4; let P1 := jetP1 j1 j2 j3 j4 j5
    j1 ≠ 0 ∧ D ≠ 0 ∧ 1 + r1 ^ 2 + u * P / D ^ 4 = 0 ∧
      4 * D ^ 6 * (r1 + r1 ^ 3) - u * (2 * u * D * P1 - u1 * D * P - 6 * u * D1 * P) = 0}
private lemma volume_badSet1_eq_zero (f : SmoothClosedCurve) : volume (badSet1 f) = 0 := by
  let Ψ : Param11 → Param12 := fun x ↦ solveParam (closedCurveLift f) (x 0)
    (vec2Of (x 1) (x 2)) 0 (p11J1 x) (p11J2 x) (p11J3 x) (vec2Of (x 9) (x 10))
  refine null_of_param11 (U := univ) (Ψ := Ψ)
    (diffOn_solveParam (closedCurveLift_contDiff f) (diffOn_coord 0 _) (diffOn_vec2 1 2 _)
      (differentiableOn_const 0) (diffOn_vec2 3 4 _) (diffOn_vec2 5 6 _)
      (diffOn_vec2 7 8 _) (diffOn_vec2 9 10 _)) ?_
  rintro w ⟨t, ht⟩; let gw := closedCurveLift (perturbCurve f w)
  refine ⟨mkP11 t (gw t 0) (gw t 1) (iteratedDeriv 2 gw t 0) (iteratedDeriv 2 gw t 1)
    (iteratedDeriv 3 gw t 0) (iteratedDeriv 3 gw t 1) (iteratedDeriv 4 gw t 0)
    (iteratedDeriv 4 gw t 1) (iteratedDeriv 5 gw t 0) (iteratedDeriv 5 gw t 1), mem_univ _, ?_⟩
  simp only [Ψ, p11J1, p11J2, p11J3, mkP11, vec2Of_eta, ← ht]; exact solveParam_self f w t
private lemma volume_badSet2_eq_zero (f : SmoothClosedCurve) : volume (badSet2 f) = 0 := by
  let Ψ : Param11 → Param12 := fun x ↦ solveParam (closedCurveLift f) (x 0)
    (vec2Of (x 1) (x 2)) (p11J1 x) (x 5 • p11J1 x) (x 6 • p11J1 x) (p11J3 x) (vec2Of (x 9) (x 10))
  refine null_of_param11 (U := univ) (Ψ := Ψ)
    (diffOn_solveParam (closedCurveLift_contDiff f) (diffOn_coord 0 _) (diffOn_vec2 1 2 _)
      (diffOn_vec2 3 4 _) ((diffOn_coord 5 _).smul (diffOn_vec2 3 4 _))
      ((diffOn_coord 6 _).smul (diffOn_vec2 3 4 _)) (diffOn_vec2 7 8 _) (diffOn_vec2 9 10 _)) ?_
  rintro w ⟨t, h1, hD, hD1⟩; let gw := closedCurveLift (perturbCurve f w); let j1 := deriv gw t
  refine ⟨mkP11 t (gw t 0) (gw t 1) (j1 0) (j1 1)
    (⟪j1, iteratedDeriv 2 gw t⟫_ℝ / ‖j1‖ ^ 2) (⟪j1, iteratedDeriv 3 gw t⟫_ℝ / ‖j1‖ ^ 2)
    (iteratedDeriv 4 gw t 0) (iteratedDeriv 4 gw t 1)
    (iteratedDeriv 5 gw t 0) (iteratedDeriv 5 gw t 1), mem_univ _, ?_⟩
  have hzc : ∀ v : E2, planarCross j1 v = 0 → (⟪j1, v⟫_ℝ / ‖j1‖ ^ 2) • j1 = v := fun v hv ↦ by
    have h : reconstructVec j1 (⟪j1, v⟫_ℝ / ‖j1‖ ^ 2) (planarCross j1 v) = v :=
      reconstructVec_self h1
    simpa only [reconstructVec, hv, zero_div, zero_smul, add_zero] using h
  simp only [Ψ, p11J1, p11J3, mkP11, vec2Of_eta]
  rw [hzc _ hD, hzc _ hD1]; exact solveParam_self f w t
private lemma volume_badSet3_eq_zero (α : ℝ) (f : SmoothClosedCurve) :
    volume (badSet3 α f) = 0 := by
  let cα : ℝ := -Real.cos α / Real.sin α
  let D1f : Param11 → ℝ := fun x ↦ (3 * p11U1 x * p11D x - 2 * cα * p11D x ^ 2) / (2 * p11U x)
  let j3f : Param11 → E2 := fun x ↦ reconstructVec (p11J1 x) (x 7) (D1f x)
  let Ψ : Param11 → Param12 := fun x ↦ solveParam (closedCurveLift f) (x 0) (vec2Of (x 1) (x 2))
    (p11J1 x) (p11J2 x) (j3f x) (p11J4 j3f (fun _ ↦ 0) 8 x) (vec2Of (x 9) (x 10))
  obtain ⟨hud, hu1d, hDd⟩ := diffOn_U11_base
  have hj1d := diffOn_vec2 3 4 U11; have hj2d := diffOn_vec2 5 6 U11
  have hD1d := diffOn_div (((hu1d.const_mul 3).mul hDd).sub ((hDd.pow 2).const_mul (2 * cα)))
    (hud.const_mul 2)
    (fun _ hx ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx.1)))
  have hj3d := diffOn_reconstructVec hj1d (diffOn_coord 7 _) hD1d (fun _ hx ↦ hx.1)
  refine null_of_param11 (U := U11) (Ψ := Ψ)
    (diffOn_solveParam (closedCurveLift_contDiff f) (diffOn_coord 0 _) (diffOn_vec2 1 2 _)
      hj1d hj2d hj3d (diffOn_D2_j4 hj3d (differentiableOn_const 0) 8).2 (diffOn_vec2 9 10 _)) ?_
  rintro w ⟨t, h1, hD, hR1, hP⟩
  let gw := closedCurveLift (perturbCurve f w)
  let j1 := deriv gw t; let j2 := iteratedDeriv 2 gw t
  let j3 := iteratedDeriv 3 gw t; let j4 := iteratedDeriv 4 gw t
  let x := mkP11 t (gw t 0) (gw t 1) (j1 0) (j1 1) (j2 0) (j2 1) (⟪j1, j3⟫_ℝ / ‖j1‖ ^ 2)
    (⟪j1, j4⟫_ℝ / ‖j1‖ ^ 2) (iteratedDeriv 5 gw t 0) (iteratedDeriv 5 gw t 1)
  have hu0 : jetU j1 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr h1)
  have hx1 : p11J1 x = j1 := vec2Of_eta j1; have hx2 : p11J2 x = j2 := vec2Of_eta j2
  have hD1_eq : D1f x = jetD1 j1 j3 := by
    simp only [D1f, p11U, p11U1, p11D, hx1, hx2, jetR1] at hR1 ⊢
    rw [div_eq_iff (mul_ne_zero two_ne_zero (pow_ne_zero 2 hD))] at hR1
    rw [div_eq_iff (mul_ne_zero two_ne_zero hu0)]; linarith
  have hx3 : j3f x = j3 := by simp only [j3f, hx1, hD1_eq, x, mkP11]; exact reconstructVec_self h1
  have hD2_eq : p11D2 j3f (fun _ ↦ 0) x = jetD2 j1 j2 j3 j4 := by
    simp only [p11D2, p11U, p11U1, p11D, hx1, hx2, hx3, sub_zero]
    rw [div_eq_iff (mul_ne_zero (mul_ne_zero two_ne_zero hu0) hD)]
    simp only [jetP, jetD1] at hP; linarith
  have hx4 : p11J4 j3f (fun _ ↦ 0) 8 x = j4 := by
    simp only [p11J4, hx1, hx2, hx3, hD2_eq, x, mkP11, jetD2, add_sub_cancel_left]
    exact reconstructVec_self h1
  refine ⟨x, ⟨by simpa [hx1] using h1, by simpa [p11D, hx1, hx2] using hD⟩, ?_⟩
  simp only [Ψ, hx1, hx2, hx3, hx4, x, mkP11, vec2Of_eta]; exact solveParam_self f w t
private lemma volume_badSet45_core (f : SmoothClosedCurve)
    (Pf P1f : Param11 → ℝ) (hPd : DifferentiableOn ℝ Pf U11) (hP1d : DifferentiableOn ℝ P1f U11)
    (S : Set Param12)
    (hS : ∀ w ∈ S, ∃ t : ℝ, let gw := closedCurveLift (perturbCurve f w)
      let j1 := deriv gw t; let j2 := iteratedDeriv 2 gw t; let j3 := iteratedDeriv 3 gw t
      let j4 := iteratedDeriv 4 gw t; let j5 := iteratedDeriv 5 gw t
      let x := mkP11 t (gw t 0) (gw t 1) (j1 0) (j1 1) (j2 0) (j2 1) (j3 0) (j3 1)
        (⟪j1, j4⟫_ℝ / ‖j1‖ ^ 2) (⟪j1, j5⟫_ℝ / ‖j1‖ ^ 2)
      j1 ≠ 0 ∧ jetD j1 j2 ≠ 0 ∧ Pf x = jetP j1 j2 j3 j4 ∧ P1f x = jetP1 j1 j2 j3 j4 j5) :
    volume S = 0 := by
  let D2f := p11D2 p11J3 Pf; let j4f := p11J4 p11J3 Pf 9
  let D3f : Param11 → ℝ := fun x ↦
    (3 * jetU3 (p11J1 x) (p11J2 x) (p11J3 x) (j4f x) * p11D x ^ 2 +
      jetU2 (p11J1 x) (p11J2 x) (p11J3 x) * p11D x * p11D1 x - p11U1 x * p11D1 x ^ 2 -
      7 * p11U1 x * p11D x * D2f x + 6 * p11U x * p11D1 x * D2f x - P1f x) / (2 * p11U x * p11D x)
  let j5f : Param11 → E2 := fun x ↦
    reconstructVec (p11J1 x) (x 10) (D3f x - 2 * planarCross (p11J2 x) (j4f x))
  let Ψ : Param11 → Param12 := fun x ↦ solveParam (closedCurveLift f) (x 0)
    (vec2Of (x 1) (x 2)) (p11J1 x) (p11J2 x) (p11J3 x) (j4f x) (j5f x)
  obtain ⟨hud, hu1d, hDd⟩ := diffOn_U11_base
  have hj1d := diffOn_vec2 3 4 U11; have hj2d := diffOn_vec2 5 6 U11
  have hj3d := diffOn_vec2 7 8 U11; have hD1d := diffOn_planarCross hj1d hj3d
  obtain ⟨hD2d, hj4d⟩ := diffOn_D2_j4 hj3d hPd 9
  have hu2d : DifferentiableOn ℝ (fun x ↦ jetU2 (p11J1 x) (p11J2 x) (p11J3 x)) U11 :=
    ((hj2d.inner ℝ hj2d).add (hj1d.inner ℝ hj3d)).const_mul 2
  have hu3d : DifferentiableOn ℝ (fun x ↦ jetU3 (p11J1 x) (p11J2 x) (p11J3 x) (j4f x)) U11 :=
    (((hj2d.inner ℝ hj3d).const_mul 3).add (hj1d.inner ℝ hj4d)).const_mul 2
  have hD3d := diffOn_div (((((((hu3d.const_mul 3).mul (hDd.pow 2)).add
    ((hu2d.mul hDd).mul hD1d)).sub (hu1d.mul (hD1d.pow 2))).sub
    (((hu1d.const_mul 7).mul hDd).mul hD2d)).add
    (((hud.const_mul 6).mul hD1d).mul hD2d)).sub hP1d)
    ((hud.const_mul 2).mul hDd) (fun _ hx ↦ p11_twoUD_ne hx)
  have hj5d := diffOn_reconstructVec hj1d (diffOn_coord 10 _)
    (hD3d.sub ((diffOn_planarCross hj2d hj4d).const_mul 2)) (fun _ hx ↦ hx.1)
  refine null_of_param11 (U := U11) (Ψ := Ψ)
    (diffOn_solveParam (closedCurveLift_contDiff f) (diffOn_coord 0 _) (diffOn_vec2 1 2 _)
      hj1d hj2d hj3d hj4d hj5d) ?_
  intro w hw; obtain ⟨t, h1, hD, hP_eq, hP1_eq⟩ := hS w hw
  let gw := closedCurveLift (perturbCurve f w)
  let j1 := deriv gw t; let j2 := iteratedDeriv 2 gw t; let j3 := iteratedDeriv 3 gw t
  let j4 := iteratedDeriv 4 gw t; let j5 := iteratedDeriv 5 gw t
  let x := mkP11 t (gw t 0) (gw t 1) (j1 0) (j1 1) (j2 0) (j2 1) (j3 0) (j3 1)
    (⟪j1, j4⟫_ℝ / ‖j1‖ ^ 2) (⟪j1, j5⟫_ℝ / ‖j1‖ ^ 2)
  have hu0 : jetU j1 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr h1)
  have hx1 : p11J1 x = j1 := vec2Of_eta j1; have hx2 : p11J2 x = j2 := vec2Of_eta j2
  have hx3 : p11J3 x = j3 := vec2Of_eta j3
  have hD2_eq : D2f x = jetD2 j1 j2 j3 j4 := by
    simp only [D2f, p11D2, p11U, p11U1, p11D, hx1, hx2, hx3]; rw [hP_eq]
    rw [div_eq_iff (mul_ne_zero (mul_ne_zero two_ne_zero hu0) hD)]; simp only [jetP, jetD1]; ring
  have hx4 : j4f x = j4 := by
    simp only [j4f, p11J4, hx1, hx2, hx3, show p11D2 p11J3 Pf x = D2f x from rfl, hD2_eq, x,
      mkP11, jetD2, add_sub_cancel_left]; exact reconstructVec_self h1
  have hD3_eq : D3f x = jetD3 j1 j2 j4 j5 := by
    simp only [D3f, p11U, p11U1, p11D, p11D1, hx1, hx2, hx3, hx4, hD2_eq]; rw [hP1_eq]
    rw [div_eq_iff (mul_ne_zero (mul_ne_zero two_ne_zero hu0) hD)]; simp only [jetP1]; ring
  have hx5 : j5f x = j5 := by
    simp only [j5f, hx1, hx2, hx4, hD3_eq, x, mkP11, jetD3, add_sub_cancel_left]
    exact reconstructVec_self h1
  refine ⟨x, ⟨by simpa [hx1] using h1, by simpa [p11D, hx1, hx2] using hD⟩, ?_⟩
  simp only [Ψ, hx1, hx2, hx3, hx4, hx5, x, mkP11, vec2Of_eta]; exact solveParam_self f w t
private lemma volume_badSet4_eq_zero (f : SmoothClosedCurve) : volume (badSet4 f) = 0 :=
  volume_badSet45_core f (fun _ ↦ 0) (fun _ ↦ 0) (differentiableOn_const 0)
    (differentiableOn_const 0) (badSet4 f) fun _ ⟨t, h1, hD, hP, hP1⟩ ↦
      ⟨t, h1, hD, hP.symm, hP1.symm⟩
private lemma volume_badSet5_eq_zero (f : SmoothClosedCurve) : volume (badSet5 f) = 0 := by
  let r1f : Param11 → ℝ := fun x ↦ jetR1 (p11J1 x) (p11J2 x) (p11J3 x)
  let Pf : Param11 → ℝ := fun x ↦ -(p11D x ^ 4 * (1 + r1f x ^ 2)) / p11U x
  let P1f : Param11 → ℝ := fun x ↦
    (4 * p11D x ^ 6 * (r1f x + r1f x ^ 3) / p11U x +
      (p11U1 x * p11D x + 6 * p11U x * p11D1 x) * Pf x) / (2 * p11U x * p11D x)
  obtain ⟨hud, hu1d, hDd⟩ := diffOn_U11_base
  have hD1d := diffOn_planarCross (diffOn_vec2 3 4 U11) (diffOn_vec2 7 8 U11)
  have hu_ne : ∀ x ∈ U11, p11U x ≠ 0 := fun _ hx ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr hx.1)
  have hr1d := diffOn_div (((hu1d.const_mul 3).mul hDd).sub ((hud.const_mul 2).mul hD1d))
    ((hDd.pow 2).const_mul 2) (fun _ hx ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 hx.2))
  have hPd := diffOn_div (((hDd.pow 4).mul ((differentiableOn_const 1).add (hr1d.pow 2))).neg)
    hud hu_ne
  have hP1d := diffOn_div
    ((diffOn_div (((hDd.pow 6).const_mul 4).mul (hr1d.add (hr1d.pow 3))) hud hu_ne).add
      (((hu1d.mul hDd).add ((hud.const_mul 6).mul hD1d)).mul hPd))
    ((hud.const_mul 2).mul hDd) (fun _ hx ↦ p11_twoUD_ne hx)
  refine volume_badSet45_core f Pf P1f hPd hP1d (badSet5 f) ?_
  rintro w ⟨t, h1, hD, heq1, heq2⟩
  let gw := closedCurveLift (perturbCurve f w)
  let j1 := deriv gw t; let j2 := iteratedDeriv 2 gw t; let j3 := iteratedDeriv 3 gw t
  let j4 := iteratedDeriv 4 gw t; let j5 := iteratedDeriv 5 gw t
  have hu0 : jetU j1 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr h1)
  have hPeq : -(jetD j1 j2 ^ 4 * (1 + jetR1 j1 j2 j3 ^ 2)) / jetU j1 = jetP j1 j2 j3 j4 := by
    field_simp [hu0, hD] at heq1 ⊢; linarith
  refine ⟨t, h1, hD, by
    simpa [Pf, r1f, p11U, p11D, p11J1, p11J2, p11J3, mkP11, vec2Of_eta] using hPeq, ?_⟩
  simp only [P1f, Pf, r1f, p11U, p11U1, p11D, p11D1, p11J1, p11J2, p11J3, mkP11, vec2Of_eta]
  dsimp only [gw, j1, j2, j3, j4, j5] at hu0 hD hPeq ⊢
  rw [hPeq]; field_simp [hu0, hD]; linarith [heq2]

end Perturbation

/-! ### Section 5: From Jet Genericity to Proposition 2.2(v) and Theorem 3.2(v) -/

section MainTheorems

private lemma hasGeneric_of_not_mem_badSets {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) Real.pi)
    {f : SmoothClosedCurve} {w : Param12}
    (h1 : w ∉ badSet1 f) (h2 : w ∉ badSet2 f) (h3 : w ∉ badSet3 α f)
    (h4 : w ∉ badSet4 f) (h5 : w ∉ badSet5 f) :
    HasGenericAlphaEvolutoid α (perturbCurve f w) ∧ HasGenericSES (perturbCurve f w) := by
  let fw := perturbCurve f w; let g := closedCurveLift fw
  have hgC : ContDiff ℝ ∞ g := closedCurveLift_contDiff fw
  have hgPer : Function.Periodic g (2 * Real.pi) := closedCurveLift_periodic fw
  have hreg : ∀ t : ℝ, deriv g t ≠ 0 := fun t ht ↦ h1 ⟨t, ht⟩
  have hnd_inf : ∀ t : ℝ, planarSignedCurvature g t = 0 → IsNonDegenerateInflectionAt g t := by
    intro t hκ
    have hD : jetD (deriv g t) (iteratedDeriv 2 g t) = 0 := by
      rw [planarSignedCurvature_def, div_eq_zero_iff] at hκ
      simpa [jetD, iteratedDeriv_succ, iteratedDeriv_one] using
        hκ.resolve_right (pow_ne_zero 3 (norm_ne_zero_iff.mpr (hreg t)))
    exact (isNonDegenerateInflectionAt_iff g t).mpr
      ⟨(isRegularAt_iff g t).mpr (hreg t), hD, fun h0 ↦ h2 ⟨t, hreg t, hD, h0⟩⟩
  let γ : ℝ → E2 := sesParamRational g
  have hper_it : ∀ k, Function.Periodic (iteratedDeriv k g) (2 * Real.pi) := fun k ↦ by
    induction k with
    | zero => simpa [iteratedDeriv_zero] using hgPer
    | succ k ih =>
      intro t; rw [iteratedDeriv_succ, ← deriv_comp_add_const _ (2 * Real.pi) t,
        show (fun s ↦ iteratedDeriv k g (s + 2 * Real.pi)) = iteratedDeriv k g from funext ih]
  have hγ_per : Function.Periodic γ (2 * Real.pi) := fun t ↦ by
    have h1p : deriv g (t + 2 * Real.pi) = deriv g t := by
      simpa [iteratedDeriv_one] using hper_it 1 t
    simp only [γ, sesParamRational_def, hgPer t, h1p, hper_it 2 t, hper_it 3 t]
  have hγC : ContDiff ℝ ∞ γ := contDiff_iff_contDiffAt.mpr fun t ↦ by
    let u : ℝ → ℝ := fun s ↦ ‖deriv g s‖ ^ 2
    let D : ℝ → ℝ := fun s ↦ planarCross (deriv g s) (iteratedDeriv 2 g s)
    let N : ℝ → ℝ := fun s ↦ (3 / 2 : ℝ) * (2 * ⟪deriv g s, iteratedDeriv 2 g s⟫_ℝ) * D s -
      u s * planarCross (deriv g s) (iteratedDeriv 3 g s)
    have h1C := deriv_infty (hgC.contDiffAt (x := t))
    have h2C := contDiffAt_iteratedDeriv_local 2 (m := ∞) (hgC.contDiffAt (x := t)) (by simp)
    have h3C := contDiffAt_iteratedDeriv_local 3 (m := ∞) (hgC.contDiffAt (x := t)) (by simp)
    have hvC : ContDiffAt ℝ ∞ u t := by
      rw [show u = fun s ↦ ⟪deriv g s, deriv g s⟫_ℝ from
        funext fun _ ↦ (real_inner_self_eq_norm_sq _).symm]; exact h1C.inner ℝ h1C
    have hDC := contDiffAt_planarCross h1C h2C
    have hNC : ContDiffAt ℝ ∞ N t :=
      ((contDiffAt_const.mul (contDiffAt_const.mul (h1C.inner ℝ h2C))).mul hDC).sub
        (hvC.mul (contDiffAt_planarCross h1C h3C))
    have hden_ne : D t ^ 4 + N t ^ 2 ≠ 0 := by
      by_cases hD0 : D t = 0
      · have hD1_ne : planarCross (deriv g t) (iteratedDeriv 3 g t) ≠ 0 :=
          fun h0 ↦ h2 ⟨t, hreg t, hD0, h0⟩
        have hv_ne : u t ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hreg t))
        simp only [N, hD0, mul_zero, zero_sub, neg_sq]; positivity
      · positivity
    have hrotC : ContDiffAt ℝ ∞ (fun s ↦ rot90 (deriv g s)) t := by
      rw [show (fun s ↦ rot90 (deriv g s)) = fun s ↦ rot90CLM (deriv g s) from
        funext fun _ ↦ (rot90CLM_apply _).symm]
      exact rot90CLM.contDiff.contDiffAt.comp t h1C
    rw [show γ = fun s ↦ g s + (u s * D s / (D s ^ 4 + N s ^ 2)) •
        ((-N s) • deriv g s + (D s ^ 2) • rot90 (deriv g s)) from
      funext fun s ↦ sesParamRational_def g s]
    exact hgC.contDiffAt.add (((hvC.mul hDC).div ((hDC.pow 4).add (hNC.pow 2)) hden_ne).smul
      ((hNC.neg.smul h1C).add ((hDC.pow 2).smul hrotC)))
  have hpt : ∀ t : ℝ,
      (planarSignedCurvature g t ≠ 0 → IsAtMostCuspAt (evolutoid α g) t) ∧
      IsAtMostCuspAt γ t ∧
      (IsRegularAt γ t → planarSignedCurvature γ t = 0 → IsNonDegenerateInflectionAt γ t) := by
    intro t
    obtain ⟨L, f_arc, hLC, hL', hfC, hunit, hg_eq⟩ := exists_local_unitSpeed_reparam hgC hreg t
    have hL'_pos : 0 < deriv L t := by rw [(hL' t).deriv]; exact norm_pos_iff.mpr (hreg t)
    have hses_rat := sesParamRational_comp_eventually hg_eq hLC hL' hreg hfC hunit
    by_cases hκ : planarSignedCurvature g t = 0
    · have hnd_arc : IsNonDegenerateInflectionAt f_arc (L t) := by
        have hnd_g := hnd_inf t hκ
        rwa [isNonDegenerateInflectionAt_congr hg_eq,
          isNonDegenerateInflectionAt_comp_of_pos (hfC.of_le (nat_le_infty 3))
            (hLC.contDiffAt.of_le (nat_le_infty 3)) hL'_pos] at hnd_g
      obtain ⟨hsesC, hreg_arc, hnd_arc_ses⟩ :=
        sesParamRational_at_nonDegenerateInflection hfC hunit hnd_arc
      have hreg_γ : IsRegularAt γ t := by
        rw [isRegularAt_iff, hses_rat.deriv_eq, ← isRegularAt_iff]
        exact (isRegularAt_comp_of_pos (diffAt_of_infty hsesC)
          (diffAt_of_infty hLC.contDiffAt) hL'_pos).mpr hreg_arc
      have hnd_γ : IsNonDegenerateInflectionAt γ t := by
        rw [isNonDegenerateInflectionAt_congr hses_rat]
        exact (isNonDegenerateInflectionAt_comp_of_pos (hsesC.of_le (nat_le_infty 3))
          (hLC.contDiffAt.of_le (nat_le_infty 3)) hL'_pos).mpr hnd_arc_ses
      exact ⟨fun hc ↦ (hc hκ).elim, (isAtMostCuspAt_iff _ _).mpr (Or.inl hreg_γ), fun _ _ ↦ hnd_γ⟩
    · let j1 := deriv g t; let j2 := iteratedDeriv 2 g t; let j3 := iteratedDeriv 3 g t
      let j4 := iteratedDeriv 4 g t; let j5 := iteratedDeriv 5 g t
      have hD : jetD j1 j2 ≠ 0 := fun h0 ↦ hκ (by
        rw [planarSignedCurvature_def, show deriv (deriv g) t = j2 by
          dsimp only [j2]; rw [iteratedDeriv_succ, iteratedDeriv_one]]
        change jetD j1 j2 / ‖j1‖ ^ 3 = 0; rw [h0, zero_div])
      have hρs := arcLength_rho_derivs_eq hgC hreg hg_eq hLC hL' hfC hκ
      have hne_g : ‖j1‖ ≠ 0 := norm_ne_zero_iff.mpr (hreg t)
      have hκ_arc : planarSignedCurvature f_arc (L t) ≠ 0 := fun hc ↦ by
        rw [radiusOfCurvature_def, hc, inv_zero] at hρs
        exact div_ne_zero (pow_ne_zero 3 hne_g) hD hρs.1.symm
      have hκ_ev := (contDiffAt_planarSignedCurvature (n := 1) (hfC.of_le (nat_le_infty 3))
        hunit.self_of_nhds.isRegularAt).continuousAt.eventually_ne hκ_arc
      have hses_eq : γ =ᶠ[𝓝 t] (sesParam f_arc) ∘ L :=
        hses_rat.trans (hLC.continuous.continuousAt.eventually
          (show sesParamRational f_arc =ᶠ[𝓝 (L t)] sesParam f_arc by
            filter_upwards [ev_fin 3 hfC, hunit.eventually_nhds, hκ_ev] with s hfs hus hks using
              sesParamRational_eq_sesParam hfs hus hks))
      have hsesC : ContDiffAt ℝ 3 (sesParam f_arc) (L t) :=
        (contDiffAt_sesParam_of_curvature_ne_zero hfC hunit hκ_arc).of_le (nat_le_infty 3)
      refine ⟨fun _ ↦ ?_, ?_, fun hreg_γ hκ_γ ↦ ?_⟩
      · have hev_C : ContDiffAt ℝ 3 (evolutoid α f_arc) (L t) := by
          have hρC := contDiffAt_radiusOfCurvature (n := 3) (hfC.of_le (nat_le_infty 5))
            hunit.self_of_nhds.isRegularAt hκ_arc
          have hTC : ContDiffAt ℝ 3 (planarUnitTangent f_arc) (L t) :=
            ((deriv_infty hfC).of_le (nat_le_infty 3)).congr_of_eventuallyEq (hunit.mono fun s hs ↦
              planarUnitTangent_of_norm_deriv_eq_one ((isUnitSpeedAt_iff _ _).mp hs))
          rw [show evolutoid α f_arc = fun s ↦ f_arc s + (radiusOfCurvature f_arc s * Real.sin α) •
              (planarRot α).toContinuousLinearMap (planarUnitTangent f_arc s) from
            funext fun s ↦ evolutoid_def α f_arc s]
          exact (hfC.of_le (nat_le_infty 3)).add ((hρC.mul contDiffAt_const).smul
            ((planarRot α).toContinuousLinearMap.contDiff.contDiffAt.comp (L t) hTC))
        rw [isAtMostCuspAt_congr (evolutoid_comp_eventually hg_eq hLC hL' hreg hfC),
          isAtMostCuspAt_comp_of_pos hev_C (hLC.contDiffAt.of_le (nat_le_infty 3)) hL'_pos,
          isAtMostCuspAt_iff]
        by_cases hreg_ev : IsRegularAt (evolutoid α f_arc) (L t)
        · exact Or.inl hreg_ev
        · right
          have hsing : deriv (evolutoid α f_arc) (L t) = 0 := by
            simpa [isRegularAt_iff] using hreg_ev
          have hr1 : jetR1 j1 j2 j3 = -Real.cos α / Real.sin α := by
            rw [← hρs.2.1]; exact (deriv_evolutoid_eq_zero_iff hα (hfC.of_le (nat_le_infty 3))
              hunit.self_of_nhds hκ_arc).mp hsing
          rw [isCuspAt_evolutoid_iff hα (hfC.of_le (nat_le_infty 5)) hunit hκ_arc hsing, hρs.2.2.1]
          exact div_ne_zero (fun hP0 ↦ h3 ⟨t, hreg t, hD, hr1, hP0⟩)
            (mul_ne_zero (mul_ne_zero two_ne_zero hne_g) (pow_ne_zero 3 hD))
      · rw [isAtMostCuspAt_congr hses_eq,
          isAtMostCuspAt_comp_of_pos hsesC (hLC.contDiffAt.of_le (nat_le_infty 3)) hL'_pos,
          isAtMostCuspAt_iff]
        by_cases hreg_ses : IsRegularAt (sesParam f_arc) (L t)
        · exact Or.inl hreg_ses
        · right
          have hρ2_zero := (sesParam_singular_iff (hfC.of_le (nat_le_infty 4)) hunit hκ_arc).mp
            (by simpa [isRegularAt_iff] using hreg_ses)
          have hP0 : jetP j1 j2 j3 j4 = 0 := by
            rw [hρs.2.2.1, div_eq_zero_iff] at hρ2_zero
            exact hρ2_zero.resolve_right
              (mul_ne_zero (mul_ne_zero two_ne_zero hne_g) (pow_ne_zero 3 hD))
          have hP1_ne : jetP1 j1 j2 j3 j4 j5 ≠ 0 := fun h0 ↦ h4 ⟨t, hreg t, hD, hP0, h0⟩
          rw [sesParam_isCuspAt_iff (hfC.of_le (nat_le_infty 6)) hunit hκ_arc]
          refine ⟨hρ2_zero, ?_⟩; rw [hρs.2.2.2, hP0]; simp only [mul_zero, sub_zero]
          have hu_ne : jetU j1 ≠ 0 := pow_ne_zero 2 hne_g
          exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hu_ne) hD) hP1_ne)
            (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hu_ne)) (pow_ne_zero 4 hD))
      · have hreg_ses : IsRegularAt (sesParam f_arc) (L t) := by
          rwa [isRegularAt_iff, hses_eq.deriv_eq, ← isRegularAt_iff,
            isRegularAt_comp_of_pos (hsesC.differentiableAt (by norm_num))
              (diffAt_of_infty hLC.contDiffAt) hL'_pos] at hreg_γ
        have hκ_ses : planarSignedCurvature (sesParam f_arc) (L t) = 0 := by
          rwa [planarSignedCurvature_congr_comp hses_eq (hL' t) (norm_pos_iff.mpr (hreg t))
            (hLC.contDiffAt.of_le (nat_le_infty 2)) (hsesC.of_le (by norm_num))] at hκ_γ
        have hinf_eq := (sesParam_isInflectionOrUndulationAt_iff (hfC.of_le (nat_le_infty 5)) hunit
          hκ_arc).mp ((isInflectionOrUndulationAt_iff _ _).mpr ⟨hreg_ses, hκ_ses⟩)
        have heq1 : 1 + jetR1 j1 j2 j3 ^ 2 + jetU j1 * jetP j1 j2 j3 j4 / jetD j1 j2 ^ 4 = 0 := by
          have h1' := hinf_eq; rw [hρs.1, hρs.2.1, hρs.2.2.1] at h1'
          dsimp only [j1, j2, j3, j4, g, fw] at hne_g hD h1' ⊢
          rw [show jetU (deriv (closedCurveLift (perturbCurve f w)) t) =
            ‖deriv (closedCurveLift (perturbCurve f w)) t‖ ^ 2 from rfl]
          field_simp [hne_g, hD] at h1' ⊢; linarith
        have hne3 : deriv (radiusOfCurvature f_arc) (L t) +
            deriv (radiusOfCurvature f_arc) (L t) ^ 3 -
            radiusOfCurvature f_arc (L t) ^ 2 *
              iteratedDeriv 3 (radiusOfCurvature f_arc) (L t) ≠ 0 := by
          intro h0; apply h5; refine ⟨t, hreg t, hD, heq1, ?_⟩
          rw [hρs.1, hρs.2.1, hρs.2.2.2] at h0
          dsimp only [j1, j2, j3, j4, j5, g, fw] at hne_g hD h0 ⊢
          rw [show jetU (deriv (closedCurveLift (perturbCurve f w)) t) =
            ‖deriv (closedCurveLift (perturbCurve f w)) t‖ ^ 2 from rfl] at h0 ⊢
          field_simp [hne_g, hD] at h0; linarith
        have hnd_ses := (sesParam_isNonDegenerateInflectionAt_iff (hfC.of_le (nat_le_infty 6)) hunit
          hκ_arc hinf_eq).mpr hne3
        rw [isNonDegenerateInflectionAt_congr hses_eq]
        exact (isNonDegenerateInflectionAt_comp_of_pos hsesC
          (hLC.contDiffAt.of_le (nat_le_infty 3)) hL'_pos).mpr hnd_ses
  have hreg_closed : IsRegularClosedCurve fw :=
    (isRegularClosedCurve_iff fw).mpr fun t ↦ (isRegularAt_iff g t).mpr (hreg t)
  refine ⟨⟨hreg_closed, hnd_inf, fun t hκ ↦ (hpt t).1 hκ⟩,
    ⟨hreg_closed.hasAtMostCuspsClosedCurve, fun t _ hκ ↦ hnd_inf t hκ,
      γ, hγC, hγ_per, fun _ _ _ ↦ rfl, fun t ↦ (hpt t).2.1, ?_, ?_, fun t ↦ (hpt t).2.2⟩⟩
  · intro t hund
    obtain ⟨hr, hk⟩ := (isInflectionOrUndulationAt_iff γ t).mp hund.isInflectionOrUndulationAt
    exact not_isUndulationAt_of_isInflectionAt
      (((hpt t).2.2 hr hk).isInflectionAt (hγC.contDiffAt.of_le (nat_le_infty 3))) hund
  · intro t hinf
    obtain ⟨hr, hk⟩ := (isInflectionOrUndulationAt_iff γ t).mp hinf.isInflectionOrUndulationAt
    exact (hpt t).2.2 hr hk

/-- **Joint Density (Proposition 2.2(v) + Theorem 3.2(v), remark following Theorem 3.2)**:
For any $\alpha \in (0, \pi)$, the intersection of curves with generic $\alpha$-evolutoid and
curves with generic singular evolutoids set is dense in $C^\infty(S^1, \mathbb{R}^2)$ with the
strong Whitney $C^\infty$ topology. -/
theorem dense_hasGenericAlphaEvolutoid_and_hasGenericSES {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) Real.pi) :
    @Dense SmoothClosedCurve ContMDiffMap.manifoldStrongWhitneyTopology
      {f | HasGenericAlphaEvolutoid α f ∧ HasGenericSES f} := by
  let : TopologicalSpace SmoothClosedCurve := ContMDiffMap.manifoldStrongWhitneyTopology
  rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]; intro f; rw [mem_closure_iff_nhds]; intro U hU
  have hpre : perturbCurve f ⁻¹' U ∈ 𝓝 (0 : Param12) :=
    ((continuous_perturbCurve f).continuousAt (x := 0)).preimage_mem_nhds
      (by rwa [perturbCurve_zero])
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hpre
  let B : Set Param12 := badSet1 f ∪ badSet2 f ∪ badSet3 α f ∪ badSet4 f ∪ badSet5 f
  have hB_null : volume B = 0 := by
    simp only [B]; repeat rw [measure_union_null_iff]
    exact ⟨⟨⟨⟨volume_badSet1_eq_zero f, volume_badSet2_eq_zero f⟩,
      volume_badSet3_eq_zero α f⟩, volume_badSet4_eq_zero f⟩, volume_badSet5_eq_zero f⟩
  have hne : (Metric.ball (0 : Param12) δ \ B).Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    exact (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hδ_pos)).ne'
      (measure_mono_null hempty hB_null)
  obtain ⟨w, hw_ball, hw_notB⟩ := hne
  exact ⟨perturbCurve f w, hball hw_ball,
    hasGeneric_of_not_mem_badSets hα
      (fun h ↦ hw_notB (Or.inl (Or.inl (Or.inl (Or.inl h)))))
      (fun h ↦ hw_notB (Or.inl (Or.inl (Or.inl (Or.inr h)))))
      (fun h ↦ hw_notB (Or.inl (Or.inl (Or.inr h))))
      (fun h ↦ hw_notB (Or.inl (Or.inr h))) (fun h ↦ hw_notB (Or.inr h))⟩

/-- Weak Whitney $C^\infty$ topology corollary of joint density (strong and weak Whitney
topologies coincide on the compact manifold `AddCircle (2 * Real.pi)`). -/
theorem dense_hasGenericAlphaEvolutoid_and_hasGenericSES_weak {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) Real.pi) :
    @Dense SmoothClosedCurve ContMDiffMap.manifoldWeakWhitneyTopology
      {f | HasGenericAlphaEvolutoid α f ∧ HasGenericSES f} := by
  rw [← ContMDiffMap.manifoldStrongWhitneyTopology_eq_manifoldWeakWhitneyTopology]
  exact dense_hasGenericAlphaEvolutoid_and_hasGenericSES hα

/-- **Proposition 2.2(v)** (``): For any $\alpha \in (0, \pi)$, the subset
of smooth closed regular curves whose $\alpha$-evolutoid has at most cusp singularities is dense
in $C^\infty(S^1, \mathbb{R}^2)$ with the strong Whitney $C^\infty$ topology. -/
theorem dense_hasGenericAlphaEvolutoid {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) Real.pi) :
    @Dense SmoothClosedCurve ContMDiffMap.manifoldStrongWhitneyTopology
      {f | HasGenericAlphaEvolutoid α f} :=
  @Dense.mono SmoothClosedCurve ContMDiffMap.manifoldStrongWhitneyTopology
    {f | HasGenericAlphaEvolutoid α f ∧ HasGenericSES f} {f | HasGenericAlphaEvolutoid α f}
    (fun _ h ↦ h.1) (dense_hasGenericAlphaEvolutoid_and_hasGenericSES hα)

/-- Weak Whitney $C^\infty$ topology form of Proposition 2.2(v). -/
theorem dense_hasGenericAlphaEvolutoid_weak {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) Real.pi) :
    @Dense SmoothClosedCurve ContMDiffMap.manifoldWeakWhitneyTopology
      {f | HasGenericAlphaEvolutoid α f} := by
  rw [← ContMDiffMap.manifoldStrongWhitneyTopology_eq_manifoldWeakWhitneyTopology]
  exact dense_hasGenericAlphaEvolutoid hα

/-- **Theorem 3.2(v)** (``): The subset of smooth closed curves with at
most cusp singularities whose singular evolutoids set has at most cusp singularities, no
undulation points, and at most non-degenerate inflection points is dense in
$C^\infty(S^1, \mathbb{R}^2)$ with the strong Whitney $C^\infty$ topology. -/
theorem dense_hasGenericSES :
    @Dense SmoothClosedCurve ContMDiffMap.manifoldStrongWhitneyTopology
      {f | HasGenericSES f} := by
  have hα : (Real.pi / 2) ∈ Ioo (0 : ℝ) Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  exact @Dense.mono SmoothClosedCurve ContMDiffMap.manifoldStrongWhitneyTopology
    {f | HasGenericAlphaEvolutoid (Real.pi / 2) f ∧ HasGenericSES f} {f | HasGenericSES f}
    (fun _ h ↦ h.2) (dense_hasGenericAlphaEvolutoid_and_hasGenericSES hα)

/-- Weak Whitney $C^\infty$ topology form of Theorem 3.2(v). -/
theorem dense_hasGenericSES_weak :
    @Dense SmoothClosedCurve ContMDiffMap.manifoldWeakWhitneyTopology
      {f | HasGenericSES f} := by
  rw [← ContMDiffMap.manifoldStrongWhitneyTopology_eq_manifoldWeakWhitneyTopology]
  exact dense_hasGenericSES

end MainTheorems

end Papers.arxiv_2107_08605
