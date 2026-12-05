module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zilong Yan, Yuejian Peng, "Non-jumping
   Turán densities of hypergraphs", arXiv:2112.14943, https://arxiv.org/abs/2112.14943, DOI:
   https://doi.org/10.1016/j.disc.2022.113195. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic

import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Affine KKT Stationarity and Section 3 Simplex Cubic Bound (`arXiv:2112.14943v1`)

First-order Karush–Kuhn–Tucker optimality conditions under affine inequality constraints
(Section 2.1, ) and the global `4`-simplex cubic upper bound `2 / 25` (Section 3.1,
) for Zilong Yan and Yuejian Peng, *"Non-jumping Turán densities of
hypergraphs"* (`arXiv:2112.14943v1`, `main.tex`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2112_14943.gradCoord`, `gradCoord_def`, `gradCoord_apply`,
  `SatisfiesAffineKKT`, `satisfiesAffineKKT_def`, `satisfiesAffineKKT_iff`,
  `IsAffineConstraint`, `isAffineConstraint_def`, `isAffineConstraint_iff`,
  `isAffineConstraint_iff_affineMap`, `satisfiesAffineKKT_of_isLocalMaxOn`,
  `satisfiesAffineKKT_of_isMaxOn`, `gradCoord_eq_of_isMaxOn_simplex`.
- `Papers.arxiv_2112_14943.yanPengSec3Poly`, `yanPengSec3Poly_def`,
  `yanPengSec3Poly_le_two_div_twentyFive`, `yanPengSec3Poly_opt_eq`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2112.14943v1`):

-  (Section 2.1, lines 145–161): `gradCoord`, `SatisfiesAffineKKT`,
  `IsAffineConstraint`, `isAffineConstraint_iff_affineMap`, `satisfiesAffineKKT_of_isLocalMaxOn`,
  `satisfiesAffineKKT_of_isMaxOn`, `gradCoord_eq_of_isMaxOn_simplex`.
-  (Section 3.1, lines 309–358): `yanPengSec3Poly`,
  `yanPengSec3Poly_le_two_div_twentyFive`, `yanPengSec3Poly_opt_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_14943

open Optimization

/-! ### 1. Karush–Kuhn–Tucker conditions under affine inequality constraints -/

/-- Coordinate gradient of `f : (Fin n → ℝ) → ℝ` at `x`, whose `i`-th entry is the partial
derivative along the `i`-th coordinate axis. -/
noncomputable def gradCoord {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ deriv (fun t ↦ f (Function.update x i t)) (x i)

theorem gradCoord_def {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    gradCoord f x = fun i ↦ deriv (fun t ↦ f (Function.update x i t)) (x i) := by rfl

@[simp, grind =] theorem gradCoord_apply {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (i : Fin n) : gradCoord f x i = deriv (fun t ↦ f (Function.update x i t)) (x i) := by rfl

/-- First-order Karush–Kuhn–Tucker stationarity, dual nonnegativity, and complementary slackness
conditions at `xStar` for maximizing `f` subject to `g i x ≤ 0`. -/
def SatisfiesAffineKKT {n m : ℕ} (f : (Fin n → ℝ) → ℝ) (g : Fin m → (Fin n → ℝ) → ℝ)
    (xStar : Fin n → ℝ) : Prop :=
  ∃ lam : Fin m → ℝ, gradCoord f xStar = (∑ i : Fin m, lam i • gradCoord (g i) xStar) ∧
    (∀ i, 0 ≤ lam i) ∧ ∀ i, lam i * g i xStar = 0

theorem satisfiesAffineKKT_def {n m : ℕ} (f : (Fin n → ℝ) → ℝ)
    (g : Fin m → (Fin n → ℝ) → ℝ) (xStar : Fin n → ℝ) :
    SatisfiesAffineKKT f g xStar = ∃ lam : Fin m → ℝ,
      gradCoord f xStar = (∑ i : Fin m, lam i • gradCoord (g i) xStar) ∧
        (∀ i, 0 ≤ lam i) ∧ ∀ i, lam i * g i xStar = 0 := by rfl

@[simp, grind =] theorem satisfiesAffineKKT_iff {n m : ℕ} (f : (Fin n → ℝ) → ℝ)
    (g : Fin m → (Fin n → ℝ) → ℝ) (xStar : Fin n → ℝ) :
    SatisfiesAffineKKT f g xStar ↔ ∃ lam : Fin m → ℝ,
      gradCoord f xStar = (∑ i : Fin m, lam i • gradCoord (g i) xStar) ∧
        (∀ i, 0 ≤ lam i) ∧ ∀ i, lam i * g i xStar = 0 := by rfl

/-- Predicate expressing that `h : (Fin n → ℝ) → ℝ` is an affine scalar function
`x ↦ (∑ j, a j * x j) + b`. -/
def IsAffineConstraint {n : ℕ} (h : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ (a : Fin n → ℝ) (b : ℝ), ∀ x, h x = (∑ j : Fin n, a j * x j) + b

theorem isAffineConstraint_def {n : ℕ} (h : (Fin n → ℝ) → ℝ) :
    IsAffineConstraint h =
      ∃ (a : Fin n → ℝ) (b : ℝ), ∀ x, h x = (∑ j : Fin n, a j * x j) + b := by
  rfl

@[simp, grind =] theorem isAffineConstraint_iff {n : ℕ} (h : (Fin n → ℝ) → ℝ) :
    IsAffineConstraint h ↔
      ∃ (a : Fin n → ℝ) (b : ℝ), ∀ x, h x = (∑ j : Fin n, a j * x j) + b := by
  rfl

/-- Characterization of `IsAffineConstraint` via bundled real affine maps `(Fin n → ℝ) →ᵃ[ℝ] ℝ`. -/
theorem isAffineConstraint_iff_affineMap {n : ℕ} (h : (Fin n → ℝ) → ℝ) :
    IsAffineConstraint h ↔ ∃ φ : (Fin n → ℝ) →ᵃ[ℝ] ℝ, ∀ x, h x = φ x := by
  constructor
  · rintro ⟨a, b, hab⟩
    let L : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ ∑ j : Fin n, a j * x j
        map_add' := fun x y ↦ by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c x ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring }
    exact ⟨L.toAffineMap + AffineMap.const ℝ (Fin n → ℝ) b, fun x ↦ by simp [L, hab x]⟩
  · rintro ⟨φ, hφ⟩
    refine ⟨fun j ↦ φ.linear (Pi.single j 1), φ 0, fun x ↦ ?_⟩
    have hx : x = ∑ j : Fin n, x j • (Pi.single j (1 : ℝ) : Fin n → ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    have hlin : φ x = φ.linear x + φ 0 := by simpa using φ.map_vadd (0 : Fin n → ℝ) x
    rw [hφ x, hlin]; congr 1; conv_lhs => rw [hx]
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

private lemma update_eq_add_smul_single {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    Function.update x i t = x + (t - x i) • (Pi.single i (1 : ℝ) : Fin n → ℝ) := by
  ext j; by_cases hji : j = i
  · subst hji; simp
  · simp [Function.update_of_ne hji, Pi.single_eq_of_ne hji]

private lemma hasDerivAt_update {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun t : ℝ ↦ Function.update x i t) (Pi.single i (1 : ℝ) : Fin n → ℝ) (x i) := by
  let e : Fin n → ℝ := Pi.single i (1 : ℝ)
  have hsub : HasDerivAt (fun t : ℝ ↦ t - x i) 1 (x i) := (hasDerivAt_id (x i)).sub_const (x i)
  have hadd : HasDerivAt (fun t : ℝ ↦ x + (t - x i) • e) e (x i) := by
    simpa only [one_smul] using (hsub.smul_const e).const_add x
  simpa only [e, ← update_eq_add_smul_single] using hadd

private lemma gradCoord_apply_eq_fderiv_single {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (i : Fin n) :
    gradCoord f x i = fderiv ℝ f x (Pi.single i 1) := by
  rw [gradCoord_apply]
  have hf' : HasFDerivAt f (fderiv ℝ f x) (Function.update x i (x i)) := by
    simpa only [Function.update_eq_self] using hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt (x i) (hasDerivAt_update x i)).deriv

private lemma gradCoord_affine {n : ℕ} (a : Fin n → ℝ) (b : ℝ) (x : Fin n → ℝ) :
    gradCoord (fun y : Fin n → ℝ ↦ (∑ j : Fin n, a j * y j) + b) x = a := by
  ext i
  let L : StrongDual ℝ (Fin n → ℝ) := ∑ j : Fin n, a j • ContinuousLinearMap.proj j
  have hL : ∀ y : Fin n → ℝ, (∑ j : Fin n, a j * y j) + b = L y + b := fun y ↦ by simp [L]
  have hfderiv : HasFDerivAt (fun y : Fin n → ℝ ↦ (∑ j : Fin n, a j * y j) + b) L x := by
    simpa only [← hL] using (L.hasFDerivAt (x := x)).add_const b
  rw [gradCoord_apply_eq_fderiv_single hfderiv.differentiableAt i, hfderiv.fderiv]
  simp [L, Pi.single_apply]

private lemma nonpos_of_hasDerivAt_eventually_le {φ : ℝ → ℝ} {L : ℝ}
    (hderiv : HasDerivAt φ L 0) (hle : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), φ t ≤ φ 0) :
    L ≤ 0 := by
  have hslope : Filter.Tendsto (slope φ 0) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds L) :=
    hderiv.tendsto_slope.mono_left (nhdsWithin_mono 0 fun t (ht : 0 < t) ↦ ne_of_gt ht)
  have hneg : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), slope φ 0 t ≤ 0 := by
    filter_upwards [hle, self_mem_nhdsWithin] with t hφt (ht : 0 < t)
    rw [slope_def_field, sub_zero]; exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hφt) ht.le
  exact le_of_tendsto hslope hneg

/-- Any local maximizer `xStar` of a function `f` differentiable at `xStar` subject to finitely
many affine inequality constraints `g i x ≤ 0` satisfies the Karush–Kuhn–Tucker conditions. -/
theorem satisfiesAffineKKT_of_isLocalMaxOn {n m : ℕ} {f : (Fin n → ℝ) → ℝ}
    {g : Fin m → (Fin n → ℝ) → ℝ} {xStar : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f xStar) (hg : ∀ i, IsAffineConstraint (g i))
    (hfeas : ∀ i, g i xStar ≤ 0) (hmax : IsLocalMaxOn f {x | ∀ i, g i x ≤ 0} xStar) :
    SatisfiesAffineKKT f g xStar := by
  classical
  choose a b hab using hg
  let I := {i : Fin m // g i xStar = 0}
  let L : Fin m → StrongDual ℝ (Fin n → ℝ) :=
    fun i ↦ ∑ j : Fin n, a i j • ContinuousLinearMap.proj j
  have hL_eval : ∀ (i : Fin m) (d : Fin n → ℝ), L i d = ∑ j : Fin n, a i j * d j :=
    fun i d ↦ by simp [L]
  have hg_line : ∀ (i : Fin m) (t : ℝ) (d : Fin n → ℝ),
      g i (xStar + t • d) = g i xStar + t * L i d := fun i t d ↦ by
    rw [hab i (xStar + t • d), hab i xStar, hL_eval]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    have hmul : ∑ j : Fin n, a i j * (t * d j) = t * ∑ j : Fin n, a i j * d j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  let fk : I → StrongDual ℝ (Fin n → ℝ) := fun k ↦ -L k.1
  let gDual : StrongDual ℝ (Fin n → ℝ) := -fderiv ℝ f xStar
  have hfarkas : ∀ d : Fin n → ℝ, (∀ k : I, 0 ≤ fk k d) → 0 ≤ gDual d := by
    intro d hd
    have hdir_feas : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        xStar + t • d ∈ {x | ∀ i, g i x ≤ 0} := by
      change ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ i, g i (xStar + t • d) ≤ 0
      rw [Filter.eventually_all]; intro i
      by_cases hi : g i xStar = 0
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        have hLd : L i d ≤ 0 := by
          simpa only [fk, FunLike.coe_neg, Pi.neg_apply, Left.nonneg_neg_iff] using hd ⟨i, hi⟩
        rw [hg_line, hi, zero_add]; exact mul_nonpos_of_nonneg_of_nonpos ht.le hLd
      · have hcont : Continuous fun t : ℝ ↦ g i (xStar + t • d) := by
          simp_rw [hg_line]; exact continuous_const.add (continuous_id.mul continuous_const)
        have h0 : g i (xStar + (0 : ℝ) • d) < 0 := by simpa using lt_of_le_of_ne (hfeas i) hi
        exact ((hcont.tendsto 0 |>.eventually (gt_mem_nhds h0)).filter_mono
          nhdsWithin_le_nhds).mono fun _ ht ↦ ht.le
    have hcurve_cont : Continuous fun t : ℝ ↦ xStar + t • d :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hcurve_nhds : ∀ᶠ t in nhds (0 : ℝ),
        (∀ i, g i (xStar + t • d) ≤ 0) → f (xStar + t • d) ≤ f xStar :=
      (by simpa using hcurve_cont.tendsto 0 :
        Filter.Tendsto (fun t : ℝ ↦ xStar + t • d) (nhds 0) (nhds xStar)).eventually
        (eventually_nhdsWithin_iff.mp hmax)
    have hle : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), f (xStar + t • d) ≤ f xStar := by
      filter_upwards [hcurve_nhds.filter_mono nhdsWithin_le_nhds, hdir_feas] with t h1 h2
      exact h1 h2
    have hderiv_curve : HasDerivAt (fun t : ℝ ↦ xStar + t • d) d 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add xStar
    have hf0 : HasFDerivAt f (fderiv ℝ f xStar) (xStar + (0 : ℝ) • d) := by
      simpa using hf.hasFDerivAt
    have hfd_le : fderiv ℝ f xStar d ≤ 0 := nonpos_of_hasDerivAt_eventually_le
      (by simpa using hf0.comp_hasDerivAt 0 hderiv_curve) (by simpa using hle)
    simpa [gDual] using hfd_le
  obtain ⟨c, hc_nonneg, hc_sum⟩ := exists_nonneg_sum_smul_eq_of_forall_nonneg fk gDual hfarkas
  let lam : Fin m → ℝ := fun i ↦ if hi : g i xStar = 0 then c ⟨i, hi⟩ else 0
  refine ⟨lam, ?_, ?_, ?_⟩
  · ext j; rw [gradCoord_apply_eq_fderiv_single hf j]
    have heval : (∑ k : I, c k * L k.1 (Pi.single j 1)) = fderiv ℝ f xStar (Pi.single j 1) := by
      simpa [fk, gDual, mul_neg, Finset.sum_neg_distrib] using
        congr_arg Neg.neg (ContinuousLinearMap.ext_iff.mp hc_sum (Pi.single j 1))
    rw [← heval]
    have hgrad_g : ∀ i : Fin m, gradCoord (g i) xStar j = L i (Pi.single j 1) := fun i ↦ by
      rw [funext (hab i), gradCoord_affine, hL_eval]; simp [Pi.single_apply]
    have hbij : (∑ k ∈ (Finset.univ : Finset I), c k * L k.1 (Pi.single j 1)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g i xStar = 0), lam i * L i (Pi.single j 1) :=
      Finset.sum_bij (fun (k : I) _ ↦ k.1)
        (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun i hi ↦ ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
        (fun k _ ↦ by simp [lam, k.2])
    have hsup : (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g i xStar = 0),
        lam i * L i (Pi.single j 1)) = ∑ i : Fin m, lam i * L i (Pi.single j 1) :=
      Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ by
        have hne : g i xStar ≠ 0 := fun h0 ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
        simp [lam, hne]
    have hsum_eq : (∑ k : I, c k * L k.1 (Pi.single j 1)) =
        ∑ i : Fin m, lam i * gradCoord (g i) xStar j := by
      simp_rw [hgrad_g]; exact hbij.trans hsup
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hsum_eq
  · intro i; dsimp only [lam]; split_ifs with hi
    · exact hc_nonneg ⟨i, hi⟩
    · exact le_rfl
  · intro i; dsimp only [lam]; split_ifs with hi
    · rw [hi, mul_zero]
    · rw [zero_mul]

/-- Any global maximizer `xStar` of a differentiable function `f` subject to finitely many affine
inequality constraints `g i x ≤ 0` satisfies the Karush–Kuhn–Tucker conditions. -/
theorem satisfiesAffineKKT_of_isMaxOn {n m : ℕ} {f : (Fin n → ℝ) → ℝ}
    {g : Fin m → (Fin n → ℝ) → ℝ} {xStar : Fin n → ℝ}
    (hf : Differentiable ℝ f) (hg : ∀ i, IsAffineConstraint (g i))
    (hfeas : ∀ i, g i xStar ≤ 0) (hmax : IsMaxOn f {x | ∀ i, g i x ≤ 0} xStar) :
    SatisfiesAffineKKT f g xStar :=
  satisfiesAffineKKT_of_isLocalMaxOn (hf xStar) hg hfeas hmax.isLocalMaxOn

/-- At any global maximizer `xStar` of a differentiable function `f` on the standard simplex
`{x : Fin n → ℝ | (∀ k, 0 ≤ x k) ∧ ∑ k, x k = 1}`, any two strictly positive coordinates have
equal partial derivatives. -/
theorem gradCoord_eq_of_isMaxOn_simplex {n : ℕ} {f : (Fin n → ℝ) → ℝ} {xStar : Fin n → ℝ}
    {i j : Fin n} (hf : Differentiable ℝ f)
    (hxStar : xStar ∈ {x : Fin n → ℝ | (∀ k, 0 ≤ x k) ∧ ∑ k, x k = 1})
    (hmax : IsMaxOn f {x : Fin n → ℝ | (∀ k, 0 ≤ x k) ∧ ∑ k, x k = 1} xStar)
    (hi : 0 < xStar i) (hj : 0 < xStar j) :
    gradCoord f xStar i = gradCoord f xStar j := by
  let g : Fin (n + 2) → (Fin n → ℝ) → ℝ := Fin.addCases (fun k x ↦ -x k)
    (fun r x ↦ if r = 0 then (∑ k : Fin n, x k) - 1 else 1 - ∑ k : Fin n, x k)
  have hg_aff : ∀ m : Fin (n + 2), IsAffineConstraint (g m) := by
    refine Fin.addCases (fun k ↦ ⟨(Pi.single k (-1 : ℝ) : Fin n → ℝ), 0, fun x ↦ ?_⟩) (fun r ↦ ?_)
    · simp [g, Pi.single_apply]
    · fin_cases r
      · exact ⟨fun _ ↦ 1, -1, fun x ↦ by simp [g, sub_eq_add_neg]⟩
      · exact ⟨fun _ ↦ -1, 1, fun x ↦ by simp [g]; ring⟩
  have hset : {x : Fin n → ℝ | ∀ m, g m x ≤ 0} =
      {x : Fin n → ℝ | (∀ k, 0 ≤ x k) ∧ ∑ k, x k = 1} := by
    ext x; simp only [Set.mem_ofPred_eq, Fin.forall_fin_add, Fin.forall_fin_two]
    have h0 : g (Fin.natAdd n 0) x = (∑ k : Fin n, x k) - 1 := by simp [g]
    have h1 : g (Fin.natAdd n 1) x = 1 - ∑ k : Fin n, x k := by simp [g]
    have hc : ∀ k : Fin n, g (Fin.castAdd 2 k) x = -x k := fun k ↦ by simp [g]
    simp only [hc, h0, h1]
    exact ⟨fun ⟨hneg, hle1, hge1⟩ ↦ ⟨fun k ↦ by linarith [hneg k], by linarith⟩,
      fun ⟨hnonneg, hsum⟩ ↦ ⟨fun k ↦ by linarith [hnonneg k], by linarith, by linarith⟩⟩
  have hfeas : ∀ m : Fin (n + 2), g m xStar ≤ 0 := by
    have hx' : xStar ∈ {x : Fin n → ℝ | ∀ m, g m x ≤ 0} := hset.symm ▸ hxStar
    exact hx'
  obtain ⟨lam, hstat, _, hcomp⟩ :=
    satisfiesAffineKKT_of_isMaxOn hf hg_aff hfeas (hset.symm ▸ hmax)
  have hlam_i : lam (Fin.castAdd 2 i) = 0 := by
    have hci := hcomp (Fin.castAdd 2 i); simp only [g, Fin.addCases_left] at hci; nlinarith
  have hlam_j : lam (Fin.castAdd 2 j) = 0 := by
    have hcj := hcomp (Fin.castAdd 2 j); simp only [g, Fin.addCases_left] at hcj; nlinarith
  have hcoord : ∀ k : Fin n, gradCoord f xStar k =
      -lam (Fin.castAdd 2 k) + lam (Fin.natAdd n 0) - lam (Fin.natAdd n 1) := by
    intro k; have hk := congr_fun hstat k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hk
    rw [hk, Fin.sum_univ_add, Fin.sum_univ_two]
    have hneg_grad : ∀ r : Fin n, gradCoord (g (Fin.castAdd 2 r)) xStar k =
        if r = k then -1 else 0 := fun r ↦ by
      let er : Fin n → ℝ := Pi.single r (-1 : ℝ)
      have hgr : g (Fin.castAdd 2 r) = fun x : Fin n → ℝ ↦ (∑ l : Fin n, er l * x l) + 0 := by
        ext x; simp [g, er, Pi.single_apply]
      rw [hgr, gradCoord_affine]; by_cases hrk : r = k
      · subst hrk; simp [er]
      · simp [er, hrk]
    have hpos0 : gradCoord (g (Fin.natAdd n 0)) xStar k = 1 := by
      have hg0 : g (Fin.natAdd n 0) = fun x : Fin n → ℝ ↦ (∑ l : Fin n, (1 : ℝ) * x l) + (-1) := by
        ext x; simp [g, sub_eq_add_neg]
      rw [hg0, gradCoord_affine]
    have hpos1 : gradCoord (g (Fin.natAdd n 1)) xStar k = -1 := by
      have hg1 : g (Fin.natAdd n 1) = fun x : Fin n → ℝ ↦ (∑ l : Fin n, (-1 : ℝ) * x l) + 1 := by
        ext x; simp [g]; ring
      rw [hg1, gradCoord_affine]
    simp_rw [hneg_grad, hpos0, hpos1]; simp; ring
  rw [hcoord i, hcoord j, hlam_i, hlam_j]

/-! ### 2. Section 3.1 four-simplex cubic polynomial bound -/

/-- Four-variable homogeneous cubic polynomial `λ(a, b, c, d)` bounding the reduced subgraph
Lagrangian on the `4`-simplex in Section 3.1. -/
noncomputable def yanPengSec3Poly (a b c d : ℝ) : ℝ :=
  (a ^ 2 / 4 + a * b + b ^ 2 / 2) * c + (a + b) * c * d + c ^ 2 * d / 2 + a ^ 2 * b / 4

theorem yanPengSec3Poly_def (a b c d : ℝ) :
    yanPengSec3Poly a b c d =
      (a ^ 2 / 4 + a * b + b ^ 2 / 2) * c + (a + b) * c * d + c ^ 2 * d / 2 + a ^ 2 * b / 4 := by
  rfl

private lemma isCompact_fin_simplex (n : ℕ) :
    IsCompact {x : Fin n → ℝ | (∀ k, 0 ≤ x k) ∧ ∑ k, x k = 1} := by
  have hsub : {x : Fin n → ℝ | (∀ k, 0 ≤ x k) ∧ ∑ k, x k = 1} ⊆
      Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1 := fun x ⟨h0, hsum⟩ k _ ↦
    ⟨h0 k, hsum ▸ Finset.single_le_sum (fun j _ ↦ h0 j) (Finset.mem_univ k)⟩
  have heq : {x : Fin n → ℝ | (∀ k, 0 ≤ x k) ∧ ∑ k, x k = 1} =
      (⋂ k : Fin n, {x : Fin n → ℝ | 0 ≤ x k}) ∩ {x : Fin n → ℝ | ∑ k, x k = 1} := by ext x; simp
  have hclosed : IsClosed {x : Fin n → ℝ | (∀ k, 0 ≤ x k) ∧ ∑ k, x k = 1} := by
    rw [heq]
    exact (isClosed_iInter fun k ↦ isClosed_le continuous_const (continuous_apply k)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hclosed hsub

private lemma yanPengSec3Poly_differentiable :
    Differentiable ℝ (fun x : Fin 4 → ℝ ↦ yanPengSec3Poly (x 0) (x 1) (x 2) (x 3)) := by
  simp_rw [yanPengSec3Poly_def]; fun_prop

private lemma deriv_quad_aux (c₂ c₁ c₀ t : ℝ) :
    deriv (fun s : ℝ ↦ c₂ * s ^ 2 + c₁ * s + c₀) t = 2 * c₂ * t + c₁ := by
  have h21 := ((hasDerivAt_pow 2 t).const_mul c₂).add ((hasDerivAt_id t).const_mul c₁)
  have hfn : (fun s : ℝ ↦ c₂ * s ^ 2 + c₁ * s + c₀) =
      ((fun s ↦ c₂ * s ^ 2) + (fun s ↦ c₁ * id s) + fun _ ↦ c₀) := by ext s; simp [Pi.add_apply]
  have hd : c₂ * (↑2 * t ^ (2 - 1)) + c₁ * 1 = 2 * c₂ * t + c₁ := by norm_num; ring
  rw [hfn, ← hd]; exact (h21.add_const c₀).deriv

private lemma gradCoord_yanPengSec3Poly_0 (x : Fin 4 → ℝ) :
    gradCoord (fun y : Fin 4 → ℝ ↦ yanPengSec3Poly (y 0) (y 1) (y 2) (y 3)) x 0 =
      (x 0 / 2 + x 1) * x 2 + x 2 * x 3 + x 0 * x 1 / 2 := by
  rw [gradCoord_apply, show (fun t : ℝ ↦ yanPengSec3Poly (Function.update x 0 t 0)
      (Function.update x 0 t 1) (Function.update x 0 t 2) (Function.update x 0 t 3)) =
      fun t ↦ (x 2 / 4 + x 1 / 4) * t ^ 2 + (x 1 * x 2 + x 2 * x 3) * t +
        (x 1 ^ 2 * x 2 / 2 + x 1 * x 2 * x 3 + x 2 ^ 2 * x 3 / 2) by
    ext t; simp [yanPengSec3Poly_def]; ring, deriv_quad_aux]; ring

private lemma gradCoord_yanPengSec3Poly_1 (x : Fin 4 → ℝ) :
    gradCoord (fun y : Fin 4 → ℝ ↦ yanPengSec3Poly (y 0) (y 1) (y 2) (y 3)) x 1 =
      (x 0 + x 1) * x 2 + x 2 * x 3 + x 0 ^ 2 / 4 := by
  rw [gradCoord_apply, show (fun t : ℝ ↦ yanPengSec3Poly (Function.update x 1 t 0)
      (Function.update x 1 t 1) (Function.update x 1 t 2) (Function.update x 1 t 3)) =
      fun t ↦ (x 2 / 2) * t ^ 2 + (x 0 * x 2 + x 2 * x 3 + x 0 ^ 2 / 4) * t +
        (x 0 ^ 2 * x 2 / 4 + x 0 * x 2 * x 3 + x 2 ^ 2 * x 3 / 2) by
    ext t; simp [yanPengSec3Poly_def]; ring, deriv_quad_aux]; ring

private lemma gradCoord_yanPengSec3Poly_2 (x : Fin 4 → ℝ) :
    gradCoord (fun y : Fin 4 → ℝ ↦ yanPengSec3Poly (y 0) (y 1) (y 2) (y 3)) x 2 =
      x 0 ^ 2 / 4 + x 0 * x 1 + x 1 ^ 2 / 2 + (x 0 + x 1) * x 3 + x 2 * x 3 := by
  rw [gradCoord_apply, show (fun t : ℝ ↦ yanPengSec3Poly (Function.update x 2 t 0)
      (Function.update x 2 t 1) (Function.update x 2 t 2) (Function.update x 2 t 3)) =
      fun t ↦ (x 3 / 2) * t ^ 2 +
        (x 0 ^ 2 / 4 + x 0 * x 1 + x 1 ^ 2 / 2 + (x 0 + x 1) * x 3) * t + (x 0 ^ 2 * x 1 / 4) by
    ext t; simp [yanPengSec3Poly_def]; ring, deriv_quad_aux]; ring

private lemma gradCoord_yanPengSec3Poly_3 (x : Fin 4 → ℝ) :
    gradCoord (fun y : Fin 4 → ℝ ↦ yanPengSec3Poly (y 0) (y 1) (y 2) (y 3)) x 3 =
      (x 0 + x 1) * x 2 + x 2 ^ 2 / 2 := by
  rw [gradCoord_apply, show (fun t : ℝ ↦ yanPengSec3Poly (Function.update x 3 t 0)
      (Function.update x 3 t 1) (Function.update x 3 t 2) (Function.update x 3 t 3)) =
      fun t ↦ 0 * t ^ 2 + ((x 0 + x 1) * x 2 + x 2 ^ 2 / 2) * t +
        ((x 0 ^ 2 / 4 + x 0 * x 1 + x 1 ^ 2 / 2) * x 2 + x 0 ^ 2 * x 1 / 4) by
    ext t; simp [yanPengSec3Poly_def]; ring, deriv_quad_aux]; ring

private lemma sq_mul_le_four_div_twentySeven {x y : ℝ} (hx : 0 ≤ x) (hxy : x + y ≤ 1) :
    x ^ 2 * y ≤ 4 / 27 := by
  nlinarith [mul_nonneg (sq_nonneg (x - 2 / 3)) (show 0 ≤ x + 1 / 3 by linarith),
    mul_nonneg (sq_nonneg x) (show 0 ≤ 1 - x - y by linarith)]

private lemma yanPengSec3Poly_kkt_cases {aS bS cS dS : ℝ}
    (haS : 0 ≤ aS) (hbS : 0 ≤ bS) (hcS : 0 ≤ cS) (hdS : 0 ≤ dS) (hsumS : aS + bS + cS + dS = 1)
    (hb0_imp : bS = 0 → yanPengSec3Poly 0 aS cS dS ≤ yanPengSec3Poly aS bS cS dS)
    (h01 : 0 < aS → 0 < bS →
      (aS / 2 + bS) * cS + cS * dS + aS * bS / 2 = (aS + bS) * cS + cS * dS + aS ^ 2 / 4)
    (h12 : 0 < bS → 0 < cS →
      (aS + bS) * cS + cS * dS + aS ^ 2 / 4 =
        aS ^ 2 / 4 + aS * bS + bS ^ 2 / 2 + (aS + bS) * dS + cS * dS)
    (h13 : 0 < bS → 0 < dS →
      (aS + bS) * cS + cS * dS + aS ^ 2 / 4 = (aS + bS) * cS + cS ^ 2 / 2) :
    yanPengSec3Poly aS bS cS dS ≤ 2 / 25 := by
  by_cases hc0 : cS = 0
  · rw [yanPengSec3Poly_def, hc0]
    linarith [sq_mul_le_four_div_twentySeven haS (by linarith : aS + bS ≤ 1)]
  have hc_pos : 0 < cS := lt_of_le_of_ne hcS (Ne.symm hc0)
  by_cases ha0 : aS = 0
  · by_cases hb0 : bS = 0
    · rw [yanPengSec3Poly_def, ha0, hb0]
      linarith [sq_mul_le_four_div_twentySeven hcS (by linarith : cS + dS ≤ 1)]
    have hb_pos : 0 < bS := lt_of_le_of_ne hbS (Ne.symm hb0)
    by_cases hd0 : dS = 0
    · rw [yanPengSec3Poly_def, ha0, hd0]
      linarith [sq_mul_le_four_div_twentySeven hbS (by linarith : bS + cS ≤ 1)]
    have hd_pos : 0 < dS := lt_of_le_of_ne hdS (Ne.symm hd0)
    have e13 := h13 hb_pos hd_pos; have e12 := h12 hb_pos hc_pos
    rw [ha0] at e13 e12
    have hcd : cS = 2 * dS := by nlinarith [e13, hc_pos]
    have hbd : bS = 2 * dS := by nlinarith [e12, hcd, hb_pos]
    have hd_val : dS = 1 / 5 := by linarith [hsumS, ha0, hbd, hcd]
    rw [yanPengSec3Poly_def, ha0, hbd, hcd, hd_val]; norm_num
  have ha_pos : 0 < aS := lt_of_le_of_ne haS (Ne.symm ha0)
  by_cases hb0 : bS = 0
  · exfalso; have hy_le := hb0_imp hb0
    rw [yanPengSec3Poly_def, yanPengSec3Poly_def, hb0] at hy_le
    linarith [mul_pos (sq_pos_of_pos ha_pos) hc_pos]
  have hb_pos : 0 < bS := lt_of_le_of_ne hbS (Ne.symm hb0)
  have habc : aS = 2 * bS - 2 * cS := by nlinarith [h01 ha_pos hb_pos, ha_pos]
  by_cases hd0 : dS = 0
  · have hc_eq : cS = 3 * bS - 1 := by linarith [hsumS, habc, hd0]
    have ha_eq : aS = 2 - 4 * bS := by linarith [habc, hc_eq]
    have hb_hi : 0 ≤ 1 / 2 - bS := by linarith [haS, ha_eq]
    rw [yanPengSec3Poly_def, ha_eq, hc_eq, hd0]
    have hsos : 2 / 25 -
        (((2 - 4 * bS) ^ 2 / 4 + (2 - 4 * bS) * bS + bS ^ 2 / 2) * (3 * bS - 1) +
        ((2 - 4 * bS) + bS) * (3 * bS - 1) * 0 + (3 * bS - 1) ^ 2 * 0 / 2 +
        (2 - 4 * bS) ^ 2 * bS / 4) = (11 / 2) * (1 / 2 - bS) * (bS - 13 / 30) ^ 2 +
        (179 / 60) * (bS - 4651 / 10740) ^ 2 + 159659 / 38664000 := by ring
    have hpos : 0 ≤ (11 / 2) * (1 / 2 - bS) * (bS - 13 / 30) ^ 2 +
        (179 / 60) * (bS - 4651 / 10740) ^ 2 + 159659 / 38664000 := by positivity
    linarith
  · exfalso
    have hd_pos : 0 < dS := lt_of_le_of_ne hdS (Ne.symm hd0)
    have e13 := h13 hb_pos hd_pos; have e12 := h12 hb_pos hc_pos
    have hd_eq : dS = 1 - 3 * bS + cS := by linarith [hsumS, habc]
    have heqA : 3 * cS ^ 2 + (2 - 10 * bS) * cS + 2 * bS ^ 2 = 0 := by
      rw [habc, hd_eq] at e13; linarith
    have heqB : (8 * bS - 4) * cS = 13 * bS ^ 2 - 6 * bS := by
      rw [habc, hd_eq] at e12; linarith
    have hres : -3 * bS * (5 * bS - 2) * (9 * bS - 4) * (3 * bS - 2) = 0 := by
      linear_combination (8 * bS - 4) ^ 2 * heqA -
        (3 * (8 * bS - 4) * cS + 3 * (13 * bS ^ 2 - 6 * bS) +
          (2 - 10 * bS) * (8 * bS - 4)) * heqB
    rcases mul_eq_zero.mp hres with hres1 | h3b
    · rcases mul_eq_zero.mp hres1 with hres2 | h9b
      · rcases mul_eq_zero.mp hres2 with hb_zero | h5b
        · linarith [hb_pos, hb_zero]
        · have hb_val : bS = 2 / 5 := by linarith [h5b]
          rw [hb_val] at heqB habc; linarith [ha_pos, habc, heqB]
      · have hb_val : bS = 4 / 9 := by linarith [h9b]
        rw [hb_val] at heqB hd_eq; linarith [hd_pos, hd_eq, heqB]
    · have hb_val : bS = 2 / 3 := by linarith [h3b]
      rw [hb_val] at heqB habc; linarith [ha_pos, habc, heqB]

/-- Global upper bound `yanPengSec3Poly a b c d ≤ 2 / 25` on the standard `4`-simplex
`a, b, c, d ≥ 0` with `a + b + c + d = 1`. -/
theorem yanPengSec3Poly_le_two_div_twentyFive {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hsum : a + b + c + d = 1) :
    yanPengSec3Poly a b c d ≤ 2 / 25 := by
  let S : Set (Fin 4 → ℝ) := {x | (∀ k, 0 ≤ x k) ∧ ∑ k, x k = 1}
  let F : (Fin 4 → ℝ) → ℝ := fun x ↦ yanPengSec3Poly (x 0) (x 1) (x 2) (x 3)
  let x₀ : Fin 4 → ℝ := ![a, b, c, d]
  have hx₀ : x₀ ∈ S := ⟨fun k ↦ by fin_cases k <;> simp [x₀, ha, hb, hc, hd],
    by simp [x₀, Fin.sum_univ_four, hsum]⟩
  have hFx₀ : F x₀ = yanPengSec3Poly a b c d := by simp [F, x₀]
  have hDiff : Differentiable ℝ F := yanPengSec3Poly_differentiable
  obtain ⟨xStar, hxStar, hMax⟩ :=
    (isCompact_fin_simplex 4).exists_isMaxOn ⟨x₀, hx₀⟩ hDiff.continuous.continuousOn
  have hle_max : yanPengSec3Poly a b c d ≤ F xStar := hFx₀ ▸ hMax hx₀
  refine hle_max.trans ?_
  have hsumS : xStar 0 + xStar 1 + xStar 2 + xStar 3 = 1 := by
    have hs := hxStar.2; rwa [Fin.sum_univ_four] at hs
  refine yanPengSec3Poly_kkt_cases (hxStar.1 0) (hxStar.1 1) (hxStar.1 2) (hxStar.1 3) hsumS
    (fun hb0 ↦ ?_) (fun h0 h1 ↦ ?_) (fun h1 h2 ↦ ?_) (fun h1 h3 ↦ ?_)
  · let y : Fin 4 → ℝ := ![0, xStar 0, xStar 2, xStar 3]
    have hy : y ∈ S := by
      refine ⟨fun k ↦ by fin_cases k <;> simp [y, hxStar.1], ?_⟩
      have hsy : ∑ k : Fin 4, y k = xStar 0 + xStar 2 + xStar 3 := by simp [y, Fin.sum_univ_four]
      rw [hsy]; linarith [hsumS, hb0]
    have hFy : F y = yanPengSec3Poly 0 (xStar 0) (xStar 2) (xStar 3) := by simp [F, y]
    exact hFy ▸ hMax hy
  · have h := gradCoord_eq_of_isMaxOn_simplex hDiff hxStar hMax (i := 0) (j := 1) h0 h1
    rwa [gradCoord_yanPengSec3Poly_0, gradCoord_yanPengSec3Poly_1] at h
  · have h := gradCoord_eq_of_isMaxOn_simplex hDiff hxStar hMax (i := 1) (j := 2) h1 h2
    rwa [gradCoord_yanPengSec3Poly_1, gradCoord_yanPengSec3Poly_2] at h
  · have h := gradCoord_eq_of_isMaxOn_simplex hDiff hxStar hMax (i := 1) (j := 3) h1 h3
    rwa [gradCoord_yanPengSec3Poly_1, gradCoord_yanPengSec3Poly_3] at h

/-- Evaluation of `yanPengSec3Poly` at the optimal boundary vector `(0, 2 / 5, 2 / 5, 1 / 5)`. -/
theorem yanPengSec3Poly_opt_eq : yanPengSec3Poly 0 (2 / 5) (2 / 5) (1 / 5) = 2 / 25 := by
  rw [yanPengSec3Poly_def]; norm_num

end Papers.arxiv_2112_14943
