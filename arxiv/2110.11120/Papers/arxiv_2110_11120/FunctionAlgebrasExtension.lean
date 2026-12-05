module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: María Cueto-Avellaneda, Daisuke Hirota,
   Takeshi Miura, Antonio M. Peralta, "Exploring new solutions to Tingley's problem for function
   algebras", arXiv:2110.11120, https://arxiv.org/abs/2110.11120. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Affine.MazurUlam
public import Papers.arxiv_2110_11120.FunctionAlgebras

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Tingley's Problem for Function Algebras: Extension Theorem (`arXiv:2110.11120`, Section 2)

Formalization of Lemmas 2.12–2.17 (`\ref{lem11}`–`\ref{lem18}`), the weighted composition
representation on `Ch(B)`, and the main extension theorem (`Theorem \ref{thm1}`) from Section 2
of Cueto-Avellaneda, Hirota, Miura, and Peralta (2021), *Exploring new solutions to Tingley's
problem for function algebras* (`arXiv:2110.11120`), proved entirely under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2110_11120

open scoped ZeroAtInfty

section FunctionAlgebrasPart2

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private noncomputable def circleSmulSphereExt {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)}
    (lam : Circle) (f : Metric.sphere (0 : A) 1) : Metric.sphere (0 : A) 1 :=
  ⟨lam • (f : A), by
    rw [mem_sphere_zero_iff_norm, Circle.smul_def, norm_smul, Circle.norm_coe, one_mul]
    exact norm_eq_of_mem_sphere f⟩

private lemma circleSmulSphereExt_apply {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)}
    (lam : Circle) (f : Metric.sphere (0 : A) 1) (x : X) :
    ((circleSmulSphereExt lam f : A) : C₀(X, ℂ)) x =
      (lam : ℂ) * ((f : A) : C₀(X, ℂ)) x := by
  change ((lam : ℂ) • ((f : A) : C₀(X, ℂ))) x = _
  rw [smul_apply, smul_eq_mul]

private lemma norm_eval_le_one_ext {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)}
    (f : Metric.sphere (0 : A) 1) (x : X) :
    ‖((f : A) : C₀(X, ℂ)) x‖ ≤ 1 := by
  calc ‖((f : A) : C₀(X, ℂ)) x‖ ≤ ‖((f : A) : C₀(X, ℂ))‖ :=
        ZeroAtInftyContinuousMap.norm_coe_le_norm _ x
    _ = ‖(f : A)‖ := rfl
    _ = 1 := norm_eq_of_mem_sphere f

private lemma nonempty_of_mem_sphere_ext {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)}
    (f : Metric.sphere (0 : A) 1) : Nonempty X := by
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  have hf0 : ((f : A) : C₀(X, ℂ)) = 0 := by ext x; exact False.elim (hemp.false x)
  have hnorm : ‖(f : A)‖ = 0 := by
    change ‖((f : A) : C₀(X, ℂ))‖ = 0
    rw [hf0, norm_zero]
  have h1 : (1 : ℝ) = 0 := (norm_eq_of_mem_sphere f).symm.trans hnorm
  norm_num at h1

private lemma sqrt_two_lt_two : Real.sqrt 2 < 2 := by
  have h2 : (2 : ℝ) = Real.sqrt 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h2]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma four_thirds_lt_sqrt_two : (4 : ℝ) / 3 < Real.sqrt 2 := by
  rw [show (4 : ℝ) / 3 = Real.sqrt ((4 / 3 : ℝ) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt_two_le_norm_sub_one_of_re_nonpos {lam : Circle}
    (hre : (lam : ℂ).re ≤ 0) :
    Real.sqrt 2 ≤ ‖(lam : ℂ) - 1‖ := by
  have h1 : (lam : ℂ).re * (lam : ℂ).re + (lam : ℂ).im * (lam : ℂ).im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, Circle.norm_coe]; norm_num
  have hsq : 2 ≤ ‖(lam : ℂ) - 1‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
    nlinarith
  rw [← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt hsq

/-- **Lemma 2.12** (`\ref{lem11}`): For distinct `y, y' ∈ Ch(B)` and any `μ, μ' ∈ 𝕋`, there exist
`u ∈ μ Q_y` and `v ∈ μ' Q_{y'}` such that `‖u - v‖ < √2`. -/
theorem lem11_exists_rotPeakingAt_dist_lt_sqrt_two [T2Space Y]
    {B : NonUnitalSubalgebra ℂ C₀(Y, ℂ)}
    (mu mu' : Circle) {y y' : Y} (hy : y ∈ choquetBoundary B) (hy' : y' ∈ choquetBoundary B)
    (hne : y ≠ y') :
    ∃ u ∈ rotPeakingAt B mu y, ∃ v ∈ rotPeakingAt B mu' y', dist u v < Real.sqrt 2 := by
  rcases t2_separation hne with ⟨O, O', hO, hO', hyO, hy'O', hdisj⟩
  rcases exists_peakingFunction_lt_of_isOpen (by norm_num : (0 : ℝ) < 1 / 3) hy hO hyO with
    ⟨u₀, hu₀peak, hu₀y, hu₀out⟩
  rcases exists_peakingFunction_lt_of_isOpen (by norm_num : (0 : ℝ) < 1 / 3) hy' hO' hy'O' with
    ⟨v₀, hv₀peak, hv₀y', hv₀out⟩
  rcases isPeakingFunction_iff.mp hu₀peak with ⟨hu₀B, hu₀norm, -, -⟩
  rcases isPeakingFunction_iff.mp hv₀peak with ⟨hv₀B, hv₀norm, -, -⟩
  let uSph : Metric.sphere (0 : B) 1 := ⟨⟨u₀, hu₀B⟩, hu₀norm⟩
  let vSph : Metric.sphere (0 : B) 1 := ⟨⟨v₀, hv₀B⟩, hv₀norm⟩
  let u : Metric.sphere (0 : B) 1 := circleSmulSphereExt mu uSph
  let v : Metric.sphere (0 : B) 1 := circleSmulSphereExt mu' vSph
  refine ⟨u, mem_rotPeakingAt_iff.mpr ⟨uSph, mem_peakingAt_iff.mpr ⟨hu₀peak, hu₀y⟩, rfl⟩,
    v, mem_rotPeakingAt_iff.mpr ⟨vSph, mem_peakingAt_iff.mpr ⟨hv₀peak, hv₀y'⟩, rfl⟩, ?_⟩
  rw [Subtype.dist_eq, dist_eq_norm]
  have hle43 : ‖((u : B) : C₀(Y, ℂ)) - ((v : B) : C₀(Y, ℂ))‖ ≤ (4 : ℝ) / 3 := by
    refine (ZeroAtInftyContinuousMap.norm_le (by norm_num)).mpr fun z => ?_
    rw [sub_apply, circleSmulSphereExt_apply, circleSmulSphereExt_apply]
    by_cases hzO : z ∈ O
    · have hzO' : z ∉ O' := Set.disjoint_left.mp hdisj hzO
      calc ‖(mu : ℂ) * u₀ z - (mu' : ℂ) * v₀ z‖
        _ ≤ ‖(mu : ℂ) * u₀ z‖ + ‖(mu' : ℂ) * v₀ z‖ := norm_sub_le _ _
        _ = ‖u₀ z‖ + ‖v₀ z‖ := by simp
        _ ≤ 1 + 1 / 3 := add_le_add ((ZeroAtInftyContinuousMap.norm_coe_le_norm u₀ z).trans
            hu₀norm.le) (hv₀out z hzO').le
        _ = 4 / 3 := by norm_num
    · calc ‖(mu : ℂ) * u₀ z - (mu' : ℂ) * v₀ z‖
        _ ≤ ‖(mu : ℂ) * u₀ z‖ + ‖(mu' : ℂ) * v₀ z‖ := norm_sub_le _ _
        _ = ‖u₀ z‖ + ‖v₀ z‖ := by simp
        _ ≤ 1 / 3 + 1 := add_le_add (hu₀out z hzO).le
            ((ZeroAtInftyContinuousMap.norm_coe_le_norm v₀ z).trans hv₀norm.le)
        _ = 4 / 3 := by norm_num
  exact hle43.trans_lt four_thirds_lt_sqrt_two

/-- **Lemma 2.13** (`\ref{lem12}`): `φ(-λ, x) = φ(λ, x)` for all `λ ∈ 𝕋` and `x ∈ Ch(A)`. -/
theorem lem12_valPointParam_neg [T2Space X] [T2Space Y]
    {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} {B : NonUnitalSubalgebra ℂ C₀(Y, ℂ)}
    (hA : IsUniformlyClosedFunctionAlgebra A) (hB : IsUniformlyClosedFunctionAlgebra B)
    (del : Metric.sphere (0 : A) 1 ≃ᵢ Metric.sphere (0 : B) 1)
    (lam : Circle) (x : choquetBoundary A) :
    valPointParam hA hB del (-lam) x = valPointParam hA hB del lam x := by
  by_contra hne
  have hne_val : (valPointParam hA hB del lam x).1 ≠ (valPointParam hA hB del (-lam) x).1 :=
    fun h => hne (Subtype.ext h.symm)
  rcases lem11_exists_rotPeakingAt_dist_lt_sqrt_two
    (valCircleParam hA hB del lam x) (valCircleParam hA hB del (-lam) x)
    (valPointParam hA hB del lam x).2 (valPointParam hA hB del (-lam) x).2 hne_val with
    ⟨u1, hu1_rot, v1, hv1_rot, hdist_lt⟩
  have hu1_val : u1 ∈ del '' valAtSet A lam x.1 := by
    rw [image_valAtSet_eq_valAtSet hA hB del]
    exact rotPeakingAt_subset_valAtSet _ _ hu1_rot
  have hv1_val : v1 ∈ del '' valAtSet A (-lam) x.1 := by
    rw [image_valAtSet_eq_valAtSet hA hB del]
    exact rotPeakingAt_subset_valAtSet _ _ hv1_rot
  rcases hu1_val with ⟨u, hu, rfl⟩
  rcases hv1_val with ⟨v, hv, rfl⟩
  rw [del.dist_eq] at hdist_lt
  have h2 : (2 : ℝ) ≤ dist u v := by
    calc (2 : ℝ) = ‖(2 : ℂ) * (lam : ℂ)‖ := by
          rw [norm_mul, Complex.norm_ofNat, Circle.norm_coe, mul_one]
      _ = ‖(((u : A) : C₀(X, ℂ)) - ((v : A) : C₀(X, ℂ))) x.1‖ := by
          rw [sub_apply, mem_valAtSet_iff.mp hu, mem_valAtSet_iff.mp hv, Circle.coe_neg]
          congr 1; ring
      _ ≤ ‖((u : A) : C₀(X, ℂ)) - ((v : A) : C₀(X, ℂ))‖ :=
          ZeroAtInftyContinuousMap.norm_coe_le_norm
            (((u : A) : C₀(X, ℂ)) - ((v : A) : C₀(X, ℂ))) x.1
      _ = dist u v := by rw [Subtype.dist_eq, dist_eq_norm]; rfl
  linarith [sqrt_two_lt_two]

private lemma valPointParam_eq_one_of_re_nonpos [T2Space X] [T2Space Y]
    {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} {B : NonUnitalSubalgebra ℂ C₀(Y, ℂ)}
    (hA : IsUniformlyClosedFunctionAlgebra A) (hB : IsUniformlyClosedFunctionAlgebra B)
    (del : Metric.sphere (0 : A) 1 ≃ᵢ Metric.sphere (0 : B) 1)
    {lam : Circle} (hre : (lam : ℂ).re ≤ 0) (x : choquetBoundary A) :
    valPointParam hA hB del lam x = valPointParam hA hB del 1 x := by
  by_contra hne
  have hne_val : (valPointParam hA hB del lam x).1 ≠ (valPointParam hA hB del 1 x).1 :=
    fun h => hne (Subtype.ext h)
  rcases lem11_exists_rotPeakingAt_dist_lt_sqrt_two
    (valCircleParam hA hB del lam x) (valCircleParam hA hB del 1 x)
    (valPointParam hA hB del lam x).2 (valPointParam hA hB del 1 x).2 hne_val with
    ⟨u1, hu1_rot, v1, hv1_rot, hdist_lt⟩
  have hu1_val : u1 ∈ del '' valAtSet A lam x.1 := by
    rw [image_valAtSet_eq_valAtSet hA hB del]; exact rotPeakingAt_subset_valAtSet _ _ hu1_rot
  have hv1_val : v1 ∈ del '' valAtSet A 1 x.1 := by
    rw [image_valAtSet_eq_valAtSet hA hB del]; exact rotPeakingAt_subset_valAtSet _ _ hv1_rot
  rcases hu1_val with ⟨u, hu, rfl⟩
  rcases hv1_val with ⟨v, hv, rfl⟩
  rw [del.dist_eq] at hdist_lt
  have hle : Real.sqrt 2 ≤ dist u v := by
    calc Real.sqrt 2 ≤ ‖(lam : ℂ) - 1‖ := sqrt_two_le_norm_sub_one_of_re_nonpos hre
      _ = ‖(((u : A) : C₀(X, ℂ)) - ((v : A) : C₀(X, ℂ))) x.1‖ := by
          rw [sub_apply, mem_valAtSet_iff.mp hu, mem_valAtSet_iff.mp hv, Circle.coe_one]
      _ ≤ ‖((u : A) : C₀(X, ℂ)) - ((v : A) : C₀(X, ℂ))‖ :=
          ZeroAtInftyContinuousMap.norm_coe_le_norm
            (((u : A) : C₀(X, ℂ)) - ((v : A) : C₀(X, ℂ))) x.1
      _ = dist u v := by rw [Subtype.dist_eq, dist_eq_norm]; rfl
  linarith

/-- **Lemma 2.14** (`\ref{lem13}`): `φ(λ, x) = φ(1, x)` for all `λ ∈ 𝕋` and `x ∈ Ch(A)`, so
`φ(λ, x)` is independent of `λ ∈ 𝕋`. -/
theorem lem13_valPointParam_eq_one [T2Space X] [T2Space Y]
    {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} {B : NonUnitalSubalgebra ℂ C₀(Y, ℂ)}
    (hA : IsUniformlyClosedFunctionAlgebra A) (hB : IsUniformlyClosedFunctionAlgebra B)
    (del : Metric.sphere (0 : A) 1 ≃ᵢ Metric.sphere (0 : B) 1)
    (lam : Circle) (x : choquetBoundary A) :
    valPointParam hA hB del lam x = valPointParam hA hB del 1 x := by
  by_cases hre : (lam : ℂ).re ≤ 0
  · exact valPointParam_eq_one_of_re_nonpos hA hB del hre x
  · have hneg_re : ((-lam : Circle) : ℂ).re ≤ 0 := by
      rw [Circle.coe_neg, Complex.neg_re]; linarith
    rw [← lem12_valPointParam_neg hA hB del lam x]
    exact valPointParam_eq_one_of_re_nonpos hA hB del hneg_re x

/-- The induced boundary bijection `φ : Ch(A) → Ch(B)` defined by `φ(x) = φ(1, x)`. -/
noncomputable def inducedBoundaryMap [T2Space X] [T2Space Y]
    {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} {B : NonUnitalSubalgebra ℂ C₀(Y, ℂ)}
    (hA : IsUniformlyClosedFunctionAlgebra A) (hB : IsUniformlyClosedFunctionAlgebra B)
    (del : Metric.sphere (0 : A) 1 ≃ᵢ Metric.sphere (0 : B) 1)
    (x : choquetBoundary A) : choquetBoundary B :=
  valPointParam hA hB del 1 x

/-- The induced family of circle maps `α_x : 𝕋 → 𝕋` (`x ∈ Ch(A)`). -/
noncomputable def inducedCircleMap [T2Space X] [T2Space Y]
    {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} {B : NonUnitalSubalgebra ℂ C₀(Y, ℂ)}
    (hA : IsUniformlyClosedFunctionAlgebra A) (hB : IsUniformlyClosedFunctionAlgebra B)
    (del : Metric.sphere (0 : A) 1 ≃ᵢ Metric.sphere (0 : B) 1)
    (x : choquetBoundary A) (lam : Circle) : Circle :=
  valCircleParam hA hB del lam x

/-- Fundamental transformation law `Δ(λ V_x) = α_x(λ) W_{φ(x)}` (`\eqref{W}`). -/
theorem image_valAtSet_eq_induced [T2Space X] [T2Space Y]
    {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} {B : NonUnitalSubalgebra ℂ C₀(Y, ℂ)}
    (hA : IsUniformlyClosedFunctionAlgebra A) (hB : IsUniformlyClosedFunctionAlgebra B)
    (del : Metric.sphere (0 : A) 1 ≃ᵢ Metric.sphere (0 : B) 1)
    (lam : Circle) (x : choquetBoundary A) :
    del '' valAtSet A lam x.1 =
      valAtSet B (inducedCircleMap hA hB del x lam) (inducedBoundaryMap hA hB del x).1 := by
  have h := image_valAtSet_eq_valAtSet hA hB del lam x
  rwa [lem13_valPointParam_eq_one hA hB del lam x] at h

/-- **Lemma 2.15** (`\ref{lem14}`): The maps `α_x : 𝕋 → 𝕋` (for each `x ∈ Ch(A)`) and
`φ : Ch(A) → Ch(B)` are bijective, with `α_x⁻¹ = β_{φ(x)}` and `φ⁻¹ = ψ`. -/
theorem lem14_inducedMaps_inv [T2Space X] [T2Space Y]
    {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} {B : NonUnitalSubalgebra ℂ C₀(Y, ℂ)}
    (hA : IsUniformlyClosedFunctionAlgebra A) (hB : IsUniformlyClosedFunctionAlgebra B)
    (del : Metric.sphere (0 : A) 1 ≃ᵢ Metric.sphere (0 : B) 1) :
    (∀ (x : choquetBoundary A) (lam : Circle),
      inducedCircleMap hB hA del.symm (inducedBoundaryMap hA hB del x)
        (inducedCircleMap hA hB del x lam) = lam) ∧
    (∀ x : choquetBoundary A,
      inducedBoundaryMap hB hA del.symm (inducedBoundaryMap hA hB del x) = x) ∧
    (∀ (y : choquetBoundary B) (mu : Circle),
      inducedCircleMap hA hB del (inducedBoundaryMap hB hA del.symm y)
        (inducedCircleMap hB hA del.symm y mu) = mu) ∧
    (∀ y : choquetBoundary B,
      inducedBoundaryMap hA hB del (inducedBoundaryMap hB hA del.symm y) = y) := by
  have hleft : ∀ (x : choquetBoundary A) (lam : Circle),
      inducedCircleMap hB hA del.symm (inducedBoundaryMap hA hB del x)
        (inducedCircleMap hA hB del x lam) = lam ∧
      inducedBoundaryMap hB hA del.symm (inducedBoundaryMap hA hB del x) = x := by
    intro x lam
    have h1 : valAtSet A lam x.1 = del.symm '' (del '' valAtSet A lam x.1) := by
      ext f
      simp only [Set.mem_image, exists_exists_and_eq_and, del.symm_apply_apply, exists_eq_right]
    rw [image_valAtSet_eq_induced hA hB del lam x,
      image_valAtSet_eq_induced hB hA del.symm _ _] at h1
    rcases lem9_eq_of_valAtSet_subset_valAtSet x.2 h1.subset with ⟨hlam, hx⟩
    exact ⟨hlam.symm, Subtype.ext hx.symm⟩
  have hright : ∀ (y : choquetBoundary B) (mu : Circle),
      inducedCircleMap hA hB del (inducedBoundaryMap hB hA del.symm y)
        (inducedCircleMap hB hA del.symm y mu) = mu ∧
      inducedBoundaryMap hA hB del (inducedBoundaryMap hB hA del.symm y) = y := by
    intro y mu
    have h1 : valAtSet B mu y.1 = del '' (del.symm '' valAtSet B mu y.1) := by
      ext u
      simp only [Set.mem_image, exists_exists_and_eq_and, del.apply_symm_apply, exists_eq_right]
    rw [image_valAtSet_eq_induced hB hA del.symm mu y,
      image_valAtSet_eq_induced hA hB del _ _] at h1
    rcases lem9_eq_of_valAtSet_subset_valAtSet y.2 h1.subset with ⟨hmu, hy⟩
    exact ⟨hmu.symm, Subtype.ext hy.symm⟩
  exact ⟨fun x lam => (hleft x lam).1, fun x => (hleft x 1).2,
    fun y mu => (hright y mu).1, fun y => (hright y 1).2⟩

/-- The induced bijection `φ : Ch(A) ≃ Ch(B)` on Choquet boundaries. -/
noncomputable def inducedBoundaryEquiv [T2Space X] [T2Space Y]
    {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} {B : NonUnitalSubalgebra ℂ C₀(Y, ℂ)}
    (hA : IsUniformlyClosedFunctionAlgebra A) (hB : IsUniformlyClosedFunctionAlgebra B)
    (del : Metric.sphere (0 : A) 1 ≃ᵢ Metric.sphere (0 : B) 1) :
    choquetBoundary A ≃ choquetBoundary B where
  toFun := inducedBoundaryMap hA hB del
  invFun := inducedBoundaryMap hB hA del.symm
  left_inv := (lem14_inducedMaps_inv hA hB del).2.1
  right_inv := (lem14_inducedMaps_inv hA hB del).2.2.2

private lemma inducedCircleMap_dist_le [T2Space X] [T2Space Y]
    {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} {B : NonUnitalSubalgebra ℂ C₀(Y, ℂ)}
    (hA : IsUniformlyClosedFunctionAlgebra A) (hB : IsUniformlyClosedFunctionAlgebra B)
    (del : Metric.sphere (0 : A) 1 ≃ᵢ Metric.sphere (0 : B) 1)
    (x : choquetBoundary A) (lam₁ lam₂ : Circle) :
    dist (inducedCircleMap hA hB del x lam₁) (inducedCircleMap hA hB del x lam₂) ≤
      dist lam₁ lam₂ := by
  rcases peakingAt_nonempty x.2 with ⟨u₀, hu₀⟩
  let f₁ : Metric.sphere (0 : A) 1 := circleSmulSphereExt lam₁ u₀
  let f₂ : Metric.sphere (0 : A) 1 := circleSmulSphereExt lam₂ u₀
  have hf₁ : f₁ ∈ valAtSet A lam₁ x.1 :=
    rotPeakingAt_subset_valAtSet lam₁ x.1 (mem_rotPeakingAt_iff.mpr ⟨u₀, hu₀, rfl⟩)
  have hf₂ : f₂ ∈ valAtSet A lam₂ x.1 :=
    rotPeakingAt_subset_valAtSet lam₂ x.1 (mem_rotPeakingAt_iff.mpr ⟨u₀, hu₀, rfl⟩)
  have hdelf₁ : del f₁ ∈
      valAtSet B (inducedCircleMap hA hB del x lam₁)
        (inducedBoundaryMap hA hB del x).1 := by
    rw [← image_valAtSet_eq_induced]; exact ⟨f₁, hf₁, rfl⟩
  have hdelf₂ : del f₂ ∈
      valAtSet B (inducedCircleMap hA hB del x lam₂)
        (inducedBoundaryMap hA hB del x).1 := by
    rw [← image_valAtSet_eq_induced]; exact ⟨f₂, hf₂, rfl⟩
  change dist (inducedCircleMap hA hB del x lam₁ : ℂ)
      (inducedCircleMap hA hB del x lam₂ : ℂ) ≤ dist (lam₁ : ℂ) (lam₂ : ℂ)
  rw [dist_eq_norm, dist_eq_norm]
  calc ‖(inducedCircleMap hA hB del x lam₁ : ℂ) -
          (inducedCircleMap hA hB del x lam₂ : ℂ)‖
    _ = ‖(((del f₁ : B) : C₀(Y, ℂ)) - ((del f₂ : B) : C₀(Y, ℂ)))
          (inducedBoundaryMap hA hB del x).1‖ := by
        rw [sub_apply, mem_valAtSet_iff.mp hdelf₁, mem_valAtSet_iff.mp hdelf₂]
    _ ≤ ‖((del f₁ : B) : C₀(Y, ℂ)) - ((del f₂ : B) : C₀(Y, ℂ))‖ :=
        ZeroAtInftyContinuousMap.norm_coe_le_norm
          (((del f₁ : B) : C₀(Y, ℂ)) - ((del f₂ : B) : C₀(Y, ℂ))) _
    _ = dist (del f₁) (del f₂) := by rw [Subtype.dist_eq, dist_eq_norm]; rfl
    _ = dist f₁ f₂ := del.dist_eq f₁ f₂
    _ = ‖(((lam₁ : ℂ) - (lam₂ : ℂ)) • (u₀ : A))‖ := by
        rw [Subtype.dist_eq, dist_eq_norm]
        change ‖(lam₁ : ℂ) • (u₀ : A) - (lam₂ : ℂ) • (u₀ : A)‖ = _
        rw [← sub_smul]
    _ = ‖(lam₁ : ℂ) - (lam₂ : ℂ)‖ * ‖(u₀ : A)‖ := norm_smul _ _
    _ = ‖(lam₁ : ℂ) - (lam₂ : ℂ)‖ := by rw [norm_eq_of_mem_sphere u₀, mul_one]

/-- **Lemma 2.16** (`\ref{lem15}`): For each `x ∈ Ch(A)`, the map `α_x : 𝕋 → 𝕋` is a surjective
isometry. -/
noncomputable def inducedCircleIsometryEquiv [T2Space X] [T2Space Y]
    {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} {B : NonUnitalSubalgebra ℂ C₀(Y, ℂ)}
    (hA : IsUniformlyClosedFunctionAlgebra A) (hB : IsUniformlyClosedFunctionAlgebra B)
    (del : Metric.sphere (0 : A) 1 ≃ᵢ Metric.sphere (0 : B) 1)
    (x : choquetBoundary A) : Circle ≃ᵢ Circle := by
  have hisom : Isometry (inducedCircleMap hA hB del x) := by
    refine Isometry.of_dist_eq fun lam₁ lam₂ =>
      le_antisymm (inducedCircleMap_dist_le hA hB del x lam₁ lam₂) ?_
    have hback := inducedCircleMap_dist_le hB hA del.symm (inducedBoundaryMap hA hB del x)
      (inducedCircleMap hA hB del x lam₁) (inducedCircleMap hA hB del x lam₂)
    rwa [(lem14_inducedMaps_inv hA hB del).1 x lam₁,
      (lem14_inducedMaps_inv hA hB del).1 x lam₂] at hback
  have hright : Function.RightInverse
      (inducedCircleMap hB hA del.symm (inducedBoundaryMap hA hB del x))
      (inducedCircleMap hA hB del x) := by
    intro mu
    have h := (lem14_inducedMaps_inv hA hB del).2.2.1 (inducedBoundaryMap hA hB del x) mu
    rwa [(lem14_inducedMaps_inv hA hB del).2.1 x] at h
  exact
    { toFun := inducedCircleMap hA hB del x
      invFun := inducedCircleMap hB hA del.symm (inducedBoundaryMap hA hB del x)
      left_inv := (lem14_inducedMaps_inv hA hB del).1 x
      right_inv := hright
      isometry_toFun := hisom }

/-- **Circle Isometry Dichotomy** (`\eqref{lem17}`): For each `x ∈ Ch(A)`, either
`α_x(λ) = α_x(1) λ` for all `λ ∈ 𝕋`, or `α_x(λ) = α_x(1) star λ` for all `λ ∈ 𝕋`. -/
theorem inducedCircleMap_dichotomy [T2Space X] [T2Space Y]
    {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} {B : NonUnitalSubalgebra ℂ C₀(Y, ℂ)}
    (hA : IsUniformlyClosedFunctionAlgebra A) (hB : IsUniformlyClosedFunctionAlgebra B)
    (del : Metric.sphere (0 : A) 1 ≃ᵢ Metric.sphere (0 : B) 1)
    (x : choquetBoundary A) :
    (∀ lam : Circle,
        (inducedCircleMap hA hB del x lam : ℂ) =
          (inducedCircleMap hA hB del x 1 : ℂ) * (lam : ℂ)) ∨
      (∀ lam : Circle,
        (inducedCircleMap hA hB del x lam : ℂ) =
          (inducedCircleMap hA hB del x 1 : ℂ) * star (lam : ℂ)) := by
  let toSphere : Circle ≃ᵢ Metric.sphere (0 : ℂ) 1 :=
    { toFun := fun z => ⟨z.1, z.2⟩
      invFun := fun z => ⟨z.1, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      isometry_toFun := Isometry.of_dist_eq fun _ _ => rfl }
  let αSph : Metric.sphere (0 : ℂ) 1 ≃ᵢ Metric.sphere (0 : ℂ) 1 :=
    toSphere.symm.trans ((inducedCircleIsometryEquiv hA hB del x).trans toSphere)
  rcases circle_isometryEquiv_dichotomy αSph with hrot | hconj
  · left
    intro lam
    exact hrot (toSphere lam)
  · right
    intro lam
    exact hconj (toSphere lam)

/-- **Lemma 2.17** (`\ref{lem18}`): For `f ∈ S(A)`, `x₀ ∈ Ch(A)` with `|f(x₀)| < 1`,
`λ ∈ 𝕋` satisfying `f(x₀) = |f(x₀)| λ`, and `0 < r < 1`, there exists `g_r ∈ V_{x₀}` such that
`r f + (1 - r |f(x₀)|) λ g_r ∈ λ V_{x₀}`. -/
theorem lem18_exists_radial_comb_mem_valAtSet [T2Space X]
    {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} (hA : IsUniformlyClosedFunctionAlgebra A)
    (f : Metric.sphere (0 : A) 1) {x₀ : X} (hx₀ : x₀ ∈ choquetBoundary A)
    (hlt : ‖((f : A) : C₀(X, ℂ)) x₀‖ < 1)
    (lam : Circle) (hlam : ((f : A) : C₀(X, ℂ)) x₀ = ‖((f : A) : C₀(X, ℂ)) x₀‖ • (lam : ℂ))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ (g h : Metric.sphere (0 : A) 1),
      g ∈ valAtSet A 1 x₀ ∧
      (h : A) = r • (f : A) + ((1 - r * ‖((f : A) : C₀(X, ℂ)) x₀‖) * (lam : ℂ)) • (g : A) ∧
      h ∈ valAtSet A lam x₀ := by
  let f₀ : C₀(X, ℂ) := ((f : A) : C₀(X, ℂ))
  let a₀ : ℝ := ‖f₀ x₀‖
  have ha₀_nonneg : 0 ≤ a₀ := norm_nonneg _
  have ha₀_lt1 : a₀ < 1 := hlt
  have h1a₀_pos : 0 < 1 - a₀ := sub_pos.mpr ha₀_lt1
  let F : ℕ → Set X
    | 0 => {x : X | (1 - a₀) / 2 ≤ ‖f₀ x - f₀ x₀‖}
    | m + 1 => {x : X | (1 - a₀) / (2 : ℝ) ^ (m + 2) ≤ ‖f₀ x - f₀ x₀‖ ∧
        ‖f₀ x - f₀ x₀‖ ≤ (1 - a₀) / (2 : ℝ) ^ (m + 1)}
  have hF_closed : ∀ n : ℕ, IsClosed (F n) := by
    intro n
    cases n with
    | zero =>
        exact isClosed_le continuous_const
          (continuous_norm.comp (f₀.continuous.sub continuous_const))
    | succ m =>
        exact (isClosed_le continuous_const
          (continuous_norm.comp (f₀.continuous.sub continuous_const))).inter
          (isClosed_le (continuous_norm.comp (f₀.continuous.sub continuous_const)) continuous_const)
  have hx₀_not_F : ∀ n : ℕ, x₀ ∉ F n := by
    intro n
    cases n with
    | zero =>
        change ¬ ((1 - a₀) / 2 ≤ ‖f₀ x₀ - f₀ x₀‖)
        rw [sub_self, norm_zero]; linarith
    | succ m =>
        change ¬ ((1 - a₀) / (2 : ℝ) ^ (m + 2) ≤ ‖f₀ x₀ - f₀ x₀‖ ∧ _)
        rw [sub_self, norm_zero]
        rintro ⟨hle, -⟩
        have hpos : 0 < (1 - a₀) / (2 : ℝ) ^ (m + 2) := by positivity
        linarith
  have hnot_iUnion : ∀ x : X, x ∉ ⋃ n : ℕ, F n → f₀ x = f₀ x₀ := by
    intro x hx
    by_contra hne
    have hdpos : 0 < ‖f₀ x - f₀ x₀‖ := norm_sub_pos_iff.mpr hne
    have hlim : Filter.Tendsto (fun n : ℕ => (1 - a₀) * ((1 / 2 : ℝ) ^ (n + 1)))
        Filter.atTop (nhds 0) := by
      simpa [mul_zero] using tendsto_const_nhds.mul
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).comp
          (Filter.tendsto_add_atTop_nat 1))
    have hex : ∃ n : ℕ, (1 - a₀) / (2 : ℝ) ^ (n + 1) ≤ ‖f₀ x - f₀ x₀‖ := by
      rcases (hlim.eventually (gt_mem_nhds hdpos)).exists with ⟨n, hn⟩
      refine ⟨n, ?_⟩
      have heq : (1 - a₀) / (2 : ℝ) ^ (n + 1) = (1 - a₀) * ((1 / 2 : ℝ) ^ (n + 1)) := by
        rw [one_div, inv_pow, div_eq_mul_inv]
      linarith
    classical
    let N : ℕ := Nat.find hex
    have hN : (1 - a₀) / (2 : ℝ) ^ (N + 1) ≤ ‖f₀ x - f₀ x₀‖ := Nat.find_spec hex
    apply hx
    rw [Set.mem_iUnion]
    cases hN0 : N with
    | zero =>
        refine ⟨0, ?_⟩
        rw [hN0] at hN
        simpa [F] using hN
    | succ m =>
        refine ⟨m + 1, ?_⟩
        have hlt_m : ‖f₀ x - f₀ x₀‖ < (1 - a₀) / (2 : ℝ) ^ (m + 1) := by
          have hm_lt_N : m < Nat.find hex := by change m < N; omega
          exact not_le.mp (Nat.find_min hex hm_lt_N)
        rw [hN0] at hN
        exact ⟨hN, hlt_m.le⟩
  have hdenom_pos : 0 < 1 - r * a₀ := by nlinarith
  let ε : ℝ := (1 - r) / (1 - r * a₀)
  have hε_pos : 0 < ε := div_pos (sub_pos.mpr hr1) hdenom_pos
  choose fn hfn_peak hfn_x₀ hfn_out using fun n : ℕ =>
    exists_peakingFunction_lt_of_isOpen hε_pos hx₀ (hF_closed n).isOpen_compl
      (Set.mem_compl (hx₀_not_F n))
  have hfn_A : ∀ n : ℕ, fn n ∈ A := fun n => (isPeakingFunction_iff.mp (hfn_peak n)).1
  have hfn_norm : ∀ n : ℕ, ‖fn n‖ = 1 := fun n => (isPeakingFunction_iff.mp (hfn_peak n)).2.1
  have hfn_le : ∀ (n : ℕ) (x : X), ‖fn n x‖ ≤ 1 := fun n x =>
    (ZeroAtInftyContinuousMap.norm_coe_le_norm (fn n) x).trans (hfn_norm n).le
  have hfn_F : ∀ (n : ℕ) {x : X}, x ∈ F n → ‖fn n x‖ < ε := fun n {x} hxF =>
    hfn_out n x (by simp [hxF])
  have : CompleteSpace A := ((isUniformlyClosedFunctionAlgebra_def A).mp hA).1.completeSpace_coe
  let term : ℕ → A := fun n => ((2 : ℂ)⁻¹ ^ (n + 1)) • ⟨fn (n + 1), hfn_A (n + 1)⟩
  have hterm_norm : ∀ n : ℕ, ‖term n‖ ≤ ((1 : ℝ) / 2) ^ n := by
    intro n
    change ‖((2 : ℂ)⁻¹ ^ (n + 1)) • fn (n + 1)‖ ≤ ((1 : ℝ) / 2) ^ n
    rw [norm_smul, norm_pow, norm_inv, Complex.norm_ofNat, hfn_norm (n + 1), mul_one,
      pow_succ', one_div]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
  have hsum_term : Summable term := Summable.of_norm_bounded summable_geometric_two hterm_norm
  let s : A := ∑' n : ℕ, term n
  let gA : A := ⟨fn 0, hfn_A 0⟩ * s
  have hs_eval : ∀ x : X,
      ((s : A) : C₀(X, ℂ)) x = ∑' n : ℕ, (2 : ℂ)⁻¹ ^ (n + 1) * fn (n + 1) x := by
    intro x
    let incl : A →L[ℂ] C₀(X, ℂ) := ⟨A.toSubmodule.subtype, continuous_subtype_val⟩
    let ev : A →L[ℂ] ℂ := (ZeroAtInftyContinuousMap.evalCLM ℂ x).comp incl
    have hev : ev (∑' n : ℕ, term n) = ∑' n : ℕ, ev (term n) := ev.map_tsum hsum_term
    have hev_apply : ∀ b : A, ev b = ((b : A) : C₀(X, ℂ)) x := fun b =>
      ZeroAtInftyContinuousMap.evalCLM_apply (𝕜 := ℂ) x (b : C₀(X, ℂ))
    rw [hev_apply] at hev
    simp_rw [hev_apply] at hev
    refine hev.trans (tsum_congr fun n => ?_)
    change (((2 : ℂ)⁻¹ ^ (n + 1)) • fn (n + 1)) x = _
    rw [smul_apply, smul_eq_mul]
  have hs_x₀ : ((s : A) : C₀(X, ℂ)) x₀ = 1 := by
    rw [hs_eval x₀]
    simp_rw [hfn_x₀, mul_one, pow_succ']
    rw [tsum_mul_left, tsum_geometric_of_norm_lt_one (by norm_num)]
    norm_num
  have hs_le : ∀ x : X, ‖((s : A) : C₀(X, ℂ)) x‖ ≤ 1 := by
    intro x
    rw [hs_eval x]
    have hsum_r : Summable fun n : ℕ => (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n) :=
      summable_geometric_two.mul_left _
    have hsum_n : Summable fun n : ℕ => ‖(2 : ℂ)⁻¹ ^ (n + 1) * fn (n + 1) x‖ := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsum_r
      rw [norm_mul, norm_pow, norm_inv, Complex.norm_ofNat, pow_succ']
      calc (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ n * ‖fn (n + 1) x‖
        _ ≤ (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ n * 1 := by gcongr; exact hfn_le (n + 1) x
        _ = (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n) := by norm_num
    calc ‖∑' n : ℕ, (2 : ℂ)⁻¹ ^ (n + 1) * fn (n + 1) x‖
      _ ≤ ∑' n : ℕ, ‖(2 : ℂ)⁻¹ ^ (n + 1) * fn (n + 1) x‖ := norm_tsum_le_tsum_norm hsum_n
      _ ≤ ∑' n : ℕ, (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n) := by
          refine hsum_n.tsum_le_tsum (fun n => ?_) hsum_r
          rw [norm_mul, norm_pow, norm_inv, Complex.norm_ofNat, pow_succ']
          calc (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ n * ‖fn (n + 1) x‖
            _ ≤ (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ n * 1 := by gcongr; exact hfn_le (n + 1) x
            _ = (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n) := by norm_num
      _ = 1 := by rw [tsum_mul_left, tsum_geometric_two]; norm_num
  have hgA_eval : ∀ x : X, ((gA : A) : C₀(X, ℂ)) x = fn 0 x * ((s : A) : C₀(X, ℂ)) x := fun x =>
    mul_apply (fn 0) ((s : A) : C₀(X, ℂ)) x
  have hgA_x₀ : ((gA : A) : C₀(X, ℂ)) x₀ = 1 := by
    rw [hgA_eval, hfn_x₀, hs_x₀, mul_one]
  have hgA_le : ∀ x : X, ‖((gA : A) : C₀(X, ℂ)) x‖ ≤ 1 := fun x => by
    rw [hgA_eval, norm_mul]
    nlinarith [norm_nonneg (fn 0 x), hfn_le 0 x, hs_le x]
  have hgA_norm : ‖gA‖ = 1 :=
    le_antisymm ((ZeroAtInftyContinuousMap.norm_le zero_le_one).mpr hgA_le)
      (by simpa [hgA_x₀] using ZeroAtInftyContinuousMap.norm_coe_le_norm (gA : C₀(X, ℂ)) x₀)
  let g : Metric.sphere (0 : A) 1 := ⟨gA, hgA_norm⟩
  let hA_elem : A := r • (f : A) + ((1 - r * a₀) * (lam : ℂ)) • gA
  have hhA_eval : ∀ x : X,
      ((hA_elem : A) : C₀(X, ℂ)) x =
        (r : ℂ) * f₀ x + ((1 - r * a₀) * (lam : ℂ)) * ((gA : A) : C₀(X, ℂ)) x := by
    intro x
    change ((r : ℂ) • f₀ + ((1 - r * a₀) * (lam : ℂ)) • ((gA : A) : C₀(X, ℂ))) x = _
    simp only [add_apply, smul_apply, smul_eq_mul]
  have hhA_x₀ : ((hA_elem : A) : C₀(X, ℂ)) x₀ = (lam : ℂ) := by
    rw [hhA_eval x₀, hgA_x₀]
    change (r : ℂ) * (((f : A) : C₀(X, ℂ)) x₀) + ((1 - r * a₀) * (lam : ℂ)) * 1 = (lam : ℂ)
    rw [hlam, Complex.real_smul]
    ring
  have hhA_le : ∀ x : X, ‖((hA_elem : A) : C₀(X, ℂ)) x‖ ≤ 1 := by
    intro x
    rw [hhA_eval x]
    by_cases hx0 : x ∈ F 0
    · have hg_lt : ‖((gA : A) : C₀(X, ℂ)) x‖ < ε := by
        rw [hgA_eval, norm_mul]
        calc ‖fn 0 x‖ * ‖((s : A) : C₀(X, ℂ)) x‖
          _ ≤ ‖fn 0 x‖ * 1 := by gcongr; exact hs_le x
          _ = ‖fn 0 x‖ := mul_one _
          _ < ε := hfn_F 0 hx0
      have hprod : (1 - r * a₀) * ‖((gA : A) : C₀(X, ℂ)) x‖ < 1 - r := by
        calc (1 - r * a₀) * ‖((gA : A) : C₀(X, ℂ)) x‖
          _ < (1 - r * a₀) * ε := mul_lt_mul_of_pos_left hg_lt hdenom_pos
          _ = 1 - r := by dsimp [ε]; field_simp [hdenom_pos.ne']
      have hnorm_coeff : ‖(1 - (r : ℂ) * (a₀ : ℂ)) * (lam : ℂ) * ((gA : A) : C₀(X, ℂ)) x‖ =
          (1 - r * a₀) * ‖((gA : A) : C₀(X, ℂ)) x‖ := by
        have hcast : (1 - (r : ℂ) * (a₀ : ℂ)) = ((1 - r * a₀ : ℝ) : ℂ) := by push_cast; ring
        rw [hcast, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hdenom_pos, Circle.norm_coe, mul_one]
      have hnorm_first : ‖(r : ℂ) * f₀ x‖ = r * ‖f₀ x‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
      refine (calc ‖(r : ℂ) * f₀ x + (1 - (r : ℂ) * (a₀ : ℂ)) * (lam : ℂ) *
            ((gA : A) : C₀(X, ℂ)) x‖
        _ ≤ ‖(r : ℂ) * f₀ x‖ +
              ‖(1 - (r : ℂ) * (a₀ : ℂ)) * (lam : ℂ) * ((gA : A) : C₀(X, ℂ)) x‖ :=
            norm_add_le _ _
        _ = r * ‖f₀ x‖ + (1 - r * a₀) * ‖((gA : A) : C₀(X, ℂ)) x‖ := by
            rw [hnorm_first, hnorm_coeff]
        _ ≤ r * 1 + (1 - r * a₀) * ‖((gA : A) : C₀(X, ℂ)) x‖ := by
            gcongr; exact norm_eval_le_one_ext f x
        _ < r * 1 + (1 - r) := by linarith
        _ = 1 := by ring).le
    · by_cases hxm : ∃ m : ℕ, x ∈ F (m + 1)
      · rcases hxm with ⟨m, hxm⟩
        have hfx_le : ‖f₀ x‖ ≤ a₀ + (1 - a₀) * ((2 : ℝ)⁻¹ ^ (m + 1)) := by
          have htri : ‖f₀ x‖ ≤ ‖f₀ x₀‖ + ‖f₀ x - f₀ x₀‖ := by
            simpa [sub_add_cancel] using norm_add_le (f₀ x₀) (f₀ x - f₀ x₀)
          have hxm2 : ‖f₀ x - f₀ x₀‖ ≤ (1 - a₀) / (2 : ℝ) ^ (m + 1) := hxm.2
          rw [div_eq_mul_inv, ← inv_pow] at hxm2
          linarith
        have hs_lt : ‖((s : A) : C₀(X, ℂ)) x‖ <
            1 - (2 : ℝ)⁻¹ ^ (m + 1) + (2 : ℝ)⁻¹ ^ (m + 1) * ε := by
          rw [hs_eval x]
          let b : ℕ → ℝ := fun n =>
            if n = m then (2 : ℝ)⁻¹ ^ (n + 1) * ε else (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n)
          have hb_sum : Summable b := by
            refine (summable_geometric_two.mul_left (1 / 2 : ℝ)).congr_cofinite ?_
            refine Set.Finite.subset (Set.finite_singleton m) fun n hn => ?_
            simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, b] at hn
            by_cases hnm : n = m
            · exact Set.mem_singleton_iff.mpr hnm
            · simp [hnm] at hn
          have hsum_n : Summable fun n : ℕ => ‖(2 : ℂ)⁻¹ ^ (n + 1) * fn (n + 1) x‖ := by
            refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
              (summable_geometric_two.mul_left (1 / 2 : ℝ))
            rw [norm_mul, norm_pow, norm_inv, Complex.norm_ofNat, pow_succ']
            calc (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ n * ‖fn (n + 1) x‖
              _ ≤ (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ n * 1 := by gcongr; exact hfn_le (n + 1) x
              _ = (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n) := by norm_num
          have htsum_b : ∑' n : ℕ, b n =
              1 - (2 : ℝ)⁻¹ ^ (m + 1) + (2 : ℝ)⁻¹ ^ (m + 1) * ε := by
            have hdiff : ∑' n : ℕ, (b n - (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n)) =
                (2 : ℝ)⁻¹ ^ (m + 1) * ε - (2 : ℝ)⁻¹ ^ (m + 1) := by
              rw [tsum_eq_single m]
              · simp [b, pow_succ', one_div]
              · intro n hnm; simp [b, hnm]
            have hsum_diff :=
              hb_sum.tsum_sub (summable_geometric_two.mul_left (1 / 2 : ℝ))
            rw [tsum_mul_left, tsum_geometric_two] at hsum_diff
            linarith
          calc ‖∑' n : ℕ, (2 : ℂ)⁻¹ ^ (n + 1) * fn (n + 1) x‖
            _ ≤ ∑' n : ℕ, ‖(2 : ℂ)⁻¹ ^ (n + 1) * fn (n + 1) x‖ := norm_tsum_le_tsum_norm hsum_n
            _ < ∑' n : ℕ, b n := by
                refine Summable.tsum_lt_tsum_of_nonneg (i := m) (fun _ => norm_nonneg _)
                  (fun n => ?_) ?_ hb_sum
                · rw [norm_mul, norm_pow, norm_inv, Complex.norm_ofNat]
                  by_cases hnm : n = m
                  · subst hnm
                    simp only [b, ↓reduceIte]
                    exact mul_le_mul_of_nonneg_left (hfn_F (n + 1) hxm).le (by positivity)
                  · simp only [b, hnm, ↓reduceIte, pow_succ']
                    calc (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ n * ‖fn (n + 1) x‖
                      _ ≤ (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ n * 1 := by gcongr; exact hfn_le (n + 1) x
                      _ = (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n) := by norm_num
                · rw [norm_mul, norm_pow, norm_inv, Complex.norm_ofNat]
                  simp only [b, ↓reduceIte]
                  exact mul_lt_mul_of_pos_left (hfn_F (m + 1) hxm) (by positivity)
            _ = 1 - (2 : ℝ)⁻¹ ^ (m + 1) + (2 : ℝ)⁻¹ ^ (m + 1) * ε := htsum_b
        have hg_lt : ‖((gA : A) : C₀(X, ℂ)) x‖ <
            1 - (2 : ℝ)⁻¹ ^ (m + 1) + (2 : ℝ)⁻¹ ^ (m + 1) * ε := by
          rw [hgA_eval, norm_mul]
          calc ‖fn 0 x‖ * ‖((s : A) : C₀(X, ℂ)) x‖
            _ ≤ 1 * ‖((s : A) : C₀(X, ℂ)) x‖ := by
                gcongr; exact hfn_le 0 x
            _ = ‖((s : A) : C₀(X, ℂ)) x‖ := one_mul _
            _ < 1 - (2 : ℝ)⁻¹ ^ (m + 1) + (2 : ℝ)⁻¹ ^ (m + 1) * ε := hs_lt
        have hcancel : (1 - r * a₀) * ε = 1 - r := by
          dsimp [ε]; field_simp [hdenom_pos.ne']
        have hnorm_coeff : ‖(1 - (r : ℂ) * (a₀ : ℂ)) * (lam : ℂ) * ((gA : A) : C₀(X, ℂ)) x‖ =
            (1 - r * a₀) * ‖((gA : A) : C₀(X, ℂ)) x‖ := by
          have hcast : (1 - (r : ℂ) * (a₀ : ℂ)) = ((1 - r * a₀ : ℝ) : ℂ) := by push_cast; ring
          rw [hcast, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hdenom_pos, Circle.norm_coe, mul_one]
        have hnorm_first : ‖(r : ℂ) * f₀ x‖ = r * ‖f₀ x‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
        have hlt_one : r * ‖f₀ x‖ + (1 - r * a₀) * ‖((gA : A) : C₀(X, ℂ)) x‖ < 1 := by
          have h1 : r * ‖f₀ x‖ ≤ r * (a₀ + (1 - a₀) * ((2 : ℝ)⁻¹ ^ (m + 1))) :=
            mul_le_mul_of_nonneg_left hfx_le hr0.le
          have h2 : (1 - r * a₀) * ‖((gA : A) : C₀(X, ℂ)) x‖ <
              (1 - r * a₀) * (1 - (2 : ℝ)⁻¹ ^ (m + 1) + (2 : ℝ)⁻¹ ^ (m + 1) * ε) :=
            mul_lt_mul_of_pos_left hg_lt hdenom_pos
          have halg : r * (a₀ + (1 - a₀) * ((2 : ℝ)⁻¹ ^ (m + 1))) +
              (1 - r * a₀) * (1 - (2 : ℝ)⁻¹ ^ (m + 1) + (2 : ℝ)⁻¹ ^ (m + 1) * ε) = 1 := by
            calc r * (a₀ + (1 - a₀) * ((2 : ℝ)⁻¹ ^ (m + 1))) +
                  (1 - r * a₀) * (1 - (2 : ℝ)⁻¹ ^ (m + 1) + (2 : ℝ)⁻¹ ^ (m + 1) * ε)
              _ = 1 - (2 : ℝ)⁻¹ ^ (m + 1) * ((1 - r) - (1 - r * a₀) * ε) := by ring
              _ = 1 := by rw [hcancel]; ring
          linarith
        calc ‖(r : ℂ) * f₀ x + (1 - (r : ℂ) * (a₀ : ℂ)) * (lam : ℂ) *
              ((gA : A) : C₀(X, ℂ)) x‖
          _ ≤ ‖(r : ℂ) * f₀ x‖ +
                ‖(1 - (r : ℂ) * (a₀ : ℂ)) * (lam : ℂ) * ((gA : A) : C₀(X, ℂ)) x‖ :=
              norm_add_le _ _
          _ = r * ‖f₀ x‖ + (1 - r * a₀) * ‖((gA : A) : C₀(X, ℂ)) x‖ := by
              rw [hnorm_first, hnorm_coeff]
          _ ≤ 1 := hlt_one.le
      · have hx_not_union : x ∉ ⋃ n : ℕ, F n := by
          rw [Set.mem_iUnion]; rintro ⟨n, hxn⟩
          cases n with
          | zero => exact hx0 hxn
          | succ m => exact hxm ⟨m, hxn⟩
        have hfx_eq : f₀ x = f₀ x₀ := hnot_iUnion x hx_not_union
        have hnorm_coeff : ‖(1 - (r : ℂ) * (a₀ : ℂ)) * (lam : ℂ) * ((gA : A) : C₀(X, ℂ)) x‖ =
            (1 - r * a₀) * ‖((gA : A) : C₀(X, ℂ)) x‖ := by
          have hcast : (1 - (r : ℂ) * (a₀ : ℂ)) = ((1 - r * a₀ : ℝ) : ℂ) := by push_cast; ring
          rw [hcast, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hdenom_pos, Circle.norm_coe, mul_one]
        have hnorm_first : ‖(r : ℂ) * f₀ x‖ = r * ‖f₀ x₀‖ := by
          rw [hfx_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
        calc ‖(r : ℂ) * f₀ x + (1 - (r : ℂ) * (a₀ : ℂ)) * (lam : ℂ) *
              ((gA : A) : C₀(X, ℂ)) x‖
          _ ≤ ‖(r : ℂ) * f₀ x‖ +
                ‖(1 - (r : ℂ) * (a₀ : ℂ)) * (lam : ℂ) * ((gA : A) : C₀(X, ℂ)) x‖ :=
              norm_add_le _ _
          _ = r * ‖f₀ x₀‖ + (1 - r * a₀) * ‖((gA : A) : C₀(X, ℂ)) x‖ := by
              rw [hnorm_first, hnorm_coeff]
          _ ≤ r * a₀ + (1 - r * a₀) * 1 := by
              gcongr; exact hgA_le x
          _ = 1 := by ring
  have hhA_norm : ‖hA_elem‖ = 1 :=
    le_antisymm ((ZeroAtInftyContinuousMap.norm_le zero_le_one).mpr hhA_le)
      (by simpa [hhA_x₀] using ZeroAtInftyContinuousMap.norm_coe_le_norm (hA_elem : C₀(X, ℂ)) x₀)
  let h : Metric.sphere (0 : A) 1 := ⟨hA_elem, hhA_norm⟩
  exact ⟨g, h, mem_valAtSet_iff.mpr hgA_x₀, rfl, mem_valAtSet_iff.mpr hhA_x₀⟩

/-- Auxiliary polar decomposition on `ℂ`: every `z : ℂ` can be written as `‖z‖ • (lam : ℂ)` for
some `lam : Circle`. -/
private lemma exists_circle_polar (z : ℂ) :
    ∃ lam : Circle, z = ‖z‖ • (lam : ℂ) := by
  by_cases hz : z = 0
  · refine ⟨1, ?_⟩
    simp [hz]
  · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let lam : Circle := ⟨(‖z‖⁻¹ : ℝ) • z, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne'])⟩
    refine ⟨lam, ?_⟩
    change z = ‖z‖ • ((‖z‖⁻¹ : ℝ) • z)
    rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

private lemma norm_eval_image_le [T2Space X] [T2Space Y]
    {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} {B : NonUnitalSubalgebra ℂ C₀(Y, ℂ)}
    (hA : IsUniformlyClosedFunctionAlgebra A) (hB : IsUniformlyClosedFunctionAlgebra B)
    (del : Metric.sphere (0 : A) 1 ≃ᵢ Metric.sphere (0 : B) 1)
    (f : Metric.sphere (0 : A) 1) (y : choquetBoundary B) :
    ‖((f : A) : C₀(X, ℂ)) (inducedBoundaryMap hB hA del.symm y).1‖ ≤
      ‖((del f : B) : C₀(Y, ℂ)) y.1‖ := by
  let x : choquetBoundary A := inducedBoundaryMap hB hA del.symm y
  by_cases h1 : ‖((f : A) : C₀(X, ℂ)) x.1‖ = 1
  · rcases exists_circle_polar (((f : A) : C₀(X, ℂ)) x.1) with ⟨lam, hlam⟩
    rw [h1, one_smul] at hlam
    have hf_mem : f ∈ valAtSet A lam x.1 := mem_valAtSet_iff.mpr hlam
    have hdelf_mem : del f ∈
        valAtSet B (inducedCircleMap hA hB del x lam)
          (inducedBoundaryMap hA hB del x).1 := by
      rw [← image_valAtSet_eq_induced]; exact ⟨f, hf_mem, rfl⟩
    rw [(lem14_inducedMaps_inv hA hB del).2.2.2 y] at hdelf_mem
    rw [mem_valAtSet_iff.mp hdelf_mem, Circle.norm_coe, h1]
  · have hlt : ‖((f : A) : C₀(X, ℂ)) x.1‖ < 1 :=
      lt_of_le_of_ne (norm_eval_le_one_ext f x.1) h1
    rcases exists_circle_polar (((f : A) : C₀(X, ℂ)) x.1) with ⟨lam, hlam⟩
    suffices hforall : ∀ {r : ℝ}, 0 < r → r < 1 →
        1 - ‖((del f : B) : C₀(Y, ℂ)) y.1‖ ≤
          2 - r - r * ‖((f : A) : C₀(X, ℂ)) x.1‖ by
      by_contra hnot
      push Not at hnot
      let δ : ℝ :=
        ‖((f : A) : C₀(X, ℂ)) x.1‖ - ‖((del f : B) : C₀(Y, ℂ)) y.1‖
      have hδ : 0 < δ := sub_pos.mpr hnot
      let r : ℝ := max (1 / 2) (1 - δ / 4)
      have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      have hr1 : r < 1 := max_lt (by norm_num) (by linarith)
      have h1r : 1 - r ≤ δ / 4 := by
        have : 1 - δ / 4 ≤ r := le_max_right _ _
        linarith
      have hbound := hforall hr0 hr1
      have hfx_le1 : ‖((f : A) : C₀(X, ℂ)) x.1‖ ≤ 1 := norm_eval_le_one_ext f x.1
      nlinarith
    intro r hr0 hr1
    rcases lem18_exists_radial_comb_mem_valAtSet hA f x.2 hlt lam hlam hr0 hr1 with
      ⟨g, h, -, hh_eq, hh_val⟩
    have hdelh_mem : del h ∈
        valAtSet B (inducedCircleMap hA hB del x lam)
          (inducedBoundaryMap hA hB del x).1 := by
      rw [← image_valAtSet_eq_induced]; exact ⟨h, hh_val, rfl⟩
    rw [(lem14_inducedMaps_inv hA hB del).2.2.2 y] at hdelh_mem
    have hhf_dist : dist h f ≤ 2 - r - r * ‖((f : A) : C₀(X, ℂ)) x.1‖ := by
      rw [Subtype.dist_eq, dist_eq_norm, hh_eq]
      have hsub : r • (f : A) +
          ((1 - r * ‖((f : A) : C₀(X, ℂ)) x.1‖) * (lam : ℂ)) • (g : A) - (f : A) =
          ((r - 1 : ℝ) : ℂ) • (f : A) +
            ((1 - r * ‖((f : A) : C₀(X, ℂ)) x.1‖) * (lam : ℂ)) • (g : A) := by
        apply Subtype.ext
        ext z
        simp only [AddSubgroupClass.coe_sub, NonUnitalSubalgebra.coe_add,
          NonUnitalSubalgebra.coe_smul, sub_apply, add_apply, smul_apply, Complex.real_smul,
          smul_eq_mul]
        push_cast; ring
      rw [hsub]
      have h1ra_nonneg : 0 ≤ 1 - r * ‖((f : A) : C₀(X, ℂ)) x.1‖ := by
        nlinarith [norm_nonneg (((f : A) : C₀(X, ℂ)) x.1)]
      have hterm1 : ‖((r - 1 : ℝ) : ℂ) • (f : A)‖ = 1 - r := by
        rw [norm_smul, norm_eq_of_mem_sphere f, Complex.norm_real,
          Real.norm_of_nonpos (sub_nonpos.mpr hr1.le), neg_sub, mul_one]
      have hterm2 : ‖((1 - (r : ℂ) * (‖((f : A) : C₀(X, ℂ)) x.1‖ : ℂ)) * (lam : ℂ)) • (g : A)‖ =
          1 - r * ‖((f : A) : C₀(X, ℂ)) x.1‖ := by
        have hcast : (1 - (r : ℂ) * (‖((f : A) : C₀(X, ℂ)) x.1‖ : ℂ)) =
            ((1 - r * ‖((f : A) : C₀(X, ℂ)) x.1‖ : ℝ) : ℂ) := by push_cast; ring
        rw [hcast, norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1ra_nonneg,
          Circle.norm_coe, mul_one, norm_eq_of_mem_sphere g, mul_one]
      calc ‖((r - 1 : ℝ) : ℂ) • (f : A) +
            ((1 - (r : ℂ) * (‖((f : A) : C₀(X, ℂ)) x.1‖ : ℂ)) * (lam : ℂ)) • (g : A)‖
        _ ≤ ‖((r - 1 : ℝ) : ℂ) • (f : A)‖ +
              ‖((1 - (r : ℂ) * (‖((f : A) : C₀(X, ℂ)) x.1‖ : ℂ)) * (lam : ℂ)) • (g : A)‖ :=
            norm_add_le _ _
        _ = (1 - r) + (1 - r * ‖((f : A) : C₀(X, ℂ)) x.1‖) := by rw [hterm1, hterm2]
        _ = 2 - r - r * ‖((f : A) : C₀(X, ℂ)) x.1‖ := by ring
    calc 1 - ‖((del f : B) : C₀(Y, ℂ)) y.1‖
      _ = ‖((del h : B) : C₀(Y, ℂ)) y.1‖ - ‖((del f : B) : C₀(Y, ℂ)) y.1‖ := by
          rw [mem_valAtSet_iff.mp hdelh_mem, Circle.norm_coe]
      _ ≤ ‖(((del h : B) : C₀(Y, ℂ)) - ((del f : B) : C₀(Y, ℂ))) y.1‖ := by
          rw [sub_apply]; exact norm_sub_norm_le _ _
      _ ≤ ‖((del h : B) : C₀(Y, ℂ)) - ((del f : B) : C₀(Y, ℂ))‖ :=
          ZeroAtInftyContinuousMap.norm_coe_le_norm
            (((del h : B) : C₀(Y, ℂ)) - ((del f : B) : C₀(Y, ℂ))) y.1
      _ = dist (del h) (del f) := by rw [Subtype.dist_eq, dist_eq_norm]; rfl
      _ = dist h f := del.dist_eq h f
      _ ≤ 2 - r - r * ‖((f : A) : C₀(X, ℂ)) x.1‖ := hhf_dist

/-- **Norm preservation on Choquet boundaries** (`main.tex:1029`):
`|Δ(f)(y)| = |f(ψ(y))|` for all `f ∈ S(A)` and `y ∈ Ch(B)`. -/
theorem norm_eval_image_eq [T2Space X] [T2Space Y]
    {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} {B : NonUnitalSubalgebra ℂ C₀(Y, ℂ)}
    (hA : IsUniformlyClosedFunctionAlgebra A) (hB : IsUniformlyClosedFunctionAlgebra B)
    (del : Metric.sphere (0 : A) 1 ≃ᵢ Metric.sphere (0 : B) 1)
    (f : Metric.sphere (0 : A) 1) (y : choquetBoundary B) :
    ‖((del f : B) : C₀(Y, ℂ)) y.1‖ =
      ‖((f : A) : C₀(X, ℂ)) (inducedBoundaryMap hB hA del.symm y).1‖ := by
  refine le_antisymm ?_ (norm_eval_image_le hA hB del f y)
  have hsymm := norm_eval_image_le hB hA del.symm (del f) (inducedBoundaryMap hB hA del.symm y)
  rwa [del.symm_symm, del.symm_apply_apply, (lem14_inducedMaps_inv hA hB del).2.2.2 y] at hsymm

/-- **Polar evaluation formula on Choquet boundaries** (`\eqref{eq alphax module of f}`):
`Δ(f)(y) = α_{ψ(y)}(λ) |f(ψ(y))|` where `f(ψ(y)) = |f(ψ(y))| λ`. -/
theorem eval_image_eq_inducedCircleMap_mul_norm [T2Space X] [T2Space Y]
    {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} {B : NonUnitalSubalgebra ℂ C₀(Y, ℂ)}
    (hA : IsUniformlyClosedFunctionAlgebra A) (hB : IsUniformlyClosedFunctionAlgebra B)
    (del : Metric.sphere (0 : A) 1 ≃ᵢ Metric.sphere (0 : B) 1)
    (f : Metric.sphere (0 : A) 1) (y : choquetBoundary B) (lam : Circle)
    (hlam : ((f : A) : C₀(X, ℂ)) (inducedBoundaryMap hB hA del.symm y).1 =
      ‖((f : A) : C₀(X, ℂ)) (inducedBoundaryMap hB hA del.symm y).1‖ • (lam : ℂ)) :
    ((del f : B) : C₀(Y, ℂ)) y.1 =
      (inducedCircleMap hA hB del (inducedBoundaryMap hB hA del.symm y) lam : ℂ) *
        ‖((f : A) : C₀(X, ℂ)) (inducedBoundaryMap hB hA del.symm y).1‖ := by
  let x : choquetBoundary A := inducedBoundaryMap hB hA del.symm y
  let w : ℂ := ((del f : B) : C₀(Y, ℂ)) y.1
  let s : ℝ := ‖((f : A) : C₀(X, ℂ)) x.1‖
  have hwnorm : ‖w‖ = s := norm_eval_image_eq hA hB del f y
  by_cases hs0 : s = 0
  · have hw0 : w = 0 := norm_eq_zero.mp (hwnorm.trans hs0)
    change w = (inducedCircleMap hA hB del x lam : ℂ) * (s : ℂ)
    rw [hw0, hs0, Complex.ofReal_zero, mul_zero]
  · have hspos : 0 < s := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hs0)
    by_cases hs1 : s = 1
    · have hf_mem : f ∈ valAtSet A lam x.1 := by
        rw [mem_valAtSet_iff, hlam]
        change s • (lam : ℂ) = (lam : ℂ)
        rw [hs1, one_smul]
      have hdelf_mem : del f ∈
          valAtSet B (inducedCircleMap hA hB del x lam)
            (inducedBoundaryMap hA hB del x).1 := by
        rw [← image_valAtSet_eq_induced]; exact ⟨f, hf_mem, rfl⟩
      rw [(lem14_inducedMaps_inv hA hB del).2.2.2 y] at hdelf_mem
      have hdelf_y : w = (inducedCircleMap hA hB del x lam : ℂ) := mem_valAtSet_iff.mp hdelf_mem
      change w = (inducedCircleMap hA hB del x lam : ℂ) * (s : ℂ)
      rw [hdelf_y, hs1, Complex.ofReal_one, mul_one]
    · have hslt : s < 1 := lt_of_le_of_ne (norm_eval_le_one_ext f x.1) hs1
      let u : ℂ := (inducedCircleMap hA hB del x lam : ℂ)
      have hunorm : ‖u‖ = 1 := Circle.norm_coe _
      have hdist_le : ‖u - w‖ ≤ 1 - s := by
        by_contra hnot
        push Not at hnot
        let δ : ℝ := ‖u - w‖ - (1 - s)
        have hδ : 0 < δ := sub_pos.mpr hnot
        let r : ℝ := max (1 / 2) (1 - δ / 4)
        have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
        have hr1 : r < 1 := max_lt (by norm_num) (by linarith)
        rcases lem18_exists_radial_comb_mem_valAtSet hA f x.2 hslt lam hlam hr0 hr1 with
          ⟨g, h, -, hh_eq, hh_val⟩
        have hdelh_mem : del h ∈
            valAtSet B (inducedCircleMap hA hB del x lam)
              (inducedBoundaryMap hA hB del x).1 := by
          rw [← image_valAtSet_eq_induced]; exact ⟨h, hh_val, rfl⟩
        rw [(lem14_inducedMaps_inv hA hB del).2.2.2 y] at hdelh_mem
        have huw_le : ‖u - w‖ ≤ 2 - r - r * s := by
          calc ‖u - w‖
            _ = ‖(((del h : B) : C₀(Y, ℂ)) - ((del f : B) : C₀(Y, ℂ))) y.1‖ := by
                rw [sub_apply, mem_valAtSet_iff.mp hdelh_mem]
            _ ≤ ‖((del h : B) : C₀(Y, ℂ)) - ((del f : B) : C₀(Y, ℂ))‖ :=
                ZeroAtInftyContinuousMap.norm_coe_le_norm
                  (((del h : B) : C₀(Y, ℂ)) - ((del f : B) : C₀(Y, ℂ))) y.1
            _ = dist (del h) (del f) := by rw [Subtype.dist_eq, dist_eq_norm]; rfl
            _ = dist h f := del.dist_eq h f
            _ ≤ 2 - r - r * s := by
                rw [Subtype.dist_eq, dist_eq_norm, hh_eq]
                have hsub : r • (f : A) + ((1 - r * s) * (lam : ℂ)) • (g : A) - (f : A) =
                    ((r - 1 : ℝ) : ℂ) • (f : A) + ((1 - r * s) * (lam : ℂ)) • (g : A) := by
                  apply Subtype.ext
                  ext z
                  simp only [AddSubgroupClass.coe_sub, NonUnitalSubalgebra.coe_add,
                    NonUnitalSubalgebra.coe_smul, sub_apply, add_apply, smul_apply,
                    Complex.real_smul, smul_eq_mul]
                  push_cast; ring
                rw [hsub]
                have h1ra : 0 ≤ 1 - r * s := by nlinarith
                have hterm1 : ‖((r - 1 : ℝ) : ℂ) • (f : A)‖ = 1 - r := by
                  rw [norm_smul, norm_eq_of_mem_sphere f, Complex.norm_real,
                    Real.norm_of_nonpos (sub_nonpos.mpr hr1.le), neg_sub, mul_one]
                have hterm2 : ‖((1 - (r : ℂ) * (s : ℂ)) * (lam : ℂ)) • (g : A)‖ = 1 - r * s := by
                  have hcast : (1 - (r : ℂ) * (s : ℂ)) = ((1 - r * s : ℝ) : ℂ) := by
                    push_cast; ring
                  rw [hcast, norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1ra,
                    Circle.norm_coe, mul_one, norm_eq_of_mem_sphere g, mul_one]
                calc ‖((r - 1 : ℝ) : ℂ) • (f : A) +
                      ((1 - (r : ℂ) * (s : ℂ)) * (lam : ℂ)) • (g : A)‖
                  _ ≤ ‖((r - 1 : ℝ) : ℂ) • (f : A)‖ +
                        ‖((1 - (r : ℂ) * (s : ℂ)) * (lam : ℂ)) • (g : A)‖ := norm_add_le _ _
                  _ = (1 - r) + (1 - r * s) := by rw [hterm1, hterm2]
                  _ = 2 - r - r * s := by ring
        have h1r : 1 - r ≤ δ / 4 := by
          have : 1 - δ / 4 ≤ r := le_max_right _ _
          linarith
        nlinarith
      have hdist_eq : ‖u - w‖ = 1 - s :=
        le_antisymm hdist_le (by have := norm_sub_norm_le u w; linarith)
      have husq : u.re * u.re + u.im * u.im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hunorm]; norm_num
      have hwsq : w.re * w.re + w.im * w.im = s ^ 2 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hwnorm]
      have hsubsq : (u - w).re * (u - w).re + (u - w).im * (u - w).im = (1 - s) ^ 2 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hdist_eq]
      simp only [Complex.sub_re, Complex.sub_im] at hsubsq
      have hdot : u.re * w.re + u.im * w.im = s := by linarith
      have hcross : (u.re * w.im - u.im * w.re) ^ 2 = 0 := by
        have hid : (u.re * w.re + u.im * w.im) ^ 2 + (u.re * w.im - u.im * w.re) ^ 2 =
            (u.re * u.re + u.im * u.im) * (w.re * w.re + w.im * w.im) := by ring
        rw [hdot, husq, hwsq] at hid
        linarith
      have hcross0 : u.re * w.im - u.im * w.re = 0 := sq_eq_zero_iff.mp hcross
      have hprod_eq : u * star w = (s : ℂ) := by
        apply Complex.ext
        · simp [Complex.mul_re, hdot]
        · simp [Complex.mul_im]; linarith
      have hmul_w : u * (star w * w) = (s : ℂ) * w := by
        rw [← mul_assoc, hprod_eq]
      have hstar_w : star w * w = ((s : ℂ) ^ 2) := by
        change starRingEnd ℂ w * w = (s : ℂ) ^ 2
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hwnorm]
        push_cast; ring
      rw [hstar_w] at hmul_w
      have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0
      exact mul_left_cancel₀ hsC (by linear_combination -hmul_w)

/-- The subset `K_+ ⊆ Ch(A)` of Choquet boundary points where `α_x` is a rotation. -/
def rotBoundarySet [T2Space X] [T2Space Y]
    {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} {B : NonUnitalSubalgebra ℂ C₀(Y, ℂ)}
    (hA : IsUniformlyClosedFunctionAlgebra A) (hB : IsUniformlyClosedFunctionAlgebra B)
    (del : Metric.sphere (0 : A) 1 ≃ᵢ Metric.sphere (0 : B) 1) :
    Set (choquetBoundary A) :=
  {x : choquetBoundary A |
    ∀ lam : Circle,
      (inducedCircleMap hA hB del x lam : ℂ) =
        (inducedCircleMap hA hB del x 1 : ℂ) * (lam : ℂ)}

/-- **Weighted composition representation on `S(A)`**
(`\eqref{eq Delta f is a weighted composition}`): for `f ∈ S(A)` and `y ∈ Ch(B)`, letting
`x = ψ(y)`, `Δ(f)(y) = α_x(1) f(x)` if `x ∈ K_+` and `Δ(f)(y) = α_x(1) star (f(x))` if `x ∉ K_+`. -/
theorem eval_image_weighted_composition [T2Space X] [T2Space Y]
    {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} {B : NonUnitalSubalgebra ℂ C₀(Y, ℂ)}
    (hA : IsUniformlyClosedFunctionAlgebra A) (hB : IsUniformlyClosedFunctionAlgebra B)
    (del : Metric.sphere (0 : A) 1 ≃ᵢ Metric.sphere (0 : B) 1)
    (f : Metric.sphere (0 : A) 1) (y : choquetBoundary B) :
    let x := inducedBoundaryMap hB hA del.symm y
    ((del f : B) : C₀(Y, ℂ)) y.1 =
      @ite _ (x ∈ rotBoundarySet hA hB del) (Classical.propDecidable _)
        ((inducedCircleMap hA hB del x 1 : ℂ) * ((f : A) : C₀(X, ℂ)) x.1)
        ((inducedCircleMap hA hB del x 1 : ℂ) * star (((f : A) : C₀(X, ℂ)) x.1)) := by
  intro x
  rcases exists_circle_polar (((f : A) : C₀(X, ℂ)) x.1) with ⟨lam, hlam⟩
  rw [eval_image_eq_inducedCircleMap_mul_norm hA hB del f y lam hlam]
  split_ifs with hx
  · rw [hx lam]
    calc (inducedCircleMap hA hB del x 1 : ℂ) * (lam : ℂ) *
          ↑‖((f : A) : C₀(X, ℂ)) x.1‖
      _ = (inducedCircleMap hA hB del x 1 : ℂ) *
            (‖((f : A) : C₀(X, ℂ)) x.1‖ • (lam : ℂ)) := by
          rw [Complex.real_smul]; ring
      _ = (inducedCircleMap hA hB del x 1 : ℂ) * ((f : A) : C₀(X, ℂ)) x.1 := by rw [← hlam]
  · have hconj : ∀ mu : Circle,
        (inducedCircleMap hA hB del x mu : ℂ) =
          (inducedCircleMap hA hB del x 1 : ℂ) * star (mu : ℂ) :=
      (inducedCircleMap_dichotomy hA hB del x).resolve_left hx
    rw [hconj lam]
    have hstar : star (((f : A) : C₀(X, ℂ)) x.1) =
        ↑‖((f : A) : C₀(X, ℂ)) x.1‖ * star (lam : ℂ) := by
      conv_lhs => rw [hlam]
      rw [Complex.real_smul, star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm]
    rw [hstar]; ring

/-- Positive homogeneous extension `T : A → B` of `Δ : S(A) ≃ᵢ S(B)` (`main.tex:1108`). -/
noncomputable def homogExtension
    {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} {B : NonUnitalSubalgebra ℂ C₀(Y, ℂ)}
    (del : Metric.sphere (0 : A) 1 ≃ᵢ Metric.sphere (0 : B) 1) (g : A) : B := by
  classical
  exact if hg : g = 0 then 0
    else ‖g‖ • (del ⟨‖g‖⁻¹ • g, by
      rw [mem_sphere_zero_iff_norm, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg g)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg)]⟩ : B)

@[simp]
theorem homogExtension_zero
    {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} {B : NonUnitalSubalgebra ℂ C₀(Y, ℂ)}
    (del : Metric.sphere (0 : A) 1 ≃ᵢ Metric.sphere (0 : B) 1) :
    homogExtension del 0 = 0 := by
  simp [homogExtension]

private lemma homogExtension_apply_of_ne_zero
    {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} {B : NonUnitalSubalgebra ℂ C₀(Y, ℂ)}
    (del : Metric.sphere (0 : A) 1 ≃ᵢ Metric.sphere (0 : B) 1)
    {g : A} (hg : g ≠ 0) :
    homogExtension del g =
      ‖g‖ • (del ⟨‖g‖⁻¹ • g, by
        rw [mem_sphere_zero_iff_norm, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg g)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg)]⟩ : B) := by
  simp [homogExtension, hg]

@[simp]
theorem homogExtension_sphere
    {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} {B : NonUnitalSubalgebra ℂ C₀(Y, ℂ)}
    (del : Metric.sphere (0 : A) 1 ≃ᵢ Metric.sphere (0 : B) 1)
    (f : Metric.sphere (0 : A) 1) :
    homogExtension del f.1 = (del f).1 := by
  have hne : f.1 ≠ 0 := by
    intro h0; have := norm_eq_of_mem_sphere f; simp [h0] at this
  rw [homogExtension_apply_of_ne_zero del hne]
  have hsub : (⟨‖f.1‖⁻¹ • f.1, by
      rw [mem_sphere_zero_iff_norm, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg f.1)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]⟩ : Metric.sphere (0 : A) 1) = f := by
    apply Subtype.ext
    dsimp only
    rw [norm_eq_of_mem_sphere f, inv_one, one_smul]
  rw [hsub, norm_eq_of_mem_sphere f, one_smul]

/-- Weighted composition formula on `Ch(B)` for the homogeneous extension `homogExtension del`. -/
theorem homogExtension_eval_choquetBoundary [T2Space X] [T2Space Y]
    {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} {B : NonUnitalSubalgebra ℂ C₀(Y, ℂ)}
    (hA : IsUniformlyClosedFunctionAlgebra A) (hB : IsUniformlyClosedFunctionAlgebra B)
    (del : Metric.sphere (0 : A) 1 ≃ᵢ Metric.sphere (0 : B) 1)
    (g : A) (y : choquetBoundary B) :
    let x := inducedBoundaryMap hB hA del.symm y
    ((homogExtension del g : B) : C₀(Y, ℂ)) y.1 =
      @ite _ (x ∈ rotBoundarySet hA hB del) (Classical.propDecidable _)
        ((inducedCircleMap hA hB del x 1 : ℂ) * ((g : A) : C₀(X, ℂ)) x.1)
        ((inducedCircleMap hA hB del x 1 : ℂ) * star (((g : A) : C₀(X, ℂ)) x.1)) := by
  intro x
  by_cases hg : g = 0
  · subst hg
    simp [homogExtension_zero]
  · let u : Metric.sphere (0 : A) 1 := ⟨‖g‖⁻¹ • g, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg g)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg)]⟩
    have hT_eq : homogExtension del g = ‖g‖ • (del u).1 :=
      homogExtension_apply_of_ne_zero del hg
    have hu_eval : ((u : A) : C₀(X, ℂ)) x.1 = ‖g‖⁻¹ * ((g : A) : C₀(X, ℂ)) x.1 := by
      change ((‖g‖⁻¹ : ℝ) • ((g : A) : C₀(X, ℂ))) x.1 = _
      rw [smul_apply, Complex.real_smul, mul_comm]
    have hTu_eval : ((homogExtension del g : B) : C₀(Y, ℂ)) y.1 =
        (‖g‖ : ℂ) * ((del u : B) : C₀(Y, ℂ)) y.1 := by
      rw [hT_eq]
      change ((‖g‖ : ℝ) • ((del u : B) : C₀(Y, ℂ))) y.1 = _
      rw [smul_apply, Complex.real_smul]
    have hnorm_ne0 : (‖g‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hg)
    rw [hTu_eval, eval_image_weighted_composition hA hB del u y]
    dsimp only [x] at hu_eval
    split_ifs with hx
    · rw [hu_eval]
      have hc : (‖g‖ : ℂ) *
            ((inducedCircleMap hA hB del (inducedBoundaryMap hB hA del.symm y) 1 : ℂ) *
              ((‖g‖⁻¹ : ℝ) * ((g : A) : C₀(X, ℂ)) (inducedBoundaryMap hB hA del.symm y).1)) =
          ((‖g‖ : ℂ) * (‖g‖ : ℂ)⁻¹) *
            ((inducedCircleMap hA hB del x 1 : ℂ) * ((g : A) : C₀(X, ℂ)) x.1) := by
        dsimp only [x]; push_cast; ring
      rw [hc, mul_inv_cancel₀ hnorm_ne0, one_mul]
    · rw [hu_eval, star_mul, Complex.star_def, Complex.conj_ofReal]
      have hc : (‖g‖ : ℂ) *
            ((inducedCircleMap hA hB del (inducedBoundaryMap hB hA del.symm y) 1 : ℂ) *
              (star (((g : A) : C₀(X, ℂ)) (inducedBoundaryMap hB hA del.symm y).1) *
                (‖g‖⁻¹ : ℝ))) =
          ((‖g‖ : ℂ) * (‖g‖ : ℂ)⁻¹) *
            ((inducedCircleMap hA hB del x 1 : ℂ) * star (((g : A) : C₀(X, ℂ)) x.1)) := by
        dsimp only [x]; push_cast; ring
      exact hc.trans (by rw [mul_inv_cancel₀ hnorm_ne0, one_mul]; rfl)

/-- The homogeneous extension `homogExtension del` is a surjective isometry `A ≃ᵢ B` fixing `0`. -/
noncomputable def homogIsometryEquiv [T2Space X] [T2Space Y]
    {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} {B : NonUnitalSubalgebra ℂ C₀(Y, ℂ)}
    (hA : IsUniformlyClosedFunctionAlgebra A) (hB : IsUniformlyClosedFunctionAlgebra B)
    (del : Metric.sphere (0 : A) 1 ≃ᵢ Metric.sphere (0 : B) 1) :
    A ≃ᵢ B where
  toFun := homogExtension del
  invFun := homogExtension del.symm
  left_inv g := by
    by_cases hg : g = 0
    · simp [hg]
    · have hne0 : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
      let u : Metric.sphere (0 : A) 1 := ⟨‖g‖⁻¹ • g, by
        rw [mem_sphere_zero_iff_norm, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg g)), inv_mul_cancel₀ hne0]⟩
      have hTu_ne0 : ‖g‖ • (del u).1 ≠ 0 := by
        intro h0
        have hn : ‖‖g‖ • (del u).1‖ = 0 := by rw [h0, norm_zero]
        rw [norm_smul, Real.norm_of_nonneg (norm_nonneg g), norm_eq_of_mem_sphere (del u),
          mul_one] at hn
        exact hne0 hn
      have hnorm_Tu : ‖‖g‖ • (del u).1‖ = ‖g‖ := by
        rw [norm_smul, Real.norm_of_nonneg (norm_nonneg g), norm_eq_of_mem_sphere (del u), mul_one]
      rw [homogExtension_apply_of_ne_zero del hg]
      change homogExtension del.symm (‖g‖ • (del u).1) = g
      rw [homogExtension_apply_of_ne_zero del.symm hTu_ne0]
      have hsub : (⟨‖‖g‖ • (del u).1‖⁻¹ • (‖g‖ • (del u).1), by
            rw [mem_sphere_zero_iff_norm, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
              inv_mul_cancel₀ (norm_ne_zero_iff.mpr hTu_ne0)]⟩ : Metric.sphere (0 : B) 1) =
          del u := by
        apply Subtype.ext
        dsimp only
        rw [hnorm_Tu, smul_smul, inv_mul_cancel₀ hne0, one_smul]
      rw [hsub, del.symm_apply_apply, hnorm_Tu]
      change ‖g‖ • (‖g‖⁻¹ • g) = g
      rw [smul_smul, mul_inv_cancel₀ hne0, one_smul]
  right_inv b := by
    by_cases hb : b = 0
    · simp [hb]
    · have hne0 : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
      let v : Metric.sphere (0 : B) 1 := ⟨‖b‖⁻¹ • b, by
        rw [mem_sphere_zero_iff_norm, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg b)), inv_mul_cancel₀ hne0]⟩
      have hTv_ne0 : ‖b‖ • (del.symm v).1 ≠ 0 := by
        intro h0
        have hn : ‖‖b‖ • (del.symm v).1‖ = 0 := by rw [h0, norm_zero]
        rw [norm_smul, Real.norm_of_nonneg (norm_nonneg b), norm_eq_of_mem_sphere (del.symm v),
          mul_one] at hn
        exact hne0 hn
      have hnorm_Tv : ‖‖b‖ • (del.symm v).1‖ = ‖b‖ := by
        rw [norm_smul, Real.norm_of_nonneg (norm_nonneg b), norm_eq_of_mem_sphere (del.symm v),
          mul_one]
      rw [homogExtension_apply_of_ne_zero del.symm hb]
      change homogExtension del (‖b‖ • (del.symm v).1) = b
      rw [homogExtension_apply_of_ne_zero del hTv_ne0]
      have hsub : (⟨‖‖b‖ • (del.symm v).1‖⁻¹ • (‖b‖ • (del.symm v).1), by
            rw [mem_sphere_zero_iff_norm, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
              inv_mul_cancel₀ (norm_ne_zero_iff.mpr hTv_ne0)]⟩ : Metric.sphere (0 : A) 1) =
          del.symm v := by
        apply Subtype.ext
        dsimp only
        rw [hnorm_Tv, smul_smul, inv_mul_cancel₀ hne0, one_smul]
      rw [hsub, del.apply_symm_apply, hnorm_Tv]
      change ‖b‖ • (‖b‖⁻¹ • b) = b
      rw [smul_smul, mul_inv_cancel₀ hne0, one_smul]
  isometry_toFun := by
    refine Isometry.of_dist_eq fun g₁ g₂ => ?_
    rw [dist_eq_norm, dist_eq_norm]
    by_cases hdiff : g₁ = g₂
    · simp [hdiff]
    · have hne_g : g₁ - g₂ ≠ 0 := sub_ne_zero.mpr hdiff
      have hne_T : homogExtension del g₁ - homogExtension del g₂ ≠ 0 := by
        intro h0
        have heq : homogExtension del g₁ = homogExtension del g₂ := sub_eq_zero.mp h0
        by_cases hg₁ : g₁ = 0
        · subst hg₁
          rw [homogExtension_zero] at heq
          by_cases hg₂ : g₂ = 0
          · exact hdiff hg₂.symm
          · have hnorm_g₂ : ‖g₂‖ ≠ 0 := norm_ne_zero_iff.mpr hg₂
            let u₂ : Metric.sphere (0 : A) 1 := ⟨‖g₂‖⁻¹ • g₂, by
              rw [mem_sphere_zero_iff_norm, norm_smul,
                Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg g₂)), inv_mul_cancel₀ hnorm_g₂]⟩
            rw [homogExtension_apply_of_ne_zero del hg₂] at heq
            have hn : ‖‖g₂‖ • (del u₂).1‖ = 0 := by rw [← heq, norm_zero]
            rw [norm_smul, Real.norm_of_nonneg (norm_nonneg g₂), norm_eq_of_mem_sphere (del u₂),
              mul_one] at hn
            exact hnorm_g₂ hn
        · by_cases hg₂ : g₂ = 0
          · subst hg₂
            rw [homogExtension_zero] at heq
            have hnorm_g₁ : ‖g₁‖ ≠ 0 := norm_ne_zero_iff.mpr hg₁
            let u₁ : Metric.sphere (0 : A) 1 := ⟨‖g₁‖⁻¹ • g₁, by
              rw [mem_sphere_zero_iff_norm, norm_smul,
                Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg g₁)), inv_mul_cancel₀ hnorm_g₁]⟩
            rw [homogExtension_apply_of_ne_zero del hg₁] at heq
            have hn : ‖‖g₁‖ • (del u₁).1‖ = 0 := by rw [heq, norm_zero]
            rw [norm_smul, Real.norm_of_nonneg (norm_nonneg g₁), norm_eq_of_mem_sphere (del u₁),
              mul_one] at hn
            exact hnorm_g₁ hn
          · have hpos₁ : 0 < ‖g₁‖ := norm_pos_iff.mpr hg₁
            let u₁ : Metric.sphere (0 : A) 1 := ⟨‖g₁‖⁻¹ • g₁, by
              rw [mem_sphere_zero_iff_norm, norm_smul,
                Real.norm_of_nonneg (inv_nonneg.mpr hpos₁.le), inv_mul_cancel₀ hpos₁.ne']⟩
            have : Nonempty X := nonempty_of_mem_sphere_ext u₁
            rcases exists_mem_choquetBoundary_norm_eq hA (g₁ - g₂).2 with ⟨x, hxCh, hxnorm⟩
            let y : choquetBoundary B := inducedBoundaryMap hA hB del ⟨x, hxCh⟩
            have hxy : inducedBoundaryMap hB hA del.symm y = ⟨x, hxCh⟩ :=
              (lem14_inducedMaps_inv hA hB del).2.1 ⟨x, hxCh⟩
            have hpt_norm :
                ‖(((homogExtension del g₁ : B) : C₀(Y, ℂ)) -
                  ((homogExtension del g₂ : B) : C₀(Y, ℂ))) y.1‖ =
                ‖((g₁ : C₀(X, ℂ)) - (g₂ : C₀(X, ℂ))) x‖ := by
              rw [sub_apply, sub_apply,
                homogExtension_eval_choquetBoundary hA hB del g₁ y,
                homogExtension_eval_choquetBoundary hA hB del g₂ y]
              rw [hxy]
              split_ifs
              · rw [← mul_sub, norm_mul, Circle.norm_coe, one_mul]
              · rw [← mul_sub, ← star_sub, norm_mul, Circle.norm_coe, one_mul, norm_star]
            have hTy_eq : (((homogExtension del g₁ : B) : C₀(Y, ℂ)) -
                ((homogExtension del g₂ : B) : C₀(Y, ℂ))) y.1 = 0 := by
              have : homogExtension del g₁ - homogExtension del g₂ = 0 := sub_eq_zero.mpr heq
              change ((homogExtension del g₁ - homogExtension del g₂ : B) : C₀(Y, ℂ)) y.1 = 0
              rw [this, ZeroMemClass.coe_zero, zero_apply]
            rw [hTy_eq, norm_zero] at hpt_norm
            have hgnorm : ‖(g₁ : C₀(X, ℂ)) - (g₂ : C₀(X, ℂ))‖ = 0 :=
              hxnorm.symm.trans hpt_norm.symm
            exact hne_g (Subtype.ext (norm_eq_zero.mp hgnorm))
      have hpos_T : 0 < ‖homogExtension del g₁ - homogExtension del g₂‖ :=
        norm_pos_iff.mpr hne_T
      let vT : Metric.sphere (0 : B) 1 :=
        ⟨‖homogExtension del g₁ - homogExtension del g₂‖⁻¹ •
          (homogExtension del g₁ - homogExtension del g₂), by
          rw [mem_sphere_zero_iff_norm, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hpos_T.le), inv_mul_cancel₀ hpos_T.ne']⟩
      have : Nonempty Y := nonempty_of_mem_sphere_ext vT
      have hpos_g : 0 < ‖g₁ - g₂‖ := norm_pos_iff.mpr hne_g
      let ug : Metric.sphere (0 : A) 1 := ⟨‖g₁ - g₂‖⁻¹ • (g₁ - g₂), by
        rw [mem_sphere_zero_iff_norm, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hpos_g.le), inv_mul_cancel₀ hpos_g.ne']⟩
      have : Nonempty X := nonempty_of_mem_sphere_ext ug
      have hpt_eq : ∀ y : choquetBoundary B,
          ‖(((homogExtension del g₁ : B) : C₀(Y, ℂ)) -
            ((homogExtension del g₂ : B) : C₀(Y, ℂ))) y.1‖ =
          ‖((g₁ : C₀(X, ℂ)) - (g₂ : C₀(X, ℂ))) (inducedBoundaryMap hB hA del.symm y).1‖ := by
        intro y
        rw [sub_apply, sub_apply,
          homogExtension_eval_choquetBoundary hA hB del g₁ y,
          homogExtension_eval_choquetBoundary hA hB del g₂ y]
        split_ifs
        · rw [← mul_sub, norm_mul, Circle.norm_coe, one_mul]
        · rw [← mul_sub, ← star_sub, norm_mul, Circle.norm_coe, one_mul, norm_star]
      rcases exists_mem_choquetBoundary_norm_eq hB
        (homogExtension del g₁ - homogExtension del g₂).2 with ⟨y₀, hy₀Ch, hy₀norm⟩
      rcases exists_mem_choquetBoundary_norm_eq hA (g₁ - g₂).2 with ⟨x₀, hx₀Ch, hx₀norm⟩
      refine le_antisymm ?_ ?_
      · calc ‖homogExtension del g₁ - homogExtension del g₂‖
          _ = ‖(((homogExtension del g₁ : B) : C₀(Y, ℂ)) -
                ((homogExtension del g₂ : B) : C₀(Y, ℂ))) y₀‖ := hy₀norm.symm
          _ = ‖((g₁ : C₀(X, ℂ)) - (g₂ : C₀(X, ℂ)))
                (inducedBoundaryMap hB hA del.symm ⟨y₀, hy₀Ch⟩).1‖ := hpt_eq ⟨y₀, hy₀Ch⟩
          _ ≤ ‖(g₁ : C₀(X, ℂ)) - (g₂ : C₀(X, ℂ))‖ :=
              ZeroAtInftyContinuousMap.norm_coe_le_norm
                ((g₁ : C₀(X, ℂ)) - (g₂ : C₀(X, ℂ))) _
          _ = ‖g₁ - g₂‖ := rfl
      · let y₁ : choquetBoundary B := inducedBoundaryMap hA hB del ⟨x₀, hx₀Ch⟩
        have hy₁ : inducedBoundaryMap hB hA del.symm y₁ = ⟨x₀, hx₀Ch⟩ :=
          (lem14_inducedMaps_inv hA hB del).2.1 ⟨x₀, hx₀Ch⟩
        calc ‖g₁ - g₂‖
          _ = ‖((g₁ : C₀(X, ℂ)) - (g₂ : C₀(X, ℂ))) x₀‖ := hx₀norm.symm
          _ = ‖(((homogExtension del g₁ : B) : C₀(Y, ℂ)) -
                ((homogExtension del g₂ : B) : C₀(Y, ℂ))) y₁.1‖ := by
              rw [hpt_eq y₁, hy₁]
          _ ≤ ‖((homogExtension del g₁ : B) : C₀(Y, ℂ)) -
                ((homogExtension del g₂ : B) : C₀(Y, ℂ))‖ :=
              ZeroAtInftyContinuousMap.norm_coe_le_norm
                (((homogExtension del g₁ : B) : C₀(Y, ℂ)) -
                  ((homogExtension del g₂ : B) : C₀(Y, ℂ))) y₁.1
          _ = ‖homogExtension del g₁ - homogExtension del g₂‖ := rfl

/-- The surjective real-linear isometric extension `T : A ≃ₗᵢ[ℝ] B` of `Δ : S(A) ≃ᵢ S(B)`
obtained via the Mazur–Ulam theorem. -/
noncomputable def tingleyExtension [T2Space X] [T2Space Y]
    {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} {B : NonUnitalSubalgebra ℂ C₀(Y, ℂ)}
    (hA : IsUniformlyClosedFunctionAlgebra A) (hB : IsUniformlyClosedFunctionAlgebra B)
    (del : Metric.sphere (0 : A) 1 ≃ᵢ Metric.sphere (0 : B) 1) :
    A ≃ₗᵢ[ℝ] B :=
  (homogIsometryEquiv hA hB del).toRealLinearIsometryEquivOfMapZero (homogExtension_zero del)

@[simp]
theorem tingleyExtension_apply_sphere [T2Space X] [T2Space Y]
    {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} {B : NonUnitalSubalgebra ℂ C₀(Y, ℂ)}
    (hA : IsUniformlyClosedFunctionAlgebra A) (hB : IsUniformlyClosedFunctionAlgebra B)
    (del : Metric.sphere (0 : A) 1 ≃ᵢ Metric.sphere (0 : B) 1)
    (f : Metric.sphere (0 : A) 1) :
    tingleyExtension hA hB del f.1 = (del f).1 := by
  have h0 : homogIsometryEquiv hA hB del 0 = 0 := homogExtension_zero del
  rw [tingleyExtension,
    IsometryEquiv.coe_toRealLinearIsometryEquivOfMapZero (homogIsometryEquiv hA hB del) h0]
  exact homogExtension_sphere del f

/-- **Theorem 2.1** (`Theorem \ref{thm1}`): Let `S(A)` and `S(B)` be the unit spheres of two
uniformly closed function algebras `A` and `B` on locally compact Hausdorff spaces `X` and `Y`.
If `Δ : S(A) ≃ᵢ S(B)` is a surjective isometry, then there exists a surjective real-linear
isometry `T : A ≃ₗᵢ[ℝ] B` such that `T = Δ` on `S(A)`. -/
theorem thm1_tingley_function_algebras [T2Space X] [T2Space Y]
    {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} {B : NonUnitalSubalgebra ℂ C₀(Y, ℂ)}
    (hA : IsUniformlyClosedFunctionAlgebra A) (hB : IsUniformlyClosedFunctionAlgebra B)
    (del : Metric.sphere (0 : A) 1 ≃ᵢ Metric.sphere (0 : B) 1) :
    ∃ T : A ≃ₗᵢ[ℝ] B, ∀ f : Metric.sphere (0 : A) 1, T f.1 = (del f).1 :=
  ⟨tingleyExtension hA hB del, tingleyExtension_apply_sphere hA hB del⟩

end FunctionAlgebrasPart2

end Papers.arxiv_2110_11120
