module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjeeva Balasuriya, Erik Bollt, "Globally
   optimal stretching foliations of dynamical systems reveal the organizing skeleton of
   intensive instabilities", arXiv:2101.10387 (v1), https://arxiv.org/abs/2101.10387. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2101_10387.AngleFields

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Restricted Foliations, Angle-Field Integration, and Orthogonality

Restricted codimension-1 foliations on $\Omega_0 = \Omega \setminus I$, uniqueness of the induced
modulo-$\pi$ tangent-line angle field, construction and ODE leaf invariance of restricted
foliations from $C^1$-smooth modulo-$\pi$ angle fields via Picard--Lindelöf integral curves, the
principal stretching foliations $\mathrm{SORF}_{\max}$ and $\mathrm{SORF}_{\min}$, and their
pointwise orthogonality on $\Omega_0$.

## Main declarations

* `Papers.arxiv_2101_10387.RestrictedFoliation`, `RestrictedFoliation.thetaField_unique`,
  `RestrictedFoliation.ext_thetaField`, `RestrictedFoliation.leafOf_eq_angleLeafOf`,
  `Papers.arxiv_2101_10387.angleLeafOf`, `RestrictedFoliation.ofAngleField`,
  `mem_leafOf_ofAngleField_of_ode`.
* `Papers.arxiv_2101_10387.maxRestrictedFoliation`, `minRestrictedFoliation`,
  `orthogonal_max_min_curves`.

## Source correspondence

Corresponds to `optimize_stretching_012531.tex`
(`arXiv:2101.10387v1`): Section 3 (``, lines 268--301, and
``, lines 510--518).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped EuclideanGeometry InnerProductSpace Real

namespace Papers.arxiv_2101_10387

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

private lemma planar_ext {u v : ℝ²} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i <;> assumption
private lemma inner_fin_two (u v : ℝ²) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [mul_comm]
private lemma norm_sq_fin_two (u : ℝ²) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin_two]; ring
private lemma planarPoint_eq_smul_add_smul (x y : ℝ) : EuclideanGeometry.planarPoint x y =
    x • EuclideanGeometry.planarPoint 1 0 + y • EuclideanGeometry.planarPoint 0 1 := by
  apply planar_ext <;> simp

/-! ### Section 1: Line-Angle Injectivity and Tangent Differential Equivalence -/

/-- On `[-\pi/2, \pi/2)`, the doubled-angle map `θ ↦ unitDir (2 * θ)` is injective. -/
theorem eq_of_unitDir_two_mul_eq {θ₁ θ₂ : ℝ} (h₁ : θ₁ ∈ Set.Ico (-Real.pi / 2) (Real.pi / 2))
    (h₂ : θ₂ ∈ Set.Ico (-Real.pi / 2) (Real.pi / 2))
    (heq : EuclideanGeometry.unitDir (2 * θ₁) = EuclideanGeometry.unitDir (2 * θ₂)) : θ₁ = θ₂ := by
  have key : ∀ θ, lineAngle (EuclideanGeometry.unitDir θ) =
      atan2HalfOpen (EuclideanGeometry.unitDir (2 * θ) 1)
        (EuclideanGeometry.unitDir (2 * θ) 0) / 2 := fun θ ↦ by
    rw [lineAngle_def, EuclideanGeometry.unitDir_apply_zero, EuclideanGeometry.unitDir_apply_one,
      EuclideanGeometry.unitDir_apply_zero, EuclideanGeometry.unitDir_apply_one,
      Real.sin_two_mul, Real.cos_two_mul']; ring_nf
  rw [← lineAngle_unitDir h₁, ← lineAngle_unitDir h₂, key, key, heq]

private lemma eq_inner_smul_unitDir_of_sin_sub_cos_eq_zero {v : ℝ²} {θ : ℝ}
    (hzero : Real.sin θ * v 0 - Real.cos θ * v 1 = 0) :
    v = ⟪v, EuclideanGeometry.unitDir θ⟫_ℝ • EuclideanGeometry.unitDir θ := by
  have hsc := Real.cos_sq_add_sin_sq θ
  apply planar_ext <;> simp only [inner_fin_two, PiLp.smul_apply, smul_eq_mul,
    EuclideanGeometry.unitDir_apply_zero, EuclideanGeometry.unitDir_apply_one]
  · linear_combination -v 0 * hsc + Real.sin θ * hzero
  · linear_combination -v 1 * hsc - Real.cos θ * hzero

/-- For a nonzero planar vector `v` and angle `θ ∈ [-π/2, π/2)`, `lineAngle v = θ` holds if and
only if `(sin θ) v₀ - (cos θ) v₁ = 0`. -/
theorem lineAngle_eq_iff_sin_mul_sub_cos_mul_eq_zero {v : ℝ²} (hv : v ≠ 0) {θ : ℝ}
    (hθ : θ ∈ Set.Ico (-Real.pi / 2) (Real.pi / 2)) :
    lineAngle v = θ ↔ Real.sin θ * v 0 - Real.cos θ * v 1 = 0 := by
  refine ⟨fun hla ↦ ?_, fun hzero ↦ ?_⟩
  · have hdir := hla ▸ unitDir_two_mul_lineAngle hv
    have hr : 0 < v 0 ^ 2 + v 1 ^ 2 := norm_sq_fin_two v ▸ sq_pos_of_pos (norm_pos_iff.mpr hv)
    have hc2 : (v 0 ^ 2 + v 1 ^ 2) * (Real.cos θ ^ 2 - Real.sin θ ^ 2) = v 0 ^ 2 - v 1 ^ 2 := by
      rw [← Real.cos_two_mul', show Real.cos (2 * θ) = _ by simpa using congrArg (· 0) hdir,
        mul_inv_cancel_left₀ hr.ne']
    have hs2 : (v 0 ^ 2 + v 1 ^ 2) * (2 * Real.sin θ * Real.cos θ) = 2 * v 0 * v 1 := by
      rw [← Real.sin_two_mul, show Real.sin (2 * θ) = _ by simpa using congrArg (· 1) hdir,
        mul_inv_cancel_left₀ hr.ne']
    have hsq : 2 * (v 0 ^ 2 + v 1 ^ 2) * (Real.sin θ * v 0 - Real.cos θ * v 1) ^ 2 = 0 := by
      linear_combination (v 0 ^ 2 + v 1 ^ 2) ^ 2 * Real.cos_sq_add_sin_sq θ -
        (v 0 ^ 2 - v 1 ^ 2) * hc2 - (2 * v 0 * v 1) * hs2
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_left (by positivity))
  · have hv_eq := eq_inner_smul_unitDir_of_sin_sub_cos_eq_zero hzero
    have hc_ne : ⟪v, EuclideanGeometry.unitDir θ⟫_ℝ ≠ 0 := fun h0 ↦
      hv (by rw [hv_eq, h0, zero_smul])
    rw [hv_eq, lineAngle_smul hc_ne, lineAngle_unitDir hθ]

private lemma eq_inner_smul_unitDir_of_lineAngle_eq {v : ℝ²} (hv : v ≠ 0) {θ : ℝ}
    (hθ : θ ∈ Set.Ico (-Real.pi / 2) (Real.pi / 2)) (hla : lineAngle v = θ) :
    v = ⟪v, EuclideanGeometry.unitDir θ⟫_ℝ • EuclideanGeometry.unitDir θ :=
  eq_inner_smul_unitDir_of_sin_sub_cos_eq_zero
    ((lineAngle_eq_iff_sin_mul_sub_cos_mul_eq_zero hv hθ).mp hla)
private lemma eq_inner_smul_of_lineAngle_eq {v u : ℝ²} (hv : v ≠ 0) (hu : ‖u‖ = 1)
    (hla : lineAngle v = lineAngle u) : v = ⟪v, u⟫_ℝ • u ∧ ⟪v, u⟫_ℝ ≠ 0 := by
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu
  set θ := lineAngle u
  have hv_dir := eq_inner_smul_unitDir_of_lineAngle_eq hv (lineAngle_mem_Ico u) hla
  have hu_dir := eq_inner_smul_unitDir_of_lineAngle_eq hu_ne (lineAngle_mem_Ico u) rfl
  set cv := ⟪v, EuclideanGeometry.unitDir θ⟫_ℝ; set cu := ⟪u, EuclideanGeometry.unitDir θ⟫_ℝ
  have hcu_sq : cu ^ 2 = 1 := by
    have hnorm : ‖cu • EuclideanGeometry.unitDir θ‖ = 1 := hu_dir ▸ hu
    rw [norm_smul, EuclideanGeometry.norm_unitDir, mul_one, Real.norm_eq_abs] at hnorm
    rw [← sq_abs, hnorm, one_pow]
  have hinner : ⟪v, u⟫_ℝ = cv * cu := by
    calc ⟪v, u⟫_ℝ = ⟪cv • EuclideanGeometry.unitDir θ, cu • EuclideanGeometry.unitDir θ⟫_ℝ := by
          rw [← hv_dir, ← hu_dir]
      _ = cv * cu := by rw [real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq, EuclideanGeometry.norm_unitDir, one_pow, mul_one]
  have hveq : v = ⟪v, u⟫_ℝ • u := by
    calc v = cv • EuclideanGeometry.unitDir θ := hv_dir
      _ = (cv * cu) • (cu • EuclideanGeometry.unitDir θ) := by
          rw [smul_smul, mul_assoc, ← sq, hcu_sq, mul_one]
      _ = ⟪v, u⟫_ℝ • u := by rw [← hinner, ← hu_dir]
  exact ⟨hveq, fun h0 ↦ hv (by rw [hveq, h0, zero_smul])⟩
private lemma eq_or_eq_neg_of_norm_eq_one_of_lineAngle_eq {v u : ℝ²} (hv : ‖v‖ = 1) (hu : ‖u‖ = 1)
    (hla : lineAngle v = lineAngle u) : v = u ∨ v = -u := by
  obtain ⟨hveq, _⟩ := eq_inner_smul_of_lineAngle_eq (fun h0 ↦ by simp [h0] at hv) hu hla
  have habs : |⟪v, u⟫_ℝ| = 1 := by
    have hnorm : ‖⟪v, u⟫_ℝ • u‖ = 1 := hveq ▸ hv
    rwa [norm_smul, hu, mul_one, Real.norm_eq_abs] at hnorm
  rcases (abs_eq (zero_le_one' ℝ)).mp habs with h1 | hneg1 <;>
    [exact Or.inl (by rw [hveq, h1, one_smul]); exact Or.inr (by rw [hveq, hneg1, neg_one_smul])]

/-! ### Section 2: Restricted Foliations and Uniqueness of the Induced Angle Field -/

/-- A **restricted foliation** on $\Omega$ partitions $\Omega_0 = \Omega \setminus I$ into disjoint
$C^1$ curves (`leafOf`) covering $\Omega_0$, together with the unique induced tangent-line angle
field $\theta_f : \Omega_0 \to [-\pi/2, \pi/2)$ (`thetaField`, extended by `0` outside $\Omega_0$)
that is $C^1$-smooth modulo $\pi$ on $\Omega_0$. -/
structure RestrictedFoliation (Ω : Opens ℝ²) (F : ℝ² → ℝ²) where
  /-- Leaf $L_p \subseteq \Omega_0$ passing through $p \in \Omega_0$. -/
  leafOf : ℝ² → Set ℝ²
  /-- Every point $p \in \Omega_0$ belongs to `leafOf p`. -/
  mem_leafOf_self : ∀ ⦃p⦄, p ∈ remainingSet Ω F → p ∈ leafOf p
  /-- Every leaf through $p \in \Omega_0$ is contained in $\Omega_0$. -/
  leafOf_subset : ∀ ⦃p⦄, p ∈ remainingSet Ω F → leafOf p ⊆ remainingSet Ω F
  /-- Outside $\Omega_0$, `leafOf` is empty. -/
  leafOf_empty_outside : ∀ ⦃p⦄, p ∉ remainingSet Ω F → leafOf p = ∅
  /-- Disjointness of distinct leaves: if $q \in L_p$ for $p \in \Omega_0$, then $L_q = L_p$. -/
  leafOf_eq_of_mem : ∀ ⦃p q⦄, p ∈ remainingSet Ω F → q ∈ leafOf p → leafOf q = leafOf p
  /-- Induced tangent-line angle field $\theta_f : \mathbb{R}^2 \to [-\pi/2, \pi/2)$. -/
  thetaField : ℝ² → ℝ
  /-- Values of `thetaField` lie in $[-\pi/2, \pi/2)$. -/
  thetaField_mem_Ico : ∀ p, thetaField p ∈ Set.Ico (-Real.pi / 2) (Real.pi / 2)
  /-- Outside $\Omega_0$, `thetaField` vanishes. -/
  thetaField_zero_outside : ∀ p, p ∉ remainingSet Ω F → thetaField p = 0
  /-- Through every $p \in \Omega_0$ passes a $C^1$ regular curve in `leafOf p` tangent to
  `thetaField`. -/
  exists_leaf_curve : ∀ ⦃p⦄, p ∈ remainingSet Ω F → ∃ (ε : ℝ) (γ : ℝ → ℝ²), 0 < ε ∧ γ 0 = p ∧
    ContDiffOn ℝ 1 γ (Set.Ioo (-ε) ε) ∧ ∀ t ∈ Set.Ioo (-ε) ε,
      γ t ∈ leafOf p ∧ deriv γ t ≠ 0 ∧ lineAngle (deriv γ t) = thetaField (γ t)
  /-- Every point $q \in L_p$ is joined to $p$ by a regular $C^1$ curve in $\Omega_0$ tangent to
  `thetaField`. -/
  leafOf_subset_curve : ∀ ⦃p q⦄, p ∈ remainingSet Ω F → q ∈ leafOf p →
    ∃ (γ : ℝ → ℝ²) (a b t₀ t₁ : ℝ), a < b ∧ ContDiffOn ℝ 1 γ (Set.Ioo a b) ∧
      (∀ t ∈ Set.Ioo a b,
        γ t ∈ remainingSet Ω F ∧ deriv γ t ≠ 0 ∧ lineAngle (deriv γ t) = thetaField (γ t)) ∧
      t₀ ∈ Set.Ioo a b ∧ t₁ ∈ Set.Ioo a b ∧ γ t₀ = p ∧ γ t₁ = q
  /-- Maximality of leaves: any regular $C^1$ curve in $\Omega_0$ tangent to `thetaField` stays
  within a single leaf. -/
  mem_leafOf_of_curve : ∀ ⦃γ : ℝ → ℝ²⦄ ⦃a b t₀ t₁ : ℝ⦄, a < b →
    ContDiffOn ℝ 1 γ (Set.Ioo a b) →
    (∀ t ∈ Set.Ioo a b,
      γ t ∈ remainingSet Ω F ∧ deriv γ t ≠ 0 ∧ lineAngle (deriv γ t) = thetaField (γ t)) →
    t₀ ∈ Set.Ioo a b → t₁ ∈ Set.Ioo a b → γ t₁ ∈ leafOf (γ t₀)
  /-- Smoothness modulo $\pi$ of the induced angle field on $\Omega_0$. -/
  contDiffOn_unitDir : ContDiffOn ℝ 1
    (fun p ↦ EuclideanGeometry.unitDir (2 * thetaField p)) (remainingSet Ω F)

namespace RestrictedFoliation

variable {Ω : Opens ℝ²} {F : ℝ² → ℝ²} (f : RestrictedFoliation Ω F)

/-- Two leaves `f.leafOf p` and `f.leafOf q` (`p, q ∈ remainingSet Ω F`) are disjoint whenever
`q ∉ f.leafOf p`. -/
theorem disjoint_leafOf_of_notMem {p q : ℝ²} (hp : p ∈ remainingSet Ω F)
    (hq : q ∈ remainingSet Ω F) (hnot : q ∉ f.leafOf p) : Disjoint (f.leafOf p) (f.leafOf q) :=
  Set.disjoint_left.mpr fun _ hrp hrq ↦ hnot <| by
    rw [← f.leafOf_eq_of_mem hp hrp, f.leafOf_eq_of_mem hq hrq]; exact f.mem_leafOf_self hq

/-- The union of all leaves `f.leafOf p` over `p ∈ remainingSet Ω F` equals `remainingSet Ω F`. -/
theorem biUnion_leafOf_eq_remainingSet :
    (⋃ p ∈ remainingSet Ω F, f.leafOf p) = remainingSet Ω F :=
  Set.Subset.antisymm (Set.iUnion₂_subset fun _ hp ↦ f.leafOf_subset hp)
    (fun _ hp ↦ Set.mem_biUnion hp (f.mem_leafOf_self hp))

/-- **Uniqueness of the induced angle field**: any angle field `θ'` agreeing with
`lineAngle (deriv γ t)` along regular $C^1$ leaf curves of `f` coincides with `f.thetaField` on
`remainingSet Ω F`. -/
theorem thetaField_unique {θ' : ℝ² → ℝ}
    (hθ' : ∀ ⦃p : ℝ²⦄, p ∈ remainingSet Ω F → ∀ ⦃ε : ℝ⦄ ⦃γ : ℝ → ℝ²⦄, 0 < ε → γ 0 = p →
      ContDiffOn ℝ 1 γ (Set.Ioo (-ε) ε) →
      (∀ t ∈ Set.Ioo (-ε) ε, γ t ∈ f.leafOf p ∧ deriv γ t ≠ 0 ∧
        lineAngle (deriv γ t) = f.thetaField (γ t)) →
      ∀ t ∈ Set.Ioo (-ε) ε, lineAngle (deriv γ t) = θ' (γ t)) :
    ∀ p ∈ remainingSet Ω F, θ' p = f.thetaField p := by
  intro p hp; obtain ⟨ε, γ, hε, hγ0, hγc, hγ⟩ := f.exists_leaf_curve hp
  have h0 : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨by linarith, hε⟩
  have h1 := (hγ 0 h0).2.2; have h2 := hθ' hp hε hγ0 hγc hγ 0 h0
  rw [hγ0] at h1 h2; exact h2.symm.trans h1

/-- **Extensionality of restricted foliations by their tangent-line angle field**: two restricted
foliations on `(Ω, F)` whose induced angle fields agree on `remainingSet Ω F` are equal. -/
theorem ext_thetaField {f g : RestrictedFoliation Ω F}
    (h : ∀ p ∈ remainingSet Ω F, f.thetaField p = g.thetaField p) : f = g := by
  have hθ : f.thetaField = g.thetaField := by
    funext p
    by_cases hp : p ∈ remainingSet Ω F
    · exact h p hp
    · rw [f.thetaField_zero_outside p hp, g.thetaField_zero_outside p hp]
  have hleaf : f.leafOf = g.leafOf := by
    funext p
    by_cases hp : p ∈ remainingSet Ω F
    · ext q
      constructor
      · intro hq
        obtain ⟨γ, a, b, t₀, t₁, hab, hc1, hγ, ht₀, ht₁, hγ₀, hγ₁⟩ :=
          f.leafOf_subset_curve hp hq
        rw [← hγ₀, ← hγ₁]
        exact g.mem_leafOf_of_curve hab hc1
          (fun t ht ↦ ⟨(hγ t ht).1, (hγ t ht).2.1, (hγ t ht).2.2.trans (congrFun hθ (γ t))⟩)
          ht₀ ht₁
      · intro hq
        obtain ⟨γ, a, b, t₀, t₁, hab, hc1, hγ, ht₀, ht₁, hγ₀, hγ₁⟩ :=
          g.leafOf_subset_curve hp hq
        rw [← hγ₀, ← hγ₁]
        exact f.mem_leafOf_of_curve hab hc1
          (fun t ht ↦ ⟨(hγ t ht).1, (hγ t ht).2.1,
            (hγ t ht).2.2.trans (congrFun hθ (γ t)).symm⟩)
          ht₀ ht₁
    · rw [f.leafOf_empty_outside hp, g.leafOf_empty_outside hp]
  cases f
  cases g
  simp only [mk.injEq] at *
  exact ⟨hleaf, hθ⟩

end RestrictedFoliation

/-! ### Section 3: Local $C^1$ Unit Vector Fields and Unit-Tangent Integral Curves -/

private lemma exists_Ioo_subset_of_mem_nhds {s : Set ℝ} {t₀ : ℝ} (hs : s ∈ 𝓝 t₀) :
    ∃ δ > 0, Set.Ioo (t₀ - δ) (t₀ + δ) ⊆ s := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hs
  exact ⟨δ, hδ, fun t ht ↦ hball <| Metric.mem_ball.mpr <| by
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩

private lemma contDiffOn_planarPoint {s : Set ℝ²} {f g : ℝ² → ℝ}
    (hf : ContDiffOn ℝ 1 f s) (hg : ContDiffOn ℝ 1 g s) :
    ContDiffOn ℝ 1 (fun q ↦ EuclideanGeometry.planarPoint (f q) (g q)) s :=
  ((hf.smul contDiffOn_const).add (hg.smul contDiffOn_const)).congr
    fun _ _ ↦ planarPoint_eq_smul_add_smul _ _
private lemma contDiffOn_coord {s : Set ℝ²} {D : ℝ² → ℝ²} (hD : ContDiffOn ℝ 1 D s) (i : Fin 2) :
    ContDiffOn ℝ 1 (fun q ↦ D q i) s := by
  let pr : ℝ² →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i; exact pr.contDiff.comp_contDiffOn hD
private lemma halfAngle_identities {c s : ℝ} (hc : -1 < c) (hcs : c ^ 2 + s ^ 2 = 1) :
    let x := Real.sqrt ((1 + c) / 2); let y := s / Real.sqrt (2 * (1 + c))
    x ^ 2 + y ^ 2 = 1 ∧ x ^ 2 - y ^ 2 = c ∧ 2 * x * y = s := by
  intro x y; have hp : 0 < 1 + c := by linarith
  have hx2 : x ^ 2 = (1 + c) / 2 := Real.sq_sqrt (by positivity)
  have hy2 : y ^ 2 = s ^ 2 / (2 * (1 + c)) := by rw [div_pow, Real.sq_sqrt (by positivity)]
  have htwo : 2 * x = Real.sqrt (2 * (1 + c)) := (sq_eq_sq₀ (by positivity)
    (Real.sqrt_nonneg _)).mp <| by rw [mul_pow, hx2, Real.sq_sqrt (by positivity)]; ring
  refine ⟨by rw [hx2, hy2]; field_simp [hp.ne']; linear_combination hcs,
    by rw [hx2, hy2]; field_simp [hp.ne']; linear_combination -hcs,
    by dsimp only [y]; rw [htwo, mul_div_cancel₀ _ (Real.sqrt_pos.mpr (by positivity)).ne']⟩
private lemma norm_and_lineAngle_of_double_angle {v : ℝ²} {θ : ℝ}
    (hθ : θ ∈ Set.Ico (-Real.pi / 2) (Real.pi / 2)) (hsq : v 0 ^ 2 + v 1 ^ 2 = 1)
    (hcos : v 0 ^ 2 - v 1 ^ 2 = Real.cos (2 * θ)) (hsin : 2 * v 0 * v 1 = Real.sin (2 * θ)) :
    ‖v‖ = 1 ∧ lineAngle v = θ := by
  have hnorm : ‖v‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg v), norm_sq_fin_two, hsq, Real.sqrt_one]
  refine ⟨hnorm, eq_of_unitDir_two_mul_eq (lineAngle_mem_Ico v) hθ ?_⟩
  rw [unitDir_two_mul_lineAngle (fun h0 ↦ by simp [h0] at hnorm), hsq, inv_one, one_smul, hcos,
    hsin]; apply planar_ext <;> simp

private lemma exists_open_unitVectorField {U : Set ℝ²} (hU : IsOpen U) {θ : ℝ² → ℝ}
    (hθ_mem : ∀ q ∈ U, θ q ∈ Set.Ico (-Real.pi / 2) (Real.pi / 2))
    (hθ_smooth : ContDiffOn ℝ 1 (fun q ↦ EuclideanGeometry.unitDir (2 * θ q)) U)
    {p : ℝ²} (hp : p ∈ U) : ∃ (V : Set ℝ²) (v : ℝ² → ℝ²), IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧
      ContDiffOn ℝ 1 v V ∧ ∀ q ∈ V, ‖v q‖ = 1 ∧ lineAngle (v q) = θ q := by
  set D : ℝ² → ℝ² := fun q ↦ EuclideanGeometry.unitDir (2 * θ q)
  have hD0 := contDiffOn_coord hθ_smooth 0; have hD1 := contDiffOn_coord hθ_smooth 1
  have hD_sq : ∀ q, D q 0 ^ 2 + D q 1 ^ 2 = 1 := fun q ↦ by simp [D, Real.cos_sq_add_sin_sq]
  have hchart : ∀ (f : ℝ² → ℝ), ContDiffOn ℝ 1 f U → -1 < f p → ∃ (V : Set ℝ²) (x y : ℝ² → ℝ),
      IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧ ContDiffOn ℝ 1 x V ∧ ContDiffOn ℝ 1 y V ∧ ∀ q ∈ V, -1 < f q ∧
        x q = Real.sqrt ((1 + f q) / 2) ∧ y q = D q 1 / Real.sqrt (2 * (1 + f q)) :=
    fun f hf hfp ↦ by
      let V : Set ℝ² := U ∩ f ⁻¹' Set.Ioi (-1)
      have hpos : ∀ q ∈ V, 0 < 1 + f q := fun q hq ↦ by linarith [Set.mem_Ioi.mp hq.2]
      exact ⟨V, _, _, hf.continuousOn.isOpen_inter_preimage hU isOpen_Ioi, ⟨hp, hfp⟩,
        Set.inter_subset_left,
        ContDiffOn.sqrt ((contDiffOn_const.add (hf.mono Set.inter_subset_left)).div_const 2)
          fun q hq ↦ by linarith [hpos q hq],
        (hD1.mono Set.inter_subset_left).div (ContDiffOn.sqrt (contDiffOn_const.mul
          (contDiffOn_const.add (hf.mono Set.inter_subset_left)))
          fun q hq ↦ by linarith [hpos q hq])
          fun q hq ↦ (Real.sqrt_pos.mpr (by linarith [hpos q hq])).ne',
        fun q hq ↦ ⟨hq.2, rfl, rfl⟩⟩
  by_cases hgt : -1 < D p 0
  · obtain ⟨V, x, y, hVo, hpV, hVs, hx, hy, hxy⟩ := hchart _ hD0 hgt
    refine ⟨V, fun q ↦ EuclideanGeometry.planarPoint (x q) (y q), hVo, hpV, hVs,
      contDiffOn_planarPoint hx hy, fun q hq ↦ ?_⟩
    obtain ⟨hfq, hxq, hyq⟩ := hxy q hq
    obtain ⟨h1, h2, h3⟩ := halfAngle_identities (s := D q 1) hfq (hD_sq q)
    refine norm_and_lineAngle_of_double_angle (hθ_mem q (hVs hq)) ?_ ?_ ?_ <;>
      simp only [EuclideanGeometry.planarPoint_apply_zero,
        EuclideanGeometry.planarPoint_apply_one, hxq, hyq] <;>
      linarith [show D q 0 = Real.cos (2 * θ q) by simp [D],
        show D q 1 = Real.sin (2 * θ q) by simp [D]]
  · obtain ⟨V, x, y, hVo, hpV, hVs, hx, hy, hxy⟩ := hchart _ hD0.neg (by linarith)
    refine ⟨V, fun q ↦ EuclideanGeometry.planarPoint (y q) (x q), hVo, hpV, hVs,
      contDiffOn_planarPoint hy hx, fun q hq ↦ ?_⟩
    obtain ⟨hfq, hxq, hyq⟩ := hxy q hq
    obtain ⟨h1, h2, h3⟩ := halfAngle_identities (s := D q 1) hfq (by rw [neg_sq]; exact hD_sq q)
    refine norm_and_lineAngle_of_double_angle (hθ_mem q (hVs hq)) ?_ ?_ ?_ <;>
      simp only [EuclideanGeometry.planarPoint_apply_zero,
        EuclideanGeometry.planarPoint_apply_one, hxq, hyq] <;>
      linarith [show D q 0 = Real.cos (2 * θ q) by simp [D],
        show D q 1 = Real.sin (2 * θ q) by simp [D]]

private lemma hasDerivAt_comp_real {γ : ℝ → ℝ²} {g : ℝ → ℝ} {w : ℝ²} {g' s t : ℝ}
    (hγ : HasDerivAt γ w s) (hg : HasDerivAt g g' t) (hs : s = g t) :
    HasDerivAt (fun r ↦ γ (g r)) (g' • w) t := by
  have hc := (hs ▸ hγ.hasFDerivAt).comp_hasDerivAt t hg
  rw [ContinuousLinearMap.toSpanSingleton_apply] at hc; exact hc
private lemma hasDerivAt_scomp_neg {γ : ℝ → ℝ²} {w : ℝ²} {s t : ℝ} (hγ : HasDerivAt γ w s)
    (hs : s = -t) : HasDerivAt (fun r ↦ γ (-r)) (-w) t := by
  simpa [neg_one_smul] using hasDerivAt_comp_real hγ (hasDerivAt_neg t) hs
private lemma hasDerivAt_scomp_add_const {γ : ℝ → ℝ²} {w : ℝ²} {s t c : ℝ} (hγ : HasDerivAt γ w s)
    (hs : s = t + c) : HasDerivAt (fun r ↦ γ (r + c)) w t := by
  simpa [one_smul] using hasDerivAt_comp_real hγ ((hasDerivAt_id t).add_const c) hs
private lemma subset_of_clopen_in_Ioo {a b : ℝ} {S : Set ℝ} (hsub : S ⊆ Set.Ioo a b)
    (hopen : IsOpen S) (hcopen : IsOpen (Set.Ioo a b \ S)) {t₀ : ℝ} (ht₀ : t₀ ∈ S) :
    Set.Ioo a b ⊆ S := fun t ht ↦ by
  by_contra hnot
  obtain ⟨x, _, hxS, _, hxnot⟩ := isPreconnected_Ioo S (Set.Ioo a b \ S) hopen hcopen
    (fun u hu ↦ (em (u ∈ S)).imp_right fun h ↦ ⟨hu, h⟩) ⟨t₀, hsub ht₀, ht₀⟩ ⟨t, ht, ht, hnot⟩
  exact hxnot hxS

/-- Predicate that `γ : ℝ → ℝ²` on `(a, b)` is a $C^1$ unit-speed curve in `U` tangent to `θ`. -/
def IsUnitTangentCurve (U : Set ℝ²) (θ : ℝ² → ℝ) (γ : ℝ → ℝ²) (a b : ℝ) : Prop :=
  a < b ∧ ContDiffOn ℝ 1 γ (Set.Ioo a b) ∧
    ∀ t ∈ Set.Ioo a b, γ t ∈ U ∧ ‖deriv γ t‖ = 1 ∧ lineAngle (deriv γ t) = θ (γ t)

/-- Definitional unfolding of `IsUnitTangentCurve`. -/
@[simp, grind =]
theorem isUnitTangentCurve_iff (U : Set ℝ²) (θ : ℝ² → ℝ) (γ : ℝ → ℝ²) (a b : ℝ) :
    IsUnitTangentCurve U θ γ a b ↔ a < b ∧ ContDiffOn ℝ 1 γ (Set.Ioo a b) ∧
      ∀ t ∈ Set.Ioo a b, γ t ∈ U ∧ ‖deriv γ t‖ = 1 ∧ lineAngle (deriv γ t) = θ (γ t) := by rfl

/-- The maximal unit-speed integral-curve leaf through `p` inside `U` for the angle field `θ`. -/
def angleLeafOf (U : Set ℝ²) (θ : ℝ² → ℝ) (p : ℝ²) : Set ℝ² :=
  {q ∈ U | ∃ (γ : ℝ → ℝ²) (a b t₀ t₁ : ℝ),
    IsUnitTangentCurve U θ γ a b ∧ t₀ ∈ Set.Ioo a b ∧ t₁ ∈ Set.Ioo a b ∧ γ t₀ = p ∧ γ t₁ = q}

/-- Definitional unfolding of `angleLeafOf`. -/
theorem angleLeafOf_def (U : Set ℝ²) (θ : ℝ² → ℝ) (p : ℝ²) :
    angleLeafOf U θ p =
      {q ∈ U | ∃ (γ : ℝ → ℝ²) (a b t₀ t₁ : ℝ),
        IsUnitTangentCurve U θ γ a b ∧ t₀ ∈ Set.Ioo a b ∧ t₁ ∈ Set.Ioo a b ∧
          γ t₀ = p ∧ γ t₁ = q} := by rfl

/-- Membership characterization for `angleLeafOf`. -/
@[simp, grind =]
theorem mem_angleLeafOf_iff (U : Set ℝ²) (θ : ℝ² → ℝ) (p q : ℝ²) :
    q ∈ angleLeafOf U θ p ↔
      q ∈ U ∧ ∃ (γ : ℝ → ℝ²) (a b t₀ t₁ : ℝ),
        IsUnitTangentCurve U θ γ a b ∧ t₀ ∈ Set.Ioo a b ∧ t₁ ∈ Set.Ioo a b ∧
          γ t₀ = p ∧ γ t₁ = q := by rfl

private lemma IsUnitTangentCurve.hasDerivAt {U : Set ℝ²} {θ : ℝ² → ℝ} {γ : ℝ → ℝ²} {a b t : ℝ}
    (hγ : IsUnitTangentCurve U θ γ a b) (ht : t ∈ Set.Ioo a b) : HasDerivAt γ (deriv γ t) t :=
  ((hγ.2.1.differentiableOn one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt
private lemma IsUnitTangentCurve.continuousAt_and_deriv {U : Set ℝ²} {θ : ℝ² → ℝ} {γ : ℝ → ℝ²}
    {a b t : ℝ} (hγ : IsUnitTangentCurve U θ γ a b) (ht : t ∈ Set.Ioo a b) :
    ContinuousAt γ t ∧ ContinuousAt (deriv γ) t :=
  ⟨(hγ.hasDerivAt ht).continuousAt,
    ((hγ.2.1.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).continuousWithinAt ht).continuousAt
      (isOpen_Ioo.mem_nhds ht)⟩
private lemma IsUnitTangentCurve.neg {U : Set ℝ²} {θ : ℝ² → ℝ} {γ : ℝ → ℝ²} {a b : ℝ}
    (hγ : IsUnitTangentCurve U θ γ a b) : IsUnitTangentCurve U θ (fun t ↦ γ (-t)) (-b) (-a) := by
  refine ⟨neg_lt_neg hγ.1, hγ.2.1.comp contDiff_neg.contDiffOn fun t ht ↦
    ⟨by linarith [ht.2], by linarith [ht.1]⟩, fun t ht ↦ ?_⟩
  have hnt : -t ∈ Set.Ioo a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [(hasDerivAt_scomp_neg (hγ.hasDerivAt hnt) rfl).deriv, norm_neg,
    show -deriv γ (-t) = (-1 : ℝ) • deriv γ (-t) by simp, lineAngle_smul (by norm_num)]
  exact hγ.2.2 (-t) hnt
private lemma IsUnitTangentCurve.add_const {U : Set ℝ²} {θ : ℝ² → ℝ} {γ : ℝ → ℝ²} {a b : ℝ}
    (hγ : IsUnitTangentCurve U θ γ a b) (c : ℝ) :
    IsUnitTangentCurve U θ (fun t ↦ γ (t + c)) (a - c) (b - c) := by
  refine ⟨sub_lt_sub_right hγ.1 c, hγ.2.1.comp (contDiffOn_id.add contDiffOn_const) fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun t ht ↦ ?_⟩
  have htc : t + c ∈ Set.Ioo a b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [(hasDerivAt_scomp_add_const (hγ.hasDerivAt htc) rfl).deriv]; exact hγ.2.2 (t + c) htc

private lemma exists_local_isUnitTangentCurve {U : Set ℝ²} (hU : IsOpen U) {θ : ℝ² → ℝ}
    (hθ_mem : ∀ q ∈ U, θ q ∈ Set.Ico (-Real.pi / 2) (Real.pi / 2))
    (hθ_smooth : ContDiffOn ℝ 1 (fun q ↦ EuclideanGeometry.unitDir (2 * θ q)) U) {p : ℝ²}
    (hp : p ∈ U) : ∃ (ε : ℝ) (γ : ℝ → ℝ²), 0 < ε ∧ γ 0 = p ∧ IsUnitTangentCurve U θ γ (-ε) ε := by
  obtain ⟨V, v, hV_open, hpV, hV_sub, hv_c1, hv_prop⟩ :=
    exists_open_unitVectorField hU hθ_mem hθ_smooth hp
  obtain ⟨J, γ, hJ_open, _, h0J, hγ0, hγ_sol, _, _, _⟩ :=
    ODE.exists_maximalSolutionOn_open hV_open hv_c1 hpV
  obtain ⟨ε, hε, hIoo⟩ := exists_Ioo_subset_of_mem_nhds (hJ_open.mem_nhds h0J)
  rw [zero_sub, zero_add] at hIoo
  have hdiff : DifferentiableOn ℝ γ (Set.Ioo (-ε) ε) := fun t ht ↦
    (hγ_sol t (hIoo ht)).2.differentiableAt.differentiableWithinAt
  have hc1 : ContDiffOn ℝ 1 γ (Set.Ioo (-ε) ε) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨hdiff, by simp, contDiffOn_zero.mpr <| (hv_c1.continuousOn.comp hdiff.continuousOn
      fun t ht ↦ (hγ_sol t (hIoo ht)).1).congr fun t ht ↦ (hγ_sol t (hIoo ht)).2.deriv⟩
  refine ⟨ε, γ, hε, hγ0, by linarith, hc1, fun t ht ↦ ?_⟩
  have htV := (hγ_sol t (hIoo ht)).1; rw [(hγ_sol t (hIoo ht)).2.deriv]
  exact ⟨hV_sub htV, (hv_prop (γ t) htV).1, (hv_prop (γ t) htV).2⟩
private lemma deriv_eq_signed_unitField {U V : Set ℝ²} {θ : ℝ² → ℝ} {v : ℝ² → ℝ²} {γ : ℝ → ℝ²}
    {a b r σ : ℝ} (hγ : IsUnitTangentCurve U θ γ a b) (hr : r ∈ Set.Ioo a b) (hrV : γ r ∈ V)
    (hv_prop : ∀ q ∈ V, ‖v q‖ = 1 ∧ lineAngle (v q) = θ q)
    (hσ : σ = 1 ∨ σ = -1) (hpos : 0 < ⟪deriv γ r, σ • v (γ r)⟫_ℝ) :
    deriv γ r = σ • v (γ r) ∧ HasDerivAt γ (σ • v (γ r)) r := by
  have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hσv_norm : ‖σ • v (γ r)‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, hσ_abs, one_mul, (hv_prop _ hrV).1]
  have hla : lineAngle (deriv γ r) = lineAngle (σ • v (γ r)) := by
    rw [lineAngle_smul hσ_ne, (hv_prop _ hrV).2, (hγ.2.2 r hr).2.2]
  rcases eq_or_eq_neg_of_norm_eq_one_of_lineAngle_eq (hγ.2.2 r hr).2.1 hσv_norm hla with h | h
  · exact ⟨h, h ▸ hγ.hasDerivAt hr⟩
  · exfalso; rw [h, inner_neg_left, real_inner_self_eq_norm_sq, hσv_norm, one_pow] at hpos; linarith

private lemma isUnitTangentCurve_overlap_eq {U : Set ℝ²} (hU : IsOpen U) {θ : ℝ² → ℝ}
    (hθ_mem : ∀ q ∈ U, θ q ∈ Set.Ico (-Real.pi / 2) (Real.pi / 2))
    (hθ_smooth : ContDiffOn ℝ 1 (fun q ↦ EuclideanGeometry.unitDir (2 * θ q)) U)
    {γ₁ γ₂ : ℝ → ℝ²} {a₁ b₁ a₂ b₂ t₁ : ℝ}
    (h₁ : IsUnitTangentCurve U θ γ₁ a₁ b₁) (h₂ : IsUnitTangentCurve U θ γ₂ a₂ b₂)
    (ht₁ : t₁ ∈ Set.Ioo (max a₁ a₂) (min b₁ b₂)) (hp₁ : γ₁ t₁ = γ₂ t₁)
    (hd₁ : deriv γ₁ t₁ = deriv γ₂ t₁) :
    ∀ t ∈ Set.Ioo (max a₁ a₂) (min b₁ b₂), γ₁ t = γ₂ t ∧ deriv γ₁ t = deriv γ₂ t := by
  set J := Set.Ioo (max a₁ a₂) (min b₁ b₂)
  have hJ₁ : J ⊆ Set.Ioo a₁ b₁ := fun t ht ↦
    ⟨lt_of_le_of_lt (le_max_left _ _) ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
  have hJ₂ : J ⊆ Set.Ioo a₂ b₂ := fun t ht ↦
    ⟨lt_of_le_of_lt (le_max_right _ _) ht.1, lt_of_lt_of_le ht.2 (min_le_right _ _)⟩
  let S : Set ℝ := {t ∈ J | γ₁ t = γ₂ t ∧ deriv γ₁ t = deriv γ₂ t}
  have hS_open : IsOpen S := isOpen_iff_mem_nhds.mpr fun t₀ ⟨ht₀J, heq₀, hdeq₀⟩ ↦ by
    obtain ⟨V, v, hV_open, hpV, _, hv_c1, hv_prop⟩ :=
      exists_open_unitVectorField hU hθ_mem hθ_smooth (h₁.2.2 t₀ (hJ₁ ht₀J)).1
    obtain ⟨hcont₁, hdcont₁⟩ := h₁.continuousAt_and_deriv (hJ₁ ht₀J)
    obtain ⟨hcont₂, hdcont₂⟩ := h₂.continuousAt_and_deriv (hJ₂ ht₀J)
    let σ : ℝ := if deriv γ₁ t₀ = v (γ₁ t₀) then 1 else -1
    have hσ_or : σ = 1 ∨ σ = -1 := by dsimp [σ]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
    have hσ_eq : deriv γ₁ t₀ = σ • v (γ₁ t₀) := by
      have hor := eq_or_eq_neg_of_norm_eq_one_of_lineAngle_eq (h₁.2.2 t₀ (hJ₁ ht₀J)).2.1
        (hv_prop _ hpV).1 ((h₁.2.2 t₀ (hJ₁ ht₀J)).2.2.trans (hv_prop _ hpV).2.symm)
      dsimp only [σ]; split_ifs with h <;> [rw [one_smul]; rw [neg_one_smul]]
      · exact h
      · exact hor.resolve_left h
    have hpos₁ : 0 < ⟪deriv γ₁ t₀, σ • v (γ₁ t₀)⟫_ℝ := by
      rw [← hσ_eq, real_inner_self_eq_norm_sq, (h₁.2.2 t₀ (hJ₁ ht₀J)).2.1]; norm_num
    have hpos₂ : 0 < ⟪deriv γ₂ t₀, σ • v (γ₂ t₀)⟫_ℝ := by rwa [← heq₀, ← hdeq₀]
    have hv_at₁ := (((hv_c1.continuousOn.continuousWithinAt hpV).continuousAt
      (hV_open.mem_nhds hpV)).const_smul σ).comp hcont₁
    have hv_at₂ := (((hv_c1.continuousOn.continuousWithinAt (heq₀ ▸ hpV)).continuousAt
      (hV_open.mem_nhds (heq₀ ▸ hpV))).const_smul σ).comp hcont₂
    obtain ⟨δ, hδ, hIoo⟩ := exists_Ioo_subset_of_mem_nhds <| Filter.inter_mem
      (Filter.inter_mem (Filter.inter_mem (Filter.inter_mem (isOpen_Ioo.mem_nhds ht₀J)
        (hcont₁.preimage_mem_nhds (hV_open.mem_nhds hpV)))
        (hcont₂.preimage_mem_nhds (hV_open.mem_nhds (heq₀ ▸ hpV))))
        ((hdcont₁.inner hv_at₁).preimage_mem_nhds ((isOpen_Ioi (a := (0 : ℝ))).mem_nhds hpos₁)))
      ((hdcont₂.inner hv_at₂).preimage_mem_nhds ((isOpen_Ioi (a := (0 : ℝ))).mem_nhds hpos₂))
    refine mem_of_superset
      (Ioo_mem_nhds (by linarith : t₀ - δ < t₀) (by linarith : t₀ < t₀ + δ)) fun t ht ↦ ?_
    have hsol₁ : ∀ s ∈ Set.Ioo (-δ) δ,
        γ₁ (s + t₀) ∈ V ∧ HasDerivAt (fun τ ↦ γ₁ (τ + t₀)) ((σ • v) (γ₁ (s + t₀))) s := fun s hs ↦
      have hts := @hIoo (s + t₀) ⟨by linarith [hs.1], by linarith [hs.2]⟩
      ⟨hts.1.1.1.2, hasDerivAt_scomp_add_const
        (deriv_eq_signed_unitField h₁ (hJ₁ hts.1.1.1.1) hts.1.1.1.2 hv_prop hσ_or hts.1.2).2 rfl⟩
    have hsol₂ : ∀ s ∈ Set.Ioo (-δ) δ,
        γ₂ (s + t₀) ∈ V ∧ HasDerivAt (fun τ ↦ γ₂ (τ + t₀)) ((σ • v) (γ₂ (s + t₀))) s := fun s hs ↦
      have hts := @hIoo (s + t₀) ⟨by linarith [hs.1], by linarith [hs.2]⟩
      ⟨hts.1.1.2, hasDerivAt_scomp_add_const
        (deriv_eq_signed_unitField h₂ (hJ₂ hts.1.1.1.1) hts.1.1.2 hv_prop hσ_or hts.2).2 rfl⟩
    obtain ⟨_, _, _, _, _, _, _, huniq, _, _⟩ :=
      ODE.exists_maximalSolutionOn_open hV_open ((contDiffOn_const (c := σ)).smul hv_c1) hpV
    have h0I : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨by linarith, hδ⟩
    have heq₁ := (huniq (Set.Ioo (-δ) δ) _ isOpen_Ioo Set.ordConnected_Ioo h0I (by simp) hsol₁).2
    have heq₂ := (huniq (Set.Ioo (-δ) δ) _ isOpen_Ioo Set.ordConnected_Ioo h0I
      (by simp [heq₀]) hsol₂).2
    have hts_mem : t - t₀ ∈ Set.Ioo (-δ) δ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hγ_eq : γ₁ t = γ₂ t := by
      simpa [sub_add_cancel] using (heq₁ hts_mem).trans (heq₂ hts_mem).symm
    have hbt := hIoo ht
    exact ⟨hbt.1.1.1.1, hγ_eq, by rw [
      (deriv_eq_signed_unitField h₁ (hJ₁ hbt.1.1.1.1) hbt.1.1.1.2 hv_prop hσ_or hbt.1.2).1,
      (deriv_eq_signed_unitField h₂ (hJ₂ hbt.1.1.1.1) hbt.1.1.2 hv_prop hσ_or hbt.2).1, hγ_eq]⟩
  have hSc_open : IsOpen (J \ S) := by
    have hUγ := ((h₁.2.1.continuousOn.mono hJ₁).sub
      (h₂.2.1.continuousOn.mono hJ₂)).isOpen_inter_preimage isOpen_Ioo
      (isOpen_compl_singleton (x := (0 : ℝ²)))
    have hUd := (((h₁.2.1.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).mono hJ₁).sub
      ((h₂.2.1.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).mono hJ₂)).isOpen_inter_preimage
      isOpen_Ioo (isOpen_compl_singleton (x := (0 : ℝ²)))
    convert hUγ.union hUd using 1
    ext t; simp only [S, Set.mem_sdiff, Set.mem_sep_iff, Set.mem_union, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff, Pi.sub_apply, sub_eq_zero]; tauto
  exact fun t ht ↦ (subset_of_clopen_in_Ioo (fun _ (h : _ ∈ S) ↦ h.1) hS_open hSc_open
    ⟨ht₁, hp₁, hd₁⟩ ht).2
private lemma isUnitTangentCurve_glue_aligned {U : Set ℝ²} (hU : IsOpen U) {θ : ℝ² → ℝ}
    (hθ_mem : ∀ q ∈ U, θ q ∈ Set.Ico (-Real.pi / 2) (Real.pi / 2))
    (hθ_smooth : ContDiffOn ℝ 1 (fun q ↦ EuclideanGeometry.unitDir (2 * θ q)) U)
    {γ₁ γ₂ : ℝ → ℝ²} {a₁ b₁ a₂ b₂ t₀ t₁ s₂ : ℝ}
    (h₁ : IsUnitTangentCurve U θ γ₁ a₁ b₁) (h₂ : IsUnitTangentCurve U θ γ₂ a₂ b₂)
    (ht₀ : t₀ ∈ Set.Ioo a₁ b₁) (ht₁₁ : t₁ ∈ Set.Ioo a₁ b₁) (ht₁₂ : t₁ ∈ Set.Ioo a₂ b₂)
    (hs₂ : s₂ ∈ Set.Ioo a₂ b₂) (hp : γ₁ t₁ = γ₂ t₁) (hd : deriv γ₁ t₁ = deriv γ₂ t₁) :
    ∃ (γ : ℝ → ℝ²) (a b u₀ u₂ : ℝ), IsUnitTangentCurve U θ γ a b ∧ u₀ ∈ Set.Ioo a b ∧
      u₂ ∈ Set.Ioo a b ∧ γ u₀ = γ₁ t₀ ∧ γ u₂ = γ₂ s₂ := by
  classical
  have hover := isUnitTangentCurve_overlap_eq hU hθ_mem hθ_smooth h₁ h₂
    ⟨max_lt ht₁₁.1 ht₁₂.1, lt_min ht₁₁.2 ht₁₂.2⟩ hp hd
  let a := min a₁ a₂; let b := max b₁ b₂
  let γ : ℝ → ℝ² := fun t ↦ if t ∈ Set.Ioo a₁ b₁ then γ₁ t else γ₂ t
  have hunion : Set.Ioo a b = Set.Ioo a₁ b₁ ∪ Set.Ioo a₂ b₂ := by
    ext t; simp only [a, b, Set.mem_Ioo, Set.mem_union, min_lt_iff, lt_max_iff]
    refine ⟨fun ⟨ha, hb⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases ha with ha₁ | ha₂ <;> rcases hb with hb₁ | hb₂
      · exact Or.inl ⟨ha₁, hb₁⟩
      · by_cases htb₁ : t < b₁ <;>
          [exact Or.inl ⟨ha₁, htb₁⟩; exact Or.inr ⟨by linarith [ht₁₁.2, ht₁₂.1], hb₂⟩]
      · by_cases ha₁t : a₁ < t <;>
          [exact Or.inl ⟨ha₁t, hb₁⟩; exact Or.inr ⟨ha₂, by linarith [ht₁₁.1, ht₁₂.2]⟩]
      · exact Or.inr ⟨ha₂, hb₂⟩
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        [exact ⟨Or.inl h1, Or.inl h2⟩; exact ⟨Or.inr h1, Or.inr h2⟩]
  have hγ_eq₁ : ∀ t ∈ Set.Ioo a₁ b₁, γ t = γ₁ t := fun t ht ↦ ite_eq_left_iff.mpr fun h ↦
    absurd ht h
  have hγ_eq₂ : ∀ t ∈ Set.Ioo a₂ b₂, γ t = γ₂ t := fun t ht ↦ by
    dsimp only [γ]; split_ifs with ht₁'
    · exact (hover t ⟨max_lt ht₁'.1 ht.1, lt_min ht₁'.2 ht.2⟩).1
    · rfl
  have hc1_at : ∀ t ∈ Set.Ioo a b, ContDiffAt ℝ 1 γ t := fun t ht ↦ by
    rcases hunion ▸ ht with ht₁' | ht₂'
    · exact ((h₁.2.1.contDiffWithinAt ht₁').contDiffAt
        (isOpen_Ioo.mem_nhds ht₁')).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht₁') hγ_eq₁)
    · exact ((h₂.2.1.contDiffWithinAt ht₂').contDiffAt
        (isOpen_Ioo.mem_nhds ht₂')).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht₂') hγ_eq₂)
  refine ⟨γ, a, b, t₀, s₂, ⟨by linarith [min_le_left a₁ a₂, h₁.1, le_max_left b₁ b₂],
    fun t ht ↦ (hc1_at t ht).contDiffWithinAt, fun t ht ↦ ?_⟩,
    hunion.symm ▸ Or.inl ht₀, hunion.symm ▸ Or.inr hs₂, hγ_eq₁ t₀ ht₀, hγ_eq₂ s₂ hs₂⟩
  rcases hunion ▸ ht with ht₁' | ht₂'
  · rw [hγ_eq₁ t ht₁', Filter.EventuallyEq.deriv_eq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht₁') hγ_eq₁)]; exact h₁.2.2 t ht₁'
  · rw [hγ_eq₂ t ht₂', Filter.EventuallyEq.deriv_eq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht₂') hγ_eq₂)]; exact h₂.2.2 t ht₂'
private lemma isUnitTangentCurve_trans {U : Set ℝ²} (hU : IsOpen U) {θ : ℝ² → ℝ}
    (hθ_mem : ∀ q ∈ U, θ q ∈ Set.Ico (-Real.pi / 2) (Real.pi / 2))
    (hθ_smooth : ContDiffOn ℝ 1 (fun q ↦ EuclideanGeometry.unitDir (2 * θ q)) U)
    {p q r : ℝ²} {γ₁ γ₂ : ℝ → ℝ²} {a₁ b₁ a₂ b₂ t₀ t₁ s₀ s₁ : ℝ}
    (h₁ : IsUnitTangentCurve U θ γ₁ a₁ b₁) (ht₀ : t₀ ∈ Set.Ioo a₁ b₁)
    (ht₁ : t₁ ∈ Set.Ioo a₁ b₁) (hp : γ₁ t₀ = p) (hq₁ : γ₁ t₁ = q)
    (h₂ : IsUnitTangentCurve U θ γ₂ a₂ b₂) (hs₀ : s₀ ∈ Set.Ioo a₂ b₂)
    (hs₁ : s₁ ∈ Set.Ioo a₂ b₂) (hq₂ : γ₂ s₀ = q) (hr : γ₂ s₁ = r) :
    ∃ (γ : ℝ → ℝ²) (a b u₀ u₁ : ℝ), IsUnitTangentCurve U θ γ a b ∧ u₀ ∈ Set.Ioo a b ∧
      u₁ ∈ Set.Ioo a b ∧ γ u₀ = p ∧ γ u₁ = r := by
  have hq_eq : γ₁ t₁ = γ₂ s₀ := hq₁.trans hq₂.symm
  have halign : ∃ (γ₃ : ℝ → ℝ²) (a₃ b₃ w₀ w₁ : ℝ), IsUnitTangentCurve U θ γ₃ a₃ b₃ ∧
      w₀ ∈ Set.Ioo a₃ b₃ ∧ w₁ ∈ Set.Ioo a₃ b₃ ∧ γ₃ w₀ = q ∧ γ₃ w₁ = r ∧
      deriv γ₃ w₀ = deriv γ₁ t₁ := by
    rcases eq_or_eq_neg_of_norm_eq_one_of_lineAngle_eq (h₁.2.2 t₁ ht₁).2.1 (h₂.2.2 s₀ hs₀).2.1
      ((h₁.2.2 t₁ ht₁).2.2.trans (hq_eq ▸ (h₂.2.2 s₀ hs₀).2.2.symm)) with hd_eq | hd_neg
    · exact ⟨γ₂, a₂, b₂, s₀, s₁, h₂, hs₀, hs₁, hq₂, hr, hd_eq.symm⟩
    · exact ⟨fun t ↦ γ₂ (-t), -b₂, -a₂, -s₀, -s₁, h₂.neg,
        ⟨neg_lt_neg hs₀.2, neg_lt_neg hs₀.1⟩, ⟨neg_lt_neg hs₁.2, neg_lt_neg hs₁.1⟩,
        by simp [hq₂], by simp [hr],
        ((hasDerivAt_scomp_neg (h₂.hasDerivAt hs₀) (by ring)).deriv).trans hd_neg.symm⟩
  obtain ⟨γ₃, a₃, b₃, w₀, w₁, h₃, hw₀, hw₁, hqw₀, hrw₁, hdw₀⟩ := halign
  have hd_shift : deriv (fun t ↦ γ₃ (t + (w₀ - t₁))) t₁ = deriv γ₁ t₁ := by
    rw [(hasDerivAt_scomp_add_const (h₃.hasDerivAt hw₀) (by ring)).deriv, hdw₀]
  obtain ⟨γ, a, b, u₀, u₂, hγ, hu₀, hu₂, hgu₀, hgu₂⟩ :=
    isUnitTangentCurve_glue_aligned (s₂ := w₁ - (w₀ - t₁)) hU hθ_mem hθ_smooth h₁
      (h₃.add_const (w₀ - t₁)) ht₀ ht₁ ⟨by linarith [hw₀.1], by linarith [hw₀.2]⟩
      ⟨by linarith [hw₁.1], by linarith [hw₁.2]⟩ (by rw [add_sub_cancel, hq₁, hqw₀]) hd_shift.symm
  refine ⟨γ, a, b, u₀, u₂, hγ, hu₀, hu₂, hgu₀.trans hp, ?_⟩
  rw [hgu₂, show w₁ - (w₀ - t₁) + (w₀ - t₁) = w₁ by ring, hrw₁]

/-! ### Section 4: `RestrictedFoliation.ofAngleField` and ODE Leaf Invariance -/

private noncomputable def canonAngleField (Ω : Opens ℝ²) (F : ℝ² → ℝ²) (θ : ℝ² → ℝ) (p : ℝ²) : ℝ :=
  by classical exact if p ∈ remainingSet Ω F then θ p else 0
private lemma canonAngleField_of_mem {Ω : Opens ℝ²} {F : ℝ² → ℝ²} (θ : ℝ² → ℝ) {p : ℝ²}
    (hp : p ∈ remainingSet Ω F) : canonAngleField Ω F θ p = θ p := by
  classical simp [canonAngleField, hp]
private lemma canonAngleField_of_notMem {Ω : Opens ℝ²} {F : ℝ² → ℝ²} (θ : ℝ² → ℝ) {p : ℝ²}
    (hp : p ∉ remainingSet Ω F) : canonAngleField Ω F θ p = 0 := by
  classical simp [canonAngleField, hp]
private lemma canonAngleField_mem_on {Ω : Opens ℝ²} {F : ℝ² → ℝ²} {θ : ℝ² → ℝ}
    (hθ_mem : ∀ p ∈ remainingSet Ω F, θ p ∈ Set.Ico (-Real.pi / 2) (Real.pi / 2)) :
    ∀ q ∈ remainingSet Ω F, canonAngleField Ω F θ q ∈ Set.Ico (-Real.pi / 2) (Real.pi / 2) :=
  fun q hq ↦ canonAngleField_of_mem θ hq ▸ hθ_mem q hq
private lemma contDiffOn_unitDir_canonAngleField {Ω : Opens ℝ²} {F : ℝ² → ℝ²} {θ : ℝ² → ℝ}
    (hθ_smooth : ContDiffOn ℝ 1 (fun p ↦ EuclideanGeometry.unitDir (2 * θ p)) (remainingSet Ω F)) :
    ContDiffOn ℝ 1 (fun q ↦ EuclideanGeometry.unitDir (2 * canonAngleField Ω F θ q))
      (remainingSet Ω F) := hθ_smooth.congr fun _ hq ↦ by rw [canonAngleField_of_mem θ hq]

private lemma angleLeafOf_mem_self {U : Set ℝ²} (hU : IsOpen U) {θ : ℝ² → ℝ}
    (hθ_mem : ∀ q ∈ U, θ q ∈ Set.Ico (-Real.pi / 2) (Real.pi / 2))
    (hθ_smooth : ContDiffOn ℝ 1 (fun q ↦ EuclideanGeometry.unitDir (2 * θ q)) U)
    {p : ℝ²} (hp : p ∈ U) : p ∈ angleLeafOf U θ p := by
  obtain ⟨ε, γ, hε, hγ0, hγ⟩ := exists_local_isUnitTangentCurve hU hθ_mem hθ_smooth hp
  exact ⟨hp, γ, -ε, ε, 0, 0, hγ, ⟨by linarith, hε⟩, ⟨by linarith, hε⟩, hγ0, hγ0⟩

private lemma angleLeafOf_eq_of_mem {U : Set ℝ²} (hU : IsOpen U) {θ : ℝ² → ℝ}
    (hθ_mem : ∀ q ∈ U, θ q ∈ Set.Ico (-Real.pi / 2) (Real.pi / 2))
    (hθ_smooth : ContDiffOn ℝ 1 (fun q ↦ EuclideanGeometry.unitDir (2 * θ q)) U)
    {p q : ℝ²} (hq : q ∈ angleLeafOf U θ p) : angleLeafOf U θ q = angleLeafOf U θ p := by
  rcases hq with ⟨_, γ₀, a₀, b₀, t₀, t₁, hγ₀, ht₀, ht₁, hp₀, hq₀⟩
  ext r; constructor
  · rintro ⟨hrU, γ₂, a₂, b₂, s₀, s₁, hγ₂, hs₀, hs₁, hq₂, hr₂⟩
    obtain ⟨γ, a, b, u₀, u₁, hγ, hu₀, hu₁, hpu, hru⟩ :=
      isUnitTangentCurve_trans hU hθ_mem hθ_smooth hγ₀ ht₀ ht₁ hp₀ hq₀ hγ₂ hs₀ hs₁ hq₂ hr₂
    exact ⟨hrU, γ, a, b, u₀, u₁, hγ, hu₀, hu₁, hpu, hru⟩
  · rintro ⟨hrU, γ₂, a₂, b₂, s₀, s₁, hγ₂, hs₀, hs₁, hp₂, hr₂⟩
    obtain ⟨γ, a, b, u₀, u₁, hγ, hu₀, hu₁, hqu, hru⟩ :=
      isUnitTangentCurve_trans hU hθ_mem hθ_smooth hγ₀ ht₁ ht₀ hq₀ hp₀ hγ₂ hs₀ hs₁ hp₂ hr₂
    exact ⟨hrU, γ, a, b, u₀, u₁, hγ, hu₀, hu₁, hqu, hru⟩

private lemma local_mem_angleLeafOf {U : Set ℝ²} (hU : IsOpen U) {θ : ℝ² → ℝ}
    (hθ_mem : ∀ q ∈ U, θ q ∈ Set.Ico (-Real.pi / 2) (Real.pi / 2))
    (hθ_smooth : ContDiffOn ℝ 1 (fun q ↦ EuclideanGeometry.unitDir (2 * θ q)) U)
    {γ : ℝ → ℝ²} {a b t₁ : ℝ}
    (hγ_c1 : ContDiffOn ℝ 1 γ (Set.Ioo a b)) (hγ_mem : ∀ t ∈ Set.Ioo a b, γ t ∈ U)
    (hγ_ne : ∀ t ∈ Set.Ioo a b, deriv γ t ≠ 0)
    (hγ_la : ∀ t ∈ Set.Ioo a b, lineAngle (deriv γ t) = θ (γ t)) (ht₁ : t₁ ∈ Set.Ioo a b) :
    ∀ᶠ t in 𝓝 t₁, t ∈ Set.Ioo a b ∧ γ t ∈ angleLeafOf U θ (γ t₁) := by
  obtain ⟨V, v, hV_open, hpV, _, hv_c1, hv_prop⟩ :=
    exists_open_unitVectorField hU hθ_mem hθ_smooth (hγ_mem t₁ ht₁)
  have hγ_cont_at := (hγ_c1.continuousOn.continuousWithinAt ht₁).continuousAt
    (isOpen_Ioo.mem_nhds ht₁)
  obtain ⟨δraw, hδraw, hIooV⟩ := exists_Ioo_subset_of_mem_nhds (Filter.inter_mem
    (isOpen_Ioo.mem_nhds ht₁) (hγ_cont_at.preimage_mem_nhds (hV_open.mem_nhds hpV)))
  set δ₀ : ℝ := δraw / 2 with hδ₀_def; have hδ₀ : 0 < δ₀ := half_pos hδraw
  have hIcc_sub : Set.Icc (t₁ - δ₀) (t₁ + δ₀) ⊆ Set.Ioo a b ∩ γ ⁻¹' V := fun u hu ↦
    hIooV ⟨by linarith [hu.1, hδ₀_def], by linarith [hu.2, hδ₀_def]⟩
  let clamp : ℝ → ℝ := fun u ↦ max (t₁ - δ₀) (min (t₁ + δ₀) u)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ u, clamp u ∈ Set.Icc (t₁ - δ₀) (t₁ + δ₀) := fun u ↦
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hclamp_eq : ∀ u ∈ Set.Ioo (t₁ - δ₀) (t₁ + δ₀), clamp u = u := fun u hu ↦ by
    dsimp [clamp]; rw [min_eq_right hu.2.le, max_eq_right hu.1.le]
  let g : ℝ → ℝ := fun u ↦ ⟪deriv γ (clamp u), v (γ (clamp u))⟫_ℝ
  have hg_cont : Continuous g := ((hγ_c1.continuousOn_deriv_of_isOpen isOpen_Ioo
    le_rfl).comp_continuous hclamp_cont fun u ↦ (hIcc_sub (hclamp_mem u)).1).inner
    (hv_c1.continuousOn.comp_continuous (hγ_c1.continuousOn.comp_continuous hclamp_cont
      fun u ↦ (hIcc_sub (hclamp_mem u)).1) fun u ↦ (hIcc_sub (hclamp_mem u)).2)
  let s : ℝ → ℝ := fun u ↦ ∫ x in t₁..u, g x
  have hs_deriv : ∀ u, HasDerivAt s (g u) u := fun u ↦
    (hg_cont.integral_hasStrictDerivAt t₁ u).hasDerivAt
  have hs_c1 : ContDiff ℝ 1 s := contDiff_one_iff_deriv.mpr ⟨fun u ↦ (hs_deriv u).differentiableAt,
    by simpa [show deriv s = g from funext fun u ↦ (hs_deriv u).deriv] using hg_cont⟩
  have hg_on : ∀ u ∈ Set.Ioo (t₁ - δ₀) (t₁ + δ₀), deriv γ u = g u • v (γ u) ∧ g u ≠ 0 := by
    intro u hu; have hu_sub := hIcc_sub ⟨hu.1.le, hu.2.le⟩
    simpa [g, hclamp_eq u hu] using eq_inner_smul_of_lineAngle_eq (hγ_ne u hu_sub.1)
      (hv_prop (γ u) hu_sub.2).1 ((hγ_la u hu_sub.1).trans (hv_prop (γ u) hu_sub.2).2.symm)
  have ht₁_Ioo : t₁ ∈ Set.Ioo (t₁ - δ₀) (t₁ + δ₀) := ⟨by linarith, by linarith⟩
  let φ := hs_c1.contDiffAt.toOpenPartialHomeomorph s
    ((hs_deriv t₁).hasFDerivAt_equiv (hg_on t₁ ht₁_Ioo).2) one_ne_zero
  have ht₁_src : t₁ ∈ φ.source := hs_c1.contDiffAt.mem_toOpenPartialHomeomorph_source
    ((hs_deriv t₁).hasFDerivAt_equiv (hg_on t₁ ht₁_Ioo).2) one_ne_zero
  obtain ⟨δ₁, hδ₁, hball₁⟩ := exists_Ioo_subset_of_mem_nhds
    ((φ.open_source.inter isOpen_Ioo).mem_nhds ⟨ht₁_src, ht₁_Ioo⟩)
  obtain ⟨ε₁, hε₁, hball_ε⟩ := exists_Ioo_subset_of_mem_nhds (t₀ := (0 : ℝ))
    ((φ.isOpen_image_of_subset_source isOpen_Ioo fun u hu ↦ (hball₁ hu).1).mem_nhds
      ⟨t₁, ⟨by linarith, by linarith⟩, by simp [φ, s]⟩)
  rw [zero_sub, zero_add] at hball_ε; let η : ℝ → ℝ² := fun ξ ↦ γ (φ.symm ξ)
  have hsymm_mem : ∀ ξ ∈ Set.Ioo (-ε₁) ε₁,
      ξ ∈ φ.target ∧ φ.symm ξ ∈ Set.Ioo (t₁ - δ₁) (t₁ + δ₁) := fun ξ hξ ↦ by
    obtain ⟨u, hu, rfl⟩ := hball_ε hξ
    exact ⟨φ.map_source (hball₁ hu).1, by rwa [φ.left_inv (hball₁ hu).1]⟩
  have hsymm_c1 : ContDiffOn ℝ 1 φ.symm (Set.Ioo (-ε₁) ε₁) := fun ξ hξ ↦
    (φ.contDiffAt_symm_deriv (hg_on (φ.symm ξ) (hball₁ (hsymm_mem ξ hξ).2).2).2
      (hsymm_mem ξ hξ).1 (hs_deriv (φ.symm ξ)) hs_c1.contDiffAt).contDiffWithinAt
  have hη_curve : IsUnitTangentCurve U θ η (-ε₁) ε₁ := by
    refine ⟨by linarith, hγ_c1.comp hsymm_c1 fun ξ hξ ↦
      (hIcc_sub ⟨(hball₁ (hsymm_mem ξ hξ).2).2.1.le, (hball₁ (hsymm_mem ξ hξ).2).2.2.le⟩).1,
      fun ξ hξ ↦ ?_⟩
    have hξm := hsymm_mem ξ hξ; have hu_δ₀ := (hball₁ hξm.2).2
    have hu_sub := hIcc_sub ⟨hu_δ₀.1.le, hu_δ₀.2.le⟩
    have hsymm_d := φ.hasDerivAt_symm hξm.1 (hg_on (φ.symm ξ) hu_δ₀).2 (hs_deriv (φ.symm ξ))
    have hγ_d := ((hγ_c1.differentiableOn one_ne_zero).differentiableAt
      (isOpen_Ioo.mem_nhds hu_sub.1)).hasDerivAt
    have hη_d : deriv η ξ = v (γ (φ.symm ξ)) := by
      rw [(hasDerivAt_comp_real hγ_d hsymm_d rfl).deriv, (hg_on (φ.symm ξ) hu_δ₀).1, smul_smul,
        inv_mul_cancel₀ (hg_on (φ.symm ξ) hu_δ₀).2, one_smul]
    rw [hη_d]
    exact ⟨hγ_mem (φ.symm ξ) hu_sub.1, (hv_prop _ hu_sub.2).1, (hv_prop _ hu_sub.2).2⟩
  filter_upwards [Ioo_mem_nhds (by linarith : t₁ - δ₁ < t₁) (by linarith : t₁ < t₁ + δ₁),
    hs_c1.continuous.continuousAt.preimage_mem_nhds
      (isOpen_Ioo.mem_nhds (by simp [s, hε₁] : s t₁ ∈ Set.Ioo (-ε₁) ε₁))] with t ht_δ₁ hst_ε₁
  have hu_ab := (hIcc_sub ⟨(hball₁ ht_δ₁).2.1.le, (hball₁ ht_δ₁).2.2.le⟩).1
  exact ⟨hu_ab, hγ_mem t hu_ab, η, -ε₁, ε₁, 0, s t, hη_curve, ⟨by linarith, hε₁⟩, hst_ε₁,
    congrArg γ ((show φ t₁ = 0 by simp [φ, s]) ▸ φ.left_inv ht₁_src),
    congrArg γ (φ.left_inv (hball₁ ht_δ₁).1)⟩

private lemma mem_angleLeafOf_of_lineAngle {U : Set ℝ²} (hU : IsOpen U) {θ : ℝ² → ℝ}
    (hθ_mem : ∀ q ∈ U, θ q ∈ Set.Ico (-Real.pi / 2) (Real.pi / 2))
    (hθ_smooth : ContDiffOn ℝ 1 (fun q ↦ EuclideanGeometry.unitDir (2 * θ q)) U)
    {γ : ℝ → ℝ²} {a b : ℝ}
    (hγ_c1 : ContDiffOn ℝ 1 γ (Set.Ioo a b)) (hγ_mem : ∀ t ∈ Set.Ioo a b, γ t ∈ U)
    (hγ_ne : ∀ t ∈ Set.Ioo a b, deriv γ t ≠ 0)
    (hγ_la : ∀ t ∈ Set.Ioo a b, lineAngle (deriv γ t) = θ (γ t))
    {t₀ t : ℝ} (ht₀ : t₀ ∈ Set.Ioo a b) (ht : t ∈ Set.Ioo a b) :
    γ t ∈ angleLeafOf U θ (γ t₀) := by
  let S : Set ℝ := {s ∈ Set.Ioo a b | γ s ∈ angleLeafOf U θ (γ t₀)}
  have hS_open : IsOpen S := isOpen_iff_mem_nhds.mpr fun t₁ ⟨ht₁, hmem₁⟩ ↦ by
    filter_upwards [local_mem_angleLeafOf hU hθ_mem hθ_smooth hγ_c1 hγ_mem hγ_ne hγ_la ht₁]
      with s ⟨hs_ab, hs_loc⟩
    exact ⟨hs_ab, angleLeafOf_eq_of_mem hU hθ_mem hθ_smooth hmem₁ ▸ hs_loc⟩
  have hSc_open : IsOpen (Set.Ioo a b \ S) := isOpen_iff_mem_nhds.mpr fun t₁ ⟨ht₁, hnot₁⟩ ↦ by
    filter_upwards [local_mem_angleLeafOf hU hθ_mem hθ_smooth hγ_c1 hγ_mem hγ_ne hγ_la ht₁]
      with s ⟨hs_ab, hs_loc⟩
    refine ⟨hs_ab, fun ⟨_, hs_mem⟩ ↦ hnot₁ ⟨ht₁, ?_⟩⟩
    rw [← angleLeafOf_eq_of_mem hU hθ_mem hθ_smooth hs_mem,
      angleLeafOf_eq_of_mem hU hθ_mem hθ_smooth hs_loc]
    exact angleLeafOf_mem_self hU hθ_mem hθ_smooth (hγ_mem t₁ ht₁)
  exact (subset_of_clopen_in_Ioo (fun _ (h : _ ∈ S) ↦ h.1) hS_open hSc_open
    ⟨ht₀, angleLeafOf_mem_self hU hθ_mem hθ_smooth (hγ_mem t₀ ht₀)⟩ ht).2

/-- Construct a `RestrictedFoliation` on $\Omega_0 = \mathrm{remainingSet}\;\Omega\;F$ from any
angle field `θ` taking values in $[-\pi/2, \pi/2)$ on $\Omega_0$ whose doubled-angle unit vector
field `p ↦ unitDir (2 * θ p)` is $C^1$-smooth on $\Omega_0$. -/
noncomputable def RestrictedFoliation.ofAngleField (Ω : Opens ℝ²) (F : ℝ² → ℝ²)
    (hF : ContDiffOn ℝ 1 F Ω) (θ : ℝ² → ℝ)
    (hθ_mem : ∀ p ∈ remainingSet Ω F, θ p ∈ Set.Ico (-Real.pi / 2) (Real.pi / 2))
    (hθ_smooth : ContDiffOn ℝ 1 (fun p ↦ EuclideanGeometry.unitDir (2 * θ p)) (remainingSet Ω F)) :
    RestrictedFoliation Ω F where
  leafOf := angleLeafOf (remainingSet Ω F) (canonAngleField Ω F θ)
  mem_leafOf_self := fun _ hp ↦
    angleLeafOf_mem_self (isOpen_remainingSet Ω F hF) (canonAngleField_mem_on hθ_mem)
      (contDiffOn_unitDir_canonAngleField hθ_smooth) hp
  leafOf_subset := fun _ _ _ hq ↦ hq.1
  leafOf_empty_outside := fun p hp ↦ Set.eq_empty_iff_forall_notMem.mpr fun q hq ↦ by
    rcases hq with ⟨_, γ, a, b, t₀, _, hγ, ht₀, _, hγ₀, _⟩
    exact hp (hγ₀ ▸ (hγ.2.2 t₀ ht₀).1)
  leafOf_eq_of_mem := fun _ _ _ hq ↦
    angleLeafOf_eq_of_mem (isOpen_remainingSet Ω F hF) (canonAngleField_mem_on hθ_mem)
      (contDiffOn_unitDir_canonAngleField hθ_smooth) hq
  thetaField := canonAngleField Ω F θ
  thetaField_mem_Ico := fun p ↦ by
    by_cases hp : p ∈ remainingSet Ω F
    · rw [canonAngleField_of_mem θ hp]; exact hθ_mem p hp
    · rw [canonAngleField_of_notMem θ hp]; have hpi := Real.pi_pos; exact ⟨by linarith, by linarith⟩
  thetaField_zero_outside := fun _ hp ↦ canonAngleField_of_notMem θ hp
  exists_leaf_curve := fun p hp ↦ by
    obtain ⟨ε, γ, hε, hγ0, hγ⟩ := exists_local_isUnitTangentCurve (isOpen_remainingSet Ω F hF)
      (canonAngleField_mem_on hθ_mem) (contDiffOn_unitDir_canonAngleField hθ_smooth) hp
    refine ⟨ε, γ, hε, hγ0, hγ.2.1, fun t ht ↦ ?_⟩
    have htm := hγ.2.2 t ht
    refine ⟨⟨htm.1, γ, -ε, ε, 0, t, hγ, ⟨by linarith, hε⟩, ht, hγ0, rfl⟩, ?_, htm.2.2⟩
    intro hd0; have hnorm := htm.2.1; simp [hd0] at hnorm
  leafOf_subset_curve := fun _ _ _ hq ↦ by
    rcases hq with ⟨_, γ, a, b, t₀, t₁, hγ, ht₀, ht₁, hγ₀, hγ₁⟩
    exact ⟨γ, a, b, t₀, t₁, hγ.1, hγ.2.1, fun t ht ↦
      ⟨(hγ.2.2 t ht).1, fun hd0 ↦ by have hn := (hγ.2.2 t ht).2.1; simp [hd0] at hn,
        (hγ.2.2 t ht).2.2⟩,
      ht₀, ht₁, hγ₀, hγ₁⟩
  mem_leafOf_of_curve := fun _ _ _ _ _ _ hγ_c1 hγ ht₀ ht₁ ↦
    mem_angleLeafOf_of_lineAngle (isOpen_remainingSet Ω F hF) (canonAngleField_mem_on hθ_mem)
      (contDiffOn_unitDir_canonAngleField hθ_smooth) hγ_c1 (fun t ht ↦ (hγ t ht).1)
      (fun t ht ↦ (hγ t ht).2.1) (fun t ht ↦ (hγ t ht).2.2) ht₀ ht₁
  contDiffOn_unitDir := contDiffOn_unitDir_canonAngleField hθ_smooth

section
variable {Ω : Opens ℝ²} {F : ℝ² → ℝ²} (hF : ContDiffOn ℝ 1 F Ω) {θ : ℝ² → ℝ}
  (hθ_mem : ∀ p ∈ remainingSet Ω F, θ p ∈ Set.Ico (-Real.pi / 2) (Real.pi / 2))
  (hθ_smooth : ContDiffOn ℝ 1 (fun p ↦ EuclideanGeometry.unitDir (2 * θ p)) (remainingSet Ω F))

/-- On `remainingSet Ω F`, `(RestrictedFoliation.ofAngleField ...).thetaField` evaluates to `θ`. -/
@[simp]
theorem RestrictedFoliation.ofAngleField_thetaField_of_mem {p : ℝ²} (hp : p ∈ remainingSet Ω F) :
    (RestrictedFoliation.ofAngleField Ω F hF θ hθ_mem hθ_smooth).thetaField p = θ p :=
  canonAngleField_of_mem θ hp

/-- Outside `remainingSet Ω F`, `(RestrictedFoliation.ofAngleField ...).thetaField` vanishes. -/
@[simp]
theorem RestrictedFoliation.ofAngleField_thetaField_of_notMem {p : ℝ²} (hp : p ∉ remainingSet Ω F) :
    (RestrictedFoliation.ofAngleField Ω F hF θ hθ_mem hθ_smooth).thetaField p = 0 :=
  canonAngleField_of_notMem θ hp

end

/-- Under `ContDiffOn ℝ 1 F Ω`, every leaf `f.leafOf p` of a restricted foliation `f` coincides
with the maximal unit-speed integral-curve leaf `angleLeafOf (remainingSet Ω F) f.thetaField p`. -/
theorem RestrictedFoliation.leafOf_eq_angleLeafOf {Ω : Opens ℝ²} {F : ℝ² → ℝ²}
    (hF : ContDiffOn ℝ 1 F Ω) (f : RestrictedFoliation Ω F) (p : ℝ²) :
    f.leafOf p = angleLeafOf (remainingSet Ω F) f.thetaField p := by
  have heq : f = RestrictedFoliation.ofAngleField Ω F hF f.thetaField
      (fun q _ ↦ f.thetaField_mem_Ico q) f.contDiffOn_unitDir :=
    RestrictedFoliation.ext_thetaField fun q hq ↦
      (RestrictedFoliation.ofAngleField_thetaField_of_mem hF _ _ hq).symm
  have hcanon : canonAngleField Ω F f.thetaField = f.thetaField := by
    funext q
    by_cases hq : q ∈ remainingSet Ω F
    · exact canonAngleField_of_mem f.thetaField hq
    · rw [canonAngleField_of_notMem f.thetaField hq, f.thetaField_zero_outside q hq]
  conv_lhs => rw [heq]
  change angleLeafOf (remainingSet Ω F) (canonAngleField Ω F f.thetaField) p = _
  rw [hcanon]

section
variable {Ω : Opens ℝ²} {F : ℝ² → ℝ²} (hF : ContDiffOn ℝ 1 F Ω) {θ : ℝ² → ℝ}
  (hθ_mem : ∀ p ∈ remainingSet Ω F, θ p ∈ Set.Ico (-Real.pi / 2) (Real.pi / 2))
  (hθ_smooth : ContDiffOn ℝ 1 (fun p ↦ EuclideanGeometry.unitDir (2 * θ p)) (remainingSet Ω F))

/-- **Leaf invariance for regular curves with `lineAngle (deriv γ t) = θ (γ t)`**: any regular
$C^1$ curve `γ` in `remainingSet Ω F` tangent to `θ` stays within a single leaf of
`RestrictedFoliation.ofAngleField`. -/
theorem mem_leafOf_ofAngleField_of_lineAngle {γ : ℝ → ℝ²} {a b : ℝ}
    (hγ_c1 : ContDiffOn ℝ 1 γ (Set.Ioo a b)) (hγ_mem : ∀ t ∈ Set.Ioo a b, γ t ∈ remainingSet Ω F)
    (hγ_ne : ∀ t ∈ Set.Ioo a b, deriv γ t ≠ 0)
    (hγ_la : ∀ t ∈ Set.Ioo a b, lineAngle (deriv γ t) = θ (γ t))
    {t₀ t : ℝ} (ht₀ : t₀ ∈ Set.Ioo a b) (ht : t ∈ Set.Ioo a b) :
    γ t ∈ (RestrictedFoliation.ofAngleField Ω F hF θ hθ_mem hθ_smooth).leafOf (γ t₀) :=
  (RestrictedFoliation.ofAngleField Ω F hF θ hθ_mem hθ_smooth).mem_leafOf_of_curve
    (lt_trans ht₀.1 ht₀.2) hγ_c1
    (fun s hs ↦ ⟨hγ_mem s hs, hγ_ne s hs,
      (hγ_la s hs).trans
        (RestrictedFoliation.ofAngleField_thetaField_of_mem hF hθ_mem hθ_smooth
          (hγ_mem s hs)).symm⟩)
    ht₀ ht

/-- **Differential-equation leaf invariance**: any regular $C^1$ curve `γ` in `remainingSet Ω F`
solving $(\sin \theta(\gamma(t)))\,(\gamma'(t))_0 - (\cos \theta(\gamma(t)))\,(\gamma'(t))_1 = 0$
stays within a single leaf of `RestrictedFoliation.ofAngleField`. -/
theorem mem_leafOf_ofAngleField_of_ode {γ : ℝ → ℝ²} {a b : ℝ}
    (hγ_c1 : ContDiffOn ℝ 1 γ (Set.Ioo a b)) (hγ_mem : ∀ t ∈ Set.Ioo a b, γ t ∈ remainingSet Ω F)
    (hγ_ne : ∀ t ∈ Set.Ioo a b, deriv γ t ≠ 0)
    (hγ_ode : ∀ t ∈ Set.Ioo a b,
      Real.sin (θ (γ t)) * deriv γ t 0 - Real.cos (θ (γ t)) * deriv γ t 1 = 0)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ Set.Ioo a b) (ht : t ∈ Set.Ioo a b) :
    γ t ∈ (RestrictedFoliation.ofAngleField Ω F hF θ hθ_mem hθ_smooth).leafOf (γ t₀) :=
  mem_leafOf_ofAngleField_of_lineAngle hF hθ_mem hθ_smooth hγ_c1 hγ_mem hγ_ne
    (fun s hs ↦ (lineAngle_eq_iff_sin_mul_sub_cos_mul_eq_zero (hγ_ne s hs)
      (hθ_mem (γ s) (hγ_mem s hs))).mpr (hγ_ode s hs)) ht₀ ht
end

/-! ### Section 5: $\mathrm{SORF}_{\max}$ and $\mathrm{SORF}_{\min}$ Orthogonality -/

/-- The **Stretching Optimizing Restricted Foliation - Maximum** ($\mathrm{SORF}_{\max}$). -/
noncomputable def maxRestrictedFoliation (Ω : Opens ℝ²) (F : ℝ² → ℝ²) (hF : ContDiffOn ℝ 2 F Ω) :
    RestrictedFoliation Ω F :=
  RestrictedFoliation.ofAngleField Ω F (hF.of_le one_le_two) (thetaPlus F)
    (fun p _ ↦ thetaPlus_mem_Ico F p) (contDiffOn_unitDir_two_mul_thetaPlus hF)
/-- Definitional unfolding of `maxRestrictedFoliation`. -/
theorem maxRestrictedFoliation_def (Ω : Opens ℝ²) (F : ℝ² → ℝ²) (hF : ContDiffOn ℝ 2 F Ω) :
    maxRestrictedFoliation Ω F hF = RestrictedFoliation.ofAngleField Ω F (hF.of_le one_le_two)
      (thetaPlus F) (fun p _ ↦ thetaPlus_mem_Ico F p) (contDiffOn_unitDir_two_mul_thetaPlus hF) :=
  by rfl

/-- The **Stretching Optimizing Restricted Foliation - Minimum** ($\mathrm{SORF}_{\min}$). -/
noncomputable def minRestrictedFoliation (Ω : Opens ℝ²) (F : ℝ² → ℝ²) (hF : ContDiffOn ℝ 2 F Ω) :
    RestrictedFoliation Ω F :=
  RestrictedFoliation.ofAngleField Ω F (hF.of_le one_le_two) (thetaMinus F)
    (fun p _ ↦ thetaMinus_mem_Ico F p) (contDiffOn_unitDir_two_mul_thetaMinus hF)
/-- Definitional unfolding of `minRestrictedFoliation`. -/
theorem minRestrictedFoliation_def (Ω : Opens ℝ²) (F : ℝ² → ℝ²) (hF : ContDiffOn ℝ 2 F Ω) :
    minRestrictedFoliation Ω F hF = RestrictedFoliation.ofAngleField Ω F (hF.of_le one_le_two)
      (thetaMinus F) (fun p _ ↦ thetaMinus_mem_Ico F p)
      (contDiffOn_unitDir_two_mul_thetaMinus hF) := by rfl

section
variable {Ω : Opens ℝ²} {F : ℝ² → ℝ²} (hF : ContDiffOn ℝ 2 F Ω) {p : ℝ²}

/-- On `remainingSet Ω F`, `(maxRestrictedFoliation Ω F hF).thetaField p` equals `thetaPlus F p`. -/
@[simp] theorem maxRestrictedFoliation_thetaField_of_mem (hp : p ∈ remainingSet Ω F) :
    (maxRestrictedFoliation Ω F hF).thetaField p = thetaPlus F p :=
  RestrictedFoliation.ofAngleField_thetaField_of_mem (hF.of_le one_le_two) _ _ hp
/-- Outside `remainingSet Ω F`, `(maxRestrictedFoliation Ω F hF).thetaField p` vanishes. -/
@[simp] theorem maxRestrictedFoliation_thetaField_of_notMem (hp : p ∉ remainingSet Ω F) :
    (maxRestrictedFoliation Ω F hF).thetaField p = 0 :=
  RestrictedFoliation.ofAngleField_thetaField_of_notMem (hF.of_le one_le_two) _ _ hp
/-- On `remainingSet Ω F`, `(minRestrictedFoliation Ω F hF).thetaField p` equals
`thetaMinus F p`. -/
@[simp] theorem minRestrictedFoliation_thetaField_of_mem (hp : p ∈ remainingSet Ω F) :
    (minRestrictedFoliation Ω F hF).thetaField p = thetaMinus F p :=
  RestrictedFoliation.ofAngleField_thetaField_of_mem (hF.of_le one_le_two) _ _ hp
/-- Outside `remainingSet Ω F`, `(minRestrictedFoliation Ω F hF).thetaField p` vanishes. -/
@[simp] theorem minRestrictedFoliation_thetaField_of_notMem (hp : p ∉ remainingSet Ω F) :
    (minRestrictedFoliation Ω F hF).thetaField p = 0 :=
  RestrictedFoliation.ofAngleField_thetaField_of_notMem (hF.of_le one_le_two) _ _ hp

/-- **Orthogonality of $\mathrm{SORF}_{\max}$ and $\mathrm{SORF}_{\min}$**: any regular curve
tangent to `maxRestrictedFoliation` and regular curve tangent to `minRestrictedFoliation`
intersecting at $p \in \Omega_0$ have orthogonal velocity vectors at $p$. -/
theorem orthogonal_max_min_curves {γ_plus γ_minus : ℝ → ℝ²} {t_plus t_minus : ℝ}
    (hp : p ∈ remainingSet Ω F) (hp_plus : γ_plus t_plus = p) (hp_minus : γ_minus t_minus = p)
    (hd_plus : deriv γ_plus t_plus ≠ 0) (hd_minus : deriv γ_minus t_minus ≠ 0)
    (hla_plus : lineAngle (deriv γ_plus t_plus) =
      (maxRestrictedFoliation Ω F hF).thetaField (γ_plus t_plus))
    (hla_minus : lineAngle (deriv γ_minus t_minus) =
      (minRestrictedFoliation Ω F hF).thetaField (γ_minus t_minus)) :
    ⟪deriv γ_plus t_plus, deriv γ_minus t_minus⟫_ℝ = 0 := by
  rw [hp_plus, maxRestrictedFoliation_thetaField_of_mem hF hp] at hla_plus
  rw [hp_minus, minRestrictedFoliation_thetaField_of_mem hF hp] at hla_minus
  have hv_plus := eq_inner_smul_unitDir_of_lineAngle_eq hd_plus (thetaPlus_mem_Ico F p) hla_plus
  have hv_minus := eq_inner_smul_unitDir_of_lineAngle_eq hd_minus (thetaMinus_mem_Ico F p) hla_minus
  conv_lhs => rw [hv_plus, hv_minus]
  rw [real_inner_smul_left, real_inner_smul_right, inner_unitDir_thetaPlus_thetaMinus,
    mul_zero, mul_zero]
end

end Papers.arxiv_2101_10387
end
