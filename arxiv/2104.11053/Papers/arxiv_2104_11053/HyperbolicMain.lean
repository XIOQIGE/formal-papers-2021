module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mancho Manev, Veselina Tavkova, "Almost
   paracontact almost paracomplex Riemannian manifolds as extensions of 2-dimensional
   space-forms", arXiv:2104.11053, https://arxiv.org/abs/2104.11053. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11053.HyperbolicCurvature

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Main Curvature Results on the Hyperbolic Extension `𝒮(𝒩)` (Section 3)

This module completes the general theory of Section 3 of `arXiv:2104.11053`:

1. **Para-Sasakian / para-Sasaki-like characterization** (`main.tex:765`): `(𝒮(𝒩), φ, ξ, η, g)`
   satisfies `IsParaSasakian` (`(∇_X φ)Y = -g(X, Y)ξ - η(Y)X + 2η(X)η(Y)ξ`) whenever `(𝒩, P, h)`
   is paraholomorphic (`Q.IsW0`), and conversely when `N` is nonempty (`hyp_isParaSasakian_iff`).
2. **11-class decomposition** (`\eqref{S-F1+F4}`, repaired `\eqref{Fijk14}`):
   `hyp_gmgComponents_F1_F4` establishes `F = F^1 + F^4`, the exact non-zero basis components of
   `F^1` and `F^4` (`F^4_{220} = (1/2) θ₀`, `F^4_{212} = 0`), and vanishing of `F^s` for
   `s ∉ {1, 4}`.
3. **Curvature basis components** (`\eqref{S-Rijkl}`): `hypR1221`, `hypRiemannComp`, and the
   complete 81-component identity `hyp_riemannCurvatureTensor_phiBasis`, together with its `𝒲₀`
   specialization `hypR1221_eq_of_isW0`.
4. **Sectional, Ricci, `$*$`-Ricci, scalar, and `$*$`-scalar curvatures** (`\eqref{S-kij}`,
   `\eqref{S-rhotau}`): `hyp_sectionalCurv_phiBasis` and `hyp_ricci_starRicci_scalar`.
5. **Proposition 3.3** (`hyp_curvature_properties`): constant negative `ξ`-sectional curvatures
   `-1` and `$*$`-scalar flatness `τ^* = 0`.
6. **Theorem 3.4** (`hyp_w0_ricci_starRicci_iff` and `hyp_f4_ricci_starRicci_iff`): equivalence
   between `(𝒩, P, h) ∈ 𝒲₀` (and `𝒮(𝒩) ∈ ℱ₄`), the para-`η`-Einstein Ricci formula, and the
   `$*$`-Ricci formula.
7. **Corollary 3.5** (`hyp_w0_scalarCurv_properties`): explicit scalar curvature
   `τ = 2(k' cosh(2t) - 1)` and sign characterizations for `k' < 0`, `k' = 0`, and `k' > 0`.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold Set TopologicalSpace VectorField
open scoped Bundle ContDiff InnerProductSpace Manifold TauCeti Topology

noncomputable section

namespace Papers.arxiv_2104_11053

section HyperbolicMain

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [T2Space N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-! ### `𝒲₀` Vanishing Helpers and Para-Sasakian Characterization (`main.tex:765`) -/

omit [T2Space N] in
private theorem isW0_leeFormTheta_eq_zero {Q : AlmostParacomplexMetricStructure J N}
    (hW0 : Q.IsW0) (y : N) (z : TangentSpace J y) :
    Q.leeFormTheta y z = 0 := by
  let b₀ := stdOrthonormalBasis ℝ (TangentSpace J y)
  rw [Q.leeFormTheta_eq_sum_of_orthonormalBasis y b₀ z]
  simp [Q.isW0_iff_tensorF_eq_zero.mp hW0]

omit [T2Space N] in
private theorem isW0_leeSharp_eq_zero {Q : AlmostParacomplexMetricStructure J N}
    (hW0 : Q.IsW0) (y : N) :
    leeSharp Q y = 0 := by
  refine ext_inner_right ℝ fun z ↦ ?_
  rw [inner_leeSharp, isW0_leeFormTheta_eq_zero hW0, inner_zero_left]

/-- On `𝒮(𝒩)`, the `ℱ₄` component `F^4(u, v, w)` equals
`⟪-(⟪u, v⟫ • ξ) - η(v) • u + (2 η(u) η(v)) • ξ, w⟫`. -/
private theorem hyp_gmgComponent3D_three_eq (Q : AlmostParacomplexMetricStructure J N)
    [Fact (Module.finrank ℝ F = 2)] (p : HypManifold Q) (B : PhiBasis3 (hypApapR Q) p)
    (u v w : TangentSpace (𝓘(ℝ).prod J) p) :
    gmgComponent3D (hypApapR Q) B 3 u v w =
      inner ℝ (-(inner ℝ u v • (hypApapR Q).ξ p) - (hypApapR Q).η p v • u +
        (2 * (hypApapR Q).η p u * (hypApapR Q).η p v) • (hypApapR Q).ξ p) w := by
  have hdim2 : Module.finrank ℝ F = 2 := Fact.out
  have hdim3 : Module.finrank ℝ (ℝ × F) = 3 := by simp [Module.finrank_prod, hdim2]
  let ob := B.toOrthonormalBasis hdim3
  have hf := (hyp_fComp_and_leeForms Q p B).1
  have h110 : fComp (hypApapR Q) B 1 1 0 = -1 := by rw [hf]; simp
  have h220 : fComp (hypApapR Q) B 2 2 0 = -1 := by rw [hf]; simp
  have huv : inner ℝ u v = ∑ i : Fin 3, B.coord u i * B.coord v i := by
    conv_lhs => rw [← ob.sum_repr' u, ← ob.sum_repr' v]
    simp only [ob, PhiBasis3.toOrthonormalBasis_apply, Fin.sum_univ_three,
      inner_add_right, inner_smul_right, B.inner_self,
      B.inner_ne (by decide : (0 : Fin 3) ≠ 1), B.inner_ne (by decide : (0 : Fin 3) ≠ 2),
      B.inner_ne (by decide : (1 : Fin 3) ≠ 0), B.inner_ne (by decide : (1 : Fin 3) ≠ 2),
      B.inner_ne (by decide : (2 : Fin 3) ≠ 0), B.inner_ne (by decide : (2 : Fin 3) ≠ 1),
      PhiBasis3.coord_def, real_inner_comm (B.e _)]
    ring
  have huw : inner ℝ u w = ∑ i : Fin 3, B.coord u i * B.coord w i := by
    conv_lhs => rw [← ob.sum_repr' u, ← ob.sum_repr' w]
    simp only [ob, PhiBasis3.toOrthonormalBasis_apply, Fin.sum_univ_three,
      inner_add_right, inner_smul_right, B.inner_self,
      B.inner_ne (by decide : (0 : Fin 3) ≠ 1), B.inner_ne (by decide : (0 : Fin 3) ≠ 2),
      B.inner_ne (by decide : (1 : Fin 3) ≠ 0), B.inner_ne (by decide : (1 : Fin 3) ≠ 2),
      B.inner_ne (by decide : (2 : Fin 3) ≠ 0), B.inner_ne (by decide : (2 : Fin 3) ≠ 1),
      PhiBasis3.coord_def, real_inner_comm (B.e _)]
    ring
  have hηu : (hypApapR Q).η p u = B.coord u 0 := by
    rw [← (hypApapR Q).inner_ξ_right, ← B.e0_eq_ξ, PhiBasis3.coord_def]
  have hηv : (hypApapR Q).η p v = B.coord v 0 := by
    rw [← (hypApapR Q).inner_ξ_right, ← B.e0_eq_ξ, PhiBasis3.coord_def]
  have hξw : inner ℝ ((hypApapR Q).ξ p) w = B.coord w 0 := by
    rw [← B.e0_eq_ξ, real_inner_comm, PhiBasis3.coord_def]
  rw [gmgComponent3D_def]
  simp only [h110, h220, inner_add_left, inner_sub_left, inner_neg_left, inner_smul_left,
    starRingEnd_apply, star_trivial, huv, huw, hηu, hηv, hξw, Fin.sum_univ_three]
  ring

/-- Remark (`main.tex:765`): When `(𝒩, P, h)` is paraholomorphic (`Q.IsW0`, i.e., `∇' P = 0`),
the hyperbolic extension `(𝒮(𝒩), φ, ξ, η, g)` is para-Sasaki-like (`IsParaSasakian`):
`(∇_X φ) Y = -g(X, Y) ξ - η(Y) X + 2 η(X) η(Y) ξ`. -/
theorem hyp_isParaSasakian_of_isW0 (Q : AlmostParacomplexMetricStructure J N)
    [Fact (Module.finrank ℝ F = 2)] (hW0 : Q.IsW0) :
    (hypApapR Q).IsParaSasakian := by
  have hdim2 : Module.finrank ℝ F = 2 := Fact.out
  have hdim3 : Module.finrank ℝ (ℝ × F) = 3 := by simp [Module.finrank_prod, hdim2]
  have huniv11 : (Finset.univ : Finset (Fin 11)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10} := by
    decide
  rw [TauCeti.Manifold.AlmostParacontactMetricStructure.isParaSasakian_iff]
  intro X Y _hX hY p
  obtain ⟨e'₁, e'₂, hPe₁, hPe₂, he₁₁, he₂₂, he₁₂⟩ :=
    Q.exists_orthonormalPBasis_of_dim_two hdim2 p.ofWithMetric.2
  let B := hypPhiBasis p e'₁ e'₂ hPe₁ hPe₂ he₁₁ he₂₂ he₁₂
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [← tensorF_def, ← tensorFPt_eq_tensorF (hypApapR Q) X hY p w,
    ← sum_gmgComponent3D_eq_tensorF (hypApapR Q) hdim3 B (X p) (Y p) w,
    ← hyp_gmgComponent3D_three_eq Q p B (X p) (Y p) w, huniv11]
  simp [gmgComponent3D_def, (hyp_fComp_and_leeForms Q p B).1, isW0_leeFormTheta_eq_zero hW0]

/-- Equivalence between the para-Sasaki-like (`IsParaSasakian`) condition on `𝒮(𝒩)` and the
`𝒲₀` condition (`∇' P = 0`) on `(𝒩, P, h)` (`main.tex:765`, Theorem 3.2). -/
theorem hyp_isParaSasakian_iff (Q : AlmostParacomplexMetricStructure J N)
    [Nonempty N] [Fact (Module.finrank ℝ F = 2)] :
    (hypApapR Q).IsParaSasakian ↔ Q.IsW0 := by
  refine ⟨fun hPS ↦ (hyp_classification_F1_F4 Q).2.1.mp ?_, hyp_isParaSasakian_of_isW0 Q⟩
  intro p B u v w
  obtain ⟨X, hX, hXp⟩ :=
    FiberBundle.exists_contMDiff_section_eq (𝓘(ℝ).prod J) (ℝ × F) ∞ u
  obtain ⟨Y, hY, hYp⟩ :=
    FiberBundle.exists_contMDiff_section_eq (𝓘(ℝ).prod J) (ℝ × F) ∞ v
  rw [Finset.sum_singleton, hyp_gmgComponent3D_three_eq Q p B u v w,
    ← hXp, ← hYp, tensorFPt_eq_tensorF (hypApapR Q) X hY p w, tensorF_def,
    (TauCeti.Manifold.AlmostParacontactMetricStructure.isParaSasakian_iff (S := hypApapR Q)).mp
      hPS hX hY p]

/-! ### 11-Class Decomposition on `𝒮(𝒩)` (`\eqref{S-F1+F4}`, repaired `\eqref{Fijk14}`) -/

/-- Formulas `\eqref{S-F1+F4}` and repaired `\eqref{Fijk14}`: on `(𝒮(𝒩), φ, ξ, η, g)`, the
fundamental tensor decomposes as `F = F^1 + F^4`, with non-zero basis components
`F^1_{111} = -F^1_{122} = θ₁`, `F^1_{222} = -F^1_{211} = θ₂`,
`F^4_{101} = F^4_{110} = F^4_{202} = F^4_{220} = (1/2) θ₀` (note `F^4_{212} = 0`, repairing the
typographical index `F^4_{212}` in `\eqref{Fijk14}`), and `F^s = 0` for all `s ∉ {1, 4}`. -/
theorem hyp_gmgComponents_F1_F4 (Q : AlmostParacomplexMetricStructure J N)
    [Fact (Module.finrank ℝ F = 2)] (p : HypManifold Q) (B : PhiBasis3 (hypApapR Q) p) :
    (∀ u v w : TangentSpace (𝓘(ℝ).prod J) p,
      tensorFPt (hypApapR Q) p u v w =
        gmgComponent3D (hypApapR Q) B 0 u v w +
          gmgComponent3D (hypApapR Q) B 3 u v w) ∧
    (∀ i j k : Fin 3,
      gmgComponent3D (hypApapR Q) B 0 (B.e i) (B.e j) (B.e k) =
        if (i, j, k) = (1, 1, 1) then leeFormTheta3 (hypApapR Q) p (B.e 1)
        else if (i, j, k) = (1, 2, 2) then -leeFormTheta3 (hypApapR Q) p (B.e 1)
        else if (i, j, k) = (2, 2, 2) then leeFormTheta3 (hypApapR Q) p (B.e 2)
        else if (i, j, k) = (2, 1, 1) then -leeFormTheta3 (hypApapR Q) p (B.e 2)
        else 0) ∧
    (∀ i j k : Fin 3,
      gmgComponent3D (hypApapR Q) B 3 (B.e i) (B.e j) (B.e k) =
        if (i, j, k) = (1, 0, 1) ∨ (i, j, k) = (1, 1, 0) ∨
            (i, j, k) = (2, 0, 2) ∨ (i, j, k) = (2, 2, 0) then
          (1 / 2 : ℝ) * leeFormTheta3 (hypApapR Q) p (B.e 0)
        else 0) ∧
    (∀ s : Fin 11, s ≠ 0 → s ≠ 3 →
      ∀ u v w : TangentSpace (𝓘(ℝ).prod J) p,
        gmgComponent3D (hypApapR Q) B s u v w = 0) ∧
    gmgComponent3D (hypApapR Q) B 3 (B.e 2) (B.e 1) (B.e 2) = 0 := by
  have : Nonempty N := ⟨p.ofWithMetric.2⟩
  have hF14 := (hyp_classification_F1_F4 Q).1 p B
  have hf := hyp_fComp_and_leeForms Q p B
  refine ⟨fun u v w ↦ ?_, fun i j k ↦ ?_, fun i j k ↦ ?_, fun s hs0 hs3 u v w ↦ ?_, ?_⟩
  · simpa using hF14 u v w
  · simp only [gmgComponent3D_def, PhiBasis3.coord_def, hf.1, hf.2.2.1, hf.2.2.2.1]
    have h01 : inner ℝ (B.e 0) (B.e 1) = 0 := B.inner_ne (by decide : (0 : Fin 3) ≠ 1)
    have h02 : inner ℝ (B.e 0) (B.e 2) = 0 := B.inner_ne (by decide : (0 : Fin 3) ≠ 2)
    have h12 : inner ℝ (B.e 1) (B.e 2) = 0 := B.inner_ne (by decide : (1 : Fin 3) ≠ 2)
    have h21 : inner ℝ (B.e 2) (B.e 1) = 0 := B.inner_ne (by decide : (2 : Fin 3) ≠ 1)
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [h01, h02, h12, h21]
  · simp only [gmgComponent3D_def, PhiBasis3.coord_def, hf.1, hf.2.1]
    have h01 : inner ℝ (B.e 0) (B.e 1) = 0 := B.inner_ne (by decide : (0 : Fin 3) ≠ 1)
    have h02 : inner ℝ (B.e 0) (B.e 2) = 0 := B.inner_ne (by decide : (0 : Fin 3) ≠ 2)
    have h10 : inner ℝ (B.e 1) (B.e 0) = 0 := B.inner_ne (by decide : (1 : Fin 3) ≠ 0)
    have h12 : inner ℝ (B.e 1) (B.e 2) = 0 := B.inner_ne (by decide : (1 : Fin 3) ≠ 2)
    have h20 : inner ℝ (B.e 2) (B.e 0) = 0 := B.inner_ne (by decide : (2 : Fin 3) ≠ 0)
    have h21 : inner ℝ (B.e 2) (B.e 1) = 0 := B.inner_ne (by decide : (2 : Fin 3) ≠ 1)
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [h01, h02, h10, h12, h20, h21] <;> ring
  · have h110 : fComp (hypApapR Q) B 1 1 0 = -1 := by rw [hf.1]; simp
    have h220 : fComp (hypApapR Q) B 2 2 0 = -1 := by rw [hf.1]; simp
    have h120 : fComp (hypApapR Q) B 1 2 0 = 0 := by rw [hf.1]; simp
    have h210 : fComp (hypApapR Q) B 2 1 0 = 0 := by rw [hf.1]; simp
    have h011 : fComp (hypApapR Q) B 0 1 1 = 0 := by rw [hf.1]; simp
    have h001 : fComp (hypApapR Q) B 0 0 1 = 0 := by rw [hf.1]; simp
    have h002 : fComp (hypApapR Q) B 0 0 2 = 0 := by rw [hf.1]; simp
    fin_cases s
    · exact absurd rfl hs0
    · simp [gmgComponent3D_def]
    · simp [gmgComponent3D_def]
    · exact absurd rfl hs3
    · simp [gmgComponent3D_def, h120, h210]
    · simp [gmgComponent3D_def]
    · simp [gmgComponent3D_def]
    · simp [gmgComponent3D_def, h110, h220]
    · simp [gmgComponent3D_def, h120, h210]
    · simp [gmgComponent3D_def, h011]
    · simp [gmgComponent3D_def, h001, h002]
  · simp [gmgComponent3D_def, PhiBasis3.coord_def, B.inner_ne (by decide : (2 : Fin 3) ≠ 0),
      B.inner_ne (by decide : (1 : Fin 3) ≠ 0)]

/-! ### Levi-Civita Connection in a Local Adapted `φ`-Frame (`\eqref{S-nnij}`) -/

/-- Formula `\eqref{S-nnij}`: Levi-Civita connection identities on `𝒮(𝒩)` for the horizontal
lifts of a local smooth `h`-orthonormal `P`-frame `{e'₁, e'₂}` and the adapted `φ`-frame
`e₁ = cosh(t) e'₁ - sinh(t) e'₂`, `e₂ = -sinh(t) e'₁ + cosh(t) e'₂`, `e₀ = ξ`:
- `∇_{e₁} e₁ = ∇'_{e₁} e₁ + (1/2) sinh(2t) θ'♯` and
  `∇_{e₂} e₂ = ∇'_{e₂} e₂ + (1/2) sinh(2t) θ'♯`,
- `∇_{e₁} e₂ = ∇'_{e₁} e₂ - (1/2) sinh(2t) P θ'♯ - ξ` and
  `∇_{e₂} e₁ = ∇'_{e₂} e₁ - (1/2) sinh(2t) P θ'♯ - ξ`,
- `∇_{e₀} e₁ = ∇_{e₁} e₀ = e₂`, `∇_{e₀} e₂ = ∇_{e₂} e₀ = e₁`, and `∇_{e₀} e₀ = 0`. -/
theorem hyp_leviCivita_phiBasis (Q : AlmostParacomplexMetricStructure J N)
    [Fact (Module.finrank ℝ F = 2)] (p : HypManifold Q)
    (E'₁ E'₂ : Π y : N, TangentSpace J y)
    (hE'₁ : ContMDiff J J.tangent ∞ (T% E'₁)) (hE'₂ : ContMDiff J J.tangent ∞ (T% E'₂))
    (hPe₁ : Q.P p.ofWithMetric.2 (E'₁ p.ofWithMetric.2) = E'₂ p.ofWithMetric.2)
    (hPe₂ : Q.P p.ofWithMetric.2 (E'₂ p.ofWithMetric.2) = E'₁ p.ofWithMetric.2)
    (he₁₁ : inner ℝ (E'₁ p.ofWithMetric.2) (E'₁ p.ofWithMetric.2) = 1)
    (he₂₂ : inner ℝ (E'₂ p.ofWithMetric.2) (E'₂ p.ofWithMetric.2) = 1)
    (he₁₂ : inner ℝ (E'₁ p.ofWithMetric.2) (E'₂ p.ofWithMetric.2) = 0) :
    let t := tCoord p.ofWithMetric.1
    let ch := Real.cosh t
    let sh := Real.sinh t
    let X₁ : Π y : N, TangentSpace J y := fun y ↦ ch • E'₁ y - sh • E'₂ y
    let X₂ : Π y : N, TangentSpace J y := fun y ↦ -sh • E'₁ y + ch • E'₂ y
    let e₀ := hypXi (Q := Q)
    let e₁ := hypHorLift (Q := Q) X₁
    let e₂ := hypHorLift (Q := Q) X₂
    (leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q) e₁ p (e₁ p) =
      hypHorLift (fun y ↦ leviCivitaConnection J N X₁ y (X₁ y)) p +
        ((1 / 2 : ℝ) * Real.sinh (2 * t)) • hypHorLift (leeSharp Q) p) ∧
    (leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q) e₂ p (e₁ p) =
      hypHorLift (fun y ↦ leviCivitaConnection J N X₂ y (X₁ y)) p -
        ((1 / 2 : ℝ) * Real.sinh (2 * t)) • hypHorLift (fun y ↦ Q.P y (leeSharp Q y)) p -
        e₀ p) ∧
    (leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q) e₂ p (e₂ p) =
      hypHorLift (fun y ↦ leviCivitaConnection J N X₂ y (X₂ y)) p +
        ((1 / 2 : ℝ) * Real.sinh (2 * t)) • hypHorLift (leeSharp Q) p) ∧
    (leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q) e₁ p (e₂ p) =
      hypHorLift (fun y ↦ leviCivitaConnection J N X₁ y (X₂ y)) p -
        ((1 / 2 : ℝ) * Real.sinh (2 * t)) • hypHorLift (fun y ↦ Q.P y (leeSharp Q y)) p -
        e₀ p) ∧
    (leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q) e₁ p (e₀ p) = e₂ p) ∧
    (leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q) e₀ p (e₁ p) = e₂ p) ∧
    (leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q) e₂ p (e₀ p) = e₁ p) ∧
    (leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q) e₀ p (e₂ p) = e₁ p) ∧
    (leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q) e₀ p (e₀ p) = 0) := by
  dsimp only
  let t := tCoord p.ofWithMetric.1
  let B := hypPhiBasis p (E'₁ p.ofWithMetric.2) (E'₂ p.ofWithMetric.2)
    hPe₁ hPe₂ he₁₁ he₂₂ he₁₂
  have hX₁ : ContMDiff J J.tangent ∞
      (T% (fun y : N ↦ Real.cosh t • E'₁ y - Real.sinh t • E'₂ y)) :=
    ((contMDiff_const (c := Real.cosh t)).smul_section hE'₁).sub_section
      ((contMDiff_const (c := Real.sinh t)).smul_section hE'₂)
  have hX₂ : ContMDiff J J.tangent ∞
      (T% (fun y : N ↦ -Real.sinh t • E'₁ y + Real.cosh t • E'₂ y)) :=
    ((contMDiff_const (c := -Real.sinh t)).smul_section hE'₁).add_section
      ((contMDiff_const (c := Real.cosh t)).smul_section hE'₂)
  have hBe1 : hypHorLift (Q := Q) (fun y ↦ Real.cosh t • E'₁ y - Real.sinh t • E'₂ y) p =
      B.e 1 := by
    dsimp only [B]; rw [hypPhiBasis_e1_eq]; rfl
  have hBe2 : hypHorLift (Q := Q) (fun y ↦ -Real.sinh t • E'₁ y + Real.cosh t • E'₂ y) p =
      B.e 2 := by
    dsimp only [B]; rw [hypPhiBasis_e2_eq]; rfl
  have hPe1 : hypHorLift (Q := Q)
      (fun y ↦ Q.P y (Real.cosh t • E'₁ y - Real.sinh t • E'₂ y)) p = B.e 2 := by
    rw [← B.φ_e1, ← hBe1, hypApapR_φ]; apply hyp_ext_tan <;> simp
  have hPe2 : hypHorLift (Q := Q)
      (fun y ↦ Q.P y (-Real.sinh t • E'₁ y + Real.cosh t • E'₂ y)) p = B.e 1 := by
    rw [← B.φ_e2, ← hBe2, hypApapR_φ]; apply hyp_ext_tan <;> simp
  have h11 : inner ℝ
      (hypHorLift (Q := Q) (fun y ↦ Real.cosh t • E'₁ y - Real.sinh t • E'₂ y) p)
      (hypHorLift (fun y ↦ Real.cosh t • E'₁ y - Real.sinh t • E'₂ y) p) = 1 := by
    rw [hBe1]; exact B.inner_self 1
  have h22 : inner ℝ
      (hypHorLift (Q := Q) (fun y ↦ -Real.sinh t • E'₁ y + Real.cosh t • E'₂ y) p)
      (hypHorLift (fun y ↦ -Real.sinh t • E'₁ y + Real.cosh t • E'₂ y) p) = 1 := by
    rw [hBe2]; exact B.inner_self 2
  have h12 : inner ℝ
      (hypHorLift (Q := Q) (fun y ↦ Real.cosh t • E'₁ y - Real.sinh t • E'₂ y) p)
      (hypHorLift (fun y ↦ -Real.sinh t • E'₁ y + Real.cosh t • E'₂ y) p) = 0 := by
    rw [hBe1, hBe2]; exact B.inner_ne (by decide : (1 : Fin 3) ≠ 2)
  have h21 : inner ℝ
      (hypHorLift (Q := Q) (fun y ↦ -Real.sinh t • E'₁ y + Real.cosh t • E'₂ y) p)
      (hypHorLift (fun y ↦ Real.cosh t • E'₁ y - Real.sinh t • E'₂ y) p) = 0 := by
    rw [hBe1, hBe2]; exact B.inner_ne (by decide : (2 : Fin 3) ≠ 1)
  have h1P1 : inner ℝ
      (hypHorLift (Q := Q) (fun y ↦ Real.cosh t • E'₁ y - Real.sinh t • E'₂ y) p)
      (hypHorLift (fun y ↦ Q.P y (Real.cosh t • E'₁ y - Real.sinh t • E'₂ y)) p) = 0 := by
    rw [hBe1, hPe1]; exact B.inner_ne (by decide : (1 : Fin 3) ≠ 2)
  have h2P2 : inner ℝ
      (hypHorLift (Q := Q) (fun y ↦ -Real.sinh t • E'₁ y + Real.cosh t • E'₂ y) p)
      (hypHorLift (fun y ↦ Q.P y (-Real.sinh t • E'₁ y + Real.cosh t • E'₂ y)) p) = 0 := by
    rw [hBe2, hPe2]; exact B.inner_ne (by decide : (2 : Fin 3) ≠ 1)
  have h1P2 : inner ℝ
      (hypHorLift (Q := Q) (fun y ↦ Real.cosh t • E'₁ y - Real.sinh t • E'₂ y) p)
      (hypHorLift (fun y ↦ Q.P y (-Real.sinh t • E'₁ y + Real.cosh t • E'₂ y)) p) = 1 := by
    rw [hBe1, hPe2]; exact B.inner_self 1
  have h2P1 : inner ℝ
      (hypHorLift (Q := Q) (fun y ↦ -Real.sinh t • E'₁ y + Real.cosh t • E'₂ y) p)
      (hypHorLift (fun y ↦ Q.P y (Real.cosh t • E'₁ y - Real.sinh t • E'₂ y)) p) = 1 := by
    rw [hBe2, hPe1]; exact B.inner_self 2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hyp_leviCivita_hor_hor Q hX₁ hX₁, h11, h1P1]
    simp [t]
  · rw [hyp_leviCivita_hor_hor Q hX₁ hX₂, h12, h1P2]
    apply hyp_ext_tan
    · simp
    · simp only [t, toHyp_sub, toHyp_add, toHyp_smul, toHyp_hypHorLift, toHyp_hypXi,
        Prod.snd_sub, Prod.snd_add, Prod.smul_snd]
      module
  · rw [hyp_leviCivita_hor_hor Q hX₂ hX₂, h22, h2P2]
    simp [t]
  · rw [hyp_leviCivita_hor_hor Q hX₂ hX₁, h21, h2P1]
    apply hyp_ext_tan
    · simp
    · simp only [t, toHyp_sub, toHyp_add, toHyp_smul, toHyp_hypHorLift, toHyp_hypXi,
        Prod.snd_sub, Prod.snd_add, Prod.smul_snd]
      module
  · rw [hyp_leviCivita_xi_hor hX₁]
    apply hyp_ext_tan <;> simp [t, hPe₁, hPe₂]
    module
  · rw [hyp_leviCivita_hor_xi hX₁]
    apply hyp_ext_tan <;> simp [t, hPe₁, hPe₂]
    module
  · rw [hyp_leviCivita_xi_hor hX₂]
    apply hyp_ext_tan <;> simp [t, hPe₁, hPe₂]
    module
  · rw [hyp_leviCivita_hor_xi hX₂]
    apply hyp_ext_tan <;> simp [t, hPe₁, hPe₂]
    module
  · exact hyp_leviCivita_xi_xi Q p

/-! ### Curvature Tensor Components in an Adapted `φ`-Basis (`\eqref{S-Rijkl}`) -/

/-- Exact component `R_{1221} = R(e₁, e₂, e₂, e₁)` on `𝒮(𝒩)` in an adapted `φ`-basis `B` at `p`:
`k' cosh(2t) + 1 + (1/2) sinh(2t) {g(∇_{e₁} θ'♯, e₁) + g(∇_{e₂} P θ'♯, e₁)}
  + (1/2) sinh(2t) (cosh(2t) θ'₁ + sinh(2t) θ'₂) θ'₂`
(repaired form of `\eqref{S-Rijkl}`; see `README.md#formalization-notes`). -/
@[expose] def hypR1221 (Q : AlmostParacomplexMetricStructure J N) (k' : N → ℝ)
    (p : HypManifold Q) (B : PhiBasis3 (hypApapR Q) p) : ℝ :=
  let t := tCoord p.ofWithMetric.1
  let θ1 := Q.leeFormTheta p.ofWithMetric.2 (toHyp (B.e 1)).2
  let θ2 := Q.leeFormTheta p.ofWithMetric.2 (toHyp (B.e 2)).2
  k' p.ofWithMetric.2 * Real.cosh (2 * t) + 1 +
    (1 / 2 : ℝ) * Real.sinh (2 * t) *
      (inner ℝ (leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)
          (hypHorLift (leeSharp Q)) p (B.e 1)) (B.e 1) +
        inner ℝ (leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)
          (hypHorLift (fun y ↦ Q.P y (leeSharp Q y))) p (B.e 2)) (B.e 1)) +
    (1 / 2 : ℝ) * Real.sinh (2 * t) *
      (Real.cosh (2 * t) * θ1 + Real.sinh (2 * t) * θ2) * θ2

theorem hypR1221_def (Q : AlmostParacomplexMetricStructure J N) (k' : N → ℝ)
    (p : HypManifold Q) (B : PhiBasis3 (hypApapR Q) p) :
    hypR1221 Q k' p B =
      let t := tCoord p.ofWithMetric.1
      let θ1 := Q.leeFormTheta p.ofWithMetric.2 (toHyp (B.e 1)).2
      let θ2 := Q.leeFormTheta p.ofWithMetric.2 (toHyp (B.e 2)).2
      k' p.ofWithMetric.2 * Real.cosh (2 * t) + 1 +
        (1 / 2 : ℝ) * Real.sinh (2 * t) *
          (inner ℝ (leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)
              (hypHorLift (leeSharp Q)) p (B.e 1)) (B.e 1) +
            inner ℝ (leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)
              (hypHorLift (fun y ↦ Q.P y (leeSharp Q y))) p (B.e 2)) (B.e 1)) +
        (1 / 2 : ℝ) * Real.sinh (2 * t) *
          (Real.cosh (2 * t) * θ1 + Real.sinh (2 * t) * θ2) * θ2 := rfl

/-- When `(𝒩, P, h)` is a `𝒲₀`-manifold (`∇' P = 0`), `hypR1221` simplifies to
`k' cosh(2t) + 1`. -/
theorem hypR1221_eq_of_isW0 (Q : AlmostParacomplexMetricStructure J N) (k' : N → ℝ)
    (hW0 : Q.IsW0) (p : HypManifold Q) (B : PhiBasis3 (hypApapR Q) p) :
    hypR1221 Q k' p B = k' p.ofWithMetric.2 * Real.cosh (2 * tCoord p.ofWithMetric.1) + 1 := by
  have hL0 : hypHorLift (Q := Q) (leeSharp Q) = 0 := by
    funext q; apply hyp_ext_tan <;> simp [isW0_leeSharp_eq_zero hW0]
  have hPL0 : hypHorLift (Q := Q) (fun y ↦ Q.P y (leeSharp Q y)) = 0 := by
    funext q; apply hyp_ext_tan <;> simp [isW0_leeSharp_eq_zero hW0]
  have hz0 := (leviCivitaConnection (𝓘(ℝ).prod J)
    (HypManifold Q)).isCovariantDerivativeOnUniv.zero (Set.mem_univ p)
  rw [hypR1221_def]
  dsimp only
  rw [hL0, hPL0, hz0]
  simp [isW0_leeFormTheta_eq_zero hW0]

/-- Explicit component table `R_{ijkℓ}` in an adapted `φ`-basis `{e₀, e₁, e₂}` on `𝒮(𝒩)`,
determined by `\eqref{S-Rijkl}` and the symmetries of `R`. -/
@[expose] def hypRiemannComp (r1221 θ1 θ2 : ℝ) : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ
  | 1, 2, 2, 1 | 2, 1, 1, 2 => r1221
  | 1, 2, 1, 2 | 2, 1, 2, 1 => -r1221
  | 1, 2, 1, 0 | 2, 1, 0, 1 | 1, 0, 1, 2 | 0, 1, 2, 1 => -θ2
  | 2, 1, 1, 0 | 1, 2, 0, 1 | 0, 1, 1, 2 | 1, 0, 2, 1 => θ2
  | 1, 2, 2, 0 | 2, 1, 0, 2 | 2, 0, 1, 2 | 0, 2, 2, 1 => θ1
  | 2, 1, 2, 0 | 1, 2, 0, 2 | 0, 2, 1, 2 | 2, 0, 2, 1 => -θ1
  | 0, 1, 1, 0 | 1, 0, 0, 1 | 0, 2, 2, 0 | 2, 0, 0, 2 => -1
  | 0, 1, 0, 1 | 1, 0, 1, 0 | 0, 2, 0, 2 | 2, 0, 2, 0 => 1
  | _, _, _, _ => 0

theorem hypRiemannComp_1_2_2_1 (r1221 θ1 θ2 : ℝ) :
    hypRiemannComp r1221 θ1 θ2 1 2 2 1 = r1221 := rfl

private lemma hypRiemannComp_of_symm (T : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (r1221 θ1 θ2 : ℝ)
    (hSelfL : ∀ a b c, T a a b c = 0)
    (hSelfR : ∀ a b c, T a b c c = 0)
    (hAntiL : ∀ a b c d, T b a c d = -T a b c d)
    (hAntiR : ∀ a b c d, T a b d c = -T a b c d)
    (h1221 : T 1 2 2 1 = r1221)
    (h1210 : T 1 2 1 0 = -θ2) (h1220 : T 1 2 2 0 = θ1)
    (h1012 : T 1 0 1 2 = -θ2) (h2012 : T 2 0 1 2 = θ1)
    (h0110 : T 0 1 1 0 = -1) (h0220 : T 0 2 2 0 = -1)
    (h0120 : T 0 1 2 0 = 0) (h0210 : T 0 2 1 0 = 0)
    (i j l m : Fin 3) :
    T i j l m = hypRiemannComp r1221 θ1 θ2 i j l m := by
  have h0101 : T 0 1 0 1 = 1 := by rw [hAntiR, h0110]; norm_num
  have h1010 : T 1 0 1 0 = 1 := by rw [hAntiL, h0110]; norm_num
  have h1001 : T 1 0 0 1 = -1 := by rw [hAntiL, hAntiR, h0110]; norm_num
  have h0202 : T 0 2 0 2 = 1 := by rw [hAntiR, h0220]; norm_num
  have h2020 : T 2 0 2 0 = 1 := by rw [hAntiL, h0220]; norm_num
  have h2002 : T 2 0 0 2 = -1 := by rw [hAntiL, hAntiR, h0220]; norm_num
  have h0102 : T 0 1 0 2 = 0 := by rw [hAntiR, h0120, neg_zero]
  have h1020 : T 1 0 2 0 = 0 := by rw [hAntiL, h0120, neg_zero]
  have h1002 : T 1 0 0 2 = 0 := by rw [hAntiL, hAntiR, h0120, neg_zero, neg_zero]
  have h0201 : T 0 2 0 1 = 0 := by rw [hAntiR, h0210, neg_zero]
  have h2010 : T 2 0 1 0 = 0 := by rw [hAntiL, h0210, neg_zero]
  have h2001 : T 2 0 0 1 = 0 := by rw [hAntiL, hAntiR, h0210, neg_zero, neg_zero]
  have h1201 : T 1 2 0 1 = θ2 := by rw [hAntiR, h1210, neg_neg]
  have h2110 : T 2 1 1 0 = θ2 := by rw [hAntiL, h1210, neg_neg]
  have h2101 : T 2 1 0 1 = -θ2 := by rw [hAntiL, hAntiR, h1210, neg_neg]
  have h1202 : T 1 2 0 2 = -θ1 := by rw [hAntiR, h1220]
  have h2120 : T 2 1 2 0 = -θ1 := by rw [hAntiL, h1220]
  have h2102 : T 2 1 0 2 = θ1 := by rw [hAntiL, hAntiR, h1220, neg_neg]
  have h1021 : T 1 0 2 1 = θ2 := by rw [hAntiR, h1012, neg_neg]
  have h0112 : T 0 1 1 2 = θ2 := by rw [hAntiL, h1012, neg_neg]
  have h0121 : T 0 1 2 1 = -θ2 := by rw [hAntiL, hAntiR, h1012, neg_neg]
  have h2021 : T 2 0 2 1 = -θ1 := by rw [hAntiR, h2012]
  have h0212 : T 0 2 1 2 = -θ1 := by rw [hAntiL, h2012]
  have h0221 : T 0 2 2 1 = θ1 := by rw [hAntiL, hAntiR, h2012, neg_neg]
  have h1212 : T 1 2 1 2 = -r1221 := by rw [hAntiR, h1221]
  have h2121 : T 2 1 2 1 = -r1221 := by rw [hAntiL, h1221]
  have h2112 : T 2 1 1 2 = r1221 := by rw [hAntiL, hAntiR, h1221, neg_neg]
  fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases m
  all_goals first
    | exact (hSelfL _ _ _).trans (by simp [hypRiemannComp])
    | exact (hSelfR _ _ _).trans (by simp [hypRiemannComp])
    | (dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hypRiemannComp];
        assumption)

/-- Formula `\eqref{S-Rijkl}`: complete Riemann curvature components
`R(e_i, e_j, e_l, e_m)` in any adapted `φ`-basis `{e₀, e₁, e₂}` on `𝒮(𝒩)`. -/
theorem hyp_riemannCurvatureTensor_phiBasis (Q : AlmostParacomplexMetricStructure J N)
    [Fact (Module.finrank ℝ F = 2)] {k' : N → ℝ}
    (hk' : AlmostParacomplexMetricStructure.IsSpaceForm2D J N k')
    (p : HypManifold Q) (B : PhiBasis3 (hypApapR Q) p) (i j l m : Fin 3) :
    (leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)).riemannCurvatureTensor p
        (B.e i) (B.e j) (B.e l) (B.e m) =
      hypRiemannComp (hypR1221 Q k' p B)
        (Q.leeFormTheta p.ofWithMetric.2 (toHyp (B.e 1)).2)
        (Q.leeFormTheta p.ofWithMetric.2 (toHyp (B.e 2)).2) i j l m := by
  let R4 := (leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)).riemannCurvatureTensor p
  change R4 (B.e i) (B.e j) (B.e l) (B.e m) = _
  have hmc := isMetricCompatible_leviCivitaConnection (I := 𝓘(ℝ).prod J) (M := HypManifold Q)
  have hSelfL : ∀ u v w, R4 u u v w = 0 := fun u v w ↦ by
    simp [R4, CovariantDerivative.riemannCurvatureTensor_apply,
      (leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)).curvatureTensor_self]
  have hSelfR : ∀ u v w, R4 u v w w = 0 := fun u v w ↦ by
    linarith [hmc.riemannCurvatureTensor_antisymm_last
      (cov := leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)) p u v w w]
  have hAntiL : ∀ u v w z, R4 v u w z = -R4 u v w z := fun u v w z ↦ by
    simp [R4, CovariantDerivative.riemannCurvatureTensor_apply,
      (leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)).curvatureTensor_antisymm p u v]
  have hAntiR : ∀ u v w z, R4 u v z w = -R4 u v w z := fun u v w z ↦
    (hmc.riemannCurvatureTensor_antisymm_last
      (cov := leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)) p u v z w).trans (by ring)
  let u₁ : TangentSpace J p.ofWithMetric.2 := (toHyp (B.e 1)).2
  let u₂ : TangentSpace J p.ofWithMetric.2 := (toHyp (B.e 2)).2
  have hBe0 : B.e 0 = hypXi p := B.e0_eq_ξ.trans (hypApapR_ξ Q p)
  have hη1 : (toHyp (B.e 1)).1 = 0 := by have h := B.η_e1; rwa [hypApapR_η] at h
  have hη2 : (toHyp (B.e 2)).1 = 0 := by have h := B.η_e2; rwa [hypApapR_η] at h
  have hBe1 : B.e 1 = ofHyp p (0, u₁) :=
    hyp_ext_tan (hη1.trans (congrArg Prod.fst (toHyp_ofHyp p (0, u₁))).symm)
      (congrArg Prod.snd (toHyp_ofHyp p (0, u₁))).symm
  have hBe2 : B.e 2 = ofHyp p (0, u₂) :=
    hyp_ext_tan (hη2.trans (congrArg Prod.fst (toHyp_ofHyp p (0, u₂))).symm)
      (congrArg Prod.snd (toHyp_ofHyp p (0, u₂))).symm
  have hPu₁ : Q.P p.ofWithMetric.2 u₁ = u₂ := by
    have h1 := congrArg (fun v ↦ (toHyp v).2) B.φ_e1
    rw [hypApapR_φ] at h1; simpa [u₁, u₂] using h1
  have hPu₂ : Q.P p.ofWithMetric.2 u₂ = u₁ := by
    have h2 := congrArg (fun v ↦ (toHyp v).2) B.φ_e2
    rw [hypApapR_φ] at h2; simpa [u₁, u₂] using h2
  have he11 := B.inner_self 1
  have he22 := B.inner_self 2
  have he12 := B.inner_ne (by decide : (1 : Fin 3) ≠ 2)
  have he21 := B.inner_ne (by decide : (2 : Fin 3) ≠ 1)
  have hL_e1 : inner ℝ (B.e 1) (hypHorLift (leeSharp Q) p) =
      Real.cosh (2 * tCoord p.ofWithMetric.1) * Q.leeFormTheta p.ofWithMetric.2 u₁ +
        Real.sinh (2 * tCoord p.ofWithMetric.1) * Q.leeFormTheta p.ofWithMetric.2 u₂ := by
    rw [hBe1, hypManifold_inner]
    simp only [toHyp_ofHyp, toHyp_hypHorLift, zero_mul, zero_add,
      (Q.inner_P_right p.ofWithMetric.2 u₁ (leeSharp Q p.ofWithMetric.2)).trans
        (real_inner_comm _ _),
      hPu₁]
    have hc1 : inner ℝ u₁ (leeSharp Q p.ofWithMetric.2) =
        Q.leeFormTheta p.ofWithMetric.2 u₁ :=
      (real_inner_comm _ _).trans (inner_leeSharp Q p.ofWithMetric.2 u₁)
    have hc2 : inner ℝ (leeSharp Q p.ofWithMetric.2) u₂ =
        Q.leeFormTheta p.ofWithMetric.2 u₂ :=
      inner_leeSharp Q p.ofWithMetric.2 u₂
    rw [hc1, hc2]
  have hθ_e1 : inner ℝ (hypLeeSharpHor Q p) (B.e 1) = Q.leeFormTheta p.ofWithMetric.2 u₁ := by
    rw [hBe1]; exact inner_hypLeeSharpHor_hor Q p u₁
  have hθ_e2 : inner ℝ (hypLeeSharpHor Q p) (B.e 2) = Q.leeFormTheta p.ofWithMetric.2 u₂ := by
    rw [hBe2]; exact inner_hypLeeSharpHor_hor Q p u₂
  have hθ_e1' : inner ℝ (B.e 1) (hypLeeSharpHor Q p) = Q.leeFormTheta p.ofWithMetric.2 u₁ :=
    (real_inner_comm _ _).trans hθ_e1
  have hθ_e2' : inner ℝ (B.e 2) (hypLeeSharpHor Q p) = Q.leeFormTheta p.ofWithMetric.2 u₂ :=
    (real_inner_comm _ _).trans hθ_e2
  have hR_1221 : R4 (B.e 1) (B.e 2) (B.e 2) (B.e 1) = hypR1221 Q k' p B := by
    have h := (hyp_riemannCurvatureTensor_eq Q hk' p u₁ u₂ u₂ u₁).1
    simp only [← hBe1, ← hBe2] at h
    rw [show R4 (B.e 1) (B.e 2) (B.e 2) (B.e 1) = _ from h, hypR1221_def]
    simp only [pi1Bilin_apply, pi2Bilin_apply, B.φ_e1, B.φ_e2, he11, he22, he12, he21,
      hL_e1, hPu₁]
    dsimp only [u₁, u₂]
    ring
  have hR_1210 : R4 (B.e 1) (B.e 2) (B.e 1) (B.e 0) = -Q.leeFormTheta p.ofWithMetric.2 u₂ := by
    have h := (hyp_riemannCurvatureTensor_eq Q hk' p u₁ u₂ u₁ u₁).2.1
    simp only [← hBe1, ← hBe2, ← hBe0] at h
    rw [show R4 (B.e 1) (B.e 2) (B.e 1) (B.e 0) = _ from h]
    simp only [pi1Bilin_apply, pi2Bilin_apply, B.φ_e1, B.φ_e2, he11, he22, he12, he21,
      hθ_e1', hθ_e2']
    ring
  have hR_1220 : R4 (B.e 1) (B.e 2) (B.e 2) (B.e 0) = Q.leeFormTheta p.ofWithMetric.2 u₁ := by
    have h := (hyp_riemannCurvatureTensor_eq Q hk' p u₁ u₂ u₂ u₁).2.1
    simp only [← hBe1, ← hBe2, ← hBe0] at h
    rw [show R4 (B.e 1) (B.e 2) (B.e 2) (B.e 0) = _ from h]
    simp only [pi1Bilin_apply, pi2Bilin_apply, B.φ_e1, B.φ_e2, he11, he22, he12, he21,
      hθ_e1', hθ_e2']
    ring
  have hR_1012 : R4 (B.e 1) (B.e 0) (B.e 1) (B.e 2) = -Q.leeFormTheta p.ofWithMetric.2 u₂ := by
    have h := (hyp_riemannCurvatureTensor_eq Q hk' p u₁ u₁ u₁ u₂).2.2.2.1
    simp only [← hBe1, ← hBe2, ← hBe0] at h
    rw [show R4 (B.e 1) (B.e 0) (B.e 1) (B.e 2) = _ from h]
    simp only [pi1Bilin_apply, pi2Bilin_apply, B.φ_e1, B.φ_e2,
      (hypApapR Q).inner_φ_left p (hypLeeSharpHor Q p), he11, he22, he12, hθ_e1, hθ_e2]
    ring
  have hR_2012 : R4 (B.e 2) (B.e 0) (B.e 1) (B.e 2) = Q.leeFormTheta p.ofWithMetric.2 u₁ := by
    have h := (hyp_riemannCurvatureTensor_eq Q hk' p u₂ u₁ u₁ u₂).2.2.2.1
    simp only [← hBe1, ← hBe2, ← hBe0] at h
    rw [show R4 (B.e 2) (B.e 0) (B.e 1) (B.e 2) = _ from h]
    simp only [pi1Bilin_apply, pi2Bilin_apply, B.φ_e1, B.φ_e2,
      (hypApapR Q).inner_φ_left p (hypLeeSharpHor Q p), he22, he12, he21, hθ_e1, hθ_e2]
    ring
  have hR_0110 : R4 (B.e 0) (B.e 1) (B.e 1) (B.e 0) = -1 := by
    have h := (hyp_riemannCurvatureTensor_eq Q hk' p u₁ u₁ u₁ u₁).2.2.2.2.2
    simp only [← hBe1, ← hBe0, he11] at h
    exact h
  have hR_0220 : R4 (B.e 0) (B.e 2) (B.e 2) (B.e 0) = -1 := by
    have h := (hyp_riemannCurvatureTensor_eq Q hk' p u₂ u₂ u₂ u₂).2.2.2.2.2
    simp only [← hBe2, ← hBe0, he22] at h
    exact h
  have hR_0120 : R4 (B.e 0) (B.e 1) (B.e 2) (B.e 0) = 0 := by
    have h := (hyp_riemannCurvatureTensor_eq Q hk' p u₁ u₁ u₂ u₁).2.2.2.2.2
    simp only [← hBe1, ← hBe2, ← hBe0, he12, neg_zero] at h
    exact h
  have hR_0210 : R4 (B.e 0) (B.e 2) (B.e 1) (B.e 0) = 0 := by
    have h := (hyp_riemannCurvatureTensor_eq Q hk' p u₂ u₂ u₁ u₁).2.2.2.2.2
    simp only [← hBe1, ← hBe2, ← hBe0, he21, neg_zero] at h
    exact h
  exact hypRiemannComp_of_symm (fun a b c d ↦ R4 (B.e a) (B.e b) (B.e c) (B.e d))
    (hypR1221 Q k' p B) (Q.leeFormTheta p.ofWithMetric.2 u₁) (Q.leeFormTheta p.ofWithMetric.2 u₂)
    (fun a b c ↦ hSelfL _ _ _) (fun a b c ↦ hSelfR _ _ _)
    (fun a b c d ↦ hAntiL _ _ _ _) (fun a b c d ↦ hAntiR _ _ _ _)
    hR_1221 hR_1210 hR_1220 hR_1012 hR_2012 hR_0110 hR_0220 hR_0120 hR_0210 i j l m

/-! ### Sectional, Ricci, `$*$`-Ricci, Scalar Curvatures (`\eqref{S-kij}`, `\eqref{S-rhotau}`) -/

/-- Formula `\eqref{S-kij}`: the basic sectional curvatures `k_{ij} = k(e_i, e_j)` in any
adapted `φ`-basis `{e₀, e₁, e₂}` on `𝒮(𝒩)` satisfy
`k_{12} = R_{1221}` and `k_{01} = k_{02} = -1`. -/
theorem hyp_sectionalCurv_phiBasis (Q : AlmostParacomplexMetricStructure J N)
    [Fact (Module.finrank ℝ F = 2)] {k' : N → ℝ}
    (hk' : AlmostParacomplexMetricStructure.IsSpaceForm2D J N k')
    (p : HypManifold Q) (B : PhiBasis3 (hypApapR Q) p) :
    sectionalCurv p (B.e 1) (B.e 2) = hypR1221 Q k' p B ∧
    sectionalCurv p (B.e 0) (B.e 1) = -1 ∧
    sectionalCurv p (B.e 0) (B.e 2) = -1 := by
  simp only [sectionalCurv_def, hyp_riemannCurvatureTensor_phiBasis Q hk' p B, hypRiemannComp,
    pi1Bilin_apply, B.inner_self, B.inner_ne (by decide : (1 : Fin 3) ≠ 2),
    B.inner_ne (by decide : (2 : Fin 3) ≠ 1), B.inner_ne (by decide : (0 : Fin 3) ≠ 1),
    B.inner_ne (by decide : (1 : Fin 3) ≠ 0), B.inner_ne (by decide : (0 : Fin 3) ≠ 2),
    B.inner_ne (by decide : (2 : Fin 3) ≠ 0)]
  refine ⟨by ring, by norm_num, by norm_num⟩

/-- Explicit component table `ρ_{jl}` (`\eqref{S-rhotau}`) in an adapted `φ`-basis on `𝒮(𝒩)`. -/
@[expose] def hypRicciComp (r1221 θ1 θ2 : ℝ) : Fin 3 → Fin 3 → ℝ
  | 0, 0 => -2
  | 1, 1 | 2, 2 => r1221 - 1
  | 0, 1 | 1, 0 => θ1
  | 0, 2 | 2, 0 => θ2
  | _, _ => 0

/-- Explicit component table `ρ^*_{jl}` (`\eqref{S-rhotau}`) in an adapted `φ`-basis on `𝒮(𝒩)`. -/
@[expose] def hypStarRicciComp (r1221 θ1 θ2 : ℝ) : Fin 3 → Fin 3 → ℝ
  | 1, 2 | 2, 1 => -r1221
  | 0, 1 | 1, 0 => -θ2
  | 0, 2 | 2, 0 => -θ1
  | _, _ => 0

/-- Formula `\eqref{S-rhotau}`: complete Ricci components `ρ_{jl}`, `$*$`-Ricci components
`ρ^*_{jl}`, scalar curvature `τ = 2 R_{1221} - 4`, and `$*$`-scalar curvature `τ^* = 0` in any
adapted `φ`-basis `{e₀, e₁, e₂}` on `𝒮(𝒩)`. -/
theorem hyp_ricci_starRicci_scalar (Q : AlmostParacomplexMetricStructure J N)
    [Fact (Module.finrank ℝ F = 2)] {k' : N → ℝ}
    (hk' : AlmostParacomplexMetricStructure.IsSpaceForm2D J N k')
    (p : HypManifold Q) (B : PhiBasis3 (hypApapR Q) p) :
    let r1221 := hypR1221 Q k' p B
    let θ1 := Q.leeFormTheta p.ofWithMetric.2 (toHyp (B.e 1)).2
    let θ2 := Q.leeFormTheta p.ofWithMetric.2 (toHyp (B.e 2)).2
    (∀ j l : Fin 3, ricci p (B.e j) (B.e l) = hypRicciComp r1221 θ1 θ2 j l) ∧
    (∀ j l : Fin 3, starRicci (hypApapR Q) p (B.e j) (B.e l) =
      hypStarRicciComp r1221 θ1 θ2 j l) ∧
    scalarCurv (I := 𝓘(ℝ).prod J) p = 2 * r1221 - 4 ∧
    starScalarCurv (hypApapR Q) p = 0 := by
  have hdim2 : Module.finrank ℝ F = 2 := Fact.out
  have hdim3 : Module.finrank ℝ (ℝ × F) = 3 := by simp [Module.finrank_prod, hdim2]
  let ob := B.toOrthonormalBasis hdim3
  dsimp only
  have hric : ∀ j l : Fin 3, ricci p (B.e j) (B.e l) =
      hypRicciComp (hypR1221 Q k' p B)
        (Q.leeFormTheta p.ofWithMetric.2 (toHyp (B.e 1)).2)
        (Q.leeFormTheta p.ofWithMetric.2 (toHyp (B.e 2)).2) j l := by
    intro j l
    rw [ricci_def,
      (leviCivitaConnection (𝓘(ℝ).prod J)
        (HypManifold Q)).ricciTensor_eq_sum_riemannCurvatureTensor p ob,
      Fin.sum_univ_three]
    simp only [ob, PhiBasis3.toOrthonormalBasis_apply,
      hyp_riemannCurvatureTensor_phiBasis Q hk' p B]
    fin_cases j <;> fin_cases l <;> simp [hypRiemannComp, hypRicciComp] <;> ring
  have hsric : ∀ j l : Fin 3, starRicci (hypApapR Q) p (B.e j) (B.e l) =
      hypStarRicciComp (hypR1221 Q k' p B)
        (Q.leeFormTheta p.ofWithMetric.2 (toHyp (B.e 1)).2)
        (Q.leeFormTheta p.ofWithMetric.2 (toHyp (B.e 2)).2) j l := by
    intro j l
    rw [starRicci_eq_sum_of_orthonormalBasis (hypApapR Q) p ob, Fin.sum_univ_three]
    simp only [ob, PhiBasis3.toOrthonormalBasis_apply, B.φ_e0, B.φ_e1, B.φ_e2, map_zero,
      hyp_riemannCurvatureTensor_phiBasis Q hk' p B]
    fin_cases j <;> fin_cases l <;> simp [hypRiemannComp, hypStarRicciComp]
  refine ⟨hric, hsric, ?_, ?_⟩
  · rw [scalarCurv_def,
      (leviCivitaConnection (𝓘(ℝ).prod J)
        (HypManifold Q)).scalarCurvature_eq_sum_riemannCurvatureTensor p ob,
      Fin.sum_univ_three]
    simp only [ob, PhiBasis3.toOrthonormalBasis_apply, Fin.sum_univ_three,
      hyp_riemannCurvatureTensor_phiBasis Q hk' p B, hypRiemannComp]
    ring
  · rw [starScalarCurv_eq_sum_of_orthonormalBasis (hypApapR Q) p ob, Fin.sum_univ_three]
    simp only [ob, PhiBasis3.toOrthonormalBasis_apply, hsric, hypStarRicciComp]
    norm_num

/-! ### Proposition 3.3, Theorem 3.4, and Corollary 3.5 (`main.tex:962–998`) -/

/-- **Proposition 3.3**: The hyperbolic extension `(𝒮(𝒩), φ, ξ, η, g)` over a 2-dimensional
paracomplex space-form `(𝒩, P, h)` has:
1. constant negative `ξ`-sectional curvatures equal to `-1`;
2. vanishing `$*$`-scalar curvature (`τ^* = 0`). -/
theorem hyp_curvature_properties (Q : AlmostParacomplexMetricStructure J N)
    [Fact (Module.finrank ℝ F = 2)] {k' : N → ℝ}
    (hk' : AlmostParacomplexMetricStructure.IsSpaceForm2D J N k') :
    (∀ (p : HypManifold Q) (u : TangentSpace (𝓘(ℝ).prod J) p),
      u ≠ 0 → inner ℝ (hypXi p) u = 0 → sectionalCurv p (hypXi p) u = -1) ∧
    (∀ p : HypManifold Q, starScalarCurv (hypApapR Q) p = 0) := by
  have hdim2 : Module.finrank ℝ F = 2 := Fact.out
  refine ⟨?_, ?_⟩
  · intro p u hu hξu
    have hu1 : (toHyp u).1 = 0 := by simpa [hypManifold_inner] using hξu
    have hu_eq : u = ofHyp p (0, (toHyp u).2) := by
      apply hyp_ext_tan <;> simp [hu1]
    have hR := (hyp_riemannCurvatureTensor_eq Q hk' p (toHyp u).2 (toHyp u).2 (toHyp u).2
      (toHyp u).2).2.2.2.2.2
    rw [← hu_eq] at hR
    have hξξ : inner ℝ (hypXi p) (hypXi p) = 1 := by rw [hypManifold_inner]; simp
    have huξ : inner ℝ u (hypXi p) = 0 := by rw [real_inner_comm]; exact hξu
    have huu_ne : inner ℝ u u ≠ 0 := inner_self_ne_zero.mpr hu
    rw [sectionalCurv_def, hR, pi1Bilin_apply, hξξ, hξu, huξ, mul_one, mul_zero, sub_zero,
      neg_div, div_self huu_ne]
  · intro p
    obtain ⟨e'₁, e'₂, hPe₁, hPe₂, he₁₁, he₂₂, he₁₂⟩ :=
      Q.exists_orthonormalPBasis_of_dim_two hdim2 p.ofWithMetric.2
    let B := hypPhiBasis p e'₁ e'₂ hPe₁ hPe₂ he₁₁ he₂₂ he₁₂
    exact (hyp_ricci_starRicci_scalar Q hk' p B).2.2.2

/-- Helper deducing `Q.IsW0` whenever `θ'(e₁) = θ'(e₂) = 0` in `hypPhiBasis` at `t = 1` for every
`y : N`. -/
private theorem isW0_of_hypPhiBasis_leeFormTheta_zero (Q : AlmostParacomplexMetricStructure J N)
    [Fact (Module.finrank ℝ F = 2)]
    (h0 : ∀ (y : N) (e'₁ e'₂ : TangentSpace J y)
      (hPe₁ : Q.P y e'₁ = e'₂) (hPe₂ : Q.P y e'₂ = e'₁)
      (he₁₁ : inner ℝ e'₁ e'₁ = 1) (he₂₂ : inner ℝ e'₂ e'₂ = 1)
      (he₁₂ : inner ℝ e'₁ e'₂ = 0),
      let t₀ : RPos := ⟨1, zero_lt_one⟩
      let p : HypManifold Q := TauCeti.WithMetric.toWithMetric (HypMetric Q) (t₀, y)
      let B := hypPhiBasis p e'₁ e'₂ hPe₁ hPe₂ he₁₁ he₂₂ he₁₂
      Q.leeFormTheta y (toHyp (B.e 1)).2 = 0 ∧ Q.leeFormTheta y (toHyp (B.e 2)).2 = 0) :
    Q.IsW0 := by
  have hdim2 : Module.finrank ℝ F = 2 := Fact.out
  rw [Q.isW0_iff_tensorF_eq_zero]
  intro y u v w
  let t₀ : RPos := ⟨1, zero_lt_one⟩
  let p : HypManifold Q := TauCeti.WithMetric.toWithMetric (HypMetric Q) (t₀, y)
  obtain ⟨e'₁, e'₂, hPe₁, hPe₂, he₁₁, he₂₂, he₁₂⟩ :=
    Q.exists_orthonormalPBasis_of_dim_two hdim2 y
  let B := hypPhiBasis p e'₁ e'₂ hPe₁ hPe₂ he₁₁ he₂₂ he₁₂
  obtain ⟨hth_e1, hth_e2⟩ := h0 y e'₁ e'₂ hPe₁ hPe₂ he₁₁ he₂₂ he₁₂
  have hθ_zero : ∀ z : TangentSpace J y, Q.leeFormTheta y z = 0 := by
    intro z
    let f₁ : TangentSpace J y := (toHyp (B.e 1)).2
    let f₂ : TangentSpace J y := (toHyp (B.e 2)).2
    let bVec : Fin 2 → TangentSpace J y := ![f₁, f₂]
    have hf1_eq : f₁ = Real.cosh (tCoord t₀) • e'₁ - Real.sinh (tCoord t₀) • e'₂ :=
      hypPhiBasis_e1_toHyp p e'₁ e'₂ hPe₁ hPe₂ he₁₁ he₂₂ he₁₂
    have hf2_eq : f₂ = -Real.sinh (tCoord t₀) • e'₁ + Real.cosh (tCoord t₀) • e'₂ :=
      hypPhiBasis_e2_toHyp p e'₁ e'₂ hPe₁ hPe₂ he₁₁ he₂₂ he₁₂
    have hcs : Real.cosh (tCoord t₀) ^ 2 - Real.sinh (tCoord t₀) ^ 2 = 1 :=
      Real.cosh_sq_sub_sinh_sq _
    have he₂₁ : inner ℝ e'₂ e'₁ = 0 := by rw [real_inner_comm]; exact he₁₂
    have hli : LinearIndependent ℝ bVec := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_two] at hc
      simp only [bVec, Matrix.cons_val_zero, Matrix.cons_val_one, hf1_eq, hf2_eq] at hc
      have h1 := congrArg (fun x ↦ inner ℝ e'₁ x) hc
      have h2 := congrArg (fun x ↦ inner ℝ e'₂ x) hc
      simp only [inner_add_right, inner_sub_right, inner_smul_right,
        he₁₁, he₂₂, he₁₂, he₂₁, mul_one, mul_zero, add_zero, zero_add,
        sub_zero, zero_sub, inner_zero_right] at h1 h2
      intro i
      fin_cases i
      · change c 0 = 0
        linear_combination -c 0 * hcs + Real.cosh (tCoord t₀) * h1 +
          Real.sinh (tCoord t₀) * h2
      · change c 1 = 0
        linear_combination -c 1 * hcs + Real.sinh (tCoord t₀) * h1 +
          Real.cosh (tCoord t₀) * h2
    have htop : ⊤ ≤ Submodule.span ℝ (Set.range bVec) :=
      le_of_eq (hli.span_eq_top_of_card_eq_finrank (by
        rw [Fintype.card_fin]; exact hdim2.symm)).symm
    let bN := Module.Basis.mk hli htop
    have hbf1 : bN 0 = (toHyp (B.e 1)).2 := by simp [bN, bVec, f₁]
    have hbf2 : bN 1 = (toHyp (B.e 2)).2 := by simp [bN, bVec, f₂]
    rw [← bN.sum_repr z, Fin.sum_univ_two, Q.leeFormTheta_add, Q.leeFormTheta_smul,
      Q.leeFormTheta_smul, hbf1, hbf2, hth_e1, hth_e2]
    ring
  rw [Q.tensorF_eq_W1_of_dim_two hdim2 y, hθ_zero, hθ_zero,
    Q.leeFormThetaStar_eq_neg_leeFormTheta_P, Q.leeFormThetaStar_eq_neg_leeFormTheta_P,
    hθ_zero, hθ_zero]
  ring

/-- **Theorem 3.4** (``): The following three properties of `(𝒮(𝒩), φ, ξ, η, g)`
over a 2-dimensional paracomplex space-form `(𝒩, P, h)` of curvature `k'` are pairwise
equivalent:
1. `(𝒩, P, h)` is a `𝒲₀`-manifold (`Q.IsW0`);
2. `ρ = k' cosh(2t) g - (2 + k' cosh(2t)) η ⊗ η` (para-`η`-Einstein condition);
3. `ρ^* = -(1 + k' cosh(2t)) (g̃ - η ⊗ η)`. -/
theorem hyp_w0_ricci_starRicci_iff (Q : AlmostParacomplexMetricStructure J N)
    [Fact (Module.finrank ℝ F = 2)] {k' : N → ℝ}
    (hk' : AlmostParacomplexMetricStructure.IsSpaceForm2D J N k') :
    (Q.IsW0 ↔
      ∀ (p : HypManifold Q) (u v : TangentSpace (𝓘(ℝ).prod J) p),
        ricci p u v =
          k' p.ofWithMetric.2 * Real.cosh (2 * tCoord p.ofWithMetric.1) * inner ℝ u v -
            (2 + k' p.ofWithMetric.2 * Real.cosh (2 * tCoord p.ofWithMetric.1)) *
              (hypApapR Q).η p u * (hypApapR Q).η p v) ∧
    (Q.IsW0 ↔
      ∀ (p : HypManifold Q) (u v : TangentSpace (𝓘(ℝ).prod J) p),
        starRicci (hypApapR Q) p u v =
          -(1 + k' p.ofWithMetric.2 * Real.cosh (2 * tCoord p.ofWithMetric.1)) *
            (assocMetric (hypApapR Q) p u v -
              (hypApapR Q).η p u * (hypApapR Q).η p v)) := by
  have hdim2 : Module.finrank ℝ F = 2 := Fact.out
  have hdim3 : Module.finrank ℝ (ℝ × F) = 3 := by simp [Module.finrank_prod, hdim2]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro hW0 p u v
    obtain ⟨e'₁, e'₂, hPe₁, hPe₂, he₁₁, he₂₂, he₁₂⟩ :=
      Q.exists_orthonormalPBasis_of_dim_two hdim2 p.ofWithMetric.2
    let B := hypPhiBasis p e'₁ e'₂ hPe₁ hPe₂ he₁₁ he₂₂ he₁₂
    let ob := B.toOrthonormalBasis hdim3
    have hric := (hyp_ricci_starRicci_scalar Q hk' p B).1
    have hr1221 := hypR1221_eq_of_isW0 Q k' hW0 p B
    have hbasis : ∀ a b : Fin 3,
        ricci p (B.e a) (B.e b) =
          k' p.ofWithMetric.2 * Real.cosh (2 * tCoord p.ofWithMetric.1) *
              inner ℝ (B.e a) (B.e b) -
            (2 + k' p.ofWithMetric.2 * Real.cosh (2 * tCoord p.ofWithMetric.1)) *
              (hypApapR Q).η p (B.e a) * (hypApapR Q).η p (B.e b) := by
      intro a b
      rw [hric a b, hr1221]
      have hη0 : (hypApapR Q).η p (B.e 0) = 1 := B.η_e0
      have hη1 : (hypApapR Q).η p (B.e 1) = 0 := B.η_e1
      have hη2 : (hypApapR Q).η p (B.e 2) = 0 := B.η_e2
      have h00 : inner ℝ (B.e 0) (B.e 0) = 1 := B.inner_self 0
      have h11 : inner ℝ (B.e 1) (B.e 1) = 1 := B.inner_self 1
      have h22 : inner ℝ (B.e 2) (B.e 2) = 1 := B.inner_self 2
      have h01 : inner ℝ (B.e 0) (B.e 1) = 0 := B.inner_ne (by decide : (0 : Fin 3) ≠ 1)
      have h02 : inner ℝ (B.e 0) (B.e 2) = 0 := B.inner_ne (by decide : (0 : Fin 3) ≠ 2)
      have h10 : inner ℝ (B.e 1) (B.e 0) = 0 := B.inner_ne (by decide : (1 : Fin 3) ≠ 0)
      have h12 : inner ℝ (B.e 1) (B.e 2) = 0 := B.inner_ne (by decide : (1 : Fin 3) ≠ 2)
      have h20 : inner ℝ (B.e 2) (B.e 0) = 0 := B.inner_ne (by decide : (2 : Fin 3) ≠ 0)
      have h21 : inner ℝ (B.e 2) (B.e 1) = 0 := B.inner_ne (by decide : (2 : Fin 3) ≠ 1)
      have hθ1 : Q.leeFormTheta p.ofWithMetric.2 (toHyp (B.e 1)).2 = 0 :=
        isW0_leeFormTheta_eq_zero hW0 _ _
      have hθ2 : Q.leeFormTheta p.ofWithMetric.2 (toHyp (B.e 2)).2 = 0 :=
        isW0_leeFormTheta_eq_zero hW0 _ _
      fin_cases a <;> fin_cases b <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hypRicciComp]
      · rw [h00, hη0]; ring
      · rw [h01, hη0, hη1, hθ1]; ring
      · rw [h02, hη0, hη2, hθ2]; ring
      · rw [h10, hη1, hη0, hθ1]; ring
      · rw [h11, hη1]; ring
      · rw [h12, hη1, hη2]; ring
      · rw [h20, hη2, hη0, hθ2]; ring
      · rw [h21, hη2, hη1]; ring
      · rw [h22, hη2]; ring
    have hric_repr : ∀ a b : TangentSpace (𝓘(ℝ).prod J) p,
        ricci p a b = ∑ i : Fin 3, ∑ j : Fin 3,
          inner ℝ (B.e i) a * inner ℝ (B.e j) b * ricci p (B.e i) (B.e j) := fun a b ↦ by
      rw [ricci_def]
      conv_lhs => rw [← ob.sum_repr' a, ← ob.sum_repr' b]
      simp only [ob, PhiBasis3.toOrthonormalBasis_apply, Fin.sum_univ_three,
        map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, ricci_def]
      ring
    have hrhs_repr : ∀ a b : TangentSpace (𝓘(ℝ).prod J) p,
        k' p.ofWithMetric.2 * Real.cosh (2 * tCoord p.ofWithMetric.1) * inner ℝ a b -
          (2 + k' p.ofWithMetric.2 * Real.cosh (2 * tCoord p.ofWithMetric.1)) *
            (hypApapR Q).η p a * (hypApapR Q).η p b =
        ∑ i : Fin 3, ∑ j : Fin 3,
          inner ℝ (B.e i) a * inner ℝ (B.e j) b *
            (k' p.ofWithMetric.2 * Real.cosh (2 * tCoord p.ofWithMetric.1) *
                inner ℝ (B.e i) (B.e j) -
              (2 + k' p.ofWithMetric.2 * Real.cosh (2 * tCoord p.ofWithMetric.1)) *
                (hypApapR Q).η p (B.e i) * (hypApapR Q).η p (B.e j)) := fun a b ↦ by
      conv_lhs => rw [← ob.sum_repr' a, ← ob.sum_repr' b]
      simp only [ob, PhiBasis3.toOrthonormalBasis_apply, Fin.sum_univ_three,
        map_add, map_smul, smul_eq_mul, inner_add_left, inner_add_right,
        inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
      ring
    rw [hric_repr u v, hrhs_repr u v]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hbasis a b]
  · intro hric_eq
    refine isW0_of_hypPhiBasis_leeFormTheta_zero Q fun y e'₁ e'₂ hPe₁ hPe₂ he₁₁ he₂₂ he₁₂ ↦ ?_
    let t₀ : RPos := ⟨1, zero_lt_one⟩
    let p : HypManifold Q := TauCeti.WithMetric.toWithMetric (HypMetric Q) (t₀, y)
    let B := hypPhiBasis p e'₁ e'₂ hPe₁ hPe₂ he₁₁ he₂₂ he₁₂
    have hric := (hyp_ricci_starRicci_scalar Q hk' p B).1
    have h01 := (hric 0 1).symm.trans (hric_eq p (B.e 0) (B.e 1))
    have h02 := (hric 0 2).symm.trans (hric_eq p (B.e 0) (B.e 2))
    simp only [hypRicciComp, B.inner_ne (by decide : (0 : Fin 3) ≠ 1),
      B.inner_ne (by decide : (0 : Fin 3) ≠ 2), B.η_e1, B.η_e2,
      mul_zero, sub_zero] at h01 h02
    exact ⟨h01, h02⟩
  · intro hW0 p u v
    obtain ⟨e'₁, e'₂, hPe₁, hPe₂, he₁₁, he₂₂, he₁₂⟩ :=
      Q.exists_orthonormalPBasis_of_dim_two hdim2 p.ofWithMetric.2
    let B := hypPhiBasis p e'₁ e'₂ hPe₁ hPe₂ he₁₁ he₂₂ he₁₂
    let ob := B.toOrthonormalBasis hdim3
    have hsric := (hyp_ricci_starRicci_scalar Q hk' p B).2.1
    have hr1221 := hypR1221_eq_of_isW0 Q k' hW0 p B
    have hbasis : ∀ a b : Fin 3,
        starRicci (hypApapR Q) p (B.e a) (B.e b) =
          -(1 + k' p.ofWithMetric.2 * Real.cosh (2 * tCoord p.ofWithMetric.1)) *
            inner ℝ (B.e a) ((hypApapR Q).φ p (B.e b)) := by
      intro a b
      rw [hsric a b, hr1221]
      have hφ0 : (hypApapR Q).φ p (B.e 0) = 0 := B.φ_e0
      have hφ1 : (hypApapR Q).φ p (B.e 1) = B.e 2 := B.φ_e1
      have hφ2 : (hypApapR Q).φ p (B.e 2) = B.e 1 := B.φ_e2
      have h11 : inner ℝ (B.e 1) (B.e 1) = 1 := B.inner_self 1
      have h22 : inner ℝ (B.e 2) (B.e 2) = 1 := B.inner_self 2
      have h01 : inner ℝ (B.e 0) (B.e 1) = 0 := B.inner_ne (by decide : (0 : Fin 3) ≠ 1)
      have h02 : inner ℝ (B.e 0) (B.e 2) = 0 := B.inner_ne (by decide : (0 : Fin 3) ≠ 2)
      have h12 : inner ℝ (B.e 1) (B.e 2) = 0 := B.inner_ne (by decide : (1 : Fin 3) ≠ 2)
      have h21 : inner ℝ (B.e 2) (B.e 1) = 0 := B.inner_ne (by decide : (2 : Fin 3) ≠ 1)
      have hθ1 : Q.leeFormTheta p.ofWithMetric.2 (toHyp (B.e 1)).2 = 0 :=
        isW0_leeFormTheta_eq_zero hW0 _ _
      have hθ2 : Q.leeFormTheta p.ofWithMetric.2 (toHyp (B.e 2)).2 = 0 :=
        isW0_leeFormTheta_eq_zero hW0 _ _
      fin_cases a <;> fin_cases b <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hypStarRicciComp]
      · rw [hφ0, inner_zero_right]; ring
      · rw [hφ1, h02, hθ2]; ring
      · rw [hφ2, h01, hθ1]; ring
      · rw [hφ0, hθ2, inner_zero_right]; ring
      · rw [hφ1, h12]; ring
      · rw [hφ2, h11]; ring
      · rw [hφ0, hθ1, inner_zero_right]; ring
      · rw [hφ1, h22]; ring
      · rw [hφ2, h21]; ring
    have hassoc : assocMetric (hypApapR Q) p u v - (hypApapR Q).η p u * (hypApapR Q).η p v =
        inner ℝ u ((hypApapR Q).φ p v) := by
      rw [assocMetric_def]; ring
    rw [hassoc]
    have hsric_bilin : ∀ a b : TangentSpace (𝓘(ℝ).prod J) p,
        starRicci (hypApapR Q) p a b =
          ∑ i : Fin 3,
            (leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)).riemannCurvatureTensor p
              (ob i) a b ((hypApapR Q).φ p (ob i)) :=
      starRicci_eq_sum_of_orthonormalBasis (hypApapR Q) p ob
    have hlhs_repr : starRicci (hypApapR Q) p u v =
        ∑ a : Fin 3, ∑ b : Fin 3,
          inner ℝ (B.e a) u * inner ℝ (B.e b) v * starRicci (hypApapR Q) p (B.e a) (B.e b) := by
      rw [hsric_bilin u v]
      conv_lhs =>
        arg 2; ext i
        rw [← ob.sum_repr' u, ← ob.sum_repr' v]
      simp only [ob, PhiBasis3.toOrthonormalBasis_apply, Fin.sum_univ_three,
        map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hsric_bilin]
      ring
    have hrhs_repr :
        -(1 + k' p.ofWithMetric.2 * Real.cosh (2 * tCoord p.ofWithMetric.1)) *
            inner ℝ u ((hypApapR Q).φ p v) =
          ∑ a : Fin 3, ∑ b : Fin 3,
            inner ℝ (B.e a) u * inner ℝ (B.e b) v *
              (-(1 + k' p.ofWithMetric.2 * Real.cosh (2 * tCoord p.ofWithMetric.1)) *
                inner ℝ (B.e a) ((hypApapR Q).φ p (B.e b))) := by
      conv_lhs => rw [← ob.sum_repr' u, ← ob.sum_repr' v]
      simp only [ob, PhiBasis3.toOrthonormalBasis_apply, Fin.sum_univ_three,
        map_add, map_smul, inner_add_left, inner_add_right,
        inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
      ring
    rw [hlhs_repr, hrhs_repr]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hbasis a b]
  · intro hsric_eq
    refine isW0_of_hypPhiBasis_leeFormTheta_zero Q fun y e'₁ e'₂ hPe₁ hPe₂ he₁₁ he₂₂ he₁₂ ↦ ?_
    let t₀ : RPos := ⟨1, zero_lt_one⟩
    let p : HypManifold Q := TauCeti.WithMetric.toWithMetric (HypMetric Q) (t₀, y)
    let B := hypPhiBasis p e'₁ e'₂ hPe₁ hPe₂ he₁₁ he₂₂ he₁₂
    have hsric := (hyp_ricci_starRicci_scalar Q hk' p B).2.1
    have h02 := (hsric 0 2).symm.trans (hsric_eq p (B.e 0) (B.e 2))
    have h01 := (hsric 0 1).symm.trans (hsric_eq p (B.e 0) (B.e 1))
    simp only [hypStarRicciComp, assocMetric_def, B.φ_e1, B.φ_e2,
      B.inner_ne (by decide : (0 : Fin 3) ≠ 1), B.inner_ne (by decide : (0 : Fin 3) ≠ 2),
      B.η_e1, B.η_e2, mul_zero, add_zero, sub_self] at h02 h01
    exact ⟨by linarith, by linarith⟩

/-- Remark (`main.tex:981`): Condition (1) of Theorem 3.4 (`Q.IsW0`) is also equivalent to
`(𝒮(𝒩), φ, ξ, η, g)` belonging to the basic class `ℱ₄` (`IsInClassSet (hypApapR Q) {3}`). -/
theorem hyp_f4_ricci_starRicci_iff (Q : AlmostParacomplexMetricStructure J N)
    [Nonempty N] [Fact (Module.finrank ℝ F = 2)] {k' : N → ℝ}
    (hk' : AlmostParacomplexMetricStructure.IsSpaceForm2D J N k') :
    (IsInClassSet (hypApapR Q) {3} ↔
      ∀ (p : HypManifold Q) (u v : TangentSpace (𝓘(ℝ).prod J) p),
        ricci p u v =
          k' p.ofWithMetric.2 * Real.cosh (2 * tCoord p.ofWithMetric.1) * inner ℝ u v -
            (2 + k' p.ofWithMetric.2 * Real.cosh (2 * tCoord p.ofWithMetric.1)) *
              (hypApapR Q).η p u * (hypApapR Q).η p v) ∧
    (IsInClassSet (hypApapR Q) {3} ↔
      ∀ (p : HypManifold Q) (u v : TangentSpace (𝓘(ℝ).prod J) p),
        starRicci (hypApapR Q) p u v =
          -(1 + k' p.ofWithMetric.2 * Real.cosh (2 * tCoord p.ofWithMetric.1)) *
            (assocMetric (hypApapR Q) p u v -
              (hypApapR Q).η p u * (hypApapR Q).η p v)) :=
  ⟨(hyp_classification_F1_F4 Q).2.1.trans (hyp_w0_ricci_starRicci_iff Q hk').1,
    (hyp_classification_F1_F4 Q).2.1.trans (hyp_w0_ricci_starRicci_iff Q hk').2⟩

private lemma one_lt_cosh_of_pos {x : ℝ} (hx : 0 < x) : 1 < Real.cosh x := by
  rw [Real.cosh_eq]
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hexp_gt_one : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
  have hprod : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hsq_pos : 0 < (Real.exp x - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr hexp_gt_one)
  have hdiff : (Real.exp x + Real.exp (-x)) / 2 - 1 =
      (Real.exp x - 1) ^ 2 / (2 * Real.exp x) := by
    field_simp [hexp_pos.ne']
    linear_combination hprod
  linarith [div_pos hsq_pos (by positivity : 0 < 2 * Real.exp x)]

/-- **Corollary 3.5**: If `(𝒩, P, h)` is a `𝒲₀`-manifold of sectional curvature `k'`, then at
every point `p : 𝒮(𝒩)` (`t = tCoord p.1 > 0`, `y = p.2`):
1. `τ(p) = 2 (k'(y) cosh(2t) - 1)`;
2. `k'(y) < 0 ↔ τ(p) ≤ 2 (k'(y) - 1) ∧ 2 (k'(y) - 1) < -2`;
3. `k'(y) = 0 ↔ τ(p) = -2`;
4. `0 < k'(y) ↔ -2 < 2 (k'(y) - 1) ∧ 2 (k'(y) - 1) ≤ τ(p)`. -/
theorem hyp_w0_scalarCurv_properties (Q : AlmostParacomplexMetricStructure J N)
    [Fact (Module.finrank ℝ F = 2)] {k' : N → ℝ}
    (hk' : AlmostParacomplexMetricStructure.IsSpaceForm2D J N k')
    (hW0 : Q.IsW0) (p : HypManifold Q) :
    let t := tCoord p.ofWithMetric.1
    let y := p.ofWithMetric.2
    scalarCurv (I := 𝓘(ℝ).prod J) p = 2 * (k' y * Real.cosh (2 * t) - 1) ∧
    (k' y < 0 ↔
      scalarCurv (I := 𝓘(ℝ).prod J) p ≤ 2 * (k' y - 1) ∧ 2 * (k' y - 1) < -2) ∧
    (k' y = 0 ↔ scalarCurv (I := 𝓘(ℝ).prod J) p = -2) ∧
    (0 < k' y ↔
      -2 < 2 * (k' y - 1) ∧ 2 * (k' y - 1) ≤ scalarCurv (I := 𝓘(ℝ).prod J) p) := by
  have hdim2 : Module.finrank ℝ F = 2 := Fact.out
  dsimp only
  obtain ⟨e'₁, e'₂, hPe₁, hPe₂, he₁₁, he₂₂, he₁₂⟩ :=
    Q.exists_orthonormalPBasis_of_dim_two hdim2 p.ofWithMetric.2
  let B := hypPhiBasis p e'₁ e'₂ hPe₁ hPe₂ he₁₁ he₂₂ he₁₂
  have htau : scalarCurv (I := 𝓘(ℝ).prod J) p =
      2 * (k' p.ofWithMetric.2 * Real.cosh (2 * tCoord p.ofWithMetric.1) - 1) := by
    rw [(hyp_ricci_starRicci_scalar Q hk' p B).2.2.1, hypR1221_eq_of_isW0 Q k' hW0 p B]
    ring
  have ht_pos : 0 < 2 * tCoord p.ofWithMetric.1 := by
    have ht := tCoord_pos p.ofWithMetric.1
    positivity
  have hcosh_gt : 1 < Real.cosh (2 * tCoord p.ofWithMetric.1) := one_lt_cosh_of_pos ht_pos
  have hcosh_pos : 0 < Real.cosh (2 * tCoord p.ofWithMetric.1) := by linarith
  refine ⟨htau, ?_, ?_, ?_⟩
  · rw [htau]
    constructor
    · intro hk_neg
      have hmul : k' p.ofWithMetric.2 * (Real.cosh (2 * tCoord p.ofWithMetric.1) - 1) < 0 :=
        mul_neg_of_neg_of_pos hk_neg (by linarith)
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨_, hlt⟩
      linarith
  · rw [htau]
    constructor
    · intro hk0; rw [hk0]; ring
    · intro htau2
      have hmul : k' p.ofWithMetric.2 * Real.cosh (2 * tCoord p.ofWithMetric.1) = 0 := by
        linarith
      exact (mul_eq_zero.mp hmul).resolve_right hcosh_pos.ne'
  · rw [htau]
    constructor
    · intro hk_pos
      have hmul : 0 < k' p.ofWithMetric.2 * (Real.cosh (2 * tCoord p.ofWithMetric.1) - 1) :=
        mul_pos hk_pos (by linarith)
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hgt, _⟩
      linarith

end HyperbolicMain

end Papers.arxiv_2104_11053
