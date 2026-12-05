module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tekin Dereli, Keremcan Doğan,
   "'Anti-Commutable' Pre-Leibniz Algebroids and Admissible Connections", arXiv:2108.10199,
   https://arxiv.org/abs/2108.10199. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Alternating.DividedPower
public import Papers.arxiv_2108_10199.ProjectedBracket

import TauCeti.Data.Fin.Tuple.Basic

/-!
# Unprojected Bianchi & Ricci Identities, `E`-Forms, and Palais `E`-Exterior Derivative

Formalizes Section 3 of `arXiv:2108.10199` (`pc7`–`pc8`, `dc14`, `ec34`–`ec45`):

1. **Unprojected Bianchi & Ricci identities** (`pc7`–`pc8`, `ec34`–`ec36`, `ec43`):
   `bracketAssoc`, `unprojDefect`, `eCovDerivTorsion`, `eCovDerivCurvature`, repaired
   `eFirstBianchi_unprojected` and `eSecondBianchi_unprojected`,
   `eFirstBianchi_reduces_zero_locality`, `eRicciIdentity`, and `eRicciIdentity_torsionFree`.
2. **`E`-`2`-forms and `E`-`1`-forms** (`dc14`, `ec37`–`ec38`): `eTorsionTwoForm`,
   `eCurvatureTwoForm`, `eNonMetricityOneForm`, and `eConnOneForm`.
3. **Lie derivative and Palais `E`-exterior derivative** (`ec39`–`ec45`): `bracketLieDeriv`,
   `bracketExtDeriv`, `bracketExtDeriv_palais`, `bracketExtDeriv_zero`, `bracketExtDeriv_wedge`,
   germ locality `bracketExtDeriv_eq_of_eventuallyEq`, `bracketExtDeriv_sq_zero_form` (`ec41`),
   and repaired `bracketExtDeriv_sq_one_form` (`ec42` on `1`-forms).

## Source correspondence
* `main.tex` (`arXiv:2108.10199`, lines 666–770).
-/

public section

noncomputable section

open Bundle Manifold Module VectorField TauCeti
open scoped ContDiff Topology

namespace Papers.arxiv_2108_10199

section Helpers

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]

private lemma eInterior_eq_curryLeft (u : Cₛ^∞⟮I; F, V⟯) {p : ℕ} (Ω : EForm I F V (p + 1)) :
    eInterior u Ω = Ω.curryLeft u := by
  ext w; rw [eInterior_apply, AlternatingMap.curryLeft_apply_apply]

private lemma curryLeft_zsmul_apply (u : Cₛ^∞⟮I; F, V⟯) (c : ℤ) {p : ℕ}
    (Ω : EForm I F V (p + 1)) : (c • Ω).curryLeft u = c • Ω.curryLeft u := by
  ext w; rfl

private lemma domDomCongr_sub {a b : ℕ} (σ : Fin a ≃ Fin b) (η₁ η₂ : EForm I F V a) :
    (η₁ - η₂).domDomCongr σ = η₁.domDomCongr σ - η₂.domDomCongr σ := by
  ext v; simp [sub_apply]

private lemma domDomCongr_finCongr_self {a : ℕ} (h : a = a) (η : EForm I F V a) :
    η.domDomCongr (finCongr h) = η := by
  rw [show finCongr h = Equiv.refl _ from Equiv.ext fun _ ↦ Fin.ext rfl,
    AlternatingMap.domDomCongr_refl]

private def mkEBilinAlt2
    (Φ : Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯)
    (halt : ∀ v : Cₛ^∞⟮I; F, V⟯, Φ v v = 0) : EForm I F V 2 :=
  LinearMap.IsAlt.toAlternatingMap (show Φ.IsAlt from halt)

private lemma mkEBilinAlt2_apply
    (Φ : Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯)
    (halt : ∀ v : Cₛ^∞⟮I; F, V⟯, Φ v v = 0) (w : Fin 2 → Cₛ^∞⟮I; F, V⟯) :
    mkEBilinAlt2 Φ halt w = Φ (w 0) (w 1) := by rw [mkEBilinAlt2]; simp

/-- Bracket associator `Assoc([·, ·]')(u, v, w) := [u, [v, w]']' - [[u, v]', w]' - [v, [u, w]']'`
(`ec43`, `main.tex:748`). -/
def bracketAssoc (br : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯)
    (u v w : Cₛ^∞⟮I; F, V⟯) : Cₛ^∞⟮I; F, V⟯ :=
  br u (br v w) - br (br u v) w - br v (br u w)

theorem bracketAssoc_def (br : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯)
    (u v w : Cₛ^∞⟮I; F, V⟯) :
    bracketAssoc br u v w = br u (br v w) - br (br u v) w - br v (br u w) := by
  rw [bracketAssoc]

/-- For a skew-symmetric bilinear bracket, `[[u, v], w] + cycl.` equals `- bracketAssoc br u v w`.
-/
theorem cyclic_bracket_eq_neg_bracketAssoc
    (br : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯)
    (hanti : ∀ a b, br a b = -br b a) (u v w : Cₛ^∞⟮I; F, V⟯) :
    br (br u v) w + br (br v w) u + br (br w u) v = -bracketAssoc br u v w := by
  rw [bracketAssoc_def, hanti (br v w) u, hanti (br w u) v, hanti w u, LinearMap.map_neg (br v),
    neg_neg]; abel

variable [IsManifold I ∞ M] {A : AnchoredBundle I F V} {ι : Type*}

/-- `E`-non-metricity `1`-form `Q_{a b}(\nabla, g)(v) := Q(\nabla, g)(v, X_a, X_b)`
(`dc14`, `ec38`). -/
def eNonMetricityOneForm (conn : A.LinearEConn) (g : EBilinearForm I F V)
    (X : ι → Cₛ^∞⟮I; F, V⟯) (a b : ι) : EOneForm I F V where
  toFun v := AnchoredBundle.eNonMetricity conn g v (X a) (X b)
  map_add' _ _ := by simp only [map_add, LinearMap.add_apply]
  map_smul' _ _ := by simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply]

@[simp]
theorem eNonMetricityOneForm_apply (conn : A.LinearEConn) (g : EBilinearForm I F V)
    (X : ι → Cₛ^∞⟮I; F, V⟯) (a b : ι) (v : Cₛ^∞⟮I; F, V⟯) :
    eNonMetricityOneForm conn g X a b v = AnchoredBundle.eNonMetricity conn g v (X a) (X b) := by
  rw [eNonMetricityOneForm]; rfl

theorem eNonMetricityOneForm_symm (conn : A.LinearEConn) (g : EBilinearForm I F V)
    (X : ι → Cₛ^∞⟮I; F, V⟯) (a b : ι) :
    eNonMetricityOneForm conn g X a b = eNonMetricityOneForm conn g X b a := by
  ext v x
  rw [eNonMetricityOneForm_apply, eNonMetricityOneForm_apply, AnchoredBundle.eNonMetricity_symm]

/-- `E`-connection `1`-form `\omega^a{}_b(\nabla)(v) := \langle e^a, \nabla_v X_b \rangle`
(`dc14`, `ec38`). -/
def eConnOneForm (conn : A.LinearEConn) (α : ι → EOneForm I F V)
    (X : ι → Cₛ^∞⟮I; F, V⟯) (a b : ι) : EOneForm I F V where
  toFun v := α a (conn v (X b))
  map_add' _ _ := by rw [AnchoredBundle.EConn.map_add_left, map_add]
  map_smul' _ _ := by rw [AnchoredBundle.EConn.map_smul_left, LinearMap.map_smul, RingHom.id_apply]

@[simp]
theorem eConnOneForm_apply (conn : A.LinearEConn) (α : ι → EOneForm I F V)
    (X : ι → Cₛ^∞⟮I; F, V⟯) (a b : ι) (v : Cₛ^∞⟮I; F, V⟯) :
    eConnOneForm conn α X a b v = α a (conn v (X b)) := by rw [eConnOneForm]; rfl

end Helpers

/-! ### 1. Unprojected Bianchi (`pc7`, `ec34`), Ricci (`pc8`, `ec35`–`ec36`), & `2`-forms (`dc14`)
-/

section UnprojectedBianchiAndForms

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] {A : AnchoredBundle I F V}

/-- The unprojected locality defect `(1 - \mathcal{P}) L(e^a, \nabla_{X_a} u, v)` (`ec34`–`ec35`).
-/
def unprojDefect {B : LocalAlmostLeibnizAlgebroid A} (P : LocalityProjector B)
    (conn : A.LinearEConn) (u v : Cₛ^∞⟮I; F, V⟯) : Cₛ^∞⟮I; F, V⟯ :=
  traceContractL B.locality conn u v - traceContractL P.projLocality conn u v

theorem unprojDefect_def {B : LocalAlmostLeibnizAlgebroid A} (P : LocalityProjector B)
    (conn : A.LinearEConn) (u v : Cₛ^∞⟮I; F, V⟯) :
    unprojDefect P conn u v =
      traceContractL B.locality conn u v - traceContractL P.projLocality conn u v := by
  rw [unprojDefect]

theorem unprojDefect_eq_sub_map {B : LocalAlmostLeibnizAlgebroid A} (P : LocalityProjector B)
    (conn : A.LinearEConn) (u v : Cₛ^∞⟮I; F, V⟯) :
    unprojDefect P conn u v =
      traceContractL B.locality conn u v - P.toLinearMap (traceContractL B.locality conn u v) := by
  rw [unprojDefect_def, traceContractL_projLocality]

theorem projModifiedBracket_eq_modifiedBracket_add_unprojDefect
    {B : LocalAlmostLeibnizAlgebroid A} (P : LocalityProjector B) (conn : A.LinearEConn)
    (u v : Cₛ^∞⟮I; F, V⟯) :
    projModifiedBracket P conn u v =
      modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn u v + unprojDefect P conn u v := by
  rw [projModifiedBracket_apply, modifiedBracket_apply, unprojDefect_def]; abel

/-- `E`-covariant derivative of `E`-torsion along `u` (`pc7`, `ec34`). -/
def eCovDerivTorsion (B : LocalAlmostLeibnizAlgebroid A) (conn : A.LinearEConn)
    (u v w : Cₛ^∞⟮I; F, V⟯) : Cₛ^∞⟮I; F, V⟯ :=
  conn u (eTorsionOp B conn v w) - eTorsionOp B conn (conn u v) w -
    eTorsionOp B conn v (conn u w)

theorem eCovDerivTorsion_def (B : LocalAlmostLeibnizAlgebroid A) (conn : A.LinearEConn)
    (u v w : Cₛ^∞⟮I; F, V⟯) :
    eCovDerivTorsion B conn u v w =
      conn u (eTorsionOp B conn v w) - eTorsionOp B conn (conn u v) w -
        eTorsionOp B conn v (conn u w) := by rw [eCovDerivTorsion]

/-- `E`-covariant derivative of `E`-curvature along `u` (`pc7`, `ec34`). -/
def eCovDerivCurvature (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn)
    (u v w w' : Cₛ^∞⟮I; F, V⟯) : Cₛ^∞⟮I; F, V⟯ :=
  conn u (eCurvatureTensor B P conn v w w') - eCurvatureTensor B P conn (conn u v) w w' -
    eCurvatureTensor B P conn v (conn u w) w' - eCurvatureTensor B P conn v w (conn u w')

theorem eCovDerivCurvature_def (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn)
    (u v w w' : Cₛ^∞⟮I; F, V⟯) :
    eCovDerivCurvature B P conn u v w w' =
      conn u (eCurvatureTensor B P conn v w w') - eCurvatureTensor B P conn (conn u v) w w' -
        eCurvatureTensor B P conn v (conn u w) w' - eCurvatureTensor B P conn v w (conn u w') := by
  rw [eCovDerivCurvature]

/-- **Repaired first unprojected algebraic Bianchi identity** (`pc7`, `ec34` top, correcting the
signs on `\nabla_{(1-\mathcal{P})L}` and `[[u, v]_E^\nabla, w]_E^\nabla` from `+` to `-`). -/
theorem eFirstBianchi_unprojected (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn)
    (h : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn)
    (u v w : Cₛ^∞⟮I; F, V⟯) :
    eCurvatureTensor B P conn u v w + eCurvatureTensor B P conn v w u +
        eCurvatureTensor B P conn w u v =
      (eCovDerivTorsion B.toLocalAlmostLeibnizAlgebroid conn u v w +
          eTorsionOp B.toLocalAlmostLeibnizAlgebroid conn
            (eTorsionOp B.toLocalAlmostLeibnizAlgebroid conn u v) w -
          conn (unprojDefect P conn u v) w -
          modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn
            (modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn u v) w) +
        (eCovDerivTorsion B.toLocalAlmostLeibnizAlgebroid conn v w u +
          eTorsionOp B.toLocalAlmostLeibnizAlgebroid conn
            (eTorsionOp B.toLocalAlmostLeibnizAlgebroid conn v w) u -
          conn (unprojDefect P conn v w) u -
          modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn
            (modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn v w) u) +
        (eCovDerivTorsion B.toLocalAlmostLeibnizAlgebroid conn w u v +
          eTorsionOp B.toLocalAlmostLeibnizAlgebroid conn
            (eTorsionOp B.toLocalAlmostLeibnizAlgebroid conn w u) v -
          conn (unprojDefect P conn w u) v -
          modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn
            (modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn w u) v) := by
  let B₀ := B.toLocalAlmostLeibnizAlgebroid
  let br := modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn
  let T := eTorsionOp B₀ conn
  have hbr : ∀ x y, br x y = -br y x := (modifiedBracket_antisymm_iff _ _ _).2 h
  have hT : ∀ x y, T x y = -T y x := eTorsionOp_skew B₀ conn h
  have hR (x y z : Cₛ^∞⟮I; F, V⟯) : eCurvatureTensor B P conn x y z =
      conn x (conn y z) - conn y (conn x z) - conn (br x y) z -
        conn (unprojDefect P conn x y) z := by
    rw [eCurvatureTensor_apply, eCurvatureOp_eq_modified, unprojDefect_eq_sub_map]
  have hconnT (x y z : Cₛ^∞⟮I; F, V⟯) :
      conn x (T y z) = conn x (conn y z) - conn x (conn z y) - conn x (br y z) := by
    simp only [T, B₀, br, eTorsionOp_apply, AnchoredBundle.EConn.map_sub_right]
  have hpair (x y z : Cₛ^∞⟮I; F, V⟯) :
      conn x (br y z) - conn (br y z) x = T x (br y z) + br x (br y z) := by
    simp only [T, B₀, br, eTorsionOp_apply]; abel
  have hTpair (x y z : Cₛ^∞⟮I; F, V⟯) :
      T (conn x y) z + T z (conn y x) - T (T x y) z = T (br x y) z := by
    have hsub : conn x y - conn y x = T x y + br x y := by
      simp only [T, B₀, br, eTorsionOp_apply]; abel
    have h1 := congrArg (fun s ↦ T s z) hsub
    simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply] at h1
    rw [hT z (conn y x)]; linear_combination (norm := abel) h1
  have hTcyc := hTpair u v w; have hTcyc' := hTpair v w u; have hTcyc'' := hTpair w u v
  have hTsw1 := hT (br u v) w; have hTsw2 := hT (br v w) u; have hTsw3 := hT (br w u) v
  have hbr1 := hbr (br u v) w; have hbr2 := hbr (br v w) u; have hbr3 := hbr (br w u) v
  have hp1 := hpair u v w; have hp2 := hpair v w u; have hp3 := hpair w u v
  simp only [eCovDerivTorsion_def]
  change (eCurvatureTensor B P conn u v w + eCurvatureTensor B P conn v w u +
      eCurvatureTensor B P conn w u v) =
    (conn u (T v w) - T (conn u v) w - T v (conn u w) + T (T u v) w -
      conn (unprojDefect P conn u v) w - br (br u v) w) +
      (conn v (T w u) - T (conn v w) u - T w (conn v u) + T (T v w) u -
        conn (unprojDefect P conn v w) u - br (br v w) u) +
      (conn w (T u v) - T (conn w u) v - T u (conn w v) + T (T w u) v -
        conn (unprojDefect P conn w u) v - br (br w u) v)
  rw [hR u v w, hR v w u, hR w u v, hconnT u v w, hconnT v w u, hconnT w u v]
  linear_combination (norm := abel) hTcyc + hTcyc' + hTcyc'' + hTsw1 + hTsw2 + hTsw3 +
    hbr1 + hbr2 + hbr3 + hp1 + hp2 + hp3

/-- Reduction to the Lie-algebroid Bianchi identity when `B.locality = 0` and the associator of
`B.bracket` vanishes (`main.tex:683`). -/
theorem eFirstBianchi_reduces_zero_locality (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn)
    (hL : B.locality = 0) (h : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn)
    (hassoc : ∀ a b c, bracketAssoc B.bracket a b c = 0) (u v w : Cₛ^∞⟮I; F, V⟯) :
    eCurvatureTensor B P conn u v w + eCurvatureTensor B P conn v w u +
        eCurvatureTensor B P conn w u v =
      (eCovDerivTorsion B.toLocalAlmostLeibnizAlgebroid conn u v w +
          eTorsionOp B.toLocalAlmostLeibnizAlgebroid conn
            (eTorsionOp B.toLocalAlmostLeibnizAlgebroid conn u v) w) +
        (eCovDerivTorsion B.toLocalAlmostLeibnizAlgebroid conn v w u +
          eTorsionOp B.toLocalAlmostLeibnizAlgebroid conn
            (eTorsionOp B.toLocalAlmostLeibnizAlgebroid conn v w) u) +
        (eCovDerivTorsion B.toLocalAlmostLeibnizAlgebroid conn w u v +
          eTorsionOp B.toLocalAlmostLeibnizAlgebroid conn
            (eTorsionOp B.toLocalAlmostLeibnizAlgebroid conn w u) v) := by
  have hK (x y : Cₛ^∞⟮I; F, V⟯) : unprojDefect P conn x y = 0 := by
    rw [unprojDefect_eq_sub_map, hL, traceContractL_zero_L, map_zero, sub_zero]
  have hmod : modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn = B.bracket := by
    ext x y z; simp [modifiedBracket_apply, hL]
  have hanti (x y : Cₛ^∞⟮I; F, V⟯) : B.bracket x y = -B.bracket y x := by
    simpa [hmod] using (modifiedBracket_antisymm_iff _ _ _).2 h x y
  have hcyc := cyclic_bracket_eq_neg_bracketAssoc B.bracket hanti u v w
  rw [hassoc u v w, neg_zero] at hcyc
  have hmain := eFirstBianchi_unprojected B P conn h u v w
  simp only [hK, hmod, AnchoredBundle.EConn.map_zero_left, sub_zero] at hmain
  rw [hmain]; linear_combination (norm := abel) -hcyc

/-- **Repaired second unprojected algebraic Bianchi identity** (`pc7`, `ec34` bottom, fixing the
defect arguments from `(u, v)` to `(v, w)` and repairing all three defect signs). -/
theorem eSecondBianchi_unprojected (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn)
    (h : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn)
    (u v w w' : Cₛ^∞⟮I; F, V⟯) :
    eCovDerivCurvature B P conn u v w w' + eCovDerivCurvature B P conn v w u w' +
        eCovDerivCurvature B P conn w u v w' =
      (eCurvatureTensor B P conn u (eTorsionOp B.toLocalAlmostLeibnizAlgebroid conn v w) w' -
          conn u (conn (unprojDefect P conn v w) w') +
          conn (unprojDefect P conn v w) (conn u w') +
          conn (unprojDefect P conn
            (modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn v w) u) w' +
          conn (modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn
            (modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn u v) w) w') +
        (eCurvatureTensor B P conn v (eTorsionOp B.toLocalAlmostLeibnizAlgebroid conn w u) w' -
          conn v (conn (unprojDefect P conn w u) w') +
          conn (unprojDefect P conn w u) (conn v w') +
          conn (unprojDefect P conn
            (modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn w u) v) w' +
          conn (modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn
            (modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn v w) u) w') +
        (eCurvatureTensor B P conn w (eTorsionOp B.toLocalAlmostLeibnizAlgebroid conn u v) w' -
          conn w (conn (unprojDefect P conn u v) w') +
          conn (unprojDefect P conn u v) (conn w w') +
          conn (unprojDefect P conn
            (modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn u v) w) w' +
          conn (modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn
            (modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn w u) v) w') := by
  let B₀ := B.toLocalAlmostLeibnizAlgebroid
  let br := modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn
  let brHat := projModifiedBracket P conn
  let R := eCurvatureTensor B P conn
  let K := unprojDefect P conn
  have hskew (x y z : Cₛ^∞⟮I; F, V⟯) : R x y z = -R y x z := eCurvatureTensor_skew B P h x y z
  have hR (x y z : Cₛ^∞⟮I; F, V⟯) :
      R x y z = conn x (conn y z) - conn y (conn x z) - conn (brHat x y) z := by
    simp [R, eCurvatureTensor_apply, eCurvatureOp_apply, brHat]
  have hbrHat (x y : Cₛ^∞⟮I; F, V⟯) : brHat x y = br x y + K x y :=
    projModifiedBracket_eq_modifiedBracket_add_unprojDefect P conn x y
  have hpairR (x y z : Cₛ^∞⟮I; F, V⟯) : R (conn x y) z w' + R z (conn y x) w' =
      -R z (eTorsionOp B₀ conn x y) w' - R z (br x y) w' := by
    have hsub : conn x y - conn y x = eTorsionOp B₀ conn x y + br x y := by
      rw [eTorsionOp_apply]; abel
    have h1 := congrArg (fun s ↦ R z s w') hsub
    simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply] at h1
    rw [hskew (conn x y) z w']; linear_combination (norm := abel) -h1
  have hbrR (x y z : Cₛ^∞⟮I; F, V⟯) :
      conn (br y z) (conn x w') - conn x (conn (br y z) w') =
        -R x (br y z) w' + conn (br (br y z) x) w' + conn (K (br y z) x) w' := by
    have hr := hR (br y z) x w'
    rw [hskew (br y z) x w', hbrHat (br y z) x, AnchoredBundle.EConn.map_add_left] at hr
    linear_combination (norm := abel) -hr
  have hcycMid :
      (conn u (R v w w') - R v w (conn u w')) + (conn v (R w u w') - R w u (conn v w')) +
          (conn w (R u v w') - R u v (conn w w')) =
        (conn (brHat v w) (conn u w') - conn u (conn (brHat v w) w')) +
          (conn (brHat w u) (conn v w') - conn v (conn (brHat w u) w')) +
          (conn (brHat u v) (conn w w') - conn w (conn (brHat u v) w')) := by
    rw [hR v w w', hR w u w', hR u v w', hR v w (conn u w'), hR w u (conn v w'),
      hR u v (conn w w')]; simp only [AnchoredBundle.EConn.map_sub_right]; abel
  have hKsplit (x y z : Cₛ^∞⟮I; F, V⟯) :
      conn (brHat y z) (conn x w') - conn x (conn (brHat y z) w') =
        (conn (br y z) (conn x w') - conn x (conn (br y z) w')) +
          conn (K y z) (conn x w') - conn x (conn (K y z) w') := by
    rw [hbrHat y z, AnchoredBundle.EConn.map_add_left, AnchoredBundle.EConn.map_add_left,
      AnchoredBundle.EConn.map_add_right]; abel
  simp only [eCovDerivCurvature_def]
  have hp1 := hpairR u v w; have hp2 := hpairR v w u; have hp3 := hpairR w u v
  have hb1 := hbrR u v w; have hb2 := hbrR v w u; have hb3 := hbrR w u v
  have hk1 := hKsplit u v w; have hk2 := hKsplit v w u; have hk3 := hKsplit w u v
  linear_combination (norm := abel) hcycMid + hk1 + hk2 + hk3 - hp1 - hp2 - hp3 + hb1 + hb2 + hb3

/-- **Generalized Ricci identity** (`pc8`, `ec35`) for any linear `E`-connection `∇`. -/
theorem eRicciIdentity (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn)
    (u v w : Cₛ^∞⟮I; F, V⟯) :
    AnchoredBundle.eSecondCovDeriv conn u v w - AnchoredBundle.eSecondCovDeriv conn v u w =
      eCurvatureTensor B P conn u v w -
        conn (eTorsionOp B.toLocalAlmostLeibnizAlgebroid conn u v) w +
        conn (unprojDefect P conn u v) w := by
  simp only [AnchoredBundle.eSecondCovDeriv_apply, eCurvatureTensor_apply, eCurvatureOp_apply,
    eTorsionOp_apply, projModifiedBracket_eq_modifiedBracket_add_unprojDefect,
    AnchoredBundle.EConn.map_sub_left, AnchoredBundle.EConn.map_add_left]; abel

/-- **Ricci identity in the `E`-torsion-free case** (`ec36`). -/
theorem eRicciIdentity_torsionFree (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn)
    (hT : eTorsionOp B.toLocalAlmostLeibnizAlgebroid conn = 0) (u v w : Cₛ^∞⟮I; F, V⟯) :
    eCurvatureTensor B P conn u v w =
      AnchoredBundle.eSecondCovDeriv conn u v w - AnchoredBundle.eSecondCovDeriv conn v u w -
        conn (unprojDefect P conn u v) w := by
  have h := eRicciIdentity B P conn u v w
  rw [hT, LinearMap.zero_apply, LinearMap.zero_apply, AnchoredBundle.EConn.map_zero_left,
    sub_zero] at h
  linear_combination (norm := abel) -h

variable {ι : Type*}

/-- `E`-torsion `2`-form `T^a(\nabla)(u, v) := \langle e^a, T(\nabla)(u, v) \rangle` (`dc14`,
`ec37`). -/
def eTorsionTwoForm (B : LocalAlmostLeibnizAlgebroid A) (conn : A.LinearEConn)
    (α : ι → EOneForm I F V) (a : ι)
    (h : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn) : EForm I F V 2 :=
  mkEBilinAlt2
    (LinearMap.mk₂ C^∞⟮I, M; ℝ⟯ (fun u v ↦ α a (eTorsionOp B conn u v))
      (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
      (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul])
      (fun _ _ _ ↦ by simp only [map_add])
      (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul]))
    fun v ↦ by
      have hx := congrArg (α a) (eTorsionOp_skew B conn h v v)
      rw [map_neg] at hx
      ext x
      have hx' := congrArg (· x) hx
      simp only [LinearMap.mk₂_apply, ContMDiffMap.coe_neg, Pi.neg_apply, ContMDiffMap.coe_zero,
        Pi.zero_apply] at hx' ⊢
      linarith

@[simp]
theorem eTorsionTwoForm_apply (B : LocalAlmostLeibnizAlgebroid A) (conn : A.LinearEConn)
    (α : ι → EOneForm I F V) (a : ι)
    (h : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn)
    (w : Fin 2 → Cₛ^∞⟮I; F, V⟯) :
    eTorsionTwoForm B conn α a h w = α a (eTorsionOp B conn (w 0) (w 1)) := by
  rw [eTorsionTwoForm, mkEBilinAlt2_apply, LinearMap.mk₂_apply]

/-- `E`-curvature `2`-form `R^a{}_b(\nabla)(u, v) := \langle e^a, R(\nabla)(u, v) X_b \rangle`
(`dc14`, `ec37`). -/
def eCurvatureTwoForm (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn)
    (α : ι → EOneForm I F V) (X : ι → Cₛ^∞⟮I; F, V⟯) (a b : ι)
    (h : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn) : EForm I F V 2 :=
  mkEBilinAlt2
    (LinearMap.mk₂ C^∞⟮I, M; ℝ⟯ (fun u v ↦ α a (eCurvatureTensor B P conn u v (X b)))
      (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
      (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul])
      (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
      (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]))
    fun v ↦ by
      have hskew := congrArg (α a) (eCurvatureTensor_skew B P h v v (X b))
      rw [map_neg] at hskew
      ext x
      have hx := congrArg (· x) hskew
      simp only [LinearMap.mk₂_apply, ContMDiffMap.coe_neg, Pi.neg_apply, ContMDiffMap.coe_zero,
        Pi.zero_apply] at hx ⊢
      linarith

@[simp]
theorem eCurvatureTwoForm_apply (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn)
    (α : ι → EOneForm I F V) (X : ι → Cₛ^∞⟮I; F, V⟯) (a b : ι)
    (h : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn)
    (w : Fin 2 → Cₛ^∞⟮I; F, V⟯) :
    eCurvatureTwoForm B P conn α X a b h w = α a (eCurvatureOp P conn (w 0) (w 1) (X b)) := by
  rw [eCurvatureTwoForm, mkEBilinAlt2_apply, LinearMap.mk₂_apply, eCurvatureTensor_apply]

end UnprojectedBianchiAndForms

/-! ### 2. Lie derivative and Palais `E`-exterior derivative (`ec39`–`ec45`) -/

section PalaisCalculus

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V] {A : AnchoredBundle I F V}

private lemma sum_map_update_eq_zero (B : AlmostLieAlgebroid A) (u : Cₛ^∞⟮I; F, V⟯)
    {p : ℕ} (Ω : EForm I F V p) (v : Fin p → Cₛ^∞⟮I; F, V⟯) {a b : Fin p}
    (hv : v a = v b) (hab : a ≠ b) :
    ∑ i : Fin p, Ω (Function.update v i (B.bracket u (v i))) = 0 := by
  classical
  rw [Fintype.sum_eq_add a b hab]
  · have hswap : Function.update v b (B.bracket u (v b)) =
        Function.update v a (B.bracket u (v a)) ∘ Equiv.swap a b := by
      rw [Function.update_comp_equiv, Equiv.symm_swap, Equiv.swap_apply_left, ← hv]
      congr 1; ext j
      rcases eq_or_ne j a with rfl | hja
      · simp [hv]
      rcases eq_or_ne j b with rfl | hjb
      · simp [hv]
      · simp [Equiv.swap_apply_of_ne_of_ne hja hjb]
    rw [hswap, add_comm]; exact Ω.map_swap_add _ hab
  · rintro i ⟨hia, hib⟩
    exact Ω.map_eq_zero_of_eq _ (by simp [Function.update_of_ne hia.symm,
      Function.update_of_ne hib.symm, hv]) hab

/-- Lie derivative `L_u \Omega` of an `E`-`p`-form along `u : \Gamma(E)` for an
`AlmostLieAlgebroid A`. -/
def bracketLieDeriv (B : AlmostLieAlgebroid A) (u : Cₛ^∞⟮I; F, V⟯) {p : ℕ} :
    EForm I F V p →ₗ[ℝ] EForm I F V p where
  toFun Ω :=
    { toFun v := A.anchorDeriv u (Ω v) - ∑ i : Fin p, Ω (Function.update v i (B.bracket u (v i)))
      map_update_add' v k x y := by
        obtain rfl : ‹DecidableEq (Fin p)› = instDecidableEqFin p := Subsingleton.elim _ _
        rw [Ω.map_update_add, AnchoredBundle.anchorDeriv_add_right]
        have hterm (i : Fin p) : Ω (Function.update (Function.update v k (x + y)) i
              (B.bracket u (Function.update v k (x + y) i))) =
            Ω (Function.update (Function.update v k x) i
              (B.bracket u (Function.update v k x i))) +
            Ω (Function.update (Function.update v k y) i
              (B.bracket u (Function.update v k y i))) := by
          rcases eq_or_ne i k with rfl | hik
          · simp only [Function.update_self, Function.update_idem, map_add, Ω.map_update_add]
          · simp only [Function.update_of_ne hik, Function.update_comm hik.symm, Ω.map_update_add]
        simp_rw [hterm, Finset.sum_add_distrib]; abel
      map_update_smul' v k f x := by
        obtain rfl : ‹DecidableEq (Fin p)› = instDecidableEqFin p := Subsingleton.elim _ _
        rw [Ω.map_update_smul, smul_eq_mul, AnchoredBundle.anchorDeriv_mul_right]
        have hrest : ∀ i ∈ Finset.univ.erase k,
            Ω (Function.update (Function.update v k (f • x)) i
              (B.bracket u (Function.update v k (f • x) i))) =
              f * Ω (Function.update (Function.update v k x) i
                (B.bracket u (Function.update v k x i))) := fun i hi ↦ by
          have hik := Finset.ne_of_mem_erase hi
          simp only [Function.update_of_ne hik, Function.update_comm hik.symm,
            Ω.map_update_smul, smul_eq_mul]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
          ← Finset.add_sum_erase Finset.univ
            (fun i ↦ Ω (Function.update (Function.update v k x) i
              (B.bracket u (Function.update v k x i)))) (Finset.mem_univ k),
          Finset.sum_congr rfl hrest, ← Finset.mul_sum]
        simp only [Function.update_self, Function.update_idem, B.bracket_smul_right,
          Ω.map_update_add, Ω.map_update_smul, smul_eq_mul, RingHom.id_apply]; ring
      map_eq_zero_of_eq' v i j hv hij := by
        rw [Ω.map_eq_zero_of_eq v hv hij, AnchoredBundle.anchorDeriv_zero_right, zero_sub,
          sum_map_update_eq_zero B u Ω v hv hij, neg_zero] }
  map_add' _ _ := by
    ext v x
    simp only [AlternatingMap.coe_mk, MultilinearMap.coe_mk, add_apply, ContMDiffMap.coe_add,
      ContMDiffMap.coe_sub, ContMDiffMap.coe_sum, Pi.add_apply, Pi.sub_apply, Finset.sum_apply,
      AnchoredBundle.anchorDeriv_add_right, Finset.sum_add_distrib]; ring
  map_smul' _ _ := by
    ext v x
    simp only [AlternatingMap.coe_mk, MultilinearMap.coe_mk, smul_apply, ContMDiffMap.coe_sub,
      ContMDiffMap.coe_smul, Pi.sub_apply, Pi.smul_apply,
      AnchoredBundle.anchorDeriv_const_smul_right, RingHom.id_apply, ← Finset.smul_sum,
      smul_eq_mul]; ring

@[simp]
theorem bracketLieDeriv_apply (B : AlmostLieAlgebroid A) (u : Cₛ^∞⟮I; F, V⟯) {p : ℕ}
    (Ω : EForm I F V p) (v : Fin p → Cₛ^∞⟮I; F, V⟯) :
    bracketLieDeriv B u Ω v =
      A.anchorDeriv u (Ω v) - ∑ i : Fin p, Ω (Function.update v i (B.bracket u (v i))) := by
  rw [bracketLieDeriv]; rfl

theorem bracketLieDeriv_add_left (B : AlmostLieAlgebroid A) (u₁ u₂ : Cₛ^∞⟮I; F, V⟯)
    {p : ℕ} (Ω : EForm I F V p) :
    bracketLieDeriv B (u₁ + u₂) Ω = bracketLieDeriv B u₁ Ω + bracketLieDeriv B u₂ Ω := by
  ext v x
  simp only [bracketLieDeriv_apply, add_apply, ContMDiffMap.coe_add, ContMDiffMap.coe_sub,
    ContMDiffMap.coe_sum, Pi.add_apply, Pi.sub_apply, Finset.sum_apply,
    AnchoredBundle.anchorDeriv_add_left, map_add, LinearMap.add_apply, Ω.map_update_add,
    Finset.sum_add_distrib]; ring

theorem bracketLieDeriv_smul_fun_right (B : AlmostLieAlgebroid A) (u : Cₛ^∞⟮I; F, V⟯)
    (f : C^∞⟮I, M; ℝ⟯) {p : ℕ} (Ω : EForm I F V p) :
    bracketLieDeriv B u (f • Ω) = A.anchorDeriv u f • Ω + f • bracketLieDeriv B u Ω := by
  ext v x
  simp only [bracketLieDeriv_apply, smul_apply, smul_eq_mul, AnchoredBundle.anchorDeriv_mul_right,
    ← Finset.mul_sum, add_apply, ContMDiffMap.coe_add, ContMDiffMap.coe_sub,
    ContMDiffMap.coe_mul, ContMDiffMap.coe_sum, Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
    Finset.sum_apply]; ring

theorem eInterior_bracketLieDeriv (B : AlmostLieAlgebroid A) (u v : Cₛ^∞⟮I; F, V⟯)
    {p : ℕ} (Ω : EForm I F V (p + 1)) :
    eInterior v (bracketLieDeriv B u Ω) =
      bracketLieDeriv B u (eInterior v Ω) - eInterior (B.bracket u v) Ω := by
  ext w x
  simp only [eInterior_apply, bracketLieDeriv_apply, sub_apply, ContMDiffMap.coe_sub,
    ContMDiffMap.coe_add, Pi.sub_apply, Pi.add_apply, Fin.sum_univ_succ, Matrix.vecCons,
    ← Fin.cons_update, Fin.update_cons_zero, Fin.cons_zero, Fin.cons_succ]; ring

omit [IsManifold I ∞ M] in
private lemma eWedge_one_left_apply {k : ℕ} (α : EOneForm I F V) (η : EForm I F V k)
    (v : Fin (k + 1) → Cₛ^∞⟮I; F, V⟯) :
    (eWedge (eFormOneEquiv.symm α) η).domDomCongr (finCongr (Nat.add_comm 1 k)) v =
      ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) • (α (v i) * η (i.removeNth v)) := by
  induction k with
  | zero =>
    rw [Fin.sum_univ_one]
    simp only [AlternatingMap.domDomCongr_apply, eWedge_apply_zero_right, Fin.val_zero, pow_zero,
      one_smul, Subsingleton.elim (Fin.removeNth 0 v) 0,
      show v ∘ finCongr (Nat.add_comm 1 0) = ![v 0] by ext i; fin_cases i; rfl,
      eFormOneEquiv_symm_apply, Matrix.cons_val_zero]
  | succ m ih =>
    obtain ⟨u, w, rfl⟩ : ∃ u w, v = Matrix.vecCons u w :=
      ⟨v 0, Fin.tail v, (Fin.cons_self_tail v).symm⟩
    have hc := congrArg (fun f : EForm I F V (m + 1) ↦ f w)
      (AlternatingMap.curryLeft_domDomCongr_finCongr (Nat.add_comm 1 (m + 1))
        (eWedge (eFormOneEquiv.symm α) η) u)
    rw [AlternatingMap.curryLeft_apply_apply, eWedge_def, AlternatingMap.curryLeft_wedge,
      AlternatingMap.domDomCongr_add, AlternatingMap.domDomCongr_smul,
      AlternatingMap.domDomCongr_apply, add_apply, smul_apply,
      AlternatingMap.domDomCongr_apply] at hc
    have h0 :
        (AlternatingMap.wedge ((eFormOneEquiv.symm α).curryLeft u) η)
          ((w ∘ finCongr (Nat.add_comm 1 m)) ∘ finCongr (show 0 + (m + 1) = 1 + m by omega)) =
          α u * η w := by
      rw [← eWedge_def, eWedge_apply_zero_left]
      simp only [AlternatingMap.curryLeft_apply_apply, eFormOneEquiv_symm_apply]
      congr 1; exact congrArg η (funext fun j ↦ by simp)
    have htail := ih (eInterior u η) w
    rw [AlternatingMap.domDomCongr_apply, eWedge_def] at htail
    rw [AlternatingMap.domDomCongr_apply, eWedge_def, hc, AlternatingMap.domDomCongr_apply, h0,
      AlternatingMap.domDomCongr_apply, ← eInterior_eq_curryLeft, htail]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul, Matrix.vecCons, Fin.cons_zero, Fin.removeNth_zero,
      Fin.tail_cons, Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib,
      Fin.cons_succ, Fin.removeNth_succ_cons, eInterior_apply]; abel

theorem bracketLieDeriv_smul_left (B : AlmostLieAlgebroid A) (f : C^∞⟮I, M; ℝ⟯)
    (u : Cₛ^∞⟮I; F, V⟯) {p : ℕ} (Ω : EForm I F V (p + 1)) :
    bracketLieDeriv B (f • u) Ω = f • bracketLieDeriv B u Ω +
      (eWedge (eFormOneEquiv.symm (A.anchorCoboundary f)) (eInterior u Ω)).domDomCongr
        (finCongr (Nat.add_comm 1 p)) := by
  ext v x
  rw [add_apply, smul_apply, eWedge_one_left_apply,
    bracketLieDeriv_apply, bracketLieDeriv_apply, AnchoredBundle.anchorDeriv_smul_left]
  have hterm (i : Fin (p + 1)) :
      Ω (Function.update v i (B.bracket (f • u) (v i))) =
        f * Ω (Function.update v i (B.bracket u (v i))) -
          (-1 : ℤ) ^ (i : ℕ) • (A.anchorDeriv (v i) f * (eInterior u Ω) (i.removeNth v)) := by
    rw [← B.toAlmostDullAlgebroid_bracket, B.toAlmostDullAlgebroid.bracket_smul_left,
      B.toAlmostDullAlgebroid_bracket, neg_smul, add_comm (-(A.anchorDeriv (v i) f • u)),
      ← sub_eq_add_neg, Ω.map_update_sub, Ω.map_update_smul, Ω.map_update_smul, smul_eq_mul,
      smul_eq_mul, ← Fin.insertNth_removeNth, ← Fin.insertNth_removeNth, Ω.map_insertNth,
      Ω.map_insertNth, eInterior_apply]
    simp only [zsmul_eq_mul]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
    AnchoredBundle.anchorCoboundary_apply]
  simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_sub, ContMDiffMap.coe_mul,
    ContMDiffMap.coe_sum, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Finset.sum_apply,
    zsmul_eq_mul, smul_eq_mul]; ring

private lemma bracketLieDeriv_domDomCongr (B : AlmostLieAlgebroid A) (u : Cₛ^∞⟮I; F, V⟯)
    {a b : ℕ} (h : a = b) (η : EForm I F V a) :
    bracketLieDeriv B u (η.domDomCongr (finCongr h)) =
      (bracketLieDeriv B u η).domDomCongr (finCongr h) := by
  subst h; rfl

theorem bracketLieDeriv_eWedge (B : AlmostLieAlgebroid A) (u : Cₛ^∞⟮I; F, V⟯) :
    ∀ {n k l : ℕ}, k + l = n → ∀ (Ω₁ : EForm I F V k) (Ω₂ : EForm I F V l),
      bracketLieDeriv B u (eWedge Ω₁ Ω₂) =
        eWedge (bracketLieDeriv B u Ω₁) Ω₂ + eWedge Ω₁ (bracketLieDeriv B u Ω₂) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro k l hkl Ω₁ Ω₂
    cases k with
    | zero =>
      ext v x
      let e := finCongr (Nat.zero_add l)
      have hsum : ∑ i : Fin (0 + l), Ω₁ 0 * Ω₂ (Function.update v i (B.bracket u (v i)) ∘
            Fin.natAdd 0) =
          Ω₁ 0 * ∑ i : Fin l, Ω₂ (Function.update (v ∘ Fin.natAdd 0) i
            (B.bracket u ((v ∘ Fin.natAdd 0) i))) := by
        rw [← Finset.mul_sum]; congr 1
        refine Fintype.sum_equiv e _ _ fun i ↦ congrArg Ω₂ (funext fun j ↦ ?_)
        rcases eq_or_ne i (e.symm j) with rfl | hij
        · simp [e]
        · have hj1 : e i ≠ j := fun h ↦ hij ((Equiv.symm_apply_eq e).2 h.symm).symm
          have hj2 : Fin.natAdd 0 j ≠ i := fun h ↦ hij (Fin.ext (by simp [e, ← h]))
          dsimp only [Function.comp_apply]
          rw [Function.update_of_ne hj2, Function.update_of_ne hj1.symm]; rfl
      simp only [bracketLieDeriv_apply, eWedge_apply_zero_left,
        AnchoredBundle.anchorDeriv_mul_right, hsum, add_apply, Finset.univ_eq_empty,
        Finset.sum_empty, sub_zero, ContMDiffMap.coe_add, ContMDiffMap.coe_sub,
        ContMDiffMap.coe_mul, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; ring
    | succ k =>
      cases l with
      | zero =>
        ext v x
        simp only [bracketLieDeriv_apply, eWedge_apply_zero_right,
          AnchoredBundle.anchorDeriv_mul_right, add_apply, Finset.univ_eq_empty,
          Finset.sum_empty, sub_zero, ← Finset.sum_mul, ContMDiffMap.coe_add,
          ContMDiffMap.coe_sub, ContMDiffMap.coe_mul, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
        ring
      | succ l =>
        apply AlternatingMap.curryLeft_injective; refine LinearMap.ext fun v ↦ ?_
        have ih1 := congrArg (AlternatingMap.domDomCongr
            (finCongr (show k + (l + 1) = k + 1 + l by omega)))
          (ih (k + (l + 1)) (by omega) (k := k) (l := l + 1) rfl (eInterior v Ω₁) Ω₂)
        have ih2 := ih ((k + 1) + l) (by omega) (k := k + 1) (l := l) rfl Ω₁ (eInterior v Ω₂)
        rw [← eInterior_eq_curryLeft, ← eInterior_eq_curryLeft]
        simp_rw [map_add, eInterior_bracketLieDeriv, eInterior_eWedge,
          eInterior_bracketLieDeriv, map_add, LinearMap.map_smul_of_tower]
        simp_rw [eWedge_def, AlternatingMap.wedge_sub_left, AlternatingMap.wedge_sub_right,
          ← eWedge_def]
        rw [bracketLieDeriv_domDomCongr, ih2, domDomCongr_sub, smul_add, smul_sub]
        rw [AlternatingMap.domDomCongr_add] at ih1
        rw [ih1]; abel

omit [IsManifold I ∞ M] in
private lemma eInterior_eWedge_one_left (α : EOneForm I F V) {p : ℕ}
    (η : EForm I F V (p + 1)) (u : Cₛ^∞⟮I; F, V⟯) :
    ((eWedge (eFormOneEquiv.symm α) η).domDomCongr
        (finCongr (Nat.add_comm 1 (p + 1)))).curryLeft u =
      α u • η - (eWedge (eFormOneEquiv.symm α) (eInterior u η)).domDomCongr
        (finCongr (Nat.add_comm 1 p)) := by
  ext w x
  rw [AlternatingMap.curryLeft_apply_apply, eWedge_one_left_apply, sub_apply, smul_apply,
    eWedge_one_left_apply, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul, Matrix.vecCons, Fin.cons_zero, Fin.removeNth_zero,
    Fin.tail_cons, Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib,
    Fin.cons_succ, Fin.removeNth_succ_cons, eInterior_apply, zsmul_eq_mul, smul_eq_mul,
    ContMDiffMap.coe_sub, ContMDiffMap.coe_add, ContMDiffMap.coe_neg, ContMDiffMap.coe_mul,
    Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.mul_apply]; ring

private structure BracketExtDerivLevel (B : AlmostLieAlgebroid A) (p : ℕ) where
  d : EForm I F V p →ₗ[ℝ] EForm I F V (p + 1)
  leibniz : ∀ (f : C^∞⟮I, M; ℝ⟯) (η : EForm I F V p),
    d (f • η) = (eWedge (eFormOneEquiv.symm (A.anchorCoboundary f)) η).domDomCongr
      (finCongr (Nat.add_comm 1 p)) + f • d η
  cartan_self : ∀ (u : Cₛ^∞⟮I; F, V⟯) (η : EForm I F V (p + 1)),
    eInterior u (d (eInterior u η)) = bracketLieDeriv B u (eInterior u η)

private def bracketExtDerivZero (B : AlmostLieAlgebroid A) : BracketExtDerivLevel B 0 where
  d :=
    { toFun Ω := eFormOneEquiv.symm (A.anchorCoboundary (eFormZeroEquiv Ω))
      map_add' _ _ := by ext v; simp
      map_smul' _ _ := by ext v; simp }
  leibniz f η := by
    ext v x
    have hcast : v ∘ finCongr (Nat.add_comm 1 0) = ![v 0] := by ext i; fin_cases i; rfl
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [add_apply, smul_apply, AlternatingMap.domDomCongr_apply, eWedge_apply_zero_right, hcast,
      eFormOneEquiv_symm_apply, eFormOneEquiv_symm_apply, eFormOneEquiv_symm_apply]
    simp only [Matrix.cons_val_zero, AnchoredBundle.anchorCoboundary_apply, eFormZeroEquiv_apply,
      smul_apply, smul_eq_mul, AnchoredBundle.anchorDeriv_mul_right, ContMDiffMap.coe_add,
      ContMDiffMap.coe_mul, Pi.add_apply, Pi.mul_apply]; ring
  cartan_self u η := by
    ext v; simp [eInterior_apply, bracketLieDeriv_apply, eFormZeroEquiv_apply,
      Subsingleton.elim (0 : Fin 0 → _) v]

private def bracketExtDerivStep (B : AlmostLieAlgebroid A) {p : ℕ}
    (prev : BracketExtDerivLevel B p) (Ω : EForm I F V (p + 1)) :
    Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] EForm I F V (p + 1) where
  toFun u := bracketLieDeriv B u Ω - prev.d (eInterior u Ω)
  map_add' u₁ u₂ := by
    simp only [bracketLieDeriv_add_left, map_add, LinearMap.add_apply]; abel
  map_smul' f u := by
    ext v x
    simp only [bracketLieDeriv_smul_left, LinearMap.smul_apply, map_smul,
      prev.leibniz f (eInterior u Ω), RingHom.id_apply, add_apply, sub_apply, smul_apply,
      ContMDiffMap.coe_add, ContMDiffMap.coe_sub, ContMDiffMap.coe_mul, Pi.add_apply,
      Pi.sub_apply, Pi.mul_apply, smul_eq_mul]; ring

private lemma bracketExtDerivStep_self (B : AlmostLieAlgebroid A) {p : ℕ}
    (prev : BracketExtDerivLevel B p) (Ω : EForm I F V (p + 1)) (u : Cₛ^∞⟮I; F, V⟯) :
    (bracketExtDerivStep B prev Ω u).curryLeft u = 0 := by
  rw [← eInterior_eq_curryLeft]
  change eInterior u (bracketLieDeriv B u Ω - prev.d (eInterior u Ω)) = 0
  rw [map_sub, eInterior_bracketLieDeriv, B.bracket_self u, map_zero, LinearMap.zero_apply,
    sub_zero, prev.cartan_self u Ω, sub_self]

private def bracketExtDerivSuccMap (B : AlmostLieAlgebroid A) {p : ℕ}
    (prev : BracketExtDerivLevel B p) : EForm I F V (p + 1) →ₗ[ℝ] EForm I F V (p + 2) where
  toFun Ω := AlternatingMap.uncurryLeft (bracketExtDerivStep B prev Ω)
    (bracketExtDerivStep_self B prev Ω)
  map_add' _ _ := by
    apply AlternatingMap.curryLeft_injective; refine LinearMap.ext fun u ↦ ?_
    rw [AlternatingMap.curryLeft_uncurryLeft, AlternatingMap.curryLeft_add,
      AlternatingMap.curryLeft_uncurryLeft, AlternatingMap.curryLeft_uncurryLeft]
    simp only [bracketExtDerivStep, LinearMap.coe_mk, AddHom.coe_mk, map_add,
      LinearMap.add_apply]; abel
  map_smul' c Ω := by
    ext v x
    have he : eInterior (v 0) (c • Ω) = c • eInterior (v 0) Ω := by
      ext w x'; simp [eInterior_apply, smul_apply]
    simp only [AlternatingMap.uncurryLeft_apply, smul_apply, bracketExtDerivStep,
      LinearMap.coe_mk, AddHom.coe_mk, map_smul, he, sub_apply, RingHom.id_apply,
      ContMDiffMap.coe_sub, ContMDiffMap.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

private lemma curryLeft_bracketExtDerivSuccMap (B : AlmostLieAlgebroid A) {p : ℕ}
    (prev : BracketExtDerivLevel B p) (Ω : EForm I F V (p + 1)) (u : Cₛ^∞⟮I; F, V⟯) :
    (bracketExtDerivSuccMap B prev Ω).curryLeft u =
      bracketLieDeriv B u Ω - prev.d (eInterior u Ω) := by
  change (AlternatingMap.uncurryLeft (bracketExtDerivStep B prev Ω)
    (bracketExtDerivStep_self B prev Ω)).curryLeft u = _
  rw [AlternatingMap.curryLeft_uncurryLeft]; rfl

private def bracketExtDerivSucc (B : AlmostLieAlgebroid A) {p : ℕ}
    (prev : BracketExtDerivLevel B p) : BracketExtDerivLevel B (p + 1) where
  d := bracketExtDerivSuccMap B prev
  leibniz f η := by
    apply AlternatingMap.curryLeft_injective; refine LinearMap.ext fun u ↦ ?_
    rw [curryLeft_bracketExtDerivSuccMap, AlternatingMap.curryLeft_add, LinearMap.add_apply,
      AlternatingMap.curryLeft_smul, LinearMap.smul_apply, curryLeft_bracketExtDerivSuccMap,
      eInterior_eWedge_one_left]
    simp only [bracketLieDeriv_smul_fun_right, map_smul, prev.leibniz f (eInterior u η),
      AnchoredBundle.anchorCoboundary_apply, smul_sub]; abel
  cartan_self u η := by
    rw [eInterior_eq_curryLeft, curryLeft_bracketExtDerivSuccMap, eInterior_self, map_zero,
      sub_zero]

private def bracketExtDerivAux (B : AlmostLieAlgebroid A) : (p : ℕ) → BracketExtDerivLevel B p
  | 0 => bracketExtDerivZero B
  | p + 1 => bracketExtDerivSucc B (bracketExtDerivAux B p)

/-- Generic Palais `E`-exterior derivative `d_B : \Omega^p(E) \to \Omega^{p+1}(E)` on an
`AlmostLieAlgebroid A` (`ec39`–`ec40`). -/
def bracketExtDeriv (B : AlmostLieAlgebroid A) {p : ℕ} :
    EForm I F V p →ₗ[ℝ] EForm I F V (p + 1) :=
  (bracketExtDerivAux B p).d

/-- Action of `bracketExtDeriv` on `0`-forms (`ec44`): `d_B f = Df`. -/
theorem bracketExtDeriv_zero (B : AlmostLieAlgebroid A) (Ω : EForm I F V 0) :
    bracketExtDeriv B Ω = eFormOneEquiv.symm (A.anchorCoboundary (eFormZeroEquiv Ω)) := by
  rw [bracketExtDeriv, bracketExtDerivAux, bracketExtDerivZero]; rfl

theorem bracketExtDeriv_zero_apply (B : AlmostLieAlgebroid A) (Ω : EForm I F V 0)
    (u : Cₛ^∞⟮I; F, V⟯) :
    bracketExtDeriv B Ω ![u] = A.anchorDeriv u (eFormZeroEquiv Ω) := by
  rw [bracketExtDeriv_zero, eFormOneEquiv_symm_apply, Matrix.cons_val_zero,
    AnchoredBundle.anchorCoboundary_apply]

theorem bracketExtDeriv_smul_fun (B : AlmostLieAlgebroid A) (f : C^∞⟮I, M; ℝ⟯) {p : ℕ}
    (Ω : EForm I F V p) :
    bracketExtDeriv B (f • Ω) = (eWedge (eFormOneEquiv.symm (A.anchorCoboundary f)) Ω).domDomCongr
      (finCongr (Nat.add_comm 1 p)) + f • bracketExtDeriv B Ω :=
  (bracketExtDerivAux B p).leibniz f Ω

theorem eInterior_bracketExtDeriv_zero (B : AlmostLieAlgebroid A) (u : Cₛ^∞⟮I; F, V⟯)
    (Ω : EForm I F V 0) :
    eInterior u (bracketExtDeriv B Ω) = bracketLieDeriv B u Ω := by
  ext v; simp [eInterior_apply, bracketExtDeriv_zero, bracketLieDeriv_apply, eFormZeroEquiv_apply,
    Subsingleton.elim (0 : Fin 0 → _) v]

theorem eInterior_bracketExtDeriv_succ (B : AlmostLieAlgebroid A) (u : Cₛ^∞⟮I; F, V⟯)
    {p : ℕ} (Ω : EForm I F V (p + 1)) :
    eInterior u (bracketExtDeriv B Ω) =
      bracketLieDeriv B u Ω - bracketExtDeriv B (eInterior u Ω) := by
  rw [eInterior_eq_curryLeft, bracketExtDeriv, bracketExtDerivAux, bracketExtDerivSucc,
    curryLeft_bracketExtDerivSuccMap]
  rfl

/-- Degree-`1` evaluation formula for `bracketExtDeriv` (`ec39`–`ec40` for `p = 1`). -/
theorem bracketExtDeriv_apply_one (B : AlmostLieAlgebroid A) (Ω : EForm I F V 1)
    (u v : Cₛ^∞⟮I; F, V⟯) :
    bracketExtDeriv B Ω ![u, v] =
      A.anchorDeriv u (Ω ![v]) - A.anchorDeriv v (Ω ![u]) - Ω ![B.bracket u v] := by
  have h1 : bracketExtDeriv B Ω ![u, v] = (eInterior u (bracketExtDeriv B Ω)) ![v] := by
    rw [eInterior_apply]
  rw [h1, eInterior_bracketExtDeriv_succ, sub_apply, bracketLieDeriv_apply, Fin.sum_univ_one]
  have hupd : Function.update ![v] 0 (B.bracket u (![v] 0)) = ![B.bracket u v] := by
    ext i; fin_cases i; rfl
  have h0 : bracketExtDeriv B (eInterior u Ω) ![v] = A.anchorDeriv v (Ω ![u]) := by
    rw [bracketExtDeriv_zero_apply, eFormZeroEquiv_apply, eInterior_apply]
    exact congrArg (A.anchorDeriv v ∘ Ω) (funext fun i ↦ by fin_cases i; rfl)
  rw [hupd, h0]; abel

omit [IsManifold I ∞ M] in
private lemma eForm_two_swap (Ω : EForm I F V 2) (a b : Cₛ^∞⟮I; F, V⟯) :
    Ω ![a, b] = -Ω ![b, a] := by
  have hs := Ω.map_swap ![b, a] (by decide : (0 : Fin 2) ≠ 1)
  have heq : ![b, a] ∘ Equiv.swap (0 : Fin 2) 1 = ![a, b] := by ext i; fin_cases i <;> rfl
  simpa [heq, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)] using hs

/-- Degree-`2` evaluation formula for `bracketExtDeriv` (`ec39`–`ec40` for `p = 2`). -/
theorem bracketExtDeriv_apply_two (B : AlmostLieAlgebroid A) (Ω : EForm I F V 2)
    (u v w : Cₛ^∞⟮I; F, V⟯) :
    bracketExtDeriv B Ω ![u, v, w] =
      A.anchorDeriv u (Ω ![v, w]) - A.anchorDeriv v (Ω ![u, w]) +
        A.anchorDeriv w (Ω ![u, v]) -
        Ω ![B.bracket u v, w] + Ω ![B.bracket u w, v] - Ω ![B.bracket v w, u] := by
  have h1 : bracketExtDeriv B Ω ![u, v, w] = (eInterior u (bracketExtDeriv B Ω)) ![v, w] := by
    rw [eInterior_apply]
  rw [h1, eInterior_bracketExtDeriv_succ, sub_apply, bracketLieDeriv_apply, Fin.sum_univ_two,
    bracketExtDeriv_apply_one]
  have hu0 : Function.update ![v, w] 0 (B.bracket u (![v, w] 0)) = ![B.bracket u v, w] := by
    ext i; fin_cases i <;> rfl
  have hu1 : Function.update ![v, w] 1 (B.bracket u (![v, w] 1)) = ![v, B.bracket u w] := by
    ext i; fin_cases i <;> rfl
  rw [hu0, hu1, eForm_two_swap Ω v (B.bracket u w), eInterior_apply, eInterior_apply,
    eInterior_apply]
  change A.anchorDeriv u (Ω ![v, w]) - (Ω ![B.bracket u v, w] + -Ω ![B.bracket u w, v]) -
    (A.anchorDeriv v (Ω ![u, w]) - A.anchorDeriv w (Ω ![u, v]) - Ω ![u, B.bracket v w]) = _
  rw [eForm_two_swap Ω u (B.bracket v w)]; abel

private lemma sum_deriv_vecCons {p : ℕ} (Ω : EForm I F V (p + 1)) (x : Cₛ^∞⟮I; F, V⟯)
    (w : Fin (p + 1) → Cₛ^∞⟮I; F, V⟯) :
    ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) •
        A.anchorDeriv (Matrix.vecCons x w i) (Ω (i.removeNth (Matrix.vecCons x w))) =
      A.anchorDeriv x (Ω w) - ∑ i : Fin (p + 1), (-1 : ℤ) ^ (i : ℕ) •
        A.anchorDeriv (w i) ((eInterior x Ω) (i.removeNth w)) := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul, Matrix.vecCons, Fin.cons_zero, Fin.removeNth_zero,
    Fin.tail_cons, Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib,
    Fin.cons_succ, Fin.removeNth_succ_cons, eInterior_apply, sub_eq_add_neg]

omit [IsManifold I ∞ M] in
private lemma sum_pair_vecCons_op
    (op : Cₛ^∞⟮I; F, V⟯ → Cₛ^∞⟮I; F, V⟯ → Cₛ^∞⟮I; F, V⟯)
    {p : ℕ} (Ω : EForm I F V (p + 2)) (x : Cₛ^∞⟮I; F, V⟯)
    (w : Fin (p + 2) → Cₛ^∞⟮I; F, V⟯) :
    ∑ i : Fin (p + 2), ∑ j ≥ i, (-1 : ℤ) ^ (i + j + 1 : ℕ) •
        Ω (Matrix.vecCons (op (Matrix.vecCons x w i.castSucc) (Matrix.vecCons x w j.succ))
          (j.removeNth (i.castSucc.removeNth (Matrix.vecCons x w)))) =
      -∑ k, Ω (Function.update w k (op x (w k))) -
        ∑ i : Fin (p + 1), ∑ j ≥ i, (-1 : ℤ) ^ (i + j + 1 : ℕ) •
          (eInterior x Ω) (Matrix.vecCons (op (w i.castSucc) (w j.succ))
            (j.removeNth (i.castSucc.removeNth w))) := by
  have hzero :
      ∑ j ≥ (0 : Fin (p + 2)), (-1 : ℤ) ^ ((0 : Fin (p + 2)) + j + 1 : ℕ) •
          Ω (Matrix.vecCons (op (Matrix.vecCons x w (0 : Fin (p + 2)).castSucc)
            (Matrix.vecCons x w j.succ))
            (j.removeNth ((0 : Fin (p + 2)).castSucc.removeNth (Matrix.vecCons x w)))) =
        -∑ k, Ω (Function.update w k (op x (w k))) := by
    simp only [← Fin.insertNth_removeNth, Ω.map_insertNth]
    simp [Matrix.vecCons, pow_succ, Finset.sum_neg_distrib]
  have hsign (a b : ℕ) : (-1 : ℤ) ^ (a + 1 + (b + 1) + 1) = (-1) ^ (a + b + 1) := by ring
  conv_lhs => rw [Fin.sum_univ_succ, hzero]
  rw [sub_eq_add_neg]; congr 1; rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_Ici_succ, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hΩ (a : Cₛ^∞⟮I; F, V⟯) (r : Fin p → Cₛ^∞⟮I; F, V⟯) :
      Ω (Fin.cons a (Fin.cons x r)) = -(eInterior x Ω) (Fin.cons a r) := by
    have h := congrArg (fun f : EForm I F V p ↦ f r) (eInterior_swap x a Ω)
    simpa [eInterior_apply, Matrix.vecCons] using h
  simp only [← Fin.succ_castSucc, Matrix.vecCons, Fin.cons_succ, Fin.removeNth_succ_cons,
    Fin.val_succ, hsign, hΩ, smul_neg]

/-- **General Palais formula** (`ec39`–`ec40`):
`(d_B \Omega)(v_0, \dots, v_{p+1}) = \sum_i (-1)^i \rho(v_i)(\Omega(\dots, \hat{v}_i, \dots)) +`
`\sum_{i < j} (-1)^{i+j} \Omega([v_i, v_j]_B, \dots, \hat{v}_i, \dots, \hat{v}_j, \dots)`. -/
theorem bracketExtDeriv_palais (B : AlmostLieAlgebroid A) :
    ∀ {p : ℕ} (Ω : EForm I F V (p + 1)) (v : Fin (p + 2) → Cₛ^∞⟮I; F, V⟯),
      bracketExtDeriv B Ω v =
        ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • A.anchorDeriv (v i) (Ω (i.removeNth v)) +
          ∑ i : Fin (p + 1), ∑ j ≥ i, (-1 : ℤ) ^ (i + j + 1 : ℕ) •
            Ω (Matrix.vecCons (B.bracket (v i.castSucc) (v j.succ))
              (j.removeNth (i.castSucc.removeNth v))) := by
  intro p; induction p with
  | zero =>
    intro Ω v
    obtain ⟨u, a, rfl⟩ : ∃ u a, v = ![u, a] := ⟨v 0, v 1, by ext i; fin_cases i <;> rfl⟩
    have h1 : Fin.removeNth 1 ![u, a] = ![u] := by ext i; fin_cases i; rfl
    have h0 : Fin.removeNth 0 ![u, a] = ![a] := by ext i; fin_cases i; rfl
    have hici : Finset.Ici (0 : Fin 1) = Finset.univ := by decide
    rw [bracketExtDeriv_apply_one, Fin.sum_univ_two, Fin.sum_univ_one, hici, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul,
      Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1, zero_add,
      Fin.castSucc_zero, Fin.succ_zero_eq_one]; abel
  | succ p ih =>
    intro Ω v
    obtain ⟨x, w, rfl⟩ : ∃ x w, v = Matrix.vecCons x w :=
      ⟨v 0, Fin.tail v, (Fin.cons_self_tail v).symm⟩
    have h1 : bracketExtDeriv B Ω (Matrix.vecCons x w) = (eInterior x (bracketExtDeriv B Ω)) w := by
      rw [eInterior_apply]
    rw [h1, eInterior_bracketExtDeriv_succ, sub_apply, bracketLieDeriv_apply, ih,
      sum_deriv_vecCons, sum_pair_vecCons_op (fun a b ↦ B.bracket a b)]; abel

private lemma bracketExtDeriv_domDomCongr (B : AlmostLieAlgebroid A) {a b : ℕ} (h : a = b)
    (η : EForm I F V a) :
    bracketExtDeriv B (η.domDomCongr (finCongr h)) =
      (bracketExtDeriv B η).domDomCongr (finCongr (by omega)) := by subst h; rfl

/-- **Degree-`1` graded derivation rule** (`ec45`) for `bracketExtDeriv B`. -/
theorem bracketExtDeriv_wedge (B : AlmostLieAlgebroid A) :
    ∀ {n k l : ℕ}, k + l = n → ∀ (Ω₁ : EForm I F V k) (Ω₂ : EForm I F V l),
      bracketExtDeriv B (eWedge Ω₁ Ω₂) =
        (eWedge (bracketExtDeriv B Ω₁) Ω₂).domDomCongr (finCongr (by omega)) +
          (-1 : ℤ) ^ k • eWedge Ω₁ (bracketExtDeriv B Ω₂) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro k l hkl Ω₁ Ω₂
    cases k with
    | zero =>
      have h0 : eWedge Ω₁ Ω₂ =
          (eFormZeroEquiv Ω₁ • Ω₂).domDomCongr (finCongr (Nat.zero_add l).symm) := by
        apply AlternatingMap.ext; intro v
        rw [AlternatingMap.domDomCongr_apply, smul_apply,
          eWedge_apply_zero_left, eFormZeroEquiv_apply, smul_eq_mul]
        congr 1; exact congrArg Ω₂ (funext fun i ↦ by simp)
      rw [h0, bracketExtDeriv_domDomCongr, bracketExtDeriv_smul_fun, AlternatingMap.domDomCongr_add,
        AlternatingMap.domDomCongr_finCongr_trans, bracketExtDeriv_zero]
      apply AlternatingMap.ext; intro v
      simp only [pow_zero, one_smul, add_apply, AlternatingMap.domDomCongr_apply, smul_apply,
        eFormZeroEquiv_apply]
      rw [eWedge_apply_zero_left, smul_eq_mul]
      congr 1; congr 1
      exact congrArg (bracketExtDeriv B Ω₂) (funext fun i ↦ congrArg v (Fin.ext (by simp)))
    | succ k =>
      cases l with
      | zero =>
        have h0 : eWedge Ω₁ Ω₂ = eFormZeroEquiv Ω₂ • Ω₁ := by
          ext v; simp [eFormZeroEquiv_apply, mul_comm]
        have hcomm :
            (eWedge (eFormOneEquiv.symm (A.anchorCoboundary (eFormZeroEquiv Ω₂))) Ω₁).domDomCongr
              (finCongr (Nat.add_comm 1 (k + 1))) =
              (-1 : ℤ) ^ (k + 1) • eWedge Ω₁ (bracketExtDeriv B Ω₂) := by
          rw [bracketExtDeriv_zero]
          simpa using eWedge_comm Ω₁ (eFormOneEquiv.symm (A.anchorCoboundary (eFormZeroEquiv Ω₂)))
        rw [h0, bracketExtDeriv_smul_fun, hcomm]
        apply AlternatingMap.ext; intro v
        have hv : v ∘ finCongr (show k + 1 + 1 + 0 = k + 1 + 0 + 1 by omega) = v :=
          funext fun i ↦ congrArg v (Fin.ext rfl)
        simp only [add_apply, AlternatingMap.domDomCongr_apply, smul_apply,
          eWedge_apply_zero_right, eFormZeroEquiv_apply, hv, smul_eq_mul]
        rw [mul_comm (Ω₂ 0), add_comm]
      | succ l =>
        apply AlternatingMap.curryLeft_injective; refine LinearMap.ext fun u ↦ ?_
        have ih1 := congrArg (AlternatingMap.domDomCongr
            (finCongr (show k + (l + 1) + 1 = k + 1 + l + 1 by omega)))
          (ih (k + (l + 1)) (by omega) (k := k) (l := l + 1) rfl (eInterior u Ω₁) Ω₂)
        have ih2 := ih ((k + 1) + l) (by omega) (k := k + 1) (l := l) rfl Ω₁ (eInterior u Ω₂)
        have hr :
            ((eWedge (bracketExtDeriv B Ω₁) Ω₂).domDomCongr
                (finCongr (show k + 1 + 1 + (l + 1) = k + 1 + (l + 1) + 1 by omega)) +
              (-1 : ℤ) ^ (k + 1) • eWedge (k := k + 1) (l := l + 1 + 1) Ω₁
                (bracketExtDeriv B Ω₂)).curryLeft u =
              ((eWedge (eInterior u (bracketExtDeriv B Ω₁)) Ω₂).domDomCongr
                  (finCongr (show k + 1 + (l + 1) = k + 1 + l + 1 by omega)) +
                (-1 : ℤ) ^ (k + 2) •
                  (eWedge (bracketExtDeriv B Ω₁) (eInterior u Ω₂)).domDomCongr
                    (finCongr (show k + 1 + 1 + l = k + 1 + l + 1 by omega))) +
              ((-1 : ℤ) ^ (k + 1) •
                  (eWedge (eInterior u Ω₁) (bracketExtDeriv B Ω₂)).domDomCongr
                    (finCongr (show k + (l + 1 + 1) = k + 1 + l + 1 by omega)) +
                (-1 : ℤ) ^ ((k + 1) + (k + 1)) •
                  eWedge Ω₁ (eInterior u (bracketExtDeriv B Ω₂))) := by
          rw [AlternatingMap.curryLeft_add, LinearMap.add_apply,
            AlternatingMap.curryLeft_domDomCongr_finCongr, curryLeft_zsmul_apply,
            eWedge_def, AlternatingMap.curryLeft_wedge, eWedge_def, AlternatingMap.curryLeft_wedge,
            AlternatingMap.domDomCongr_add, AlternatingMap.domDomCongr_smul,
            AlternatingMap.domDomCongr_finCongr_trans, smul_add, smul_smul, ← pow_add]
          simp only [← eWedge_def, ← eInterior_eq_curryLeft]
        rw [← eInterior_eq_curryLeft]
        change eInterior u (bracketExtDeriv B (eWedge (k := k + 1) (l := l + 1) Ω₁ Ω₂)) = _
        rw [eInterior_bracketExtDeriv_succ, bracketLieDeriv_eWedge B u rfl Ω₁ Ω₂,
          eInterior_eWedge, map_add, bracketExtDeriv_domDomCongr, LinearMap.map_smul_of_tower,
          ih2, hr, eInterior_bracketExtDeriv_succ, eInterior_bracketExtDeriv_succ]
        rw [AlternatingMap.domDomCongr_add, AlternatingMap.domDomCongr_finCongr_trans,
          AlternatingMap.domDomCongr_smul] at ih1
        rw [ih1]
        have hp1 : (-1 : ℤ) ^ (k + 1 + (k + 1)) = 1 := by
          rw [show k + 1 + (k + 1) = 2 * (k + 1) by omega, pow_mul]; simp
        have hp2 : (-1 : ℤ) ^ (k + 2) = -(-1 : ℤ) ^ (k + 1) := by rw [pow_succ]; ring
        have hkpow : (-1 : ℤ) ^ (k + 1) = -(-1 : ℤ) ^ k := by rw [pow_succ]; ring
        simp only [eWedge_def, AlternatingMap.wedge_sub_left, AlternatingMap.wedge_sub_right]
        simp only [← eWedge_def, domDomCongr_sub, domDomCongr_finCongr_self, smul_add, smul_sub]
        simp only [smul_smul, ← pow_add, hp1, one_smul]
        simp only [hp2, hkpow, neg_smul]
        abel

/-- Pointwise dependence of an `E`-`p`-form on section fiber values at `x`. -/
theorem eForm_eq_of_section_eq [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F]
    [ContMDiffVectorBundle ∞ F V I] :
    ∀ {p : ℕ} (Ω : EForm I F V p) {x : M} {v v' : Fin p → Cₛ^∞⟮I; F, V⟯},
      (∀ i, v i x = v' i x) → Ω v x = Ω v' x
  | 0, Ω, x, v, v', _ => by rw [Subsingleton.elim v v']
  | p + 1, Ω, x, v, v', hv => by
    let α : EOneForm I F V :=
      { toFun s := Ω (Matrix.vecCons s (Fin.tail v))
        map_add' s₁ s₂ := by
          have ha : Matrix.vecCons (s₁ + s₂) (Fin.tail v) =
              Function.update (Matrix.vecCons s₁ (Fin.tail v)) 0 (s₁ + s₂) := by
            ext i; cases i using Fin.cases <;> rfl
          have h1 : Function.update (Matrix.vecCons s₁ (Fin.tail v)) 0 s₁ =
              Matrix.vecCons s₁ (Fin.tail v) := by ext i; cases i using Fin.cases <;> rfl
          have h2 : Function.update (Matrix.vecCons s₁ (Fin.tail v)) 0 s₂ =
              Matrix.vecCons s₂ (Fin.tail v) := by ext i; cases i using Fin.cases <;> rfl
          rw [ha, Ω.map_update_add, h1, h2]
        map_smul' f s := by
          have ha : Matrix.vecCons (f • s) (Fin.tail v) =
              Function.update (Matrix.vecCons s (Fin.tail v)) 0 (f • s) := by
            ext i; cases i using Fin.cases <;> rfl
          have h1 : Function.update (Matrix.vecCons s (Fin.tail v)) 0 s =
              Matrix.vecCons s (Fin.tail v) := by ext i; cases i using Fin.cases <;> rfl
          rw [ha, Ω.map_update_smul, h1, RingHom.id_apply] }
    have h1 : Ω (Matrix.vecCons (v 0) (Fin.tail v)) x = Ω (Matrix.vecCons (v' 0) (Fin.tail v)) x :=
      eOneForm_eq_of_section_eq α (hv 0)
    have h2 : (eInterior (v' 0) Ω) (Fin.tail v) x = (eInterior (v' 0) Ω) (Fin.tail v') x :=
      eForm_eq_of_section_eq (eInterior (v' 0) Ω) fun i ↦ hv i.succ
    rw [eInterior_apply, eInterior_apply] at h2
    rw [← Fin.cons_self_tail v, ← Fin.cons_self_tail v']
    exact h1.trans h2

/-- Germ locality of `bracketExtDeriv` in the form argument at `x₀`. -/
theorem bracketExtDeriv_eq_of_eventuallyEq_form [FiniteDimensional ℝ E] [T2Space M]
    (B : AlmostLieAlgebroid A) {p : ℕ} {Ω Ω' : EForm I F V p} {x₀ : M}
    (hΩ : ∀ᶠ y in 𝓝 x₀, ∀ w : Fin p → Cₛ^∞⟮I; F, V⟯, Ω w y = Ω' w y)
    (v : Fin (p + 1) → Cₛ^∞⟮I; F, V⟯) :
    bracketExtDeriv B Ω v x₀ = bracketExtDeriv B Ω' v x₀ := by
  cases p with
  | zero =>
    have hv : v = ![v 0] := by ext i; fin_cases i; rfl
    have hf : (eFormZeroEquiv Ω : M → ℝ) =ᶠ[𝓝 x₀] eFormZeroEquiv Ω' := by
      filter_upwards [hΩ] with y hy; simpa [eFormZeroEquiv_apply] using hy 0
    rw [hv, bracketExtDeriv_zero_apply, bracketExtDeriv_zero_apply]
    exact anchorDeriv_eq_of_eventuallyEq A rfl hf
  | succ p =>
    rw [bracketExtDeriv_palais, bracketExtDeriv_palais]
    simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_sum, Pi.add_apply, Finset.sum_apply,
      zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, ContMDiffMap.coe_mul, Pi.mul_apply]
    have hx₀ := mem_of_mem_nhds hΩ
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      exact anchorDeriv_eq_of_eventuallyEq A rfl
        (by filter_upwards [hΩ] with y hy; exact hy (i.removeNth v))
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      exact hx₀ _

/-- Full germ locality of `bracketExtDeriv` in both form and section arguments at `x₀`. -/
theorem bracketExtDeriv_eq_of_eventuallyEq [FiniteDimensional ℝ E] [T2Space M]
    [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] (B : AlmostLieAlgebroid A) {p : ℕ}
    {Ω Ω' : EForm I F V p} {x₀ : M}
    (hΩ : ∀ᶠ y in 𝓝 x₀, ∀ w : Fin p → Cₛ^∞⟮I; F, V⟯, Ω w y = Ω' w y)
    {v v' : Fin (p + 1) → Cₛ^∞⟮I; F, V⟯} (hv : ∀ i, ∀ᶠ y in 𝓝 x₀, v i y = v' i y) :
    bracketExtDeriv B Ω v x₀ = bracketExtDeriv B Ω' v' x₀ := by
  rw [bracketExtDeriv_eq_of_eventuallyEq_form B hΩ v]
  cases p with
  | zero =>
    have hv0 : v = ![v 0] := by ext i; fin_cases i; rfl
    have hv0' : v' = ![v' 0] := by ext i; fin_cases i; rfl
    rw [hv0, hv0', bracketExtDeriv_zero_apply, bracketExtDeriv_zero_apply]
    exact anchorDeriv_eq_of_eventuallyEq A (mem_of_mem_nhds (hv 0)) Filter.EventuallyEq.rfl
  | succ p =>
    rw [bracketExtDeriv_palais, bracketExtDeriv_palais]
    simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_sum, Pi.add_apply, Finset.sum_apply,
      zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, ContMDiffMap.coe_mul, Pi.mul_apply]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      have hf : (Ω' (i.removeNth v) : M → ℝ) =ᶠ[𝓝 x₀] Ω' (i.removeNth v') := by
        filter_upwards [Filter.eventually_all.2 hv] with y hy
        exact eForm_eq_of_section_eq Ω' fun j ↦ hy (i.succAbove j)
      exact anchorDeriv_eq_of_eventuallyEq A (mem_of_mem_nhds (hv i)) hf
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      refine eForm_eq_of_section_eq Ω' fun k ↦ ?_
      cases k using Fin.cases with
      | zero =>
        change B.bracket (v i.castSucc) (v j.succ) x₀ = B.bracket (v' i.castSucc) (v' j.succ) x₀
        rw [← B.toLocalAlmostLeibniz_bracket]
        exact localAlmostLeibniz_bracket_eq_of_eventuallyEq B.toLocalAlmostLeibniz
          (hv i.castSucc) (hv j.succ)
      | succ k => exact mem_of_mem_nhds (hv _)

section PreLieSquared

variable [FiniteDimensional ℝ E] [T2Space M]

theorem preLie_anchorDeriv_bracket (B : PreLieAlgebroid A) (u v : Cₛ^∞⟮I; F, V⟯)
    (f : C^∞⟮I, M; ℝ⟯) :
    A.anchorDeriv (B.bracket u v) f =
      A.anchorDeriv u (A.anchorDeriv v f) - A.anchorDeriv v (A.anchorDeriv u f) := by
  have had (w : Cₛ^∞⟮I; F, V⟯) (g : C^∞⟮I, M; ℝ⟯) :
      (TauCeti.LieAlgebroid.tangent I M).anchorDeriv (A.anchorField w) g = A.anchorDeriv w g := by
    ext x; rw [LieAlgebroid.anchorDeriv_apply, LieAlgebroid.tangent_anchor_apply,
      AnchoredBundle.anchorDeriv_apply, AnchoredBundle.anchorField_apply]
  have hbr := (TauCeti.LieAlgebroid.tangent I M).anchorDeriv_bracket
    (A.anchorField u) (A.anchorField v) f
  rw [had u, had v, had u, had v] at hbr
  rw [← hbr, AnchoredBundle.anchorDeriv_def, B.anchor_bracket u v]
  ext x; rw [ContMDiffSection.vectorFieldDerivation_apply_apply, LieAlgebroid.anchorDeriv_apply,
    LieAlgebroid.tangent_anchor_apply]

/-- Nilpotency of `bracketExtDeriv` on `0`-forms for any `PreLieAlgebroid A` (`ec41`). -/
theorem bracketExtDeriv_sq_zero_form (B : PreLieAlgebroid A) (Ω : EForm I F V 0) :
    bracketExtDeriv B.toAlmostLieAlgebroid (bracketExtDeriv B.toAlmostLieAlgebroid Ω) = 0 := by
  ext v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv, bracketExtDeriv_apply_one, bracketExtDeriv_zero_apply, bracketExtDeriv_zero_apply,
    bracketExtDeriv_zero_apply, preLie_anchorDeriv_bracket]; simp

/-- **Repaired `ec42` on `1`-forms** for any `PreLieAlgebroid A`:
`(d_B(d_B \Omega))(u, v, w) = -\Omega(Assoc([\cdot, \cdot]_B)(u, v, w))` (note the minus sign). -/
theorem bracketExtDeriv_sq_one_form (B : PreLieAlgebroid A) (Ω : EForm I F V 1)
    (u v w : Cₛ^∞⟮I; F, V⟯) :
    bracketExtDeriv B.toAlmostLieAlgebroid (bracketExtDeriv B.toAlmostLieAlgebroid Ω) ![u, v, w] =
      -Ω ![bracketAssoc B.bracket u v w] := by
  have hneg (s : Cₛ^∞⟮I; F, V⟯) : Ω ![-s] = -Ω ![s] := by
    simpa [eFormOneEquiv_apply] using map_neg (eFormOneEquiv Ω) s
  have hsub (s t : Cₛ^∞⟮I; F, V⟯) : Ω ![s - t] = Ω ![s] - Ω ![t] := by
    simpa [eFormOneEquiv_apply] using map_sub (eFormOneEquiv Ω) s t
  rw [bracketExtDeriv_apply_two, bracketExtDeriv_apply_one, bracketExtDeriv_apply_one,
    bracketExtDeriv_apply_one, bracketExtDeriv_apply_one, bracketExtDeriv_apply_one,
    bracketExtDeriv_apply_one]
  simp only [AnchoredBundle.anchorDeriv_sub_right, preLie_anchorDeriv_bracket]
  rw [B.bracket_antisymm (B.bracket u w) v, hneg, B.bracket_antisymm (B.bracket v w) u, hneg,
    bracketAssoc_def, hsub, hsub]; abel

end PreLieSquared

end PalaisCalculus

end Papers.arxiv_2108_10199
