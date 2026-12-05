module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhi Hu, Runhong Zong, "$U(1)$-Gauge
   Theories on $G_2$-Manifolds", arXiv:2102.05578 (v1), https://arxiv.org/abs/2102.05578.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_05578.DeligneABC
public import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Large Gauge Invariance in `A`, Curvature Coupling Terms, and `ℝ⁷ × S¹` Instantiation

Completes the gauge-invariance theory of the six-term Deligne–Beilinson $U(1)$-$ABC$ action
(`\eqref{bjk}`, `main.tex` L1521–1587):
- Large gauge invariance in `\mathcal{A}` (`actionABC_largeGaugeInvariant_A`) and simultaneous
  large gauge invariance in `(\mathcal{A}, \mathcal{B}, \mathcal{C})` modulo
  `(2\pi\sqrt{-1})^3\mathbb{Z}` (`actionABC_largeGaugeInvariant`).
- The two extra curvature-coupling terms in `\eqref{mnb}` (`extraTerm1`, `extraTerm2`) and their
  exact local and large gauge invariance (`extraTerm1_gaugeInvariant`, `extraTerm2_gaugeInvariant`).
- A concrete non-degenerate instantiation on `ℝ⁷ × S¹` (`exampleActionABC_eq`,
  `exampleActionABC_ne_zero`).

## Main declarations

- `actionABC_largeGaugeInvariant_A`, `actionABC_largeGaugeInvariant` (`main.tex` L1522–1551).
- `extraTerm1`, `extraTerm2`, `extraTerm1_gaugeInvariant`, `extraTerm2_gaugeInvariant`
  (`main.tex` `\eqref{mnb}`, L1584–1587).
- `Model8`, `ModelSpace8`, `modelI8`, `Base8`, `openCover8`, `openCover8_isOpenCover`,
  `exampleDB2Cocycle`, `exampleDB3Cocycle`, `exampleDualPolyhedralComplex`, `exampleTheta`,
  `exampleTheta_cocyc`, `exampleActionABC_eq`, `exampleActionABC_ne_zero`.

## Source correspondence

- `main.tex` L1522–1562, `\eqref{bjk}`: `actionABC_largeGaugeInvariant_A`,
  `actionABC_largeGaugeInvariant`.
- `main.tex` L1584–1587, `\eqref{mnb}`: `extraTerm1`, `extraTerm2`,
  `extraTerm1_gaugeInvariant`, `extraTerm2_gaugeInvariant`.
- `main.tex` L1465–1562: `exampleActionABC_eq`, `exampleActionABC_ne_zero`.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_05578

open Bundle FiberBundle Module TauCeti SpecialHolonomy Set TopologicalSpace
open scoped ContDiff Manifold Topology

section LargeGaugeAAndExtraTerms

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

private lemma mextDerivₗ_mextDerivₗ {W : Opens X} {k : ℕ} (φ : SmoothForm I W ℂ k) :
    mextDerivₗ I (k + 1) (mextDerivₗ I k φ) = 0 :=
  LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I k) φ

private lemma cWedge_smul_left {W : Opens X} {k₁ k₂ k₃ : ℕ} (s : ℂ)
    (a : SmoothForm I W ℂ k₁) (b : SmoothForm I W ℂ k₂) (c : SmoothForm I W ℂ k₃) :
    cWedge (cWedge (s • a) b) c = s • cWedge (cWedge a b) c := by
  rw [map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply]

private lemma cWedge_sub_mid {W : Opens X} {k₁ k₂ k₃ : ℕ}
    (a : SmoothForm I W ℂ k₁) {b1 b0 d : SmoothForm I W ℂ k₂} (h : b1 - b0 = d)
    (c : SmoothForm I W ℂ k₃) :
    cWedge (cWedge a b1) c - cWedge (cWedge a b0) c = cWedge (cWedge a d) c := by
  rw [← h, map_sub, map_sub, LinearMap.sub_apply]

private lemma cWedge_delta3_mid {W : Opens X} {k₁ k₂ k₃ : ℕ}
    (a : SmoothForm I W ℂ k₁) {b2 b1 b0 d : SmoothForm I W ℂ k₂} (h : b2 - b1 + b0 = d)
    (c : SmoothForm I W ℂ k₃) :
    cWedge (cWedge a b2) c - cWedge (cWedge a b1) c + cWedge (cWedge a b0) c =
      cWedge (cWedge a d) c := by
  rw [← h, map_add, map_sub, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]

private lemma cechDelta_apply_six_of {ι : Type*} (U : ι → Opens X) {k : ℕ}
    (φ : LocalCechForm I U 4 k) (β : Fin 6 → ι)
    {v0 v1 v2 v3 v4 v5 : SmoothForm I (interOpen U β) ℂ k}
    (h0 : restrictLocalForm U β (Fin.succAbove 0) (φ (β ∘ Fin.succAbove 0)) = v0)
    (h1 : restrictLocalForm U β (Fin.succAbove 1) (φ (β ∘ Fin.succAbove 1)) = v1)
    (h2 : restrictLocalForm U β (Fin.succAbove 2) (φ (β ∘ Fin.succAbove 2)) = v2)
    (h3 : restrictLocalForm U β (Fin.succAbove 3) (φ (β ∘ Fin.succAbove 3)) = v3)
    (h4 : restrictLocalForm U β (Fin.succAbove 4) (φ (β ∘ Fin.succAbove 4)) = v4)
    (h5 : restrictLocalForm U β (Fin.succAbove 5) (φ (β ∘ Fin.succAbove 5)) = v5) :
    cechDelta U φ β = v0 - v1 + v2 - v3 + v4 - v5 := by
  subst h0 h1 h2 h3 h4 h5; rw [cechDelta_apply]; exact sum_alt_smul_six _

private lemma cup_cech_6_diff {M : Type*} [AddCommGroup M] [Module ℂ M]
    {t0 t1 t2 t3 t4 τ z0 z1 z2 : ℂ} (hθ : t0 - t1 + t2 - t3 + t4 = 0)
    {w1 v0 d : M} (hd : w1 - v0 = d) :
    t0 • ((τ * z0) • w1) - t0 • ((τ * z1) • v0) + t1 • ((τ * z2) • v0) -
      t2 • ((τ * z2) • v0) + t3 • ((τ * z2) • v0) - t4 • ((τ * z2) • v0) =
      t0 • ((τ * (z0 - z1 + z2)) • v0 + (τ * z0) • d) := by
  have ht4 : t4 = -t0 + t1 - t2 + t3 := by linear_combination hθ
  subst hd; subst ht4; module

private lemma cup_cech_7_trans {M : Type*} [AddCommGroup M] [Module ℂ M]
    {t0 t1 t2 t3 t4 τ z0 z1 z2 : ℂ} (hθ : t0 - t1 + t2 - t3 + t4 = 0)
    {u0 u1 u2 c : M} (hB : u2 - u1 + u0 = c) :
    t0 • ((τ * z0) • u2) - t0 • ((τ * z0) • u1) + t0 • ((τ * z1) • u0) -
      t1 • ((τ * z2) • u0) + t2 • ((τ * z2) • u0) - t3 • ((τ * z2) • u0) +
      t4 • ((τ * z2) • u0) =
      -t0 • ((τ * (z0 - z1 + z2)) • u0) + t0 • ((τ * z0) • c) := by
  have ht4 : t4 = -t0 + t1 - t2 + t3 := by linear_combination hθ
  subst hB; subst ht4; module

private lemma cup_cech_8_cocyc_diff_left {M : Type*} [AddCommGroup M] [Module ℂ M]
    {t0 t1 t2 t3 t4 τ z0 z1 z2 : ℂ} (hθ : t0 - t1 + t2 - t3 + t4 = 0)
    {w1 v0 v1 v2 v3 d : M} (hB : v0 - v1 + v2 - v3 = 0) (hd : w1 - v0 = d) :
    t0 • ((τ * z0) • w1) - t0 • ((τ * z0) • v1) + t0 • ((τ * z0) • v2) -
      t0 • ((τ * z1) • v3) + t1 • ((τ * z2) • v3) - t2 • ((τ * z2) • v3) +
      t3 • ((τ * z2) • v3) - t4 • ((τ * z2) • v3) =
      t0 • ((τ * (z0 - z1 + z2)) • v3 + (τ * z0) • d) := by
  have ht4 : t4 = -t0 + t1 - t2 + t3 := by linear_combination hθ
  have hv3 : v3 = v0 - v1 + v2 := (sub_eq_zero.mp hB).symm
  subst hd; subst ht4; subst hv3; module

private lemma cup_cech_9_cocyc_trans_left {M : Type*} [AddCommGroup M] [Module ℂ M]
    {t0 t1 t2 t3 t4 τ z0 z1 z2 : ℂ} (hθ : t0 - t1 + t2 - t3 + t4 = 0)
    {u0 u1 u2 c b1 b2 b3 : M} (hC : u2 - u1 + u0 = c) (hB : u0 - b1 + b2 - b3 = 0) :
    t0 • ((τ * z0) • u2) - t0 • ((τ * z0) • u1) + t0 • ((τ * z0) • b1) -
      t0 • ((τ * z0) • b2) + t0 • ((τ * z1) • b3) - t1 • ((τ * z2) • b3) +
      t2 • ((τ * z2) • b3) - t3 • ((τ * z2) • b3) + t4 • ((τ * z2) • b3) =
      -t0 • ((τ * (z0 - z1 + z2)) • b3) + t0 • ((τ * z0) • c) := by
  have ht4 : t4 = -t0 + t1 - t2 + t3 := by linear_combination hθ
  have hb3 : b3 = u0 - b1 + b2 := (sub_eq_zero.mp hB).symm
  subst hC; subst ht4; subst hb3; module

private def largeGaugeARem4 {ι : Type*} [Fintype ι] {U : ι → Opens X}
    (P : DualPolyhedralComplex I U) (θ : (Fin 4 → ι) → ℤ) (B C : DB2Cocycle I U)
    (zA : (Fin 2 → ι) → ℤ) (β : Fin 6 → ι) : ℂ :=
  (θ ![β 2, β 3, β 4, β 5] : ℂ) * P.chainInt 5 β
    (cWedge (cWedge (restrict1To U β 1 2 (constOpenForm (interOpen U ![β 1, β 2])
          (2 * Real.pi * Complex.I * (zA ![β 1, β 2] : ℂ))))
        (mextDerivₗ I 0 (restrict1To U β 0 1 (B.trans ![β 0, β 1]))))
      (mextDerivₗ I 1 (restrict0To U β 0 (C.conn ![β 0]))))

private def largeGaugeARem5 {ι : Type*} [Fintype ι] {U : ι → Opens X}
    (P : DualPolyhedralComplex I U) (θ : (Fin 4 → ι) → ℤ) (B C : DB2Cocycle I U)
    (zA : (Fin 2 → ι) → ℤ) (β : Fin 7 → ι) : ℂ :=
  (θ ![β 3, β 4, β 5, β 6] : ℂ) * P.chainInt 6 β
    (cWedge (cWedge (restrict1To U β 2 3 (constOpenForm (interOpen U ![β 2, β 3])
          (2 * Real.pi * Complex.I * (zA ![β 2, β 3] : ℂ))))
        (restrict2To U β 0 1 2 (B.cocyc ![β 0, β 1, β 2])))
      (mextDerivₗ I 1 (restrict0To U β 0 (C.conn ![β 0]))))

private def largeGaugeARem6 {ι : Type*} [Fintype ι] {U : ι → Opens X}
    (P : DualPolyhedralComplex I U) (θ : (Fin 4 → ι) → ℤ) (B C : DB2Cocycle I U)
    (zA : (Fin 2 → ι) → ℤ) (β : Fin 8 → ι) : ℂ :=
  (θ ![β 4, β 5, β 6, β 7] : ℂ) * P.chainInt 7 β
    (cWedge (cWedge (restrict1To U β 3 4 (constOpenForm (interOpen U ![β 3, β 4])
          (2 * Real.pi * Complex.I * (zA ![β 3, β 4] : ℂ))))
        (restrict2To U β 1 2 3 (B.cocyc ![β 1, β 2, β 3])))
      (mextDerivₗ I 0 (restrict1To U β 0 1 (C.trans ![β 0, β 1]))))

private def largeGaugeAEta4 {ι : Type*} {U : ι → Opens X} (θ : (Fin 4 → ι) → ℤ)
    (B C : DB2Cocycle I U) (zA : (Fin 2 → ι) → ℤ) : LocalCechForm I U 4 3 := fun α ↦
  (θ ![α 1, α 2, α 3, α 4] : ℂ) • cWedge
    (cWedge (restrict1To U α 0 1 (constOpenForm (interOpen U ![α 0, α 1])
        (2 * Real.pi * Complex.I * (zA ![α 0, α 1] : ℂ))))
      (restrict0To U α 0 (B.conn ![α 0])))
    (mextDerivₗ I 1 (restrict0To U α 0 (C.conn ![α 0])))

private lemma largeGaugeA_step4_cech {ι : Type*} {U : ι → Opens X}
    {θ : (Fin 4 → ι) → ℤ} (hθ : intCechDelta θ = 0)
    (B C : DB2Cocycle I U) (zA : (Fin 2 → ι) → ℤ) (β : Fin 6 → ι) :
    cechDelta U (largeGaugeAEta4 θ B C zA) β =
      (θ ![β 2, β 3, β 4, β 5] : ℂ) •
        (cWedge (cWedge (restrict2To U β 0 1 2 (constOpenForm (interOpen U ![β 0, β 1, β 2])
              (2 * Real.pi * Complex.I * (intCechDelta zA ![β 0, β 1, β 2] : ℂ))))
            (restrict0To U β 0 (B.conn ![β 0])))
          (mextDerivₗ I 1 (restrict0To U β 0 (C.conn ![β 0]))) +
         cWedge (cWedge (restrict1To U β 1 2 (constOpenForm (interOpen U ![β 1, β 2])
              (2 * Real.pi * Complex.I * (zA ![β 1, β 2] : ℂ))))
            (mextDerivₗ I 0 (restrict1To U β 0 1 (B.trans ![β 0, β 1]))))
          (mextDerivₗ I 1 (restrict0To U β 0 (C.conn ![β 0])))) := by
  let τ : ℂ := 2 * Real.pi * Complex.I
  let oneF := constOpenForm (I := I) (interOpen U β) 1
  have hterm (i : Fin 6) (k0 k1 k2 k3 k4 : Fin 6)
      (h0 : i.succAbove 0 = k0) (h1 : i.succAbove 1 = k1) (h2 : i.succAbove 2 = k2)
      (h3 : i.succAbove 3 = k3) (h4 : i.succAbove 4 = k4) :
      restrictLocalForm U β i.succAbove (largeGaugeAEta4 θ B C zA (β ∘ i.succAbove)) =
        (θ ![β k1, β k2, β k3, β k4] : ℂ) • ((τ * (zA ![β k0, β k1] : ℂ)) •
          cWedge (cWedge oneF (restrict0To U β k0 (B.conn ![β k0])))
            (mextDerivₗ I 1 (restrict0To U β k0 (C.conn ![β k0])))) := by
    subst h0 h1 h2 h3 h4; dsimp only [largeGaugeAEta4, Function.comp_apply]
    rw [restrictLocalForm_smul_cWedge_cWedge, restrictLocalForm_restrict1To,
      restrictLocalForm_restrict0To, restrictLocalForm_mextDerivₗ_restrict0To,
      restrict1To_constOpenForm, constOpenForm_eq_smul_one, cWedge_smul_left]
  have ht0 := hterm 0 1 2 3 4 5 rfl rfl rfl rfl rfl
  rw [db2_dConn_eq C β 0 1] at ht0
  have hb_diff := cWedge_sub_mid oneF (db2_delta_conn B β 0 1)
    (mextDerivₗ I 1 (restrict0To U β 0 (C.conn ![β 0])))
  have hrhs :
      (θ ![β 2, β 3, β 4, β 5] : ℂ) •
        (cWedge (cWedge (restrict2To U β 0 1 2 (constOpenForm (interOpen U ![β 0, β 1, β 2])
              (τ * (intCechDelta zA ![β 0, β 1, β 2] : ℂ))))
            (restrict0To U β 0 (B.conn ![β 0])))
          (mextDerivₗ I 1 (restrict0To U β 0 (C.conn ![β 0]))) +
         cWedge (cWedge (restrict1To U β 1 2 (constOpenForm (interOpen U ![β 1, β 2])
              (τ * (zA ![β 1, β 2] : ℂ))))
            (mextDerivₗ I 0 (restrict1To U β 0 1 (B.trans ![β 0, β 1]))))
          (mextDerivₗ I 1 (restrict0To U β 0 (C.conn ![β 0])))) =
      (θ ![β 2, β 3, β 4, β 5] : ℂ) •
        ((τ * ((zA ![β 1, β 2] : ℂ) - (zA ![β 0, β 2] : ℂ) + (zA ![β 0, β 1] : ℂ))) •
          cWedge (cWedge oneF (restrict0To U β 0 (B.conn ![β 0])))
            (mextDerivₗ I 1 (restrict0To U β 0 (C.conn ![β 0]))) +
         (τ * (zA ![β 1, β 2] : ℂ)) •
          cWedge (cWedge oneF (mextDerivₗ I 0 (restrict1To U β 0 1 (B.trans ![β 0, β 1]))))
            (mextDerivₗ I 1 (restrict0To U β 0 (C.conn ![β 0])))) := by
    rw [restrict2To_constOpenForm, restrict1To_constOpenForm,
      constOpenForm_eq_smul_one (τ * (intCechDelta zA ![β 0, β 1, β 2] : ℂ)),
      constOpenForm_eq_smul_one (τ * (zA ![β 1, β 2] : ℂ)),
      cWedge_smul_left, cWedge_smul_left, intCechDelta3_eq']
  exact (cechDelta_apply_six_of U _ β ht0
    (hterm 1 0 2 3 4 5 rfl rfl rfl rfl rfl)
    (hterm 2 0 1 3 4 5 rfl rfl rfl rfl rfl)
    (hterm 3 0 1 2 4 5 rfl rfl rfl rfl rfl)
    (hterm 4 0 1 2 3 5 rfl rfl rfl rfl rfl)
    (hterm 5 0 1 2 3 4 rfl rfl rfl rfl rfl)).trans
    ((cup_cech_6_diff (intCechDelta5_eq_zero' hθ (β 1) (β 2) (β 3) (β 4) (β 5))
      hb_diff).trans hrhs.symm)

private lemma largeGaugeA_step4 {ι : Type*} [Fintype ι] {U : ι → Opens X}
    (P : DualPolyhedralComplex I U) {θ : (Fin 4 → ι) → ℤ} (hθ : intCechDelta θ = 0)
    (A B C : DB2Cocycle I U) (zA : (Fin 2 → ι) → ℤ) :
    (actionABCTerm1 P θ (largeGaugeTransform A zA) B C - actionABCTerm1 P θ A B C) +
      (actionABCTerm2 P θ (largeGaugeTransform A zA) B C - actionABCTerm2 P θ A B C) =
    -(∑ β : Fin 6 → ι, largeGaugeARem4 P θ B C zA β) := by
  have hstokes := P.stokes_cech 4 (by omega) (largeGaugeAEta4 θ B C zA)
  have hlhs :
      (∑ α : Fin 5 → ι, P.chainInt 4 α ((by omega : 7 - 4 + 1 = 8 - 4) ▸
        mextDerivₗ I (7 - 4) (largeGaugeAEta4 θ B C zA α))) =
      -(actionABCTerm1 P θ (largeGaugeTransform A zA) B C - actionABCTerm1 P θ A B C) := by
    rw [actionABCTerm1_def, actionABCTerm1_def, neg_sub_neg, neg_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hdz : mextDerivₗ I 0 (restrict1To U α 0 1 (constOpenForm (interOpen U ![α 0, α 1])
        (2 * Real.pi * Complex.I * (zA ![α 0, α 1] : ℂ)))) = 0 := by
      rw [restrict1To_constOpenForm, mextDerivₗ_constOpenForm]
    have hdη : mextDerivₗ I 3 (largeGaugeAEta4 θ B C zA α) =
        (θ ![α 1, α 2, α 3, α 4] : ℂ) • cWedge
          (cWedge (restrict1To U α 0 1 (constOpenForm (interOpen U ![α 0, α 1])
              (2 * Real.pi * Complex.I * (zA ![α 0, α 1] : ℂ))))
            (mextDerivₗ I 1 (restrict0To U α 0 (B.conn ![α 0]))))
          (mextDerivₗ I 1 (restrict0To U α 0 (C.conn ![α 0]))) := by
      dsimp only [largeGaugeAEta4]
      rw [SmoothForm.mextDerivₗ_smul, mextDerivₗ_cWedge_0_1_2 _ hdz (mextDerivₗ_mextDerivₗ _)]
    rw [hdη, map_smul, smul_eq_mul, largeGaugeTransform_trans, restrict1To_add,
      cWedge_add_left, map_add]
    ring
  have hrhs :
      (∑ β : Fin 6 → ι, P.chainInt 5 β ((by omega : 7 - 4 = 8 - 5) ▸
        cechDelta U (largeGaugeAEta4 θ B C zA) β)) =
      (actionABCTerm2 P θ (largeGaugeTransform A zA) B C - actionABCTerm2 P θ A B C) +
        ∑ β : Fin 6 → ι, largeGaugeARem4 P θ B C zA β := by
    rw [actionABCTerm2_def, actionABCTerm2_def, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    dsimp only [largeGaugeARem4]
    rw [largeGaugeA_step4_cech hθ B C zA β, map_smul, smul_eq_mul, map_add,
      largeGaugeTransform_cocyc, restrict2To_add, cWedge_add_left, map_add]
    ring
  rw [hlhs, hrhs] at hstokes; linear_combination -hstokes

private def largeGaugeAEta5 {ι : Type*} {U : ι → Opens X} (θ : (Fin 4 → ι) → ℤ)
    (B C : DB2Cocycle I U) (zA : (Fin 2 → ι) → ℤ) : LocalCechForm I U 5 2 := fun α ↦
  (θ ![α 2, α 3, α 4, α 5] : ℂ) • cWedge
    (cWedge (restrict1To U α 1 2 (constOpenForm (interOpen U ![α 1, α 2])
        (2 * Real.pi * Complex.I * (zA ![α 1, α 2] : ℂ))))
      (restrict1To U α 0 1 (B.trans ![α 0, α 1])))
    (mextDerivₗ I 1 (restrict0To U α 0 (C.conn ![α 0])))

private lemma largeGaugeA_step5_cech {ι : Type*} {U : ι → Opens X}
    {θ : (Fin 4 → ι) → ℤ} (hθ : intCechDelta θ = 0)
    (B C : DB2Cocycle I U) (zA : (Fin 2 → ι) → ℤ) (β : Fin 7 → ι) :
    cechDelta U (largeGaugeAEta5 θ B C zA) β =
      -(θ ![β 3, β 4, β 5, β 6] : ℂ) • cWedge
        (cWedge (restrict2To U β 1 2 3 (constOpenForm (interOpen U ![β 1, β 2, β 3])
            (2 * Real.pi * Complex.I * (intCechDelta zA ![β 1, β 2, β 3] : ℂ))))
          (restrict1To U β 0 1 (B.trans ![β 0, β 1])))
        (mextDerivₗ I 1 (restrict0To U β 0 (C.conn ![β 0]))) +
      (θ ![β 3, β 4, β 5, β 6] : ℂ) • cWedge
        (cWedge (restrict1To U β 2 3 (constOpenForm (interOpen U ![β 2, β 3])
            (2 * Real.pi * Complex.I * (zA ![β 2, β 3] : ℂ))))
          (restrict2To U β 0 1 2 (B.cocyc ![β 0, β 1, β 2])))
        (mextDerivₗ I 1 (restrict0To U β 0 (C.conn ![β 0]))) := by
  let τ : ℂ := 2 * Real.pi * Complex.I
  let oneF := constOpenForm (I := I) (interOpen U β) 1
  have hterm (i : Fin 7) (k0 k1 k2 k3 k4 k5 : Fin 7)
      (h0 : i.succAbove 0 = k0) (h1 : i.succAbove 1 = k1) (h2 : i.succAbove 2 = k2)
      (h3 : i.succAbove 3 = k3) (h4 : i.succAbove 4 = k4) (h5 : i.succAbove 5 = k5) :
      restrictLocalForm U β i.succAbove (largeGaugeAEta5 θ B C zA (β ∘ i.succAbove)) =
        (θ ![β k2, β k3, β k4, β k5] : ℂ) • ((τ * (zA ![β k1, β k2] : ℂ)) •
          cWedge (cWedge oneF (restrict1To U β k0 k1 (B.trans ![β k0, β k1])))
            (mextDerivₗ I 1 (restrict0To U β k0 (C.conn ![β k0])))) := by
    subst h0 h1 h2 h3 h4 h5; dsimp only [largeGaugeAEta5, Function.comp_apply]
    rw [restrictLocalForm_smul_cWedge_cWedge, restrictLocalForm_restrict1To,
      restrictLocalForm_restrict1To, restrictLocalForm_mextDerivₗ_restrict0To,
      restrict1To_constOpenForm, constOpenForm_eq_smul_one, cWedge_smul_left]
  have ht0 := hterm 0 1 2 3 4 5 6 rfl rfl rfl rfl rfl rfl
  rw [db2_dConn_eq C β 0 1] at ht0
  have hB_rel := cWedge_delta3_mid oneF (db2_delta_trans B β 0 1 2)
    (mextDerivₗ I 1 (restrict0To U β 0 (C.conn ![β 0])))
  have hrhs :
      -(θ ![β 3, β 4, β 5, β 6] : ℂ) • cWedge
          (cWedge (restrict2To U β 1 2 3 (constOpenForm (interOpen U ![β 1, β 2, β 3])
              (τ * (intCechDelta zA ![β 1, β 2, β 3] : ℂ))))
            (restrict1To U β 0 1 (B.trans ![β 0, β 1])))
          (mextDerivₗ I 1 (restrict0To U β 0 (C.conn ![β 0]))) +
        (θ ![β 3, β 4, β 5, β 6] : ℂ) • cWedge
          (cWedge (restrict1To U β 2 3 (constOpenForm (interOpen U ![β 2, β 3])
              (τ * (zA ![β 2, β 3] : ℂ))))
            (restrict2To U β 0 1 2 (B.cocyc ![β 0, β 1, β 2])))
          (mextDerivₗ I 1 (restrict0To U β 0 (C.conn ![β 0]))) =
      -(θ ![β 3, β 4, β 5, β 6] : ℂ) •
          ((τ * ((zA ![β 2, β 3] : ℂ) - (zA ![β 1, β 3] : ℂ) + (zA ![β 1, β 2] : ℂ))) •
            cWedge (cWedge oneF (restrict1To U β 0 1 (B.trans ![β 0, β 1])))
              (mextDerivₗ I 1 (restrict0To U β 0 (C.conn ![β 0])))) +
        (θ ![β 3, β 4, β 5, β 6] : ℂ) •
          ((τ * (zA ![β 2, β 3] : ℂ)) •
            cWedge (cWedge oneF (restrict2To U β 0 1 2 (B.cocyc ![β 0, β 1, β 2])))
              (mextDerivₗ I 1 (restrict0To U β 0 (C.conn ![β 0])))) := by
    rw [restrict2To_constOpenForm, restrict1To_constOpenForm,
      constOpenForm_eq_smul_one (τ * (intCechDelta zA ![β 1, β 2, β 3] : ℂ)),
      constOpenForm_eq_smul_one (τ * (zA ![β 2, β 3] : ℂ)),
      cWedge_smul_left, cWedge_smul_left, intCechDelta3_eq']
  exact (cechDelta_apply_seven_of U _ β ht0
    (hterm 1 0 2 3 4 5 6 rfl rfl rfl rfl rfl rfl)
    (hterm 2 0 1 3 4 5 6 rfl rfl rfl rfl rfl rfl)
    (hterm 3 0 1 2 4 5 6 rfl rfl rfl rfl rfl rfl)
    (hterm 4 0 1 2 3 5 6 rfl rfl rfl rfl rfl rfl)
    (hterm 5 0 1 2 3 4 6 rfl rfl rfl rfl rfl rfl)
    (hterm 6 0 1 2 3 4 5 rfl rfl rfl rfl rfl rfl)).trans
    ((cup_cech_7_trans (intCechDelta5_eq_zero' hθ (β 2) (β 3) (β 4) (β 5) (β 6))
      hB_rel).trans hrhs.symm)

private lemma largeGaugeA_step5 {ι : Type*} [Fintype ι] {U : ι → Opens X}
    (P : DualPolyhedralComplex I U) {θ : (Fin 4 → ι) → ℤ} (hθ : intCechDelta θ = 0)
    (A B C : DB2Cocycle I U) (zA : (Fin 2 → ι) → ℤ) :
    -(∑ β : Fin 6 → ι, largeGaugeARem4 P θ B C zA β) +
      (actionABCTerm3 P θ (largeGaugeTransform A zA) B C - actionABCTerm3 P θ A B C) =
    -(∑ β : Fin 7 → ι, largeGaugeARem5 P θ B C zA β) := by
  have hstokes := P.stokes_cech 5 (by omega) (largeGaugeAEta5 θ B C zA)
  have hlhs :
      (∑ α : Fin 6 → ι, P.chainInt 5 α ((by omega : 7 - 5 + 1 = 8 - 5) ▸
        mextDerivₗ I (7 - 5) (largeGaugeAEta5 θ B C zA α))) =
      ∑ β : Fin 6 → ι, largeGaugeARem4 P θ B C zA β := by
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hdz : mextDerivₗ I 0 (restrict1To U α 1 2 (constOpenForm (interOpen U ![α 1, α 2])
        (2 * Real.pi * Complex.I * (zA ![α 1, α 2] : ℂ)))) = 0 := by
      rw [restrict1To_constOpenForm, mextDerivₗ_constOpenForm]
    have hdη : mextDerivₗ I 2 (largeGaugeAEta5 θ B C zA α) =
        (θ ![α 2, α 3, α 4, α 5] : ℂ) • cWedge
          (cWedge (restrict1To U α 1 2 (constOpenForm (interOpen U ![α 1, α 2])
              (2 * Real.pi * Complex.I * (zA ![α 1, α 2] : ℂ))))
            (mextDerivₗ I 0 (restrict1To U α 0 1 (B.trans ![α 0, α 1]))))
          (mextDerivₗ I 1 (restrict0To U α 0 (C.conn ![α 0]))) := by
      dsimp only [largeGaugeAEta5]
      rw [SmoothForm.mextDerivₗ_smul, mextDerivₗ_cWedge_0_0_2 _ hdz (mextDerivₗ_mextDerivₗ _)]
    dsimp only [largeGaugeARem4]; rw [hdη, map_smul, smul_eq_mul]
  have hrhs :
      (∑ β : Fin 7 → ι, P.chainInt 6 β ((by omega : 7 - 5 = 8 - 6) ▸
        cechDelta U (largeGaugeAEta5 θ B C zA) β)) =
      (actionABCTerm3 P θ (largeGaugeTransform A zA) B C - actionABCTerm3 P θ A B C) +
        ∑ β : Fin 7 → ι, largeGaugeARem5 P θ B C zA β := by
    rw [actionABCTerm3_def, actionABCTerm3_def, neg_sub_neg, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    dsimp only [largeGaugeARem5]
    rw [largeGaugeA_step5_cech hθ B C zA β, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      largeGaugeTransform_cocyc, restrict2To_add, map_add, LinearMap.add_apply, map_add,
      LinearMap.add_apply, map_add]
    ring
  rw [hlhs, hrhs] at hstokes; linear_combination -hstokes

private def largeGaugeAEta6 {ι : Type*} {U : ι → Opens X} (θ : (Fin 4 → ι) → ℤ)
    (B C : DB2Cocycle I U) (zA : (Fin 2 → ι) → ℤ) : LocalCechForm I U 6 1 := fun α ↦
  (θ ![α 3, α 4, α 5, α 6] : ℂ) • cWedge
    (cWedge (restrict1To U α 2 3 (constOpenForm (interOpen U ![α 2, α 3])
        (2 * Real.pi * Complex.I * (zA ![α 2, α 3] : ℂ))))
      (restrict2To U α 0 1 2 (B.cocyc ![α 0, α 1, α 2])))
    (restrict0To U α 0 (C.conn ![α 0]))

private lemma largeGaugeA_step6_cech {ι : Type*} {U : ι → Opens X}
    {θ : (Fin 4 → ι) → ℤ} (hθ : intCechDelta θ = 0)
    (B C : DB2Cocycle I U) (zA : (Fin 2 → ι) → ℤ) (β : Fin 8 → ι) :
    cechDelta U (largeGaugeAEta6 θ B C zA) β =
      (θ ![β 4, β 5, β 6, β 7] : ℂ) •
        (cWedge (cWedge (restrict2To U β 2 3 4 (constOpenForm (interOpen U ![β 2, β 3, β 4])
              (2 * Real.pi * Complex.I * (intCechDelta zA ![β 2, β 3, β 4] : ℂ))))
            (restrict2To U β 0 1 2 (B.cocyc ![β 0, β 1, β 2])))
          (restrict0To U β 0 (C.conn ![β 0])) +
         cWedge (cWedge (restrict1To U β 3 4 (constOpenForm (interOpen U ![β 3, β 4])
              (2 * Real.pi * Complex.I * (zA ![β 3, β 4] : ℂ))))
            (restrict2To U β 1 2 3 (B.cocyc ![β 1, β 2, β 3])))
          (mextDerivₗ I 0 (restrict1To U β 0 1 (C.trans ![β 0, β 1])))) := by
  let τ : ℂ := 2 * Real.pi * Complex.I
  let oneF := constOpenForm (I := I) (interOpen U β) 1
  have hterm (i : Fin 8) (k0 k1 k2 k3 k4 k5 k6 : Fin 8)
      (h0 : i.succAbove 0 = k0) (h1 : i.succAbove 1 = k1) (h2 : i.succAbove 2 = k2)
      (h3 : i.succAbove 3 = k3) (h4 : i.succAbove 4 = k4) (h5 : i.succAbove 5 = k5)
      (h6 : i.succAbove 6 = k6) :
      restrictLocalForm U β i.succAbove (largeGaugeAEta6 θ B C zA (β ∘ i.succAbove)) =
        (θ ![β k3, β k4, β k5, β k6] : ℂ) • ((τ * (zA ![β k2, β k3] : ℂ)) •
          cWedge (cWedge oneF (restrict2To U β k0 k1 k2 (B.cocyc ![β k0, β k1, β k2])))
            (restrict0To U β k0 (C.conn ![β k0]))) := by
    subst h0 h1 h2 h3 h4 h5 h6; dsimp only [largeGaugeAEta6, Function.comp_apply]
    rw [restrictLocalForm_smul_cWedge_cWedge, restrictLocalForm_restrict1To,
      restrictLocalForm_restrict2To, restrictLocalForm_restrict0To, restrict1To_constOpenForm,
      constOpenForm_eq_smul_one, cWedge_smul_left]
  have hΛ := cWedge_delta4_mid oneF (db2_delta_cocyc B β 0 1 2 3)
    (restrict0To U β 0 (C.conn ![β 0]))
  have hc_diff := cWedge_sub_right oneF (restrict2To U β 1 2 3 (B.cocyc ![β 1, β 2, β 3]))
    (db2_delta_conn C β 0 1)
  have hrhs :
      (θ ![β 4, β 5, β 6, β 7] : ℂ) •
        (cWedge (cWedge (restrict2To U β 2 3 4 (constOpenForm (interOpen U ![β 2, β 3, β 4])
              (τ * (intCechDelta zA ![β 2, β 3, β 4] : ℂ))))
            (restrict2To U β 0 1 2 (B.cocyc ![β 0, β 1, β 2])))
          (restrict0To U β 0 (C.conn ![β 0])) +
         cWedge (cWedge (restrict1To U β 3 4 (constOpenForm (interOpen U ![β 3, β 4])
              (τ * (zA ![β 3, β 4] : ℂ))))
            (restrict2To U β 1 2 3 (B.cocyc ![β 1, β 2, β 3])))
          (mextDerivₗ I 0 (restrict1To U β 0 1 (C.trans ![β 0, β 1])))) =
      (θ ![β 4, β 5, β 6, β 7] : ℂ) •
        ((τ * ((zA ![β 3, β 4] : ℂ) - (zA ![β 2, β 4] : ℂ) + (zA ![β 2, β 3] : ℂ))) •
          cWedge (cWedge oneF (restrict2To U β 0 1 2 (B.cocyc ![β 0, β 1, β 2])))
            (restrict0To U β 0 (C.conn ![β 0])) +
         (τ * (zA ![β 3, β 4] : ℂ)) •
          cWedge (cWedge oneF (restrict2To U β 1 2 3 (B.cocyc ![β 1, β 2, β 3])))
            (mextDerivₗ I 0 (restrict1To U β 0 1 (C.trans ![β 0, β 1])))) := by
    rw [restrict2To_constOpenForm, restrict1To_constOpenForm,
      constOpenForm_eq_smul_one (τ * (intCechDelta zA ![β 2, β 3, β 4] : ℂ)),
      constOpenForm_eq_smul_one (τ * (zA ![β 3, β 4] : ℂ)),
      cWedge_smul_left, cWedge_smul_left, intCechDelta3_eq']
  exact (cechDelta_apply_eight_of U _ β
    (hterm 0 1 2 3 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl)
    (hterm 1 0 2 3 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl)
    (hterm 2 0 1 3 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl)
    (hterm 3 0 1 2 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl)
    (hterm 4 0 1 2 3 5 6 7 rfl rfl rfl rfl rfl rfl rfl)
    (hterm 5 0 1 2 3 4 6 7 rfl rfl rfl rfl rfl rfl rfl)
    (hterm 6 0 1 2 3 4 5 7 rfl rfl rfl rfl rfl rfl rfl)
    (hterm 7 0 1 2 3 4 5 6 rfl rfl rfl rfl rfl rfl rfl)).trans
    ((cup_cech_8_cocyc_diff_left (intCechDelta5_eq_zero' hθ (β 3) (β 4) (β 5) (β 6) (β 7))
      hΛ hc_diff).trans hrhs.symm)

private lemma largeGaugeA_step6 {ι : Type*} [Fintype ι] {U : ι → Opens X}
    (P : DualPolyhedralComplex I U) {θ : (Fin 4 → ι) → ℤ} (hθ : intCechDelta θ = 0)
    (A B C : DB2Cocycle I U) (zA : (Fin 2 → ι) → ℤ) :
    -(∑ β : Fin 7 → ι, largeGaugeARem5 P θ B C zA β) +
      (actionABCTerm4 P θ (largeGaugeTransform A zA) B C - actionABCTerm4 P θ A B C) =
    -(∑ β : Fin 8 → ι, largeGaugeARem6 P θ B C zA β) := by
  have hstokes := P.stokes_cech 6 (by omega) (largeGaugeAEta6 θ B C zA)
  have hlhs :
      (∑ α : Fin 7 → ι, P.chainInt 6 α ((by omega : 7 - 6 + 1 = 8 - 6) ▸
        mextDerivₗ I (7 - 6) (largeGaugeAEta6 θ B C zA α))) =
      ∑ β : Fin 7 → ι, largeGaugeARem5 P θ B C zA β := by
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hdz : mextDerivₗ I 0 (restrict1To U α 2 3 (constOpenForm (interOpen U ![α 2, α 3])
        (2 * Real.pi * Complex.I * (zA ![α 2, α 3] : ℂ)))) = 0 := by
      rw [restrict1To_constOpenForm, mextDerivₗ_constOpenForm]
    have hdη : mextDerivₗ I 1 (largeGaugeAEta6 θ B C zA α) =
        (θ ![α 3, α 4, α 5, α 6] : ℂ) • cWedge
          (cWedge (restrict1To U α 2 3 (constOpenForm (interOpen U ![α 2, α 3])
              (2 * Real.pi * Complex.I * (zA ![α 2, α 3] : ℂ))))
            (restrict2To U α 0 1 2 (B.cocyc ![α 0, α 1, α 2])))
          (mextDerivₗ I 1 (restrict0To U α 0 (C.conn ![α 0]))) := by
      dsimp only [largeGaugeAEta6]
      rw [SmoothForm.mextDerivₗ_smul,
        mextDerivₗ_cWedge_0_0_1 _ hdz (db2_mextDerivₗ_restrict2To_cocyc B α 0 1 2)]
    dsimp only [largeGaugeARem5]; rw [hdη, map_smul, smul_eq_mul]
  have hrhs :
      (∑ β : Fin 8 → ι, P.chainInt 7 β ((by omega : 7 - 6 = 8 - 7) ▸
        cechDelta U (largeGaugeAEta6 θ B C zA) β)) =
      (actionABCTerm4 P θ (largeGaugeTransform A zA) B C - actionABCTerm4 P θ A B C) +
        ∑ β : Fin 8 → ι, largeGaugeARem6 P θ B C zA β := by
    rw [actionABCTerm4_def, actionABCTerm4_def, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    dsimp only [largeGaugeARem6]
    rw [largeGaugeA_step6_cech hθ B C zA β, map_smul, smul_eq_mul, map_add,
      largeGaugeTransform_cocyc, restrict2To_add, map_add, LinearMap.add_apply, map_add,
      LinearMap.add_apply, map_add]
    ring
  rw [hlhs, hrhs] at hstokes; linear_combination -hstokes

private def largeGaugeAEta7 {ι : Type*} {U : ι → Opens X} (θ : (Fin 4 → ι) → ℤ)
    (B C : DB2Cocycle I U) (zA : (Fin 2 → ι) → ℤ) : LocalCechForm I U 7 0 := fun α ↦
  (θ ![α 4, α 5, α 6, α 7] : ℂ) • cWedge
    (cWedge (restrict1To U α 3 4 (constOpenForm (interOpen U ![α 3, α 4])
        (2 * Real.pi * Complex.I * (zA ![α 3, α 4] : ℂ))))
      (restrict2To U α 1 2 3 (B.cocyc ![α 1, α 2, α 3])))
    (restrict1To U α 0 1 (C.trans ![α 0, α 1]))

private lemma largeGaugeA_step7_cech {ι : Type*} {U : ι → Opens X}
    {θ : (Fin 4 → ι) → ℤ} (hθ : intCechDelta θ = 0)
    (B C : DB2Cocycle I U) (zA : (Fin 2 → ι) → ℤ) (β : Fin 9 → ι) :
    cechDelta U (largeGaugeAEta7 θ B C zA) β =
      -(θ ![β 5, β 6, β 7, β 8] : ℂ) • cWedge
        (cWedge (restrict2To U β 3 4 5 (constOpenForm (interOpen U ![β 3, β 4, β 5])
            (2 * Real.pi * Complex.I * (intCechDelta zA ![β 3, β 4, β 5] : ℂ))))
          (restrict2To U β 1 2 3 (B.cocyc ![β 1, β 2, β 3])))
        (restrict1To U β 0 1 (C.trans ![β 0, β 1])) +
      (θ ![β 5, β 6, β 7, β 8] : ℂ) • cWedge
        (cWedge (restrict1To U β 4 5 (constOpenForm (interOpen U ![β 4, β 5])
            (2 * Real.pi * Complex.I * (zA ![β 4, β 5] : ℂ))))
          (restrict2To U β 2 3 4 (B.cocyc ![β 2, β 3, β 4])))
        (restrict2To U β 0 1 2 (C.cocyc ![β 0, β 1, β 2])) := by
  let τ : ℂ := 2 * Real.pi * Complex.I
  let oneF := constOpenForm (I := I) (interOpen U β) 1
  have hterm (i : Fin 9) (k0 k1 k2 k3 k4 k5 k6 k7 : Fin 9)
      (h0 : i.succAbove 0 = k0) (h1 : i.succAbove 1 = k1) (h2 : i.succAbove 2 = k2)
      (h3 : i.succAbove 3 = k3) (h4 : i.succAbove 4 = k4) (h5 : i.succAbove 5 = k5)
      (h6 : i.succAbove 6 = k6) (h7 : i.succAbove 7 = k7) :
      restrictLocalForm U β i.succAbove (largeGaugeAEta7 θ B C zA (β ∘ i.succAbove)) =
        (θ ![β k4, β k5, β k6, β k7] : ℂ) • ((τ * (zA ![β k3, β k4] : ℂ)) •
          cWedge (cWedge oneF (restrict2To U β k1 k2 k3 (B.cocyc ![β k1, β k2, β k3])))
            (restrict1To U β k0 k1 (C.trans ![β k0, β k1]))) := by
    subst h0 h1 h2 h3 h4 h5 h6 h7; dsimp only [largeGaugeAEta7, Function.comp_apply]
    rw [restrictLocalForm_smul_cWedge_cWedge, restrictLocalForm_restrict1To,
      restrictLocalForm_restrict2To, restrictLocalForm_restrict1To, restrict1To_constOpenForm,
      constOpenForm_eq_smul_one, cWedge_smul_left]
  have hΛ := cWedge_delta4_mid oneF (db2_delta_cocyc B β 1 2 3 4)
    (restrict1To U β 0 1 (C.trans ![β 0, β 1]))
  have hC_rel := cWedge_delta3_right oneF (restrict2To U β 2 3 4 (B.cocyc ![β 2, β 3, β 4]))
    (db2_delta_trans C β 0 1 2)
  have hrhs :
      -(θ ![β 5, β 6, β 7, β 8] : ℂ) • cWedge
          (cWedge (restrict2To U β 3 4 5 (constOpenForm (interOpen U ![β 3, β 4, β 5])
              (τ * (intCechDelta zA ![β 3, β 4, β 5] : ℂ))))
            (restrict2To U β 1 2 3 (B.cocyc ![β 1, β 2, β 3])))
          (restrict1To U β 0 1 (C.trans ![β 0, β 1])) +
        (θ ![β 5, β 6, β 7, β 8] : ℂ) • cWedge
          (cWedge (restrict1To U β 4 5 (constOpenForm (interOpen U ![β 4, β 5])
              (τ * (zA ![β 4, β 5] : ℂ))))
            (restrict2To U β 2 3 4 (B.cocyc ![β 2, β 3, β 4])))
          (restrict2To U β 0 1 2 (C.cocyc ![β 0, β 1, β 2])) =
      -(θ ![β 5, β 6, β 7, β 8] : ℂ) •
          ((τ * ((zA ![β 4, β 5] : ℂ) - (zA ![β 3, β 5] : ℂ) + (zA ![β 3, β 4] : ℂ))) •
            cWedge (cWedge oneF (restrict2To U β 1 2 3 (B.cocyc ![β 1, β 2, β 3])))
              (restrict1To U β 0 1 (C.trans ![β 0, β 1]))) +
        (θ ![β 5, β 6, β 7, β 8] : ℂ) •
          ((τ * (zA ![β 4, β 5] : ℂ)) •
            cWedge (cWedge oneF (restrict2To U β 2 3 4 (B.cocyc ![β 2, β 3, β 4])))
              (restrict2To U β 0 1 2 (C.cocyc ![β 0, β 1, β 2]))) := by
    rw [restrict2To_constOpenForm, restrict1To_constOpenForm,
      constOpenForm_eq_smul_one (τ * (intCechDelta zA ![β 3, β 4, β 5] : ℂ)),
      constOpenForm_eq_smul_one (τ * (zA ![β 4, β 5] : ℂ)),
      cWedge_smul_left, cWedge_smul_left, intCechDelta3_eq']
  exact (cechDelta_apply_nine_of U _ β
    (hterm 0 1 2 3 4 5 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl)
    (hterm 1 0 2 3 4 5 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl)
    (hterm 2 0 1 3 4 5 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl)
    (hterm 3 0 1 2 4 5 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl)
    (hterm 4 0 1 2 3 5 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl)
    (hterm 5 0 1 2 3 4 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl)
    (hterm 6 0 1 2 3 4 5 7 8 rfl rfl rfl rfl rfl rfl rfl rfl)
    (hterm 7 0 1 2 3 4 5 6 8 rfl rfl rfl rfl rfl rfl rfl rfl)
    (hterm 8 0 1 2 3 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl)).trans
    ((cup_cech_9_cocyc_trans_left (intCechDelta5_eq_zero' hθ (β 4) (β 5) (β 6) (β 7) (β 8))
      hC_rel hΛ).trans hrhs.symm)

private lemma largeGaugeA_step7 {ι : Type*} [Fintype ι] {U : ι → Opens X}
    (P : DualPolyhedralComplex I U) {θ : (Fin 4 → ι) → ℤ} (hθ : intCechDelta θ = 0)
    (A B C : DB2Cocycle I U) (zA : (Fin 2 → ι) → ℤ) :
    ∃ k : ℤ,
      -(∑ β : Fin 8 → ι, largeGaugeARem6 P θ B C zA β) +
        (actionABCTerm5 P θ (largeGaugeTransform A zA) B C - actionABCTerm5 P θ A B C) =
      (k : ℂ) * (2 * Real.pi * Complex.I) ^ 3 := by
  let τ : ℂ := 2 * Real.pi * Complex.I
  have hstokes := P.stokes_cech 7 (by omega) (largeGaugeAEta7 θ B C zA)
  have hlhs :
      (∑ α : Fin 8 → ι, P.chainInt 7 α ((by omega : 7 - 7 + 1 = 8 - 7) ▸
        mextDerivₗ I (7 - 7) (largeGaugeAEta7 θ B C zA α))) =
      ∑ β : Fin 8 → ι, largeGaugeARem6 P θ B C zA β := by
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hdz : mextDerivₗ I 0 (restrict1To U α 3 4
        (constOpenForm (interOpen U ![α 3, α 4]) (τ * (zA ![α 3, α 4] : ℂ)))) = 0 := by
      rw [restrict1To_constOpenForm, mextDerivₗ_constOpenForm]
    have hdη : mextDerivₗ I 0 (largeGaugeAEta7 θ B C zA α) =
        (θ ![α 4, α 5, α 6, α 7] : ℂ) • cWedge
          (cWedge (restrict1To U α 3 4
              (constOpenForm (interOpen U ![α 3, α 4]) (τ * (zA ![α 3, α 4] : ℂ))))
            (restrict2To U α 1 2 3 (B.cocyc ![α 1, α 2, α 3])))
          (mextDerivₗ I 0 (restrict1To U α 0 1 (C.trans ![α 0, α 1]))) := by
      dsimp only [largeGaugeAEta7]
      rw [SmoothForm.mextDerivₗ_smul,
        mextDerivₗ_cWedge_0_0_0 _ hdz (db2_mextDerivₗ_restrict2To_cocyc B α 1 2 3)]
    dsimp only [largeGaugeARem6]; rw [hdη, map_smul, smul_eq_mul]
  let intTerm : (Fin 9 → ι) → ℂ := fun β ↦
    (θ ![β 5, β 6, β 7, β 8] : ℂ) * P.chainInt 8 β
      (cWedge (cWedge (restrict1To U β 4 5 (constOpenForm (interOpen U ![β 4, β 5])
            (τ * (zA ![β 4, β 5] : ℂ))))
          (restrict2To U β 2 3 4 (B.cocyc ![β 2, β 3, β 4])))
        (restrict2To U β 0 1 2 (C.cocyc ![β 0, β 1, β 2])))
  have hrhs :
      (∑ β : Fin 9 → ι, P.chainInt 8 β ((by omega : 7 - 7 = 8 - 8) ▸
        cechDelta U (largeGaugeAEta7 θ B C zA) β)) =
      (actionABCTerm5 P θ (largeGaugeTransform A zA) B C - actionABCTerm5 P θ A B C) +
        ∑ β : Fin 9 → ι, intTerm β := by
    rw [actionABCTerm5_def, actionABCTerm5_def, neg_sub_neg, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    dsimp only [intTerm]
    rw [largeGaugeA_step7_cech hθ B C zA β, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      largeGaugeTransform_cocyc, restrict2To_add, map_add, LinearMap.add_apply, map_add,
      LinearMap.add_apply, map_add]
    ring
  have hint_β : ∀ β : Fin 9 → ι, ∃ kβ : ℤ, intTerm β = (kβ : ℂ) * τ ^ 3 := by
    intro β
    let φ : SmoothForm I (interOpen U β) ℂ 0 :=
      cWedge (cWedge (restrict1To U β 4 5 (constOpenForm (interOpen U ![β 4, β 5])
            (τ * (zA ![β 4, β 5] : ℂ))))
          (restrict2To U β 2 3 4 (B.cocyc ![β 2, β 3, β 4])))
        (restrict2To U β 0 1 2 (C.cocyc ![β 0, β 1, β 2]))
    obtain ⟨mβ, hmβ⟩ := P.zeroChain_int β (τ ^ 3) φ fun x ↦ by
      obtain ⟨k1, hk1⟩ := (isTwoPiIValued_iff _).mp (B.cocyc_integral ![β 2, β 3, β 4])
        ⟨x.1, interOpen_le_three U β 2 3 4 x.2⟩
      obtain ⟨k2, hk2⟩ := (isTwoPiIValued_iff _).mp (C.cocyc_integral ![β 0, β 1, β 2])
        ⟨x.1, interOpen_le_three U β 0 1 2 x.2⟩
      refine ⟨zA ![β 4, β 5] * k1 * k2, ?_⟩
      dsimp only [φ]
      rw [cWedge_zero_eval_zero, cWedge_zero_eval_zero, restrict1To_eval_zero,
        restrict2To_eval_zero, restrict2To_eval_zero, constOpenForm_apply]
      rw [hk1, hk2]; push_cast; dsimp only [τ]; ring
    refine ⟨θ ![β 5, β 6, β 7, β 8] * mβ, ?_⟩
    change (θ ![β 5, β 6, β 7, β 8] : ℂ) * P.chainInt 8 β φ = _
    rw [hmβ]; push_cast; ring
  choose kβ hkβ using hint_β
  refine ⟨-∑ β : Fin 9 → ι, kβ β, ?_⟩
  rw [hlhs, hrhs] at hstokes
  have hsum_k : (∑ β : Fin 9 → ι, intTerm β) = (∑ β : Fin 9 → ι, kβ β : ℤ) * τ ^ 3 := by
    simp_rw [hkβ]; push_cast; simp [Finset.sum_mul]
  push_cast at hsum_k ⊢
  linear_combination -hstokes - hsum_k

/-- **Large gauge invariance in `\mathcal{A}` modulo `(2\pi\sqrt{-1})^3\mathbb{Z}`
(`main.tex` L1522–1551)**: under
`\Gamma_{\alpha\beta} \mapsto \Gamma_{\alpha\beta} + 2\pi\sqrt{-1} z^A_{\alpha\beta}` and
`\Upsilon_{\alpha\beta\gamma} \mapsto \Upsilon_{\alpha\beta\gamma} +`
`2\pi\sqrt{-1}(\delta z^A)_{\alpha\beta\gamma}`,
`actionABC` changes by an integer multiple of `(2\pi\sqrt{-1})^3`. -/
theorem actionABC_largeGaugeInvariant_A {ι : Type*} [Fintype ι] {U : ι → Opens X}
    (P : DualPolyhedralComplex I U) {θ : (Fin 4 → ι) → ℤ} (hθ : intCechDelta θ = 0)
    (A B C : DB2Cocycle I U) (zA : (Fin 2 → ι) → ℤ) :
    ∃ k : ℤ,
      actionABC P θ (largeGaugeTransform A zA) B C - actionABC P θ A B C =
        (k : ℂ) * (2 * Real.pi * Complex.I) ^ 3 := by
  have hstep4 := largeGaugeA_step4 P hθ A B C zA
  have hstep5 := largeGaugeA_step5 P hθ A B C zA
  have hstep6 := largeGaugeA_step6 P hθ A B C zA
  obtain ⟨k, hk⟩ := largeGaugeA_step7 P hθ A B C zA
  refine ⟨k, ?_⟩
  have h0 : actionABCTerm0 P θ (largeGaugeTransform A zA) B C = actionABCTerm0 P θ A B C := by
    simp only [actionABCTerm0_def, largeGaugeTransform_conn]
  rw [actionABC_def, actionABC_def]
  linear_combination h0 + hstep4 + hstep5 + hstep6 + hk

/-- **Simultaneous large gauge invariance of `actionABC` modulo `(2\pi\sqrt{-1})^3\mathbb{Z}`
(`main.tex` L1543, `\eqref{bjk}`)**: under independent integer-valued large gauge shifts
`z^A, z^B, z^C` on `\mathcal{A}, \mathcal{B}, \mathcal{C}`, `actionABC` changes by an integer
multiple of `(2\pi\sqrt{-1})^3`. -/
theorem actionABC_largeGaugeInvariant {ι : Type*} [Fintype ι] {U : ι → Opens X}
    (P : DualPolyhedralComplex I U) {θ : (Fin 4 → ι) → ℤ} (hθ : intCechDelta θ = 0)
    (A B C : DB2Cocycle I U) (zA zB zC : (Fin 2 → ι) → ℤ) :
    ∃ k : ℤ,
      actionABC P θ (largeGaugeTransform A zA) (largeGaugeTransform B zB)
          (largeGaugeTransform C zC) - actionABC P θ A B C =
        (k : ℂ) * (2 * Real.pi * Complex.I) ^ 3 := by
  obtain ⟨kC, hkC⟩ :=
    actionABC_largeGaugeInvariant_C P θ (largeGaugeTransform A zA) (largeGaugeTransform B zB) C zC
  obtain ⟨kB, hkB⟩ := actionABC_largeGaugeInvariant_B P hθ (largeGaugeTransform A zA) B C zB
  obtain ⟨kA, hkA⟩ := actionABC_largeGaugeInvariant_A P hθ A B C zA
  refine ⟨kC + kB + kA, ?_⟩
  push_cast; linear_combination hkC + hkB + hkA

/-- First extra curvature-coupling term in `\eqref{mnb}` (`main.tex` L1584):
`-\frac{1}{2\pi\sqrt{-1}}\sum_{\alpha_0,\alpha_1\in I}\int_{\mathfrak{P}^{(7)}_{\alpha_0\alpha_1}}`
`\chi_{\alpha_0\alpha_1} d\mathbb{A}_{\alpha_0}\wedge d\mathbb{B}_{\alpha_0}\wedge`
`d\mathbb{C}_{\alpha_0}`. -/
def extraTerm1 {ι : Type*} [Fintype ι] {U : ι → Opens X}
    (P : DualPolyhedralComplex I U) (φ : DB3Cocycle I U) (A B C : DB2Cocycle I U) : ℂ :=
  -(1 / (2 * Real.pi * Complex.I)) *
    ∑ α : Fin 2 → ι,
      P.chainInt 1 α
        (cWedge
          (cWedge
            (cWedge (φ.oneForm α) (mextDerivₗ I 1 (restrict0To U α 0 (A.conn ![α 0]))))
            (mextDerivₗ I 1 (restrict0To U α 0 (B.conn ![α 0]))))
          (mextDerivₗ I 1 (restrict0To U α 0 (C.conn ![α 0]))))

/-- Second extra curvature-coupling term in `\eqref{mnb}` (`main.tex` L1585):
`+\frac{1}{2\pi\sqrt{-1}}\sum_{\alpha_0,\alpha_1,\alpha_2\in I}`
`\int_{\mathfrak{P}^{(6)}_{\alpha_0\alpha_1\alpha_2}} \tau_{\alpha_0\alpha_1\alpha_2}`
`d\mathbb{A}_{\alpha_0}\wedge d\mathbb{B}_{\alpha_0}\wedge d\mathbb{C}_{\alpha_0}`. -/
def extraTerm2 {ι : Type*} [Fintype ι] {U : ι → Opens X}
    (P : DualPolyhedralComplex I U) (φ : DB3Cocycle I U) (A B C : DB2Cocycle I U) : ℂ :=
  (1 / (2 * Real.pi * Complex.I)) *
    ∑ α : Fin 3 → ι,
      P.chainInt 2 α
        (cWedge
          (cWedge
            (cWedge (φ.zeroForm α) (mextDerivₗ I 1 (restrict0To U α 0 (A.conn ![α 0]))))
            (mextDerivₗ I 1 (restrict0To U α 0 (B.conn ![α 0]))))
          (mextDerivₗ I 1 (restrict0To U α 0 (C.conn ![α 0]))))

private lemma mextDerivₗ_large_local_conn {ι : Type*} {U : ι → Opens X}
    (D : DB2Cocycle I U) (d : LocalCechForm I U 0 0) (z : (Fin 2 → ι) → ℤ)
    (α : Fin 1 → ι) :
    mextDerivₗ I 1 ((largeGaugeTransform (localGaugeTransform D d) z).conn α) =
      mextDerivₗ I 1 (D.conn α) := by
  rw [largeGaugeTransform_conn, localGaugeTransform_conn, map_add, mextDerivₗ_mextDerivₗ, add_zero]

/-- Exact local and large gauge invariance of `extraTerm1` (`main.tex` L1584–1587). -/
theorem extraTerm1_gaugeInvariant {ι : Type*} [Fintype ι] {U : ι → Opens X}
    (P : DualPolyhedralComplex I U) (φ : DB3Cocycle I U) (A B C : DB2Cocycle I U)
    (a b c : LocalCechForm I U 0 0) (zA zB zC : (Fin 2 → ι) → ℤ) :
    extraTerm1 P φ
        (largeGaugeTransform (localGaugeTransform A a) zA)
        (largeGaugeTransform (localGaugeTransform B b) zB)
        (largeGaugeTransform (localGaugeTransform C c) zC) =
      extraTerm1 P φ A B C := by
  dsimp only [extraTerm1]
  simp only [mextDerivₗ_restrict0To, mextDerivₗ_large_local_conn]

/-- Exact local and large gauge invariance of `extraTerm2` (`main.tex` L1585–1587). -/
theorem extraTerm2_gaugeInvariant {ι : Type*} [Fintype ι] {U : ι → Opens X}
    (P : DualPolyhedralComplex I U) (φ : DB3Cocycle I U) (A B C : DB2Cocycle I U)
    (a b c : LocalCechForm I U 0 0) (zA zB zC : (Fin 2 → ι) → ℤ) :
    extraTerm2 P φ
        (largeGaugeTransform (localGaugeTransform A a) zA)
        (largeGaugeTransform (localGaugeTransform B b) zB)
        (largeGaugeTransform (localGaugeTransform C c) zC) =
      extraTerm2 P φ A B C := by
  dsimp only [extraTerm2]
  simp only [mextDerivₗ_restrict0To, mextDerivₗ_large_local_conn]

end LargeGaugeAAndExtraTerms

/-! ### Concrete non-degenerate instantiation on `ℝ⁷ × S¹` (`main.tex` L1465–1562) -/

section ConcreteNonDegenerateInstantiation

/-- Model tangent space `ℝ⁷ × ℝ¹` for the $8$-manifold `ℝ⁷ × S¹`. -/
abbrev Model8 := EuclideanSpace ℝ (Fin 7) × EuclideanSpace ℝ (Fin 1)

/-- Model space `ModelProd ℝ⁷ ℝ¹` for the charted product manifold `ℝ⁷ × S¹`. -/
abbrev ModelSpace8 := ModelProd (EuclideanSpace ℝ (Fin 7)) (EuclideanSpace ℝ (Fin 1))

/-- Model with corners for the $8$-manifold `ℝ⁷ × S¹`. -/
abbrev modelI8 : ModelWithCorners ℝ Model8 ModelSpace8 :=
  (𝓘(ℝ, EuclideanSpace ℝ (Fin 7))).prod (𝓡 1)

/-- Concrete $8$-dimensional product manifold `ℝ⁷ × S¹`. -/
abbrev Base8 := EuclideanSpace ℝ (Fin 7) × Circle

private def basePt8 : Base8 := (0, 1)

/-- Two-chart open cover of `ℝ⁷ × S¹`. -/
def openCover8 : Fin 2 → Opens Base8
  | 0 => ⟨{x : Base8 | x.1 0 < 1},
      isOpen_lt ((PiLp.continuous_apply 2 (fun _ : Fin 7 ↦ ℝ) 0).comp continuous_fst)
        continuous_const⟩
  | 1 => ⟨{x : Base8 | -1 < x.1 0},
      isOpen_lt continuous_const
        ((PiLp.continuous_apply 2 (fun _ : Fin 7 ↦ ℝ) 0).comp continuous_fst)⟩

lemma openCover8_isOpenCover : IsOpenCover openCover8 := by
  rw [isOpenCover_iff]
  intro x
  by_cases hx : x.1 0 < 1
  · exact ⟨0, hx⟩
  · exact ⟨1, by change -1 < x.1 0; linarith⟩

private lemma basePt8_mem_interOpen8 {p : ℕ} (α : Fin (p + 1) → Fin 2) :
    basePt8 ∈ interOpen openCover8 α := by
  rw [mem_interOpen_iff]
  intro j
  generalize hv : α j = v
  fin_cases v
  · change (0 : EuclideanSpace ℝ (Fin 7)) 0 < 1
    simp
  · change -1 < (0 : EuclideanSpace ℝ (Fin 7)) 0
    simp

private def exampleTrans : LocalCechForm modelI8 openCover8 1 0 := fun α ↦
  if α = ![0, 0] then constOpenForm (interOpen openCover8 α) (2 * Real.pi * Complex.I) else 0

/-- Concrete non-trivial `DB2Cocycle` on `ℝ⁷ × S¹`. -/
def exampleDB2Cocycle : DB2Cocycle modelI8 openCover8 where
  conn _ := 0
  trans := exampleTrans
  cocyc := cechDelta openCover8 exampleTrans
  d_trans α := by
    dsimp only [exampleTrans]
    split_ifs <;> simp [mextDerivₗ_constOpenForm, cechDelta_apply]
  delta_trans := rfl
  delta_cocyc := cechDelta_cechDelta openCover8 exampleTrans
  cocyc_integral α := (isTwoPiIValued_iff _).mpr fun x ↦ by
    rw [cechDelta_eval_three]
    have term_val (β : Fin 2 → Fin 2) (y : interOpen openCover8 β) :
        ∃ k : ℤ, (exampleTrans β).1 y 0 = 2 * Real.pi * Complex.I * (k : ℂ) := by
      dsimp only [exampleTrans]
      split_ifs
      · exact ⟨1, by rw [constOpenForm_apply]; push_cast; ring⟩
      · exact ⟨0, by simp⟩
    obtain ⟨k0, hk0⟩ := term_val ![α 1, α 2] ⟨x.1, interOpen_le_two openCover8 α 1 2 x.2⟩
    obtain ⟨k1, hk1⟩ := term_val ![α 0, α 2] ⟨x.1, interOpen_le_two openCover8 α 0 2 x.2⟩
    obtain ⟨k2, hk2⟩ := term_val ![α 0, α 1] ⟨x.1, interOpen_le_two openCover8 α 0 1 x.2⟩
    refine ⟨k0 - k1 + k2, ?_⟩
    change (exampleTrans ![α 1, α 2]).1 ⟨x.1, interOpen_le_two openCover8 α 1 2 x.2⟩ 0 -
        (exampleTrans ![α 0, α 2]).1 ⟨x.1, interOpen_le_two openCover8 α 0 2 x.2⟩ 0 +
        (exampleTrans ![α 0, α 1]).1 ⟨x.1, interOpen_le_two openCover8 α 0 1 x.2⟩ 0 = _
    rw [hk0, hk1, hk2]; push_cast; ring

/-- Concrete `DB3Cocycle` on `ℝ⁷ × S¹`. -/
def exampleDB3Cocycle : DB3Cocycle modelI8 openCover8 where
  oneForm _ := 0
  zeroForm _ := 0
  intCocyc _ := 0
  delta_intCocyc := by ext α; simp [intCechDelta_apply]
  delta_zeroForm := by
    intro α; apply Subtype.ext; funext x; ext v
    rw [cechDelta_eval_apply, constOpenForm_apply]
    simp only [Int.cast_zero, mul_zero, neg_zero]
    exact Finset.sum_eq_zero fun i _ ↦ mul_eq_zero_of_right _ rfl
  delta_oneForm α := by
    apply Subtype.ext; funext x; ext v
    rw [cechDelta_eval_apply]
    simp only [map_zero, neg_zero]
    exact (Finset.sum_eq_zero fun i _ ↦ mul_eq_zero_of_right _ rfl).trans rfl

private def idx01 : Fin 9 → Fin 2 := fun k ↦ if k = Fin.last 8 then 1 else 0
private def idx00 : Fin 9 → Fin 2 := fun _ ↦ 0
private def idx01_8 : Fin 8 → Fin 2 := fun k ↦ if k = Fin.last 7 then 1 else 0
private def idx00_8 : Fin 8 → Fin 2 := fun _ ↦ 0

private lemma idx01_ne_idx00 : idx01 ≠ idx00 := fun h ↦ by
  have h8 : idx01 (Fin.last 8) = idx00 (Fin.last 8) := congrFun h (Fin.last 8)
  simp [idx01, idx00] at h8

private def exampleChainInt : (p : ℕ) → (α : Fin (p + 1) → Fin 2) →
    SmoothForm modelI8 (interOpen openCover8 α) ℂ (8 - p) →ₗ[ℂ] ℂ
  | 8, α =>
    { toFun := fun φ ↦
        ((if α = idx01 then (1 : ℂ) else 0) - (if α = idx00 then 1 else 0)) *
          φ.1 ⟨basePt8, basePt8_mem_interOpen8 α⟩ 0
      map_add' := fun φ₁ φ₂ ↦ by
        simp only [SmoothForm.add_toRoughForm, Pi.add_apply, ContinuousAlternatingMap.add_apply,
          mul_add]
      map_smul' := fun c φ ↦ by
        simp only [SmoothForm.smul_toRoughForm, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
          smul_eq_mul, RingHom.id_apply]
        ring }
  | _, _ => 0

private lemma exampleChainInt_eq_zero {p : ℕ} (hp : p ≠ 8) (α : Fin (p + 1) → Fin 2) :
    exampleChainInt p α = 0 := by
  rcases p with _ | _ | _ | _ | _ | _ | _ | _ | _ | p <;> first | rfl | exact absurd rfl hp

private lemma exampleChainInt_eight_apply (α : Fin 9 → Fin 2)
    (φ : SmoothForm modelI8 (interOpen openCover8 α) ℂ 0) :
    exampleChainInt 8 α φ =
      ((if α = idx01 then (1 : ℂ) else 0) - (if α = idx00 then 1 else 0)) *
        φ.1 ⟨basePt8, basePt8_mem_interOpen8 α⟩ 0 := rfl

private lemma eval_form_eq_of_idx_eq {p : ℕ}
    (φ : LocalCechForm modelI8 openCover8 p 0) {α β : Fin (p + 1) → Fin 2} (h : α = β)
    (hα : basePt8 ∈ interOpen openCover8 α) (hβ : basePt8 ∈ interOpen openCover8 β) :
    (φ α).1 ⟨basePt8, hα⟩ 0 = (φ β).1 ⟨basePt8, hβ⟩ 0 := by
  subst h; rfl

/-- Concrete `DualPolyhedralComplex` on `ℝ⁷ × S¹`. -/
def exampleDualPolyhedralComplex :
    DualPolyhedralComplex modelI8 openCover8 where
  chainInt := exampleChainInt
  stokes_cech p hp φ := by
    have hp8 : p ≠ 8 := by omega
    have hlhs :
        (∑ α : Fin (p + 1) → Fin 2,
          exampleChainInt p α
            ((by omega : 7 - p + 1 = 8 - p) ▸ mextDerivₗ _ (7 - p) (φ α))) = 0 :=
      Finset.sum_eq_zero fun α _ ↦ by simp [exampleChainInt_eq_zero hp8]
    rw [hlhs]
    by_cases hp7 : p = 7
    · subst hp7
      have hrhs_term : ∀ β : Fin 9 → Fin 2,
          exampleChainInt 8 β ((by omega : 7 - 7 = 8 - 8) ▸ cechDelta openCover8 φ β) =
            ((if β = idx01 then (1 : ℂ) else 0) - (if β = idx00 then (1 : ℂ) else 0)) *
              (cechDelta openCover8 φ β).1 ⟨basePt8, basePt8_mem_interOpen8 β⟩ 0 := fun β ↦ rfl
      simp_rw [hrhs_term]
      rw [Finset.sum_eq_add idx01 idx00 idx01_ne_idx00
        (fun β _ ⟨hne1, hne0⟩ ↦ by simp [hne1, hne0])
        (fun h ↦ absurd (Finset.mem_univ _) h)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte, idx01_ne_idx00, idx01_ne_idx00.symm, sub_zero, zero_sub,
        one_mul, neg_one_mul]
      let x1 : interOpen openCover8 idx01 := ⟨basePt8, basePt8_mem_interOpen8 idx01⟩
      let x0 : interOpen openCover8 idx00 := ⟨basePt8, basePt8_mem_interOpen8 idx00⟩
      have hδ1 :
          (cechDelta openCover8 φ idx01).1 x1 0 =
            (φ idx00_8).1 ⟨x1.1, basePt8_mem_interOpen8 idx00_8⟩ 0 := by
        refine (cechDelta_eval_apply openCover8 φ idx01 x1 0).trans ?_
        rw [Fin.sum_univ_castSucc]
        have hlast_eq : idx01 ∘ Fin.succAbove (Fin.last (7 + 1)) = idx00_8 := by
          ext j
          simp only [Function.comp_apply, idx01, idx00_8, Fin.succAbove_last]
          have hne : j.castSucc ≠ Fin.last 8 := fun h ↦ by
            have := congrArg Fin.val h; simp at this; omega
          simp only [hne, ↓reduceIte]
        have hcast_eq : ∀ i : Fin 8, idx01 ∘ Fin.succAbove i.castSucc = idx01_8 := by
          intro i; ext j
          simp only [Function.comp_apply, idx01, idx01_8]
          by_cases hj : j = Fin.last 7
          · subst hj
            have hle : i.castSucc ≤ (Fin.last 7).castSucc := by
              change i.val ≤ 7; omega
            rw [Fin.succAbove_of_le_castSucc _ _ hle]
            simp
          · have hne : i.castSucc.succAbove j ≠ Fin.last 8 := by
              intro h8
              have : j.castSucc < i.castSucc ∨ ¬ j.castSucc < i.castSucc := em _
              rcases this with hlt | hge
              · rw [Fin.succAbove_of_castSucc_lt _ _ hlt] at h8
                have := congrArg Fin.val h8; simp at this; omega
              · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hge)] at h8
                have hval := congrArg Fin.val h8; simp at hval
                exact hj (Fin.ext (by simp; omega))
            simp only [hne, hj, ↓reduceIte]
        have hterm_last := eval_succAbove_eq φ (Fin.last (7 + 1)) x1
          (basePt8_mem_interOpen8 idx00_8) 0 hlast_eq
        have hconst : ∀ i : Fin 8,
            (φ (idx01 ∘ Fin.succAbove i.castSucc)).1
              ⟨x1.1, interOpen_le_comp openCover8 idx01 (Fin.succAbove i.castSucc) x1.2⟩ 0 =
            (φ idx01_8).1 ⟨x1.1, basePt8_mem_interOpen8 idx01_8⟩ 0 := fun i ↦
          eval_succAbove_eq φ i.castSucc x1 (basePt8_mem_interOpen8 idx01_8) 0 (hcast_eq i)
        have hhead : (∑ i : Fin 8, (-1 : ℂ) ^ (i.castSucc : ℕ) *
            (φ (idx01 ∘ Fin.succAbove i.castSucc)).1
              ⟨x1.1, interOpen_le_comp openCover8 idx01 (Fin.succAbove i.castSucc) x1.2⟩ 0) =
            0 := by
          have hrew := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 8)))
            (s₂ := Finset.univ) rfl fun (i : Fin 8) _ ↦
              congrArg ((-1 : ℂ) ^ (i.castSucc : ℕ) * ·) (hconst i)
          rw [hrew, ← Finset.sum_mul]
          have hsum0 : (∑ i : Fin 8, (-1 : ℂ) ^ (i.castSucc : ℕ)) = 0 := by
            rw [Fin.sum_univ_eight]; norm_num
          rw [hsum0, zero_mul]
        refine (congrArg₂ (· + ·) hhead
          (congrArg ((-1 : ℂ) ^ ((Fin.last (7 + 1) : Fin 9) : ℕ) * ·) hterm_last)).trans ?_
        have hpow8 : (-1 : ℂ) ^ ((Fin.last (7 + 1) : Fin 9) : ℕ) = 1 := by norm_num
        rw [hpow8, one_mul, zero_add]
        rfl
      have hδ0 :
          (cechDelta openCover8 φ idx00).1 x0 0 =
            (φ idx00_8).1 ⟨x0.1, basePt8_mem_interOpen8 idx00_8⟩ 0 := by
        refine (cechDelta_eval_apply openCover8 φ idx00 x0 0).trans ?_
        have hconst : ∀ i : Fin 9,
            (φ (idx00 ∘ Fin.succAbove i)).1
              ⟨x0.1, interOpen_le_comp openCover8 idx00 (Fin.succAbove i) x0.2⟩ 0 =
            (φ idx00_8).1 ⟨x0.1, basePt8_mem_interOpen8 idx00_8⟩ 0 := fun i ↦
          eval_succAbove_eq φ i x0 (basePt8_mem_interOpen8 idx00_8) 0 (by ext j; rfl)
        have hrew := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 9)))
          (s₂ := Finset.univ) rfl fun (i : Fin 9) _ ↦
            congrArg ((-1 : ℂ) ^ (i : ℕ) * ·) (hconst i)
        refine hrew.trans ?_
        rw [← Finset.sum_mul]
        have hsum1 : (∑ i : Fin 9, (-1 : ℂ) ^ (i : ℕ)) = 1 := by
          rw [Fin.sum_univ_succ, Fin.sum_univ_eight]; norm_num
        rw [hsum1, one_mul]
      change 0 = (cechDelta openCover8 φ idx01).1 x1 0 + -((cechDelta openCover8 φ idx00).1 x0 0)
      rw [hδ1, hδ0]; ring
    · have hp18 : p + 1 ≠ 8 := by omega
      exact (Finset.sum_eq_zero fun β _ ↦ by simp [exampleChainInt_eq_zero hp18]).symm
  zeroChain_int α c φ hφ := by
    obtain ⟨k0, hk0⟩ := hφ ⟨basePt8, basePt8_mem_interOpen8 α⟩
    refine ⟨((if α = idx01 then 1 else 0) - (if α = idx00 then 1 else 0)) * k0, ?_⟩
    rw [exampleChainInt_eight_apply, hk0]
    push_cast; ring

private lemma exampleDualPolyhedralComplex_chainInt (p : ℕ) (α : Fin (p + 1) → Fin 2) :
    exampleDualPolyhedralComplex.chainInt p α = exampleChainInt p α := rfl

private def exampleEta : (Fin 3 → Fin 2) → ℤ := fun α ↦
  if α = ![0, 0, 0] then 1 else 0

/-- Non-trivial Čech $3$-cocycle `θ = δ(exampleEta)` on `openCover8` satisfying
`intCechDelta θ = 0` (`\delta \theta = 0`) and `exampleTheta ![0, 0, 0, 1] = -1`. -/
def exampleTheta : (Fin 4 → Fin 2) → ℤ := intCechDelta exampleEta

lemma exampleTheta_cocyc : intCechDelta exampleTheta = 0 := by
  ext α
  let φ : LocalCechForm modelI8 openCover8 2 0 :=
    fun γ ↦ constOpenForm (interOpen openCover8 γ) (exampleEta γ : ℂ)
  have h1 : cechDelta openCover8 φ =
      fun β ↦ constOpenForm (interOpen openCover8 β) (exampleTheta β : ℂ) :=
    funext fun β ↦ cechDelta_constOpenForm openCover8 exampleEta β
  have h2 := congrFun (cechDelta_cechDelta openCover8 φ) α
  rw [h1, cechDelta_constOpenForm openCover8 exampleTheta α] at h2
  have hev := congrArg
    (fun ψ : SmoothForm modelI8 (interOpen openCover8 α) ℂ 0 ↦
      ψ.1 ⟨basePt8, basePt8_mem_interOpen8 α⟩ 0) h2
  rw [constOpenForm_apply] at hev
  exact Int.cast_eq_zero.mp hev

private lemma exampleChainInt_apply_zero {p : ℕ} (hp : p ≠ 8) (α : Fin (p + 1) → Fin 2)
    (φ : SmoothForm modelI8 (interOpen openCover8 α) ℂ (8 - p)) :
    exampleDualPolyhedralComplex.chainInt p α φ = 0 := by
  rw [exampleDualPolyhedralComplex_chainInt, exampleChainInt_eq_zero hp]; rfl

private lemma exampleTerm0_zero :
    actionABCTerm0 exampleDualPolyhedralComplex exampleTheta
      exampleDB2Cocycle exampleDB2Cocycle exampleDB2Cocycle = 0 := by
  rw [actionABCTerm0_def]
  exact Finset.sum_eq_zero fun α _ ↦ by rw [exampleChainInt_apply_zero (by omega), mul_zero]

private lemma exampleTerm1_zero :
    actionABCTerm1 exampleDualPolyhedralComplex exampleTheta
      exampleDB2Cocycle exampleDB2Cocycle exampleDB2Cocycle = 0 := by
  rw [actionABCTerm1_def]
  rw [Finset.sum_eq_zero fun α _ ↦ by rw [exampleChainInt_apply_zero (by omega), mul_zero],
    neg_zero]

private lemma exampleTerm2_zero :
    actionABCTerm2 exampleDualPolyhedralComplex exampleTheta
      exampleDB2Cocycle exampleDB2Cocycle exampleDB2Cocycle = 0 := by
  rw [actionABCTerm2_def]
  exact Finset.sum_eq_zero fun α _ ↦ by rw [exampleChainInt_apply_zero (by omega), mul_zero]

private lemma exampleTerm3_zero :
    actionABCTerm3 exampleDualPolyhedralComplex exampleTheta
      exampleDB2Cocycle exampleDB2Cocycle exampleDB2Cocycle = 0 := by
  rw [actionABCTerm3_def]
  rw [Finset.sum_eq_zero fun α _ ↦ by rw [exampleChainInt_apply_zero (by omega), mul_zero],
    neg_zero]

private lemma exampleTerm4_zero :
    actionABCTerm4 exampleDualPolyhedralComplex exampleTheta
      exampleDB2Cocycle exampleDB2Cocycle exampleDB2Cocycle = 0 := by
  rw [actionABCTerm4_def]
  exact Finset.sum_eq_zero fun α _ ↦ by rw [exampleChainInt_apply_zero (by omega), mul_zero]

private lemma exampleTheta_0001 : exampleTheta ![0, 0, 0, 1] = -1 := by
  rw [exampleTheta, intCechDelta_apply, Fin.sum_univ_four]
  have e0 : ((![0, 0, 0, 1] : Fin 4 → Fin 2) ∘ Fin.succAbove 0) = ![0, 0, 1] := by
    ext j; fin_cases j <;> rfl
  have e1 : ((![0, 0, 0, 1] : Fin 4 → Fin 2) ∘ Fin.succAbove 1) = ![0, 0, 1] := by
    ext j; fin_cases j <;> rfl
  have e2 : ((![0, 0, 0, 1] : Fin 4 → Fin 2) ∘ Fin.succAbove 2) = ![0, 0, 1] := by
    ext j; fin_cases j <;> rfl
  have e3 : ((![0, 0, 0, 1] : Fin 4 → Fin 2) ∘ Fin.succAbove 3) = ![0, 0, 0] := by
    ext j; fin_cases j <;> rfl
  rw [e0, e1, e2, e3]
  have hne : (![0, 0, 1] : Fin 3 → Fin 2) ≠ ![0, 0, 0] := by decide
  simp [exampleEta, hne]

private lemma exampleTheta_0000 : exampleTheta ![0, 0, 0, 0] = 0 := by
  rw [exampleTheta, intCechDelta_apply, Fin.sum_univ_four]
  have e0 : ((![0, 0, 0, 0] : Fin 4 → Fin 2) ∘ Fin.succAbove 0) = ![0, 0, 0] := by
    ext j; fin_cases j <;> rfl
  have e1 : ((![0, 0, 0, 0] : Fin 4 → Fin 2) ∘ Fin.succAbove 1) = ![0, 0, 0] := by
    ext j; fin_cases j <;> rfl
  have e2 : ((![0, 0, 0, 0] : Fin 4 → Fin 2) ∘ Fin.succAbove 2) = ![0, 0, 0] := by
    ext j; fin_cases j <;> rfl
  have e3 : ((![0, 0, 0, 0] : Fin 4 → Fin 2) ∘ Fin.succAbove 3) = ![0, 0, 0] := by
    ext j; fin_cases j <;> rfl
  rw [e0, e1, e2, e3]
  simp [exampleEta]

private lemma exampleCocyc0_eval :
    (exampleDB2Cocycle.cocyc ![0, 0, 0]).1 ⟨basePt8, basePt8_mem_interOpen8 _⟩ 0 =
      2 * Real.pi * Complex.I := by
  change (cechDelta openCover8 exampleTrans ![0, 0, 0]).1
    ⟨basePt8, basePt8_mem_interOpen8 _⟩ 0 = _
  rw [cechDelta_eval_three]
  have h00 : (exampleTrans ![0, 0]).1 ⟨basePt8, basePt8_mem_interOpen8 _⟩ 0 =
      2 * Real.pi * Complex.I := by
    simp [exampleTrans, constOpenForm_apply]
  change (exampleTrans ![0, 0]).1 ⟨basePt8, basePt8_mem_interOpen8 _⟩ 0 -
      (exampleTrans ![0, 0]).1 ⟨basePt8, basePt8_mem_interOpen8 _⟩ 0 +
      (exampleTrans ![0, 0]).1 ⟨basePt8, basePt8_mem_interOpen8 _⟩ 0 = _
  rw [h00]; ring

private lemma exampleTrans0_eval :
    (exampleDB2Cocycle.trans ![0, 0]).1 ⟨basePt8, basePt8_mem_interOpen8 _⟩ 0 =
      2 * Real.pi * Complex.I := by
  simp [exampleDB2Cocycle, exampleTrans, constOpenForm_apply]

private lemma exampleTerm5_ne (α : Fin 9 → Fin 2) (h1 : α ≠ idx01) :
    (exampleTheta ![α 5, α 6, α 7, α 8] : ℂ) *
      exampleDualPolyhedralComplex.chainInt 8 α
        (cWedge
          (cWedge (restrict2To openCover8 α 3 4 5 (exampleDB2Cocycle.cocyc ![α 3, α 4, α 5]))
            (restrict2To openCover8 α 1 2 3 (exampleDB2Cocycle.cocyc ![α 1, α 2, α 3])))
          (restrict1To openCover8 α 0 1 (exampleDB2Cocycle.trans ![α 0, α 1]))) = 0 := by
  by_cases h0 : α = idx00
  · subst h0
    have ha5678 : ![idx00 5, idx00 6, idx00 7, idx00 8] = ![0, 0, 0, 0] := by
      ext j; fin_cases j <;> rfl
    rw [ha5678, exampleTheta_0000]; simp
  · rw [exampleDualPolyhedralComplex_chainInt, exampleChainInt_eight_apply]
    simp [h1, h0]

private lemma exampleTerm5_idx01 :
    (exampleTheta ![idx01 5, idx01 6, idx01 7, idx01 8] : ℂ) *
      exampleDualPolyhedralComplex.chainInt 8 idx01
        (cWedge
          (cWedge
            (restrict2To openCover8 idx01 3 4 5
              (exampleDB2Cocycle.cocyc ![idx01 3, idx01 4, idx01 5]))
            (restrict2To openCover8 idx01 1 2 3
              (exampleDB2Cocycle.cocyc ![idx01 1, idx01 2, idx01 3])))
          (restrict1To openCover8 idx01 0 1
            (exampleDB2Cocycle.trans ![idx01 0, idx01 1]))) =
    -(2 * Real.pi * Complex.I) ^ 3 := by
  rw [exampleDualPolyhedralComplex_chainInt, exampleChainInt_eight_apply]
  simp only [↓reduceIte, idx01_ne_idx00, sub_zero, one_mul]
  rw [cWedge_zero_eval_zero, cWedge_zero_eval_zero, restrict2To_eval_zero,
    restrict2To_eval_zero, restrict1To_eval_zero]
  have ha5678 : ![idx01 5, idx01 6, idx01 7, idx01 8] = ![0, 0, 0, 1] := by
    ext j; fin_cases j <;> rfl
  have ha345 : ![idx01 3, idx01 4, idx01 5] = ![0, 0, 0] := by ext j; fin_cases j <;> rfl
  have ha123 : ![idx01 1, idx01 2, idx01 3] = ![0, 0, 0] := by ext j; fin_cases j <;> rfl
  have ha01 : ![idx01 0, idx01 1] = ![0, 0] := by ext j; fin_cases j <;> rfl
  rw [ha5678, exampleTheta_0001]
  have h_345 : (exampleDB2Cocycle.cocyc ![idx01 3, idx01 4, idx01 5]).1
      ⟨basePt8, interOpen_le_three openCover8 idx01 3 4 5 (basePt8_mem_interOpen8 idx01)⟩ 0 =
      2 * Real.pi * Complex.I :=
    (eval_form_eq_of_idx_eq exampleDB2Cocycle.cocyc ha345 _ _).trans exampleCocyc0_eval
  have h_123 : (exampleDB2Cocycle.cocyc ![idx01 1, idx01 2, idx01 3]).1
      ⟨basePt8, interOpen_le_three openCover8 idx01 1 2 3 (basePt8_mem_interOpen8 idx01)⟩ 0 =
      2 * Real.pi * Complex.I :=
    (eval_form_eq_of_idx_eq exampleDB2Cocycle.cocyc ha123 _ _).trans exampleCocyc0_eval
  have h_01 : (exampleDB2Cocycle.trans ![idx01 0, idx01 1]).1
      ⟨basePt8, interOpen_le_two openCover8 idx01 0 1 (basePt8_mem_interOpen8 idx01)⟩ 0 =
      2 * Real.pi * Complex.I :=
    (eval_form_eq_of_idx_eq exampleDB2Cocycle.trans ha01 _ _).trans exampleTrans0_eval
  rw [h_345, h_123, h_01]; push_cast; ring

/-- Non-degenerate evaluation of `actionABC` on `ℝ⁷ × S¹` (`\eqref{bjk}`):
`S_{\mathrm{ABC}} = (2\pi\sqrt{-1})^3 \neq 0`. -/
theorem exampleActionABC_eq :
    actionABC exampleDualPolyhedralComplex exampleTheta
        exampleDB2Cocycle exampleDB2Cocycle exampleDB2Cocycle =
      (2 * Real.pi * Complex.I) ^ 3 := by
  rw [actionABC_def, exampleTerm0_zero, exampleTerm1_zero, exampleTerm2_zero,
    exampleTerm3_zero, exampleTerm4_zero, actionABCTerm5_def]
  simp only [zero_add, add_zero]
  rw [Finset.sum_eq_single idx01 (fun α _ hα ↦ exampleTerm5_ne α hα)
    (fun h ↦ absurd (Finset.mem_univ _) h), exampleTerm5_idx01, neg_neg]

theorem exampleActionABC_ne_zero :
    actionABC exampleDualPolyhedralComplex exampleTheta
        exampleDB2Cocycle exampleDB2Cocycle exampleDB2Cocycle ≠ 0 := by
  rw [exampleActionABC_eq]
  exact pow_ne_zero 3 (by simp [Real.pi_ne_zero, Complex.I_ne_zero])

end ConcreteNonDegenerateInstantiation

end Papers.arxiv_2102_05578
end
end
