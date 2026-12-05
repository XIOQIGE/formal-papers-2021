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

public import Papers.arxiv_2102_05578.DeligneCocycles

/-!
# Six-Term Deligne–Beilinson $U(1)$-$ABC$ Action and Gauge Invariance

Formalizes the six-term Deligne–Beilinson $U(1)$-$ABC$ action (`\eqref{bjk}`, `main.tex`
L1498–1562) together with exact local gauge invariance (`actionABC_localGaugeInvariant`) and
large gauge invariance in `\mathcal{C}` and `\mathcal{B}` modulo `(2\pi\sqrt{-1})^3\mathbb{Z}`
(`actionABC_largeGaugeInvariant_C`, `actionABC_largeGaugeInvariant_B`). Large gauge invariance
in `\mathcal{A}`, simultaneous large gauge invariance, the curvature-coupling terms
`\eqref{mnb}`, and the non-degenerate `ℝ⁷ × S¹` instantiation follow in
`Papers.«arxiv-2102.05578».DeligneABCLargeGauge`.

## Main declarations

- Six-term $U(1)$-$ABC$ action (`main.tex` `\eqref{bjk}`, L1554–1562):
  `actionABCTerm0`..`actionABCTerm5`, `actionABC`.
- Local and large gauge transformations on `DB2Cocycle` (`main.tex` L1506, L1521–1530):
  `localGaugeTransform`, `largeGaugeTransform`.
- Exterior derivative, restriction, and Čech–Deligne algebraic lemmas:
  `DB2Cocycle.mextDerivₗ_cocyc`, `cWedge_zeroForm_apply`, `mextDerivₗ_cWedge_0_2_2`,
  `mextDerivₗ_cWedge_0_0_2`, `mextDerivₗ_cWedge_0_0_0`, `mextDerivₗ_cWedge_0_0_1`,
  `mextDerivₗ_cWedge_0_1_2`, `intCechDelta5_eq_zero`, `intCechDelta3_eq`,
  `db2_dConn_eq`, `db2_delta_conn`, `db2_delta_trans`, `db2_delta_cocyc`.
- Gauge invariance theorems (`main.tex` L1504–1551):
  `actionABC_localGaugeInvariant`, `actionABC_largeGaugeInvariant_C`,
  `actionABC_largeGaugeInvariant_B`.

## Source correspondence

- `main.tex` L1502–1562, `\eqref{bjk}`: `actionABCTerm0`..`actionABCTerm5`, `actionABC`,
  `localGaugeTransform`, `largeGaugeTransform`, `actionABC_localGaugeInvariant`,
  `actionABC_largeGaugeInvariant_C`, `actionABC_largeGaugeInvariant_B`.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_05578

open Bundle FiberBundle Module TauCeti SpecialHolonomy Set TopologicalSpace
open scoped ContDiff Manifold Topology

section ABCActionDefs

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- Term `I₀` of the $U(1)$-$ABC$ action (`main.tex` L1502, L1555):
`∑_{\alpha_0,\dots,\alpha_3} ∫_{\mathfrak{P}^{(5)}_{\alpha_0\cdots\alpha_3}}`
`\theta_{\alpha_0\alpha_1\alpha_2\alpha_3} \mathbb{A}_{\alpha_0} \wedge d\mathbb{B}_{\alpha_0}`
`\wedge d\mathbb{C}_{\alpha_0}`. -/
def actionABCTerm0 {ι : Type*} [Fintype ι] {U : ι → Opens X}
    (P : DualPolyhedralComplex I U) (θ : (Fin 4 → ι) → ℤ)
    (A B C : DB2Cocycle I U) : ℂ :=
  ∑ α : Fin 4 → ι,
    (θ α : ℂ) * P.chainInt 3 α
      (cWedge
        (cWedge (restrict0To U α 0 (A.conn ![α 0]))
          (mextDerivₗ I 1 (restrict0To U α 0 (B.conn ![α 0]))))
        (mextDerivₗ I 1 (restrict0To U α 0 (C.conn ![α 0]))))

lemma actionABCTerm0_def {ι : Type*} [Fintype ι] {U : ι → Opens X}
    (P : DualPolyhedralComplex I U) (θ : (Fin 4 → ι) → ℤ)
    (A B C : DB2Cocycle I U) :
    actionABCTerm0 P θ A B C =
      ∑ α : Fin 4 → ι,
        (θ α : ℂ) * P.chainInt 3 α
          (cWedge
            (cWedge (restrict0To U α 0 (A.conn ![α 0]))
              (mextDerivₗ I 1 (restrict0To U α 0 (B.conn ![α 0]))))
            (mextDerivₗ I 1 (restrict0To U α 0 (C.conn ![α 0])))) := by
  rfl

/-- Term `I₁` of the $U(1)$-$ABC$ action (`main.tex` L1519, L1556):
`-∑_{\alpha_0,\dots,\alpha_4} ∫_{\mathfrak{P}^{(4)}_{\alpha_0\cdots\alpha_4}}`
`\theta_{\alpha_1\alpha_2\alpha_3\alpha_4} \Gamma_{\alpha_0\alpha_1}`
`d\mathbb{B}_{\alpha_0} \wedge d\mathbb{C}_{\alpha_0}`. -/
def actionABCTerm1 {ι : Type*} [Fintype ι] {U : ι → Opens X}
    (P : DualPolyhedralComplex I U) (θ : (Fin 4 → ι) → ℤ)
    (A B C : DB2Cocycle I U) : ℂ :=
  -∑ α : Fin 5 → ι,
    (θ ![α 1, α 2, α 3, α 4] : ℂ) * P.chainInt 4 α
      (cWedge
        (cWedge (restrict1To U α 0 1 (A.trans ![α 0, α 1]))
          (mextDerivₗ I 1 (restrict0To U α 0 (B.conn ![α 0]))))
        (mextDerivₗ I 1 (restrict0To U α 0 (C.conn ![α 0]))))

lemma actionABCTerm1_def {ι : Type*} [Fintype ι] {U : ι → Opens X}
    (P : DualPolyhedralComplex I U) (θ : (Fin 4 → ι) → ℤ)
    (A B C : DB2Cocycle I U) :
    actionABCTerm1 P θ A B C =
      -∑ α : Fin 5 → ι,
        (θ ![α 1, α 2, α 3, α 4] : ℂ) * P.chainInt 4 α
          (cWedge
            (cWedge (restrict1To U α 0 1 (A.trans ![α 0, α 1]))
              (mextDerivₗ I 1 (restrict0To U α 0 (B.conn ![α 0]))))
            (mextDerivₗ I 1 (restrict0To U α 0 (C.conn ![α 0])))) := by
  rfl

/-- Term `I₂` of the $U(1)$-$ABC$ action (`main.tex` L1528, L1557):
`∑_{\alpha_0,\dots,\alpha_5} ∫_{\mathfrak{P}^{(3)}_{\alpha_0\cdots\alpha_5}}`
`\theta_{\alpha_2\alpha_3\alpha_4\alpha_5} \Upsilon_{\alpha_0\alpha_1\alpha_2}`
`\mathbb{B}_{\alpha_0} \wedge d\mathbb{C}_{\alpha_0}`. -/
def actionABCTerm2 {ι : Type*} [Fintype ι] {U : ι → Opens X}
    (P : DualPolyhedralComplex I U) (θ : (Fin 4 → ι) → ℤ)
    (A B C : DB2Cocycle I U) : ℂ :=
  ∑ α : Fin 6 → ι,
    (θ ![α 2, α 3, α 4, α 5] : ℂ) * P.chainInt 5 α
      (cWedge
        (cWedge (restrict2To U α 0 1 2 (A.cocyc ![α 0, α 1, α 2]))
          (restrict0To U α 0 (B.conn ![α 0])))
        (mextDerivₗ I 1 (restrict0To U α 0 (C.conn ![α 0]))))

lemma actionABCTerm2_def {ι : Type*} [Fintype ι] {U : ι → Opens X}
    (P : DualPolyhedralComplex I U) (θ : (Fin 4 → ι) → ℤ)
    (A B C : DB2Cocycle I U) :
    actionABCTerm2 P θ A B C =
      ∑ α : Fin 6 → ι,
        (θ ![α 2, α 3, α 4, α 5] : ℂ) * P.chainInt 5 α
          (cWedge
            (cWedge (restrict2To U α 0 1 2 (A.cocyc ![α 0, α 1, α 2]))
              (restrict0To U α 0 (B.conn ![α 0])))
            (mextDerivₗ I 1 (restrict0To U α 0 (C.conn ![α 0])))) := by
  rfl

/-- Term `I₃` of the $U(1)$-$ABC$ action (`main.tex` L1546, L1558):
`-∑_{\alpha_0,\dots,\alpha_6} ∫_{\mathfrak{P}^{(2)}_{\alpha_0\cdots\alpha_6}}`
`\theta_{\alpha_3\alpha_4\alpha_5\alpha_6} \Upsilon_{\alpha_1\alpha_2\alpha_3}`
`\Theta_{\alpha_0\alpha_1} d\mathbb{C}_{\alpha_0}`. -/
def actionABCTerm3 {ι : Type*} [Fintype ι] {U : ι → Opens X}
    (P : DualPolyhedralComplex I U) (θ : (Fin 4 → ι) → ℤ)
    (A B C : DB2Cocycle I U) : ℂ :=
  -∑ α : Fin 7 → ι,
    (θ ![α 3, α 4, α 5, α 6] : ℂ) * P.chainInt 6 α
      (cWedge
        (cWedge (restrict2To U α 1 2 3 (A.cocyc ![α 1, α 2, α 3]))
          (restrict1To U α 0 1 (B.trans ![α 0, α 1])))
        (mextDerivₗ I 1 (restrict0To U α 0 (C.conn ![α 0]))))

lemma actionABCTerm3_def {ι : Type*} [Fintype ι] {U : ι → Opens X}
    (P : DualPolyhedralComplex I U) (θ : (Fin 4 → ι) → ℤ)
    (A B C : DB2Cocycle I U) :
    actionABCTerm3 P θ A B C =
      -∑ α : Fin 7 → ι,
        (θ ![α 3, α 4, α 5, α 6] : ℂ) * P.chainInt 6 α
          (cWedge
            (cWedge (restrict2To U α 1 2 3 (A.cocyc ![α 1, α 2, α 3]))
              (restrict1To U α 0 1 (B.trans ![α 0, α 1])))
            (mextDerivₗ I 1 (restrict0To U α 0 (C.conn ![α 0])))) := by
  rfl

/-- Term `I₄` of the $U(1)$-$ABC$ action (`main.tex` L1547, L1559):
`∑_{\alpha_0,\dots,\alpha_7} ∫_{\mathfrak{P}^{(1)}_{\alpha_0\cdots\alpha_7}}`
`\theta_{\alpha_4\alpha_5\alpha_6\alpha_7} \Upsilon_{\alpha_2\alpha_3\alpha_4}`
`\Lambda_{\alpha_0\alpha_1\alpha_2} \mathbb{C}_{\alpha_0}`. -/
def actionABCTerm4 {ι : Type*} [Fintype ι] {U : ι → Opens X}
    (P : DualPolyhedralComplex I U) (θ : (Fin 4 → ι) → ℤ)
    (A B C : DB2Cocycle I U) : ℂ :=
  ∑ α : Fin 8 → ι,
    (θ ![α 4, α 5, α 6, α 7] : ℂ) * P.chainInt 7 α
      (cWedge
        (cWedge (restrict2To U α 2 3 4 (A.cocyc ![α 2, α 3, α 4]))
          (restrict2To U α 0 1 2 (B.cocyc ![α 0, α 1, α 2])))
        (restrict0To U α 0 (C.conn ![α 0])))

lemma actionABCTerm4_def {ι : Type*} [Fintype ι] {U : ι → Opens X}
    (P : DualPolyhedralComplex I U) (θ : (Fin 4 → ι) → ℤ)
    (A B C : DB2Cocycle I U) :
    actionABCTerm4 P θ A B C =
      ∑ α : Fin 8 → ι,
        (θ ![α 4, α 5, α 6, α 7] : ℂ) * P.chainInt 7 α
          (cWedge
            (cWedge (restrict2To U α 2 3 4 (A.cocyc ![α 2, α 3, α 4]))
              (restrict2To U α 0 1 2 (B.cocyc ![α 0, α 1, α 2])))
            (restrict0To U α 0 (C.conn ![α 0]))) := by
  rfl

/-- Term `I₅` of the $U(1)$-$ABC$ action (`main.tex` L1548–1549, L1560–1561):
`-∑_{\alpha_0,\dots,\alpha_8} ∫_{\mathfrak{P}^{(0)}_{\alpha_0\cdots\alpha_8}}`
`\theta_{\alpha_5\alpha_6\alpha_7\alpha_8} \Upsilon_{\alpha_3\alpha_4\alpha_5}`
`\Lambda_{\alpha_1\alpha_2\alpha_3} \Psi_{\alpha_0\alpha_1}`. -/
def actionABCTerm5 {ι : Type*} [Fintype ι] {U : ι → Opens X}
    (P : DualPolyhedralComplex I U) (θ : (Fin 4 → ι) → ℤ)
    (A B C : DB2Cocycle I U) : ℂ :=
  -∑ α : Fin 9 → ι,
    (θ ![α 5, α 6, α 7, α 8] : ℂ) * P.chainInt 8 α
      (cWedge
        (cWedge (restrict2To U α 3 4 5 (A.cocyc ![α 3, α 4, α 5]))
          (restrict2To U α 1 2 3 (B.cocyc ![α 1, α 2, α 3])))
        (restrict1To U α 0 1 (C.trans ![α 0, α 1])))

lemma actionABCTerm5_def {ι : Type*} [Fintype ι] {U : ι → Opens X}
    (P : DualPolyhedralComplex I U) (θ : (Fin 4 → ι) → ℤ)
    (A B C : DB2Cocycle I U) :
    actionABCTerm5 P θ A B C =
      -∑ α : Fin 9 → ι,
        (θ ![α 5, α 6, α 7, α 8] : ℂ) * P.chainInt 8 α
          (cWedge
            (cWedge (restrict2To U α 3 4 5 (A.cocyc ![α 3, α 4, α 5]))
              (restrict2To U α 1 2 3 (B.cocyc ![α 1, α 2, α 3])))
            (restrict1To U α 0 1 (C.trans ![α 0, α 1]))) := by
  rfl

/-- Six-term gauge-invariant $U(1)$-$ABC$ action `S_{\mathrm{ABC}} = I₀ + I₁ + I₂ + I₃ + I₄ + I₅`
(`main.tex` `\eqref{bjk}`, L1554–1562). -/
def actionABC {ι : Type*} [Fintype ι] {U : ι → Opens X}
    (P : DualPolyhedralComplex I U) (θ : (Fin 4 → ι) → ℤ)
    (A B C : DB2Cocycle I U) : ℂ :=
  actionABCTerm0 P θ A B C + actionABCTerm1 P θ A B C + actionABCTerm2 P θ A B C +
    actionABCTerm3 P θ A B C + actionABCTerm4 P θ A B C + actionABCTerm5 P θ A B C

lemma actionABC_def {ι : Type*} [Fintype ι] {U : ι → Opens X}
    (P : DualPolyhedralComplex I U) (θ : (Fin 4 → ι) → ℤ)
    (A B C : DB2Cocycle I U) :
    actionABC P θ A B C =
      actionABCTerm0 P θ A B C + actionABCTerm1 P θ A B C + actionABCTerm2 P θ A B C +
        actionABCTerm3 P θ A B C + actionABCTerm4 P θ A B C + actionABCTerm5 P θ A B C := by
  rfl

/-- Constant complex `0`-forms are linear in the constant scalar. -/
lemma constOpenForm_smul {W : Opens X} (a b : ℂ) :
    constOpenForm (I := I) W (a * b) = a • constOpenForm (I := I) W b := by
  apply Subtype.ext; funext x; ext v
  rw [constOpenForm_apply, SmoothForm.smul_toRoughForm, Pi.smul_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, constOpenForm_apply]

/-- Local gauge transformation of a Deligne–Beilinson $2$-cocycle (`main.tex` L1506, L1521):
`\mathbb{A}_\alpha \mapsto \mathbb{A}_\alpha + d\mathfrak{a}_\alpha`,
`\Gamma_{\alpha\beta} \mapsto \Gamma_{\alpha\beta} + \mathfrak{a}_\beta - \mathfrak{a}_\alpha`,
`\Upsilon_{\alpha\beta\gamma} \mapsto \Upsilon_{\alpha\beta\gamma}`. -/
def localGaugeTransform {ι : Type*} {U : ι → Opens X} (A : DB2Cocycle I U)
    (a : LocalCechForm I U 0 0) : DB2Cocycle I U where
  conn α := A.conn α + mextDerivₗ I 0 (a α)
  trans α := A.trans α + cechDelta U a α
  cocyc := A.cocyc
  d_trans α := by
    rw [map_add, A.d_trans α, mextDerivₗ_cechDelta]
    exact (congrFun (map_add (cechDelta U) A.conn (fun β ↦ mextDerivₗ I 0 (a β))) α).symm
  delta_trans := by
    change cechDelta U (A.trans + cechDelta U a) = A.cocyc
    rw [map_add, A.delta_trans, cechDelta_cechDelta, add_zero]
  delta_cocyc := A.delta_cocyc
  cocyc_integral := A.cocyc_integral

@[simp]
lemma localGaugeTransform_conn {ι : Type*} {U : ι → Opens X} (A : DB2Cocycle I U)
    (a : LocalCechForm I U 0 0) (α : Fin 1 → ι) :
    (localGaugeTransform A a).conn α = A.conn α + mextDerivₗ I 0 (a α) := by
  rfl

@[simp]
lemma localGaugeTransform_trans {ι : Type*} {U : ι → Opens X} (A : DB2Cocycle I U)
    (a : LocalCechForm I U 0 0) (α : Fin 2 → ι) :
    (localGaugeTransform A a).trans α = A.trans α + cechDelta U a α := by
  rfl

@[simp]
lemma localGaugeTransform_cocyc {ι : Type*} {U : ι → Opens X} (A : DB2Cocycle I U)
    (a : LocalCechForm I U 0 0) :
    (localGaugeTransform A a).cocyc = A.cocyc := by
  rfl

/-- Large gauge transformation of a Deligne–Beilinson $2$-cocycle (`main.tex` L1522, L1530):
`\mathbb{A}_\alpha \mapsto \mathbb{A}_\alpha`,
`\Gamma_{\alpha\beta} \mapsto \Gamma_{\alpha\beta} + z_{\alpha\beta}`,
`\Upsilon_{\alpha\beta\gamma} \mapsto \Upsilon_{\alpha\beta\gamma} + (\delta z)_{\alpha\beta\gamma}`
for an integral $1$-cochain `z_{\alpha\beta} \in 2\pi\sqrt{-1}\mathbb{Z}`. -/
def largeGaugeTransform {ι : Type*} {U : ι → Opens X} (A : DB2Cocycle I U)
    (z : (Fin 2 → ι) → ℤ) : DB2Cocycle I U where
  conn := A.conn
  trans α := A.trans α + constOpenForm (interOpen U α) (2 * Real.pi * Complex.I * (z α : ℂ))
  cocyc α :=
    A.cocyc α + constOpenForm (interOpen U α) (2 * Real.pi * Complex.I * (intCechDelta z α : ℂ))
  d_trans α := by
    rw [map_add, mextDerivₗ_constOpenForm, add_zero, A.d_trans α]
  delta_trans := by
    funext α
    change cechDelta U
        (A.trans + fun β ↦ constOpenForm (interOpen U β) (2 * Real.pi * Complex.I * (z β : ℂ))) α =
      A.cocyc α + constOpenForm (interOpen U α) (2 * Real.pi * Complex.I * (intCechDelta z α : ℂ))
    rw [map_add, Pi.add_apply, A.delta_trans]
    congr 1
    have hsm : (fun β ↦ constOpenForm (I := I) (interOpen U β)
        (2 * Real.pi * Complex.I * (z β : ℂ))) =
        (2 * Real.pi * Complex.I) •
          fun β ↦ constOpenForm (I := I) (interOpen U β) (z β : ℂ) := by
      funext β; exact constOpenForm_smul _ _
    rw [hsm, map_smul, Pi.smul_apply, cechDelta_constOpenForm, ← constOpenForm_smul]
  delta_cocyc := by
    have hz : (fun β ↦ constOpenForm (I := I) (interOpen U β)
        (2 * Real.pi * Complex.I * (intCechDelta z β : ℂ))) =
        cechDelta U (fun γ ↦ constOpenForm (I := I) (interOpen U γ)
          (2 * Real.pi * Complex.I * (z γ : ℂ))) := by
      funext β
      have hsm : (fun γ ↦ constOpenForm (I := I) (interOpen U γ)
          (2 * Real.pi * Complex.I * (z γ : ℂ))) =
          (2 * Real.pi * Complex.I) •
            fun γ ↦ constOpenForm (I := I) (interOpen U γ) (z γ : ℂ) := by
        funext γ; exact constOpenForm_smul _ _
      rw [hsm, map_smul, Pi.smul_apply, cechDelta_constOpenForm, ← constOpenForm_smul]
    change cechDelta U (A.cocyc + _) = 0
    rw [map_add, A.delta_cocyc, zero_add, hz, cechDelta_cechDelta]
  cocyc_integral α := (isTwoPiIValued_iff _).mpr fun x ↦ by
    obtain ⟨k, hk⟩ := (isTwoPiIValued_iff _).mp (A.cocyc_integral α) x
    refine ⟨k + intCechDelta z α, ?_⟩
    simp only [SmoothForm.add_toRoughForm, Pi.add_apply, ContinuousAlternatingMap.add_apply, hk,
      constOpenForm_apply, Int.cast_add]
    ring

@[simp]
lemma largeGaugeTransform_conn {ι : Type*} {U : ι → Opens X} (A : DB2Cocycle I U)
    (z : (Fin 2 → ι) → ℤ) :
    (largeGaugeTransform A z).conn = A.conn := by
  rfl

@[simp]
lemma largeGaugeTransform_trans {ι : Type*} {U : ι → Opens X} (A : DB2Cocycle I U)
    (z : (Fin 2 → ι) → ℤ) (α : Fin 2 → ι) :
    (largeGaugeTransform A z).trans α =
      A.trans α + constOpenForm (interOpen U α) (2 * Real.pi * Complex.I * (z α : ℂ)) := by
  rfl

@[simp]
lemma largeGaugeTransform_cocyc {ι : Type*} {U : ι → Opens X} (A : DB2Cocycle I U)
    (z : (Fin 2 → ι) → ℤ) (α : Fin 3 → ι) :
    (largeGaugeTransform A z).cocyc α =
      A.cocyc α +
        constOpenForm (interOpen U α) (2 * Real.pi * Complex.I * (intCechDelta z α : ℂ)) := by
  rfl

end ABCActionDefs

/-! ### Exterior derivative, restriction, and Čech–Deligne algebraic lemmas -/

section DeligneAlgebraHelpers

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- Exterior derivative of the integral Čech $2$-cocycle `\Upsilon_{\alpha\beta\gamma}` of any
`DB2Cocycle` vanishes identically:
`d\Upsilon = d(\delta\Gamma) = \delta(d\Gamma) = \delta(\delta\mathbb{A}) = 0`. -/
theorem DB2Cocycle.mextDerivₗ_cocyc {ι : Type*} {U : ι → Opens X} (A : DB2Cocycle I U)
    (α : Fin 3 → ι) : mextDerivₗ I 0 (A.cocyc α) = 0 := by
  have h1 := congrArg (mextDerivₗ I 0) (congrFun A.delta_trans α)
  rw [mextDerivₗ_cechDelta] at h1
  have h2 : (fun γ : Fin 2 → ι ↦ mextDerivₗ I 0 (A.trans γ)) = cechDelta U A.conn :=
    funext A.d_trans
  rw [h2, cechDelta_cechDelta, Pi.zero_apply] at h1
  exact h1.symm

private lemma mextDerivₗ_mextDerivₗ {W : Opens X} {k : ℕ} (φ : SmoothForm I W ℂ k) :
    mextDerivₗ I (k + 1) (mextDerivₗ I k φ) = 0 :=
  LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I k) φ

lemma restrict1To_zero {ι : Type*} {U : ι → Opens X} {p k : ℕ}
    (β : Fin (p + 1) → ι) (i j : Fin (p + 1)) :
    restrict1To (I := I) U β i j (0 : SmoothForm I (interOpen U ![β i, β j]) ℂ k) = 0 := by
  apply Subtype.ext; funext x; ext v
  rw [restrict1To_apply]; rfl

lemma restrict2To_zero {ι : Type*} {U : ι → Opens X} {p k : ℕ}
    (β : Fin (p + 1) → ι) (i j l : Fin (p + 1)) :
    restrict2To (I := I) U β i j l (0 : SmoothForm I (interOpen U ![β i, β j, β l]) ℂ k) = 0 := by
  apply Subtype.ext; funext x; ext v
  rw [restrict2To_apply]; rfl

lemma db2_mextDerivₗ_restrict2To_cocyc {ι : Type*} {U : ι → Opens X} (A : DB2Cocycle I U)
    {p : ℕ} (α : Fin (p + 1) → ι) (i j l : Fin (p + 1)) :
    mextDerivₗ I 0 (restrict2To U α i j l (A.cocyc ![α i, α j, α l])) = 0 := by
  rw [mextDerivₗ_restrict2To, A.mextDerivₗ_cocyc, restrict2To_zero]

lemma cWedge_zeroForm_apply {W : Opens X} {k : ℕ}
    (f : SmoothForm I W ℂ 0) (g : SmoothForm I W ℂ k) (x : W)
    (v : Fin (0 + k) → TangentSpace I x) :
    (cWedge f g).1 x v = f.1 x 0 * g.1 x (fun j ↦ v (Fin.natAdd 0 j)) := by
  simp [cWedge_apply, SmoothForm.coe_wedgeWith, RoughForm.wedgeWith_apply', Function.comp_def]

private lemma mextDerivₗ_cWedge_closed_right_apply {W : Opens X} {k l : ℕ}
    (α : SmoothForm I W ℂ k) {β : SmoothForm I W ℂ l} (hβ : mextDerivₗ I l β = 0)
    (x : W) (v : Fin (k + l + 1) → TangentSpace I x) :
    (mextDerivₗ I (k + l) (cWedge α β)).1 x v =
      (cWedge (mextDerivₗ I k α) β).1 x (v ∘ Fin.cast (by omega)) := by
  have h0 : mextDeriv β.1 = 0 := by simpa [mextDerivₗ_apply] using congrArg Subtype.val hβ
  have hz : ∀ w, (0 : TangentSpace I x [⋀^Fin (k + (l + 1))]→L[ℝ] ℂ) w = 0 := fun _ ↦ rfl
  rw [mextDerivₗ_apply, cWedge_apply, SmoothForm.coe_wedgeWith,
    SmoothForm.mextDeriv_wedgeWith_apply, h0, RoughForm.wedgeWith_zero_right]
  simp only [Pi.zero_apply, hz, smul_zero, add_zero, cWedge_apply, SmoothForm.coe_wedgeWith,
    mextDerivₗ_apply]

lemma mextDerivₗ_cWedge_zero_closed_left {W : Opens X} {l : ℕ}
    {α : SmoothForm I W ℂ 0} (hα : mextDerivₗ I 0 α = 0) (β : SmoothForm I W ℂ l) :
    mextDerivₗ I (0 + l) (cWedge α β) = cWedge α (mextDerivₗ I l β) := by
  apply Subtype.ext; funext x; ext v
  have h0 : mextDeriv α.1 = 0 := by simpa [mextDerivₗ_apply] using congrArg Subtype.val hα
  have hz : ∀ w, (0 : TangentSpace I x [⋀^Fin (0 + 1 + l)]→L[ℝ] ℂ) w = 0 := fun _ ↦ rfl
  rw [mextDerivₗ_apply, cWedge_apply, SmoothForm.coe_wedgeWith,
    SmoothForm.mextDeriv_wedgeWith_apply, h0, RoughForm.wedgeWith_zero_left]
  simp only [Pi.zero_apply, hz, zero_add, pow_zero, one_smul, cWedge_apply,
    SmoothForm.coe_wedgeWith, mextDerivₗ_apply]
  congr 1

lemma mextDerivₗ_cWedge_0_2_2 {W : Opens X} (α : SmoothForm I W ℂ 0)
    {β γ : SmoothForm I W ℂ 2} (hβ : mextDerivₗ I 2 β = 0) (hγ : mextDerivₗ I 2 γ = 0) :
    mextDerivₗ I 4 (cWedge (cWedge α β) γ) = cWedge (cWedge (mextDerivₗ I 0 α) β) γ := by
  have h1 : mextDerivₗ I 2 (cWedge α β) = cWedge (mextDerivₗ I 0 α) β := by
    apply Subtype.ext; funext x; ext v; exact mextDerivₗ_cWedge_closed_right_apply α hβ x v
  apply Subtype.ext; funext x; ext v
  simpa [h1] using mextDerivₗ_cWedge_closed_right_apply (cWedge α β) hγ x v

lemma mextDerivₗ_cWedge_0_0_2 {W : Opens X} {α : SmoothForm I W ℂ 0} (β : SmoothForm I W ℂ 0)
    {γ : SmoothForm I W ℂ 2} (hα : mextDerivₗ I 0 α = 0) (hγ : mextDerivₗ I 2 γ = 0) :
    mextDerivₗ I 2 (cWedge (cWedge α β) γ) = cWedge (cWedge α (mextDerivₗ I 0 β)) γ := by
  have h1 : mextDerivₗ I 0 (cWedge α β) = cWedge α (mextDerivₗ I 0 β) :=
    mextDerivₗ_cWedge_zero_closed_left hα β
  apply Subtype.ext; funext x; ext v
  simpa [h1] using mextDerivₗ_cWedge_closed_right_apply (cWedge α β) hγ x v

lemma mextDerivₗ_cWedge_0_1_2 {W : Opens X} {α : SmoothForm I W ℂ 0} (β : SmoothForm I W ℂ 1)
    {γ : SmoothForm I W ℂ 2} (hα : mextDerivₗ I 0 α = 0) (hγ : mextDerivₗ I 2 γ = 0) :
    mextDerivₗ I 3 (cWedge (cWedge α β) γ) = cWedge (cWedge α (mextDerivₗ I 1 β)) γ := by
  have h1 : mextDerivₗ I 1 (cWedge α β) = cWedge α (mextDerivₗ I 1 β) :=
    mextDerivₗ_cWedge_zero_closed_left hα β
  apply Subtype.ext; funext x; ext v
  simpa [h1] using mextDerivₗ_cWedge_closed_right_apply (cWedge α β) hγ x v

lemma mextDerivₗ_cWedge_0_0_0 {W : Opens X} {α β : SmoothForm I W ℂ 0}
    (γ : SmoothForm I W ℂ 0) (hα : mextDerivₗ I 0 α = 0) (hβ : mextDerivₗ I 0 β = 0) :
    mextDerivₗ I 0 (cWedge (cWedge α β) γ) = cWedge (cWedge α β) (mextDerivₗ I 0 γ) := by
  have hαβ : mextDerivₗ I 0 (cWedge α β) = 0 := by
    rw [mextDerivₗ_cWedge_zero_closed_left hα β, hβ, map_zero]
  exact mextDerivₗ_cWedge_zero_closed_left hαβ γ

lemma mextDerivₗ_cWedge_0_0_1 {W : Opens X} {α β : SmoothForm I W ℂ 0}
    (γ : SmoothForm I W ℂ 1) (hα : mextDerivₗ I 0 α = 0) (hβ : mextDerivₗ I 0 β = 0) :
    mextDerivₗ I 1 (cWedge (cWedge α β) γ) = cWedge (cWedge α β) (mextDerivₗ I 1 γ) := by
  have hαβ : mextDerivₗ I 0 (cWedge α β) = 0 := by
    rw [mextDerivₗ_cWedge_zero_closed_left hα β, hβ, map_zero]
  exact mextDerivₗ_cWedge_zero_closed_left hαβ γ

lemma intCechDelta5_eq_zero {ι : Type*} {θ : (Fin 4 → ι) → ℤ}
    (hθ : intCechDelta θ = 0) (γ : Fin 5 → ι) :
    (θ ![γ 1, γ 2, γ 3, γ 4] : ℂ) - (θ ![γ 0, γ 2, γ 3, γ 4] : ℂ) +
    (θ ![γ 0, γ 1, γ 3, γ 4] : ℂ) - (θ ![γ 0, γ 1, γ 2, γ 4] : ℂ) +
    (θ ![γ 0, γ 1, γ 2, γ 3] : ℂ) = 0 := by
  have h4 := congrFun hθ γ
  rw [intCechDelta_apply, Fin.sum_univ_five] at h4
  have e0 : (γ ∘ Fin.succAbove 0) = ![γ 1, γ 2, γ 3, γ 4] := by ext j; fin_cases j <;> rfl
  have e1 : (γ ∘ Fin.succAbove 1) = ![γ 0, γ 2, γ 3, γ 4] := by ext j; fin_cases j <;> rfl
  have e2 : (γ ∘ Fin.succAbove 2) = ![γ 0, γ 1, γ 3, γ 4] := by ext j; fin_cases j <;> rfl
  have e3 : (γ ∘ Fin.succAbove 3) = ![γ 0, γ 1, γ 2, γ 4] := by ext j; fin_cases j <;> rfl
  have e4 : (γ ∘ Fin.succAbove 4) = ![γ 0, γ 1, γ 2, γ 3] := by ext j; fin_cases j <;> rfl
  rw [e0, e1, e2, e3, e4] at h4
  norm_num at h4
  have h4c : ((θ ![γ 1, γ 2, γ 3, γ 4] + -θ ![γ 0, γ 2, γ 3, γ 4] +
      θ ![γ 0, γ 1, γ 3, γ 4] + -θ ![γ 0, γ 1, γ 2, γ 4] +
      θ ![γ 0, γ 1, γ 2, γ 3] : ℤ) : ℂ) = 0 := by exact_mod_cast h4
  push_cast at h4c; linear_combination h4c

lemma intCechDelta5_eq_zero' {ι : Type*} {θ : (Fin 4 → ι) → ℤ}
    (hθ : intCechDelta θ = 0) (a₀ a₁ a₂ a₃ a₄ : ι) :
    (θ ![a₁, a₂, a₃, a₄] : ℂ) - (θ ![a₀, a₂, a₃, a₄] : ℂ) +
    (θ ![a₀, a₁, a₃, a₄] : ℂ) - (θ ![a₀, a₁, a₂, a₄] : ℂ) +
    (θ ![a₀, a₁, a₂, a₃] : ℂ) = 0 :=
  intCechDelta5_eq_zero hθ ![a₀, a₁, a₂, a₃, a₄]

lemma intCechDelta3_eq {ι : Type*} (z : (Fin 2 → ι) → ℤ) (γ : Fin 3 → ι) :
    (intCechDelta z γ : ℂ) =
      (z ![γ 1, γ 2] : ℂ) - (z ![γ 0, γ 2] : ℂ) + (z ![γ 0, γ 1] : ℂ) := by
  rw [intCechDelta_apply, Fin.sum_univ_three]
  have e0 : (γ ∘ Fin.succAbove 0) = ![γ 1, γ 2] := by ext j; fin_cases j <;> rfl
  have e1 : (γ ∘ Fin.succAbove 1) = ![γ 0, γ 2] := by ext j; fin_cases j <;> rfl
  have e2 : (γ ∘ Fin.succAbove 2) = ![γ 0, γ 1] := by ext j; fin_cases j <;> rfl
  rw [e0, e1, e2]
  norm_num; push_cast; ring

lemma intCechDelta3_eq' {ι : Type*} (z : (Fin 2 → ι) → ℤ) (a₀ a₁ a₂ : ι) :
    (intCechDelta z ![a₀, a₁, a₂] : ℂ) =
      (z ![a₁, a₂] : ℂ) - (z ![a₀, a₂] : ℂ) + (z ![a₀, a₁] : ℂ) :=
  intCechDelta3_eq z ![a₀, a₁, a₂]

private lemma smoothForm_sub_eval {W : Opens X} {k : ℕ}
    (φ ψ : SmoothForm I W ℂ k) (x : W) (v : Fin k → TangentSpace I x) :
    (φ - ψ).1 x v = φ.1 x v - ψ.1 x v := by
  rw [sub_eq_add_neg, SmoothForm.add_toRoughForm, SmoothForm.neg_toRoughForm,
    Pi.add_apply, Pi.neg_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.neg_apply, sub_eq_add_neg]

lemma restrict1To_cechDelta {ι : Type*} {U : ι → Opens X} {k : ℕ}
    (a : LocalCechForm I U 0 k) {p : ℕ} (β : Fin (p + 1) → ι) (i j : Fin (p + 1)) :
    restrict1To U β i j (cechDelta U a ![β i, β j]) =
      restrict0To U β j (a ![β j]) - restrict0To U β i (a ![β i]) := by
  apply Subtype.ext; funext x; ext v
  rw [restrict1To_apply, smoothForm_sub_eval, restrict0To_apply, restrict0To_apply]
  exact cechDelta_eval_two U a ![β i, β j] ⟨x.1, interOpen_le_two U β i j x.2⟩ v

lemma db2_dConn_eq {ι : Type*} {U : ι → Opens X} (B : DB2Cocycle I U)
    {p : ℕ} (α : Fin (p + 1) → ι) (i j : Fin (p + 1)) :
    mextDerivₗ I 1 (restrict0To U α j (B.conn ![α j])) =
      mextDerivₗ I 1 (restrict0To U α i (B.conn ![α i])) := by
  have hd2 : mextDerivₗ I 1 (mextDerivₗ I 0 (B.trans ![α i, α j])) = 0 :=
    mextDerivₗ_mextDerivₗ _
  rw [B.d_trans ![α i, α j]] at hd2
  have hres := congrArg (restrict1To U α i j) hd2
  rw [restrict1To_zero, ← mextDerivₗ_restrict1To, restrict1To_cechDelta, map_sub] at hres
  exact sub_eq_zero.mp hres

lemma db2_delta_conn {ι : Type*} {U : ι → Opens X} (C : DB2Cocycle I U)
    {p : ℕ} (β : Fin (p + 1) → ι) (i j : Fin (p + 1)) :
    restrict0To U β j (C.conn ![β j]) - restrict0To U β i (C.conn ![β i]) =
      mextDerivₗ I 0 (restrict1To U β i j (C.trans ![β i, β j])) := by
  rw [mextDerivₗ_restrict1To, C.d_trans ![β i, β j], restrict1To_cechDelta]

lemma db2_delta_trans {ι : Type*} {U : ι → Opens X} (C : DB2Cocycle I U)
    {p : ℕ} (β : Fin (p + 1) → ι) (i j l : Fin (p + 1)) :
    restrict1To U β j l (C.trans ![β j, β l]) -
      restrict1To U β i l (C.trans ![β i, β l]) +
      restrict1To U β i j (C.trans ![β i, β j]) =
      restrict2To U β i j l (C.cocyc ![β i, β j, β l]) := by
  have h42 := congrFun C.delta_trans ![β i, β j, β l]
  apply Subtype.ext; funext x; ext v
  let y : interOpen U ![β i, β j, β l] := ⟨x.1, interOpen_le_three U β i j l x.2⟩
  have hpt := cechDelta_eval_three U C.trans ![β i, β j, β l] y v
  rw [h42] at hpt
  rw [SmoothForm.add_toRoughForm, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    smoothForm_sub_eval, restrict1To_apply, restrict1To_apply, restrict1To_apply,
    restrict2To_apply]
  exact hpt.symm

lemma db2_delta_cocyc {ι : Type*} {U : ι → Opens X} (A : DB2Cocycle I U)
    {p : ℕ} (β : Fin (p + 1) → ι) (i₀ i₁ i₂ i₃ : Fin (p + 1)) :
    restrict2To U β i₁ i₂ i₃ (A.cocyc ![β i₁, β i₂, β i₃]) -
      restrict2To U β i₀ i₂ i₃ (A.cocyc ![β i₀, β i₂, β i₃]) +
      restrict2To U β i₀ i₁ i₃ (A.cocyc ![β i₀, β i₁, β i₃]) -
      restrict2To U β i₀ i₁ i₂ (A.cocyc ![β i₀, β i₁, β i₂]) = 0 := by
  have h4 := congrFun A.delta_cocyc ![β i₀, β i₁, β i₂, β i₃]
  apply Subtype.ext; funext x; ext v
  have hx4 : (x : X) ∈ interOpen U ![β i₀, β i₁, β i₂, β i₃] :=
    mem_interOpen_vecCons (mem_interOpen_iff.mp x.2 i₀)
      (mem_interOpen_vecCons (mem_interOpen_iff.mp x.2 i₁)
        (mem_interOpen_vecCons (mem_interOpen_iff.mp x.2 i₂)
          (mem_interOpen_vecSingle (mem_interOpen_iff.mp x.2 i₃))))
  let y : interOpen U ![β i₀, β i₁, β i₂, β i₃] := ⟨x.1, hx4⟩
  have hpt := cechDelta_eval_four U A.cocyc ![β i₀, β i₁, β i₂, β i₃] y v
  rw [h4] at hpt
  rw [smoothForm_sub_eval, SmoothForm.add_toRoughForm, Pi.add_apply,
    ContinuousAlternatingMap.add_apply, smoothForm_sub_eval,
    restrict2To_apply, restrict2To_apply, restrict2To_apply, restrict2To_apply]
  exact hpt.symm

lemma cWedge_zero_eval_zero {W : Opens X} (f g : SmoothForm I W ℂ 0) (x : W) :
    (cWedge f g).1 x 0 = f.1 x 0 * g.1 x 0 := by
  simpa only [Subsingleton.elim (fun j : Fin 0 ↦ (0 : Fin 0 → TangentSpace I x) (Fin.natAdd 0 j)) 0]
    using cWedge_zeroForm_apply f g x 0

lemma restrict1To_eval_zero {ι : Type*} {U : ι → Opens X} {p : ℕ}
    (β : Fin (p + 1) → ι) (i j : Fin (p + 1))
    (φ : SmoothForm I (interOpen U ![β i, β j]) ℂ 0) (x : interOpen U β) :
    (restrict1To U β i j φ).1 x 0 = φ.1 ⟨x.1, interOpen_le_two U β i j x.2⟩ 0 := by
  rw [restrict1To_apply]; congr 1

lemma restrict2To_eval_zero {ι : Type*} {U : ι → Opens X} {p : ℕ}
    (β : Fin (p + 1) → ι) (i j l : Fin (p + 1))
    (φ : SmoothForm I (interOpen U ![β i, β j, β l]) ℂ 0) (x : interOpen U β) :
    (restrict2To U β i j l φ).1 x 0 = φ.1 ⟨x.1, interOpen_le_three U β i j l x.2⟩ 0 := by
  rw [restrict2To_apply]; congr 1

lemma constOpenForm_eq_smul_one {W : Opens X} (s : ℂ) :
    constOpenForm (I := I) W s = s • constOpenForm (I := I) W 1 := by
  simpa only [mul_one] using constOpenForm_smul (I := I) (W := W) s 1

lemma restrictLocalForm_smul_cWedge_cWedge {ι : Type*} (U : ι → Opens X) {p q k₁ k₂ k₃ : ℕ}
    (α : Fin (p + 1) → ι) (f : Fin (q + 1) → Fin (p + 1)) (s : ℂ)
    (φ₁ : SmoothForm I (interOpen U (α ∘ f)) ℂ k₁)
    (φ₂ : SmoothForm I (interOpen U (α ∘ f)) ℂ k₂)
    (φ₃ : SmoothForm I (interOpen U (α ∘ f)) ℂ k₃) :
    restrictLocalForm U α f (s • cWedge (cWedge φ₁ φ₂) φ₃) =
      s • cWedge (cWedge (restrictLocalForm U α f φ₁) (restrictLocalForm U α f φ₂))
        (restrictLocalForm U α f φ₃) := by
  rw [restrictLocalForm_smul, restrictLocalForm_cWedge, restrictLocalForm_cWedge]

lemma restrictLocalForm_mextDerivₗ_restrict0To {ι : Type*} (U : ι → Opens X) {p q k : ℕ}
    (α : Fin (p + 1) → ι) (f : Fin (q + 1) → Fin (p + 1)) (j : Fin (q + 1))
    (φ : SmoothForm I (interOpen U ![α (f j)]) ℂ k) :
    restrictLocalForm U α f (mextDerivₗ I k (restrict0To U (α ∘ f) j φ)) =
      mextDerivₗ I k (restrict0To U α (f j) φ) := by
  rw [← mextDerivₗ_restrictLocalForm, restrictLocalForm_restrict0To]

lemma cWedge_smul_mid {W : Opens X} {k₁ k₂ k₃ : ℕ} (s : ℂ)
    (a : SmoothForm I W ℂ k₁) (b : SmoothForm I W ℂ k₂) (c : SmoothForm I W ℂ k₃) :
    cWedge (cWedge a (s • b)) c = s • cWedge (cWedge a b) c := by
  rw [map_smul, map_smul, LinearMap.smul_apply]

lemma cWedge_add_left {W : Opens X} {k₁ k₂ k₃ : ℕ}
    (a₁ a₂ : SmoothForm I W ℂ k₁) (b : SmoothForm I W ℂ k₂) (c : SmoothForm I W ℂ k₃) :
    cWedge (cWedge (a₁ + a₂) b) c = cWedge (cWedge a₁ b) c + cWedge (cWedge a₂ b) c := by
  rw [map_add, LinearMap.add_apply, map_add, LinearMap.add_apply]

lemma cWedge_delta4_left {W : Opens X} {k₁ k₂ k₃ : ℕ}
    {a0 a1 a2 a3 : SmoothForm I W ℂ k₁} (h : a0 - a1 + a2 - a3 = 0)
    (b : SmoothForm I W ℂ k₂) (c : SmoothForm I W ℂ k₃) :
    cWedge (cWedge a0 b) c - cWedge (cWedge a1 b) c +
      cWedge (cWedge a2 b) c - cWedge (cWedge a3 b) c = 0 := by
  have h' := congrArg (fun u ↦ cWedge (cWedge u b) c) h
  simpa only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply,
    map_zero, LinearMap.zero_apply] using h'

lemma cWedge_delta4_mid {W : Opens X} {k₁ k₂ k₃ : ℕ}
    (a : SmoothForm I W ℂ k₁) {b0 b1 b2 b3 : SmoothForm I W ℂ k₂}
    (h : b0 - b1 + b2 - b3 = 0) (c : SmoothForm I W ℂ k₃) :
    cWedge (cWedge a b0) c - cWedge (cWedge a b1) c +
      cWedge (cWedge a b2) c - cWedge (cWedge a b3) c = 0 := by
  have h' := congrArg (fun v ↦ cWedge (cWedge a v) c) h
  simpa only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply,
    map_zero, LinearMap.zero_apply] using h'

lemma cWedge_sub_right {W : Opens X} {k₁ k₂ k₃ : ℕ}
    (a : SmoothForm I W ℂ k₁) (b : SmoothForm I W ℂ k₂)
    {c1 c0 d : SmoothForm I W ℂ k₃} (h : c1 - c0 = d) :
    cWedge (cWedge a b) c1 - cWedge (cWedge a b) c0 = cWedge (cWedge a b) d := by
  rw [← h, map_sub]

lemma cWedge_delta3_right {W : Opens X} {k₁ k₂ k₃ : ℕ}
    (a : SmoothForm I W ℂ k₁) (b : SmoothForm I W ℂ k₂)
    {c2 c1 c0 d : SmoothForm I W ℂ k₃} (h : c2 - c1 + c0 = d) :
    cWedge (cWedge a b) c2 - cWedge (cWedge a b) c1 + cWedge (cWedge a b) c0 =
      cWedge (cWedge a b) d := by
  rw [← h, map_add, map_sub]

lemma cechDelta_apply_five_of {ι : Type*} (U : ι → Opens X) {k : ℕ}
    (φ : LocalCechForm I U 3 k) (β : Fin 5 → ι)
    {v0 v1 v2 v3 v4 : SmoothForm I (interOpen U β) ℂ k}
    (h0 : restrictLocalForm U β (Fin.succAbove 0) (φ (β ∘ Fin.succAbove 0)) = v0)
    (h1 : restrictLocalForm U β (Fin.succAbove 1) (φ (β ∘ Fin.succAbove 1)) = v1)
    (h2 : restrictLocalForm U β (Fin.succAbove 2) (φ (β ∘ Fin.succAbove 2)) = v2)
    (h3 : restrictLocalForm U β (Fin.succAbove 3) (φ (β ∘ Fin.succAbove 3)) = v3)
    (h4 : restrictLocalForm U β (Fin.succAbove 4) (φ (β ∘ Fin.succAbove 4)) = v4) :
    cechDelta U φ β = v0 - v1 + v2 - v3 + v4 := by
  subst h0 h1 h2 h3 h4; rw [cechDelta_apply]; exact sum_alt_smul_five _

lemma cechDelta_apply_seven_of {ι : Type*} (U : ι → Opens X) {k : ℕ}
    (φ : LocalCechForm I U 5 k) (β : Fin 7 → ι)
    {v0 v1 v2 v3 v4 v5 v6 : SmoothForm I (interOpen U β) ℂ k}
    (h0 : restrictLocalForm U β (Fin.succAbove 0) (φ (β ∘ Fin.succAbove 0)) = v0)
    (h1 : restrictLocalForm U β (Fin.succAbove 1) (φ (β ∘ Fin.succAbove 1)) = v1)
    (h2 : restrictLocalForm U β (Fin.succAbove 2) (φ (β ∘ Fin.succAbove 2)) = v2)
    (h3 : restrictLocalForm U β (Fin.succAbove 3) (φ (β ∘ Fin.succAbove 3)) = v3)
    (h4 : restrictLocalForm U β (Fin.succAbove 4) (φ (β ∘ Fin.succAbove 4)) = v4)
    (h5 : restrictLocalForm U β (Fin.succAbove 5) (φ (β ∘ Fin.succAbove 5)) = v5)
    (h6 : restrictLocalForm U β (Fin.succAbove 6) (φ (β ∘ Fin.succAbove 6)) = v6) :
    cechDelta U φ β = v0 - v1 + v2 - v3 + v4 - v5 + v6 := by
  subst h0 h1 h2 h3 h4 h5 h6; rw [cechDelta_apply]; exact sum_alt_smul_seven _

lemma cechDelta_apply_eight_of {ι : Type*} (U : ι → Opens X) {k : ℕ}
    (φ : LocalCechForm I U 6 k) (β : Fin 8 → ι)
    {v0 v1 v2 v3 v4 v5 v6 v7 : SmoothForm I (interOpen U β) ℂ k}
    (h0 : restrictLocalForm U β (Fin.succAbove 0) (φ (β ∘ Fin.succAbove 0)) = v0)
    (h1 : restrictLocalForm U β (Fin.succAbove 1) (φ (β ∘ Fin.succAbove 1)) = v1)
    (h2 : restrictLocalForm U β (Fin.succAbove 2) (φ (β ∘ Fin.succAbove 2)) = v2)
    (h3 : restrictLocalForm U β (Fin.succAbove 3) (φ (β ∘ Fin.succAbove 3)) = v3)
    (h4 : restrictLocalForm U β (Fin.succAbove 4) (φ (β ∘ Fin.succAbove 4)) = v4)
    (h5 : restrictLocalForm U β (Fin.succAbove 5) (φ (β ∘ Fin.succAbove 5)) = v5)
    (h6 : restrictLocalForm U β (Fin.succAbove 6) (φ (β ∘ Fin.succAbove 6)) = v6)
    (h7 : restrictLocalForm U β (Fin.succAbove 7) (φ (β ∘ Fin.succAbove 7)) = v7) :
    cechDelta U φ β = v0 - v1 + v2 - v3 + v4 - v5 + v6 - v7 := by
  subst h0 h1 h2 h3 h4 h5 h6 h7; rw [cechDelta_apply]; exact sum_alt_smul_eight _

lemma cechDelta_apply_nine_of {ι : Type*} (U : ι → Opens X) {k : ℕ}
    (φ : LocalCechForm I U 7 k) (β : Fin 9 → ι)
    {v0 v1 v2 v3 v4 v5 v6 v7 v8 : SmoothForm I (interOpen U β) ℂ k}
    (h0 : restrictLocalForm U β (Fin.succAbove 0) (φ (β ∘ Fin.succAbove 0)) = v0)
    (h1 : restrictLocalForm U β (Fin.succAbove 1) (φ (β ∘ Fin.succAbove 1)) = v1)
    (h2 : restrictLocalForm U β (Fin.succAbove 2) (φ (β ∘ Fin.succAbove 2)) = v2)
    (h3 : restrictLocalForm U β (Fin.succAbove 3) (φ (β ∘ Fin.succAbove 3)) = v3)
    (h4 : restrictLocalForm U β (Fin.succAbove 4) (φ (β ∘ Fin.succAbove 4)) = v4)
    (h5 : restrictLocalForm U β (Fin.succAbove 5) (φ (β ∘ Fin.succAbove 5)) = v5)
    (h6 : restrictLocalForm U β (Fin.succAbove 6) (φ (β ∘ Fin.succAbove 6)) = v6)
    (h7 : restrictLocalForm U β (Fin.succAbove 7) (φ (β ∘ Fin.succAbove 7)) = v7)
    (h8 : restrictLocalForm U β (Fin.succAbove 8) (φ (β ∘ Fin.succAbove 8)) = v8) :
    cechDelta U φ β = v0 - v1 + v2 - v3 + v4 - v5 + v6 - v7 + v8 := by
  subst h0 h1 h2 h3 h4 h5 h6 h7 h8; rw [cechDelta_apply]; exact sum_alt_smul_nine _

end DeligneAlgebraHelpers

section CupCechIdentities

lemma cup_cech_5 {M : Type*} [AddCommGroup M] [Module ℂ M]
    {t0 t1 t2 t3 t4 : ℂ} (hθ : t0 - t1 + t2 - t3 + t4 = 0) (v1 v0 : M) :
    t0 • v1 - t1 • v0 + t2 • v0 - t3 • v0 + t4 • v0 = t0 • (v1 - v0) := by
  have ht4 : t4 = -t0 + t1 - t2 + t3 := by linear_combination hθ
  subst ht4; module

lemma cup_cech_7_cocyc {M : Type*} [AddCommGroup M] [Module ℂ M]
    {t0 t1 t2 t3 t4 : ℂ} (hθ : t0 - t1 + t2 - t3 + t4 = 0)
    {w1 v0 v1 v2 v3 : M} (hA : v0 - v1 + v2 - v3 = 0) :
    t0 • w1 - t0 • v1 + t0 • v2 - t1 • v3 + t2 • v3 - t3 • v3 + t4 • v3 =
      t0 • (w1 - v0) := by
  have ht4 : t4 = -t0 + t1 - t2 + t3 := by linear_combination hθ
  have hv3 : v3 = v0 - v1 + v2 := (sub_eq_zero.mp hA).symm
  subst ht4; subst hv3; module

lemma cup_cech_9_double_cocyc {M : Type*} [AddCommGroup M] [Module ℂ M]
    {t0 t1 t2 t3 t4 : ℂ} (hθ : t0 - t1 + t2 - t3 + t4 = 0)
    {w1 b0 b1 b2 b3 a1 a2 a3 : M}
    (hB : b0 - b1 + b2 - b3 = 0) (hA : b3 - a1 + a2 - a3 = 0) :
    t0 • w1 - t0 • b1 + t0 • b2 - t0 • a1 + t0 • a2 - t1 • a3 + t2 • a3 - t3 • a3 + t4 • a3 =
      t0 • (w1 - b0) := by
  have ht4 : t4 = -t0 + t1 - t2 + t3 := by linear_combination hθ
  have ha3 : a3 = b3 - a1 + a2 := (sub_eq_zero.mp hA).symm
  have hb3 : b3 = b0 - b1 + b2 := (sub_eq_zero.mp hB).symm
  subst ht4; subst ha3; subst hb3; module

lemma cup_cech_8_cocyc_diff {M : Type*} [AddCommGroup M] [Module ℂ M]
    {t0 t1 t2 t3 t4 τ z0 z1 z2 : ℂ} (hθ : t0 - t1 + t2 - t3 + t4 = 0)
    {w1 v0 v1 v2 v3 d : M} (hA : v0 - v1 + v2 - v3 = 0) (hd : w1 - v0 = d) :
    t0 • ((τ * z0) • w1) - t0 • ((τ * z1) • v0) + t0 • ((τ * z2) • v1) -
      t0 • ((τ * z2) • v2) + t1 • ((τ * z2) • v3) - t2 • ((τ * z2) • v3) +
      t3 • ((τ * z2) • v3) - t4 • ((τ * z2) • v3) =
      t0 • ((τ * (z0 - z1 + z2)) • v0 + (τ * z0) • d) := by
  have ht4 : t4 = -t0 + t1 - t2 + t3 := by linear_combination hθ
  have hv3 : v3 = v0 - v1 + v2 := (sub_eq_zero.mp hA).symm
  subst hd; subst ht4; subst hv3; module

lemma cup_cech_9_cocyc_trans {M : Type*} [AddCommGroup M] [Module ℂ M]
    {t0 t1 t2 t3 t4 τ z0 z1 z2 : ℂ} (hθ : t0 - t1 + t2 - t3 + t4 = 0)
    {u0 u1 u2 c a1 a2 a3 : M} (hC : u2 - u1 + u0 = c) (hA : u0 - a1 + a2 - a3 = 0) :
    t0 • ((τ * z0) • u2) - t0 • ((τ * z0) • u1) + t0 • ((τ * z1) • u0) -
      t0 • ((τ * z2) • a1) + t0 • ((τ * z2) • a2) - t1 • ((τ * z2) • a3) +
      t2 • ((τ * z2) • a3) - t3 • ((τ * z2) • a3) + t4 • ((τ * z2) • a3) =
      -t0 • ((τ * (z0 - z1 + z2)) • u0) + t0 • ((τ * z0) • c) := by
  have ht4 : t4 = -t0 + t1 - t2 + t3 := by linear_combination hθ
  have ha3 : a3 = u0 - a1 + a2 := (sub_eq_zero.mp hA).symm
  subst hC; subst ht4; subst ha3; module

end CupCechIdentities

/-! ### Exact local gauge invariance and large gauge invariance in `C` and `B` -/

section GaugeInvariance

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

private lemma intCechDelta5_succAbove {ι : Type*} {θ : (Fin 4 → ι) → ℤ}
    (hθ : intCechDelta θ = 0) (γ : Fin 5 → ι) :
    (θ (γ ∘ Fin.succAbove 0) : ℂ) - (θ (γ ∘ Fin.succAbove 1) : ℂ) +
    (θ (γ ∘ Fin.succAbove 2) : ℂ) - (θ (γ ∘ Fin.succAbove 3) : ℂ) +
    (θ (γ ∘ Fin.succAbove 4) : ℂ) = 0 := by
  have h4 := congrFun hθ γ
  rw [intCechDelta_apply, Fin.sum_univ_five] at h4
  norm_num at h4
  have h4c : ((θ (γ ∘ Fin.succAbove 0) + -θ (γ ∘ Fin.succAbove 1) +
      θ (γ ∘ Fin.succAbove 2) + -θ (γ ∘ Fin.succAbove 3) +
      θ (γ ∘ Fin.succAbove 4) : ℤ) : ℂ) = 0 := by exact_mod_cast h4
  push_cast at h4c; linear_combination h4c

private def localGaugeEta01 {ι : Type*} {U : ι → Opens X} (θ : (Fin 4 → ι) → ℤ)
    (B C : DB2Cocycle I U) (a : LocalCechForm I U 0 0) : LocalCechForm I U 3 4 := fun α ↦
  (θ α : ℂ) • cWedge
    (cWedge (restrict0To U α 0 (a ![α 0]))
      (mextDerivₗ I 1 (restrict0To U α 0 (B.conn ![α 0]))))
    (mextDerivₗ I 1 (restrict0To U α 0 (C.conn ![α 0])))

private lemma localGauge_I01_cech {ι : Type*} {U : ι → Opens X}
    {θ : (Fin 4 → ι) → ℤ} (hθ : intCechDelta θ = 0)
    (B C : DB2Cocycle I U) (a : LocalCechForm I U 0 0) (β : Fin 5 → ι) :
    cechDelta U (localGaugeEta01 θ B C a) β =
      (θ ![β 1, β 2, β 3, β 4] : ℂ) • cWedge
        (cWedge (restrict1To U β 0 1 (cechDelta U a ![β 0, β 1]))
          (mextDerivₗ I 1 (restrict0To U β 0 (B.conn ![β 0]))))
        (mextDerivₗ I 1 (restrict0To U β 0 (C.conn ![β 0]))) := by
  have hterm (i : Fin 5) (k0 : Fin 5) (h0 : i.succAbove 0 = k0) :
      restrictLocalForm U β i.succAbove (localGaugeEta01 θ B C a (β ∘ i.succAbove)) =
        (θ (β ∘ i.succAbove) : ℂ) • cWedge
          (cWedge (restrict0To U β k0 (a ![β k0]))
            (mextDerivₗ I 1 (restrict0To U β k0 (B.conn ![β k0]))))
          (mextDerivₗ I 1 (restrict0To U β k0 (C.conn ![β k0]))) := by
    subst h0; dsimp only [localGaugeEta01, Function.comp_apply]
    rw [restrictLocalForm_smul_cWedge_cWedge, restrictLocalForm_restrict0To,
      restrictLocalForm_mextDerivₗ_restrict0To, restrictLocalForm_mextDerivₗ_restrict0To]
  have ht0 := hterm 0 1 rfl
  rw [db2_dConn_eq B β 0 1, db2_dConn_eq C β 0 1] at ht0
  have h0 : (β ∘ Fin.succAbove 0) = ![β 1, β 2, β 3, β 4] := by ext j; fin_cases j <;> rfl
  have hrhs :
      (θ ![β 1, β 2, β 3, β 4] : ℂ) • cWedge
        (cWedge (restrict1To U β 0 1 (cechDelta U a ![β 0, β 1]))
          (mextDerivₗ I 1 (restrict0To U β 0 (B.conn ![β 0]))))
        (mextDerivₗ I 1 (restrict0To U β 0 (C.conn ![β 0]))) =
      (θ (β ∘ Fin.succAbove 0) : ℂ) •
        (cWedge (cWedge (restrict0To U β 1 (a ![β 1]))
            (mextDerivₗ I 1 (restrict0To U β 0 (B.conn ![β 0]))))
          (mextDerivₗ I 1 (restrict0To U β 0 (C.conn ![β 0]))) -
         cWedge (cWedge (restrict0To U β 0 (a ![β 0]))
            (mextDerivₗ I 1 (restrict0To U β 0 (B.conn ![β 0]))))
          (mextDerivₗ I 1 (restrict0To U β 0 (C.conn ![β 0])))) := by
    rw [← h0, restrict1To_cechDelta, map_sub, LinearMap.sub_apply, map_sub, LinearMap.sub_apply]
  exact (cechDelta_apply_five_of U _ β ht0
    (hterm 1 0 rfl) (hterm 2 0 rfl) (hterm 3 0 rfl) (hterm 4 0 rfl)).trans
    ((cup_cech_5 (intCechDelta5_succAbove hθ β) _ _).trans hrhs.symm)

private lemma localGauge_I01 {ι : Type*} [Fintype ι] {U : ι → Opens X}
    (P : DualPolyhedralComplex I U) {θ : (Fin 4 → ι) → ℤ} (hθ : intCechDelta θ = 0)
    (A B C : DB2Cocycle I U) (a : LocalCechForm I U 0 0) :
    actionABCTerm0 P θ (localGaugeTransform A a) B C +
      actionABCTerm1 P θ (localGaugeTransform A a) B C =
    actionABCTerm0 P θ A B C + actionABCTerm1 P θ A B C := by
  have hstokes := P.stokes_cech 3 (by omega) (localGaugeEta01 θ B C a)
  have h_lhs :
      (∑ α : Fin 4 → ι, P.chainInt 3 α ((by omega : 7 - 3 + 1 = 8 - 3) ▸
        mextDerivₗ I (7 - 3) (localGaugeEta01 θ B C a α))) =
      actionABCTerm0 P θ (localGaugeTransform A a) B C - actionABCTerm0 P θ A B C := by
    rw [actionABCTerm0_def, actionABCTerm0_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hdη : mextDerivₗ I 4 (localGaugeEta01 θ B C a α) =
        (θ α : ℂ) • cWedge
          (cWedge (mextDerivₗ I 0 (restrict0To U α 0 (a ![α 0])))
            (mextDerivₗ I 1 (restrict0To U α 0 (B.conn ![α 0]))))
          (mextDerivₗ I 1 (restrict0To U α 0 (C.conn ![α 0]))) := by
      dsimp only [localGaugeEta01]
      rw [SmoothForm.mextDerivₗ_smul,
        mextDerivₗ_cWedge_0_2_2 _ (mextDerivₗ_mextDerivₗ _) (mextDerivₗ_mextDerivₗ _)]
    rw [hdη, map_smul, smul_eq_mul, localGaugeTransform_conn, restrict0To_add,
      ← mextDerivₗ_restrict0To, cWedge_add_left, map_add]; ring
  have h_rhs :
      (∑ β : Fin 5 → ι, P.chainInt 4 β ((by omega : 7 - 3 = 8 - 4) ▸
        cechDelta U (localGaugeEta01 θ B C a) β)) =
      -(actionABCTerm1 P θ (localGaugeTransform A a) B C - actionABCTerm1 P θ A B C) := by
    rw [actionABCTerm1_def, actionABCTerm1_def, neg_sub_neg, neg_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [localGauge_I01_cech hθ B C a β, map_smul, smul_eq_mul, localGaugeTransform_trans,
      restrict1To_add, cWedge_add_left, map_add]; ring
  rw [h_lhs, h_rhs] at hstokes; linear_combination hstokes

private def localGaugeEta23 {ι : Type*} {U : ι → Opens X} (θ : (Fin 4 → ι) → ℤ)
    (A C : DB2Cocycle I U) (b : LocalCechForm I U 0 0) : LocalCechForm I U 5 2 := fun α ↦
  (θ ![α 2, α 3, α 4, α 5] : ℂ) • cWedge
    (cWedge (restrict2To U α 0 1 2 (A.cocyc ![α 0, α 1, α 2]))
      (restrict0To U α 0 (b ![α 0])))
    (mextDerivₗ I 1 (restrict0To U α 0 (C.conn ![α 0])))

private lemma localGauge_I23_cech {ι : Type*} {U : ι → Opens X}
    {θ : (Fin 4 → ι) → ℤ} (hθ : intCechDelta θ = 0)
    (A C : DB2Cocycle I U) (b : LocalCechForm I U 0 0) (β : Fin 7 → ι) :
    cechDelta U (localGaugeEta23 θ A C b) β =
      (θ ![β 3, β 4, β 5, β 6] : ℂ) • cWedge
        (cWedge (restrict2To U β 1 2 3 (A.cocyc ![β 1, β 2, β 3]))
          (restrict1To U β 0 1 (cechDelta U b ![β 0, β 1])))
        (mextDerivₗ I 1 (restrict0To U β 0 (C.conn ![β 0]))) := by
  have hterm (i : Fin 7) (k0 k1 k2 k3 k4 k5 : Fin 7)
      (h0 : i.succAbove 0 = k0) (h1 : i.succAbove 1 = k1) (h2 : i.succAbove 2 = k2)
      (h3 : i.succAbove 3 = k3) (h4 : i.succAbove 4 = k4) (h5 : i.succAbove 5 = k5) :
      restrictLocalForm U β i.succAbove (localGaugeEta23 θ A C b (β ∘ i.succAbove)) =
        (θ ![β k2, β k3, β k4, β k5] : ℂ) • cWedge
          (cWedge (restrict2To U β k0 k1 k2 (A.cocyc ![β k0, β k1, β k2]))
            (restrict0To U β k0 (b ![β k0])))
          (mextDerivₗ I 1 (restrict0To U β k0 (C.conn ![β k0]))) := by
    subst h0 h1 h2 h3 h4 h5; dsimp only [localGaugeEta23, Function.comp_apply]
    rw [restrictLocalForm_smul_cWedge_cWedge, restrictLocalForm_restrict2To,
      restrictLocalForm_restrict0To, restrictLocalForm_mextDerivₗ_restrict0To]
  have ht0 := hterm 0 1 2 3 4 5 6 rfl rfl rfl rfl rfl rfl
  rw [db2_dConn_eq C β 0 1] at ht0
  have hA := cWedge_delta4_left (db2_delta_cocyc A β 0 1 2 3)
    (restrict0To U β 0 (b ![β 0])) (mextDerivₗ I 1 (restrict0To U β 0 (C.conn ![β 0])))
  have hrhs :
      (θ ![β 3, β 4, β 5, β 6] : ℂ) • cWedge
        (cWedge (restrict2To U β 1 2 3 (A.cocyc ![β 1, β 2, β 3]))
          (restrict1To U β 0 1 (cechDelta U b ![β 0, β 1])))
        (mextDerivₗ I 1 (restrict0To U β 0 (C.conn ![β 0]))) =
      (θ ![β 3, β 4, β 5, β 6] : ℂ) •
        (cWedge (cWedge (restrict2To U β 1 2 3 (A.cocyc ![β 1, β 2, β 3]))
            (restrict0To U β 1 (b ![β 1])))
          (mextDerivₗ I 1 (restrict0To U β 0 (C.conn ![β 0]))) -
         cWedge (cWedge (restrict2To U β 1 2 3 (A.cocyc ![β 1, β 2, β 3]))
            (restrict0To U β 0 (b ![β 0])))
          (mextDerivₗ I 1 (restrict0To U β 0 (C.conn ![β 0])))) := by
    rw [restrict1To_cechDelta, map_sub, map_sub, LinearMap.sub_apply]
  exact (cechDelta_apply_seven_of U _ β ht0
    (hterm 1 0 2 3 4 5 6 rfl rfl rfl rfl rfl rfl)
    (hterm 2 0 1 3 4 5 6 rfl rfl rfl rfl rfl rfl)
    (hterm 3 0 1 2 4 5 6 rfl rfl rfl rfl rfl rfl)
    (hterm 4 0 1 2 3 5 6 rfl rfl rfl rfl rfl rfl)
    (hterm 5 0 1 2 3 4 6 rfl rfl rfl rfl rfl rfl)
    (hterm 6 0 1 2 3 4 5 rfl rfl rfl rfl rfl rfl)).trans
    ((cup_cech_7_cocyc (intCechDelta5_eq_zero' hθ (β 2) (β 3) (β 4) (β 5) (β 6)) hA).trans
      hrhs.symm)

private lemma localGauge_I23 {ι : Type*} [Fintype ι] {U : ι → Opens X}
    (P : DualPolyhedralComplex I U) {θ : (Fin 4 → ι) → ℤ} (hθ : intCechDelta θ = 0)
    (A B C : DB2Cocycle I U) (b : LocalCechForm I U 0 0) :
    actionABCTerm2 P θ A (localGaugeTransform B b) C +
      actionABCTerm3 P θ A (localGaugeTransform B b) C =
    actionABCTerm2 P θ A B C + actionABCTerm3 P θ A B C := by
  have hstokes := P.stokes_cech 5 (by omega) (localGaugeEta23 θ A C b)
  have h_lhs :
      (∑ α : Fin 6 → ι, P.chainInt 5 α ((by omega : 7 - 5 + 1 = 8 - 5) ▸
        mextDerivₗ I (7 - 5) (localGaugeEta23 θ A C b α))) =
      actionABCTerm2 P θ A (localGaugeTransform B b) C - actionABCTerm2 P θ A B C := by
    rw [actionABCTerm2_def, actionABCTerm2_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hdη : mextDerivₗ I 2 (localGaugeEta23 θ A C b α) =
        (θ ![α 2, α 3, α 4, α 5] : ℂ) • cWedge
          (cWedge (restrict2To U α 0 1 2 (A.cocyc ![α 0, α 1, α 2]))
            (mextDerivₗ I 0 (restrict0To U α 0 (b ![α 0]))))
          (mextDerivₗ I 1 (restrict0To U α 0 (C.conn ![α 0]))) := by
      dsimp only [localGaugeEta23]
      rw [SmoothForm.mextDerivₗ_smul,
        mextDerivₗ_cWedge_0_0_2 _ (db2_mextDerivₗ_restrict2To_cocyc A α 0 1 2)
          (mextDerivₗ_mextDerivₗ _)]
    rw [hdη, map_smul, smul_eq_mul, localGaugeTransform_conn, restrict0To_add,
      ← mextDerivₗ_restrict0To, map_add, map_add, LinearMap.add_apply, map_add]
    ring
  have h_rhs :
      (∑ β : Fin 7 → ι, P.chainInt 6 β ((by omega : 7 - 5 = 8 - 6) ▸
        cechDelta U (localGaugeEta23 θ A C b) β)) =
      -(actionABCTerm3 P θ A (localGaugeTransform B b) C - actionABCTerm3 P θ A B C) := by
    rw [actionABCTerm3_def, actionABCTerm3_def, neg_sub_neg, neg_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [localGauge_I23_cech hθ A C b β, map_smul, smul_eq_mul, localGaugeTransform_trans,
      restrict1To_add, map_add, map_add, LinearMap.add_apply, map_add]
    ring
  rw [h_lhs, h_rhs] at hstokes; linear_combination hstokes

private def localGaugeEta45 {ι : Type*} {U : ι → Opens X} (θ : (Fin 4 → ι) → ℤ)
    (A B : DB2Cocycle I U) (c : LocalCechForm I U 0 0) : LocalCechForm I U 7 0 := fun α ↦
  (θ ![α 4, α 5, α 6, α 7] : ℂ) • cWedge
    (cWedge (restrict2To U α 2 3 4 (A.cocyc ![α 2, α 3, α 4]))
      (restrict2To U α 0 1 2 (B.cocyc ![α 0, α 1, α 2])))
    (restrict0To U α 0 (c ![α 0]))

private lemma localGauge_I45_cech {ι : Type*} {U : ι → Opens X}
    {θ : (Fin 4 → ι) → ℤ} (hθ : intCechDelta θ = 0)
    (A B : DB2Cocycle I U) (c : LocalCechForm I U 0 0) (β : Fin 9 → ι) :
    cechDelta U (localGaugeEta45 θ A B c) β =
      (θ ![β 5, β 6, β 7, β 8] : ℂ) • cWedge
        (cWedge (restrict2To U β 3 4 5 (A.cocyc ![β 3, β 4, β 5]))
          (restrict2To U β 1 2 3 (B.cocyc ![β 1, β 2, β 3])))
        (restrict1To U β 0 1 (cechDelta U c ![β 0, β 1])) := by
  have hterm (i : Fin 9) (k0 k1 k2 k3 k4 k5 k6 k7 : Fin 9)
      (h0 : i.succAbove 0 = k0) (h1 : i.succAbove 1 = k1) (h2 : i.succAbove 2 = k2)
      (h3 : i.succAbove 3 = k3) (h4 : i.succAbove 4 = k4) (h5 : i.succAbove 5 = k5)
      (h6 : i.succAbove 6 = k6) (h7 : i.succAbove 7 = k7) :
      restrictLocalForm U β i.succAbove (localGaugeEta45 θ A B c (β ∘ i.succAbove)) =
        (θ ![β k4, β k5, β k6, β k7] : ℂ) • cWedge
          (cWedge (restrict2To U β k2 k3 k4 (A.cocyc ![β k2, β k3, β k4]))
            (restrict2To U β k0 k1 k2 (B.cocyc ![β k0, β k1, β k2])))
          (restrict0To U β k0 (c ![β k0])) := by
    subst h0 h1 h2 h3 h4 h5 h6 h7; dsimp only [localGaugeEta45, Function.comp_apply]
    rw [restrictLocalForm_smul_cWedge_cWedge, restrictLocalForm_restrict2To,
      restrictLocalForm_restrict2To, restrictLocalForm_restrict0To]
  have hΛ := cWedge_delta4_mid (restrict2To U β 3 4 5 (A.cocyc ![β 3, β 4, β 5]))
    (db2_delta_cocyc B β 0 1 2 3) (restrict0To U β 0 (c ![β 0]))
  have hΥ := cWedge_delta4_left (db2_delta_cocyc A β 2 3 4 5)
    (restrict2To U β 0 1 2 (B.cocyc ![β 0, β 1, β 2])) (restrict0To U β 0 (c ![β 0]))
  have hrhs :
      (θ ![β 5, β 6, β 7, β 8] : ℂ) • cWedge
        (cWedge (restrict2To U β 3 4 5 (A.cocyc ![β 3, β 4, β 5]))
          (restrict2To U β 1 2 3 (B.cocyc ![β 1, β 2, β 3])))
        (restrict1To U β 0 1 (cechDelta U c ![β 0, β 1])) =
      (θ ![β 5, β 6, β 7, β 8] : ℂ) •
        (cWedge (cWedge (restrict2To U β 3 4 5 (A.cocyc ![β 3, β 4, β 5]))
            (restrict2To U β 1 2 3 (B.cocyc ![β 1, β 2, β 3])))
          (restrict0To U β 1 (c ![β 1])) -
         cWedge (cWedge (restrict2To U β 3 4 5 (A.cocyc ![β 3, β 4, β 5]))
            (restrict2To U β 1 2 3 (B.cocyc ![β 1, β 2, β 3])))
          (restrict0To U β 0 (c ![β 0]))) := by
    rw [restrict1To_cechDelta, map_sub]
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
    ((cup_cech_9_double_cocyc (intCechDelta5_eq_zero' hθ (β 4) (β 5) (β 6) (β 7) (β 8))
      hΛ hΥ).trans hrhs.symm)

private lemma localGauge_I45 {ι : Type*} [Fintype ι] {U : ι → Opens X}
    (P : DualPolyhedralComplex I U) {θ : (Fin 4 → ι) → ℤ} (hθ : intCechDelta θ = 0)
    (A B C : DB2Cocycle I U) (c : LocalCechForm I U 0 0) :
    actionABCTerm4 P θ A B (localGaugeTransform C c) +
      actionABCTerm5 P θ A B (localGaugeTransform C c) =
    actionABCTerm4 P θ A B C + actionABCTerm5 P θ A B C := by
  have hstokes := P.stokes_cech 7 (by omega) (localGaugeEta45 θ A B c)
  have h_lhs :
      (∑ α : Fin 8 → ι, P.chainInt 7 α ((by omega : 7 - 7 + 1 = 8 - 7) ▸
        mextDerivₗ I (7 - 7) (localGaugeEta45 θ A B c α))) =
      actionABCTerm4 P θ A B (localGaugeTransform C c) - actionABCTerm4 P θ A B C := by
    rw [actionABCTerm4_def, actionABCTerm4_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hdη : mextDerivₗ I 0 (localGaugeEta45 θ A B c α) =
        (θ ![α 4, α 5, α 6, α 7] : ℂ) • cWedge
          (cWedge (restrict2To U α 2 3 4 (A.cocyc ![α 2, α 3, α 4]))
            (restrict2To U α 0 1 2 (B.cocyc ![α 0, α 1, α 2])))
          (mextDerivₗ I 0 (restrict0To U α 0 (c ![α 0]))) := by
      dsimp only [localGaugeEta45]
      rw [SmoothForm.mextDerivₗ_smul,
        mextDerivₗ_cWedge_0_0_0 _ (db2_mextDerivₗ_restrict2To_cocyc A α 2 3 4)
          (db2_mextDerivₗ_restrict2To_cocyc B α 0 1 2)]
    rw [hdη, map_smul, smul_eq_mul, localGaugeTransform_conn, restrict0To_add,
      ← mextDerivₗ_restrict0To, map_add, map_add]
    ring
  have h_rhs :
      (∑ β : Fin 9 → ι, P.chainInt 8 β ((by omega : 7 - 7 = 8 - 8) ▸
        cechDelta U (localGaugeEta45 θ A B c) β)) =
      -(actionABCTerm5 P θ A B (localGaugeTransform C c) - actionABCTerm5 P θ A B C) := by
    rw [actionABCTerm5_def, actionABCTerm5_def, neg_sub_neg, neg_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [localGauge_I45_cech hθ A B c β, map_smul, smul_eq_mul, localGaugeTransform_trans,
      restrict1To_add, map_add, map_add]
    ring
  rw [h_lhs, h_rhs] at hstokes; linear_combination hstokes

/-- **Exact local gauge invariance of `actionABC` (`main.tex` L1504–1520, L1551)**:
under `\mathbb{A}_\alpha \mapsto \mathbb{A}_\alpha + d\mathfrak{a}_\alpha`,
`\Gamma_{\alpha\beta} \mapsto \Gamma_{\alpha\beta} + \mathfrak{a}_\beta - \mathfrak{a}_\alpha`
(and similarly for `\mathcal{B}` and `\mathcal{C}`), the six-term action `actionABC` is strictly
invariant. -/
theorem actionABC_localGaugeInvariant {ι : Type*} [Fintype ι] {U : ι → Opens X}
    (P : DualPolyhedralComplex I U) {θ : (Fin 4 → ι) → ℤ} (hθ : intCechDelta θ = 0)
    (A B C : DB2Cocycle I U) (a b c : LocalCechForm I U 0 0) :
    actionABC P θ (localGaugeTransform A a) (localGaugeTransform B b)
        (localGaugeTransform C c) =
      actionABC P θ A B C := by
  let A' := localGaugeTransform A a
  let B' := localGaugeTransform B b
  let C' := localGaugeTransform C c
  have hdB : ∀ α : Fin 1 → ι, mextDerivₗ I 1 (B'.conn α) = mextDerivₗ I 1 (B.conn α) := fun α ↦ by
    rw [localGaugeTransform_conn, map_add, mextDerivₗ_mextDerivₗ, add_zero]
  have hdC : ∀ α : Fin 1 → ι, mextDerivₗ I 1 (C'.conn α) = mextDerivₗ I 1 (C.conn α) := fun α ↦ by
    rw [localGaugeTransform_conn, map_add, mextDerivₗ_mextDerivₗ, add_zero]
  have hstep1 : actionABC P θ A' B' C' = actionABC P θ A' B' C := by
    have h03 : actionABCTerm0 P θ A' B' C' + actionABCTerm1 P θ A' B' C' +
        actionABCTerm2 P θ A' B' C' + actionABCTerm3 P θ A' B' C' =
        actionABCTerm0 P θ A' B' C + actionABCTerm1 P θ A' B' C +
        actionABCTerm2 P θ A' B' C + actionABCTerm3 P θ A' B' C := by
      simp only [actionABCTerm0_def, actionABCTerm1_def, actionABCTerm2_def, actionABCTerm3_def,
        mextDerivₗ_restrict0To, hdC]
    rw [actionABC_def, actionABC_def]; linear_combination h03 + localGauge_I45 P hθ A' B' C c
  have hstep2 : actionABC P θ A' B' C = actionABC P θ A' B C := by
    have h01 : actionABCTerm0 P θ A' B' C + actionABCTerm1 P θ A' B' C +
        actionABCTerm4 P θ A' B' C + actionABCTerm5 P θ A' B' C =
        actionABCTerm0 P θ A' B C + actionABCTerm1 P θ A' B C +
        actionABCTerm4 P θ A' B C + actionABCTerm5 P θ A' B C := by
      simp only [actionABCTerm0_def, actionABCTerm1_def, actionABCTerm4_def, actionABCTerm5_def,
        mextDerivₗ_restrict0To, hdB, B', localGaugeTransform_cocyc]
    rw [actionABC_def, actionABC_def]; linear_combination h01 + localGauge_I23 P hθ A' B C b
  have hstep3 : actionABC P θ A' B C = actionABC P θ A B C := by
    have h25 : actionABCTerm2 P θ A' B C + actionABCTerm3 P θ A' B C +
        actionABCTerm4 P θ A' B C + actionABCTerm5 P θ A' B C =
        actionABCTerm2 P θ A B C + actionABCTerm3 P θ A B C +
        actionABCTerm4 P θ A B C + actionABCTerm5 P θ A B C := by
      simp only [actionABCTerm2_def, actionABCTerm3_def, actionABCTerm4_def, actionABCTerm5_def,
        A', localGaugeTransform_cocyc]
    rw [actionABC_def, actionABC_def]; linear_combination h25 + localGauge_I01 P hθ A B C a
  rw [hstep1, hstep2, hstep3]

/-- **Large gauge invariance in `\mathcal{C}` modulo `(2\pi\sqrt{-1})^3\mathbb{Z}`**:
under `\Psi_{\alpha\beta} \mapsto \Psi_{\alpha\beta} + 2\pi\sqrt{-1} z^C_{\alpha\beta}` and
`\Omega_{\alpha\beta\gamma} \mapsto \Omega_{\alpha\beta\gamma} +`
`2\pi\sqrt{-1}(\delta z^C)_{\alpha\beta\gamma}`,
`actionABC` changes by an integer multiple of `(2\pi\sqrt{-1})^3`. -/
theorem actionABC_largeGaugeInvariant_C {ι : Type*} [Fintype ι] {U : ι → Opens X}
    (P : DualPolyhedralComplex I U) (θ : (Fin 4 → ι) → ℤ)
    (A B C : DB2Cocycle I U) (zC : (Fin 2 → ι) → ℤ) :
    ∃ k : ℤ,
      actionABC P θ A B (largeGaugeTransform C zC) - actionABC P θ A B C =
        (k : ℂ) * (2 * Real.pi * Complex.I) ^ 3 := by
  have hterm : ∀ α : Fin 9 → ι, ∃ kα : ℤ,
      (θ ![α 5, α 6, α 7, α 8] : ℂ) * P.chainInt 8 α
        (cWedge (cWedge (restrict2To U α 3 4 5 (A.cocyc ![α 3, α 4, α 5]))
            (restrict2To U α 1 2 3 (B.cocyc ![α 1, α 2, α 3])))
          (restrict1To U α 0 1 (constOpenForm (interOpen U ![α 0, α 1])
            (2 * Real.pi * Complex.I * (zC ![α 0, α 1] : ℂ))))) =
        (kα : ℂ) * (2 * Real.pi * Complex.I) ^ 3 := by
    intro α
    let φ : SmoothForm I (interOpen U α) ℂ 0 :=
      cWedge (cWedge (restrict2To U α 3 4 5 (A.cocyc ![α 3, α 4, α 5]))
          (restrict2To U α 1 2 3 (B.cocyc ![α 1, α 2, α 3])))
        (restrict1To U α 0 1 (constOpenForm (interOpen U ![α 0, α 1])
          (2 * Real.pi * Complex.I * (zC ![α 0, α 1] : ℂ))))
    obtain ⟨mα, hmα⟩ := P.zeroChain_int α ((2 * Real.pi * Complex.I) ^ 3) φ fun x ↦ by
      obtain ⟨k1, hk1⟩ := (isTwoPiIValued_iff _).mp (A.cocyc_integral ![α 3, α 4, α 5])
        ⟨x.1, interOpen_le_three U α 3 4 5 x.2⟩
      obtain ⟨k2, hk2⟩ := (isTwoPiIValued_iff _).mp (B.cocyc_integral ![α 1, α 2, α 3])
        ⟨x.1, interOpen_le_three U α 1 2 3 x.2⟩
      refine ⟨k1 * k2 * zC ![α 0, α 1], ?_⟩
      dsimp only [φ]
      rw [cWedge_zero_eval_zero, cWedge_zero_eval_zero, restrict2To_eval_zero,
        restrict2To_eval_zero, restrict1To_eval_zero, constOpenForm_apply, hk1, hk2]
      push_cast; ring
    refine ⟨θ ![α 5, α 6, α 7, α 8] * mα, ?_⟩
    change (θ ![α 5, α 6, α 7, α 8] : ℂ) * P.chainInt 8 α φ = _
    rw [hmα]; push_cast; ring
  choose kα hkα using hterm
  refine ⟨-∑ α : Fin 9 → ι, kα α, ?_⟩
  let C' := largeGaugeTransform C zC
  have h04 :
      actionABCTerm0 P θ A B C' + actionABCTerm1 P θ A B C' + actionABCTerm2 P θ A B C' +
        actionABCTerm3 P θ A B C' + actionABCTerm4 P θ A B C' =
      actionABCTerm0 P θ A B C + actionABCTerm1 P θ A B C + actionABCTerm2 P θ A B C +
        actionABCTerm3 P θ A B C + actionABCTerm4 P θ A B C := by
    simp only [actionABCTerm0_def, actionABCTerm1_def, actionABCTerm2_def, actionABCTerm3_def,
      actionABCTerm4_def, C', largeGaugeTransform_conn]
  have hdiff5 : actionABCTerm5 P θ A B C' - actionABCTerm5 P θ A B C =
      (-∑ α : Fin 9 → ι, kα α : ℤ) * (2 * Real.pi * Complex.I) ^ 3 := by
    rw [actionABCTerm5_def, actionABCTerm5_def, neg_sub_neg, ← neg_sub, ← Finset.sum_sub_distrib]
    have hsum :
        (∑ α : Fin 9 → ι,
          ((θ ![α 5, α 6, α 7, α 8] : ℂ) * P.chainInt 8 α
            (cWedge (cWedge (restrict2To U α 3 4 5 (A.cocyc ![α 3, α 4, α 5]))
              (restrict2To U α 1 2 3 (B.cocyc ![α 1, α 2, α 3])))
              (restrict1To U α 0 1 (C'.trans ![α 0, α 1]))) -
           (θ ![α 5, α 6, α 7, α 8] : ℂ) * P.chainInt 8 α
            (cWedge (cWedge (restrict2To U α 3 4 5 (A.cocyc ![α 3, α 4, α 5]))
              (restrict2To U α 1 2 3 (B.cocyc ![α 1, α 2, α 3])))
              (restrict1To U α 0 1 (C.trans ![α 0, α 1]))))) =
        ∑ α : Fin 9 → ι, (kα α : ℂ) * (2 * Real.pi * Complex.I) ^ 3 := by
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [largeGaugeTransform_trans, restrict1To_add, map_add, map_add, ← hkα α]; ring
    rw [hsum]; push_cast; simp [Finset.sum_mul]
  rw [actionABC_def, actionABC_def]; linear_combination h04 + hdiff5

private def largeGaugeBRem6 {ι : Type*} [Fintype ι] {U : ι → Opens X}
    (P : DualPolyhedralComplex I U) (θ : (Fin 4 → ι) → ℤ)
    (A C : DB2Cocycle I U) (zB : (Fin 2 → ι) → ℤ) (β : Fin 8 → ι) : ℂ :=
  (θ ![β 4, β 5, β 6, β 7] : ℂ) *
    P.chainInt 7 β
      (cWedge
        (cWedge (restrict2To U β 2 3 4 (A.cocyc ![β 2, β 3, β 4]))
          (restrict1To U β 1 2
            (constOpenForm (interOpen U ![β 1, β 2])
              (2 * Real.pi * Complex.I * (zB ![β 1, β 2] : ℂ)))))
        (mextDerivₗ I 0 (restrict1To U β 0 1 (C.trans ![β 0, β 1]))))

private def largeGaugeBEta6 {ι : Type*} {U : ι → Opens X} (θ : (Fin 4 → ι) → ℤ)
    (A C : DB2Cocycle I U) (zB : (Fin 2 → ι) → ℤ) : LocalCechForm I U 6 1 := fun α ↦
  (θ ![α 3, α 4, α 5, α 6] : ℂ) • cWedge
    (cWedge (restrict2To U α 1 2 3 (A.cocyc ![α 1, α 2, α 3]))
      (restrict1To U α 0 1 (constOpenForm (interOpen U ![α 0, α 1])
        (2 * Real.pi * Complex.I * (zB ![α 0, α 1] : ℂ)))))
    (restrict0To U α 0 (C.conn ![α 0]))

private lemma largeGaugeB_step6_cech {ι : Type*} {U : ι → Opens X}
    {θ : (Fin 4 → ι) → ℤ} (hθ : intCechDelta θ = 0)
    (A C : DB2Cocycle I U) (zB : (Fin 2 → ι) → ℤ) (β : Fin 8 → ι) :
    cechDelta U (largeGaugeBEta6 θ A C zB) β =
      (θ ![β 4, β 5, β 6, β 7] : ℂ) •
        (cWedge (cWedge (restrict2To U β 2 3 4 (A.cocyc ![β 2, β 3, β 4]))
            (restrict2To U β 0 1 2 (constOpenForm (interOpen U ![β 0, β 1, β 2])
              (2 * Real.pi * Complex.I * (intCechDelta zB ![β 0, β 1, β 2] : ℂ)))))
          (restrict0To U β 0 (C.conn ![β 0])) +
         cWedge (cWedge (restrict2To U β 2 3 4 (A.cocyc ![β 2, β 3, β 4]))
            (restrict1To U β 1 2 (constOpenForm (interOpen U ![β 1, β 2])
              (2 * Real.pi * Complex.I * (zB ![β 1, β 2] : ℂ)))))
          (mextDerivₗ I 0 (restrict1To U β 0 1 (C.trans ![β 0, β 1])))) := by
  let τ : ℂ := 2 * Real.pi * Complex.I
  let oneF := constOpenForm (I := I) (interOpen U β) 1
  have hterm (i : Fin 8) (k0 k1 k2 k3 k4 k5 k6 : Fin 8)
      (h0 : i.succAbove 0 = k0) (h1 : i.succAbove 1 = k1) (h2 : i.succAbove 2 = k2)
      (h3 : i.succAbove 3 = k3) (h4 : i.succAbove 4 = k4) (h5 : i.succAbove 5 = k5)
      (h6 : i.succAbove 6 = k6) :
      restrictLocalForm U β i.succAbove (largeGaugeBEta6 θ A C zB (β ∘ i.succAbove)) =
        (θ ![β k3, β k4, β k5, β k6] : ℂ) • ((τ * (zB ![β k0, β k1] : ℂ)) •
          cWedge (cWedge (restrict2To U β k1 k2 k3 (A.cocyc ![β k1, β k2, β k3])) oneF)
            (restrict0To U β k0 (C.conn ![β k0]))) := by
    subst h0 h1 h2 h3 h4 h5 h6; dsimp only [largeGaugeBEta6, Function.comp_apply]
    rw [restrictLocalForm_smul_cWedge_cWedge, restrictLocalForm_restrict2To,
      restrictLocalForm_restrict1To, restrictLocalForm_restrict0To, restrict1To_constOpenForm,
      constOpenForm_eq_smul_one, cWedge_smul_mid]
  have hΥ := cWedge_delta4_left (db2_delta_cocyc A β 1 2 3 4) oneF
    (restrict0To U β 0 (C.conn ![β 0]))
  have hc_diff := cWedge_sub_right (restrict2To U β 2 3 4 (A.cocyc ![β 2, β 3, β 4])) oneF
    (db2_delta_conn C β 0 1)
  have hrhs :
      (θ ![β 4, β 5, β 6, β 7] : ℂ) •
        (cWedge (cWedge (restrict2To U β 2 3 4 (A.cocyc ![β 2, β 3, β 4]))
            (restrict2To U β 0 1 2 (constOpenForm (interOpen U ![β 0, β 1, β 2])
              (τ * (intCechDelta zB ![β 0, β 1, β 2] : ℂ)))))
          (restrict0To U β 0 (C.conn ![β 0])) +
         cWedge (cWedge (restrict2To U β 2 3 4 (A.cocyc ![β 2, β 3, β 4]))
            (restrict1To U β 1 2 (constOpenForm (interOpen U ![β 1, β 2])
              (τ * (zB ![β 1, β 2] : ℂ)))))
          (mextDerivₗ I 0 (restrict1To U β 0 1 (C.trans ![β 0, β 1])))) =
      (θ ![β 4, β 5, β 6, β 7] : ℂ) •
        ((τ * ((zB ![β 1, β 2] : ℂ) - (zB ![β 0, β 2] : ℂ) + (zB ![β 0, β 1] : ℂ))) •
          cWedge (cWedge (restrict2To U β 2 3 4 (A.cocyc ![β 2, β 3, β 4])) oneF)
            (restrict0To U β 0 (C.conn ![β 0])) +
         (τ * (zB ![β 1, β 2] : ℂ)) •
          cWedge (cWedge (restrict2To U β 2 3 4 (A.cocyc ![β 2, β 3, β 4])) oneF)
            (mextDerivₗ I 0 (restrict1To U β 0 1 (C.trans ![β 0, β 1])))) := by
    rw [restrict2To_constOpenForm, restrict1To_constOpenForm,
      constOpenForm_eq_smul_one (τ * (intCechDelta zB ![β 0, β 1, β 2] : ℂ)),
      constOpenForm_eq_smul_one (τ * (zB ![β 1, β 2] : ℂ)),
      cWedge_smul_mid, cWedge_smul_mid, intCechDelta3_eq']
  exact (cechDelta_apply_eight_of U _ β
    (hterm 0 1 2 3 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl)
    (hterm 1 0 2 3 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl)
    (hterm 2 0 1 3 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl)
    (hterm 3 0 1 2 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl)
    (hterm 4 0 1 2 3 5 6 7 rfl rfl rfl rfl rfl rfl rfl)
    (hterm 5 0 1 2 3 4 6 7 rfl rfl rfl rfl rfl rfl rfl)
    (hterm 6 0 1 2 3 4 5 7 rfl rfl rfl rfl rfl rfl rfl)
    (hterm 7 0 1 2 3 4 5 6 rfl rfl rfl rfl rfl rfl rfl)).trans
    ((cup_cech_8_cocyc_diff (intCechDelta5_eq_zero' hθ (β 3) (β 4) (β 5) (β 6) (β 7))
      hΥ hc_diff).trans hrhs.symm)

private lemma largeGaugeB_step6 {ι : Type*} [Fintype ι] {U : ι → Opens X}
    (P : DualPolyhedralComplex I U) {θ : (Fin 4 → ι) → ℤ} (hθ : intCechDelta θ = 0)
    (A B C : DB2Cocycle I U) (zB : (Fin 2 → ι) → ℤ) :
    (actionABCTerm3 P θ A (largeGaugeTransform B zB) C - actionABCTerm3 P θ A B C) +
      (actionABCTerm4 P θ A (largeGaugeTransform B zB) C - actionABCTerm4 P θ A B C) =
    -(∑ β : Fin 8 → ι, largeGaugeBRem6 P θ A C zB β) := by
  have hstokes := P.stokes_cech 6 (by omega) (largeGaugeBEta6 θ A C zB)
  have hlhs :
      (∑ α : Fin 7 → ι, P.chainInt 6 α ((by omega : 7 - 6 + 1 = 8 - 6) ▸
        mextDerivₗ I (7 - 6) (largeGaugeBEta6 θ A C zB α))) =
      -(actionABCTerm3 P θ A (largeGaugeTransform B zB) C - actionABCTerm3 P θ A B C) := by
    rw [actionABCTerm3_def, actionABCTerm3_def, neg_sub_neg, neg_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hdz : mextDerivₗ I 0 (restrict1To U α 0 1 (constOpenForm (interOpen U ![α 0, α 1])
        (2 * Real.pi * Complex.I * (zB ![α 0, α 1] : ℂ)))) = 0 := by
      rw [restrict1To_constOpenForm, mextDerivₗ_constOpenForm]
    have hdη : mextDerivₗ I 1 (largeGaugeBEta6 θ A C zB α) =
        (θ ![α 3, α 4, α 5, α 6] : ℂ) • cWedge
          (cWedge (restrict2To U α 1 2 3 (A.cocyc ![α 1, α 2, α 3]))
            (restrict1To U α 0 1 (constOpenForm (interOpen U ![α 0, α 1])
              (2 * Real.pi * Complex.I * (zB ![α 0, α 1] : ℂ)))))
          (mextDerivₗ I 1 (restrict0To U α 0 (C.conn ![α 0]))) := by
      dsimp only [largeGaugeBEta6]
      rw [SmoothForm.mextDerivₗ_smul,
        mextDerivₗ_cWedge_0_0_1 _ (db2_mextDerivₗ_restrict2To_cocyc A α 1 2 3) hdz]
    rw [hdη, map_smul, smul_eq_mul, largeGaugeTransform_trans, restrict1To_add,
      map_add, map_add, LinearMap.add_apply, map_add]; ring
  have hrhs :
      (∑ β : Fin 8 → ι, P.chainInt 7 β ((by omega : 7 - 6 = 8 - 7) ▸
        cechDelta U (largeGaugeBEta6 θ A C zB) β)) =
      (actionABCTerm4 P θ A (largeGaugeTransform B zB) C - actionABCTerm4 P θ A B C) +
        ∑ β : Fin 8 → ι, largeGaugeBRem6 P θ A C zB β := by
    rw [actionABCTerm4_def, actionABCTerm4_def, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    dsimp only [largeGaugeBRem6]
    rw [largeGaugeB_step6_cech hθ A C zB β, map_smul, smul_eq_mul, map_add,
      largeGaugeTransform_cocyc, restrict2To_add, map_add, map_add, LinearMap.add_apply, map_add]
    ring
  rw [hlhs, hrhs] at hstokes; linear_combination -hstokes

private def largeGaugeBEta7 {ι : Type*} {U : ι → Opens X} (θ : (Fin 4 → ι) → ℤ)
    (A C : DB2Cocycle I U) (zB : (Fin 2 → ι) → ℤ) : LocalCechForm I U 7 0 := fun α ↦
  (θ ![α 4, α 5, α 6, α 7] : ℂ) • cWedge
    (cWedge (restrict2To U α 2 3 4 (A.cocyc ![α 2, α 3, α 4]))
      (restrict1To U α 1 2 (constOpenForm (interOpen U ![α 1, α 2])
        (2 * Real.pi * Complex.I * (zB ![α 1, α 2] : ℂ)))))
    (restrict1To U α 0 1 (C.trans ![α 0, α 1]))

private lemma largeGaugeB_step7_cech {ι : Type*} {U : ι → Opens X}
    {θ : (Fin 4 → ι) → ℤ} (hθ : intCechDelta θ = 0)
    (A C : DB2Cocycle I U) (zB : (Fin 2 → ι) → ℤ) (β : Fin 9 → ι) :
    cechDelta U (largeGaugeBEta7 θ A C zB) β =
      -(θ ![β 5, β 6, β 7, β 8] : ℂ) • cWedge
        (cWedge (restrict2To U β 3 4 5 (A.cocyc ![β 3, β 4, β 5]))
          (restrict2To U β 1 2 3 (constOpenForm (interOpen U ![β 1, β 2, β 3])
            (2 * Real.pi * Complex.I * (intCechDelta zB ![β 1, β 2, β 3] : ℂ)))))
        (restrict1To U β 0 1 (C.trans ![β 0, β 1])) +
      (θ ![β 5, β 6, β 7, β 8] : ℂ) • cWedge
        (cWedge (restrict2To U β 3 4 5 (A.cocyc ![β 3, β 4, β 5]))
          (restrict1To U β 2 3 (constOpenForm (interOpen U ![β 2, β 3])
            (2 * Real.pi * Complex.I * (zB ![β 2, β 3] : ℂ)))))
        (restrict2To U β 0 1 2 (C.cocyc ![β 0, β 1, β 2])) := by
  let τ : ℂ := 2 * Real.pi * Complex.I
  let oneF := constOpenForm (I := I) (interOpen U β) 1
  have hterm (i : Fin 9) (k0 k1 k2 k3 k4 k5 k6 k7 : Fin 9)
      (h0 : i.succAbove 0 = k0) (h1 : i.succAbove 1 = k1) (h2 : i.succAbove 2 = k2)
      (h3 : i.succAbove 3 = k3) (h4 : i.succAbove 4 = k4) (h5 : i.succAbove 5 = k5)
      (h6 : i.succAbove 6 = k6) (h7 : i.succAbove 7 = k7) :
      restrictLocalForm U β i.succAbove (largeGaugeBEta7 θ A C zB (β ∘ i.succAbove)) =
        (θ ![β k4, β k5, β k6, β k7] : ℂ) • ((τ * (zB ![β k1, β k2] : ℂ)) •
          cWedge (cWedge (restrict2To U β k2 k3 k4 (A.cocyc ![β k2, β k3, β k4])) oneF)
            (restrict1To U β k0 k1 (C.trans ![β k0, β k1]))) := by
    subst h0 h1 h2 h3 h4 h5 h6 h7; dsimp only [largeGaugeBEta7, Function.comp_apply]
    rw [restrictLocalForm_smul_cWedge_cWedge, restrictLocalForm_restrict2To,
      restrictLocalForm_restrict1To, restrictLocalForm_restrict1To, restrict1To_constOpenForm,
      constOpenForm_eq_smul_one, cWedge_smul_mid]
  have hΥ := cWedge_delta4_left (db2_delta_cocyc A β 2 3 4 5) oneF
    (restrict1To U β 0 1 (C.trans ![β 0, β 1]))
  have hC_rel := cWedge_delta3_right (restrict2To U β 3 4 5 (A.cocyc ![β 3, β 4, β 5])) oneF
    (db2_delta_trans C β 0 1 2)
  have hrhs :
      -(θ ![β 5, β 6, β 7, β 8] : ℂ) • cWedge
          (cWedge (restrict2To U β 3 4 5 (A.cocyc ![β 3, β 4, β 5]))
            (restrict2To U β 1 2 3 (constOpenForm (interOpen U ![β 1, β 2, β 3])
              (τ * (intCechDelta zB ![β 1, β 2, β 3] : ℂ)))))
          (restrict1To U β 0 1 (C.trans ![β 0, β 1])) +
        (θ ![β 5, β 6, β 7, β 8] : ℂ) • cWedge
          (cWedge (restrict2To U β 3 4 5 (A.cocyc ![β 3, β 4, β 5]))
            (restrict1To U β 2 3 (constOpenForm (interOpen U ![β 2, β 3])
              (τ * (zB ![β 2, β 3] : ℂ)))))
          (restrict2To U β 0 1 2 (C.cocyc ![β 0, β 1, β 2])) =
      -(θ ![β 5, β 6, β 7, β 8] : ℂ) •
          ((τ * ((zB ![β 2, β 3] : ℂ) - (zB ![β 1, β 3] : ℂ) + (zB ![β 1, β 2] : ℂ))) •
            cWedge (cWedge (restrict2To U β 3 4 5 (A.cocyc ![β 3, β 4, β 5])) oneF)
              (restrict1To U β 0 1 (C.trans ![β 0, β 1]))) +
        (θ ![β 5, β 6, β 7, β 8] : ℂ) •
          ((τ * (zB ![β 2, β 3] : ℂ)) •
            cWedge (cWedge (restrict2To U β 3 4 5 (A.cocyc ![β 3, β 4, β 5])) oneF)
              (restrict2To U β 0 1 2 (C.cocyc ![β 0, β 1, β 2]))) := by
    rw [restrict2To_constOpenForm, restrict1To_constOpenForm,
      constOpenForm_eq_smul_one (τ * (intCechDelta zB ![β 1, β 2, β 3] : ℂ)),
      constOpenForm_eq_smul_one (τ * (zB ![β 2, β 3] : ℂ)),
      cWedge_smul_mid, cWedge_smul_mid, intCechDelta3_eq']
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
    ((cup_cech_9_cocyc_trans (intCechDelta5_eq_zero' hθ (β 4) (β 5) (β 6) (β 7) (β 8))
      hC_rel hΥ).trans hrhs.symm)

private lemma largeGaugeB_step7 {ι : Type*} [Fintype ι] {U : ι → Opens X}
    (P : DualPolyhedralComplex I U) {θ : (Fin 4 → ι) → ℤ} (hθ : intCechDelta θ = 0)
    (A B C : DB2Cocycle I U) (zB : (Fin 2 → ι) → ℤ) :
    ∃ k : ℤ,
      -(∑ β : Fin 8 → ι, largeGaugeBRem6 P θ A C zB β) +
        (actionABCTerm5 P θ A (largeGaugeTransform B zB) C - actionABCTerm5 P θ A B C) =
      (k : ℂ) * (2 * Real.pi * Complex.I) ^ 3 := by
  let τ : ℂ := 2 * Real.pi * Complex.I
  have hstokes := P.stokes_cech 7 (by omega) (largeGaugeBEta7 θ A C zB)
  have hlhs :
      (∑ α : Fin 8 → ι, P.chainInt 7 α ((by omega : 7 - 7 + 1 = 8 - 7) ▸
        mextDerivₗ I (7 - 7) (largeGaugeBEta7 θ A C zB α))) =
      ∑ β : Fin 8 → ι, largeGaugeBRem6 P θ A C zB β := by
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hdz : mextDerivₗ I 0 (restrict1To U α 1 2
        (constOpenForm (interOpen U ![α 1, α 2]) (τ * (zB ![α 1, α 2] : ℂ)))) = 0 := by
      rw [restrict1To_constOpenForm, mextDerivₗ_constOpenForm]
    have hdη : mextDerivₗ I 0 (largeGaugeBEta7 θ A C zB α) =
        (θ ![α 4, α 5, α 6, α 7] : ℂ) • cWedge
          (cWedge (restrict2To U α 2 3 4 (A.cocyc ![α 2, α 3, α 4]))
            (restrict1To U α 1 2
              (constOpenForm (interOpen U ![α 1, α 2]) (τ * (zB ![α 1, α 2] : ℂ)))))
          (mextDerivₗ I 0 (restrict1To U α 0 1 (C.trans ![α 0, α 1]))) := by
      dsimp only [largeGaugeBEta7]
      rw [SmoothForm.mextDerivₗ_smul,
        mextDerivₗ_cWedge_0_0_0 _ (db2_mextDerivₗ_restrict2To_cocyc A α 2 3 4) hdz]
    dsimp only [largeGaugeBRem6]; rw [hdη, map_smul, smul_eq_mul]
  let intTerm : (Fin 9 → ι) → ℂ := fun β ↦
    (θ ![β 5, β 6, β 7, β 8] : ℂ) * P.chainInt 8 β
      (cWedge (cWedge (restrict2To U β 3 4 5 (A.cocyc ![β 3, β 4, β 5]))
          (restrict1To U β 2 3 (constOpenForm (interOpen U ![β 2, β 3])
            (τ * (zB ![β 2, β 3] : ℂ)))))
        (restrict2To U β 0 1 2 (C.cocyc ![β 0, β 1, β 2])))
  have hrhs :
      (∑ β : Fin 9 → ι, P.chainInt 8 β ((by omega : 7 - 7 = 8 - 8) ▸
        cechDelta U (largeGaugeBEta7 θ A C zB) β)) =
      (actionABCTerm5 P θ A (largeGaugeTransform B zB) C - actionABCTerm5 P θ A B C) +
        ∑ β : Fin 9 → ι, intTerm β := by
    rw [actionABCTerm5_def, actionABCTerm5_def, neg_sub_neg, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    dsimp only [intTerm]
    rw [largeGaugeB_step7_cech hθ A C zB β, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      largeGaugeTransform_cocyc, restrict2To_add, map_add, map_add, LinearMap.add_apply, map_add]
    ring
  have hint_β : ∀ β : Fin 9 → ι, ∃ kβ : ℤ, intTerm β = (kβ : ℂ) * τ ^ 3 := by
    intro β
    let φ : SmoothForm I (interOpen U β) ℂ 0 :=
      cWedge (cWedge (restrict2To U β 3 4 5 (A.cocyc ![β 3, β 4, β 5]))
          (restrict1To U β 2 3 (constOpenForm (interOpen U ![β 2, β 3])
            (τ * (zB ![β 2, β 3] : ℂ)))))
        (restrict2To U β 0 1 2 (C.cocyc ![β 0, β 1, β 2]))
    obtain ⟨mβ, hmβ⟩ := P.zeroChain_int β (τ ^ 3) φ fun x ↦ by
      obtain ⟨k1, hk1⟩ := (isTwoPiIValued_iff _).mp (A.cocyc_integral ![β 3, β 4, β 5])
        ⟨x.1, interOpen_le_three U β 3 4 5 x.2⟩
      obtain ⟨k2, hk2⟩ := (isTwoPiIValued_iff _).mp (C.cocyc_integral ![β 0, β 1, β 2])
        ⟨x.1, interOpen_le_three U β 0 1 2 x.2⟩
      refine ⟨k1 * zB ![β 2, β 3] * k2, ?_⟩
      dsimp only [φ]
      rw [cWedge_zero_eval_zero, cWedge_zero_eval_zero, restrict2To_eval_zero,
        restrict1To_eval_zero, restrict2To_eval_zero, constOpenForm_apply]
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

/-- **Large gauge invariance in `\mathcal{B}` modulo `(2\pi\sqrt{-1})^3\mathbb{Z}`**:
under `\Theta_{\alpha\beta} \mapsto \Theta_{\alpha\beta} + 2\pi\sqrt{-1} z^B_{\alpha\beta}` and
`\Lambda_{\alpha\beta\gamma} \mapsto \Lambda_{\alpha\beta\gamma} +`
`2\pi\sqrt{-1}(\delta z^B)_{\alpha\beta\gamma}`,
`actionABC` changes by an integer multiple of `(2\pi\sqrt{-1})^3`. -/
theorem actionABC_largeGaugeInvariant_B {ι : Type*} [Fintype ι] {U : ι → Opens X}
    (P : DualPolyhedralComplex I U) {θ : (Fin 4 → ι) → ℤ} (hθ : intCechDelta θ = 0)
    (A B C : DB2Cocycle I U) (zB : (Fin 2 → ι) → ℤ) :
    ∃ k : ℤ,
      actionABC P θ A (largeGaugeTransform B zB) C - actionABC P θ A B C =
        (k : ℂ) * (2 * Real.pi * Complex.I) ^ 3 := by
  have hstep6 := largeGaugeB_step6 P hθ A B C zB
  obtain ⟨k, hk⟩ := largeGaugeB_step7 P hθ A B C zB
  refine ⟨k, ?_⟩
  have h012 :
      actionABCTerm0 P θ A (largeGaugeTransform B zB) C +
        actionABCTerm1 P θ A (largeGaugeTransform B zB) C +
        actionABCTerm2 P θ A (largeGaugeTransform B zB) C =
      actionABCTerm0 P θ A B C + actionABCTerm1 P θ A B C + actionABCTerm2 P θ A B C := by
    simp only [actionABCTerm0_def, actionABCTerm1_def, actionABCTerm2_def,
      largeGaugeTransform_conn]
  rw [actionABC_def, actionABC_def]
  linear_combination h012 + hstep6 + hk

end GaugeInvariance

end Papers.arxiv_2102_05578
end
end
