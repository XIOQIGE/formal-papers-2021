module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sradharam Swain, Bikash Sahoo, and Manjit
   Singh, "Group invariant solutions and Conservation laws of the nonlinear Gardner-Kawahara
   equation", arXiv:2104.01427 (2021-04-03), https://arxiv.org/abs/2104.01427. Original paper
   copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01427.JetCalculus
public import Papers.arxiv_2104_01427.SymmetryClassification
public import Papers.arxiv_2104_01427.TanhSolutions

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Lie Point Symmetries, Completeness Classification, and Invariant Reduction

This module completes Section 2 of Swain, Sahoo, and Singh (`arXiv:2104.01427`), building on
`JetCalculus.lean`, `SymmetryClassification.lean`, and
`PaperLib.Analysis.PDE.EvolutionSymmetry.HigherOrderProlongation` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) to establish:
- the abelian translation Lie algebra `(2.13)`–`(2.14)`, trivial adjoint action, infinitesimal flow,
  and flow invariance `(2.1)`,
- the exact completeness classification `(2.12)` for $\alpha \mu \beta \neq 0$ via
  `nlgkSymmetry_classify`,
- the additional scaling ($\lambda = \mu = 0$) and Kawahara Galilean boost ($\alpha = 0$) point
  symmetries,
- the characteristic Lagrange invariants `(2.15)`–`(2.16)` and traveling-wave invariant surfaces,
- compiling counterexamples to literal Eqs. `(2.11)` and `(2.15)`.

## Main declarations

- Translation algebra, adjoint action, and flow invariance: `Papers.arxiv_2104_01427.timeTransVf`,
  `Papers.arxiv_2104_01427.spaceTransVf`, `Papers.arxiv_2104_01427.nlgkGenVf`,
  `Papers.arxiv_2104_01427.lieBracket_timeTransVf_spaceTransVf`,
  `Papers.arxiv_2104_01427.lieBracket_nlgkGenVf`,
  `Papers.arxiv_2104_01427.adjointAction_timeTransVf_spaceTransVf`,
  `Papers.arxiv_2104_01427.adjointAction_nlgkGenVf`,
  `Papers.arxiv_2104_01427.nlgkGenFlow`,
  `Papers.arxiv_2104_01427.isInfinitesimalFlowAt_nlgkGenVf`,
  `Papers.arxiv_2104_01427.isNlgkSolution_pointFlow_nlgkGenVf`,
  `Papers.arxiv_2104_01427.non_abelian_lieBracket_witness`,
  `Papers.arxiv_2104_01427.non_trivial_adjointAction_witness`,
  `Papers.arxiv_2104_01427.prolong5Nlgk_nlgkGenVf`,
  `Papers.arxiv_2104_01427.isNlgkJetSymmetry_nlgkGenVf`.
- Completeness classification (`α μ β ≠ 0`): `Papers.arxiv_2104_01427.nlgkSymmetry_classify`,
  `Papers.arxiv_2104_01427.isNlgkJetSymmetry_iff_nlgkGenVf`.
- Degenerate Gardner and Kawahara symmetries: `Papers.arxiv_2104_01427.scalingGardnerVf`,
  `Papers.arxiv_2104_01427.kawaharaBoostVf`,
  `Papers.arxiv_2104_01427.lieBracket_timeTransVf_kawaharaBoostVf`,
  `Papers.arxiv_2104_01427.adjointAction_timeTransVf_kawaharaBoostVf`,
  `Papers.arxiv_2104_01427.prolong5Nlgk_scalingGardnerVf`,
  `Papers.arxiv_2104_01427.isNlgkJetSymmetry_scalingGardnerVf`,
  `Papers.arxiv_2104_01427.prolong5Nlgk_kawaharaBoostVf`,
  `Papers.arxiv_2104_01427.isNlgkJetSymmetry_kawaharaBoostVf`.
- Characteristic Lagrange invariants and source discrepancy witnesses:
  `Papers.arxiv_2104_01427.hasDerivAt_charLine`,
  `Papers.arxiv_2104_01427.actionBase_nlgkGenVf_z_eq_zero`,
  `Papers.arxiv_2104_01427.isInvariantFuncOn_nlgkGenVf_z`,
  `Papers.arxiv_2104_01427.isInvariantSurfaceOn_nlgkGenVf_travelingWave`,
  `Papers.arxiv_2104_01427.invariant_factor_through_sub`,
  `Papers.arxiv_2104_01427.paperLiteralEq211`,
  `Papers.arxiv_2104_01427.paperLiteralEq211_constU_ne_true`,
  `Papers.arxiv_2104_01427.paperLiteralEq215Vf`,
  `Papers.arxiv_2104_01427.actionBase_paperLiteralEq215Vf_z`,
  `Papers.arxiv_2104_01427.actionBase_paperLiteralEq215Vf_z_fig1`.

## Source correspondence

Cites `mat-template.tex`:
- Section 2: `Papers.arxiv_2104_01427.paperLiteralEq211`,
  `Papers.arxiv_2104_01427.paperLiteralEq211_constU_ne_true`.
- Section 2 (`\label{eq2.12}`–`\label{eq2.14}`): `Papers.arxiv_2104_01427.timeTransVf`,
  `Papers.arxiv_2104_01427.spaceTransVf`, `Papers.arxiv_2104_01427.nlgkGenVf`,
  `Papers.arxiv_2104_01427.lieBracket_timeTransVf_spaceTransVf`,
  `Papers.arxiv_2104_01427.adjointAction_timeTransVf_spaceTransVf`,
  `Papers.arxiv_2104_01427.adjointAction_nlgkGenVf`,
  `Papers.arxiv_2104_01427.nlgkGenFlow`,
  `Papers.arxiv_2104_01427.isInfinitesimalFlowAt_nlgkGenVf`,
  `Papers.arxiv_2104_01427.isNlgkSolution_pointFlow_nlgkGenVf`,
  `Papers.arxiv_2104_01427.prolong5Nlgk_nlgkGenVf`,
  `Papers.arxiv_2104_01427.nlgkSymmetry_classify`,
  `Papers.arxiv_2104_01427.isNlgkJetSymmetry_iff_nlgkGenVf`.
- Section 2 (`\label{eq2.15}`–`\label{eq2.16}`): `Papers.arxiv_2104_01427.hasDerivAt_charLine`,
  `Papers.arxiv_2104_01427.actionBase_nlgkGenVf_z_eq_zero`,
  `Papers.arxiv_2104_01427.isInvariantFuncOn_nlgkGenVf_z`,
  `Papers.arxiv_2104_01427.isInvariantSurfaceOn_nlgkGenVf_travelingWave`,
  `Papers.arxiv_2104_01427.invariant_factor_through_sub`,
  `Papers.arxiv_2104_01427.paperLiteralEq215Vf`,
  `Papers.arxiv_2104_01427.actionBase_paperLiteralEq215Vf_z`,
  `Papers.arxiv_2104_01427.actionBase_paperLiteralEq215Vf_z_fig1`.

## Source notes

- Section 2, Eq. `(2.11)` (line 151): prints $\eta_t + a \eta_x + \lambda \eta \eta_x -
  a \eta^2 \eta^x + \mu \eta^{xxx} + \beta \eta^{xxxxx} = 0$, mixing partial derivatives of
  $\eta$ with prolongation coefficients and replacing $u, u_x, \alpha$ with $\eta, \eta_x, a$.
  `Papers.arxiv_2104_01427.paperLiteralEq211_constU_ne_true` proves that $V = \partial_u$
  satisfies literal Eq. `(2.11)` identically while failing $\mathrm{Pr}^{(5)} V(\Delta_1) = 0$ on
  the Figure 1 NLGK solution.
- Section 2, Eq. `(2.15)` (line 170): for $X = X_1 + c X_2 = \partial_t + c \partial_x$,
  prints $\frac{dx}{1} = \frac{dt}{c} = \frac{du}{0}$ instead of $\frac{dx}{c} = \frac{dt}{1} =
  \frac{du}{0}$. `Papers.arxiv_2104_01427.actionBase_paperLiteralEq215Vf_z` proves that
  `(1, c, 0)` evaluates on $z = x - c t$ to $1 - c^2 \neq 0$ for $c \neq \pm 1$ (e.g. $c = 7/5$ in
  Figure 1), whereas $X = X_1 + c X_2$ annihilates $x - c t$ identically.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2104_01427

open EvolutionSymmetry Set

/-! ### Translation Lie algebra, adjoint action, and flow invariance (`Eqs. (2.1)`,
  `(2.13)–(2.14)`) -/

/-- Time translation generator $X_1 = \partial_t$ (`Eq. (2.13)`). -/
abbrev timeTransVf : PointVectorField2D :=
  PointVectorField2D.transT

/-- Definitional formula for `Papers.arxiv_2104_01427.timeTransVf`. -/
lemma timeTransVf_def : timeTransVf = PointVectorField2D.transT :=
  rfl

/-- Spatial component of `Papers.arxiv_2104_01427.timeTransVf`. -/
lemma timeTransVf_xi (p : ℝ × ℝ × ℝ) : timeTransVf.xi p = 0 :=
  PointVectorField2D.transT_xi p

/-- Temporal component of `Papers.arxiv_2104_01427.timeTransVf`. -/
lemma timeTransVf_eta (p : ℝ × ℝ × ℝ) : timeTransVf.eta p = 1 :=
  PointVectorField2D.transT_eta p

/-- Dependent component of `Papers.arxiv_2104_01427.timeTransVf`. -/
lemma timeTransVf_phi (p : ℝ × ℝ × ℝ) : timeTransVf.phi p = 0 :=
  PointVectorField2D.transT_phi p

/-- Space translation generator $X_2 = \partial_x$ (`Eq. (2.13)`). -/
abbrev spaceTransVf : PointVectorField2D :=
  PointVectorField2D.transX

/-- Definitional formula for `Papers.arxiv_2104_01427.spaceTransVf`. -/
lemma spaceTransVf_def : spaceTransVf = PointVectorField2D.transX :=
  rfl

/-- Spatial component of `Papers.arxiv_2104_01427.spaceTransVf`. -/
lemma spaceTransVf_xi (p : ℝ × ℝ × ℝ) : spaceTransVf.xi p = 1 :=
  PointVectorField2D.transX_xi p

/-- Temporal component of `Papers.arxiv_2104_01427.spaceTransVf`. -/
lemma spaceTransVf_eta (p : ℝ × ℝ × ℝ) : spaceTransVf.eta p = 0 :=
  PointVectorField2D.transX_eta p

/-- Dependent component of `Papers.arxiv_2104_01427.spaceTransVf`. -/
lemma spaceTransVf_phi (p : ℝ × ℝ × ℝ) : spaceTransVf.phi p = 0 :=
  PointVectorField2D.transX_phi p

/-- General infinitesimal symmetry generator $V = c_1 X_1 + c_2 X_2$ (`Eq. (2.14)`). -/
def nlgkGenVf (c₁ c₂ : ℝ) : PointVectorField2D :=
  c₁ • timeTransVf + c₂ • spaceTransVf

/-- Definitional formula for `Papers.arxiv_2104_01427.nlgkGenVf`. -/
lemma nlgkGenVf_def (c₁ c₂ : ℝ) :
    nlgkGenVf c₁ c₂ = c₁ • timeTransVf + c₂ • spaceTransVf :=
  rfl

/-- Spatial component of `Papers.arxiv_2104_01427.nlgkGenVf`. -/
@[simp, grind =] lemma nlgkGenVf_xi (c₁ c₂ : ℝ) (p : ℝ × ℝ × ℝ) :
    (nlgkGenVf c₁ c₂).xi p = c₂ := by
  simp [nlgkGenVf_def]

/-- Temporal component of `Papers.arxiv_2104_01427.nlgkGenVf`. -/
@[simp, grind =] lemma nlgkGenVf_eta (c₁ c₂ : ℝ) (p : ℝ × ℝ × ℝ) :
    (nlgkGenVf c₁ c₂).eta p = c₁ := by
  simp [nlgkGenVf_def]

/-- Dependent component of `Papers.arxiv_2104_01427.nlgkGenVf`. -/
@[simp, grind =] lemma nlgkGenVf_phi (c₁ c₂ : ℝ) (p : ℝ × ℝ × ℝ) :
    (nlgkGenVf c₁ c₂).phi p = 0 := by
  simp [nlgkGenVf_def]

/-- Smoothness of the $\partial_x$-component of `nlgkGenVf`. -/
lemma contDiff_nlgkGenVf_xi (c₁ c₂ : ℝ) : ContDiff ℝ ⊤ (nlgkGenVf c₁ c₂).xi := by
  rw [show (nlgkGenVf c₁ c₂).xi = fun _ ↦ c₂ from funext (nlgkGenVf_xi c₁ c₂)]
  exact contDiff_const

/-- Smoothness of the $\partial_t$-component of `nlgkGenVf`. -/
lemma contDiff_nlgkGenVf_eta (c₁ c₂ : ℝ) : ContDiff ℝ ⊤ (nlgkGenVf c₁ c₂).eta := by
  rw [show (nlgkGenVf c₁ c₂).eta = fun _ ↦ c₁ from funext (nlgkGenVf_eta c₁ c₂)]
  exact contDiff_const

/-- Smoothness of the $\partial_u$-component of `nlgkGenVf`. -/
lemma contDiff_nlgkGenVf_phi (c₁ c₂ : ℝ) : ContDiff ℝ ⊤ (nlgkGenVf c₁ c₂).phi := by
  rw [show (nlgkGenVf c₁ c₂).phi = fun _ ↦ 0 from funext (nlgkGenVf_phi c₁ c₂)]
  exact contDiff_const

/-- Abelian Lie algebra relation $[X_1, X_2] = 0$ between time and space translations. -/
theorem lieBracket_timeTransVf_spaceTransVf :
    timeTransVf.lieBracket spaceTransVf = 0 := by
  rw [timeTransVf_def, spaceTransVf_def, PointVectorField2D.lieBracket_skew,
    lieBracket_transX_transT, neg_zero]

/-- Bilinear vanishing $[c_1 X_1 + c_2 X_2, d_1 X_1 + d_2 X_2] = 0$ of the translation Lie
algebra (`Eqs. (2.13)–(2.14)`). -/
theorem lieBracket_nlgkGenVf (c₁ c₂ d₁ d₂ : ℝ) :
    (nlgkGenVf c₁ c₂).lieBracket (nlgkGenVf d₁ d₂) = 0 := by
  have h1 : (nlgkGenVf c₁ c₂).xi = fun _ ↦ c₂ := funext (nlgkGenVf_xi c₁ c₂)
  have h2 : (nlgkGenVf c₁ c₂).eta = fun _ ↦ c₁ := funext (nlgkGenVf_eta c₁ c₂)
  have h3 : (nlgkGenVf c₁ c₂).phi = fun _ ↦ 0 := funext (nlgkGenVf_phi c₁ c₂)
  have g1 : (nlgkGenVf d₁ d₂).xi = fun _ ↦ d₂ := funext (nlgkGenVf_xi d₁ d₂)
  have g2 : (nlgkGenVf d₁ d₂).eta = fun _ ↦ d₁ := funext (nlgkGenVf_eta d₁ d₂)
  have g3 : (nlgkGenVf d₁ d₂).phi = fun _ ↦ 0 := funext (nlgkGenVf_phi d₁ d₂)
  ext p <;> simp [h1, h2, h3, g1, g2, g3]

/-- Trivial adjoint action $\mathrm{Ad}(\exp(\varepsilon X_1))(X_2) = X_2$ between time and
space translations. -/
theorem adjointAction_timeTransVf_spaceTransVf (ε : ℝ) :
    timeTransVf.adjointAction ε spaceTransVf = spaceTransVf :=
  PointVectorField2D.adjointAction_of_lieBracket_eq_zero ε lieBracket_timeTransVf_spaceTransVf

/-- Trivial adjoint representation $\mathrm{Ad}(\exp(\varepsilon V))(W) = W$ on the translation
Lie algebra (`Eqs. (2.13)–(2.14)`). -/
theorem adjointAction_nlgkGenVf (c₁ c₂ d₁ d₂ ε : ℝ) :
    (nlgkGenVf c₁ c₂).adjointAction ε (nlgkGenVf d₁ d₂) = nlgkGenVf d₁ d₂ :=
  PointVectorField2D.adjointAction_of_lieBracket_eq_zero ε (lieBracket_nlgkGenVf c₁ c₂ d₁ d₂)

/-- One-parameter point transformation group $\Phi_\varepsilon(x, t, u) = (x + \varepsilon c_2,
t + \varepsilon c_1, u)$ generated by `nlgkGenVf c₁ c₂` (`Eq. (2.1)` / `(2.14)`). -/
def nlgkGenFlow (c₁ c₂ ε : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 + ε * c₂, p.2.1 + ε * c₁, p.2.2)

/-- Definitional formula for `Papers.arxiv_2104_01427.nlgkGenFlow`. -/
lemma nlgkGenFlow_def (c₁ c₂ ε : ℝ) :
    nlgkGenFlow c₁ c₂ ε = fun p : ℝ × ℝ × ℝ ↦ (p.1 + ε * c₂, p.2.1 + ε * c₁, p.2.2) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2104_01427.nlgkGenFlow`. -/
@[simp, grind =] lemma nlgkGenFlow_apply (c₁ c₂ ε : ℝ) (p : ℝ × ℝ × ℝ) :
    nlgkGenFlow c₁ c₂ ε p = (p.1 + ε * c₂, p.2.1 + ε * c₁, p.2.2) :=
  rfl

/-- `nlgkGenFlow c₁ c₂` is an infinitesimal one-parameter flow of `nlgkGenVf c₁ c₂` at every
point `p : ℝ × ℝ × ℝ` (`Eq. (2.1)` / `(2.14)`). -/
theorem isInfinitesimalFlowAt_nlgkGenVf (c₁ c₂ : ℝ) (p : ℝ × ℝ × ℝ) :
    (nlgkGenVf c₁ c₂).IsInfinitesimalFlowAt (nlgkGenFlow c₁ c₂) p := by
  rw [PointVectorField2D.isInfinitesimalFlowAt_iff]
  refine ⟨by simp, ?_⟩
  simp only [nlgkGenVf_xi, nlgkGenVf_eta, nlgkGenVf_phi, nlgkGenFlow_apply]
  have hx : HasDerivAt (fun ε : ℝ ↦ p.1 + ε * c₂) c₂ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c₂).const_add p.1
  have ht : HasDerivAt (fun ε : ℝ ↦ p.2.1 + ε * c₁) c₁ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c₁).const_add p.2.1
  exact hx.prodMk (ht.prodMk (hasDerivAt_const 0 p.2.2))

/-- Action of the one-parameter translation flow of `nlgkGenVf c₁ c₂` preserves the NLGK solution
space (`Eq. (2.14)`). -/
theorem isNlgkSolution_pointFlow_nlgkGenVf (a lam al mu be c₁ c₂ ε : ℝ) {u : ℝ × ℝ → ℝ}
    (hu : IsNlgkSolution a lam al mu be u) :
    IsNlgkSolution a lam al mu be (fun p ↦ u (p.1 - ε * c₂, p.2 - ε * c₁)) :=
  isNlgkSolution_translate.mpr hu

/-- Non-abelian Lie bracket witness on $\mathbb{R}^3$: $[x \partial_x, \partial_x] = -\partial_x
\neq 0$. -/
theorem non_abelian_lieBracket_witness :
    PointVectorField2D.scaleX.lieBracket spaceTransVf = -spaceTransVf ∧
      PointVectorField2D.scaleX.lieBracket spaceTransVf ≠ 0 :=
  ⟨lieBracket_scaleX_transX, (adjointAction_scaleX_transX_witness one_ne_zero).1⟩

/-- Non-trivial adjoint action witness: $\mathrm{Ad}(\exp(\varepsilon x \partial_x))(\partial_x) =
e^{-\varepsilon} \partial_x \neq \partial_x$ for every $\varepsilon \neq 0$. -/
theorem non_trivial_adjointAction_witness {ε : ℝ} (hε : ε ≠ 0) :
    PointVectorField2D.scaleX.adjointAction ε spaceTransVf = Real.exp (-ε) • spaceTransVf ∧
      PointVectorField2D.scaleX.adjointAction ε spaceTransVf ≠ spaceTransVf :=
  ⟨(adjointAction_scaleX_transX_witness hε).2.1, (adjointAction_scaleX_transX_witness hε).2.2⟩

/-! ### Prolongation and completeness classification (`Eqs. (2.3)–(2.10)`, `(2.12)`) -/

section GenProlong
private lemma nlgkGenVf_comps (c₁ c₂ : ℝ) :
    (nlgkGenVf c₁ c₂).xi = (fun _ ↦ c₂) ∧ (nlgkGenVf c₁ c₂).eta = (fun _ ↦ c₁) ∧
      (nlgkGenVf c₁ c₂).phi = (fun _ ↦ 0) :=
  ⟨funext (nlgkGenVf_xi c₁ c₂), funext (nlgkGenVf_eta c₁ c₂), funext (nlgkGenVf_phi c₁ c₂)⟩
private lemma prolong5EvolutionAction_nlgkGenVf (a lam al mu be c₁ c₂ : ℝ) (j : Jet5Pt2D) :
    (nlgkGenVf c₁ c₂).prolong5EvolutionAction (nlgkJetResidual a lam al mu be) j = 0 := by
  rcases nlgkGenVf_comps c₁ c₂ with ⟨h1, h2, h3⟩
  have hx : ∀ q1 : Jet1Pt2D, (nlgkGenVf c₁ c₂).prolongX q1 = 0 := fun q1 ↦ by
    simp [PointVectorField2D.prolongX_def, h1, h2, h3]
  have ht : ∀ q1 : Jet1Pt2D, (nlgkGenVf c₁ c₂).prolongT q1 = 0 := fun q1 ↦ by
    simp [PointVectorField2D.prolongT_def, h1, h2, h3]
  have hxx : ∀ q2 : Jet2Pt2D, (nlgkGenVf c₁ c₂).prolongXX q2 = 0 := fun q2 ↦ by
    simp [PointVectorField2D.prolongXX_def, funext hx, h1, h2]
  have hxxx : ∀ q3 : Jet3Pt2D, (nlgkGenVf c₁ c₂).prolongXXX q3 = 0 := fun q3 ↦ by
    simp [PointVectorField2D.prolongXXX_def, funext hxx, h1, h2]
  have hxxxx : ∀ q4 : Jet4Pt2D, (nlgkGenVf c₁ c₂).prolongXXXX q4 = 0 := fun q4 ↦ by
    simp [PointVectorField2D.prolongXXXX_def, funext hxxx, h1, h2]
  have hxxxxx : ∀ q5 : Jet5Pt2D, (nlgkGenVf c₁ c₂).prolongXXXXX q5 = 0 := fun q5 ↦ by
    simp [PointVectorField2D.prolongXXXXX_def, funext hxxxx, h1, h2]
  rw [prolong5EvolutionAction_nlgkJetResidual_eq, ht, hx, hxxx, hxxxxx]
  simp
end GenProlong

/-- The spacetime translation combination `nlgkGenVf c₁ c₂` annihilates `prolong5Nlgk` for any
`C^6` function `u` (`Eqs. (2.12)–(2.14)`). -/
theorem prolong5Nlgk_nlgkGenVf (a lam al mu be c₁ c₂ : ℝ) {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 6 u p) :
    prolong5Nlgk (nlgkGenVf c₁ c₂) a lam al mu be u p = 0 := by
  rw [← prolong5EvolutionAction_nlgkJetResidual_jet5Ext2D_eq a lam al mu be
      ((contDiff_nlgkGenVf_xi c₁ c₂).contDiffAt.of_le le_top)
      ((contDiff_nlgkGenVf_eta c₁ c₂).contDiffAt.of_le le_top)
      ((contDiff_nlgkGenVf_phi c₁ c₂).contDiffAt.of_le le_top) hu]
  exact prolong5EvolutionAction_nlgkGenVf a lam al mu be c₁ c₂ _

/-- Every `nlgkGenVf c₁ c₂` is a symmetry of the NLGK PDE (`Eq. (2.14)`). -/
theorem isNlgkJetSymmetry_nlgkGenVf (a lam al mu be c₁ c₂ : ℝ) :
    IsNlgkJetSymmetry a lam al mu be (nlgkGenVf c₁ c₂) := by
  rw [isNlgkJetSymmetry_iff]
  intro j _
  exact prolong5EvolutionAction_nlgkGenVf a lam al mu be c₁ c₂ j

/-- Exact characterization of Lie point symmetries of the NLGK equation (`Eq. (2.12)`): when
$\alpha \mu \beta \neq 0$, a smooth point vector field `V : PointVectorField2D` satisfies the
fifth-order jet invariance condition `IsNlgkJetSymmetry` if and only if
$V = c_1 X_1 + c_2 X_2$ for some $c_1, c_2 \in \mathbb{R}$. -/
theorem isNlgkJetSymmetry_iff_nlgkGenVf {a lam al mu be : ℝ}
    (hal : al ≠ 0) (hmu : mu ≠ 0) (hbe : be ≠ 0)
    {V : PointVectorField2D} (hxi : ContDiff ℝ ⊤ V.xi) (heta : ContDiff ℝ ⊤ V.eta)
    (hphi : ContDiff ℝ ⊤ V.phi) :
    IsNlgkJetSymmetry a lam al mu be V ↔ ∃ c₁ c₂ : ℝ, V = nlgkGenVf c₁ c₂ := by
  constructor
  · intro hsym
    exact nlgkSymmetry_classify hal hmu hbe hxi heta hphi hsym
  · rintro ⟨c₁, c₂, rfl⟩
    exact isNlgkJetSymmetry_nlgkGenVf a lam al mu be c₁ c₂

/-! ### Degenerate Gardner ($\lambda = \mu = 0$) and Kawahara ($\alpha = 0$) symmetries -/

/-- Scaling point symmetry generator $(x + 4 a t)\partial_x + 5 t \partial_t - 2 u \partial_u$
of the degenerate quintic mKdV/Gardner equation ($\lambda = \mu = 0$). -/
def scalingGardnerVf (a : ℝ) : PointVectorField2D :=
  { xi := fun p ↦ p.1 + 4 * a * p.2.1, eta := fun p ↦ 5 * p.2.1, phi := fun p ↦ -2 * p.2.2 }

/-- Definitional formula for `Papers.arxiv_2104_01427.scalingGardnerVf`. -/
lemma scalingGardnerVf_def (a : ℝ) :
    scalingGardnerVf a =
      { xi := fun p ↦ p.1 + 4 * a * p.2.1, eta := fun p ↦ 5 * p.2.1, phi := fun p ↦ -2 * p.2.2 } :=
  rfl

/-- Spatial component of `Papers.arxiv_2104_01427.scalingGardnerVf`. -/
@[simp, grind =] lemma scalingGardnerVf_xi (a : ℝ) (p : ℝ × ℝ × ℝ) :
    (scalingGardnerVf a).xi p = p.1 + 4 * a * p.2.1 :=
  rfl

/-- Temporal component of `Papers.arxiv_2104_01427.scalingGardnerVf`. -/
@[simp, grind =] lemma scalingGardnerVf_eta (a : ℝ) (p : ℝ × ℝ × ℝ) :
    (scalingGardnerVf a).eta p = 5 * p.2.1 :=
  rfl

/-- Dependent component of `Papers.arxiv_2104_01427.scalingGardnerVf`. -/
@[simp, grind =] lemma scalingGardnerVf_phi (a : ℝ) (p : ℝ × ℝ × ℝ) :
    (scalingGardnerVf a).phi p = -2 * p.2.2 :=
  rfl

section ScalingProlong
private lemma dbX_scalingGardnerVf (a : ℝ) (q1 : Jet1Pt2D) :
    totalDerivBaseX (scalingGardnerVf a).xi q1 = 1 ∧
      totalDerivBaseX (scalingGardnerVf a).eta q1 = 0 := by
  have h1 : (scalingGardnerVf a).xi = fun p : ℝ × ℝ × ℝ ↦ p.1 + (4 * a) * p.2.1 := by
    ext p; simp [mul_assoc]
  refine ⟨?_, ?_⟩
  · rw [h1, totalDerivBaseX_add differentiableAt_fst (differentiableAt_snd.fst.const_mul _),
      totalDerivBaseX_fst, totalDerivBaseX_smul, totalDerivBaseX_snd_fst]; ring
  · rw [show (scalingGardnerVf a).eta = fun p : ℝ × ℝ × ℝ ↦ (5 : ℝ) * p.2.1 from rfl,
      totalDerivBaseX_smul, totalDerivBaseX_snd_fst, mul_zero]
private lemma dbT_scalingGardnerVf (a : ℝ) (q1 : Jet1Pt2D) :
    totalDerivBaseT (scalingGardnerVf a).xi q1 = 4 * a ∧
      totalDerivBaseT (scalingGardnerVf a).eta q1 = 5 := by
  have h1 : (scalingGardnerVf a).xi = fun p : ℝ × ℝ × ℝ ↦ p.1 + (4 * a) * p.2.1 := by
    ext p; simp [mul_assoc]
  refine ⟨?_, ?_⟩
  · rw [h1, totalDerivBaseT_add differentiableAt_fst (differentiableAt_snd.fst.const_mul _),
      totalDerivBaseT_fst, totalDerivBaseT_smul, totalDerivBaseT_snd_fst]; ring
  · rw [show (scalingGardnerVf a).eta = fun p : ℝ × ℝ × ℝ ↦ (5 : ℝ) * p.2.1 from rfl,
      totalDerivBaseT_smul, totalDerivBaseT_snd_fst, mul_one]
private lemma prolong5EvolutionAction_scalingGardnerVf (a al be : ℝ) (j : Jet5Pt2D) :
    (scalingGardnerVf a).prolong5EvolutionAction (nlgkJetResidual a 0 al 0 be) j =
      -7 * nlgkJetResidual a 0 al 0 be j := by
  have hphi : (scalingGardnerVf a).phi = fun p : ℝ × ℝ × ℝ ↦ (-2 : ℝ) * p.2.2 := rfl
  have hx : ∀ q1 : Jet1Pt2D, (scalingGardnerVf a).prolongX q1 = -3 * q1.2.1 := fun q1 ↦ by
    rw [PointVectorField2D.prolongX_def, hphi, totalDerivBaseX_smul, totalDerivBaseX_snd_snd,
      (dbX_scalingGardnerVf a q1).1, (dbX_scalingGardnerVf a q1).2]; ring
  have ht : ∀ q1 : Jet1Pt2D, (scalingGardnerVf a).prolongT q1 = -7 * q1.2.2 - 4 * a * q1.2.1 :=
    fun q1 ↦ by
      rw [PointVectorField2D.prolongT_def, hphi, totalDerivBaseT_smul, totalDerivBaseT_snd_snd,
        (dbT_scalingGardnerVf a q1).1, (dbT_scalingGardnerVf a q1).2]; ring
  have hxx : ∀ q2 : Jet2Pt2D, (scalingGardnerVf a).prolongXX q2 = -4 * q2.2.2.1 := fun q2 ↦ by
    rw [PointVectorField2D.prolongXX_def, funext hx, totalDerivJ1X_smul, totalDerivJ1X_u_x,
      (dbX_scalingGardnerVf a _).1, (dbX_scalingGardnerVf a _).2]; ring
  have hxxx : ∀ q3 : Jet3Pt2D, (scalingGardnerVf a).prolongXXX q3 = -5 * q3.2.1 := fun q3 ↦ by
    rw [PointVectorField2D.prolongXXX_def, funext hxx, totalDerivJ2X_smul, totalDerivJ2X_u_xx,
      (dbX_scalingGardnerVf a _).1, (dbX_scalingGardnerVf a _).2]; ring
  have hxxxx : ∀ q4 : Jet4Pt2D, (scalingGardnerVf a).prolongXXXX q4 = -6 * q4.2.1 := fun q4 ↦ by
    rw [PointVectorField2D.prolongXXXX_def, funext hxxx, totalDerivJ3X_smul, totalDerivJ3X_u_xxx,
      (dbX_scalingGardnerVf a _).1, (dbX_scalingGardnerVf a _).2]; ring
  have hxxxxx : ∀ q5 : Jet5Pt2D, (scalingGardnerVf a).prolongXXXXX q5 = -7 * q5.2.1 := fun q5 ↦ by
    rw [PointVectorField2D.prolongXXXXX_def, funext hxxxx, totalDerivJ4X_smul,
      totalDerivJ4X_u_xxxx, (dbX_scalingGardnerVf a _).1, (dbX_scalingGardnerVf a _).2]; ring
  rw [prolong5EvolutionAction_nlgkJetResidual_eq, ht, hx, hxxx, hxxxxx, nlgkJetResidual_apply]
  simp only [scalingGardnerVf_phi]; ring
end ScalingProlong

/-- Fifth-order prolongation identity for the scaling symmetry of the degenerate quintic
Gardner/mKdV equation ($\lambda = \mu = 0$):
$\mathrm{Pr}^{(5)} V_{\mathrm{scale}}(\Delta_1) = -7 \Delta_1$. -/
theorem prolong5Nlgk_scalingGardnerVf (a al be : ℝ) {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 6 u p) :
    prolong5Nlgk (scalingGardnerVf a) a 0 al 0 be u p =
      -7 * nlgkResidual a 0 al 0 be u p := by
  have h1 : ContDiffAt ℝ 5 (scalingGardnerVf a).xi (p.1, p.2, u p) :=
    contDiffAt_fst.add (contDiffAt_const.mul contDiffAt_snd.fst)
  have h2 : ContDiffAt ℝ 5 (scalingGardnerVf a).eta (p.1, p.2, u p) :=
    contDiffAt_const.mul contDiffAt_snd.fst
  have h3 : ContDiffAt ℝ 5 (scalingGardnerVf a).phi (p.1, p.2, u p) :=
    contDiffAt_const.mul contDiffAt_snd.snd
  rw [← prolong5EvolutionAction_nlgkJetResidual_jet5Ext2D_eq a 0 al 0 be h1 h2 h3 hu,
    prolong5EvolutionAction_scalingGardnerVf, nlgkJetResidual_jet5Ext2D_eq]

/-- `scalingGardnerVf a` is a Lie point symmetry of the NLGK equation when $\lambda = \mu = 0$. -/
theorem isNlgkJetSymmetry_scalingGardnerVf (a al be : ℝ) :
    IsNlgkJetSymmetry a 0 al 0 be (scalingGardnerVf a) := by
  rw [isNlgkJetSymmetry_iff]
  intro j hj
  rw [prolong5EvolutionAction_scalingGardnerVf, hj, mul_zero]

/-- Galilean boost generator $\lambda t \partial_x + \partial_u$ of the Kawahara equation
($\alpha = 0$). -/
def kawaharaBoostVf (lam : ℝ) : PointVectorField2D :=
  { xi := fun p ↦ lam * p.2.1, eta := fun _ ↦ 0, phi := fun _ ↦ 1 }

/-- Definitional formula for `Papers.arxiv_2104_01427.kawaharaBoostVf`. -/
lemma kawaharaBoostVf_def (lam : ℝ) :
    kawaharaBoostVf lam = { xi := fun p ↦ lam * p.2.1, eta := fun _ ↦ 0, phi := fun _ ↦ 1 } :=
  rfl

/-- Spatial component of `Papers.arxiv_2104_01427.kawaharaBoostVf`. -/
@[simp, grind =] lemma kawaharaBoostVf_xi (lam : ℝ) (p : ℝ × ℝ × ℝ) :
    (kawaharaBoostVf lam).xi p = lam * p.2.1 :=
  rfl

/-- Temporal component of `Papers.arxiv_2104_01427.kawaharaBoostVf`. -/
@[simp, grind =] lemma kawaharaBoostVf_eta (lam : ℝ) (p : ℝ × ℝ × ℝ) :
    (kawaharaBoostVf lam).eta p = 0 :=
  rfl

/-- Dependent component of `Papers.arxiv_2104_01427.kawaharaBoostVf`. -/
@[simp, grind =] lemma kawaharaBoostVf_phi (lam : ℝ) (p : ℝ × ℝ × ℝ) :
    (kawaharaBoostVf lam).phi p = 1 :=
  rfl

/-- Commutator $[X_1, \lambda t \partial_x + \partial_u] = \lambda X_2$ extending the translation
algebra for the Kawahara specialization ($\alpha = 0$). -/
theorem lieBracket_timeTransVf_kawaharaBoostVf (lam : ℝ) :
    timeTransVf.lieBracket (kawaharaBoostVf lam) = lam • spaceTransVf := by
  have h1 : (kawaharaBoostVf lam).xi = fun p : ℝ × ℝ × ℝ ↦ lam * p.2.1 := rfl
  have h2 : (kawaharaBoostVf lam).eta = fun _ : ℝ × ℝ × ℝ ↦ (0 : ℝ) := rfl
  have h3 : (kawaharaBoostVf lam).phi = fun _ : ℝ × ℝ × ℝ ↦ (1 : ℝ) := rfl
  have ht1 : timeTransVf.xi = fun _ : ℝ × ℝ × ℝ ↦ (0 : ℝ) := funext timeTransVf_xi
  have ht2 : timeTransVf.eta = fun _ : ℝ × ℝ × ℝ ↦ (1 : ℝ) := funext timeTransVf_eta
  have ht3 : timeTransVf.phi = fun _ : ℝ × ℝ × ℝ ↦ (0 : ℝ) := funext timeTransVf_phi
  ext p
  · rw [PointVectorField2D.lieBracket_xi, timeTransVf_def, h1,
      PointVectorField2D.actionBase_transT (differentiableAt_snd.fst.const_mul lam),
      partialT_smul, partialT_snd_fst, ht1, PointVectorField2D.actionBase_const, sub_zero,
      PointVectorField2D.smul_xi, spaceTransVf_xi, mul_one]
  · simp [h2, ht2]
  · simp [h3, ht3]

/-- Adjoint action $\mathrm{Ad}(\exp(\varepsilon X_1))(\lambda t \partial_x + \partial_u) =
(\lambda t \partial_x + \partial_u) + \varepsilon \lambda X_2$. -/
theorem adjointAction_timeTransVf_kawaharaBoostVf (lam ε : ℝ) :
    timeTransVf.adjointAction ε (kawaharaBoostVf lam) =
      kawaharaBoostVf lam + (ε * lam) • spaceTransVf := by
  have h2 : timeTransVf.lieBracket (timeTransVf.lieBracket (kawaharaBoostVf lam)) = 0 := by
    rw [lieBracket_timeTransVf_kawaharaBoostVf, PointVectorField2D.lieBracket_smul_right,
      lieBracket_timeTransVf_spaceTransVf, smul_zero]
  rw [PointVectorField2D.adjointAction_of_ad_sq_eq_zero ε h2,
    lieBracket_timeTransVf_kawaharaBoostVf, smul_smul]

section BoostProlong
private lemma prolong5EvolutionAction_kawaharaBoostVf (a lam mu be : ℝ) (j : Jet5Pt2D) :
    (kawaharaBoostVf lam).prolong5EvolutionAction (nlgkJetResidual a lam 0 mu be) j = 0 := by
  have hxi : (kawaharaBoostVf lam).xi = fun p : ℝ × ℝ × ℝ ↦ lam * p.2.1 := rfl
  have heta : (kawaharaBoostVf lam).eta = fun _ : ℝ × ℝ × ℝ ↦ (0 : ℝ) := rfl
  have hphi : (kawaharaBoostVf lam).phi = fun _ : ℝ × ℝ × ℝ ↦ (1 : ℝ) := rfl
  have hdbX : ∀ q1 : Jet1Pt2D, totalDerivBaseX (kawaharaBoostVf lam).xi q1 = 0 := fun q1 ↦ by
    rw [hxi, totalDerivBaseX_smul, totalDerivBaseX_snd_fst, mul_zero]
  have hx : ∀ q1 : Jet1Pt2D, (kawaharaBoostVf lam).prolongX q1 = 0 := fun q1 ↦ by
    simp [PointVectorField2D.prolongX_def, hphi, heta, hdbX]
  have ht : ∀ q1 : Jet1Pt2D, (kawaharaBoostVf lam).prolongT q1 = -lam * q1.2.1 := fun q1 ↦ by
    rw [PointVectorField2D.prolongT_def, hphi, heta, hxi, totalDerivBaseT_const,
      totalDerivBaseT_smul, totalDerivBaseT_snd_fst, totalDerivBaseT_const]; ring
  have hxx : ∀ q2 : Jet2Pt2D, (kawaharaBoostVf lam).prolongXX q2 = 0 := fun q2 ↦ by
    simp [PointVectorField2D.prolongXX_def, funext hx, hdbX, heta]
  have hxxx : ∀ q3 : Jet3Pt2D, (kawaharaBoostVf lam).prolongXXX q3 = 0 := fun q3 ↦ by
    simp [PointVectorField2D.prolongXXX_def, funext hxx, hdbX, heta]
  have hxxxx : ∀ q4 : Jet4Pt2D, (kawaharaBoostVf lam).prolongXXXX q4 = 0 := fun q4 ↦ by
    simp [PointVectorField2D.prolongXXXX_def, funext hxxx, hdbX, heta]
  have hxxxxx : ∀ q5 : Jet5Pt2D, (kawaharaBoostVf lam).prolongXXXXX q5 = 0 := fun q5 ↦ by
    simp [PointVectorField2D.prolongXXXXX_def, funext hxxxx, hdbX, heta]
  rw [prolong5EvolutionAction_nlgkJetResidual_eq, ht, hx, hxxx, hxxxxx]
  simp only [kawaharaBoostVf_phi]; ring
end BoostProlong

/-- Fifth-order prolongation of the Galilean boost `kawaharaBoostVf lam` vanishes identically for
every smooth function `u` in the Kawahara specialization ($\alpha = 0$). -/
theorem prolong5Nlgk_kawaharaBoostVf (a lam mu be : ℝ) {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 6 u p) :
    prolong5Nlgk (kawaharaBoostVf lam) a lam 0 mu be u p = 0 := by
  have h1 : ContDiffAt ℝ 5 (kawaharaBoostVf lam).xi (p.1, p.2, u p) :=
    contDiffAt_const.mul contDiffAt_snd.fst
  rw [← prolong5EvolutionAction_nlgkJetResidual_jet5Ext2D_eq a lam 0 mu be h1 contDiffAt_const
      contDiffAt_const hu]
  exact prolong5EvolutionAction_kawaharaBoostVf a lam mu be _

/-- `kawaharaBoostVf lam` is a Lie point symmetry of the Kawahara specialization ($\alpha = 0$) of
the NLGK equation. -/
theorem isNlgkJetSymmetry_kawaharaBoostVf (a lam mu be : ℝ) :
    IsNlgkJetSymmetry a lam 0 mu be (kawaharaBoostVf lam) := by
  rw [isNlgkJetSymmetry_iff]
  intro j _
  exact prolong5EvolutionAction_kawaharaBoostVf a lam mu be j

/-! ### Characteristic Lagrange invariants (`Eqs. (2.15)–(2.16)`) -/

/-- The characteristic coordinate $z = x - c t$ is constant along the integral curves
$s \mapsto (x_0 + c s, t_0 + s)$ of $X_1 + c X_2 = \partial_t + c \partial_x$, hence has zero
directional derivative (`Eqs. (2.15)–(2.16)`). -/
theorem hasDerivAt_charLine (x₀ t₀ c s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (x₀ + c * r) - c * (t₀ + r)) 0 s ∧
      (x₀ + c * s) - c * (t₀ + s) = x₀ - c * t₀ := by
  have hconst : (fun r : ℝ ↦ (x₀ + c * r) - c * (t₀ + r)) = fun _ ↦ x₀ - c * t₀ :=
    funext fun r ↦ by ring
  refine ⟨?_, by ring⟩
  rw [hconst]
  exact hasDerivAt_const s (x₀ - c * t₀)

private lemma partials_z_sub (c : ℝ) (p : ℝ × ℝ × ℝ) :
    partialX (fun q : ℝ × ℝ × ℝ ↦ q.1 - c * q.2.1) p = 1 ∧
      partialT (fun q : ℝ × ℝ × ℝ ↦ q.1 - c * q.2.1) p = -c ∧
      partialU (fun q : ℝ × ℝ × ℝ ↦ q.1 - c * q.2.1) p = 0 := by
  have h1 : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ q.1) p := differentiableAt_fst
  have h2 : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ c * q.2.1) p :=
    differentiableAt_snd.fst.const_mul c
  refine ⟨?_, ?_, ?_⟩
  · rw [partialX_sub h1 h2, partialX_fst, partialX_smul, partialX_snd_fst]; ring
  · rw [partialT_sub h1 h2, partialT_fst, partialT_smul, partialT_snd_fst]; ring
  · rw [partialU_sub h1 h2, partialU_fst, partialU_smul, partialU_snd_fst]; ring

/-- The vector field `nlgkGenVf 1 c` ($X_1 + c X_2 = \partial_t + c \partial_x$) annihilates the
traveling-wave coordinate $z(x, t, u) = x - c t$ identically (`Eq. (2.16)`). -/
theorem actionBase_nlgkGenVf_z_eq_zero (c : ℝ) (p : ℝ × ℝ × ℝ) :
    (nlgkGenVf 1 c).actionBase (fun q : ℝ × ℝ × ℝ ↦ q.1 - c * q.2.1) p = 0 := by
  have hd : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ q.1 - c * q.2.1) p :=
    differentiableAt_fst.sub (differentiableAt_snd.fst.const_mul c)
  obtain ⟨hx, ht, hu⟩ := partials_z_sub c p
  rw [PointVectorField2D.actionBase_eq_coord_sum _ hd, hx, ht, hu]
  simp only [nlgkGenVf_xi, nlgkGenVf_eta, nlgkGenVf_phi]; ring

/-- The traveling-wave coordinate $z(x, t, u) = x - c t$ is globally invariant under
`nlgkGenVf 1 c` (`Eq. (2.16)`). -/
theorem isInvariantFuncOn_nlgkGenVf_z (c : ℝ) :
    (nlgkGenVf 1 c).IsInvariantFuncOn Set.univ (fun q : ℝ × ℝ × ℝ ↦ q.1 - c * q.2.1) := by
  rw [PointVectorField2D.isInvariantFuncOn_iff]
  intro p _; exact actionBase_nlgkGenVf_z_eq_zero c p

/-- Every differentiable traveling wave $u(x, t) = W(x - c t)$ is globally an invariant surface of
`nlgkGenVf 1 c` (`Eq. (2.16)`). -/
theorem isInvariantSurfaceOn_nlgkGenVf_travelingWave (c : ℝ) {W : ℝ → ℝ}
    (hW : Differentiable ℝ W) :
    (nlgkGenVf 1 c).IsInvariantSurfaceOn Set.univ (fun q : ℝ × ℝ ↦ W (q.1 - c * q.2)) := by
  have heq : nlgkGenVf 1 c = c • PointVectorField2D.transX + PointVectorField2D.transT := by
    rw [nlgkGenVf_def, timeTransVf_def, spaceTransVf_def, one_smul, add_comm]
  rw [heq]
  exact EvolutionSymmetry.isInvariantSurfaceOn_travelingWave c hW

/-- A function $u : \mathbb{R}^2 \to \mathbb{R}$ is invariant under the characteristic translation
flow $(x, t) \mapsto (x + c s, t + s)$ if and only if it factors through $z = x - c t$ as
$u(x, t) = U(x - c t)$ (`Eq. (2.16)`). -/
theorem invariant_factor_through_sub (c : ℝ) (u : ℝ × ℝ → ℝ) :
    (∀ x t s : ℝ, u (x + c * s, t + s) = u (x, t)) ↔
      (∃ U : ℝ → ℝ, ∀ x t : ℝ, u (x, t) = U (x - c * t)) := by
  constructor
  · intro hinv
    refine ⟨fun z ↦ u (z, 0), fun x t ↦ ?_⟩
    have h := hinv (x - c * t) 0 t
    have hx : (x - c * t) + c * t = x := by ring
    have ht : (0 : ℝ) + t = t := zero_add t
    rwa [hx, ht] at h
  · rintro ⟨U, hU⟩ x t s
    rw [hU (x + c * s) (t + s), hU x t]; congr 1; ring

/-! ### Source discrepancy witnesses (`Eqs. (2.11)` and `(2.15)`) -/

/-- Literal left-hand side of Eq. `(2.11)` in `arXiv:2104.01427`, which evaluates partial
derivatives of $\phi$ alongside prolongation coefficients of $V$ and replaces $\alpha$ with $a$:
$\phi_t + a \phi_x + \lambda \phi \phi_x - a \phi^2 \eta^x + \mu \eta^{xxx} +
\beta \eta^{xxxxx}$. -/
def paperLiteralEq211 (a lam mu be : ℝ) (V : PointVectorField2D) (u : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  partialT V.phi (p.1, p.2, u p) + a * partialX V.phi (p.1, p.2, u p) +
    lam * V.phi (p.1, p.2, u p) * partialX V.phi (p.1, p.2, u p) -
    a * V.phi (p.1, p.2, u p) ^ 2 * nlgkProlongX 1 V u p +
    mu * nlgkProlongX 3 V u p + be * nlgkProlongX 5 V u p

/-- Definitional formula for `Papers.arxiv_2104_01427.paperLiteralEq211`. -/
lemma paperLiteralEq211_def (a lam mu be : ℝ) (V : PointVectorField2D) (u : ℝ × ℝ → ℝ) :
    paperLiteralEq211 a lam mu be V u = fun p ↦
      partialT V.phi (p.1, p.2, u p) + a * partialX V.phi (p.1, p.2, u p) +
        lam * V.phi (p.1, p.2, u p) * partialX V.phi (p.1, p.2, u p) -
        a * V.phi (p.1, p.2, u p) ^ 2 * nlgkProlongX 1 V u p +
        mu * nlgkProlongX 3 V u p + be * nlgkProlongX 5 V u p :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2104_01427.paperLiteralEq211`. -/
@[simp, grind =] lemma paperLiteralEq211_apply (a lam mu be : ℝ) (V : PointVectorField2D)
    (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    paperLiteralEq211 a lam mu be V u p =
      partialT V.phi (p.1, p.2, u p) + a * partialX V.phi (p.1, p.2, u p) +
        lam * V.phi (p.1, p.2, u p) * partialX V.phi (p.1, p.2, u p) -
        a * V.phi (p.1, p.2, u p) ^ 2 * nlgkProlongX 1 V u p +
        mu * nlgkProlongX 3 V u p + be * nlgkProlongX 5 V u p :=
  rfl

/-- Discrepancy witness for Eq. `(2.11)`: the vertical field shift
$V = \partial_u = \mathrm{transU}$ satisfies literal Eq. `(2.11)` identically for every smooth
`u : ℝ × ℝ → ℝ`, yet violates the true fifth-order symmetry condition
$\mathrm{Pr}^{(5)} V(\Delta_1) = 0$ on the Figure 1 NLGK solution at $(x, t) =
(\mathrm{artanh}(1/2), 0)$. -/
theorem paperLiteralEq211_constU_ne_true :
    let V : PointVectorField2D := PointVectorField2D.transU
    (∀ (u : ℝ × ℝ → ℝ), ContDiff ℝ ⊤ u →
        ∀ p : ℝ × ℝ, paperLiteralEq211 1 (32 / 15) (2 / 45) (1 / 180) V u p = 0) ∧
      prolong5Nlgk V 1 (32 / 15) 2 (2 / 45) (1 / 180)
        (fun q ↦ fig1Wave q.1 q.2) (Real.artanh (1 / 2), 0) ≠ 0 := by
  intro V
  have hphi : V.phi = fun _ ↦ (1 : ℝ) := funext PointVectorField2D.transU_phi
  have hproX : ∀ (k : ℕ), 1 ≤ k → ∀ (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ), nlgkProlongX k V u p = 0 := by
    intro k hk u p
    obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
    have hchar : (fun q : ℝ × ℝ ↦ V.characteristic (jet1Ext2D u q.1 q.2)) = fun _ ↦ (1 : ℝ) :=
      funext fun _ ↦ PointVectorField2D.characteristic_transU _
    rw [nlgkProlongX_apply, PointVectorField2D.prolongSpatialIter_def,
      PointVectorField2D.prolongMixedEvolution_def, hchar]
    simp only [V, PointVectorField2D.transU_xi, PointVectorField2D.transU_eta, zero_mul, add_zero]
    rw [partialXT_def]; simp [iteratedDeriv_const]
  constructor
  · intro u _ p
    rw [paperLiteralEq211_apply, hphi, hproX 1 (by omega), hproX 3 (by omega), hproX 5 (by omega)]
    simp
  · set x₀ : ℝ := Real.artanh (1 / 2)
    have htanh_val : Real.tanh x₀ = 1 / 2 := Real.tanh_artanh ⟨by norm_num, by norm_num⟩
    have hfig_eq : (fun q : ℝ × ℝ ↦ fig1Wave q.1 q.2) =
        fun q ↦ tanhPolyFun (Polynomial.X ^ 2) (q.1 - (7 / 5) * q.2) := by
      ext q; simp [fig1Wave_def, tanhSet1Wave_apply]; ring
    have hfig_cd : ContDiff ℝ ⊤ (fun q : ℝ × ℝ ↦ fig1Wave q.1 q.2) := by
      rw [hfig_eq]
      exact (contDiff_tanhPolyFun (Polynomial.X ^ 2)).comp
        (contDiff_fst.sub (contDiff_const.mul contDiff_snd))
    have hproT : nlgkProlongT V (fun q ↦ fig1Wave q.1 q.2) (x₀, 0) = 0 := by
      rw [nlgkProlongT_eq_prolongT ((funext PointVectorField2D.transU_xi).symm ▸ contDiffAt_const)
        ((funext PointVectorField2D.transU_eta).symm ▸ contDiffAt_const)
        (hphi.symm ▸ contDiffAt_const) (hfig_cd.contDiffAt.of_le le_top)]
      exact PointVectorField2D.prolongT_transU _
    have hwave0 : fig1Wave x₀ 0 = 1 / 4 := by
      rw [fig1Wave_def, tanhSet1Wave_apply]
      have harg : x₀ - ((5 * 1 + 2 * 1 ^ 2) / 5) * 0 = x₀ := by ring
      rw [harg, htanh_val]; norm_num
    have hux0 : dxIter 1 (fun q ↦ fig1Wave q.1 q.2) (x₀, 0) = 3 / 4 := by
      rw [dxIter_one, show (fun y : ℝ ↦ fig1Wave y 0) = tanhPolyFun (Polynomial.X ^ 2) from
          funext fun y ↦ by simp [fig1Wave_def, tanhSet1Wave_apply],
        ← iteratedDeriv_one, iteratedDeriv_one_tanhPolyFun]
      simp only [Polynomial.derivative_pow, Nat.cast_ofNat, Polynomial.derivative_X, mul_one,
        Nat.reduceSub, pow_one, Polynomial.eval_mul, Polynomial.eval_X, htanh_val]
      norm_num
    rw [prolong5Nlgk_apply, hproT, hproX 1 (by omega), hproX 3 (by omega), hproX 5 (by omega),
      hwave0, hux0]
    simp only [V, PointVectorField2D.transU_phi]; norm_num

/-- Vector field `(1, c, 0)` corresponding to the swapped characteristic system
$\frac{dx}{1} = \frac{dt}{c} = \frac{du}{0}$ printed in Eq. `(2.15)` of `arXiv:2104.01427` for
$X = X_1 + c X_2 = \partial_t + c \partial_x$. -/
def paperLiteralEq215Vf (c : ℝ) : PointVectorField2D :=
  { xi := fun _ ↦ 1, eta := fun _ ↦ c, phi := fun _ ↦ 0 }

/-- Definitional formula for `Papers.arxiv_2104_01427.paperLiteralEq215Vf`. -/
lemma paperLiteralEq215Vf_def (c : ℝ) :
    paperLiteralEq215Vf c = { xi := fun _ ↦ 1, eta := fun _ ↦ c, phi := fun _ ↦ 0 } :=
  rfl

/-- Spatial component of `Papers.arxiv_2104_01427.paperLiteralEq215Vf`. -/
@[simp, grind =] lemma paperLiteralEq215Vf_xi (c : ℝ) (p : ℝ × ℝ × ℝ) :
    (paperLiteralEq215Vf c).xi p = 1 :=
  rfl

/-- Temporal component of `Papers.arxiv_2104_01427.paperLiteralEq215Vf`. -/
@[simp, grind =] lemma paperLiteralEq215Vf_eta (c : ℝ) (p : ℝ × ℝ × ℝ) :
    (paperLiteralEq215Vf c).eta p = c :=
  rfl

/-- Dependent component of `Papers.arxiv_2104_01427.paperLiteralEq215Vf`. -/
@[simp, grind =] lemma paperLiteralEq215Vf_phi (c : ℝ) (p : ℝ × ℝ × ℝ) :
    (paperLiteralEq215Vf c).phi p = 0 :=
  rfl

/-- Discrepancy witness for Eq. `(2.15)`: acting on the traveling-wave coordinate $z = x - c t$,
the printed vector field `(1, c, 0)` yields $1 - c^2$ rather than $0$, which equals $-24/25 \neq 0$
at the Figure 1 wave speed $c = 7/5$. -/
theorem actionBase_paperLiteralEq215Vf_z (c : ℝ) (p : ℝ × ℝ × ℝ) :
    (paperLiteralEq215Vf c).actionBase (fun q : ℝ × ℝ × ℝ ↦ q.1 - c * q.2.1) p = 1 - c ^ 2 := by
  have hd : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ q.1 - c * q.2.1) p :=
    differentiableAt_fst.sub (differentiableAt_snd.fst.const_mul c)
  obtain ⟨hx, ht, hu⟩ := partials_z_sub c p
  rw [PointVectorField2D.actionBase_eq_coord_sum _ hd, hx, ht, hu]
  simp only [paperLiteralEq215Vf_xi, paperLiteralEq215Vf_eta, paperLiteralEq215Vf_phi]
  ring

/-- Evaluation of `actionBase_paperLiteralEq215Vf_z` at the Figure 1 wave speed $c = 7/5$. -/
theorem actionBase_paperLiteralEq215Vf_z_fig1 (p : ℝ × ℝ × ℝ) :
    (paperLiteralEq215Vf (7 / 5)).actionBase (fun q : ℝ × ℝ × ℝ ↦ q.1 - (7 / 5) * q.2.1) p =
      -24 / 25 ∧
    (paperLiteralEq215Vf (7 / 5)).actionBase (fun q : ℝ × ℝ × ℝ ↦ q.1 - (7 / 5) * q.2.1) p ≠ 0 := by
  rw [actionBase_paperLiteralEq215Vf_z]
  norm_num

end Papers.arxiv_2104_01427

end
