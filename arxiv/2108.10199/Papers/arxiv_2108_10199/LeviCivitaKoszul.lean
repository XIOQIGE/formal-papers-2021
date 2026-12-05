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

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2108_10199.AlmostLeibniz

import Mathlib.LinearAlgebra.Matrix.BilinearForm
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# `E`-Levi-Civita Connections, `E`-Koszul Connections, and Admissible Decomposition

Formalizes `E`-Levi-Civita and `E`-Koszul connections from Section 3 of `arXiv:2108.10199`
(lines 951–1028, Propositions `pc13`–`pc14`, Eqs. `ec55`–`ec58`):
- `IsELeviCivita`, `eKoszulRHS`, `IsEKoszul`, `isEKoszul_iff_modifiedLHS` (`ec55`–`ec56`);
- `eTorsionCoeff_of_isEKoszul`, `eNonMetricity_localFrame_of_isEKoszul`, `pc13`
  (`isELeviCivita_iff_isAdmissible_and_isEKoszul`), nonexistence for non-anti-commutable
  algebroids, and automatic metric-compatibility on `metricSharpLocality` algebroids;
- `almostLieLeviCivita` via `EMetric.sharp`, existence/uniqueness, Schouten decomposition
  `admissible_decomposition` (`pc14`, `ec57`), `isELeviCivita_iff_eq_almostLieLeviCivita`,
  `eFrameInvMetricMatrix`, and component decomposition `eConnCoeff_decomposition` (`ec58`).

## Source correspondence

* `main.tex` (`arXiv:2108.10199`, Section 3, lines 951–1028,
  `pc13`, `pc14`, `ec55`–`ec58`).

## Formalization notes

* `main.tex:973–974` (proof of `pc13`): prints
  `T(\nabla)^a_{bc} = \frac{1}{2}\{\gamma(\nabla)^a_{bc} - \gamma(\nabla)^a_{cb}\}` and
  `Q(\nabla, g)_{abc} = \frac{1}{2}\{\gamma(\nabla)^f_{bc} - \gamma(\nabla)^f_{cb}\} g_{fa}`
  instead of `-\frac{1}{2}\{\gamma(\nabla)^a_{bc} + \gamma(\nabla)^a_{cb}\}` and
  `\frac{1}{2}\{\gamma(\nabla)^f_{bc} + \gamma(\nabla)^f_{cb}\} g_{fa}` (`main.tex:968–969`
  have the exact signs).
* `main.tex:1018` (proof of `pc14`): intermediate display prints `-g(T(\nabla)(u, w), w)`
  instead of `-g(T(\nabla)(u, w), v)` (Proposition `pc14` / `ec57` itself is exact).
-/

public section

noncomputable section

open Bundle Manifold Module TauCeti
open scoped ContDiff

namespace Papers.arxiv_2108_10199

open AnchoredBundle

section AlmostLieKoszul

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  {A : AnchoredBundle I F V}

private lemma almostLie_bracket_smul_left (B_lie : AlmostLieAlgebroid A)
    (f : C^∞⟮I, M; ℝ⟯) (u v : Cₛ^∞⟮I; F, V⟯) :
    B_lie.bracket (f • u) v = -A.anchorDeriv v f • u + f • B_lie.bracket u v := by
  rw [B_lie.bracket_antisymm, B_lie.bracket_smul_right, B_lie.bracket_antisymm v u]
  simp [smul_neg, add_comm]

/-- The Koszul `E`-`1`-form `w ↦ 2⁻¹ • (...)` for an almost-Lie algebroid `B_lie` and `E`-metric
`g` (`main.tex:951`, `994`, `1003`). -/
def almostLieKoszulForm (B_lie : AlmostLieAlgebroid A) (g : EMetric I F V)
    (u v : Cₛ^∞⟮I; F, V⟯) : EOneForm I F V where
  toFun w :=
    (2⁻¹ : ℝ) •
      (A.anchorDeriv u (g.toEBilinearForm v w) + A.anchorDeriv v (g.toEBilinearForm u w) -
        A.anchorDeriv w (g.toEBilinearForm u v) -
        g.toEBilinearForm (B_lie.bracket v w) u - g.toEBilinearForm (B_lie.bracket u w) v +
        g.toEBilinearForm (B_lie.bracket u v) w)
  map_add' w₁ w₂ := by
    ext x
    simp only [anchorDeriv_add_right, anchorDeriv_add_left, map_add, LinearMap.add_apply,
      ContMDiffMap.coe_smul, ContMDiffMap.coe_add, ContMDiffMap.coe_sub, Pi.smul_apply,
      Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    ring
  map_smul' f w := by
    ext x
    simp only [EBilinearForm.map_smul_right, anchorDeriv_mul_right, anchorDeriv_smul_left,
      B_lie.bracket_smul_right, EBilinearForm.map_add_left, EBilinearForm.map_smul_left,
      RingHom.id_apply, ContMDiffMap.coe_smul, ContMDiffMap.coe_add, ContMDiffMap.coe_sub,
      ContMDiffMap.coe_mul, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul,
      EMetric.toEBilinearForm_apply]
    rw [g.apply_comm x (w x) (u x), g.apply_comm x (w x) (v x)]; ring

@[simp]
theorem almostLieKoszulForm_apply (B_lie : AlmostLieAlgebroid A) (g : EMetric I F V)
    (u v w : Cₛ^∞⟮I; F, V⟯) :
    almostLieKoszulForm B_lie g u v w =
      (2⁻¹ : ℝ) •
        (A.anchorDeriv u (g.toEBilinearForm v w) + A.anchorDeriv v (g.toEBilinearForm u w) -
          A.anchorDeriv w (g.toEBilinearForm u v) -
          g.toEBilinearForm (B_lie.bracket v w) u - g.toEBilinearForm (B_lie.bracket u w) v +
          g.toEBilinearForm (B_lie.bracket u v) w) := by
  rw [almostLieKoszulForm]; rfl

private lemma almostLieKoszulForm_smul_left (B_lie : AlmostLieAlgebroid A) (g : EMetric I F V)
    (f : C^∞⟮I, M; ℝ⟯) (u v : Cₛ^∞⟮I; F, V⟯) :
    almostLieKoszulForm B_lie g (f • u) v = f • almostLieKoszulForm B_lie g u v := by
  ext w x
  simp only [almostLieKoszulForm_apply, anchorDeriv_smul_left, EBilinearForm.map_smul_left,
    anchorDeriv_mul_right, EBilinearForm.map_smul_right, almostLie_bracket_smul_left,
    EBilinearForm.map_add_left, LinearMap.smul_apply, ContMDiffMap.coe_smul,
    ContMDiffMap.coe_add, ContMDiffMap.coe_sub, ContMDiffMap.coe_mul, ContMDiffMap.coe_neg,
    Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, smul_eq_mul,
    EMetric.toEBilinearForm_apply]
  rw [g.apply_comm x (u x) (w x), g.apply_comm x (u x) (v x)]; ring

private lemma almostLieKoszulForm_leibniz (B_lie : AlmostLieAlgebroid A) (g : EMetric I F V)
    (u : Cₛ^∞⟮I; F, V⟯) (f : C^∞⟮I, M; ℝ⟯) (v : Cₛ^∞⟮I; F, V⟯) :
    almostLieKoszulForm B_lie g u (f • v) =
      A.anchorDeriv u f • g.toEBilinearForm.toFun v + f • almostLieKoszulForm B_lie g u v := by
  ext w x
  simp only [almostLieKoszulForm_apply, EBilinearForm.map_smul_left, anchorDeriv_mul_right,
    anchorDeriv_smul_left, EBilinearForm.map_smul_right, almostLie_bracket_smul_left,
    EBilinearForm.map_add_left, B_lie.bracket_smul_right, LinearMap.add_apply,
    LinearMap.smul_apply, ContMDiffMap.coe_smul, ContMDiffMap.coe_add, ContMDiffMap.coe_sub,
    ContMDiffMap.coe_mul, ContMDiffMap.coe_neg, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
    Pi.mul_apply, Pi.neg_apply, smul_eq_mul]
  change (2⁻¹ : ℝ) * _ = A.anchorDeriv u f x * g.toEBilinearForm v w x + f x * ((2⁻¹ : ℝ) * _)
  simp only [EMetric.toEBilinearForm_apply]
  rw [g.apply_comm x (v x) (u x)]; ring

end AlmostLieKoszul

section KoszulAndLeviCivita

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] {A : AnchoredBundle I F V}

/-! ### 1. `E`-Levi-Civita & `E`-Koszul connections (`ec55`–`ec56`) -/

/-- A linear `E`-connection `∇` is `E`-Levi-Civita for `(B, g)` when it is `E`-metric-`g`-compatible
and `E`-torsion-free (`main.tex:951`). -/
def IsELeviCivita (B : LocalAlmostLeibnizAlgebroid A) (g : EMetric I F V)
    (conn : A.LinearEConn) : Prop :=
  IsEMetricCompatible conn g.toEBilinearForm ∧ eTorsionOp B conn = 0
theorem isELeviCivita_iff (B : LocalAlmostLeibnizAlgebroid A) (g : EMetric I F V)
    (conn : A.LinearEConn) :
    IsELeviCivita B g conn ↔
      IsEMetricCompatible conn g.toEBilinearForm ∧ eTorsionOp B conn = 0 := Iff.rfl

/-- Right-hand side of the modified Koszul formula (`ec56`). -/
def eKoszulRHS (B : LocalAlmostLeibnizAlgebroid A) (conn : A.LinearEConn)
    (g : EMetric I F V) (u v w : Cₛ^∞⟮I; F, V⟯) : C^∞⟮I, M; ℝ⟯ :=
  A.anchorDeriv u (g.toEBilinearForm v w) + A.anchorDeriv v (g.toEBilinearForm u w) -
    A.anchorDeriv w (g.toEBilinearForm u v) -
    g.toEBilinearForm (modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn v w) u -
    g.toEBilinearForm (modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn u w) v +
    g.toEBilinearForm (modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn u v) w
theorem eKoszulRHS_def (B : LocalAlmostLeibnizAlgebroid A) (conn : A.LinearEConn)
    (g : EMetric I F V) (u v w : Cₛ^∞⟮I; F, V⟯) :
    eKoszulRHS B conn g u v w =
      A.anchorDeriv u (g.toEBilinearForm v w) + A.anchorDeriv v (g.toEBilinearForm u w) -
        A.anchorDeriv w (g.toEBilinearForm u v) -
        g.toEBilinearForm (modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn v w) u -
        g.toEBilinearForm (modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn u w) v +
        g.toEBilinearForm (modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn u v) w := by
  rw [eKoszulRHS]

/-- A linear `E`-connection `∇` is `E`-Koszul for `(B, g)` when it satisfies `ec56`. -/
def IsEKoszul (B : LocalAlmostLeibnizAlgebroid A) (g : EMetric I F V)
    (conn : A.LinearEConn) : Prop :=
  ∀ u v w : Cₛ^∞⟮I; F, V⟯, 2 • g.toEBilinearForm (conn u v) w = eKoszulRHS B conn g u v w
theorem isEKoszul_iff (B : LocalAlmostLeibnizAlgebroid A) (g : EMetric I F V)
    (conn : A.LinearEConn) :
    IsEKoszul B g conn ↔
      ∀ u v w : Cₛ^∞⟮I; F, V⟯,
        2 • g.toEBilinearForm (conn u v) w = eKoszulRHS B conn g u v w := Iff.rfl

/-- Equivalence between `IsEKoszul` (`ec56`) and the modified-LHS Koszul equation (`ec55`). -/
theorem isEKoszul_iff_modifiedLHS (B : LocalAlmostLeibnizAlgebroid A) (g : EMetric I F V)
    (conn : A.LinearEConn) :
    IsEKoszul B g conn ↔
      ∀ u v w : Cₛ^∞⟮I; F, V⟯,
        2 • g.toEBilinearForm (conn u v) w -
          g.toEBilinearForm (traceContractL B.locality conn v w) u -
          g.toEBilinearForm (traceContractL B.locality conn u w) v +
          g.toEBilinearForm (traceContractL B.locality conn u v) w =
        A.anchorDeriv u (g.toEBilinearForm v w) + A.anchorDeriv v (g.toEBilinearForm u w) -
          A.anchorDeriv w (g.toEBilinearForm u v) -
          g.toEBilinearForm (B.bracket v w) u - g.toEBilinearForm (B.bracket u w) v +
          g.toEBilinearForm (B.bracket u v) w := by
  rw [isEKoszul_iff]
  refine forall₃_congr fun u v w ↦ ?_
  rw [eKoszulRHS_def, modifiedBracket_apply, modifiedBracket_apply, modifiedBracket_apply,
    EBilinearForm.map_sub_left, EBilinearForm.map_sub_left, EBilinearForm.map_sub_left]
  constructor <;> intro h <;> ext x <;>
    have hx := congrArg (· x) h <;>
    simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_sub, Pi.add_apply, Pi.sub_apply] at hx ⊢ <;>
    linarith

/-- Coordinate-free torsion formula for an `E`-Koszul connection:
`2 • g(T(∇)(u, v), w) = -g([u, v]_E^∇ + [v, u]_E^∇, w)`. -/
theorem two_smul_toEBilinearForm_eTorsionOp_of_isEKoszul (B : LocalAlmostLeibnizAlgebroid A)
    {g : EMetric I F V} {conn : A.LinearEConn} (hK : IsEKoszul B g conn)
    (u v w : Cₛ^∞⟮I; F, V⟯) :
    2 • g.toEBilinearForm (eTorsionOp B conn u v) w =
      -g.toEBilinearForm (modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn u v +
        modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn v u) w := by
  have h1 := hK u v w
  have h2 := hK v u w
  rw [eKoszulRHS_def, g.toEBilinearForm.symm u v] at h1
  rw [eKoszulRHS_def] at h2
  rw [eTorsionOp_apply, EBilinearForm.map_sub_left, EBilinearForm.map_sub_left,
    EBilinearForm.map_add_left, smul_sub, smul_sub, h1, h2, two_smul ℕ]
  abel

/-- Coordinate-free torsion identity for an `E`-Koszul connection:
`2 • T(∇)(u, v) = -([u, v]_E^∇ + [v, u]_E^∇)`. -/
theorem eTorsionOp_of_isEKoszul (B : LocalAlmostLeibnizAlgebroid A) {g : EMetric I F V}
    {conn : A.LinearEConn} (hK : IsEKoszul B g conn) (u v : Cₛ^∞⟮I; F, V⟯) :
    2 • eTorsionOp B conn u v =
      -(modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn u v +
        modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn v u) := by
  refine g.section_eq_of_forall_toEBilinearForm_eq fun w ↦ ?_
  rw [two_smul ℕ, EBilinearForm.map_add_left, EBilinearForm.map_neg_left, ← two_smul ℕ]
  exact two_smul_toEBilinearForm_eTorsionOp_of_isEKoszul B hK u v w

/-- Coordinate-free non-metricity formula for an `E`-Koszul connection:
`2 • Q(∇, g)(u, v, w) = g([v, w]_E^∇ + [w, v]_E^∇, u)`. -/
theorem two_smul_eNonMetricity_of_isEKoszul (B : LocalAlmostLeibnizAlgebroid A)
    {g : EMetric I F V} {conn : A.LinearEConn} (hK : IsEKoszul B g conn)
    (u v w : Cₛ^∞⟮I; F, V⟯) :
    2 • eNonMetricity conn g.toEBilinearForm u v w =
      g.toEBilinearForm (modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn v w +
        modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn w v) u := by
  have h1 := hK u v w
  have h2 := hK u w v
  rw [eKoszulRHS_def] at h1
  rw [eKoszulRHS_def, g.toEBilinearForm.symm w v] at h2
  rw [eNonMetricity_apply, g.toEBilinearForm.symm v (conn u w), EBilinearForm.map_add_left,
    smul_sub, smul_sub, h1, h2, two_smul ℕ]
  abel

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F V I] A in
private lemma eq_of_two_smul_eq {f₁ f₂ : C^∞⟮I, M; ℝ⟯} (h : 2 • f₁ = 2 • f₂) : f₁ = f₂ := by
  have h' := congrArg ((2⁻¹ : ℝ) • ·) h
  have h1 : (2⁻¹ : ℝ) * ((2 : ℕ) : ℝ) = 1 := by norm_num
  simp_rw [← Nat.cast_smul_eq_nsmul ℝ 2, smul_smul, h1, one_smul] at h'
  exact h'

/-! ### 2. Fundamental equivalence `pc13`, local-frame formulas & corollaries -/

/-- Local-frame torsion components (`main.tex:968` and corrected `main.tex:973`) of an
`E`-Koszul connection. -/
theorem eTorsionCoeff_of_isEKoszul (B : LocalAlmostLeibnizAlgebroid A) {g : EMetric I F V}
    {conn : A.LinearEConn} (hK : IsEKoszul B g conn) {x : M} {ι : Type*} [Fintype ι]
    (α : ι → EOneForm I F V) (X : ι → Cₛ^∞⟮I; F, V⟯)
    (hdual : ∀ s : Cₛ^∞⟮I; F, V⟯, s x = ∑ i, (α i s x) • X i x) (a b c : ι) :
    eTorsionCoeff B conn α X x a b c =
        -(2⁻¹ : ℝ) * (modAnholonomyCoeff B.toAlmostLeibnizAlgebroid B.locality conn α X x a b c +
          modAnholonomyCoeff B.toAlmostLeibnizAlgebroid B.locality conn α X x a c b) ∧
      eTorsionCoeff B conn α X x a b c =
        2⁻¹ * (∑ d : ι, ∑ e : ι,
            eConnCoeff conn α X x e d c * localityCoeff B.locality α X x a d e b +
          ∑ d : ι, ∑ e : ι,
            eConnCoeff conn α X x e d b * localityCoeff B.locality α X x a d e c -
          eAnholonomyCoeff B.toAlmostLeibnizAlgebroid α X x a b c -
          eAnholonomyCoeff B.toAlmostLeibnizAlgebroid α X x a c b) := by
  have hmod : eTorsionCoeff B conn α X x a b c =
      -(2⁻¹ : ℝ) * (modAnholonomyCoeff B.toAlmostLeibnizAlgebroid B.locality conn α X x a b c +
        modAnholonomyCoeff B.toAlmostLeibnizAlgebroid B.locality conn α X x a c b) := by
    have h0 := congrArg (fun s ↦ α a s x) (eTorsionOp_of_isEKoszul B hK (X b) (X c))
    simp only [two_smul ℕ, map_add, map_neg, ContMDiffMap.coe_add, ContMDiffMap.coe_neg,
      Pi.add_apply, Pi.neg_apply, ← eTorsionCoeff_def, ← modAnholonomyCoeff_def] at h0
    linarith
  refine ⟨hmod, ?_⟩
  rw [hmod, modAnholonomyCoeff_localFrame B.toAlmostLeibnizAlgebroid B.locality conn α X hdual,
    modAnholonomyCoeff_localFrame B.toAlmostLeibnizAlgebroid B.locality conn α X hdual]
  ring

/-- Local-frame non-metricity components (`main.tex:969` and corrected `main.tex:974`) of an
`E`-Koszul connection. -/
theorem eNonMetricity_localFrame_of_isEKoszul (B : LocalAlmostLeibnizAlgebroid A)
    {g : EMetric I F V} {conn : A.LinearEConn} (hK : IsEKoszul B g conn) {x : M}
    {ι : Type*} [Fintype ι] (α : ι → EOneForm I F V) (X : ι → Cₛ^∞⟮I; F, V⟯)
    (hdual : ∀ s : Cₛ^∞⟮I; F, V⟯, s x = ∑ i, (α i s x) • X i x) (a b c : ι) :
    eNonMetricity conn g.toEBilinearForm (X a) (X b) (X c) x =
        2⁻¹ * ∑ f : ι,
          (modAnholonomyCoeff B.toAlmostLeibnizAlgebroid B.locality conn α X x f b c +
            modAnholonomyCoeff B.toAlmostLeibnizAlgebroid B.locality conn α X x f c b) *
            g x (X f x) (X a x) ∧
      eNonMetricity conn g.toEBilinearForm (X a) (X b) (X c) x =
        2⁻¹ * ∑ f : ι,
          (eAnholonomyCoeff B.toAlmostLeibnizAlgebroid α X x f b c +
            eAnholonomyCoeff B.toAlmostLeibnizAlgebroid α X x f c b -
            ∑ d : ι, ∑ e : ι,
              eConnCoeff conn α X x e d c * localityCoeff B.locality α X x f d e b -
            ∑ d : ι, ∑ e : ι,
              eConnCoeff conn α X x e d b * localityCoeff B.locality α X x f d e c) *
            g x (X f x) (X a x) := by
  have hmod : eNonMetricity conn g.toEBilinearForm (X a) (X b) (X c) x =
      2⁻¹ * ∑ f : ι,
        (modAnholonomyCoeff B.toAlmostLeibnizAlgebroid B.locality conn α X x f b c +
          modAnholonomyCoeff B.toAlmostLeibnizAlgebroid B.locality conn α X x f c b) *
          g x (X f x) (X a x) := by
    let u := modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn (X b) (X c) +
      modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn (X c) (X b)
    have hx := congrArg (· x) (two_smul_eNonMetricity_of_isEKoszul B hK (X a) (X b) (X c))
    have hgu : g.toEBilinearForm u (X a) x =
        ∑ f : ι, (modAnholonomyCoeff B.toAlmostLeibnizAlgebroid B.locality conn α X x f b c +
          modAnholonomyCoeff B.toAlmostLeibnizAlgebroid B.locality conn α X x f c b) *
          g x (X f x) (X a x) := by
      rw [EMetric.toEBilinearForm_apply, hdual u, map_sum, FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [map_smul, smul_apply, smul_eq_mul]
      simp only [u, map_add, ContMDiffMap.coe_add, Pi.add_apply, modAnholonomyCoeff_def]
    rw [two_smul ℕ, ContMDiffMap.coe_add, Pi.add_apply] at hx
    linarith
  refine ⟨hmod, ?_⟩
  rw [hmod]; congr 1; refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [modAnholonomyCoeff_localFrame B.toAlmostLeibnizAlgebroid B.locality conn α X hdual f b c,
    modAnholonomyCoeff_localFrame B.toAlmostLeibnizAlgebroid B.locality conn α X hdual f c b]; ring

/-- **Fundamental equivalence (`pc13`)**: a linear `E`-connection is `E`-Levi-Civita if and only
if it is admissible and `E`-Koszul. -/
theorem isELeviCivita_iff_isAdmissible_and_isEKoszul (B : LocalAlmostLeibnizAlgebroid A)
    (g : EMetric I F V) (conn : A.LinearEConn) :
    IsELeviCivita B g conn ↔
      IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn ∧ IsEKoszul B g conn := by
  constructor
  · rintro ⟨hQ, hT⟩
    refine ⟨isAdmissibleConn_of_eTorsion_eq_zero B conn hT, fun u v w ↦ ?_⟩
    have hQ' := (isEMetricCompatible_iff conn g.toEBilinearForm).1 hQ
    have hm (a b : Cₛ^∞⟮I; F, V⟯) :
        modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn a b = conn a b - conn b a := by
      have h0 := congrArg (fun T ↦ T a b) hT
      simp only [LinearMap.zero_apply, eTorsionOp_apply, sub_eq_zero] at h0
      exact h0.symm
    rw [eKoszulRHS_def, hQ' u v w, hQ' v u w, hQ' w u v, hm v w, hm u w, hm u v,
      EBilinearForm.map_sub_left, EBilinearForm.map_sub_left, EBilinearForm.map_sub_left,
      g.toEBilinearForm.symm v (conn u w), g.toEBilinearForm.symm u (conn v w),
      g.toEBilinearForm.symm u (conn w v), two_smul ℕ]
    abel
  · rintro ⟨hadm, hK⟩
    have hanti := (modifiedBracket_antisymm_iff B.toAlmostLeibnizAlgebroid B.locality conn).2 hadm
    have hsum (a b : Cₛ^∞⟮I; F, V⟯) :
        modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn a b +
          modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn b a = 0 := by
      rw [hanti a b, neg_add_cancel]
    constructor
    · rw [isEMetricCompatible_iff]; intro u v w
      have h0 := two_smul_eNonMetricity_of_isEKoszul B hK u v w
      rw [hsum v w, EBilinearForm.map_zero_left, ← smul_zero 2] at h0
      have h0' := eq_of_two_smul_eq h0
      rw [eNonMetricity_apply, sub_sub] at h0'; exact sub_eq_zero.mp h0'
    · ext u v x
      have hT0 : eTorsionOp B conn u v = 0 := by
        refine g.section_eq_of_forall_toEBilinearForm_eq fun w ↦ ?_
        have h0 := two_smul_toEBilinearForm_eTorsionOp_of_isEKoszul B hK u v w
        rw [hsum u v, EBilinearForm.map_zero_left, neg_zero, ← smul_zero 2] at h0
        rw [eq_of_two_smul_eq h0, EBilinearForm.map_zero_left]
      simp [hT0]

/-- On a local almost-Leibniz algebroid admitting no admissible linear `E`-connection, no
`E`-torsion-free linear `E`-connection exists (`main.tex:994`). -/
theorem not_exists_eTorsionFree_of_not_antiCommutable (B : LocalAlmostLeibnizAlgebroid A)
    (h : ¬ ∃ conn : A.LinearEConn, IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn) :
    ¬ ∃ conn : A.LinearEConn, eTorsionOp B conn = 0 := by
  rintro ⟨conn, hT⟩; exact h ⟨conn, isAdmissibleConn_of_eTorsion_eq_zero B conn hT⟩

/-- On a local almost-Leibniz algebroid admitting no admissible linear `E`-connection, no
`E`-Levi-Civita connection exists (`main.tex:994`). -/
theorem not_exists_eLeviCivita_of_not_antiCommutable (B : LocalAlmostLeibnizAlgebroid A)
    (g : EMetric I F V)
    (h : ¬ ∃ conn : A.LinearEConn, IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn) :
    ¬ ∃ conn : A.LinearEConn, IsELeviCivita B g conn := by
  rintro ⟨conn, hLC⟩; exact not_exists_eTorsionFree_of_not_antiCommutable B h ⟨conn, hLC.2⟩

/-- Admissibility for `g.metricSharpLocality` on an almost-Courant-type bracket is equivalent to
`E`-metric-`g`-compatibility (`pc4`). -/
theorem isAdmissibleConn_metricSharp_iff (B : AlmostLeibnizAlgebroid A) (g : EMetric I F V)
    (hsymm : ∀ u v : Cₛ^∞⟮I; F, V⟯,
      B.bracket u v + B.bracket v u = g.sharp (A.anchorCoboundary (g.toEBilinearForm u v)))
    (conn : A.LinearEConn) :
    IsAdmissibleConn B g.metricSharpLocality conn ↔
      IsEMetricCompatible conn g.toEBilinearForm := by
  rw [isAdmissibleConn_iff, isEMetricCompatible_iff]
  constructor
  · intro hadm w u v
    have h1 := hadm u v
    rw [hsymm u v, g.traceContractL_metricSharp, g.traceContractL_metricSharp, ← map_add] at h1
    have hform := congrArg (fun α : EOneForm I F V ↦ α w) (g.sharp_injective h1)
    simp only [anchorCoboundary_apply, LinearMap.add_apply, g.connPairingOneForm_apply] at hform
    rw [hform, g.toEBilinearForm.symm u (conn w v)]
  · intro hcomp u v
    rw [hsymm u v, g.traceContractL_metricSharp, g.traceContractL_metricSharp, ← map_add]
    congr 1; ext w
    rw [anchorCoboundary_apply, LinearMap.add_apply, g.connPairingOneForm_apply,
      g.connPairingOneForm_apply, hcomp w u v, g.toEBilinearForm.symm u (conn w v)]

/-- When `B` has `g.metricSharpLocality` and symmetric bracket `g.sharp (D(g(u, v)))`
(e.g. an almost-Courant algebroid), any `E`-torsion-free connection is automatically
`E`-metric-`g`-compatible (`main.tex:994`). -/
theorem isEMetricCompatible_of_torsionFree_metricSharp (B : LocalAlmostLeibnizAlgebroid A)
    (g : EMetric I F V) (conn : A.LinearEConn)
    (hsymm : ∀ u v : Cₛ^∞⟮I; F, V⟯,
      B.bracket u v + B.bracket v u = g.sharp (A.anchorCoboundary (g.toEBilinearForm u v)))
    (hloc : B.locality = g.metricSharpLocality) (hT : eTorsionOp B conn = 0) :
    IsEMetricCompatible conn g.toEBilinearForm := by
  have hadm := isAdmissibleConn_of_eTorsion_eq_zero B conn hT
  rw [hloc] at hadm
  exact (isAdmissibleConn_metricSharp_iff B.toAlmostLeibnizAlgebroid g hsymm conn).1 hadm

/-- Under the hypotheses of `isEMetricCompatible_of_torsionFree_metricSharp`, a linear
`E`-connection is `E`-Levi-Civita if and only if it is `E`-torsion-free (`main.tex:994`). -/
theorem isELeviCivita_iff_eTorsion_eq_zero_of_metricSharp (B : LocalAlmostLeibnizAlgebroid A)
    (g : EMetric I F V) (conn : A.LinearEConn)
    (hsymm : ∀ u v : Cₛ^∞⟮I; F, V⟯,
      B.bracket u v + B.bracket v u = g.sharp (A.anchorCoboundary (g.toEBilinearForm u v)))
    (hloc : B.locality = g.metricSharpLocality) :
    IsELeviCivita B g conn ↔ eTorsionOp B conn = 0 :=
  ⟨fun h ↦ h.2, fun hT ↦
    ⟨isEMetricCompatible_of_torsionFree_metricSharp B g conn hsymm hloc hT, hT⟩⟩

/-! ### 3. Almost-Lie `E`-Levi-Civita connection: existence & uniqueness -/

/-- Explicit construction of the unique `E`-Levi-Civita connection `^g\tilde{\nabla}` on any
almost-Lie algebroid `B_lie` with `E`-metric `g` (`main.tex:951`, `994`, `1003`). -/
def almostLieLeviCivita (B_lie : AlmostLieAlgebroid A) (g : EMetric I F V) : A.LinearEConn where
  nabla :=
    { toFun u :=
        { toFun v := g.sharp (almostLieKoszulForm B_lie g u v)
          map_add' v₁ v₂ := by
            rw [← map_add]; congr 1; ext w x
            simp only [almostLieKoszulForm_apply, anchorDeriv_add_right, anchorDeriv_add_left,
              map_add, LinearMap.add_apply, ContMDiffMap.coe_smul, ContMDiffMap.coe_add,
              ContMDiffMap.coe_sub, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring
          map_smul' c v := by
            have hsmul : almostLieKoszulForm B_lie g u (c • v) =
                c • almostLieKoszulForm B_lie g u v := by
              rw [← IsScalarTower.algebraMap_smul C^∞⟮I, M; ℝ⟯ c v, almostLieKoszulForm_leibniz]
              have hc : A.anchorDeriv u (algebraMap ℝ C^∞⟮I, M; ℝ⟯ c) = 0 :=
                A.anchorDeriv_const_right u c
              rw [hc, zero_smul, zero_add, IsScalarTower.algebraMap_smul]
            rw [hsmul, LinearMap.map_smul_of_tower, RingHom.id_apply] }
      map_add' u₁ u₂ := LinearMap.ext fun v ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, ← map_add]
        congr 1; ext w x
        simp only [almostLieKoszulForm_apply, anchorDeriv_add_left, anchorDeriv_add_right,
          map_add, LinearMap.add_apply, ContMDiffMap.coe_smul, ContMDiffMap.coe_add,
          ContMDiffMap.coe_sub, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring
      map_smul' f u := LinearMap.ext fun v ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          almostLieKoszulForm_smul_left, map_smul, RingHom.id_apply] }
  nabla_smul u f v := by
    refine g.section_eq_of_forall_toEBilinearForm_eq fun w ↦ ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, EMetric.toEBilinearForm_sharp_left,
      almostLieKoszulForm_leibniz, EBilinearForm.map_add_left, EBilinearForm.map_smul_left,
      LinearMap.add_apply, LinearMap.smul_apply]; rfl
@[simp] theorem almostLieLeviCivita_apply (B_lie : AlmostLieAlgebroid A) (g : EMetric I F V)
    (u v : Cₛ^∞⟮I; F, V⟯) :
    almostLieLeviCivita B_lie g u v = g.sharp (almostLieKoszulForm B_lie g u v) := by
  rw [almostLieLeviCivita]; rfl

/-- Koszul pairing identity for `almostLieLeviCivita`. -/
theorem two_smul_toEBilinearForm_almostLieLeviCivita (B_lie : AlmostLieAlgebroid A)
    (g : EMetric I F V) (u v w : Cₛ^∞⟮I; F, V⟯) :
    2 • g.toEBilinearForm (almostLieLeviCivita B_lie g u v) w =
      A.anchorDeriv u (g.toEBilinearForm v w) + A.anchorDeriv v (g.toEBilinearForm u w) -
        A.anchorDeriv w (g.toEBilinearForm u v) -
        g.toEBilinearForm (B_lie.bracket v w) u - g.toEBilinearForm (B_lie.bracket u w) v +
        g.toEBilinearForm (B_lie.bracket u v) w := by
  rw [almostLieLeviCivita_apply, g.toEBilinearForm_sharp_left, almostLieKoszulForm_apply,
    ← Nat.cast_smul_eq_nsmul ℝ 2, smul_smul]
  norm_num

/-- `almostLieLeviCivita B_lie g` is `E`-Koszul on `B_lie.toLocalAlmostLeibniz`. -/
theorem isEKoszul_almostLieLeviCivita (B_lie : AlmostLieAlgebroid A) (g : EMetric I F V) :
    IsEKoszul B_lie.toLocalAlmostLeibniz g (almostLieLeviCivita B_lie g) := by
  intro u v w
  simp only [eKoszulRHS_def, modifiedBracket_apply, B_lie.toLocalAlmostLeibniz_locality,
    traceContractL_zero_L, sub_zero, B_lie.toLocalAlmostLeibniz_bracket]
  exact two_smul_toEBilinearForm_almostLieLeviCivita B_lie g u v w

/-- `almostLieLeviCivita B_lie g` is an `E`-Levi-Civita connection on `B_lie`. -/
theorem isELeviCivita_almostLieLeviCivita (B_lie : AlmostLieAlgebroid A) (g : EMetric I F V) :
    IsELeviCivita B_lie.toLocalAlmostLeibniz g (almostLieLeviCivita B_lie g) := by
  rw [isELeviCivita_iff_isAdmissible_and_isEKoszul, isAdmissibleConn_iff]
  refine ⟨fun u v ↦ ?_, isEKoszul_almostLieLeviCivita B_lie g⟩
  simp only [B_lie.toLocalAlmostLeibniz_bracket, B_lie.toLocalAlmostLeibniz_locality,
    traceContractL_zero_L, add_zero, B_lie.bracket_antisymm u v, neg_add_cancel]

/-- Uniqueness of the `E`-Levi-Civita connection on an almost-Lie algebroid (`main.tex:951`,
`994`, `1003`). -/
theorem almostLieLeviCivita_unique (B_lie : AlmostLieAlgebroid A) (g : EMetric I F V)
    {conn : A.LinearEConn} (hLC : IsELeviCivita B_lie.toLocalAlmostLeibniz g conn) :
    conn = almostLieLeviCivita B_lie g := by
  have hK := ((isELeviCivita_iff_isAdmissible_and_isEKoszul B_lie.toLocalAlmostLeibniz g conn).1
    hLC).2
  refine EConn.ext <| LinearMap.ext fun u ↦ LinearMap.ext fun v ↦
    g.section_eq_of_forall_toEBilinearForm_eq fun w ↦ ?_
  have h1 := hK u v w
  simp only [eKoszulRHS_def, modifiedBracket_apply, B_lie.toLocalAlmostLeibniz_locality,
    traceContractL_zero_L, sub_zero, B_lie.toLocalAlmostLeibniz_bracket] at h1
  rw [← two_smul_toEBilinearForm_almostLieLeviCivita B_lie g u v w] at h1
  exact eq_of_two_smul_eq h1

/-! ### 4. Admissible decomposition `pc14` (`ec57`–`ec58`) -/

/-- **Admissible connection decomposition (`pc14`, `ec57`)**: for any admissible `∇`,
`2 g(∇_u v, w)` decomposes into `2 g(^g\tilde{\nabla}_u v, w)` plus non-metricity and
`E`-torsion terms, where `^g\tilde{\nabla}` is the `E`-Levi-Civita connection of the modified
almost-Lie algebroid. -/
theorem admissible_decomposition (B : LocalAlmostLeibnizAlgebroid A) (g : EMetric I F V)
    (conn : A.LinearEConn)
    (h_adm : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn)
    (u v w : Cₛ^∞⟮I; F, V⟯) :
    2 • g.toEBilinearForm (conn u v) w =
      2 • g.toEBilinearForm (almostLieLeviCivita (modifiedAlmostLie B conn h_adm) g u v) w -
        eNonMetricity conn g.toEBilinearForm u v w -
        eNonMetricity conn g.toEBilinearForm v u w +
        eNonMetricity conn g.toEBilinearForm w u v -
        g.toEBilinearForm (eTorsionOp B conn v w) u -
        g.toEBilinearForm (eTorsionOp B conn u w) v +
        g.toEBilinearForm (eTorsionOp B conn u v) w := by
  have hL := two_smul_toEBilinearForm_almostLieLeviCivita (modifiedAlmostLie B conn h_adm) g u v w
  simp only [modifiedAlmostLie_bracket] at hL
  rw [hL, eNonMetricity_apply, eNonMetricity_apply, eNonMetricity_apply, eTorsionOp_apply,
    eTorsionOp_apply, eTorsionOp_apply, EBilinearForm.map_sub_left, EBilinearForm.map_sub_left,
    EBilinearForm.map_sub_left, EBilinearForm.map_sub_left, EBilinearForm.map_sub_left,
    EBilinearForm.map_sub_left, g.toEBilinearForm.symm v (conn u w),
    g.toEBilinearForm.symm u (conn v w), g.toEBilinearForm.symm u (conn w v), two_smul ℕ]
  abel

/-- A linear `E`-connection is `E`-Levi-Civita for `(B, g)` if and only if it is admissible and
equals the `E`-Levi-Civita connection of its modified almost-Lie algebroid (`main.tex:994`). -/
theorem isELeviCivita_iff_eq_almostLieLeviCivita (B : LocalAlmostLeibnizAlgebroid A)
    (g : EMetric I F V) (conn : A.LinearEConn) :
    IsELeviCivita B g conn ↔
      ∃ h_adm : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn,
        conn = almostLieLeviCivita (modifiedAlmostLie B conn h_adm) g := by
  constructor
  · intro hLC
    have hadm := isAdmissibleConn_of_eTorsion_eq_zero B conn hLC.2
    refine ⟨hadm, EConn.ext <| LinearMap.ext fun u ↦ LinearMap.ext fun v ↦
      g.section_eq_of_forall_toEBilinearForm_eq fun w ↦ ?_⟩
    have hdec := admissible_decomposition B g conn hadm u v w
    have hQ := (isEMetricCompatible_iff conn g.toEBilinearForm).1 hLC.1
    have hq (a b c : Cₛ^∞⟮I; F, V⟯) : eNonMetricity conn g.toEBilinearForm a b c = 0 := by
      rw [eNonMetricity_apply, hQ a b c]; abel
    have ht (a b : Cₛ^∞⟮I; F, V⟯) : eTorsionOp B conn a b = 0 := by simp [hLC.2]
    simp_rw [hq, ht, EBilinearForm.map_zero_left, sub_zero, add_zero] at hdec
    exact eq_of_two_smul_eq hdec
  · rintro ⟨hadm, heq⟩
    rw [isELeviCivita_iff_isAdmissible_and_isEKoszul]
    refine ⟨hadm, fun u v w ↦ ?_⟩
    have hK := isEKoszul_almostLieLeviCivita (modifiedAlmostLie B conn hadm) g u v w
    simp only [eKoszulRHS_def, modifiedBracket_apply,
      (modifiedAlmostLie B conn hadm).toLocalAlmostLeibniz_locality, traceContractL_zero_L,
      sub_zero, (modifiedAlmostLie B conn hadm).toLocalAlmostLeibniz_bracket,
      modifiedAlmostLie_bracket, ← heq] at hK
    simpa only [eKoszulRHS_def, modifiedBracket_apply] using hK

end KoszulAndLeviCivita

section LocalFrameMatrices

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V] {ι : Type*}

/-- Metric component matrix `g_{ab}(x) = g_x(X_a(x), X_b(x))` in a local frame (`ec58`). -/
def eFrameMetricMatrix (g : EMetric I F V) (X : ι → Cₛ^∞⟮I; F, V⟯) (x : M) : Matrix ι ι ℝ :=
  Matrix.of fun a b ↦ g x (X a x) (X b x)
theorem eFrameMetricMatrix_def (g : EMetric I F V) (X : ι → Cₛ^∞⟮I; F, V⟯) (x : M) (a b : ι) :
    eFrameMetricMatrix g X x a b = g x (X a x) (X b x) := by rw [eFrameMetricMatrix]; rfl
theorem eFrameMetricMatrix_symm (g : EMetric I F V) (X : ι → Cₛ^∞⟮I; F, V⟯) (x : M) :
    (eFrameMetricMatrix g X x).IsSymm := by ext a b; exact g.apply_comm x (X b x) (X a x)

private lemma metric_section_frame_eq_sum [Fintype ι] (g : EMetric I F V) {x : M}
    (α : ι → EOneForm I F V) (X : ι → Cₛ^∞⟮I; F, V⟯)
    (hdual : ∀ s : Cₛ^∞⟮I; F, V⟯, s x = ∑ i, (α i s x) • X i x)
    (w : Cₛ^∞⟮I; F, V⟯) (r : ι) :
    g.toEBilinearForm w (X r) x = ∑ e : ι, α e w x * g x (X e x) (X r x) := by
  rw [EMetric.toEBilinearForm_apply, hdual w, map_sum, FunLike.coe_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun e _ ↦ by rw [map_smul, smul_apply, smul_eq_mul]

variable [Fintype ι] [DecidableEq ι]

/-- Inverse metric matrix `g^{ab}` in a local frame (`ec58`). -/
def eFrameInvMetricMatrix (g : EMetric I F V) (X : ι → Cₛ^∞⟮I; F, V⟯) (x : M) :
    Matrix ι ι ℝ := (eFrameMetricMatrix g X x)⁻¹
theorem eFrameInvMetricMatrix_def (g : EMetric I F V) (X : ι → Cₛ^∞⟮I; F, V⟯) (x : M) :
    eFrameInvMetricMatrix g X x = (eFrameMetricMatrix g X x)⁻¹ := by rw [eFrameInvMetricMatrix]

end LocalFrameMatrices

section DualFrameDecomposition

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def dualFrameBasis (α : ι → EOneForm I F V) (X : ι → Cₛ^∞⟮I; F, V⟯)
    {x : M} (hdual : ∀ s : Cₛ^∞⟮I; F, V⟯, s x = ∑ i, (α i s x) • X i x)
    (hortho : ∀ i j : ι, α i (X j) x = if i = j then 1 else 0) : Basis ι ℝ (V x) :=
  Basis.mk (v := fun i ↦ X i x)
    (linearIndependent_iff'.2 fun s c hsum i hi ↦ by
      have h0 := congrArg (pointwiseOneForm (α i) x) hsum
      rw [map_zero, map_sum] at h0
      have hsum' : ∑ j ∈ s, c j * (if i = j then (1 : ℝ) else 0) = 0 := by
        refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) h0
        rw [map_smul, pointwiseOneForm_apply, hortho i j, smul_eq_mul]
      simpa [hi] using hsum')
    (fun v₀ _ ↦ by
      obtain ⟨s, hs, hsx⟩ := FiberBundle.exists_contMDiff_section_eq I F ∞ v₀
      have hss : (⟨s, hs⟩ : Cₛ^∞⟮I; F, V⟯) x = v₀ := hsx
      rw [← hss, hdual ⟨s, hs⟩]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

/-- Nonvanishing determinant of `eFrameMetricMatrix g X x` on a local dual frame. -/
theorem eFrameMetricMatrix_det_ne_zero (g : EMetric I F V) {x : M}
    (α : ι → EOneForm I F V) (X : ι → Cₛ^∞⟮I; F, V⟯)
    (hdual : ∀ s : Cₛ^∞⟮I; F, V⟯, s x = ∑ i, (α i s x) • X i x)
    (hortho : ∀ i j : ι, α i (X j) x = if i = j then 1 else 0) :
    (eFrameMetricMatrix g X x).det ≠ 0 := by
  let b := dualFrameBasis α X hdual hortho
  have hmat : eFrameMetricMatrix g X x = LinearMap.BilinForm.toMatrix b (g x).toBilinForm := by
    ext a c; simp [b, dualFrameBasis, eFrameMetricMatrix_def, LinearMap.BilinForm.toMatrix_apply]
  rw [hmat]; exact (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp (g.nondegenerate x)

theorem eFrameMetricMatrix_mul_inv (g : EMetric I F V) {x : M}
    (α : ι → EOneForm I F V) (X : ι → Cₛ^∞⟮I; F, V⟯)
    (hdual : ∀ s : Cₛ^∞⟮I; F, V⟯, s x = ∑ i, (α i s x) • X i x)
    (hortho : ∀ i j : ι, α i (X j) x = if i = j then 1 else 0) :
    eFrameMetricMatrix g X x * eFrameInvMetricMatrix g X x = 1 := by
  rw [eFrameInvMetricMatrix_def]
  exact Matrix.mul_nonsing_inv _ <|
    isUnit_iff_ne_zero.mpr (eFrameMetricMatrix_det_ne_zero g α X hdual hortho)

theorem eFrameInvMetricMatrix_mul (g : EMetric I F V) {x : M}
    (α : ι → EOneForm I F V) (X : ι → Cₛ^∞⟮I; F, V⟯)
    (hdual : ∀ s : Cₛ^∞⟮I; F, V⟯, s x = ∑ i, (α i s x) • X i x)
    (hortho : ∀ i j : ι, α i (X j) x = if i = j then 1 else 0) :
    eFrameInvMetricMatrix g X x * eFrameMetricMatrix g X x = 1 := by
  rw [eFrameInvMetricMatrix_def]
  exact Matrix.nonsing_inv_mul _ <|
    isUnit_iff_ne_zero.mpr (eFrameMetricMatrix_det_ne_zero g α X hdual hortho)

private lemma sum_eFrameInvMetric_mul_eq (g : EMetric I F V) {x : M}
    (α : ι → EOneForm I F V) (X : ι → Cₛ^∞⟮I; F, V⟯)
    (hdual : ∀ s : Cₛ^∞⟮I; F, V⟯, s x = ∑ i, (α i s x) • X i x)
    (hortho : ∀ i j : ι, α i (X j) x = if i = j then 1 else 0)
    (a : ι) (w : Cₛ^∞⟮I; F, V⟯) :
    ∑ d : ι, eFrameInvMetricMatrix g X x a d * g.toEBilinearForm w (X d) x = α a w x := by
  simp_rw [metric_section_frame_eq_sum g α X hdual w, Finset.mul_sum]; rw [Finset.sum_comm]
  have hmul (e : ι) :
      ∑ d : ι, eFrameInvMetricMatrix g X x a d * (α e w x * g x (X e x) (X d x)) =
        α e w x * (eFrameInvMetricMatrix g X x * eFrameMetricMatrix g X x) a e := by
    rw [Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ ↦ by
      rw [eFrameMetricMatrix_def, g.apply_comm x (X d x) (X e x)]; ring
  simp [hmul, eFrameInvMetricMatrix_mul g α X hdual hortho, Matrix.one_apply]

private lemma half_sum_eFrameInvMetric_mul_two_eq (g : EMetric I F V) {x : M}
    (α : ι → EOneForm I F V) (X : ι → Cₛ^∞⟮I; F, V⟯)
    (hdual : ∀ s : Cₛ^∞⟮I; F, V⟯, s x = ∑ i, (α i s x) • X i x)
    (hortho : ∀ i j : ι, α i (X j) x = if i = j then 1 else 0)
    (a : ι) (w : Cₛ^∞⟮I; F, V⟯) :
    2⁻¹ * ∑ d : ι, eFrameInvMetricMatrix g X x a d * (2 • g.toEBilinearForm w (X d)) x =
      α a w x := by
  have h2 (d : ι) : (2 • g.toEBilinearForm w (X d)) x = 2 * g.toEBilinearForm w (X d) x := by
    simp only [two_smul ℕ, ContMDiffMap.coe_add, Pi.add_apply]; ring
  simp_rw [h2, mul_left_comm _ (2 : ℝ), ← Finset.mul_sum,
    sum_eFrameInvMetric_mul_eq g α X hdual hortho a w]; ring

/-- Local-frame component expansion of `g.sharp β` via `eFrameInvMetricMatrix`. -/
theorem sharp_coeff_localFrame (g : EMetric I F V) {x : M}
    (α : ι → EOneForm I F V) (X : ι → Cₛ^∞⟮I; F, V⟯)
    (hdual : ∀ s : Cₛ^∞⟮I; F, V⟯, s x = ∑ i, (α i s x) • X i x)
    (hortho : ∀ i j : ι, α i (X j) x = if i = j then 1 else 0)
    (β : EOneForm I F V) (a : ι) :
    α a (g.sharp β) x = ∑ d : ι, eFrameInvMetricMatrix g X x a d * β (X d) x := by
  rw [← sum_eFrameInvMetric_mul_eq g α X hdual hortho a (g.sharp β)]
  exact Finset.sum_congr rfl fun d _ ↦ by rw [g.toEBilinearForm_sharp_left]

variable {A : AnchoredBundle I F V}

/-- Local-frame connection coefficients of `almostLieLeviCivita B_lie g` (`eb20` analogue). -/
theorem almostLieLeviCivitaCoeff_localFrame (B_lie : AlmostLieAlgebroid A) (g : EMetric I F V)
    {x : M} (α : ι → EOneForm I F V) (X : ι → Cₛ^∞⟮I; F, V⟯)
    (hdual : ∀ s : Cₛ^∞⟮I; F, V⟯, s x = ∑ i, (α i s x) • X i x)
    (hortho : ∀ i j : ι, α i (X j) x = if i = j then 1 else 0) (a b c : ι) :
    eConnCoeff (almostLieLeviCivita B_lie g) α X x a b c =
      2⁻¹ * ∑ d : ι, eFrameInvMetricMatrix g X x a d *
        (A.anchorDeriv (X b) (g.toEBilinearForm (X c) (X d)) x +
          A.anchorDeriv (X c) (g.toEBilinearForm (X b) (X d)) x -
          A.anchorDeriv (X d) (g.toEBilinearForm (X b) (X c)) x -
          ∑ e : ι, eAnholonomyCoeff B_lie.toAlmostLeibnizAlgebroid α X x e c d *
            g x (X e x) (X b x) -
          ∑ e : ι, eAnholonomyCoeff B_lie.toAlmostLeibnizAlgebroid α X x e b d *
            g x (X e x) (X c x) +
          ∑ e : ι, eAnholonomyCoeff B_lie.toAlmostLeibnizAlgebroid α X x e b c *
            g x (X e x) (X d x)) := by
  rw [eConnCoeff_def, ← half_sum_eFrameInvMetric_mul_two_eq g α X hdual hortho a]
  congr 2; ext d; congr 1
  rw [congrArg (· x) (two_smul_toEBilinearForm_almostLieLeviCivita B_lie g (X b) (X c) (X d))]
  simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_sub, Pi.add_apply, Pi.sub_apply]
  simp_rw [metric_section_frame_eq_sum g α X hdual (B_lie.bracket _ _), eAnholonomyCoeff_def]

/-- **Local-frame admissible connection coefficient decomposition (`ec58`)**:
`\Gamma(\nabla)^a_{bc} = \Gamma(^g\tilde{\nabla})^a_{bc} + \frac{1}{2} g^{ad} (...)`. -/
theorem eConnCoeff_decomposition (B : LocalAlmostLeibnizAlgebroid A) (g : EMetric I F V)
    (conn : A.LinearEConn)
    (h_adm : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn) {x : M}
    (α : ι → EOneForm I F V) (X : ι → Cₛ^∞⟮I; F, V⟯)
    (hdual : ∀ s : Cₛ^∞⟮I; F, V⟯, s x = ∑ i, (α i s x) • X i x)
    (hortho : ∀ i j : ι, α i (X j) x = if i = j then 1 else 0) (a b c : ι) :
    eConnCoeff conn α X x a b c =
      eConnCoeff (almostLieLeviCivita (modifiedAlmostLie B conn h_adm) g) α X x a b c +
        2⁻¹ * ∑ d : ι, eFrameInvMetricMatrix g X x a d *
          (-eNonMetricity conn g.toEBilinearForm (X b) (X d) (X c) x +
            eNonMetricity conn g.toEBilinearForm (X d) (X c) (X b) x -
            eNonMetricity conn g.toEBilinearForm (X c) (X b) (X d) x -
            ∑ e : ι, g x (X e x) (X c x) * eTorsionCoeff B conn α X x e b d +
            ∑ e : ι, g x (X e x) (X d x) * eTorsionCoeff B conn α X x e b c -
            ∑ e : ι, g x (X e x) (X b x) * eTorsionCoeff B conn α X x e c d) := by
  simp_rw [eConnCoeff_def, ← half_sum_eFrameInvMetric_mul_two_eq g α X hdual hortho a]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 2; ext d; rw [← mul_add]; congr 1
  have hdec := congrArg (· x) (admissible_decomposition B g conn h_adm (X b) (X c) (X d))
  have hq1 := congrArg (· x) (eNonMetricity_symm conn g.toEBilinearForm (X b) (X c) (X d))
  have hq2 := congrArg (· x) (eNonMetricity_symm conn g.toEBilinearForm (X d) (X b) (X c))
  simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_sub, Pi.add_apply, Pi.sub_apply] at hdec ⊢
  rw [hdec, hq1, hq2]
  simp_rw [metric_section_frame_eq_sum g α X hdual (eTorsionOp B conn _ _),
    ← eTorsionCoeff_def, mul_comm _ (g x _ _)]; ring

end DualFrameDecomposition

end Papers.arxiv_2108_10199
