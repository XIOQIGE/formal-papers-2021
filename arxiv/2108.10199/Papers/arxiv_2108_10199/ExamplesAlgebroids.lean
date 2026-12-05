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

public import PaperLib.Geometry.Manifold.CartanCalculus
public import PaperLib.Geometry.Manifold.CourantAlgebroid.Basic
public import Papers.arxiv_2108_10199.ProjectedBracket
public import TauCeti.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap
public import TauCeti.Geometry.Manifold.VectorBundle.Prod
public import TauCeti.Topology.Algebra.Module.FiniteDimension

import PaperLib.Geometry.Manifold.CourantAlgebroid.Dorfman
import TauCeti.Geometry.Manifold.VectorBundle.Hom

/-!
# Literature Algebroids: Almost-Lie, `H`-Twisted Lie, Almost-Courant, and Standard Courant

Formalizes the first two classes of literature algebroids from Section 3 of `arXiv:2108.10199`
(`main.tex:549–578`):

1. **Almost-Lie, pre-Lie, Lie, and `H`-twisted Lie algebroids (`main.tex:549`)**:
   - Every linear `E`-connection is admissible when `L = 0` on an `AlmostLieAlgebroid`,
     `PreLieAlgebroid`, `TauCeti.LieAlgebroid`, or `TauCeti.LieAlgebroid.tangent`.
   - `preLieExtDeriv₃` (`d_E H`) and `HTwistedLieAlgebroid`, proving `jacobiator_eq_sharp` and
     admissibility of every linear `E`-connection.
2. **Almost-Courant, pre-Courant, and Courant algebroids (`ec29`, `pc4`, `main.tex:550–578`)**:
   - `AlmostCourantAlgebroid`, `PreCourantAlgebroid`, and `CourantAlgebroid`.
   - `almostCourant_toLocalAlmostLeibniz` (`pc4`, part 1) using `EMetric.metricSharpLocality`.
   - `almostCourant_isAdmissibleConn_iff` (`pc4`, part 2): a linear `E`-connection is admissible
     iff it is `E`-metric-`g`-compatible (`IsEMetricCompatible`).
3. **Canonical standard and `H`-twisted Courant algebroids on `TM ⊕ T*M`**:
   - `StandardCourantBundle`, `standardCourantSectionEquiv`, `standardCourantAnchored`, and
     `standardCourantMetric`.
   - `standardTwistedCourant` (`PreCourantAlgebroid`) and `standardCourant` (`CourantAlgebroid`).

## Source correspondence

* `main.tex` (`arXiv:2108.10199`, Section 3, lines 549–578,
  Eq. `ec29`, Prop. `pc4`).

## Formalization notes

None.
-/

public section

noncomputable section

open Bundle FiberBundle Manifold Module VectorField TauCeti TauCeti.Manifold
open scoped ContDiff Topology

namespace Papers.arxiv_2108_10199

/-! ### 1. Almost-Lie, pre-Lie, Lie, tangent, and `H`-twisted Lie algebroids (`main.tex:549`) -/

section AlmostLieExamples

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]

/-- On an `AlmostLieAlgebroid`, every linear `E`-connection is admissible for `L = 0`
(`main.tex:549`). -/
theorem isAdmissibleConn_of_locality_zero {A : AnchoredBundle I F V} (B : AlmostLieAlgebroid A)
    (conn : A.LinearEConn) : IsAdmissibleConn B.toAlmostLeibnizAlgebroid 0 conn := by
  rw [isAdmissibleConn_iff]
  intro u v
  rw [traceContractL_zero_L, traceContractL_zero_L, add_zero, B.bracket_antisymm u v,
    neg_add_cancel]

/-- Any `AlmostLieAlgebroid` paired with any linear `E`-connection yields an
`AntiCommutableAlmostLeibniz` with `locality = 0` (`main.tex:549`). -/
def almostLie_antiCommutable {A : AnchoredBundle I F V} (B : AlmostLieAlgebroid A)
    (conn : A.LinearEConn) : AntiCommutableAlmostLeibniz A :=
  ⟨B.toAlmostLeibnizAlgebroid, 0, conn,
    (isAdmissibleConn_iff _ _ _).mp (isAdmissibleConn_of_locality_zero B conn)⟩

@[simp]
theorem almostLie_antiCommutable_locality {A : AnchoredBundle I F V} (B : AlmostLieAlgebroid A)
    (conn : A.LinearEConn) : (almostLie_antiCommutable B conn).locality = 0 := by
  rw [almostLie_antiCommutable]

/-- Every linear `E`-connection on a `PreLieAlgebroid` is admissible for `L = 0` (`main.tex:549`).
-/
theorem preLie_isAdmissibleConn {A : AnchoredBundle I F V} (B : PreLieAlgebroid A)
    (conn : A.LinearEConn) :
    IsAdmissibleConn B.toAlmostLieAlgebroid.toAlmostLeibnizAlgebroid 0 conn :=
  isAdmissibleConn_of_locality_zero B.toAlmostLieAlgebroid conn

/-- Every linear `E`-connection on a `TauCeti.LieAlgebroid` is admissible for `L = 0`
(`main.tex:549`). -/
theorem lieAlgebroid_isAdmissibleConn (L : TauCeti.LieAlgebroid I F V)
    (conn : (AnchoredBundle.ofLieAlgebroid L).LinearEConn) :
    IsAdmissibleConn (AlmostLieAlgebroid.ofLieAlgebroid L).toAlmostLeibnizAlgebroid 0 conn :=
  isAdmissibleConn_of_locality_zero (AlmostLieAlgebroid.ofLieAlgebroid L) conn

variable (I M) in
/-- The tangent Lie algebroid `(TM, id, [·, ·], 0)` viewed as a `LocalPreLeibnizAlgebroid` with
vanishing locality operator (`main.tex:549`). -/
def tangentLocalPreLeibniz :
    LocalPreLeibnizAlgebroid (AnchoredBundle.ofLieAlgebroid (TauCeti.LieAlgebroid.tangent I M)) :=
  (PreLieAlgebroid.ofLieAlgebroid (TauCeti.LieAlgebroid.tangent I M)).toLocalPreLeibnizAlgebroid

@[simp]
theorem tangentLocalPreLeibniz_locality : (tangentLocalPreLeibniz I M).locality = 0 := by
  rw [tangentLocalPreLeibniz, PreLieAlgebroid.toLocalPreLeibnizAlgebroid_locality]

@[simp]
theorem tangentLocalPreLeibniz_bracket (u v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (tangentLocalPreLeibniz I M).bracket u v =
      (TauCeti.LieAlgebroid.tangent I M).bracket u v := by
  rw [tangentLocalPreLeibniz, PreLieAlgebroid.toLocalPreLeibnizAlgebroid_bracket,
    PreLieAlgebroid.ofLieAlgebroid_bracket]

/-- Every linear `TM`-connection is admissible on `(TM, id, [·, ·], 0)` (`main.tex:549`). -/
theorem tangent_isAdmissibleConn
    (conn : (AnchoredBundle.ofLieAlgebroid (TauCeti.LieAlgebroid.tangent I M)).LinearEConn) :
    IsAdmissibleConn (tangentLocalPreLeibniz I M).toAlmostLeibnizAlgebroid 0 conn := by
  have hbr : (tangentLocalPreLeibniz I M).toAlmostLeibnizAlgebroid =
      (AlmostLieAlgebroid.ofLieAlgebroid
        (TauCeti.LieAlgebroid.tangent I M)).toAlmostLeibnizAlgebroid := by
    ext u v x
    change (tangentLocalPreLeibniz I M).bracket u v x =
      (AlmostLieAlgebroid.ofLieAlgebroid (TauCeti.LieAlgebroid.tangent I M)).bracket u v x
    rw [tangentLocalPreLeibniz, PreLieAlgebroid.toLocalPreLeibnizAlgebroid_bracket,
      PreLieAlgebroid.ofLieAlgebroid_bracket, AlmostLieAlgebroid.ofLieAlgebroid_bracket]
  rw [hbr]
  exact lieAlgebroid_isAdmissibleConn (TauCeti.LieAlgebroid.tangent I M) conn

end AlmostLieExamples

section HTwistedLie

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]

private lemma eForm3_eval (H : EForm I F V 3) (a b c : Cₛ^∞⟮I; F, V⟯) :
    H ![a, b, c] = eFormOneEquiv (eInterior b (eInterior a H)) c := by
  rw [eFormOneEquiv_apply, eInterior_apply, eInterior_apply]

private lemma eForm3_add₀ (H : EForm I F V 3) (a₁ a₂ b c : Cₛ^∞⟮I; F, V⟯) :
    H ![a₁ + a₂, b, c] = H ![a₁, b, c] + H ![a₂, b, c] := by
  simp only [eForm3_eval, map_add, LinearMap.add_apply]

private lemma eForm3_add₁ (H : EForm I F V 3) (a b₁ b₂ c : Cₛ^∞⟮I; F, V⟯) :
    H ![a, b₁ + b₂, c] = H ![a, b₁, c] + H ![a, b₂, c] := by
  simp only [eForm3_eval, map_add, LinearMap.add_apply]

private lemma eForm3_add₂ (H : EForm I F V 3) (a b c₁ c₂ : Cₛ^∞⟮I; F, V⟯) :
    H ![a, b, c₁ + c₂] = H ![a, b, c₁] + H ![a, b, c₂] := by
  simp only [eForm3_eval, map_add]

private lemma eForm3_smul₀ (H : EForm I F V 3) (f : C^∞⟮I, M; ℝ⟯) (a b c : Cₛ^∞⟮I; F, V⟯) :
    H ![f • a, b, c] = f * H ![a, b, c] := by
  simp only [eForm3_eval, map_smul, LinearMap.smul_apply, smul_eq_mul]

private lemma eForm3_smul₁ (H : EForm I F V 3) (f : C^∞⟮I, M; ℝ⟯) (a b c : Cₛ^∞⟮I; F, V⟯) :
    H ![a, f • b, c] = f * H ![a, b, c] := by
  simp only [eForm3_eval, map_smul, LinearMap.smul_apply, smul_eq_mul]

private lemma eForm3_smul₂ (H : EForm I F V 3) (f : C^∞⟮I, M; ℝ⟯) (a b c : Cₛ^∞⟮I; F, V⟯) :
    H ![a, b, f • c] = f * H ![a, b, c] := by
  simp only [eForm3_eval, map_smul, smul_eq_mul]

private lemma eForm3_zero₀ (H : EForm I F V 3) (b c : Cₛ^∞⟮I; F, V⟯) : H ![0, b, c] = 0 := by
  simp only [eForm3_eval, map_zero, LinearMap.zero_apply]

private lemma eForm3_neg₀ (H : EForm I F V 3) (a b c : Cₛ^∞⟮I; F, V⟯) :
    H ![-a, b, c] = -H ![a, b, c] := by
  simp only [eForm3_eval, map_neg, LinearMap.neg_apply]

private lemma eForm3_zero_01 (H : EForm I F V 3) (a b : Cₛ^∞⟮I; F, V⟯) : H ![a, a, b] = 0 :=
  H.map_eq_zero_of_eq (i := (0 : Fin 3)) (j := 1) ![a, a, b] rfl (by decide)

private lemma eForm3_zero_12 (H : EForm I F V 3) (a b : Cₛ^∞⟮I; F, V⟯) : H ![a, b, b] = 0 :=
  H.map_eq_zero_of_eq (i := (1 : Fin 3)) (j := 2) ![a, b, b] rfl (by decide)

private lemma eForm3_zero_02 (H : EForm I F V 3) (a b : Cₛ^∞⟮I; F, V⟯) : H ![a, b, a] = 0 :=
  H.map_eq_zero_of_eq (i := (0 : Fin 3)) (j := 2) ![a, b, a] rfl (by decide)

private lemma eForm3_swap_01 (H : EForm I F V 3) (a b c : Cₛ^∞⟮I; F, V⟯) :
    H ![a, b, c] = -H ![b, a, c] := by
  rw [eForm3_eval, eInterior_swap]
  simp only [map_neg, LinearMap.neg_apply]
  rw [← eForm3_eval]

private lemma eForm3_swap_12 (H : EForm I F V 3) (a b c : Cₛ^∞⟮I; F, V⟯) :
    H ![a, b, c] = -H ![a, c, b] := by
  have h := (eInterior a H).map_swap ![c, b] (by decide : (0 : Fin 2) ≠ 1)
  have heq : ![c, b] ∘ Equiv.swap (0 : Fin 2) 1 = ![b, c] := by ext i; fin_cases i <;> rfl
  rw [heq, eInterior_apply, eInterior_apply] at h
  exact h

private lemma update4_0 {α : Type*} (v : Fin 4 → α) (y : α) :
    Function.update v 0 y = ![y, v 1, v 2, v 3] := by ext k; fin_cases k <;> rfl

private lemma update4_1 {α : Type*} (v : Fin 4 → α) (y : α) :
    Function.update v 1 y = ![v 0, y, v 2, v 3] := by ext k; fin_cases k <;> rfl

private lemma update4_2 {α : Type*} (v : Fin 4 → α) (y : α) :
    Function.update v 2 y = ![v 0, v 1, y, v 3] := by ext k; fin_cases k <;> rfl

private lemma update4_3 {α : Type*} (v : Fin 4 → α) (y : α) :
    Function.update v 3 y = ![v 0, v 1, v 2, y] := by ext k; fin_cases k <;> rfl

section TwistedDef

variable [IsManifold I ∞ M]

private lemma almostLie_bracket_smul_left {A : AnchoredBundle I F V} (B : AlmostLieAlgebroid A)
    (f : C^∞⟮I, M; ℝ⟯) (u v : Cₛ^∞⟮I; F, V⟯) :
    B.bracket (f • u) v = -A.anchorDeriv v f • u + f • B.bracket u v := by
  rw [← B.toAlmostDullAlgebroid_bracket]
  exact B.toAlmostDullAlgebroid.bracket_smul_left f u v

private def almostLieExtDeriv₃Fun {A : AnchoredBundle I F V} (B : AlmostLieAlgebroid A)
    (H : EForm I F V 3) (v : Fin 4 → Cₛ^∞⟮I; F, V⟯) : C^∞⟮I, M; ℝ⟯ :=
  A.anchorDeriv (v 0) (H ![v 1, v 2, v 3]) - A.anchorDeriv (v 1) (H ![v 0, v 2, v 3]) +
    A.anchorDeriv (v 2) (H ![v 0, v 1, v 3]) - A.anchorDeriv (v 3) (H ![v 0, v 1, v 2]) -
    H ![B.bracket (v 0) (v 1), v 2, v 3] + H ![B.bracket (v 0) (v 2), v 1, v 3] -
    H ![B.bracket (v 0) (v 3), v 1, v 2] - H ![B.bracket (v 1) (v 2), v 0, v 3] +
    H ![B.bracket (v 1) (v 3), v 0, v 2] - H ![B.bracket (v 2) (v 3), v 0, v 1]

private lemma almostLieExtDeriv₃Fun_add {A : AnchoredBundle I F V} (B : AlmostLieAlgebroid A)
    (H : EForm I F V 3) [DecidableEq (Fin 4)] (v : Fin 4 → Cₛ^∞⟮I; F, V⟯) (i : Fin 4)
    (x y : Cₛ^∞⟮I; F, V⟯) :
    almostLieExtDeriv₃Fun B H (Function.update v i (x + y)) =
      almostLieExtDeriv₃Fun B H (Function.update v i x) +
        almostLieExtDeriv₃Fun B H (Function.update v i y) := by
  cases Subsingleton.elim ‹DecidableEq (Fin 4)› (instDecidableEqFin 4)
  fin_cases i
  all_goals dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [update4_0, update4_0, update4_0]
    simp [almostLieExtDeriv₃Fun, eForm3_add₀, eForm3_add₁]; abel
  · rw [update4_1, update4_1, update4_1]
    simp [almostLieExtDeriv₃Fun, eForm3_add₀, eForm3_add₁, eForm3_add₂]; abel
  · rw [update4_2, update4_2, update4_2]
    simp [almostLieExtDeriv₃Fun, eForm3_add₀, eForm3_add₁, eForm3_add₂]; abel
  · rw [update4_3, update4_3, update4_3]
    simp [almostLieExtDeriv₃Fun, eForm3_add₀, eForm3_add₂]; abel

private lemma almostLieExtDeriv₃Fun_smul {A : AnchoredBundle I F V} (B : AlmostLieAlgebroid A)
    (H : EForm I F V 3) [DecidableEq (Fin 4)] (v : Fin 4 → Cₛ^∞⟮I; F, V⟯) (i : Fin 4)
    (f : C^∞⟮I, M; ℝ⟯) (x : Cₛ^∞⟮I; F, V⟯) :
    almostLieExtDeriv₃Fun B H (Function.update v i (f • x)) =
      f * almostLieExtDeriv₃Fun B H (Function.update v i x) := by
  cases Subsingleton.elim ‹DecidableEq (Fin 4)› (instDecidableEqFin 4)
  fin_cases i
  all_goals dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [update4_0, update4_0]
    dsimp only [almostLieExtDeriv₃Fun, Matrix.cons_val]
    simp only [AnchoredBundle.anchorDeriv_smul_left, AnchoredBundle.anchorDeriv_mul_right,
      almostLie_bracket_smul_left, eForm3_smul₀, eForm3_smul₁, eForm3_add₀, eForm3_neg₀, neg_smul]
    ring
  · rw [update4_1, update4_1]
    dsimp only [almostLieExtDeriv₃Fun, Matrix.cons_val]
    simp only [AnchoredBundle.anchorDeriv_smul_left, AnchoredBundle.anchorDeriv_mul_right,
      almostLie_bracket_smul_left, B.bracket_smul_right, eForm3_smul₀, eForm3_smul₁, eForm3_smul₂,
      eForm3_add₀, eForm3_neg₀, neg_smul]
    rw [eForm3_swap_01 H x (v 0) (v 3), eForm3_swap_01 H x (v 0) (v 2)]
    ring
  · rw [update4_2, update4_2]
    dsimp only [almostLieExtDeriv₃Fun, Matrix.cons_val]
    simp only [AnchoredBundle.anchorDeriv_smul_left, AnchoredBundle.anchorDeriv_mul_right,
      almostLie_bracket_smul_left, B.bracket_smul_right, eForm3_smul₀, eForm3_smul₁, eForm3_smul₂,
      eForm3_add₀, eForm3_neg₀, neg_smul]
    rw [eForm3_swap_01 H (v 1) x (v 3), eForm3_swap_01 H (v 0) x (v 3),
      eForm3_swap_12 H (v 0) (v 1) x, eForm3_swap_01 H (v 0) x (v 1)]
    ring
  · rw [update4_3, update4_3]
    dsimp only [almostLieExtDeriv₃Fun, Matrix.cons_val]
    simp only [AnchoredBundle.anchorDeriv_smul_left, AnchoredBundle.anchorDeriv_mul_right,
      B.bracket_smul_right, eForm3_smul₀, eForm3_smul₂, eForm3_add₀]
    rw [eForm3_swap_01 H x (v 1) (v 2), eForm3_swap_01 H x (v 0) (v 2),
      eForm3_swap_01 H x (v 0) (v 1), eForm3_swap_12 H (v 1) (v 2) x,
      eForm3_swap_12 H (v 0) (v 2) x, eForm3_swap_12 H (v 0) (v 1) x]
    ring

private lemma almostLieExtDeriv₃Fun_eq_zero_of_lt {A : AnchoredBundle I F V}
    (B : AlmostLieAlgebroid A) (H : EForm I F V 3) {v : Fin 4 → Cₛ^∞⟮I; F, V⟯}
    {i j : Fin 4} (h : v i = v j) (hij : i < j) :
    almostLieExtDeriv₃Fun B H v = 0 := by
  fin_cases i <;> fin_cases j <;> simp at hij
  all_goals dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h
  · simp only [almostLieExtDeriv₃Fun, h, B.bracket_self, eForm3_zero₀, eForm3_zero_01,
      eForm3_zero_12, AnchoredBundle.anchorDeriv_zero_right]
    abel
  · simp only [almostLieExtDeriv₃Fun, h, B.bracket_self, eForm3_zero₀, eForm3_zero_01,
      eForm3_zero_12, eForm3_zero_02, AnchoredBundle.anchorDeriv_zero_right]
    rw [B.bracket_antisymm (v 2) (v 1), eForm3_neg₀,
      eForm3_swap_12 H _ (v 2) (v 1), eForm3_swap_01 H (v 2) (v 1) (v 3),
      AnchoredBundle.anchorDeriv_neg_right]
    abel
  · simp only [almostLieExtDeriv₃Fun, h, B.bracket_self, eForm3_zero₀, eForm3_zero_12,
      eForm3_zero_02, AnchoredBundle.anchorDeriv_zero_right]
    rw [B.bracket_antisymm (v 3) (v 1), B.bracket_antisymm (v 3) (v 2),
      eForm3_neg₀, eForm3_neg₀,
      eForm3_swap_12 H (v 1) (v 2) (v 3), eForm3_swap_01 H (v 1) (v 3) (v 2),
      eForm3_swap_12 H (B.bracket (v 1) (v 3)) (v 3) (v 2),
      eForm3_swap_12 H (B.bracket (v 2) (v 3)) (v 3) (v 1),
      AnchoredBundle.anchorDeriv_neg_right, AnchoredBundle.anchorDeriv_neg_right]
    abel
  · simp only [almostLieExtDeriv₃Fun, h, B.bracket_self, eForm3_zero₀, eForm3_zero_01,
      eForm3_zero_12, AnchoredBundle.anchorDeriv_zero_right]
    rw [eForm3_swap_12 H _ (v 0) (v 2)]
    abel
  · simp only [almostLieExtDeriv₃Fun, h, B.bracket_self, eForm3_zero₀, eForm3_zero_12,
      eForm3_zero_02, AnchoredBundle.anchorDeriv_zero_right]
    rw [B.bracket_antisymm (v 3) (v 2), eForm3_neg₀,
      eForm3_swap_12 H (v 0) (v 3) (v 2),
      eForm3_swap_12 H (B.bracket (v 0) (v 3)) (v 3) (v 2),
      AnchoredBundle.anchorDeriv_neg_right]
    abel
  · simp only [almostLieExtDeriv₃Fun, h, B.bracket_self, eForm3_zero₀, eForm3_zero_12,
      AnchoredBundle.anchorDeriv_zero_right]
    rw [eForm3_swap_12 H (v 0) (v 1) (v 3)]
    abel

private lemma almostLieExtDeriv₃Fun_eq_zero_of_eq {A : AnchoredBundle I F V}
    (B : AlmostLieAlgebroid A) (H : EForm I F V 3) {v : Fin 4 → Cₛ^∞⟮I; F, V⟯}
    {i j : Fin 4} (h : v i = v j) (hij : i ≠ j) :
    almostLieExtDeriv₃Fun B H v = 0 := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact almostLieExtDeriv₃Fun_eq_zero_of_lt B H h hlt
  · exact (hij rfl).elim
  · exact almostLieExtDeriv₃Fun_eq_zero_of_lt B H h.symm hgt

/-- The pre-Lie / almost-Lie `E`-exterior derivative `d_E H : Ω⁴(E)` of an `E`-`3`-form `H`,
defined by the Palais formula on `B.bracket` and `A.anchorDeriv`. -/
def preLieExtDeriv₃ {A : AnchoredBundle I F V} (B : AlmostLieAlgebroid A)
    (H : EForm I F V 3) : EForm I F V 4 where
  toFun := almostLieExtDeriv₃Fun B H
  map_update_add' v i x y := almostLieExtDeriv₃Fun_add B H v i x y
  map_update_smul' v i f x := almostLieExtDeriv₃Fun_smul B H v i f x
  map_eq_zero_of_eq' _ _ _ hv hij := almostLieExtDeriv₃Fun_eq_zero_of_eq B H hv hij

@[simp]
theorem preLieExtDeriv₃_apply {A : AnchoredBundle I F V} (B : AlmostLieAlgebroid A)
    (H : EForm I F V 3) (u₀ u₁ u₂ u₃ : Cₛ^∞⟮I; F, V⟯) :
    preLieExtDeriv₃ B H ![u₀, u₁, u₂, u₃] =
      A.anchorDeriv u₀ (H ![u₁, u₂, u₃]) - A.anchorDeriv u₁ (H ![u₀, u₂, u₃]) +
        A.anchorDeriv u₂ (H ![u₀, u₁, u₃]) - A.anchorDeriv u₃ (H ![u₀, u₁, u₂]) -
        H ![B.bracket u₀ u₁, u₂, u₃] + H ![B.bracket u₀ u₂, u₁, u₃] -
        H ![B.bracket u₀ u₃, u₁, u₂] - H ![B.bracket u₁ u₂, u₀, u₃] +
        H ![B.bracket u₁ u₃, u₀, u₂] - H ![B.bracket u₂ u₃, u₀, u₁] := by
  rw [preLieExtDeriv₃]; rfl

/-- An `H`-twisted Lie algebroid `[18]` (`main.tex:549`): a pre-Lie algebroid equipped with an
`E`-`3`-form `H` and an `E`-metric `g` such that the Jacobiator is dual to `ι_w ι_v ι_u (d_E H)`.
-/
@[ext]
structure HTwistedLieAlgebroid [FiniteDimensional ℝ E] (A : AnchoredBundle I F V) extends
    PreLieAlgebroid A where
  /-- The twisting `E`-`3`-form `H`. -/
  H : EForm I F V 3
  /-- The `E`-metric pairing `g` translating the Jacobiator `1`-form into a section. -/
  metric : EMetric I F V
  /-- `H`-twisted Jacobiator pairing `g([u, [v, w]] + cycl, z) = (d_E H)(u, v, w, z)`. -/
  jacobiator_pairing (u v w z : Cₛ^∞⟮I; F, V⟯) :
    metric.toEBilinearForm
        (bracket u (bracket v w) + bracket v (bracket w u) + bracket w (bracket u v)) z =
      preLieExtDeriv₃ toPreLieAlgebroid.toAlmostLieAlgebroid H ![u, v, w, z]

namespace HTwistedLieAlgebroid

variable [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F V I] {A : AnchoredBundle I F V}

/-- The Jacobiator formula `[u, [v, w]] + cycl = g⁻¹(ι_w ι_v ι_u (d_E H))` (`[18]`). -/
theorem jacobiator_eq_sharp (B : HTwistedLieAlgebroid A) (u v w : Cₛ^∞⟮I; F, V⟯) :
    B.bracket u (B.bracket v w) + B.bracket v (B.bracket w u) + B.bracket w (B.bracket u v) =
      B.metric.sharp
        (eFormOneEquiv (eInterior w (eInterior v (eInterior u
          (preLieExtDeriv₃ B.toAlmostLieAlgebroid B.H))))) := by
  apply B.metric.section_eq_of_forall_toEBilinearForm_eq
  intro z
  rw [B.jacobiator_pairing u v w z, EMetric.toEBilinearForm_sharp_left, eFormOneEquiv_apply,
    eInterior_apply, eInterior_apply, eInterior_apply]

/-- Every linear `E`-connection on an `HTwistedLieAlgebroid` is admissible for `L = 0`
(`main.tex:549`). -/
theorem isAdmissibleConn (B : HTwistedLieAlgebroid A) (conn : A.LinearEConn) :
    IsAdmissibleConn B.toAlmostLieAlgebroid.toAlmostLeibnizAlgebroid 0 conn :=
  isAdmissibleConn_of_locality_zero B.toAlmostLieAlgebroid conn

end HTwistedLieAlgebroid

end TwistedDef

end HTwistedLie

/-! ### 2. Almost-Courant, pre-Courant, and Courant algebroids (`ec29`, `pc4`) -/

section AlmostCourant

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]

/-- An almost-Courant algebroid `(E, ρ, [·, ·]_E, g)` (`main.tex:550–555`, `ec29`). -/
@[ext]
structure AlmostCourantAlgebroid (A : AnchoredBundle I F V) extends
    AlmostLeibnizAlgebroid A where
  /-- The smooth nondegenerate `E`-metric `g`. -/
  metric : EMetric I F V
  /-- Symmetric-part axiom (`ec29`): `[u, v]_E + [v, u]_E = g⁻¹(D(g(u, v)))`. -/
  bracket_add_swap (u v : Cₛ^∞⟮I; F, V⟯) :
    bracket u v + bracket v u = metric.sharp (A.anchorCoboundary (metric.toEBilinearForm u v))

/-- A pre-Courant algebroid (`[19]`, `[20]`): an almost-Courant algebroid with anchor bracket
compatibility (`ec21`) and metric invariance (`ρ(u)(g(v, w)) = g([u, v], w) + g(v, [u, w])`). -/
@[ext]
structure PreCourantAlgebroid (A : AnchoredBundle I F V) extends
    AlmostCourantAlgebroid A where
  /-- Anchor bracket compatibility (`ec21`). -/
  anchor_bracket (u v : Cₛ^∞⟮I; F, V⟯) : A.anchorField (bracket u v) =
    (TauCeti.LieAlgebroid.tangent I M).bracket (A.anchorField u) (A.anchorField v)
  /-- Metric invariance along the anchor derivation. -/
  anchorDeriv_metric (u v w : Cₛ^∞⟮I; F, V⟯) :
    A.anchorDeriv u (metric.toEBilinearForm v w) =
      metric.toEBilinearForm (bracket u v) w + metric.toEBilinearForm v (bracket u w)

/-- Underlying `PreLeibnizAlgebroid` of a `PreCourantAlgebroid`. -/
def PreCourantAlgebroid.toPreLeibnizAlgebroid {A : AnchoredBundle I F V}
    (B : PreCourantAlgebroid A) : PreLeibnizAlgebroid A :=
  ⟨B.toAlmostLeibnizAlgebroid, B.anchor_bracket⟩

/-- A Courant algebroid (`main.tex:555`): a pre-Courant algebroid satisfying the left Leibniz
identity. -/
@[ext]
structure CourantAlgebroid (A : AnchoredBundle I F V) extends PreCourantAlgebroid A where
  /-- Left Leibniz / Jacobi identity. -/
  bracket_leibniz (u v w : Cₛ^∞⟮I; F, V⟯) :
    bracket u (bracket v w) = bracket (bracket u v) w + bracket v (bracket u w)

/-- **`pc4` (Part 1)**: every almost-Courant algebroid is a `LocalAlmostLeibnizAlgebroid` with
locality operator `L(Ω, u, v) = g(u, v) • g⁻¹(Ω)`. -/
def almostCourant_toLocalAlmostLeibniz {A : AnchoredBundle I F V}
    (B : AlmostCourantAlgebroid A) : LocalAlmostLeibnizAlgebroid A :=
  localAlmostLeibniz_of_symmPart B.toAlmostLeibnizAlgebroid B.metric.metricSharpLocality
    (fun u v ↦ B.metric.sharp (A.anchorCoboundary (B.metric.toEBilinearForm u v)))
    B.bracket_add_swap fun f u v ↦ by
      rw [B.metric.toEBilinearForm.map_smul_left, A.anchorCoboundary_mul, map_add, map_smul,
        map_smul, EMetric.metricSharpLocality_apply]

@[simp]
theorem almostCourant_toLocalAlmostLeibniz_bracket {A : AnchoredBundle I F V}
    (B : AlmostCourantAlgebroid A) :
    (almostCourant_toLocalAlmostLeibniz B).bracket = B.bracket := by
  rw [almostCourant_toLocalAlmostLeibniz, localAlmostLeibniz_of_symmPart_bracket]

@[simp]
theorem almostCourant_toLocalAlmostLeibniz_locality {A : AnchoredBundle I F V}
    (B : AlmostCourantAlgebroid A) :
    (almostCourant_toLocalAlmostLeibniz B).locality = B.metric.metricSharpLocality := by
  rw [almostCourant_toLocalAlmostLeibniz, localAlmostLeibniz_of_symmPart_locality]

/-- Every `PreCourantAlgebroid` is a `LocalPreLeibnizAlgebroid` with locality operator
`B.metric.metricSharpLocality`. -/
def preCourant_toLocalPreLeibniz {A : AnchoredBundle I F V} (B : PreCourantAlgebroid A) :
    LocalPreLeibnizAlgebroid A :=
  ⟨almostCourant_toLocalAlmostLeibniz B.toAlmostCourantAlgebroid, fun u v ↦ by
    rw [almostCourant_toLocalAlmostLeibniz_bracket]
    exact B.anchor_bracket u v⟩

@[simp]
theorem preCourant_toLocalPreLeibniz_locality {A : AnchoredBundle I F V}
    (B : PreCourantAlgebroid A) :
    (preCourant_toLocalPreLeibniz B).locality = B.metric.metricSharpLocality := by
  rw [preCourant_toLocalPreLeibniz, almostCourant_toLocalAlmostLeibniz_locality]

/-- **`pc4` (Part 2)**: on an almost-Courant algebroid `(E, ρ, [·, ·]_E, g)`, a linear
`E`-connection `∇` is admissible for `g.metricSharpLocality` if and only if `∇` is
`E`-metric-`g`-compatible. -/
theorem almostCourant_isAdmissibleConn_iff {A : AnchoredBundle I F V}
    (B : AlmostCourantAlgebroid A) (conn : A.LinearEConn) :
    IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.metric.metricSharpLocality conn ↔
      A.IsEMetricCompatible conn B.metric.toEBilinearForm := by
  rw [isAdmissibleConn_iff, AnchoredBundle.isEMetricCompatible_iff]
  constructor
  · intro h u v w
    have huv := h v w
    rw [B.bracket_add_swap v w, EMetric.traceContractL_metricSharp,
      EMetric.traceContractL_metricSharp, ← map_add] at huv
    have hform := B.metric.sharp_injective huv
    have hu := congrArg (fun α : EOneForm I F V ↦ α u) hform
    simp only [AnchoredBundle.anchorCoboundary_apply, LinearMap.add_apply,
      EMetric.connPairingOneForm_apply] at hu
    change A.anchorDeriv u (B.metric.toEBilinearForm v w) = _
    ext x
    have hux := congrArg (· x) hu
    simp only [ContMDiffMap.coe_add, Pi.add_apply, EMetric.toEBilinearForm_apply] at hux ⊢
    rwa [B.metric.apply_comm x (conn u w x) (v x)] at hux
  · intro h u v
    rw [B.bracket_add_swap u v, EMetric.traceContractL_metricSharp,
      EMetric.traceContractL_metricSharp, ← map_add]
    congr 1
    ext w x
    simp only [AnchoredBundle.anchorCoboundary_apply, LinearMap.add_apply,
      EMetric.connPairingOneForm_apply, ContMDiffMap.coe_add, Pi.add_apply,
      EMetric.toEBilinearForm_apply]
    have hw := congrArg (· x) (h w u v)
    simp only [EMetric.toEBilinearForm_apply, ContMDiffMap.coe_add, Pi.add_apply] at hw
    rwa [B.metric.apply_comm x (u x) (conn w v x)] at hw

/-- Packaging an almost-Courant algebroid with a metric-compatible connection as an
`AntiCommutableAlmostLeibniz`. -/
def antiCommutableAlmostCourant {A : AnchoredBundle I F V} (B : AlmostCourantAlgebroid A)
    (conn : A.LinearEConn) (hconn : A.IsEMetricCompatible conn B.metric.toEBilinearForm) :
    AntiCommutableAlmostLeibniz A :=
  ⟨B.toAlmostLeibnizAlgebroid, B.metric.metricSharpLocality, conn,
    (isAdmissibleConn_iff _ _ _).mp ((almostCourant_isAdmissibleConn_iff B conn).mpr hconn)⟩

end AlmostCourant

/-! ### 3. Canonical Standard & Twisted Courant Algebroids on `TM ⊕ T*M` -/

section StandardCourant

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Model fiber `E × (E [⋀^Fin 1]→L[ℝ] ℝ)` of the generalized tangent bundle `𝕋M = TM ⊕ T*M`. -/
abbrev StandardCourantFiber : Type _ := E × (E [⋀^Fin 1]→L[ℝ] ℝ)

variable {E} {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*)
  [TopologicalSpace M] [ChartedSpace H M]

/-- The generalized tangent vector bundle `𝕋M = TM ⊕ T*M` over `M`. -/
abbrev StandardCourantBundle : M → Type _ :=
  (TangentSpace I : M → Type _) ×ᵇ (fun x ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ)

variable {I M} [IsManifold I ∞ M]

/-- Local `NormedAddCommGroup` instance on `StandardCourantFiber`. -/
local instance instStdFiberNormedAdd : NormedAddCommGroup (StandardCourantFiber E) :=
  inferInstance
/-- Local `NormedSpace` instance on `StandardCourantFiber`. -/
local instance instStdFiberNormedSpace : NormedSpace ℝ (StandardCourantFiber E) := inferInstance
/-- Local `TopologicalSpace` instance on fibers of `StandardCourantBundle`. -/
local instance instStdFibTop (x : M) : TopologicalSpace (StandardCourantBundle I M x) :=
  inferInstance
/-- Local `AddCommGroup` instance on fibers of `StandardCourantBundle`. -/
local instance instStdFibAdd (x : M) : AddCommGroup (StandardCourantBundle I M x) := inferInstance
/-- Local `Module` instance on fibers of `StandardCourantBundle`. -/
local instance instStdFibMod (x : M) : Module ℝ (StandardCourantBundle I M x) := inferInstance
/-- Local `TopologicalSpace` instance on the total space of `StandardCourantBundle`. -/
local instance instStdTotalTop :
    TopologicalSpace (TotalSpace (StandardCourantFiber E) (StandardCourantBundle I M)) :=
  inferInstance
/-- Local `FiberBundle` instance for `StandardCourantBundle`. -/
local instance instStdFibBundle :
    FiberBundle (StandardCourantFiber E) (StandardCourantBundle I M) := inferInstance
/-- Local `VectorBundle` instance for `StandardCourantBundle`. -/
local instance instStdVecBundle :
    VectorBundle ℝ (StandardCourantFiber E) (StandardCourantBundle I M) := inferInstance

private lemma ofContMDiffSection1_apply
    (t : Cₛ^∞⟮I; E [⋀^Fin 1]→L[ℝ] ℝ, fun x ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ⟯)
    (x : M) : (SmoothForm.ofContMDiffSection t).1 x = t x := by
  rw [← SmoothForm.toContMDiffSection_apply, SmoothForm.toContMDiffSection_ofContMDiffSection]

/-- Canonical `C^∞(M, ℝ)`-linear isomorphism identifying smooth sections of `StandardCourantBundle`
with `TauCeti.GeneralizedTangentSection I M`. -/
def standardCourantSectionEquiv :
    Cₛ^∞⟮I; StandardCourantFiber E, StandardCourantBundle I M⟯ ≃ₗ[C^∞⟮I, M; ℝ⟯]
      TauCeti.GeneralizedTangentSection I M where
  toFun s :=
    (⟨fun x ↦ (s x).1, fun x ↦ (Bundle.contMDiffAt_totalSpace_prod_iff.mp (s.contMDiff x)).1⟩,
      SmoothForm.ofContMDiffSection
        ⟨fun x ↦ (s x).2, fun x ↦ (Bundle.contMDiffAt_totalSpace_prod_iff.mp (s.contMDiff x)).2⟩)
  invFun e :=
    ⟨fun x ↦ (e.1 x, e.2.toContMDiffSection x), fun x ↦
      Bundle.contMDiffAt_totalSpace_prod_iff.mpr
        ⟨e.1.contMDiff x, e.2.toContMDiffSection.contMDiff x⟩⟩
  left_inv s := by
    refine ContMDiffSection.ext fun x ↦ Prod.ext rfl ?_
    change (SmoothForm.ofContMDiffSection
      ⟨fun y ↦ (s y).2, fun y ↦ (Bundle.contMDiffAt_totalSpace_prod_iff.mp (s.contMDiff y)).2⟩
      ).toContMDiffSection x = (s x).2
    rw [SmoothForm.toContMDiffSection_ofContMDiffSection]; rfl
  right_inv e := by
    refine Prod.ext (by ext x; rfl) (SmoothBundleForm.ext fun x v ↦ ?_)
    change (SmoothForm.ofContMDiffSection _).1 x v = e.2.1 x v
    rw [ofContMDiffSection1_apply]
    exact congrFun (congrArg DFunLike.coe (SmoothForm.toContMDiffSection_apply e.2 x)) v
  map_add' s₁ s₂ := by
    refine Prod.ext (by ext x; rfl) (SmoothBundleForm.ext fun x v ↦ ?_)
    change (SmoothForm.ofContMDiffSection _).1 x v =
      (SmoothForm.ofContMDiffSection _ + SmoothForm.ofContMDiffSection _).1 x v
    rw [SmoothForm.add_toRoughForm, Pi.add_apply, ContinuousAlternatingMap.add_apply,
      ofContMDiffSection1_apply, ofContMDiffSection1_apply, ofContMDiffSection1_apply]
    rfl
  map_smul' f s := by
    refine Prod.ext (ContMDiffSection.ext fun x ↦ ?_) (SmoothBundleForm.ext fun x v ↦ ?_)
    · rw [RingHom.id_apply, Prod.smul_fst, ContMDiffSection.smul_apply]
      change ((f • s) x).1 = f x • (s x).1
      rw [ContMDiffSection.smul_apply f s x, Prod.smul_fst]
    · change (SmoothForm.ofContMDiffSection _).1 x v =
        ((RingHom.id C^∞⟮I, M; ℝ⟯) f • SmoothForm.ofContMDiffSection _).1 x v
      rw [RingHom.id_apply, SmoothForm.smul_contMDiffMap_apply, ofContMDiffSection1_apply,
        ofContMDiffSection1_apply]
      change ((f • s) x).2 v = (f x • (s x).2) v
      rw [ContMDiffSection.smul_apply f s x, Prod.smul_snd, ContinuousAlternatingMap.smul_apply]

@[simp]
theorem standardCourantSectionEquiv_apply_fst
    (s : Cₛ^∞⟮I; StandardCourantFiber E, StandardCourantBundle I M⟯) (x : M) :
    (standardCourantSectionEquiv s).1 x = (s x).1 := by
  rw [standardCourantSectionEquiv]; rfl

@[simp]
theorem standardCourantSectionEquiv_apply_snd
    (s : Cₛ^∞⟮I; StandardCourantFiber E, StandardCourantBundle I M⟯) (x : M) :
    (standardCourantSectionEquiv s).2.1 x = (s x).2 := by
  rw [standardCourantSectionEquiv]
  dsimp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [ofContMDiffSection1_apply]; rfl

@[simp]
theorem standardCourantSectionEquiv_symm_apply
    (e : TauCeti.GeneralizedTangentSection I M) (x : M) :
    (standardCourantSectionEquiv.symm e) x = (e.1 x, e.2.1 x) := by
  rw [standardCourantSectionEquiv]
  dsimp only [LinearEquiv.coe_symm_mk]
  change (e.1 x, e.2.toContMDiffSection x) = (e.1 x, e.2.1 x)
  rw [SmoothForm.toContMDiffSection_apply]

section WithFiniteDim

variable [FiniteDimensional ℝ E]

variable (I M) in
/-- Canonical anchored bundle structure on `TM ⊕ T*M` given by projection onto `TM`. -/
def standardCourantAnchored :
    AnchoredBundle I (StandardCourantFiber E) (StandardCourantBundle I M) where
  anchor :=
    { toFun x := ContinuousLinearMap.fst ℝ (TangentSpace I x)
        (TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ)
      contMDiff_toFun := (contMDiff_hom_bundle_iff _).2 fun _ ↦
        (Bundle.contMDiffAt_totalSpace_prod_iff.mp contMDiffAt_id).1 }

@[simp]
theorem standardCourantAnchored_anchorField
    (u : Cₛ^∞⟮I; StandardCourantFiber E, StandardCourantBundle I M⟯) :
    (standardCourantAnchored I M).anchorField u =
      TauCeti.courantAnchor (standardCourantSectionEquiv u) := by
  ext x
  rw [AnchoredBundle.anchorField_apply, standardCourantAnchored, TauCeti.courantAnchor_apply,
    standardCourantSectionEquiv_apply_fst]
  rfl

theorem standardCourantAnchored_anchorDeriv
    (u : Cₛ^∞⟮I; StandardCourantFiber E, StandardCourantBundle I M⟯) (f : C^∞⟮I, M; ℝ⟯) :
    (standardCourantAnchored I M).anchorDeriv u f =
      vectorFieldDerivation (TauCeti.courantAnchor (standardCourantSectionEquiv u)) f := by
  ext x
  rw [AnchoredBundle.anchorDeriv_apply, ContMDiffSection.vectorFieldDerivation_apply_apply,
    standardCourantAnchored, TauCeti.courantAnchor_apply, standardCourantSectionEquiv_apply_fst]
  rfl

private def standardPairingFiber :
    StandardCourantFiber E →L[ℝ] StandardCourantFiber E →L[ℝ] ℝ :=
  let ev : (E [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
      (ι := Fin 1) 0).symm.toContinuousLinearMap
  let p1 := ContinuousLinearMap.fst ℝ E (E [⋀^Fin 1]→L[ℝ] ℝ)
  let p2 := ContinuousLinearMap.snd ℝ E (E [⋀^Fin 1]→L[ℝ] ℝ)
  (ContinuousLinearMap.precomp ℝ p1).comp (ev.comp p2) +
    (ContinuousLinearMap.precomp ℝ p2).comp (ev.flip.comp p1)

private def standardPairingAt (x : M) :
    (StandardCourantBundle I M x) →L[ℝ] (StandardCourantBundle I M x) →L[ℝ] ℝ :=
  let Φ : StandardCourantBundle I M x ≃L[ℝ] StandardCourantFiber E :=
    (tangentSpaceCastModel I x).prodCongr
      ((tangentSpaceCastModel I x).continuousAlternatingMapCongrLeft (ι := Fin 1) (F := ℝ))
  (ContinuousLinearMap.precomp ℝ Φ.toContinuousLinearMap).comp
    ((standardPairingFiber (E := E)).comp Φ.toContinuousLinearMap)

omit [IsManifold I ∞ M] in
private lemma standardPairingAt_apply (x : M) (u v : StandardCourantBundle I M x) :
    standardPairingAt x u v = u.2 ![v.1] + v.2 ![u.1] := by
  rw [standardPairingAt, standardPairingFiber]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply, add_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.prodCongr_apply,
    LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toLinearEquiv, ContinuousAlternatingMap.ofSubsingletonLIE_symm_apply,
    ContinuousAlternatingMap.ofSubsingleton_symm_apply_apply,
    ContinuousLinearEquiv.continuousAlternatingMapCongrLeft_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def,
    ContinuousLinearEquiv.symm_apply_apply]
  have hu : (fun _ : Fin 1 ↦ u.1) = ![u.1] := funext fun i ↦ by fin_cases i; rfl
  have hv : (fun _ : Fin 1 ↦ v.1) = ![v.1] := funext fun i ↦ by fin_cases i; rfl
  rw [hu, hv]

variable [T2Space M]

section MetricConstruction

/-- Local `TopologicalSpace` instance on dual fibers of `StandardCourantBundle`. -/
local instance instStdDualTop1 (x : M) :
    TopologicalSpace (StandardCourantBundle I M x →L[ℝ] ℝ) := inferInstance
/-- Local `AddCommGroup` instance on dual fibers of `StandardCourantBundle`. -/
local instance instStdDualAdd1 (x : M) :
    AddCommGroup (StandardCourantBundle I M x →L[ℝ] ℝ) := inferInstance
/-- Local `Module` instance on dual fibers of `StandardCourantBundle`. -/
local instance instStdDualMod1 (x : M) :
    Module ℝ (StandardCourantBundle I M x →L[ℝ] ℝ) := inferInstance
/-- Local `IsTopologicalAddGroup` instance on dual fibers of `StandardCourantBundle`. -/
local instance instStdDualGrp1 (x : M) :
    IsTopologicalAddGroup (StandardCourantBundle I M x →L[ℝ] ℝ) := inferInstance
/-- Local `ContinuousSMul` instance on dual fibers of `StandardCourantBundle`. -/
local instance instStdDualSmul1 (x : M) :
    ContinuousSMul ℝ (StandardCourantBundle I M x →L[ℝ] ℝ) := inferInstance
/-- Local `TopologicalSpace` instance on the bilinear-form bundle of `StandardCourantBundle`. -/
local instance instStdDualBundleTop1 :
    TopologicalSpace (TotalSpace (StandardCourantFiber E →L[ℝ] StandardCourantFiber E →L[ℝ] ℝ)
      (fun x ↦ StandardCourantBundle I M x →L[ℝ] StandardCourantBundle I M x →L[ℝ] ℝ)) :=
  Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ)
    (StandardCourantFiber E) (StandardCourantBundle I M)
    (StandardCourantFiber E →L[ℝ] ℝ) (fun x ↦ StandardCourantBundle I M x →L[ℝ] ℝ)
/-- Local `FiberBundle` instance on the bilinear-form bundle of `StandardCourantBundle`. -/
local instance instStdDualBundleFib1 :
    FiberBundle (StandardCourantFiber E →L[ℝ] StandardCourantFiber E →L[ℝ] ℝ)
      (fun x ↦ StandardCourantBundle I M x →L[ℝ] StandardCourantBundle I M x →L[ℝ] ℝ) :=
  Bundle.ContinuousLinearMap.fiberBundle (RingHom.id ℝ)
    (StandardCourantFiber E) (StandardCourantBundle I M)
    (StandardCourantFiber E →L[ℝ] ℝ) (fun x ↦ StandardCourantBundle I M x →L[ℝ] ℝ)

variable (I M) in
/-- Smooth neutral symmetric nondegenerate `E`-metric on `TM ⊕ T*M` agreeing with
`TauCeti.courantPairing`. -/
def standardCourantMetric : EMetric I (StandardCourantFiber E) (StandardCourantBundle I M) where
  toContMDiffSection :=
    { toFun := standardPairingAt
      contMDiff_toFun := by
        rw [contMDiff_hom_iff]
        intro u hu
        rw [contMDiff_hom_iff]
        intro v hv
        let us : Cₛ^∞⟮I; StandardCourantFiber E, StandardCourantBundle I M⟯ := ⟨u, hu⟩
        let vs : Cₛ^∞⟮I; StandardCourantFiber E, StandardCourantBundle I M⟯ := ⟨v, hv⟩
        let f := TauCeti.courantPairing
          (standardCourantSectionEquiv us) (standardCourantSectionEquiv vs)
        have hcont : ContMDiff I (I.prod 𝓘(ℝ, ℝ)) ∞
            (fun x ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) x (f x)) := fun x₀ ↦ by
          rw [contMDiffAt_section_iff]
          simpa only [Trivial.eq_trivialization M ℝ, Trivial.trivialization_apply] using
            f.contMDiff.contMDiffAt
        refine hcont.congr fun x ↦ congrArg (TotalSpace.mk' ℝ x) ?_
        change standardPairingAt x (us x) (vs x) = f x
        rw [standardPairingAt_apply, TauCeti.courantPairing_apply,
          standardCourantSectionEquiv_apply_snd, standardCourantSectionEquiv_apply_snd,
          standardCourantSectionEquiv_apply_fst, standardCourantSectionEquiv_apply_fst] }
  symm x := ⟨fun u v ↦ by
    change standardPairingAt (I := I) (M := M) x u v =
      standardPairingAt (I := I) (M := M) x v u
    rw [standardPairingAt_apply, standardPairingAt_apply, add_comm]⟩
  nondegenerate x := by
    have hsymm : LinearMap.IsSymm (standardPairingAt (I := I) (M := M) x).toBilinForm :=
      ⟨fun u v ↦ by
        change standardPairingAt (I := I) (M := M) x u v =
          standardPairingAt (I := I) (M := M) x v u
        rw [standardPairingAt_apply, standardPairingAt_apply, add_comm]⟩
    refine hsymm.isRefl.nondegenerate_iff_separatingLeft.mpr ?_
    rintro ⟨X₁, α₁⟩ h
    have hX : X₁ = 0 := by
      let _ : FiniteDimensional ℝ (TangentSpace I x) :=
        VectorBundle.finiteDimensional ℝ E (TangentSpace I : M → Type _) x
      let b := Module.Basis.ofVectorSpace ℝ (TangentSpace I x)
      refine b.ext_elem fun i ↦ ?_
      have hi : (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)
          (b.coord i).toContinuousLinearMap) ![X₁] = b.coord i X₁ := by
        simp [ContinuousAlternatingMap.ofSubsingleton_apply_apply]
      have h0 := h ((0 : TangentSpace I x),
        ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)
          (b.coord i).toContinuousLinearMap)
      change standardPairingAt x (X₁, α₁) _ = 0 at h0
      rw [standardPairingAt_apply, hi] at h0
      have hα0 : α₁ ![(0 : TangentSpace I x)] = 0 := α₁.map_coord_zero 0 (by simp)
      rw [hα0, zero_add] at h0
      simpa using h0
    have hα : α₁ = 0 := by
      ext w
      have hw : w = ![w 0] := by ext i; fin_cases i; rfl
      have h0 := h (w 0, 0)
      change standardPairingAt x (X₁, α₁) (w 0, 0) = 0 at h0
      rw [standardPairingAt_apply] at h0
      rw [hw]
      simpa using h0
    exact Prod.ext hX hα

end MetricConstruction

@[simp]
theorem standardCourantMetric_eval
    (u v : Cₛ^∞⟮I; StandardCourantFiber E, StandardCourantBundle I M⟯) :
    (standardCourantMetric I M).toEBilinearForm u v =
      TauCeti.courantPairing (standardCourantSectionEquiv u) (standardCourantSectionEquiv v) := by
  ext x
  rw [EMetric.toEBilinearForm_apply, TauCeti.courantPairing_apply,
    standardCourantSectionEquiv_apply_snd, standardCourantSectionEquiv_apply_snd,
    standardCourantSectionEquiv_apply_fst, standardCourantSectionEquiv_apply_fst]
  have hpt : (standardCourantMetric I M).toContMDiffSection x = standardPairingAt x := by
    rw [standardCourantMetric]; rfl
  change ((standardCourantMetric I M).toContMDiffSection x) (u x) (v x) = _
  rw [hpt, standardPairingAt_apply]

private lemma standardCourantMetric_sharp_anchorCoboundary (f : C^∞⟮I, M; ℝ⟯) :
    (standardCourantMetric I M).sharp ((standardCourantAnchored I M).anchorCoboundary f) =
      standardCourantSectionEquiv.symm (TauCeti.courantDiffLift f) := by
  apply (standardCourantMetric I M).section_eq_of_forall_toEBilinearForm_eq
  intro w
  rw [EMetric.toEBilinearForm_sharp_left, AnchoredBundle.anchorCoboundary_apply,
    standardCourantMetric_eval, standardCourantAnchored_anchorDeriv,
    LinearEquiv.apply_symm_apply, TauCeti.courantPairing_courantDiffLift_left]

/-- Canonical `H`-twisted `PreCourantAlgebroid` structure on `TM ⊕ T*M` using
`TauCeti.twistedDorfmanBracket H_flux`. -/
def standardTwistedCourant (H_flux : SmoothForm I M ℝ 3) :
    PreCourantAlgebroid (standardCourantAnchored I M) where
  bracket := LinearMap.mk₂ ℝ
    (fun u v ↦ standardCourantSectionEquiv.symm
      (TauCeti.twistedDorfmanBracket H_flux
        (standardCourantSectionEquiv u) (standardCourantSectionEquiv v)))
    (fun u₁ u₂ v ↦ by simp)
    (fun c u v ↦ by
      rw [LinearMapClass.map_smul_of_tower, map_smul, LinearMap.smul_apply,
        LinearMapClass.map_smul_of_tower])
    (fun u v₁ v₂ ↦ by simp)
    (fun c u v ↦ by
      rw [LinearMapClass.map_smul_of_tower, map_smul, LinearMapClass.map_smul_of_tower])
  bracket_smul_right u v f := by
    apply standardCourantSectionEquiv.injective
    simp only [LinearMap.mk₂_apply, LinearEquiv.apply_symm_apply, map_add, map_smul,
      TauCeti.twistedDorfmanBracket_smul_right, standardCourantAnchored_anchorDeriv]
    rw [add_comm]
  metric := standardCourantMetric I M
  bracket_add_swap u v := by
    simp only [LinearMap.mk₂_apply, ← map_add, TauCeti.twistedDorfmanBracket_add_swap,
      standardCourantMetric_eval, standardCourantMetric_sharp_anchorCoboundary]
  anchor_bracket u v := by
    simp only [LinearMap.mk₂_apply, standardCourantAnchored_anchorField,
      LinearEquiv.apply_symm_apply, TauCeti.courantAnchor_twistedDorfmanBracket]
  anchorDeriv_metric u v w := by
    simp only [LinearMap.mk₂_apply, standardCourantMetric_eval,
      standardCourantAnchored_anchorDeriv, LinearEquiv.apply_symm_apply,
      TauCeti.vectorFieldDerivation_courantPairing H_flux]

@[simp]
theorem standardTwistedCourant_bracket (H_flux : SmoothForm I M ℝ 3)
    (u v : Cₛ^∞⟮I; StandardCourantFiber E, StandardCourantBundle I M⟯) :
    (standardTwistedCourant H_flux).bracket u v =
      standardCourantSectionEquiv.symm
        (TauCeti.twistedDorfmanBracket H_flux
          (standardCourantSectionEquiv u) (standardCourantSectionEquiv v)) := by
  rw [standardTwistedCourant]; rfl

/-- When `H_flux` is closed (`d H_flux = 0`), `standardTwistedCourant H_flux` satisfies the left
Leibniz identity and forms a `CourantAlgebroid`. -/
def standardTwistedCourant_isCourant_of_isClosed {H_flux : SmoothForm I M ℝ 3}
    (hH : H_flux.IsClosed) : CourantAlgebroid (standardCourantAnchored I M) :=
  { standardTwistedCourant H_flux with
    bracket_leibniz u v w := by
      simp only [standardTwistedCourant_bracket, LinearEquiv.apply_symm_apply, ← map_add]
      congr 1
      exact TauCeti.twistedDorfmanBracket_leibniz_of_isClosed hH _ _ _ }

variable (I M) in
/-- Canonical untwisted `CourantAlgebroid` on `TM ⊕ T*M` given by `TauCeti.dorfmanBracket`. -/
def standardCourant : CourantAlgebroid (standardCourantAnchored I M) :=
  standardTwistedCourant_isCourant_of_isClosed (H_flux := 0) SmoothForm.isClosed_zero

@[simp]
theorem standardCourant_bracket
    (u v : Cₛ^∞⟮I; StandardCourantFiber E, StandardCourantBundle I M⟯) :
    (standardCourant I M).bracket u v =
      standardCourantSectionEquiv.symm
        (TauCeti.dorfmanBracket
          (standardCourantSectionEquiv u) (standardCourantSectionEquiv v)) := by
  rw [standardCourant, standardTwistedCourant_isCourant_of_isClosed, standardTwistedCourant_bracket,
    TauCeti.dorfmanBracket_def]

/-- `pc4` specialized to `TM ⊕ T*M`: a linear connection on `TM ⊕ T*M` is admissible for
`standardTwistedCourant H_flux` iff it is compatible with `standardCourantMetric I M`. -/
theorem standardTwistedCourant_isAdmissibleConn_iff (H_flux : SmoothForm I M ℝ 3)
    (conn : (standardCourantAnchored I M).LinearEConn) :
    IsAdmissibleConn (standardTwistedCourant H_flux).toAlmostLeibnizAlgebroid
        (standardCourantMetric I M).metricSharpLocality conn ↔
      (standardCourantAnchored I M).IsEMetricCompatible conn
        (standardCourantMetric I M).toEBilinearForm :=
  almostCourant_isAdmissibleConn_iff (standardTwistedCourant H_flux).toAlmostCourantAlgebroid conn

end WithFiniteDim

end StandardCourant

end Papers.arxiv_2108_10199
