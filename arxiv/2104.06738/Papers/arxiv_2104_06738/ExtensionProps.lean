module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abraham Rueda Zoca, "A characterisation of
   $L_1$-preduals in terms of extending Lipschitz maps", arXiv:2104.06738,
   https://arxiv.org/abs/2104.06738. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_06738.BridgesAndWitnesses

/-!
# Lipschitz and Operator Extension Characterizations of $L_1$-Preduals

This module formalizes the core operator-theoretic and nonlinear Lipschitz extension implications
for real $L_1$-predual spaces in Abraham Rueda Zoca, *A characterisation of $L_1$-preduals in terms
of extending Lipschitz maps* (`main.tex`).

Specifically, we establish:
1. Local complementation inheritance and bidual downward descent for `IsL1Predual`
   (Lemma 2.1), together with the equivalence
   `HasLipschitzCompactExtension ↔ HasFreeCompactExtension` via translation to a basepoint and
   the Jiménez-Vargas--Sepulcre--Villegas-Vallecillos linearization (`LipschitzFree`), yielding
   `IsL1Predual → HasFreeCompactExtension` and `IsL1Predual → HasLipschitzCompactExtension`.
2. Standard Lean axioms Dixmier-projection bidual descent and equivalence for norm-preserving
   bounded operator extensions into the bidual `X**` (`HasDoubleDualOperatorExtension`).
3. The implication from the `4`-to-`5`-point zero-distortion extension property
   `HasZeroFiniteFourPointExtensionProperty` to `HasFourBallIntersectionProperty` via
   `evalLpInftyLi` and `lp_hasFourBallIntersectionProperty_top`, and the resulting
   bidual characterization `HasZeroFiniteFourPointExtensionProperty X** → IsL1Predual X`.

## Main declarations

* `Papers.arxiv_2104_06738.isL1Predual_of_isLocallyComplemented`: 1-to-1 recall of
  `PaperLib.Analysis.Normed.L1Predual.IsLocallyComplemented.isL1Predual` (locally complemented
  subspaces of an $L_1$-predual Banach space are $L_1$-preduals).
* `Papers.arxiv_2104_06738.isL1Predual_of_doubleDual`: 1-to-1 recall of
  `PaperLib.Analysis.Normed.L1Predual.IsL1Predual.of_doubleDual` (downward bidual descent for
  `IsL1Predual`).
* `Papers.arxiv_2104_06738.isL1Predual_hasFreeCompactExtension`: `(1) ⇒ (3)`, compact operator
  extension from `LipschitzFree N ⟨o, ho⟩` to `LipschitzFree M o` along
  `LipschitzFree.mapSubtype N ho`.
* `Papers.arxiv_2104_06738.HasFreeCompactExtension.hasLipschitzCompactExtension`: `(3) ⇒ (2)`,
  nonlinear Lipschitz compact extension from Lipschitz-free compact operator extension.
* `Papers.arxiv_2104_06738.HasLipschitzCompactExtension.hasFreeCompactExtension`: `(2) ⇒ (3)`,
  linearized Lipschitz-free compact operator extension from nonlinear Lipschitz compact extension.
* `Papers.arxiv_2104_06738.hasLipschitzCompactExtension_iff_hasFreeCompactExtension`: equivalence
  `(2) ⇔ (3)`.
* `Papers.arxiv_2104_06738.isL1Predual_hasLipschitzCompactExtension`: `(1) ⇒ (2)`, every
  $L_1$-predual Banach space admits `(1 + ε)`-extensions of Lipschitz compact maps.
* `Papers.arxiv_2104_06738.hasDoubleDualOperatorExtension_of_doubleDual`,
  `Papers.arxiv_2104_06738.hasDoubleDualOperatorExtension_isL1Predual_doubleDual`,
  `Papers.arxiv_2104_06738.hasDoubleDualOperatorExtension_isL1Predual`,
  `Papers.arxiv_2104_06738.hasDoubleDualOperatorExtension_doubleDual_iff`,
  `Papers.arxiv_2104_06738.isL1Predual_iff_hasDoubleDualOperatorExtension`: standard Lean axioms
  Dixmier projection descent, bidual invariance, and linear bidual characterization for
  `HasDoubleDualOperatorExtension`.
* `Papers.arxiv_2104_06738.HasZeroFiniteFourPointExtensionProperty.hasFourBallIntersectionProperty`:
  derivation (under standard Lean axioms) of `HasFourBallIntersectionProperty` from the
  `4`-to-`5`-point norm-preserving Lipschitz extension property.
* `Papers.arxiv_2104_06738.HasZeroFiniteFourPointExtensionProperty.isL1Predual_doubleDual`:
  `(6) ⇒ (1)`, descent to `IsL1Predual X` from `HasZeroFiniteFourPointExtensionProperty X**`.

## Source correspondence

* Lemma 2.1 (`main.tex` lines 220–222) —
  `Papers.arxiv_2104_06738.isL1Predual_of_isLocallyComplemented` (recalling
  `PaperLib.Analysis.Normed.L1Predual.IsLocallyComplemented.isL1Predual`), and bidual downward
  descent (`main.tex` lines 206, 304) by `Papers.arxiv_2104_06738.isL1Predual_of_doubleDual`
  (recalling `PaperLib.Analysis.Normed.L1Predual.IsL1Predual.of_doubleDual`).
* Theorem 3.1 (`main.tex` lines 237–250) —
  `Papers.arxiv_2104_06738.isL1Predual_hasFreeCompactExtension`,
  `Papers.arxiv_2104_06738.HasFreeCompactExtension.hasLipschitzCompactExtension`,
  `Papers.arxiv_2104_06738.isL1Predual_hasLipschitzCompactExtension`.
* Remark 3.3 (`main.tex` lines 283–289) —
  `Papers.arxiv_2104_06738.isL1Predual_iff_hasDoubleDualOperatorExtension` (recalling
  `PaperLib.Analysis.Normed.L1Predual.isL1Predual_iff_hasDoubleDualOperatorExtension`),
  `Papers.arxiv_2104_06738.hasDoubleDualOperatorExtension_of_doubleDual`,
  `Papers.arxiv_2104_06738.hasDoubleDualOperatorExtension_isL1Predual_doubleDual`,
  `Papers.arxiv_2104_06738.hasDoubleDualOperatorExtension_isL1Predual`,
  `Papers.arxiv_2104_06738.hasDoubleDualOperatorExtension_doubleDual_iff`.
* Theorem 3.5 (`main.tex` lines 309–329) —
  `Papers.arxiv_2104_06738.hasLipschitzCompactExtension_iff_hasFreeCompactExtension`
  (`(2) ⇔ (3)`),
  `Papers.arxiv_2104_06738.HasZeroFiniteFourPointExtensionProperty.isL1Predual_doubleDual`
  (`(6) ⇒ (1)`), and
  `Papers.arxiv_2104_06738.HasZeroFiniteFourPointExtensionProperty.hasFourBallIntersectionProperty`
  (derivation of `HasFourBallIntersectionProperty`).

## Implementation notes

* `Papers.arxiv_2104_06738.HasFreeCompactExtension.hasLipschitzCompactExtension` handles empty
  subsets `N = ∅` explicitly via the zero map.
* `Papers.arxiv_2104_06738.HasZeroFiniteFourPointExtensionProperty`
  (`hasFourBallIntersectionProperty`) returns `x i₀` when `z = φ (x i₀)` and otherwise uses a
  canonical `5`-point carrier with separated metric `max δ (dist (base p) (base q))` so the
  `4`-to-`5`-point hypothesis applies regardless of whether ball centers coincide.
-/

public section

namespace Papers.arxiv_2104_06738

open NormedSpace PaperLib.Analysis.Normed.L1Predual
open Metric Set
open scoped Finset

universe u v

section LocallyComplementedAndBidual

/-- Every locally complemented subspace `Y ≤ X` (even non-closed) of an $L_1$-predual Banach space
`X` is itself an $L_1$-predual. -/
theorem isL1Predual_of_isLocallyComplemented {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {Y : Submodule ℝ X} (hY : IsLocallyComplemented Y)
    (hX : IsL1Predual X) : IsL1Predual Y :=
  hY.isL1Predual hX

/-- Downward bidual descent: for any real normed space `X` (not necessarily complete), if its
bidual `X**` is an $L_1$-predual, then `X` is an $L_1$-predual. -/
theorem isL1Predual_of_doubleDual {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : IsL1Predual (StrongDual ℝ (StrongDual ℝ X))) : IsL1Predual X :=
  IsL1Predual.of_doubleDual hX

end LocallyComplementedAndBidual

section CompactAndLipschitzFree

/-- Every $L_1$-predual Banach space admits `(1 + ε)`-extensions of compact linear operators from
`LipschitzFree N ⟨o, ho⟩` to `LipschitzFree M o` along `LipschitzFree.mapSubtype N ho` in every
domain universe `v`. -/
theorem isL1Predual_hasFreeCompactExtension {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (hX : IsL1Predual X) : HasFreeCompactExtension.{u, v} X := by
  intro M _ o N ho T hT ε hε
  exact hX.hasCompactOperatorExtension (LipschitzFree N ⟨o, ho⟩) (LipschitzFree M o)
    (LipschitzFree.mapSubtype N ho) T hT ε hε

/-- `(3) ⇒ (2)`: the Lipschitz-free compact operator extension property implies the nonlinear
Lipschitz compact extension property across any domain universe `v`. -/
theorem HasFreeCompactExtension.hasLipschitzCompactExtension {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (hX : HasFreeCompactExtension.{u, v} X) :
    HasLipschitzCompactExtension.{u, v} X := by
  intro M _ N f hf ε hε
  rcases N.eq_empty_or_nonempty with hEmpty | ⟨o, ho⟩
  · refine ⟨fun _ ↦ 0, isLipschitzCompact_const 0, fun x ↦ ?_, ?_⟩
    · exfalso
      have hx : x.1 ∈ (∅ : Set M) := hEmpty ▸ x.2
      exact hx
    · rw [lipschitzSeminorm_const]
      exact mul_nonneg (by linarith) (lipschitzSeminorm_nonneg f)
  · let c : X := f ⟨o, ho⟩
    let gFun : N → X := fun x ↦ f x - c
    have hg_comp : IsLipschitzCompact gFun := (isLipschitzCompact_sub_const_iff f c).mpr hf
    have hg_lip : IsLipschitz gFun := hg_comp.isLipschitz
    let g : LipZeroMap N ⟨o, ho⟩ X := LipZeroMap.mkOfIsLipschitz gFun hg_lip (sub_self c)
    have hg_norm : ‖g‖ = lipschitzSeminorm f := by
      rw [LipZeroMap.norm_def, LipZeroMap.coe_mkOfIsLipschitz, lipschitzSeminorm_sub_const]
    let T : LipschitzFree N ⟨o, ho⟩ →L[ℝ] X := LipschitzFree.lift g
    have hT_comp : IsCompactOperator T :=
      (LipschitzFree.isLipschitzCompact_iff_isCompactOperator_lift g).mp hg_comp
    obtain ⟨T_hat, hT_hat_comp, hT_hat_ext, hT_hat_norm⟩ := hX M o N ho T hT_comp ε hε
    let G : LipZeroMap M o X := LipschitzFree.unlift T_hat
    have hG_comp : IsLipschitzCompact (G : M → X) :=
      (LipschitzFree.isLipschitzCompact_iff_isCompactOperator_lift G).mpr
        (by simpa only [G, LipschitzFree.lift_unlift] using hT_hat_comp)
    let F : M → X := fun x ↦ G x + c
    refine ⟨F, hG_comp.add_const c, fun x ↦ ?_, ?_⟩
    · have hGx : G x.1 = g x := by
        calc G x.1
          _ = T_hat (LipschitzFree.dirac o x.1) := LipschitzFree.unlift_apply T_hat x.1
          _ = T_hat (LipschitzFree.mapSubtype N ho (LipschitzFree.dirac ⟨o, ho⟩ x)) := by
            rw [LipschitzFree.mapSubtype_dirac]
          _ = (T_hat.comp (LipschitzFree.mapSubtype N ho).toContinuousLinearMap)
                (LipschitzFree.dirac ⟨o, ho⟩ x) := rfl
          _ = T (LipschitzFree.dirac ⟨o, ho⟩ x) := by rw [hT_hat_ext]
          _ = g x := LipschitzFree.lift_dirac g x
      simp only [F, hGx, g, LipZeroMap.mkOfIsLipschitz_apply, gFun, sub_add_cancel]
    · calc lipschitzSeminorm F
        _ = lipschitzSeminorm (G : M → X) := lipschitzSeminorm_add_const (G : M → X) c
        _ = ‖G‖ := (LipZeroMap.norm_def G).symm
        _ ≤ ‖T_hat‖ := LipschitzFree.norm_unlift_le T_hat
        _ ≤ (1 + ε) * ‖T‖ := hT_hat_norm
        _ = (1 + ε) * ‖g‖ := by rw [LipschitzFree.norm_lift]
        _ = (1 + ε) * lipschitzSeminorm f := by rw [hg_norm]

/-- `(2) ⇒ (3)`: the nonlinear Lipschitz compact extension property implies the Lipschitz-free
compact operator extension property across any domain universe `v`. -/
theorem HasLipschitzCompactExtension.hasFreeCompactExtension {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (hX : HasLipschitzCompactExtension.{u, v} X) :
    HasFreeCompactExtension.{u, v} X := by
  intro M _ o N ho T hT ε hε
  let g : LipZeroMap N ⟨o, ho⟩ X := LipschitzFree.unlift T
  have hg_comp : IsLipschitzCompact (g : N → X) :=
    (LipschitzFree.isLipschitzCompact_iff_isCompactOperator_lift g).mpr
      (by simpa only [g, LipschitzFree.lift_unlift] using hT)
  obtain ⟨F, hF_comp, hF_ext, hF_norm⟩ := hX M N (g : N → X) hg_comp ε hε
  have hFo : F o = 0 := by
    calc F o
      _ = F (⟨o, ho⟩ : N) := rfl
      _ = g ⟨o, ho⟩ := hF_ext ⟨o, ho⟩
      _ = 0 := g.map_basepoint
  let G : LipZeroMap M o X := LipZeroMap.mkOfIsLipschitz F hF_comp.isLipschitz hFo
  let T_hat : LipschitzFree M o →L[ℝ] X := LipschitzFree.lift G
  refine ⟨T_hat, (LipschitzFree.isLipschitzCompact_iff_isCompactOperator_lift G).mp hF_comp, ?_, ?_⟩
  · refine LipschitzFree.ext_dirac fun x ↦ ?_
    calc (T_hat.comp (LipschitzFree.mapSubtype N ho).toContinuousLinearMap)
          (LipschitzFree.dirac ⟨o, ho⟩ x)
      _ = T_hat (LipschitzFree.dirac o x.1) := by
        rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
          LipschitzFree.mapSubtype_dirac]
      _ = G x.1 := LipschitzFree.lift_dirac G x.1
      _ = F x.1 := rfl
      _ = g x := hF_ext x
      _ = T (LipschitzFree.dirac ⟨o, ho⟩ x) := LipschitzFree.unlift_apply T x
  · calc ‖T_hat‖
      _ = ‖G‖ := LipschitzFree.norm_lift G
      _ = lipschitzSeminorm F := LipZeroMap.norm_def G
      _ ≤ (1 + ε) * lipschitzSeminorm (g : N → X) := hF_norm
      _ = (1 + ε) * ‖g‖ := by rw [LipZeroMap.norm_def]
      _ ≤ (1 + ε) * ‖T‖ :=
        mul_le_mul_of_nonneg_left (LipschitzFree.norm_unlift_le T) (by linarith)

/-- Equivalence between nonlinear `(1 + ε)`-extension of Lipschitz compact mappings and
`(1 + ε)`-extension of compact linear operators between Lipschitz-free spaces. -/
theorem hasLipschitzCompactExtension_iff_hasFreeCompactExtension {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] :
    HasLipschitzCompactExtension.{u, v} X ↔ HasFreeCompactExtension.{u, v} X :=
  ⟨HasLipschitzCompactExtension.hasFreeCompactExtension,
    HasFreeCompactExtension.hasLipschitzCompactExtension⟩

/-- Every $L_1$-predual Banach space admits, for every `ε > 0`, a Lipschitz compact extension of
any Lipschitz compact mapping `f : N → X` from a subset `N : Set M` to `M` with Lipschitz seminorm
at most `(1 + ε) * lipschitzSeminorm f`. -/
theorem isL1Predual_hasLipschitzCompactExtension {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (hX : IsL1Predual X) :
    HasLipschitzCompactExtension.{u, v} X :=
  (isL1Predual_hasFreeCompactExtension hX).hasLipschitzCompactExtension

end CompactAndLipschitzFree

section BidualDescent

private theorem hasDoubleDualOperatorExtension_of_contractive_retract {E F : Type u}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (j : E →L[ℝ] F) (π : F →L[ℝ] E)
    (hπj : π.comp j = ContinuousLinearMap.id ℝ E)
    (hj : ∀ e : E, ‖j e‖ ≤ ‖e‖) (hπ : ∀ f : F, ‖π f‖ ≤ ‖f‖)
    (hF : ∀ (Y Z : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
      (ι : Y →ₗᵢ[ℝ] Z) (S : Y →L[ℝ] F),
      ∃ S_hat : Z →L[ℝ] F, S_hat.comp ι.toContinuousLinearMap = S ∧ ‖S_hat‖ = ‖S‖) :
    ∀ (Y Z : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
      (ι : Y →ₗᵢ[ℝ] Z) (T : Y →L[ℝ] E),
      ∃ T_hat : Z →L[ℝ] E, T_hat.comp ι.toContinuousLinearMap = T ∧ ‖T_hat‖ = ‖T‖ := by
  intro Y Z _ _ _ _ _ _ ι T
  obtain ⟨G, hG_ext, hG_norm⟩ := hF Y Z ι (j.comp T)
  let T_hat : Z →L[ℝ] E := π.comp G
  have hT_hat_ext : T_hat.comp ι.toContinuousLinearMap = T := by
    calc T_hat.comp ι.toContinuousLinearMap
      _ = π.comp (G.comp ι.toContinuousLinearMap) := ContinuousLinearMap.comp_assoc π G _
      _ = π.comp (j.comp T) := by rw [hG_ext]
      _ = (π.comp j).comp T := (ContinuousLinearMap.comp_assoc π j T).symm
      _ = (ContinuousLinearMap.id ℝ E).comp T := by rw [hπj]
      _ = T := ContinuousLinearMap.id_comp T
  have hjT_le : ‖j.comp T‖ ≤ ‖T‖ :=
    ContinuousLinearMap.opNorm_le_bound (j.comp T) (norm_nonneg T) fun y ↦
      (hj (T y)).trans (T.le_opNorm y)
  refine ⟨T_hat, hT_hat_ext, le_antisymm ?_ ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound T_hat (norm_nonneg T) fun z ↦ ?_
    calc ‖T_hat z‖
      _ = ‖π (G z)‖ := rfl
      _ ≤ ‖G z‖ := hπ (G z)
      _ ≤ ‖G‖ * ‖z‖ := G.le_opNorm z
      _ = ‖j.comp T‖ * ‖z‖ := by rw [hG_norm]
      _ ≤ ‖T‖ * ‖z‖ := mul_le_mul_of_nonneg_right hjT_le (norm_nonneg z)
  · calc ‖T‖
      _ = ‖T_hat.comp ι.toContinuousLinearMap‖ := by rw [hT_hat_ext]
      _ ≤ ‖T_hat‖ * ‖ι.toContinuousLinearMap‖ := ContinuousLinearMap.opNorm_comp_le T_hat _
      _ ≤ ‖T_hat‖ * 1 := mul_le_mul_of_nonneg_left ι.norm_toContinuousLinearMap_le
        (norm_nonneg T_hat)
      _ = ‖T_hat‖ := mul_one _

/-- Downward Dixmier-projection descent for `HasDoubleDualOperatorExtension`: if bounded linear
operators into `X****` extend norm-preservingly, then bounded linear operators into `X**` extend
norm-preservingly. -/
theorem hasDoubleDualOperatorExtension_of_doubleDual {X : Type u} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X]
    (hX : HasDoubleDualOperatorExtension.{u, v} (StrongDual ℝ (StrongDual ℝ X))) :
    HasDoubleDualOperatorExtension.{u, v} X :=
  fun Y Z _ _ _ _ _ _ ι T ↦
    hasDoubleDualOperatorExtension_of_contractive_retract
      (inclusionInDoubleDual ℝ (StrongDual ℝ (StrongDual ℝ X)))
      (dixmierProj ℝ (StrongDual ℝ X))
      (dixmierProj_comp_inclusionInDoubleDual ℝ (StrongDual ℝ X))
      (double_dual_bound ℝ (StrongDual ℝ (StrongDual ℝ X)))
      (norm_dixmierProj_apply_le ℝ (StrongDual ℝ X))
      hX Y Z ι T

/-- If bounded linear operators into `X**` admit norm-preserving extensions, then `X**` is an
$L_1$-predual (for any real normed space `X`). -/
theorem hasDoubleDualOperatorExtension_isL1Predual_doubleDual {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : HasDoubleDualOperatorExtension.{u, v} X) :
    IsL1Predual (StrongDual ℝ (StrongDual ℝ X)) :=
  IsL1Predual.of_hasFiniteDimExtensionProperty.{u, v}
    (hX.hasFiniteDimExtensionProperty_doubleDual)

/-- If bounded linear operators into `X**` admit norm-preserving extensions, then `X` itself is an
$L_1$-predual (without assuming completeness of `X`). -/
theorem hasDoubleDualOperatorExtension_isL1Predual {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (hX : HasDoubleDualOperatorExtension.{u, v} X) :
    IsL1Predual X :=
  isL1Predual_of_doubleDual (hasDoubleDualOperatorExtension_isL1Predual_doubleDual hX)

/-- A real Banach space `X` satisfies `HasDoubleDualOperatorExtension` if and only if its bidual
`X**` does. -/
theorem hasDoubleDualOperatorExtension_doubleDual_iff {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] :
    HasDoubleDualOperatorExtension.{u, v} X ↔
      HasDoubleDualOperatorExtension.{u, v} (StrongDual ℝ (StrongDual ℝ X)) :=
  ⟨fun hX ↦
      (hasDoubleDualOperatorExtension_isL1Predual hX).doubleDual.hasDoubleDualOperatorExtension,
    hasDoubleDualOperatorExtension_of_doubleDual⟩

/-- Characterization of $L_1$-predual Banach spaces by norm-preserving extension of bounded linear
operators into the bidual `X**`. -/
theorem isL1Predual_iff_hasDoubleDualOperatorExtension {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] :
    IsL1Predual X ↔ HasDoubleDualOperatorExtension.{u, v} X :=
  PaperLib.Analysis.Normed.L1Predual.isL1Predual_iff_hasDoubleDualOperatorExtension

end BidualDescent

section FourPointToFourBall

private inductive PadFive : Type
  | ofFin (val : Fin 5) : PadFive
  deriving DecidableEq

private def padFiveEquiv : PadFive ≃ Fin 5 where
  toFun
    | .ofFin v => v
  invFun := .ofFin
  left_inv
    | .ofFin _ => rfl
  right_inv _ := rfl

@[instance_reducible]
private def padFiveMetricSpace {Z : Type*} [PseudoMetricSpace Z] (base : PadFive → Z)
    {δ : ℝ} (hδ : 0 < δ) : MetricSpace PadFive where
  dist p q := if p = q then 0 else max δ (dist (base p) (base q))
  dist_self p := by simp
  dist_comm p q := by
    by_cases hpq : p = q
    · subst hpq
      simp
    · have hqp : q ≠ p := Ne.symm hpq
      simp [hpq, hqp, dist_comm]
  dist_triangle p q r := by
    have hnonneg : ∀ a b : PadFive, 0 ≤ if a = b then 0 else max δ (dist (base a) (base b)) :=
      fun a b ↦ by
        split_ifs
        · exact le_rfl
        · exact le_trans hδ.le (le_max_left _ _)
    by_cases hpr : p = r
    · subst hpr
      simp only [↓reduceIte]
      exact add_nonneg (hnonneg p q) (hnonneg q p)
    · by_cases hpq : p = q
      · subst hpq
        simp [hpr]
      · by_cases hqr : q = r
        · subst hqr
          simp [hpr]
        · simp only [hpr, hpq, hqr, ↓reduceIte]
          refine max_le (le_add_of_le_of_nonneg (le_max_left _ _)
            (le_trans hδ.le (le_max_left _ _))) ?_
          exact (dist_triangle (base p) (base q) (base r)).trans
            (add_le_add (le_max_right _ _) (le_max_right _ _))
  eq_of_dist_eq_zero {p q} h := by
    change (if p = q then 0 else max δ (dist (base p) (base q))) = 0 at h
    by_contra hpq
    simp only [hpq, ↓reduceIte] at h
    linarith [le_max_left δ (dist (base p) (base q))]

/-- Every real seminormed space with the `4`-to-`5`-point norm-preserving Lipschitz extension
property satisfies Lindenstrauss's `4`-ball intersection property. -/
theorem HasZeroFiniteFourPointExtensionProperty.hasFourBallIntersectionProperty {Y : Type u}
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hY : HasZeroFiniteFourPointExtensionProperty.{u, v} Y) :
    HasFourBallIntersectionProperty Y := by
  have hY0 : HasZeroFiniteFourPointExtensionProperty.{u, 0} Y :=
    hasZeroFiniteFourPointExtensionProperty_univ_iff.{u, v, 0}.mp hY
  intro x r hpair
  let φ := evalLpInftyLi Y
  let α := closedBall (0 : StrongDual ℝ Y) 1
  have hpair_lp : ∀ i j : Fin 4, i ≠ j →
      (closedBall (φ (x i)) (r i) ∩ closedBall (φ (x j)) (r j)).Nonempty := by
    intro i j hij
    obtain ⟨w, hwi, hwj⟩ := hpair i j hij
    refine ⟨φ w, ?_, ?_⟩
    · rw [mem_closedBall, φ.isometry.dist_eq]
      exact mem_closedBall.mp hwi
    · rw [mem_closedBall, φ.isometry.dist_eq]
      exact mem_closedBall.mp hwj
  obtain ⟨z, hz⟩ := lp_hasFourBallIntersectionProperty_top α (fun i ↦ φ (x i)) r hpair_lp
  have hz_dist : ∀ i : Fin 4, dist z (φ (x i)) ≤ r i := fun i ↦
    mem_closedBall.mp (mem_iInter.mp hz i)
  by_cases hex : ∃ i₀ : Fin 4, z = φ (x i₀)
  · obtain ⟨i₀, rfl⟩ := hex
    refine ⟨x i₀, mem_iInter.mpr fun i ↦ ?_⟩
    rw [mem_closedBall, ← φ.isometry.dist_eq]
    exact hz_dist i
  · push Not at hex
    let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i : Fin 4 ↦ dist z (φ (x i)))
    have hδ_pos : 0 < δ := by
      obtain ⟨i_min, -, hi_min⟩ :=
        Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i : Fin 4 ↦ dist z (φ (x i)))
      dsimp only [δ]
      rw [hi_min]
      exact dist_pos.mpr (hex i_min)
    have hδ_le : ∀ i : Fin 4, δ ≤ dist z (φ (x i)) := fun i ↦
      Finset.inf'_le (fun j : Fin 4 ↦ dist z (φ (x j))) (Finset.mem_univ i)
    let base : PadFive → lp (fun _ : α ↦ ℝ) ⊤ := fun p ↦
      match p with
      | .ofFin v => Fin.lastCases z (fun i : Fin 4 ↦ φ (x i)) v
    let instMetric : MetricSpace PadFive := padFiveMetricSpace base hδ_pos
    let instFin : Finite PadFive := Finite.of_equiv (Fin 5) padFiveEquiv.symm
    have hdist_eq : ∀ p q : PadFive,
        dist p q = if p = q then 0 else max δ (dist (base p) (base q)) := fun _ _ ↦ rfl
    have hinjN : Function.Injective (fun i : Fin 4 ↦ PadFive.ofFin i.castSucc) := fun i j hij ↦
      Fin.castSucc_injective 4 (PadFive.ofFin.inj hij)
    let N : Set PadFive := range (fun i : Fin 4 ↦ PadFive.ofFin i.castSucc)
    let eN : Fin 4 ≃ N := Equiv.ofInjective (fun i : Fin 4 ↦ PadFive.ofFin i.castSucc) hinjN
    have hNcard : N.ncard = 4 := by
      rw [← Nat.card_coe_set_eq]
      exact (Nat.card_congr eN.symm).trans (Nat.card_fin 4)
    have hMcard : Nat.card PadFive = 5 :=
      (Nat.card_congr padFiveEquiv).trans (Nat.card_fin 5)
    let f : N → Y := x ∘ eN.symm
    have hcoe_eN : ∀ i : Fin 4, ((eN i : N) : PadFive) = PadFive.ofFin i.castSucc := fun i ↦
      congrArg Subtype.val (Equiv.ofInjective_apply _ hinjN i)
    have hbase_eN : ∀ i : Fin 4, base (eN i : PadFive) = φ (f (eN i)) := fun i ↦ by
      rw [hcoe_eN i]
      change Fin.lastCases z (fun k : Fin 4 ↦ φ (x k)) i.castSucc = φ (x (eN.symm (eN i)))
      rw [Fin.lastCases_castSucc, eN.symm_apply_apply]
    have hf_bound : ∀ p q : N, dist (f p) (f q) ≤ 1 * dist p q := by
      intro p q
      obtain ⟨i, rfl⟩ := eN.surjective p
      obtain ⟨j, rfl⟩ := eN.surjective q
      by_cases hij : i = j
      · subst hij
        simp
      · have hpq' : (eN i : PadFive) ≠ (eN j : PadFive) :=
          Subtype.coe_ne_coe.mpr (eN.injective.ne hij)
        calc dist (f (eN i)) (f (eN j))
          _ = dist (φ (f (eN i))) (φ (f (eN j))) := (φ.isometry.dist_eq _ _).symm
          _ = dist (base (eN i : PadFive)) (base (eN j : PadFive)) := by
            rw [hbase_eN i, hbase_eN j]
          _ ≤ max δ (dist (base (eN i : PadFive)) (base (eN j : PadFive))) := le_max_right _ _
          _ = dist (eN i : PadFive) (eN j : PadFive) := by
            simp only [hdist_eq, hpq', ↓reduceIte]
          _ = 1 * dist (eN i) (eN j) := (one_mul _).symm
    have hfLip : IsLipschitz f := isLipschitz_iff_exists_real.mpr ⟨1, zero_le_one, hf_bound⟩
    have hfSemi : lipschitzSeminorm f ≤ 1 := lipschitzSeminorm_le_of_forall zero_le_one hf_bound
    obtain ⟨F, hFLip, hFExt, hFSemi⟩ := @hY0 PadFive instMetric instFin N hNcard hMcard f hfLip
    refine ⟨F (.ofFin 4), mem_iInter.mpr fun i ↦ ?_⟩
    have hFi : F (.ofFin i.castSucc) = x i := by
      calc F (.ofFin i.castSucc)
        _ = F (eN i : PadFive) := by rw [← hcoe_eN i]
        _ = f (eN i) := hFExt (eN i)
        _ = x i := by simp only [f, Function.comp_apply, eN.symm_apply_apply]
    have hne4 : (PadFive.ofFin 4 : PadFive) ≠ PadFive.ofFin i.castSucc := by
      intro heq
      have hval := congrArg Fin.val (PadFive.ofFin.inj heq)
      change 4 = i.val at hval
      exact absurd hval (by omega)
    have hbase4 : base (.ofFin 4) = z := by
      change Fin.lastCases z (fun k : Fin 4 ↦ φ (x k)) (Fin.last 4) = z
      exact Fin.lastCases_last
    have hbase_i : base (.ofFin i.castSucc) = φ (x i) := by
      change Fin.lastCases z (fun k : Fin 4 ↦ φ (x k)) i.castSucc = φ (x i)
      exact Fin.lastCases_castSucc _
    have hdist4 : dist (PadFive.ofFin 4) (PadFive.ofFin i.castSucc) = dist z (φ (x i)) := by
      rw [hdist_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hne4), hbase4, hbase_i]
      exact max_eq_right (hδ_le i)
    rw [mem_closedBall]
    calc dist (F (.ofFin 4)) (x i)
      _ = dist (F (.ofFin 4)) (F (.ofFin i.castSucc)) := by rw [hFi]
      _ ≤ lipschitzSeminorm F * dist (PadFive.ofFin 4) (PadFive.ofFin i.castSucc) :=
        dist_le_lipschitzSeminorm_mul_dist hFLip _ _
      _ = lipschitzSeminorm f * dist z (φ (x i)) := by rw [hFSemi, hdist4]
      _ ≤ 1 * dist z (φ (x i)) := mul_le_mul_of_nonneg_right hfSemi dist_nonneg
      _ = dist z (φ (x i)) := one_mul _
      _ ≤ r i := hz_dist i

/-- `(6) ⇒ (1)`: if `X**` has the `4`-to-`5`-point norm-preserving Lipschitz extension property,
then `X` is an $L_1$-predual (without assuming completeness of `X`). -/
theorem HasZeroFiniteFourPointExtensionProperty.isL1Predual_doubleDual {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : HasZeroFiniteFourPointExtensionProperty.{u, v} (StrongDual ℝ (StrongDual ℝ X))) :
    IsL1Predual X :=
  IsL1Predual.of_doubleDual
    (IsL1Predual.of_hasFourBallIntersectionProperty hX.hasFourBallIntersectionProperty)

end FourPointToFourBall

end Papers.arxiv_2104_06738
