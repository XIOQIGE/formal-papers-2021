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

public import PaperLib.Analysis.Normed.L1Predual.Basic
public import PaperLib.Analysis.Normed.L1Predual.FourBall
public import PaperLib.Analysis.Normed.L1Predual.Lindenstrauss
public import PaperLib.Analysis.Normed.L1Predual.LocallyComplemented
public import PaperLib.Analysis.LipschitzFree.Basic
public import PaperLib.Analysis.LipschitzFree.CompactMap
public import PaperLib.Analysis.LipschitzFree.LipZero

/-!
# Nonlinear Lipschitz Extension Properties for $L_1$-Preduals

This module defines the six nonlinear and Lipschitz-free extension predicates studied in
Abraham Rueda Zoca, *A characterisation of $L_1$-preduals in terms of extending Lipschitz maps*
(`main.tex`, `arXiv:2104.06738v1`).

## Main declarations

* `Papers.arxiv_2104_06738.HasLipschitzCompactExtension`: `(1 + ε)`-extension of Lipschitz
  compact maps to Lipschitz compact maps (Theorem 3.5 item `(2)`).
* `Papers.arxiv_2104_06738.HasLipschitzCompactToLipExtension`: `(1 + ε)`-extension of Lipschitz
  compact maps to Lipschitz maps (item `(2')`).
* `Papers.arxiv_2104_06738.HasFreeCompactExtension`: `(1 + ε)`-extension of compact operators
  between pointed Lipschitz-free spaces (item `(3)`).
* `Papers.arxiv_2104_06738.HasEpsilonFiniteExtensionProperty`: fixed-`ε` extension of Lipschitz
  maps on finite metric spaces (Section 3, line 252; at `ε = 0` on `X**`, item `(5)`).
* `Papers.arxiv_2104_06738.HasAlmostFiniteExtensionProperty`: `∀ ε > 0` finite extension
  property (item `(4)`).
* `Papers.arxiv_2104_06738.HasZeroFiniteFourPointExtensionProperty`: norm-preserving extension
  from `4`-point subsets to `5`-point metric spaces (on `X**`, item `(6)`).
-/

public section

namespace Papers.arxiv_2104_06738

open Metric Set NormedSpace PaperLib.Analysis.Normed.L1Predual

universe u v

/-- A real seminormed space `X : Type u` has the *Lipschitz compact extension property* at domain
universe `v` if for every metric space `M : Type v`, every subset `N : Set M`, every Lipschitz
compact mapping `f : N → X`, and every `ε > 0`, there exists a Lipschitz compact mapping
`F : M → X` extending `f` with `Metric.lipschitzSeminorm F ≤ (1 + ε) * Metric.lipschitzSeminorm f`.
-/
@[expose] def HasLipschitzCompactExtension (X : Type u) [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] : Prop :=
  ∀ (M : Type v) [MetricSpace M] (N : Set M) (f : N → X),
    Metric.IsLipschitzCompact f →
    ∀ ε : ℝ, 0 < ε →
      ∃ F : M → X,
        Metric.IsLipschitzCompact F ∧
        (∀ x : N, F x = f x) ∧
        Metric.lipschitzSeminorm F ≤ (1 + ε) * Metric.lipschitzSeminorm f

/-- Definitional unfolding lemma for `HasLipschitzCompactExtension`. -/
lemma hasLipschitzCompactExtension_def (X : Type u) [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] :
    HasLipschitzCompactExtension.{u, v} X =
      (∀ (M : Type v) [MetricSpace M] (N : Set M) (f : N → X),
        Metric.IsLipschitzCompact f →
        ∀ ε : ℝ, 0 < ε →
          ∃ F : M → X,
            Metric.IsLipschitzCompact F ∧
            (∀ x : N, F x = f x) ∧
            Metric.lipschitzSeminorm F ≤ (1 + ε) * Metric.lipschitzSeminorm f) :=
  rfl

/-- A real seminormed space `X : Type u` has the *Lipschitz-compact-to-Lipschitz extension
property* at domain universe `v` if for every metric space `M : Type v`, every subset `N : Set M`,
every Lipschitz compact mapping `f : N → X`, and every `ε > 0`, there exists a Lipschitz mapping
`F : M → X` extending `f` with `Metric.lipschitzSeminorm F ≤ (1 + ε) * Metric.lipschitzSeminorm f`.
-/
@[expose] def HasLipschitzCompactToLipExtension (X : Type u) [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] : Prop :=
  ∀ (M : Type v) [MetricSpace M] (N : Set M) (f : N → X),
    Metric.IsLipschitzCompact f →
    ∀ ε : ℝ, 0 < ε →
      ∃ F : M → X,
        Metric.IsLipschitz F ∧
        (∀ x : N, F x = f x) ∧
        Metric.lipschitzSeminorm F ≤ (1 + ε) * Metric.lipschitzSeminorm f

/-- Definitional unfolding lemma for `HasLipschitzCompactToLipExtension`. -/
lemma hasLipschitzCompactToLipExtension_def (X : Type u) [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] :
    HasLipschitzCompactToLipExtension.{u, v} X =
      (∀ (M : Type v) [MetricSpace M] (N : Set M) (f : N → X),
        Metric.IsLipschitzCompact f →
        ∀ ε : ℝ, 0 < ε →
          ∃ F : M → X,
            Metric.IsLipschitz F ∧
            (∀ x : N, F x = f x) ∧
            Metric.lipschitzSeminorm F ≤ (1 + ε) * Metric.lipschitzSeminorm f) :=
  rfl

/-- A real seminormed space `X : Type u` has the *Lipschitz-free compact operator extension
property* at domain universe `v` if for every pointed metric space `(M, o)` in `Type v`, every
subset `N : Set M` containing `o`, every compact continuous linear operator
`T : LipschitzFree N ⟨o, ho⟩ →L[ℝ] X`, and every `ε > 0`, there exists a compact continuous linear
operator `T_hat : LipschitzFree M o →L[ℝ] X` extending `T` along `LipschitzFree.mapSubtype N ho`
with `‖T_hat‖ ≤ (1 + ε) * ‖T‖`. -/
@[expose] def HasFreeCompactExtension (X : Type u) [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] : Prop :=
  ∀ (M : Type v) [MetricSpace M] (o : M) (N : Set M) (ho : o ∈ N)
    (T : LipschitzFree N ⟨o, ho⟩ →L[ℝ] X),
    IsCompactOperator T →
    ∀ ε : ℝ, 0 < ε →
      ∃ T_hat : LipschitzFree M o →L[ℝ] X,
        IsCompactOperator T_hat ∧
        T_hat.comp (LipschitzFree.mapSubtype N ho).toContinuousLinearMap = T ∧
        ‖T_hat‖ ≤ (1 + ε) * ‖T‖

/-- Definitional unfolding lemma for `HasFreeCompactExtension`. -/
lemma hasFreeCompactExtension_def (X : Type u) [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] :
    HasFreeCompactExtension.{u, v} X =
      (∀ (M : Type v) [MetricSpace M] (o : M) (N : Set M) (ho : o ∈ N)
        (T : LipschitzFree N ⟨o, ho⟩ →L[ℝ] X),
        IsCompactOperator T →
        ∀ ε : ℝ, 0 < ε →
          ∃ T_hat : LipschitzFree M o →L[ℝ] X,
            IsCompactOperator T_hat ∧
            T_hat.comp (LipschitzFree.mapSubtype N ho).toContinuousLinearMap = T ∧
            ‖T_hat‖ ≤ (1 + ε) * ‖T‖) :=
  rfl

/-- A seminormed additive commutative group `X : Type u` has the *`ε`-finite extension property*
at domain universe `v` if for every finite metric space `M : Type v`, every subset `N : Set M`, and
every Lipschitz mapping `f : N → X`, there exists a Lipschitz mapping `F : M → X` extending `f`
with `Metric.lipschitzSeminorm F ≤ (1 + ε) * Metric.lipschitzSeminorm f`. -/
@[expose] def HasEpsilonFiniteExtensionProperty (X : Type u) [SeminormedAddCommGroup X]
    (ε : ℝ) : Prop :=
  ∀ (M : Type v) [MetricSpace M] [Finite M] (N : Set M) (f : N → X),
    Metric.IsLipschitz f →
      ∃ F : M → X,
        Metric.IsLipschitz F ∧
        (∀ x : N, F x = f x) ∧
        Metric.lipschitzSeminorm F ≤ (1 + ε) * Metric.lipschitzSeminorm f

/-- Definitional unfolding lemma for `HasEpsilonFiniteExtensionProperty`. -/
lemma hasEpsilonFiniteExtensionProperty_def (X : Type u) [SeminormedAddCommGroup X] (ε : ℝ) :
    HasEpsilonFiniteExtensionProperty.{u, v} X ε =
      (∀ (M : Type v) [MetricSpace M] [Finite M] (N : Set M) (f : N → X),
        Metric.IsLipschitz f →
          ∃ F : M → X,
            Metric.IsLipschitz F ∧
            (∀ x : N, F x = f x) ∧
            Metric.lipschitzSeminorm F ≤ (1 + ε) * Metric.lipschitzSeminorm f) :=
  rfl

/-- A seminormed additive commutative group `X : Type u` has the *almost finite extension
property* at domain universe `v` if it satisfies `HasEpsilonFiniteExtensionProperty.{u, v} X ε`
for every `ε > 0`. -/
@[expose] def HasAlmostFiniteExtensionProperty (X : Type u) [SeminormedAddCommGroup X] : Prop :=
  ∀ ε : ℝ, 0 < ε → HasEpsilonFiniteExtensionProperty.{u, v} X ε

/-- Definitional unfolding lemma for `HasAlmostFiniteExtensionProperty`. -/
lemma hasAlmostFiniteExtensionProperty_def (X : Type u) [SeminormedAddCommGroup X] :
    HasAlmostFiniteExtensionProperty.{u, v} X =
      (∀ ε : ℝ, 0 < ε → HasEpsilonFiniteExtensionProperty.{u, v} X ε) :=
  rfl

/-- Characterization of `HasAlmostFiniteExtensionProperty` by quantifying over `ε > 0`. -/
lemma hasAlmostFiniteExtensionProperty_iff {X : Type u} [SeminormedAddCommGroup X] :
    HasAlmostFiniteExtensionProperty.{u, v} X ↔
      ∀ ε : ℝ, 0 < ε → HasEpsilonFiniteExtensionProperty.{u, v} X ε :=
  Iff.rfl

/-- A seminormed additive commutative group `X : Type u` has the *zero-distortion
four-to-five-point finite extension property* at domain universe `v` if for every `5`-point metric
space `M : Type v`, every `4`-point subset `N : Set M`, and every Lipschitz mapping `f : N → X`,
there exists a Lipschitz mapping `F : M → X` extending `f` with
`Metric.lipschitzSeminorm F = Metric.lipschitzSeminorm f`. -/
@[expose] def HasZeroFiniteFourPointExtensionProperty (X : Type u) [SeminormedAddCommGroup X] :
    Prop :=
  ∀ (M : Type v) [MetricSpace M] [Finite M] (N : Set M),
    N.ncard = 4 →
    Nat.card M = 5 →
    ∀ f : N → X, Metric.IsLipschitz f →
      ∃ F : M → X,
        Metric.IsLipschitz F ∧
        (∀ x : N, F x = f x) ∧
        Metric.lipschitzSeminorm F = Metric.lipschitzSeminorm f

/-- Definitional unfolding lemma for `HasZeroFiniteFourPointExtensionProperty`. -/
lemma hasZeroFiniteFourPointExtensionProperty_def (X : Type u) [SeminormedAddCommGroup X] :
    HasZeroFiniteFourPointExtensionProperty.{u, v} X =
      (∀ (M : Type v) [MetricSpace M] [Finite M] (N : Set M),
        N.ncard = 4 →
        Nat.card M = 5 →
        ∀ f : N → X, Metric.IsLipschitz f →
          ∃ F : M → X,
            Metric.IsLipschitz F ∧
            (∀ x : N, F x = f x) ∧
            Metric.lipschitzSeminorm F = Metric.lipschitzSeminorm f) :=
  rfl

end Papers.arxiv_2104_06738
