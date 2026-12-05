module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Soon-Mo Jung, "Hyers-Ulam stability of isometries on bounded domains",
arXiv:2105.00179 (v1), https://arxiv.org/abs/2105.00179.
Original paper copyright (c) 2021 Soon-Mo Jung, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author or copyright holder is implied.
See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Topology.MetricSpace.QuasiIsometry

/-!
# Core Definitions for Hyers–Ulam Stability of Isometries on Bounded Domains

This module defines the shared predicates and constructions for the formalization of Soon-Mo Jung,
*Hyers-Ulam stability of isometries on bounded domains*, `arXiv:2105.00179v1`, using canonical
`Mathlib` and `PaperLib` carriers (`Metric.IsRoughIsometricEmbedding`,
`EuclideanSpace ℝ (Fin n)`) inside `namespace Papers.arxiv_2105_00179`.

It also provides the isometry composition helpers `isRoughIsometricEmbedding_comp_isometry_left`
and `isRoughIsometricEmbedding_comp_isometry_right`.
-/

public section

namespace Papers.arxiv_2105_00179

/-! ### 1. Approximate isometries and Hyers–Ulam stability -/

section ApproximateIsometries

variable {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Norm characterization of `Metric.IsRoughIsometricEmbedding` between seminormed additive
commutative groups (`\label{eq:2020-7-26-1}`). -/
theorem isRoughIsometricEmbedding_iff_norm {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {ε : ℝ} {f : E → F} :
    Metric.IsRoughIsometricEmbedding ε f ↔
      0 ≤ ε ∧ ∀ x y : E, |‖f x - f y‖ - ‖x - y‖| ≤ ε := by
  rw [Metric.isRoughIsometricEmbedding_iff_abs]
  simp only [dist_eq_norm]

/-- Norm characterization of `Metric.IsRoughIsometricEmbedding` for a map `f : D → F` defined on a
subset `D : Set E` of a seminormed additive commutative group. -/
theorem isRoughIsometricEmbedding_subtype_iff {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {D : Set E} {ε : ℝ} {f : D → F} :
    Metric.IsRoughIsometricEmbedding ε f ↔
      0 ≤ ε ∧ ∀ x y : D, |‖f x - f y‖ - ‖(x : E) - (y : E)‖| ≤ ε := by
  rw [Metric.isRoughIsometricEmbedding_iff_abs]
  simp only [Subtype.dist_eq, dist_eq_norm]

/-- Restricting `f : X → Y` to `s : Set X` yields a `Metric.IsRoughIsometricEmbedding ε` if and
only if `0 ≤ ε` and `|dist (f x) (f y) - dist x y| ≤ ε` for all `x ∈ s` and `y ∈ s`. -/
theorem isRoughIsometricEmbedding_domRestrict_iff {ε : ℝ} {f : X → Y} {s : Set X} :
    Metric.IsRoughIsometricEmbedding ε (s.domRestrict f) ↔
      0 ≤ ε ∧ ∀ x ∈ s, ∀ y ∈ s, |dist (f x) (f y) - dist x y| ≤ ε := by
  rw [Metric.isRoughIsometricEmbedding_iff_abs]
  simp [Subtype.forall, Subtype.dist_eq]

/-- Post-composing a `Metric.IsRoughIsometricEmbedding ε` with an isometry preserves it. -/
theorem isRoughIsometricEmbedding_comp_isometry_left [PseudoMetricSpace Z] {ε : ℝ} {f : X → Y}
    {g : Y → Z} (hf : Metric.IsRoughIsometricEmbedding ε f) (hg : Isometry g) :
    Metric.IsRoughIsometricEmbedding ε (g ∘ f) := by
  simpa using hg.isRoughIsometricEmbedding_zero.comp hf

/-- Pre-composing a `Metric.IsRoughIsometricEmbedding ε` with an isometry preserves it. -/
theorem isRoughIsometricEmbedding_comp_isometry_right [PseudoMetricSpace Z] {ε : ℝ} {g : X → Y}
    {f : Y → Z} (hf : Metric.IsRoughIsometricEmbedding ε f) (hg : Isometry g) :
    Metric.IsRoughIsometricEmbedding ε (f ∘ g) := by
  simpa using hf.comp hg.isRoughIsometricEmbedding_zero

end ApproximateIsometries

/-- The isometry functional equation from `E` to `F` satisfies *Hyers–Ulam stability*
(`\label{eq:2020-11-1-1}`) if there exists `K > 0` such that for every `ε ≥ 0` and every
`ε`-isometry `f : E → F` (`Metric.IsRoughIsometricEmbedding ε f`), there is an isometry `U : E → F`
with `‖f x - U x‖ ≤ K * ε` for all `x : E`. -/
def HasIsometryHyersUlamStability (E F : Type*) [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] : Prop :=
  ∃ K > 0, ∀ ε ≥ 0, ∀ f : E → F, Metric.IsRoughIsometricEmbedding ε f →
    ∃ U : E → F, Isometry U ∧ ∀ x : E, ‖f x - U x‖ ≤ K * ε

/-- Definitional unfolding of `HasIsometryHyersUlamStability`. -/
theorem hasIsometryHyersUlamStability_def (E F : Type*) [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] :
    HasIsometryHyersUlamStability E F ↔
      ∃ K > 0, ∀ ε ≥ 0, ∀ f : E → F, Metric.IsRoughIsometricEmbedding ε f →
        ∃ U : E → F, Isometry U ∧ ∀ x : E, ‖f x - U x‖ ≤ K * ε :=
  Iff.rfl

@[simp, grind =]
theorem hasIsometryHyersUlamStability_iff {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] :
    HasIsometryHyersUlamStability E F ↔
      ∃ K > 0, ∀ ε ≥ 0, ∀ f : E → F, Metric.IsRoughIsometricEmbedding ε f →
        ∃ U : E → F, Isometry U ∧ ∀ x : E, ‖f x - U x‖ ≤ K * ε :=
  Iff.rfl

/-- Restricted Hyers–Ulam stability of isometries on a subset `D : Set E` into `F`: there exists
`K > 0` such that every `ε`-isometry `f : D → F` is within `K * ε` of an isometry `U : D → F`. -/
def HasIsometryHyersUlamStabilityOn (E F : Type*) [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] (D : Set E) : Prop :=
  ∃ K > 0, ∀ ε ≥ 0, ∀ f : D → F, Metric.IsRoughIsometricEmbedding ε f →
    ∃ U : D → F, Isometry U ∧ ∀ x : D, ‖f x - U x‖ ≤ K * ε

/-- Definitional unfolding of `HasIsometryHyersUlamStabilityOn`. -/
theorem hasIsometryHyersUlamStabilityOn_def (E F : Type*) [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] (D : Set E) :
    HasIsometryHyersUlamStabilityOn E F D ↔
      ∃ K > 0, ∀ ε ≥ 0, ∀ f : D → F, Metric.IsRoughIsometricEmbedding ε f →
        ∃ U : D → F, Isometry U ∧ ∀ x : D, ‖f x - U x‖ ≤ K * ε :=
  Iff.rfl

@[simp, grind =]
theorem hasIsometryHyersUlamStabilityOn_iff {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {D : Set E} :
    HasIsometryHyersUlamStabilityOn E F D ↔
      ∃ K > 0, ∀ ε ≥ 0, ∀ f : D → F, Metric.IsRoughIsometricEmbedding ε f →
        ∃ U : D → F, Isometry U ∧ ∀ x : D, ‖f x - U x‖ ≤ K * ε :=
  Iff.rfl

/-! ### 2. Standard frame and Jung's recurrence system -/

/-- The standard frame `{0} ∪ {e_0, …, e_{n-1}}` in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def standardFrame (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  insert 0 (Set.range fun i : Fin n ↦ EuclideanSpace.single i (1 : ℝ))

/-- Definitional unfolding of `standardFrame`. -/
theorem standardFrame_def (n : ℕ) :
    standardFrame n = insert 0 (Set.range fun i : Fin n ↦ EuclideanSpace.single i (1 : ℝ)) := by
  rw [standardFrame]

/-- Membership characterization for `standardFrame`. -/
@[simp, grind =]
theorem mem_standardFrame_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ standardFrame n ↔ x = 0 ∨ ∃ i : Fin n, EuclideanSpace.single i (1 : ℝ) = x := by
  simp [standardFrame]

/-- The origin belongs to `standardFrame n`. -/
theorem zero_mem_standardFrame (n : ℕ) : (0 : EuclideanSpace ℝ (Fin n)) ∈ standardFrame n :=
  mem_standardFrame_iff.mpr (Or.inl rfl)

/-- Every standard basis vector `EuclideanSpace.single i 1` belongs to `standardFrame n`. -/
theorem single_mem_standardFrame {n : ℕ} (i : Fin n) :
    EuclideanSpace.single i (1 : ℝ) ∈ standardFrame n :=
  mem_standardFrame_iff.mpr (Or.inr ⟨i, rfl⟩)

/-- Sum of squares `∑_{k < n - 1} c_{k+1, k}^2` of the first subdiagonal entries
(`\label{thm:ndlemma}`). -/
def jungSigma {n : ℕ} (c : Fin n → Fin n → ℕ) : ℕ :=
  ∑ k : Fin (n - 1), (c ⟨(k : ℕ) + 1, by omega⟩ ⟨(k : ℕ), by omega⟩) ^ 2

/-- Definitional unfolding of `jungSigma`. -/
theorem jungSigma_def {n : ℕ} (c : Fin n → Fin n → ℕ) :
    jungSigma c = ∑ k : Fin (n - 1), (c ⟨(k : ℕ) + 1, by omega⟩ ⟨(k : ℕ), by omega⟩) ^ 2 := by
  rw [jungSigma]

/-- Admissible upper bound `min (1 / jungSigma c) (min (inf_i 1 / (2 * c i i)) (1 / 12))` on `ε`. -/
noncomputable def jungEpsUpperBound {n : ℕ} (hn : 2 ≤ n) (c : Fin n → Fin n → ℕ) : ℝ :=
  min (1 / (jungSigma c : ℝ))
    (min (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
      fun i : Fin n ↦ 1 / (2 * (c i i : ℝ))) (1 / 12))

/-- Definitional unfolding of `jungEpsUpperBound`. -/
theorem jungEpsUpperBound_def {n : ℕ} (hn : 2 ≤ n) (c : Fin n → Fin n → ℕ) :
    jungEpsUpperBound hn c =
      min (1 / (jungSigma c : ℝ))
        (min (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
          fun i : Fin n ↦ 1 / (2 * (c i i : ℝ))) (1 / 12)) := by
  rw [jungEpsUpperBound]

/-- Predicate asserting that an `n × n` natural-number matrix `c` forms an admissible preliminary
coefficient system at tolerance `ε` (`\label{eq:2021-1-23}`, `\label{eq:diffeq1p}`,
`\label{eq:diffeq2p}`). -/
def IsJungCoeffSystem {n : ℕ} (ε : ℝ) (c : Fin n → Fin n → ℕ) : Prop :=
  (∀ i j : Fin n, j ≤ i → 0 < c i j) ∧
  (∀ i₁ i₂ j : Fin n, j < i₁ → j < i₂ → c i₁ j = c i₂ j) ∧
  (∀ j : Fin n, 0 < (j : ℕ) →
    ∑ k : Fin j, (c ⟨(k : ℕ) + 1, by omega⟩ ⟨(k : ℕ), by omega⟩) ^ 2 ≤
      (3 * c j j - 1) * (c j j - 1)) ∧
  (∀ k : Fin (n - 1),
    0 < 1 - (c ⟨(k : ℕ), by omega⟩ ⟨(k : ℕ), by omega⟩ : ℝ) * ε ∧
    (4 + 2 * Real.sqrt 2 + ε +
        2 * (∑ r : Fin k,
          ((c ⟨(r : ℕ) + 1, by omega⟩ ⟨(r : ℕ), by omega⟩ : ℝ) ^ 2)) * ε) /
      (2 * (1 - (c ⟨(k : ℕ), by omega⟩ ⟨(k : ℕ), by omega⟩ : ℝ) * ε)) ≤
    (c ⟨(k : ℕ) + 1, by omega⟩ ⟨(k : ℕ), by omega⟩ : ℝ))

@[simp, grind =]
theorem isJungCoeffSystem_iff {n : ℕ} {ε : ℝ} {c : Fin n → Fin n → ℕ} :
    IsJungCoeffSystem ε c ↔
      (∀ i j : Fin n, j ≤ i → 0 < c i j) ∧
      (∀ i₁ i₂ j : Fin n, j < i₁ → j < i₂ → c i₁ j = c i₂ j) ∧
      (∀ j : Fin n, 0 < (j : ℕ) →
        ∑ k : Fin j, (c ⟨(k : ℕ) + 1, by omega⟩ ⟨(k : ℕ), by omega⟩) ^ 2 ≤
          (3 * c j j - 1) * (c j j - 1)) ∧
      (∀ k : Fin (n - 1),
        0 < 1 - (c ⟨(k : ℕ), by omega⟩ ⟨(k : ℕ), by omega⟩ : ℝ) * ε ∧
        (4 + 2 * Real.sqrt 2 + ε +
            2 * (∑ r : Fin k,
              ((c ⟨(r : ℕ) + 1, by omega⟩ ⟨(r : ℕ), by omega⟩ : ℝ) ^ 2)) * ε) /
          (2 * (1 - (c ⟨(k : ℕ), by omega⟩ ⟨(k : ℕ), by omega⟩ : ℝ) * ε)) ≤
        (c ⟨(k : ℕ) + 1, by omega⟩ ⟨(k : ℕ), by omega⟩ : ℝ)) :=
  Iff.rfl

/-- Lower-triangular entries of an `IsJungCoeffSystem` are positive. -/
theorem IsJungCoeffSystem.pos {n : ℕ} {ε : ℝ} {c : Fin n → Fin n → ℕ}
    (hc : IsJungCoeffSystem ε c) {i j : Fin n} (hji : j ≤ i) : 0 < c i j :=
  hc.1 i j hji

/-- Strictly lower-triangular entries in the same column of an `IsJungCoeffSystem` are equal. -/
theorem IsJungCoeffSystem.col_eq {n : ℕ} {ε : ℝ} {c : Fin n → Fin n → ℕ}
    (hc : IsJungCoeffSystem ε c) {i₁ i₂ j : Fin n} (h₁ : j < i₁) (h₂ : j < i₂) :
    c i₁ j = c i₂ j :=
  hc.2.1 i₁ i₂ j h₁ h₂

/-- Diagonal quadratic recurrence inequality of an `IsJungCoeffSystem`. -/
theorem IsJungCoeffSystem.diag_bound {n : ℕ} {ε : ℝ} {c : Fin n → Fin n → ℕ}
    (hc : IsJungCoeffSystem ε c) {j : Fin n} (hj : 0 < (j : ℕ)) :
    ∑ k : Fin j, (c ⟨(k : ℕ) + 1, by omega⟩ ⟨(k : ℕ), by omega⟩) ^ 2 ≤
      (3 * c j j - 1) * (c j j - 1) :=
  hc.2.2.1 j hj

/-- Positivity of `1 - c_{kk} * ε` in an `IsJungCoeffSystem`. -/
theorem IsJungCoeffSystem.one_sub_diag_mul_pos {n : ℕ} {ε : ℝ} {c : Fin n → Fin n → ℕ}
    (hc : IsJungCoeffSystem ε c) (k : Fin (n - 1)) :
    0 < 1 - (c ⟨(k : ℕ), by omega⟩ ⟨(k : ℕ), by omega⟩ : ℝ) * ε :=
  (hc.2.2.2 k).1

/-- Subdiagonal recurrence inequality of an `IsJungCoeffSystem`. -/
theorem IsJungCoeffSystem.subdiag_bound {n : ℕ} {ε : ℝ} {c : Fin n → Fin n → ℕ}
    (hc : IsJungCoeffSystem ε c) (k : Fin (n - 1)) :
    (4 + 2 * Real.sqrt 2 + ε +
        2 * (∑ r : Fin k,
          ((c ⟨(r : ℕ) + 1, by omega⟩ ⟨(r : ℕ), by omega⟩ : ℝ) ^ 2)) * ε) /
      (2 * (1 - (c ⟨(k : ℕ), by omega⟩ ⟨(k : ℕ), by omega⟩ : ℝ) * ε)) ≤
    (c ⟨(k : ℕ) + 1, by omega⟩ ⟨(k : ℕ), by omega⟩ : ℝ) :=
  (hc.2.2.2 k).2

end Papers.arxiv_2105_00179
