module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared Krandel, Raanan Schul, "Iterating the
   Big‐Pieces operator and larger sets", arXiv:2108.01581, https://arxiv.org/abs/2108.01581,
   DOI: https://doi.org/10.1112/blms.12683. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_01581.BoundedCase

/-!
# Unbounded-Diameter Shells and the Full Big-Pieces Superset Theorem

This module formalizes the unbounded-diameter case ($\mathrm{diam}(E) = \infty$) and the unified
full statement of the Big-Pieces superset theorem for iterated Big-Pieces sets
`E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ)` in metric spaces, verified under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2108_01581.unboundedScaleBase`,
  `Papers.arxiv_2108_01581.unboundedShellADRConst`,
  `Papers.arxiv_2108_01581.unboundedShellBPConst`,
  `Papers.arxiv_2108_01581.unboundedADRConst`,
  `Papers.arxiv_2108_01581.unboundedBPConst`,
  `Papers.arxiv_2108_01581.supersetADRConst`,
  `Papers.arxiv_2108_01581.supersetBPConst`: explicit quantitative scale, regularity, and
  Big-Pieces constants for the annular shell union and the unified superset construction.
* `Papers.arxiv_2108_01581.exists_superset_bigPiecesWith_of_unbounded`: constructs an unbounded
  closed superset $F = \bigcup_{n=0}^\infty \tilde{F}_n \supseteq E$ in $\mathrm{BP}(\mathcal{F})$
  when $E$ is unbounded.
* `Papers.arxiv_2108_01581.exists_superset_bigPiecesWith`: unified quantitative Big-Pieces
  superset theorem combining the bounded and unbounded cases.
* `Papers.arxiv_2108_01581.exists_superset_bigPieces_of_mem_bigPiecesIter_two`: existential
  formulation constructing $F \supseteq E$ with `IsADR k F` and `F ∈ bigPieces k ℱ` for every
  `E ∈ bigPiecesIter k ℱ 2`.
* `Papers.arxiv_2108_01581.isADRWith_Ici_real`,
  `Papers.arxiv_2108_01581.exists_superset_bigPiecesWith_Ici_real`: concrete unbounded
  $1$-Ahlfors–David regular witness $[0, \infty) \subseteq \mathbb{R}$.

## Source correspondence

* `\label{t:thm-1}` (infinite-diameter proof and full theorem statement, `BP_-_FINAL.tex`,
  Section 3, `arXiv:2108.01581`) —
  `Papers.arxiv_2108_01581.exists_superset_bigPiecesWith_of_unbounded`,
  `Papers.arxiv_2108_01581.exists_superset_bigPiecesWith`,
  `Papers.arxiv_2108_01581.exists_superset_bigPieces_of_mem_bigPiecesIter_two`.

## Formalization Notes

* Uses `IsADRWith` with upper regularity at all positive scales $r > 0$ (see `Defs.lean`,
  `Counterexamples.lean`, and `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2108_01581

open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology

section Constants

/-- Geometric scale base `A = max 16 ((2 * C_E ^ 2) ^ k⁻¹ + 1)` for concentric shells. -/
noncomputable def unboundedScaleBase (k C_E : ℝ) : ℝ := max 16 ((2 * C_E ^ 2) ^ k⁻¹ + 1)

/-- Explicit equational unfolding of `unboundedScaleBase`. -/
lemma unboundedScaleBase_def (k C_E : ℝ) :
    unboundedScaleBase k C_E = max 16 ((2 * C_E ^ 2) ^ k⁻¹ + 1) := by rfl

/-- `16 ≤ unboundedScaleBase k C_E`. -/
lemma sixteen_le_unboundedScaleBase (k C_E : ℝ) : 16 ≤ unboundedScaleBase k C_E := by
  rw [unboundedScaleBase_def]; exact le_max_left _ _

/-- `1 < unboundedScaleBase k C_E`. -/
lemma one_lt_unboundedScaleBase (k C_E : ℝ) : 1 < unboundedScaleBase k C_E :=
  lt_of_lt_of_le (by norm_num) (sixteen_le_unboundedScaleBase k C_E)

/-- `0 < unboundedScaleBase k C_E`. -/
lemma unboundedScaleBase_pos (k C_E : ℝ) : 0 < unboundedScaleBase k C_E :=
  zero_lt_one.trans (one_lt_unboundedScaleBase k C_E)

/-- For `0 < k` and `0 < C_E`, `2 * C_E ^ 2 ≤ (unboundedScaleBase k C_E) ^ k`. -/
lemma two_mul_sq_le_unboundedScaleBase_rpow {k C_E : ℝ} (hk : 0 < k) (hCE : 0 < C_E) :
    2 * C_E ^ 2 ≤ (unboundedScaleBase k C_E) ^ k := by
  have hpos : 0 < 2 * C_E ^ 2 := by positivity
  have hle : (2 * C_E ^ 2) ^ k⁻¹ ≤ unboundedScaleBase k C_E := by
    rw [unboundedScaleBase_def]; linarith [le_max_right (16 : ℝ) ((2 * C_E ^ 2) ^ k⁻¹ + 1)]
  exact (Real.rpow_inv_rpow hpos.le hk.ne').symm.trans_le
    (Real.rpow_le_rpow (Real.rpow_nonneg hpos.le k⁻¹) hle hk.le)

/-- Regularity constant of each annular shell `Ft n` in the unbounded-diameter construction. -/
noncomputable def unboundedShellADRConst (k C_E θ₁ C₁ : ℝ) : ℝ :=
  extensionADRConst k
    (boundedCoronaADRConst k (extensionADRConst k C_E 100) (extensionBPConst k C_E θ₁ 100) C₁)
    (100 * unboundedScaleBase k C_E)

/-- Explicit equational unfolding of `unboundedShellADRConst`. -/
lemma unboundedShellADRConst_def (k C_E θ₁ C₁ : ℝ) :
    unboundedShellADRConst k C_E θ₁ C₁ =
      extensionADRConst k
        (boundedCoronaADRConst k (extensionADRConst k C_E 100)
          (extensionBPConst k C_E θ₁ 100) C₁)
        (100 * unboundedScaleBase k C_E) := by rfl

/-- `1 < unboundedShellADRConst k C_E θ₁ C₁` whenever `1 < C_E`, `0 < θ₁`, and `1 < C₁`. -/
lemma one_lt_unboundedShellADRConst {k C_E θ₁ C₁ : ℝ}
    (hCE : 1 < C_E) (hθ₁ : 0 < θ₁) (hC₁ : 1 < C₁) :
    1 < unboundedShellADRConst k C_E θ₁ C₁ := by
  rw [unboundedShellADRConst_def]
  exact one_lt_extensionADRConst (one_lt_boundedCoronaADRConst (one_lt_extensionADRConst hCE)
    (extensionBPConst_pos (zero_lt_one.trans hCE) hθ₁ (by norm_num)) hC₁)

/-- Big-Pieces constant of each annular shell `Ft n` in the unbounded-diameter construction. -/
noncomputable def unboundedShellBPConst (k C_E θ₁ C₁ θ₂ : ℝ) : ℝ :=
  extensionBPConst k
    (boundedCoronaADRConst k (extensionADRConst k C_E 100) (extensionBPConst k C_E θ₁ 100) C₁)
    (boundedCoronaBPConst k (extensionADRConst k C_E 100) (extensionBPConst k C_E θ₁ 100) C₁ θ₂)
    (100 * unboundedScaleBase k C_E)

/-- Explicit equational unfolding of `unboundedShellBPConst`. -/
lemma unboundedShellBPConst_def (k C_E θ₁ C₁ θ₂ : ℝ) :
    unboundedShellBPConst k C_E θ₁ C₁ θ₂ =
      extensionBPConst k
        (boundedCoronaADRConst k (extensionADRConst k C_E 100)
          (extensionBPConst k C_E θ₁ 100) C₁)
        (boundedCoronaBPConst k (extensionADRConst k C_E 100)
          (extensionBPConst k C_E θ₁ 100) C₁ θ₂)
        (100 * unboundedScaleBase k C_E) := by rfl

/-- `0 < unboundedShellBPConst k C_E θ₁ C₁ θ₂` for valid regularity and Big-Pieces parameters. -/
lemma unboundedShellBPConst_pos {k C_E θ₁ C₁ θ₂ : ℝ}
    (hCE : 1 < C_E) (hθ₁ : 0 < θ₁) (hC₁ : 1 < C₁) (hθ₂ : 0 < θ₂) :
    0 < unboundedShellBPConst k C_E θ₁ C₁ θ₂ := by
  rw [unboundedShellBPConst_def]
  have hCE' := one_lt_extensionADRConst (k := k) (A := 100) hCE
  have hθ₁' := extensionBPConst_pos (k := k) (zero_lt_one.trans hCE) hθ₁
    (by norm_num : (0 : ℝ) < 100)
  exact extensionBPConst_pos (zero_lt_one.trans (one_lt_boundedCoronaADRConst hCE' hθ₁' hC₁))
    (boundedCoronaBPConst_pos hCE' hθ₁' hC₁ hθ₂)
    (mul_pos (by norm_num) (unboundedScaleBase_pos k C_E))

/-- Explicit Ahlfors–David regularity constant for the unbounded-diameter superset `F`. -/
noncomputable def unboundedADRConst (k C_E θ₁ C₁ : ℝ) : ℝ :=
  max (max (3 * unboundedShellADRConst k C_E θ₁ C₁ * (2 : ℝ) ^ k)
      (2 * unboundedShellADRConst k C_E θ₁ C₁ * (4 : ℝ) ^ k *
        (unboundedScaleBase k C_E ^ 4) ^ k) + 1)
    (2 * C_E * unboundedShellADRConst k C_E θ₁ C₁ ^ 2 * (8 : ℝ) ^ k)

/-- Explicit equational unfolding of `unboundedADRConst`. -/
lemma unboundedADRConst_def (k C_E θ₁ C₁ : ℝ) :
    unboundedADRConst k C_E θ₁ C₁ =
      max (max (3 * unboundedShellADRConst k C_E θ₁ C₁ * (2 : ℝ) ^ k)
          (2 * unboundedShellADRConst k C_E θ₁ C₁ * (4 : ℝ) ^ k *
            (unboundedScaleBase k C_E ^ 4) ^ k) + 1)
        (2 * C_E * unboundedShellADRConst k C_E θ₁ C₁ ^ 2 * (8 : ℝ) ^ k) := by rfl

private lemma left_le_unboundedADRConst (k C_E θ₁ C₁ : ℝ) :
    3 * unboundedShellADRConst k C_E θ₁ C₁ * (2 : ℝ) ^ k + 1 ≤
      unboundedADRConst k C_E θ₁ C₁ := by
  rw [unboundedADRConst_def]
  exact (add_le_add_left (le_max_left _ _) 1).trans (le_max_left _ _)

private lemma right_le_unboundedADRConst (k C_E θ₁ C₁ : ℝ) :
    2 * unboundedShellADRConst k C_E θ₁ C₁ * (4 : ℝ) ^ k *
        (unboundedScaleBase k C_E ^ 4) ^ k + 1 ≤
      unboundedADRConst k C_E θ₁ C₁ := by
  rw [unboundedADRConst_def]
  exact (add_le_add_left (le_max_right _ _) 1).trans (le_max_left _ _)

/-- `1 < unboundedADRConst k C_E θ₁ C₁` whenever `1 < C_E`, `0 < θ₁`, and `1 < C₁`. -/
lemma one_lt_unboundedADRConst {k C_E θ₁ C₁ : ℝ}
    (hCE : 1 < C_E) (hθ₁ : 0 < θ₁) (hC₁ : 1 < C₁) :
    1 < unboundedADRConst k C_E θ₁ C₁ := by
  have hCFt := zero_lt_one.trans (one_lt_unboundedShellADRConst (k := k) hCE hθ₁ hC₁)
  have hpos : 0 < 3 * unboundedShellADRConst k C_E θ₁ C₁ * (2 : ℝ) ^ k :=
    mul_pos (mul_pos (by norm_num) hCFt) (Real.rpow_pos_of_pos (by norm_num) k)
  linarith [left_le_unboundedADRConst k C_E θ₁ C₁]

/-- Explicit Big-Pieces constant for the unbounded-diameter superset `F`. -/
noncomputable def unboundedBPConst (k C_E θ₁ C₁ θ₂ : ℝ) : ℝ :=
  unboundedShellBPConst k C_E θ₁ C₁ θ₂ /
    (2 * C_E * unboundedShellADRConst k C_E θ₁ C₁ ^ 2 *
      (2 * unboundedScaleBase k C_E ^ 3) ^ k * unboundedADRConst k C_E θ₁ C₁)

/-- Explicit equational unfolding of `unboundedBPConst`. -/
lemma unboundedBPConst_def (k C_E θ₁ C₁ θ₂ : ℝ) :
    unboundedBPConst k C_E θ₁ C₁ θ₂ =
      unboundedShellBPConst k C_E θ₁ C₁ θ₂ /
        (2 * C_E * unboundedShellADRConst k C_E θ₁ C₁ ^ 2 *
          (2 * unboundedScaleBase k C_E ^ 3) ^ k * unboundedADRConst k C_E θ₁ C₁) := by rfl

/-- `0 < unboundedBPConst k C_E θ₁ C₁ θ₂` for valid regularity and Big-Pieces parameters. -/
lemma unboundedBPConst_pos {k C_E θ₁ C₁ θ₂ : ℝ}
    (hCE : 1 < C_E) (hθ₁ : 0 < θ₁) (hC₁ : 1 < C₁) (hθ₂ : 0 < θ₂) :
    0 < unboundedBPConst k C_E θ₁ C₁ θ₂ := by
  rw [unboundedBPConst_def]
  have hCE0 : 0 < C_E := zero_lt_one.trans hCE
  have hCFt := zero_lt_one.trans (one_lt_unboundedShellADRConst (k := k) hCE hθ₁ hC₁)
  have hθFt := unboundedShellBPConst_pos (k := k) hCE hθ₁ hC₁ hθ₂
  have hCF := zero_lt_one.trans (one_lt_unboundedADRConst (k := k) hCE hθ₁ hC₁)
  have hA3 : 0 < (2 * unboundedScaleBase k C_E ^ 3) ^ k :=
    Real.rpow_pos_of_pos (mul_pos zero_lt_two (pow_pos (unboundedScaleBase_pos k C_E) 3)) k
  positivity

/-- Unified quantitative Ahlfors–David regularity constant covering bounded and unbounded sets. -/
noncomputable def supersetADRConst (k C_E θ₁ C₁ : ℝ) : ℝ :=
  max (boundedCoronaADRConst k C_E θ₁ C₁) (unboundedADRConst k C_E θ₁ C₁)

/-- Explicit equational unfolding of `supersetADRConst`. -/
lemma supersetADRConst_def (k C_E θ₁ C₁ : ℝ) :
    supersetADRConst k C_E θ₁ C₁ =
      max (boundedCoronaADRConst k C_E θ₁ C₁) (unboundedADRConst k C_E θ₁ C₁) := by rfl

/-- `1 < supersetADRConst k C_E θ₁ C₁` whenever `1 < C_E`, `0 < θ₁`, and `1 < C₁`. -/
lemma one_lt_supersetADRConst {k C_E θ₁ C₁ : ℝ}
    (hCE : 1 < C_E) (hθ₁ : 0 < θ₁) (hC₁ : 1 < C₁) :
    1 < supersetADRConst k C_E θ₁ C₁ := by
  rw [supersetADRConst_def]
  exact (one_lt_boundedCoronaADRConst hCE hθ₁ hC₁).trans_le (le_max_left _ _)

/-- Unified quantitative Big-Pieces constant covering bounded and unbounded sets. -/
noncomputable def supersetBPConst (k C_E θ₁ C₁ θ₂ : ℝ) : ℝ :=
  min (boundedCoronaBPConst k C_E θ₁ C₁ θ₂) (unboundedBPConst k C_E θ₁ C₁ θ₂)

/-- Explicit equational unfolding of `supersetBPConst`. -/
lemma supersetBPConst_def (k C_E θ₁ C₁ θ₂ : ℝ) :
    supersetBPConst k C_E θ₁ C₁ θ₂ =
      min (boundedCoronaBPConst k C_E θ₁ C₁ θ₂) (unboundedBPConst k C_E θ₁ C₁ θ₂) := by rfl

/-- `0 < supersetBPConst k C_E θ₁ C₁ θ₂` for valid regularity and Big-Pieces parameters. -/
lemma supersetBPConst_pos {k C_E θ₁ C₁ θ₂ : ℝ}
    (hCE : 1 < C_E) (hθ₁ : 0 < θ₁) (hC₁ : 1 < C₁) (hθ₂ : 0 < θ₂) :
    0 < supersetBPConst k C_E θ₁ C₁ θ₂ := by
  rw [supersetBPConst_def]
  exact lt_min (boundedCoronaBPConst_pos hCE hθ₁ hC₁ hθ₂)
    (unboundedBPConst_pos hCE hθ₁ hC₁ hθ₂)

end Constants

section UnboundedConstruction

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

private lemma nontrivial_of_hausdorffMeasure_pos {k : ℝ} {S : Set X}
    (hk : 0 < k) (hμ : 0 < μH[k] S) : S.Nontrivial := by
  by_contra hnot
  rcases (Set.not_nontrivial_iff.mp hnot).eq_empty_or_singleton with rfl | ⟨x, rfl⟩
  · simp at hμ
  · have := Measure.nullSingletonClass_hausdorff X hk; simp at hμ

private lemma inner_params_of_mem_bigPiecesWith_two
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ)) :
    1 < C₁ ∧ 0 < θ₂ := by
  rcases mem_bigPiecesWith_iff.mp hE with ⟨hE_adr, hE_bp⟩
  obtain ⟨x₀, hx₀⟩ := hE_adr.nonempty
  obtain ⟨H, hH, -⟩ := (hasBigPiecesWith_iff.mp hE_bp).2 x₀ hx₀ 1 one_pos
  exact ⟨(mem_bigPiecesWith_iff.mp hH).1.one_lt_C, (mem_bigPiecesWith_iff.mp hH).2.θ_pos⟩

private lemma geom_sum_le_two_mul_pow {q : ℝ} (hq : 2 ≤ q) :
    ∀ N : ℕ, ∑ i ∈ Finset.range (N + 1), q ^ i ≤ 2 * q ^ N
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_range_succ, pow_succ']
    linarith [geom_sum_le_two_mul_pow hq N,
      mul_le_mul_of_nonneg_right hq (pow_nonneg (by linarith) N)]

private lemma rpow_pow_comm {a k : ℝ} (ha : 0 ≤ a) (n : ℕ) : (a ^ k) ^ n = (a ^ n) ^ k := by
  rw [← Real.rpow_natCast (a ^ k) n, ← Real.rpow_mul ha, mul_comm,
    Real.rpow_mul ha, Real.rpow_natCast]

private lemma exists_pow_lt_and_le_pow_succ {A S : ℝ} (hA : 1 < A) (hS : 1 < S) :
    ∃ M : ℕ, A ^ M < S ∧ S ≤ A ^ (M + 1) := by
  classical
  have hpow := tendsto_pow_atTop_atTop_of_one_lt hA
  have hex : ∃ m : ℕ, S ≤ A ^ (m + 1) := by
    obtain ⟨m, hm⟩ := (hpow.eventually_ge_atTop S).exists
    exact ⟨m, hm.trans (pow_le_pow_right₀ hA.le (Nat.le_succ m))⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  cases hM : Nat.find hex with
  | zero => simpa using hS
  | succ m' => exact not_le.mp (Nat.find_min hex (by omega))

/-- Existence of the `n`-th annular Big-Pieces shell `Ft` around `x₀ ∈ E`. -/
private lemma exists_unbounded_shell
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (hk : 0 < k) (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ))
    (hunbd : ¬ Bornology.IsBounded E) {x₀ : X} (hx₀ : x₀ ∈ E) (n : ℕ) :
    ∃ Ft : Set X,
      Ft ∈ bigPiecesWith k (unboundedShellADRConst k C_E θ₁ C₁)
        (unboundedShellBPConst k C_E θ₁ C₁ θ₂) ℱ ∧
      Ft ⊆ Metric.ball x₀ (2 * (unboundedScaleBase k C_E) ^ n) ∧
      ENNReal.ofReal ((2 * C_E)⁻¹ * ((unboundedScaleBase k C_E) ^ n) ^ k) ≤ μH[k] Ft ∧
      (n = 0 → E ∩ Metric.ball x₀ 1 ⊆ Ft) ∧
      (∀ m : ℕ, n = m + 1 →
        ((E ∩ Metric.ball x₀ ((unboundedScaleBase k C_E) ^ (m + 1))) \
          Metric.ball x₀ ((unboundedScaleBase k C_E) ^ m / 2)) ⊆ Ft ∧
        Disjoint Ft (Metric.ball x₀ ((unboundedScaleBase k C_E) ^ m / 4))) := by
  rcases mem_bigPiecesWith_iff.mp hE with ⟨hE_adr, hE_bp⟩
  rcases inner_params_of_mem_bigPiecesWith_two hE with ⟨hC₁, hθ₂⟩
  have hCE : 1 < C_E := hE_adr.one_lt_C
  have hCE_pos : 0 < C_E := hE_adr.C_pos
  have hediam_top : Metric.ediam E = ⊤ := by
    by_contra hne; exact hunbd (Metric.isBounded_iff_ediam_ne_top.mpr hne)
  let A : ℝ := unboundedScaleBase k C_E
  have hA16 : 16 ≤ A := sixteen_le_unboundedScaleBase k C_E
  have hA_pos : 0 < A := unboundedScaleBase_pos k C_E
  have hAn_pos : 0 < A ^ n := pow_pos hA_pos n
  let Gn : Set X := E ∩ Metric.ball x₀ (A ^ n)
  have hGn_low : ENNReal.ofReal (C_E⁻¹ * (A ^ n) ^ k) < μH[k] Gn :=
    hE_adr.lt_hausdorffMeasure_inter_ball hx₀ hAn_pos (hediam_top ▸ ENNReal.ofReal_lt_top)
  have hGn_nt : Gn.Nontrivial := nontrivial_of_hausdorffMeasure_pos hk
    ((ENNReal.ofReal_pos.mpr (mul_pos (inv_pos.mpr hCE_pos)
      (Real.rpow_pos_of_pos hAn_pos k))).trans hGn_low)
  have hGn_bd : Bornology.IsBounded Gn := Metric.isBounded_ball.subset inter_subset_right
  have hGn_diam : Metric.diam Gn ≤ 2 * A ^ n :=
    (Metric.diam_mono inter_subset_right Metric.isBounded_ball).trans
      (Metric.diam_ball hAn_pos.le)
  obtain ⟨En, hGn_En, _, hEn_dist, hEn_adr, hEn_bp_fn⟩ :=
    exists_adr_extension hE_adr inter_subset_left hGn_nt hGn_bd (by norm_num : (1 : ℝ) ≤ 100)
  have hEn_mem := mem_bigPiecesWith_iff.mpr ⟨hEn_adr, hEn_bp_fn hE_bp⟩
  have hEn_ball : En ⊆ Metric.ball x₀ ((53 / 50) * A ^ n) := fun x hx ↦ by
    obtain ⟨g, hg, hxg⟩ := (Metric.infDist_lt_iff hGn_nt.nonempty).mp (hEn_dist x hx)
    exact Metric.mem_ball.mpr (by linarith [Metric.mem_ball.mp hg.2, dist_triangle x g x₀])
  have hEn_bd : Bornology.IsBounded En := Metric.isBounded_ball.subset hEn_ball
  have hEn_diam : Metric.diam En ≤ (53 / 25) * A ^ n :=
    (Metric.diam_mono hEn_ball Metric.isBounded_ball).trans
      ((Metric.diam_ball (by positivity)).trans_eq (by ring))
  obtain ⟨Fn, hEn_Fn, hFn_dist, hFn_mem⟩ :=
    exists_superset_bigPiecesWith_pos_of_isBounded hk hEn_mem hEn_bd
  rcases mem_bigPiecesWith_iff.mp hFn_mem with ⟨hFn_adr, hFn_bp⟩
  have hFn_ball : Fn ⊆ Metric.ball x₀ ((9 / 5) * A ^ n) := fun x hx ↦ by
    obtain ⟨e, he, hxe⟩ := (Metric.infDist_lt_iff hEn_adr.nonempty).mp
      (by linarith [hFn_dist x hx] : Metric.infDist x En < (37 / 50) * A ^ n)
    have hex₀ : dist e x₀ < (53 / 50) * A ^ n := Metric.mem_ball.mp (hEn_ball he)
    exact Metric.mem_ball.mpr (by linarith [dist_triangle x e x₀])
  cases n with
  | zero =>
    refine ⟨Fn, ?_, hFn_ball.trans (Metric.ball_subset_ball (by norm_num)), ?_,
      fun _ ↦ by simpa [Gn] using hGn_En.trans hEn_Fn, fun m hm ↦ by cases hm⟩
    · refine bigPiecesWith_mono ?_ (unboundedShellBPConst_pos hCE hE_bp.θ_pos hC₁ hθ₂)
        ?_ Subset.rfl hFn_mem
      · rw [unboundedShellADRConst_def]; exact lt_extensionADRConst.le
      · rw [unboundedShellBPConst_def, extensionBPConst_def]
        have h100A : 1 ≤ 100 * A := by linarith
        have hrat_pos := (extensionBallRatio_pos (A := 100 * A) (by positivity)).le
        have hrat_le : (extensionBallRatio (100 * A)) ^ k ≤ 1 :=
          Real.rpow_le_one hrat_pos (extensionBallRatio_lt_one h100A).le hk.le
        have h4k : (1 : ℝ) ≤ (4 : ℝ) ^ k := Real.one_le_rpow (by norm_num) hk.le
        have hden : 1 ≤ boundedCoronaADRConst k (extensionADRConst k C_E 100)
            (extensionBPConst k C_E θ₁ 100) C₁ ^ 2 * (4 : ℝ) ^ k :=
          by nlinarith [hFn_adr.one_lt_C.le]
        exact (div_le_self (mul_nonneg hFn_bp.θ_pos.le (Real.rpow_nonneg hrat_pos k)) hden).trans
          (mul_le_of_le_one_right hFn_bp.θ_pos.le hrat_le)
    · refine (ENNReal.ofReal_le_ofReal ?_).trans
        (hGn_low.le.trans (measure_mono (hGn_En.trans hEn_Fn)))
      simp only [pow_zero, Real.one_rpow, mul_one]; exact inv_anti₀ hCE_pos (by linarith)
  | succ m =>
    classical
    let Hn : Set X := Fn \ Metric.ball x₀ (A ^ m / 2)
    have hAm_pos : 0 < A ^ m := pow_pos hA_pos m
    have hGn_diff_sub : Gn \ Metric.ball x₀ (A ^ m / 2) ⊆ Hn :=
      Set.sdiff_subset_sdiff_left (hGn_En.trans hEn_Fn)
    have hHn_meas_ge : ENNReal.ofReal ((2 * C_E)⁻¹ * (A ^ (m + 1)) ^ k) ≤ μH[k] Hn := by
      let S₂ : Set X := E ∩ Metric.ball x₀ (A ^ m / 2)
      have hAk : 2 * C_E ^ 2 ≤ A ^ k := two_mul_sq_le_unboundedScaleBase_rpow hk hCE_pos
      have hS₂_bound : C_E * (A ^ m / 2) ^ k ≤ (2 * C_E)⁻¹ * (A ^ (m + 1)) ^ k := by
        have h1 : (A ^ m / 2) ^ k ≤ (A ^ m) ^ k :=
          Real.rpow_le_rpow (by positivity) (by linarith) hk.le
        have h2 : (A ^ (m + 1)) ^ k = (A ^ m) ^ k * A ^ k := by
          rw [pow_succ, Real.mul_rpow hAm_pos.le hA_pos.le]
        have h3 : C_E ≤ (2 * C_E)⁻¹ * A ^ k := by
          rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
        exact (mul_le_mul_of_nonneg_left h1 hCE_pos.le).trans
          ((mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hAm_pos.le k)).trans_eq
            (by rw [h2]; ring))
      have hS₂_lt : μH[k] S₂ < ENNReal.ofReal ((2 * C_E)⁻¹ * (A ^ (m + 1)) ^ k) :=
        (hE_adr.hausdorffMeasure_inter_ball_lt hx₀ (half_pos hAm_pos)).trans_le
          (ENNReal.ofReal_le_ofReal hS₂_bound)
      have hcov : Gn ⊆ Hn ∪ S₂ := fun x hx ↦
        if hxb : x ∈ Metric.ball x₀ (A ^ m / 2) then Or.inr ⟨hx.1, hxb⟩
        else Or.inl (hGn_diff_sub ⟨hx, hxb⟩)
      have hsum : ENNReal.ofReal (C_E⁻¹ * (A ^ (m + 1)) ^ k) ≤ μH[k] Hn + μH[k] S₂ :=
        hGn_low.le.trans ((measure_mono hcov).trans (measure_union_le Hn S₂))
      by_contra hlt; push Not at hlt
      have hadd := ENNReal.add_lt_add hlt hS₂_lt
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at hadd
      have heq : (2 * C_E)⁻¹ * (A ^ (m + 1)) ^ k + (2 * C_E)⁻¹ * (A ^ (m + 1)) ^ k =
          C_E⁻¹ * (A ^ (m + 1)) ^ k := by field_simp; ring
      exact lt_irrefl _ (hsum.trans_lt (heq ▸ hadd))
    have hHn_nt : Hn.Nontrivial := nontrivial_of_hausdorffMeasure_pos hk
      ((ENNReal.ofReal_pos.mpr (mul_pos (by positivity)
        (Real.rpow_pos_of_pos hAn_pos k))).trans_le hHn_meas_ge)
    have hHn_ball : Hn ⊆ Metric.ball x₀ ((9 / 5) * A ^ (m + 1)) := Set.sdiff_subset.trans hFn_ball
    have hHn_bd : Bornology.IsBounded Hn := Metric.isBounded_ball.subset hHn_ball
    have hHn_diam : Metric.diam Hn ≤ (18 / 5) * A ^ (m + 1) :=
      (Metric.diam_mono hHn_ball Metric.isBounded_ball).trans
        ((Metric.diam_ball (by positivity)).trans_eq (by ring))
    have h100A : (1 : ℝ) ≤ 100 * A := by linarith
    obtain ⟨Ft, hHn_Ft, _, hFt_dist, hFt_adr, hFt_bp_fn⟩ :=
      exists_adr_extension hFn_adr Set.sdiff_subset hHn_nt hHn_bd h100A
    have hFt_near : ∀ x ∈ Ft, ∃ y ∈ Hn, dist x y < (1 / 8) * A ^ m := fun x hx ↦ by
      refine (Metric.infDist_lt_iff hHn_nt.nonempty).mp ((hFt_dist x hx).trans_le ?_)
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hHn_diam, pow_succ A m]
    refine ⟨Ft, mem_bigPiecesWith_iff.mpr ⟨hFt_adr, hFt_bp_fn hFn_bp⟩, ?_,
      hHn_meas_ge.trans (measure_mono hHn_Ft), fun h0 ↦ absurd h0 (Nat.succ_ne_zero m), ?_⟩
    · intro x hx
      obtain ⟨y, hy, hxy⟩ := hFt_near x hx
      have hAm_le : A ^ m ≤ A ^ (m + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ m)
      exact Metric.mem_ball.mpr
        (by linarith [Metric.mem_ball.mp (hHn_ball hy), dist_triangle x y x₀])
    · intro m' hm'; cases Nat.succ.inj hm'
      refine ⟨hGn_diff_sub.trans hHn_Ft, Set.disjoint_left.mpr fun x hx hxb ↦ ?_⟩
      obtain ⟨y, hy, hxy⟩ := hFt_near x hx
      have hy_out : A ^ m / 2 ≤ dist y x₀ := not_lt.mp fun hlt ↦ hy.2 (Metric.mem_ball.mpr hlt)
      linarith [Metric.mem_ball.mp hxb, dist_triangle y x x₀, dist_comm y x]

/-- Unified lower bound on `μH[k] (Ft ∩ ball x R)` when `x ∈ Ft` and `R ≤ B * A ^ n`. -/
private lemma shell_inter_ball_lower
    {k C_E C_Ft A B R : ℝ} {Ft : Set X} {n : ℕ} {x : X}
    (hk : 0 < k) (hCE : 1 < C_E) (hB : 1 ≤ B)
    (hFt_adr : IsADRWith k C_Ft Ft) (hFt_bd : Bornology.IsBounded Ft)
    (hFt_meas : ENNReal.ofReal ((2 * C_E)⁻¹ * (A ^ n) ^ k) ≤ μH[k] Ft)
    (hx : x ∈ Ft) (hR : 0 < R) (hRB : R ≤ B * A ^ n) :
    ENNReal.ofReal ((2 * C_E * C_Ft ^ 2 * (2 * B) ^ k)⁻¹ * R ^ k) <
      μH[k] (Ft ∩ Metric.ball x R) := by
  have hCFt_pos : 0 < C_Ft := hFt_adr.C_pos
  have hD_pos : 0 < Metric.diam Ft := hFt_adr.diam_pos hFt_bd
  have hD_pow : (2 * C_E * C_Ft)⁻¹ * (A ^ n) ^ k ≤ Metric.diam Ft ^ k := by
    have hreal := (ENNReal.ofReal_le_ofReal_iff
      (mul_pos hCFt_pos (Real.rpow_pos_of_pos hD_pos k)).le).mp
      (hFt_meas.trans (hFt_adr.hausdorffMeasure_le_of_isBounded hFt_bd))
    rw [mul_inv_rev, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hreal (inv_nonneg.mpr hCFt_pos.le)).trans_eq
      (inv_mul_cancel_left₀ hCFt_pos.ne' _)
  let r' : ℝ := min R (Metric.diam Ft) / 2
  have hr'_pos : 0 < r' := half_pos (lt_min hR hD_pos)
  have hr'_le_R : r' ≤ R := (half_le_self (lt_min hR hD_pos).le).trans (min_le_left _ _)
  have hr'_lt_ediam : ENNReal.ofReal r' < Metric.ediam Ft := by
    rw [← ENNReal.ofReal_toReal (Metric.isBounded_iff_ediam_ne_top.mp hFt_bd)]
    exact (ENNReal.ofReal_lt_ofReal_iff hD_pos).mpr
      ((half_lt_self (lt_min hR hD_pos)).trans_le (min_le_right _ _))
  refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_)
    ((hFt_adr.lt_hausdorffMeasure_inter_ball hx hr'_pos hr'_lt_ediam).trans_le
      (measure_mono (inter_subset_inter_right Ft (Metric.ball_subset_ball hr'_le_R))))
  rcases le_total R (Metric.diam Ft) with hRD | hDR
  · rw [show r' = R / 2 by simp [r', min_eq_left hRD], Real.div_rpow hR.le zero_le_two]
    have h2B : (2 : ℝ) ^ k ≤ (2 * B) ^ k := Real.rpow_le_rpow zero_le_two (by linarith) hk.le
    have h1 : 1 ≤ 2 * C_E * C_Ft := by nlinarith [hFt_adr.one_lt_C]
    have hden_le : C_Ft * (2 : ℝ) ^ k ≤ 2 * C_E * C_Ft ^ 2 * (2 * B) ^ k :=
      (mul_le_mul_of_nonneg_left h2B hCFt_pos.le).trans
        ((le_mul_of_one_le_left (by positivity) h1).trans_eq (by ring))
    have hinv := inv_anti₀ (mul_pos hCFt_pos (Real.rpow_pos_of_pos zero_lt_two k)) hden_le
    exact (mul_le_mul_of_nonneg_right hinv (Real.rpow_nonneg hR.le k)).trans_eq (by field_simp)
  · rw [show r' = Metric.diam Ft / 2 by simp [r', min_eq_right hDR],
      Real.div_rpow hD_pos.le zero_le_two]
    have hRB' : (R / B) ^ k ≤ (A ^ n) ^ k :=
      Real.rpow_le_rpow (by positivity) ((div_le_iff₀ (by positivity)).mpr (by linarith)) hk.le
    have hRk := (mul_le_mul_of_nonneg_left hRB'
      (inv_nonneg.mpr (mul_nonneg (by linarith) hCFt_pos.le))).trans hD_pow
    calc (2 * C_E * C_Ft ^ 2 * (2 * B) ^ k)⁻¹ * R ^ k
      _ = C_Ft⁻¹ * ((2 * C_E * C_Ft)⁻¹ * (R / B) ^ k / (2 : ℝ) ^ k) := by
        rw [Real.div_rpow hR.le (by positivity), Real.mul_rpow zero_le_two (by positivity)]
        field_simp
      _ ≤ C_Ft⁻¹ * (Metric.diam Ft ^ k / (2 : ℝ) ^ k) := by gcongr

section ShellHelpers

variable {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X} {Ft : ℕ → Set X} {x₀ : X}

omit [MeasurableSpace X] [BorelSpace X] in
private lemma four_mul_pow_le_dist_of_mem_shell
    (hFt_out : ∀ m y, y ∈ Ft (m + 1) → (unboundedScaleBase k C_E) ^ m / 4 ≤ dist y x₀)
    {p j : ℕ} (hpj : p + 1 ≤ j) {y : X} (hy : y ∈ Ft (j + 1)) :
    4 * (unboundedScaleBase k C_E) ^ p ≤ dist y x₀ := by
  let A := unboundedScaleBase k C_E
  have h1 : A * A ^ p ≤ A ^ j :=
    pow_succ' A p ▸ pow_le_pow_right₀ (one_lt_unboundedScaleBase k C_E).le hpj
  nlinarith [sixteen_le_unboundedScaleBase k C_E, pow_pos (unboundedScaleBase_pos k C_E) p,
    hFt_out j y hy]

/-- Upper Ahlfors–David regularity for the shell union `⋃ n, Ft n`. -/
private lemma unboundedSuperset_upper_adr
    (hk : 0 < k) (hCE : 1 < C_E) (hθ₁ : 0 < θ₁) (hC₁ : 1 < C₁)
    (hFt_adr : ∀ n, IsADRWith k (unboundedShellADRConst k C_E θ₁ C₁) (Ft n))
    (hFt_ball : ∀ n, Ft n ⊆ Metric.ball x₀ (2 * (unboundedScaleBase k C_E) ^ n))
    (hFt_out : ∀ m y, y ∈ Ft (m + 1) → (unboundedScaleBase k C_E) ^ m / 4 ≤ dist y x₀)
    {x : X} (hxF : x ∈ ⋃ n, Ft n) {R : ℝ} (hR : 0 < R) :
    μH[k] ((⋃ n, Ft n) ∩ Metric.ball x R) <
      ENNReal.ofReal (unboundedADRConst k C_E θ₁ C₁ * R ^ k) := by
  let A : ℝ := unboundedScaleBase k C_E
  let C_Ft : ℝ := unboundedShellADRConst k C_E θ₁ C₁
  have hA16 : 16 ≤ A := sixteen_le_unboundedScaleBase k C_E
  have hA1 : 1 < A := one_lt_unboundedScaleBase k C_E
  have hA_pos : 0 < A := unboundedScaleBase_pos k C_E
  have hCFt_pos : 0 < C_Ft := zero_lt_one.trans (one_lt_unboundedShellADRConst hCE hθ₁ hC₁)
  have hCF_pos : 0 < unboundedADRConst k C_E θ₁ C₁ :=
    zero_lt_one.trans (one_lt_unboundedADRConst hCE hθ₁ hC₁)
  have hRk_pos : 0 < R ^ k := Real.rpow_pos_of_pos hR k
  rcases mem_iUnion.mp hxF with ⟨n, hxn⟩
  have hxx₀ : dist x x₀ < 2 * A ^ n := Metric.mem_ball.mp (hFt_ball n hxn)
  by_cases hcase : R * A ^ 2 ≤ A ^ n
  · have hsub_Icc : (⋃ m, Ft m) ∩ Metric.ball x R ⊆
        ⋃ m ∈ Finset.Icc (n - 1) (n + 1), (Ft m ∩ Metric.ball x R) := by
      rintro y ⟨hyF, hyB⟩
      rcases mem_iUnion.mp hyF with ⟨m, hym⟩
      have hyx : dist y x < R := Metric.mem_ball.mp hyB
      refine mem_iUnion₂.mpr ⟨m, Finset.mem_Icc.mpr ?_, hym, hyB⟩
      by_contra hnot
      rcases not_and_or.mp hnot with hlow | hhigh
      · push Not at hlow
        obtain ⟨j, hj⟩ : ∃ j, n = j + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
        have hAm_ge := four_mul_pow_le_dist_of_mem_shell hFt_out (p := n - 2) (by omega)
          (hj ▸ hxn)
        have hyx₀ : dist y x₀ < 2 * A ^ m := Metric.mem_ball.mp (hFt_ball m hym)
        have hAn2 : A ^ m ≤ A ^ (n - 2) := pow_le_pow_right₀ hA1.le (by omega)
        have hn_eq : A ^ n = A ^ (n - 2) * A ^ 2 := by rw [← pow_add]; congr 1; omega
        have hR_le : R ≤ A ^ (n - 2) :=
          le_of_mul_le_mul_right (hn_eq ▸ hcase) (pow_pos hA_pos 2)
        linarith [dist_triangle x y x₀, dist_comm x y]
      · push Not at hhigh
        obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
        have hyx₀ := four_mul_pow_le_dist_of_mem_shell hFt_out (p := n) (by omega) hym
        have hAn_pos : 0 < A ^ n := pow_pos hA_pos n
        have hcase' := hcase.trans (le_mul_of_one_le_right hAn_pos.le
          (one_le_pow₀ (n := 2) hA1.le))
        have hR_le : R ≤ A ^ n := le_of_mul_le_mul_right hcase' (pow_pos hA_pos 2)
        linarith [dist_triangle y x x₀]
    have hterm_le : ∀ m ∈ Finset.Icc (n - 1) (n + 1),
        μH[k] (Ft m ∩ Metric.ball x R) ≤ ENNReal.ofReal (C_Ft * (2 : ℝ) ^ k * R ^ k) := by
      intro m _
      by_cases hne : (Ft m ∩ Metric.ball x R).Nonempty
      · obtain ⟨z, hzF, hzB⟩ := hne
        have hzx : dist z x < R := Metric.mem_ball.mp hzB
        have hsub2 : Ft m ∩ Metric.ball x R ⊆ Ft m ∩ Metric.ball z (2 * R) := by
          rintro w ⟨hwF, hwB⟩
          have hwx : dist w x < R := Metric.mem_ball.mp hwB
          exact ⟨hwF, Metric.mem_ball.mpr (by linarith [dist_triangle w x z, dist_comm x z])⟩
        exact (measure_mono hsub2).trans (((hFt_adr m).hausdorffMeasure_inter_ball_lt hzF
          (by positivity)).le.trans_eq (by rw [Real.mul_rpow zero_le_two hR.le, mul_assoc]))
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]; exact bot_le
    have hcard : (Finset.Icc (n - 1) (n + 1)).card ≤ 3 := by rw [Nat.card_Icc]; omega
    have hsum_le : μH[k] ((⋃ m, Ft m) ∩ Metric.ball x R) ≤
        ENNReal.ofReal (3 * C_Ft * (2 : ℝ) ^ k * R ^ k) := by
      calc μH[k] ((⋃ m, Ft m) ∩ Metric.ball x R)
        _ ≤ ∑ m ∈ Finset.Icc (n - 1) (n + 1), μH[k] (Ft m ∩ Metric.ball x R) :=
          (measure_mono hsub_Icc).trans (measure_biUnion_finset_le _ _)
        _ ≤ ∑ _m ∈ Finset.Icc (n - 1) (n + 1),
              ENNReal.ofReal (C_Ft * (2 : ℝ) ^ k * R ^ k) := Finset.sum_le_sum hterm_le
        _ ≤ 3 * ENNReal.ofReal (C_Ft * (2 : ℝ) ^ k * R ^ k) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) bot_le
        _ = ENNReal.ofReal (3 * C_Ft * (2 : ℝ) ^ k * R ^ k) := by
          rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num)]
          ring_nf
    exact hsum_le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (mul_pos hCF_pos hRk_pos)).mpr
      (by nlinarith [left_le_unboundedADRConst k C_E θ₁ C₁]))
  · push Not at hcase
    obtain ⟨M, hM_low, hM_up⟩ :=
      exists_pow_lt_and_le_pow_succ hA1 ((one_le_pow₀ (n := n) hA1.le).trans_lt hcase)
    have hnM : n ≤ M :=
      Nat.lt_succ_iff.mp ((pow_lt_pow_iff_right₀ hA1).mp (hcase.trans_le hM_up))
    have hsub_range : (⋃ i, Ft i) ∩ Metric.ball x R ⊆ ⋃ i ∈ Finset.range (M + 3), Ft i := by
      rintro y ⟨hyF, hyB⟩
      rcases mem_iUnion.mp hyF with ⟨i, hyi⟩
      refine mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr ?_, hyi⟩
      by_contra hge; push Not at hge
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      have hyx₀ := four_mul_pow_le_dist_of_mem_shell hFt_out (p := M + 1) (by omega) hyi
      have hAnM : A ^ n ≤ A ^ M := pow_le_pow_right₀ hA1.le hnM
      have h2AM : 2 * A ^ M < A ^ (M + 1) := by rw [pow_succ']; nlinarith [pow_pos hA_pos M]
      have hR_le : R ≤ A ^ (M + 1) :=
        (le_mul_of_one_le_right hR.le (one_le_pow₀ hA1.le)).trans hM_up
      linarith [Metric.mem_ball.mp hyB, dist_triangle y x x₀]
    have hFti_le : ∀ i, μH[k] (Ft i) ≤ ENNReal.ofReal (C_Ft * (4 : ℝ) ^ k * (A ^ k) ^ i) := by
      intro i
      have hAi_pos : 0 < A ^ i := pow_pos hA_pos i
      have hbd_i : Bornology.IsBounded (Ft i) := Metric.isBounded_ball.subset (hFt_ball i)
      have hdiam_i : Metric.diam (Ft i) ≤ 4 * A ^ i :=
        (Metric.diam_mono (hFt_ball i) Metric.isBounded_ball).trans
          ((Metric.diam_ball (by positivity)).trans_eq (by ring))
      exact ((hFt_adr i).hausdorffMeasure_le_of_isBounded hbd_i).trans
        ((ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow Metric.diam_nonneg hdiam_i hk.le) hCFt_pos.le)).trans_eq
          (by rw [Real.mul_rpow (by norm_num) hAi_pos.le, rpow_pow_comm hA_pos.le i, mul_assoc]))
    have hAk_ge_two : 2 ≤ A ^ k :=
      (by nlinarith : 2 ≤ 2 * C_E ^ 2).trans
        (two_mul_sq_le_unboundedScaleBase_rpow hk (zero_lt_one.trans hCE))
    have hgeom := geom_sum_le_two_mul_pow hAk_ge_two (M + 2)
    have hAkM2 : (A ^ k) ^ (M + 2) ≤ (A ^ 4) ^ k * R ^ k := by
      have h2 : A ^ (M + 2) ≤ A ^ 4 * R := by
        have hM2 : A ^ (M + 2) = A ^ M * A ^ 2 := by rw [← pow_add]
        nlinarith [pow_pos hA_pos 2, show A ^ 4 = A ^ 2 * A ^ 2 by ring]
      rw [rpow_pow_comm hA_pos.le (M + 2), ← Real.mul_rpow (pow_nonneg hA_pos.le 4) hR.le]
      exact Real.rpow_le_rpow (pow_nonneg hA_pos.le (M + 2)) h2 hk.le
    have hsum_real : ∑ i ∈ Finset.range (M + 3), C_Ft * (4 : ℝ) ^ k * (A ^ k) ^ i ≤
        2 * C_Ft * (4 : ℝ) ^ k * (A ^ 4) ^ k * R ^ k := by
      rw [← Finset.mul_sum]
      have hc_pos := mul_nonneg hCFt_pos.le (Real.rpow_nonneg (x := (4 : ℝ)) (by norm_num) k)
      exact (mul_le_mul_of_nonneg_left hgeom hc_pos).trans
        ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAkM2 zero_le_two) hc_pos).trans_eq
          (by ring))
    have hsum_enn : μH[k] ((⋃ i, Ft i) ∩ Metric.ball x R) ≤
        ENNReal.ofReal (2 * C_Ft * (4 : ℝ) ^ k * (A ^ 4) ^ k * R ^ k) :=
      ((measure_mono hsub_range).trans (measure_biUnion_finset_le _ _)).trans
        ((Finset.sum_le_sum fun i _ ↦ hFti_le i).trans
          ((ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg
            (mul_nonneg hCFt_pos.le (Real.rpow_nonneg (by norm_num) k))
            (pow_nonneg (Real.rpow_nonneg hA_pos.le k) i)).symm.trans_le
            (ENNReal.ofReal_le_ofReal hsum_real)))
    exact hsum_enn.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (mul_pos hCF_pos hRk_pos)).mpr
      (by nlinarith [right_le_unboundedADRConst k C_E θ₁ C₁]))

/-- Lower Ahlfors–David regularity for the shell union `⋃ n, Ft n`. -/
private lemma unboundedSuperset_lower_adr
    (hk : 0 < k) (hE_adr : IsADRWith k C_E E) (hunbd : ¬ Bornology.IsBounded E)
    (hθ₁ : 0 < θ₁) (hC₁ : 1 < C₁) (hx₀ : x₀ ∈ E) (hEF : E ⊆ ⋃ n, Ft n)
    (hFt_adr : ∀ n, IsADRWith k (unboundedShellADRConst k C_E θ₁ C₁) (Ft n))
    (hFt_ball : ∀ n, Ft n ⊆ Metric.ball x₀ (2 * (unboundedScaleBase k C_E) ^ n))
    (hFt_meas : ∀ n, ENNReal.ofReal ((2 * C_E)⁻¹ * ((unboundedScaleBase k C_E) ^ n) ^ k) ≤
      μH[k] (Ft n))
    {x : X} (hxF : x ∈ ⋃ n, Ft n) {R : ℝ} (hR : 0 < R) :
    ENNReal.ofReal ((unboundedADRConst k C_E θ₁ C₁)⁻¹ * R ^ k) <
      μH[k] ((⋃ n, Ft n) ∩ Metric.ball x R) := by
  let A : ℝ := unboundedScaleBase k C_E
  let C_Ft : ℝ := unboundedShellADRConst k C_E θ₁ C₁
  have hCE : 1 < C_E := hE_adr.one_lt_C
  have hCE_pos : 0 < C_E := hE_adr.C_pos
  have hCFt : 1 < C_Ft := one_lt_unboundedShellADRConst hCE hθ₁ hC₁
  rcases mem_iUnion.mp hxF with ⟨n, hxn⟩
  have hCF_ge : 2 * C_E * C_Ft ^ 2 * (8 : ℝ) ^ k ≤ unboundedADRConst k C_E θ₁ C₁ := by
    rw [unboundedADRConst_def]; exact le_max_right _ _
  have hinv_le := inv_anti₀ (mul_pos (mul_pos (by positivity) (by positivity))
    (Real.rpow_pos_of_pos (by norm_num) k)) hCF_ge
  refine (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hinv_le (Real.rpow_nonneg hR.le k))).trans_lt ?_
  by_cases hcase : 4 * A ^ n ≤ R
  · have hxx₀ : dist x x₀ < 2 * A ^ n := Metric.mem_ball.mp (hFt_ball n hxn)
    have hsub : E ∩ Metric.ball x₀ (R / 2) ⊆ (⋃ m, Ft m) ∩ Metric.ball x R := by
      rintro y ⟨hyE, hyB⟩
      have hyx₀ : dist y x₀ < R / 2 := Metric.mem_ball.mp hyB
      exact ⟨hEF hyE, Metric.mem_ball.mpr (by linarith [dist_triangle y x₀ x, dist_comm x₀ x])⟩
    have hediam_top : Metric.ediam E = ⊤ := by
      by_contra hne; exact hunbd (Metric.isBounded_iff_ediam_ne_top.mpr hne)
    have hE_low := hE_adr.lt_hausdorffMeasure_inter_ball hx₀ (half_pos hR)
      (hediam_top ▸ ENNReal.ofReal_lt_top)
    have hle_coeff : (2 * C_E * C_Ft ^ 2 * (8 : ℝ) ^ k)⁻¹ * R ^ k ≤ C_E⁻¹ * (R / 2) ^ k := by
      rw [Real.div_rpow hR.le zero_le_two]
      have h28 : (2 : ℝ) ^ k ≤ (8 : ℝ) ^ k := Real.rpow_le_rpow zero_le_two (by norm_num) hk.le
      have h1 : 1 ≤ 2 * C_Ft ^ 2 := by nlinarith
      have hden : C_E * (2 : ℝ) ^ k ≤ 2 * C_E * C_Ft ^ 2 * (8 : ℝ) ^ k :=
        (mul_le_mul_of_nonneg_left h28 hCE_pos.le).trans
          ((le_mul_of_one_le_left (by positivity) h1).trans_eq (by ring))
      have hinv2 := inv_anti₀ (mul_pos hCE_pos (Real.rpow_pos_of_pos zero_lt_two k)) hden
      exact (mul_le_mul_of_nonneg_right hinv2 (Real.rpow_nonneg hR.le k)).trans_eq (by field_simp)
    exact (ENNReal.ofReal_le_ofReal hle_coeff).trans_lt (hE_low.trans_le (measure_mono hsub))
  · push Not at hcase
    have hlow_n := shell_inter_ball_lower (A := A) (B := 4) hk hCE (by norm_num)
      (hFt_adr n) (Metric.isBounded_ball.subset (hFt_ball n)) (hFt_meas n) hxn hR hcase.le
    have h8 : (2 * (4 : ℝ)) ^ k = (8 : ℝ) ^ k := by norm_num
    exact (h8 ▸ hlow_n).trans_le (measure_mono (inter_subset_inter_left _ (subset_iUnion Ft n)))

/-- Big-Pieces property for the shell union `⋃ n, Ft n`. -/
private lemma unboundedSuperset_hasBigPieces
    (hk : 0 < k) (hCE : 1 < C_E) (hθ₁ : 0 < θ₁) (hC₁ : 1 < C₁) (hθ₂ : 0 < θ₂)
    (hFt_adr : ∀ n, IsADRWith k (unboundedShellADRConst k C_E θ₁ C₁) (Ft n))
    (hFt_bp : ∀ n, HasBigPiecesWith k (unboundedShellBPConst k C_E θ₁ C₁ θ₂) ℱ (Ft n))
    (hFt_ball : ∀ n, Ft n ⊆ Metric.ball x₀ (2 * (unboundedScaleBase k C_E) ^ n))
    (hFt_meas : ∀ n, ENNReal.ofReal ((2 * C_E)⁻¹ * ((unboundedScaleBase k C_E) ^ n) ^ k) ≤
      μH[k] (Ft n))
    (hF_upper : ∀ x ∈ ⋃ n, Ft n, ∀ R : ℝ, 0 < R →
      μH[k] ((⋃ n, Ft n) ∩ Metric.ball x R) <
        ENNReal.ofReal (unboundedADRConst k C_E θ₁ C₁ * R ^ k)) :
    HasBigPiecesWith k (unboundedBPConst k C_E θ₁ C₁ θ₂) ℱ (⋃ n, Ft n) := by
  let A : ℝ := unboundedScaleBase k C_E
  let C_Ft : ℝ := unboundedShellADRConst k C_E θ₁ C₁
  let θ_Ft : ℝ := unboundedShellBPConst k C_E θ₁ C₁ θ₂
  let C_F : ℝ := unboundedADRConst k C_E θ₁ C₁
  let θ_F : ℝ := unboundedBPConst k C_E θ₁ C₁ θ₂
  have hCE_pos : 0 < C_E := zero_lt_one.trans hCE
  have hA16 : 16 ≤ A := sixteen_le_unboundedScaleBase k C_E
  have hA1 : 1 < A := one_lt_unboundedScaleBase k C_E
  have hA_pos : 0 < A := unboundedScaleBase_pos k C_E
  have hCFt : 1 < C_Ft := one_lt_unboundedShellADRConst hCE hθ₁ hC₁
  have hθFt_pos : 0 < θ_Ft := unboundedShellBPConst_pos hCE hθ₁ hC₁ hθ₂
  have hCF : 1 < C_F := one_lt_unboundedADRConst hCE hθ₁ hC₁
  have hθF_pos : 0 < θ_F := unboundedBPConst_pos hCE hθ₁ hC₁ hθ₂
  refine ⟨hθF_pos, fun x hxF R hR ↦ ?_⟩
  rcases mem_iUnion.mp hxF with ⟨n, hxn⟩
  let c_bp : ℝ := θ_Ft / (2 * C_E * C_Ft ^ 2 * (2 * A ^ 3) ^ k)
  have hG_exists : ∃ G ∈ ℱ,
      ENNReal.ofReal (c_bp * R ^ k) ≤ μH[k] (Metric.ball x R ∩ (⋃ i, Ft i) ∩ G) := by
    by_cases hcase : R ≤ A ^ (n + 3)
    · obtain ⟨G, hGℱ, hG_meas⟩ := (hFt_bp n).2 x hxn R hR
      have hRB : R ≤ A ^ 3 * A ^ n := by linarith [show A ^ (n + 3) = A ^ 3 * A ^ n by ring]
      have hlow_n := shell_inter_ball_lower (A := A) (B := A ^ 3) hk hCE (one_le_pow₀ hA1.le)
        (hFt_adr n) (Metric.isBounded_ball.subset (hFt_ball n)) (hFt_meas n) hxn hR hRB
      rw [inter_comm] at hlow_n
      refine ⟨G, hGℱ, ?_⟩
      have hsub_G := inter_subset_inter_left G
        (inter_subset_inter_right (Metric.ball x R) (subset_iUnion Ft n))
      calc ENNReal.ofReal (c_bp * R ^ k)
        _ = ENNReal.ofReal θ_Ft *
              ENNReal.ofReal ((2 * C_E * C_Ft ^ 2 * (2 * A ^ 3) ^ k)⁻¹ * R ^ k) := by
          rw [← ENNReal.ofReal_mul hθFt_pos.le]; congr 1; dsimp only [c_bp]; ring
        _ ≤ ENNReal.ofReal θ_Ft * μH[k] (Metric.ball x R ∩ Ft n) :=
          mul_le_mul_of_nonneg_left hlow_n.le bot_le
        _ ≤ μH[k] (Metric.ball x R ∩ Ft n ∩ G) := hG_meas
        _ ≤ μH[k] (Metric.ball x R ∩ (⋃ i, Ft i) ∩ G) := measure_mono hsub_G
    · push Not at hcase
      obtain ⟨J, hJ_low, hJ_up⟩ :=
        exists_pow_lt_and_le_pow_succ hA1 ((one_le_pow₀ (n := n + 3) hA1.le).trans_lt hcase)
      have hnJ : n + 3 ≤ J :=
        Nat.lt_succ_iff.mp ((pow_lt_pow_iff_right₀ hA1).mp (hcase.trans_le hJ_up))
      let m : ℕ := J - 2
      have hJm : J = m + 2 := by omega
      have hAn_Am : 16 * A ^ n ≤ A ^ m := by
        have h1 : A * A ^ n ≤ A ^ m := pow_succ' A n ▸ pow_le_pow_right₀ hA1.le (by omega)
        nlinarith [pow_pos hA_pos n]
      have hxx₀ : dist x x₀ < 2 * A ^ n := Metric.mem_ball.mp (hFt_ball n hxn)
      have hAm_pos : 0 < A ^ m := pow_pos hA_pos m
      have hFtm_sub_ball : Ft m ⊆ Metric.ball x R := fun y hym ↦ by
        have hyx₀ : dist y x₀ < 2 * A ^ m := Metric.mem_ball.mp (hFt_ball m hym)
        have h2 : A * A ^ m ≤ A ^ J := pow_succ' A m ▸ pow_le_pow_right₀ hA1.le (by omega)
        have h4Am : 4 * A ^ m < A ^ J := by nlinarith
        exact Metric.mem_ball.mpr (by linarith [dist_triangle y x₀ x, dist_comm x₀ x])
      obtain ⟨z, hzm⟩ := (hFt_adr m).nonempty
      have hFtm_z : Ft m ⊆ Metric.ball z (4 * A ^ m) := fun y hym ↦ by
        have hyx₀ : dist y x₀ < 2 * A ^ m := Metric.mem_ball.mp (hFt_ball m hym)
        have hzx₀ : dist z x₀ < 2 * A ^ m := Metric.mem_ball.mp (hFt_ball m hzm)
        exact Metric.mem_ball.mpr (by linarith [dist_triangle y x₀ z, dist_comm x₀ z])
      obtain ⟨G, hGℱ, hG_meas⟩ := (hFt_bp m).2 z hzm (4 * A ^ m) (by positivity)
      rw [inter_eq_right.mpr hFtm_z] at hG_meas
      have hRA3 : R / A ^ 3 ≤ A ^ m := by
        rw [div_le_iff₀ (pow_pos hA_pos 3)]
        linarith [show A ^ (J + 1) = A ^ m * A ^ 3 by rw [hJm]; ring]
      have hRk_le : c_bp * R ^ k ≤ θ_Ft * ((2 * C_E)⁻¹ * (A ^ m) ^ k) := by
        have h1 : (R / A ^ 3) ^ k ≤ (A ^ m) ^ k :=
          Real.rpow_le_rpow (by positivity) hRA3 hk.le
        have h2 : (A ^ 3) ^ k ≤ (2 * A ^ 3) ^ k :=
          Real.rpow_le_rpow (pow_nonneg hA_pos.le 3) (by linarith [pow_pos hA_pos 3]) hk.le
        have hCFt2 : 1 ≤ C_Ft ^ 2 := by nlinarith
        have hden : 2 * C_E * (A ^ 3) ^ k ≤ 2 * C_E * C_Ft ^ 2 * (2 * A ^ 3) ^ k :=
          (mul_le_mul_of_nonneg_left h2 (by positivity)).trans
            ((le_mul_of_one_le_left (by positivity) hCFt2).trans_eq (by ring))
        have hinv := inv_anti₀
          (mul_pos (by positivity) (Real.rpow_pos_of_pos (pow_pos hA_pos 3) k)) hden
        calc c_bp * R ^ k
          _ = θ_Ft * ((2 * C_E * C_Ft ^ 2 * (2 * A ^ 3) ^ k)⁻¹ * R ^ k) := by
            dsimp only [c_bp]; ring
          _ ≤ θ_Ft * ((2 * C_E * (A ^ 3) ^ k)⁻¹ * R ^ k) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hinv (Real.rpow_nonneg hR.le k)) hθFt_pos.le
          _ = θ_Ft * ((2 * C_E)⁻¹ * (R / A ^ 3) ^ k) := by
            rw [Real.div_rpow hR.le (pow_nonneg hA_pos.le 3)]; field_simp
          _ ≤ θ_Ft * ((2 * C_E)⁻¹ * (A ^ m) ^ k) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (by positivity))) hθFt_pos.le
      refine ⟨G, hGℱ, ?_⟩
      have hsub_G := inter_subset_inter_left G (subset_inter hFtm_sub_ball (subset_iUnion Ft m))
      calc ENNReal.ofReal (c_bp * R ^ k)
        _ ≤ ENNReal.ofReal (θ_Ft * ((2 * C_E)⁻¹ * (A ^ m) ^ k)) := ENNReal.ofReal_le_ofReal hRk_le
        _ = ENNReal.ofReal θ_Ft * ENNReal.ofReal ((2 * C_E)⁻¹ * (A ^ m) ^ k) :=
          ENNReal.ofReal_mul hθFt_pos.le
        _ ≤ ENNReal.ofReal θ_Ft * μH[k] (Ft m) := mul_le_mul_of_nonneg_left (hFt_meas m) bot_le
        _ ≤ μH[k] (Ft m ∩ G) := hG_meas
        _ ≤ μH[k] (Metric.ball x R ∩ (⋃ i, Ft i) ∩ G) := measure_mono hsub_G
  obtain ⟨G, hGℱ, hG_meas⟩ := hG_exists
  refine ⟨G, hGℱ, ?_⟩
  have hup_R : μH[k] (Metric.ball x R ∩ (⋃ i, Ft i)) ≤ ENNReal.ofReal (C_F * R ^ k) := by
    rw [inter_comm]; exact (hF_upper x hxF R hR).le
  have hθ_prod : θ_F * (C_F * R ^ k) = c_bp * R ^ k := by
    dsimp only [θ_F, c_bp, C_F, C_Ft, θ_Ft, A]; rw [unboundedBPConst_def]
    have hCF_ne : unboundedADRConst k C_E θ₁ C₁ ≠ 0 := (zero_lt_one.trans hCF).ne'
    field_simp
  calc ENNReal.ofReal θ_F * μH[k] (Metric.ball x R ∩ (⋃ i, Ft i))
    _ ≤ ENNReal.ofReal θ_F * ENNReal.ofReal (C_F * R ^ k) :=
      mul_le_mul_of_nonneg_left hup_R bot_le
    _ = ENNReal.ofReal (c_bp * R ^ k) := by rw [← ENNReal.ofReal_mul hθF_pos.le, hθ_prod]
    _ ≤ μH[k] (Metric.ball x R ∩ (⋃ i, Ft i) ∩ G) := hG_meas

end ShellHelpers

/-- **Unbounded Big-Pieces superset theorem**: every unbounded set `E` belonging to
`bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ)` admits an unbounded closed superset `F ⊇ E` in
`bigPiecesWith k (unboundedADRConst k C_E θ₁ C₁) (unboundedBPConst k C_E θ₁ C₁ θ₂) ℱ`. -/
theorem exists_superset_bigPiecesWith_of_unbounded
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ))
    (hunbd : ¬ Bornology.IsBounded E) :
    ∃ F : Set X, E ⊆ F ∧ ¬ Bornology.IsBounded F ∧
      F ∈ bigPiecesWith k (unboundedADRConst k C_E θ₁ C₁)
        (unboundedBPConst k C_E θ₁ C₁ θ₂) ℱ := by
  classical
  rcases mem_bigPiecesWith_iff.mp hE with ⟨hE_adr, hE_bp⟩
  have hk_ne_zero : k ≠ 0 := fun hk0 ↦
    hunbd (finite_and_ncard_lt_of_isADRWith_zero (hk0 ▸ hE_adr)).1.isBounded
  have hk : 0 < k := lt_of_le_of_ne hE_adr.nonneg_dim hk_ne_zero.symm
  rcases inner_params_of_mem_bigPiecesWith_two hE with ⟨hC₁, hθ₂⟩
  obtain ⟨x₀, hx₀⟩ := hE_adr.nonempty
  let A : ℝ := unboundedScaleBase k C_E
  have hA1 : 1 < A := one_lt_unboundedScaleBase k C_E
  have hA_pos : 0 < A := unboundedScaleBase_pos k C_E
  let Ft : ℕ → Set X := fun n ↦ Classical.choose (exists_unbounded_shell hk hE hunbd hx₀ n)
  have hFt_spec := fun n ↦ Classical.choose_spec (exists_unbounded_shell hk hE hunbd hx₀ n)
  have hFt_adr := fun n ↦ (mem_bigPiecesWith_iff.mp (hFt_spec n).1).1
  have hFt_bp := fun n ↦ (mem_bigPiecesWith_iff.mp (hFt_spec n).1).2
  have hFt_ball : ∀ n, Ft n ⊆ Metric.ball x₀ (2 * A ^ n) := fun n ↦ (hFt_spec n).2.1
  have hFt_meas := fun n ↦ (hFt_spec n).2.2.1
  have hFt_zero : E ∩ Metric.ball x₀ 1 ⊆ Ft 0 := (hFt_spec 0).2.2.2.1 rfl
  have hFt_succ := fun m ↦ (hFt_spec (m + 1)).2.2.2.2 m rfl
  have hFt_out : ∀ m y, y ∈ Ft (m + 1) → A ^ m / 4 ≤ dist y x₀ := fun m y hy ↦
    not_lt.mp fun hlt ↦ Set.disjoint_left.mp (hFt_succ m).2 hy (Metric.mem_ball.mpr hlt)
  have hpow_tendsto := tendsto_pow_atTop_atTop_of_one_lt hA1
  have hEF : E ⊆ ⋃ n, Ft n := fun x hxE ↦ by
    have hex : ∃ n : ℕ, dist x x₀ < A ^ n :=
      (hpow_tendsto.eventually_gt_atTop (dist x x₀)).exists
    let n₀ : ℕ := Nat.find hex
    have hn₀ : dist x x₀ < A ^ n₀ := Nat.find_spec hex
    cases h_eq : n₀ with
    | zero =>
      rw [h_eq, pow_zero] at hn₀
      exact mem_iUnion.mpr ⟨0, hFt_zero ⟨hxE, Metric.mem_ball.mpr hn₀⟩⟩
    | succ m =>
      rw [h_eq] at hn₀
      have hmin : A ^ m ≤ dist x x₀ := not_lt.mp (Nat.find_min hex (by omega))
      have hx_not_half : x ∉ Metric.ball x₀ (A ^ m / 2) := by
        rw [Metric.mem_ball]; linarith [pow_pos hA_pos m]
      exact mem_iUnion.mpr ⟨m + 1,
        (hFt_succ m).1 ⟨⟨hxE, Metric.mem_ball.mpr hn₀⟩, hx_not_half⟩⟩
  have hF_closed : IsClosed (⋃ n, Ft n) := by
    refine LocallyFinite.isClosed_iUnion ?_ fun n ↦ (hFt_adr n).isClosed
    intro x
    obtain ⟨M, hM⟩ := (hpow_tendsto.eventually_gt_atTop (4 * (dist x x₀ + 1))).exists
    refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos,
      (Finset.finite_toSet (Finset.range (M + 1))).subset fun n hn ↦ ?_⟩
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge; push Not at hge
    rcases hn with ⟨y, hy_Ft, hy_ball⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    have hAM_le : A ^ M ≤ A ^ m := pow_le_pow_right₀ hA1.le (by omega)
    linarith [hFt_out m y hy_Ft, Metric.mem_ball.mp hy_ball, dist_triangle y x x₀]
  have hF_upper : ∀ x ∈ ⋃ n, Ft n, ∀ R : ℝ, 0 < R →
      μH[k] ((⋃ n, Ft n) ∩ Metric.ball x R) <
        ENNReal.ofReal (unboundedADRConst k C_E θ₁ C₁ * R ^ k) :=
    fun _ hxF _ hR ↦ unboundedSuperset_upper_adr hk hE_adr.one_lt_C hE_bp.θ_pos hC₁
      hFt_adr hFt_ball hFt_out hxF hR
  have hF_adr : IsADRWith k (unboundedADRConst k C_E θ₁ C₁) (⋃ n, Ft n) :=
    ⟨hF_closed, hE_adr.nontrivial.mono hEF,
      one_lt_unboundedADRConst hE_adr.one_lt_C hE_bp.θ_pos hC₁,
      fun _ hxF _ hR _ ↦ unboundedSuperset_lower_adr hk hE_adr hunbd hE_bp.θ_pos hC₁ hx₀ hEF
        hFt_adr hFt_ball hFt_meas hxF hR,
      hF_upper⟩
  exact ⟨⋃ n, Ft n, hEF, fun hbd ↦ hunbd (hbd.subset hEF),
    mem_bigPiecesWith_iff.mpr ⟨hF_adr, unboundedSuperset_hasBigPieces hk hE_adr.one_lt_C
      hE_bp.θ_pos hC₁ hθ₂ hFt_adr hFt_bp hFt_ball hFt_meas hF_upper⟩⟩

/-- **Quantitative Big-Pieces superset theorem**: every `k`-Ahlfors–David regular set `E` in
`bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ)` admits a `k`-Ahlfors–David regular superset
`F ⊇ E` in `bigPiecesWith k (supersetADRConst k C_E θ₁ C₁) (supersetBPConst k C_E θ₁ C₁ θ₂) ℱ`. -/
theorem exists_superset_bigPiecesWith
    {k C_E θ₁ C₁ θ₂ : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (hE : E ∈ bigPiecesWith k C_E θ₁ (bigPiecesWith k C₁ θ₂ ℱ)) :
    ∃ F : Set X, E ⊆ F ∧
      IsADRWith k (supersetADRConst k C_E θ₁ C₁) F ∧
      F ∈ bigPiecesWith k (supersetADRConst k C_E θ₁ C₁)
        (supersetBPConst k C_E θ₁ C₁ θ₂) ℱ := by
  rcases mem_bigPiecesWith_iff.mp hE with ⟨hE_adr, hE_bp⟩
  rcases inner_params_of_mem_bigPiecesWith_two hE with ⟨hC₁, hθ₂⟩
  have hθ_pos := supersetBPConst_pos (k := k) hE_adr.one_lt_C hE_bp.θ_pos hC₁ hθ₂
  by_cases hbd : Bornology.IsBounded E
  · obtain ⟨F, hEF, hF⟩ := exists_superset_bigPiecesWith_of_isBounded hE hbd
    have hF' : F ∈ bigPiecesWith k (supersetADRConst k C_E θ₁ C₁)
        (supersetBPConst k C_E θ₁ C₁ θ₂) ℱ := by
      refine bigPiecesWith_mono ?_ hθ_pos ?_ Subset.rfl hF
      · rw [supersetADRConst_def]; exact le_max_left _ _
      · rw [supersetBPConst_def]; exact min_le_left _ _
    exact ⟨F, hEF, (mem_bigPiecesWith_iff.mp hF').1, hF'⟩
  · obtain ⟨F, hEF, -, hF⟩ := exists_superset_bigPiecesWith_of_unbounded hE hbd
    have hF' : F ∈ bigPiecesWith k (supersetADRConst k C_E θ₁ C₁)
        (supersetBPConst k C_E θ₁ C₁ θ₂) ℱ := by
      refine bigPiecesWith_mono ?_ hθ_pos ?_ Subset.rfl hF
      · rw [supersetADRConst_def]; exact le_max_right _ _
      · rw [supersetBPConst_def]; exact min_le_right _ _
    exact ⟨F, hEF, (mem_bigPiecesWith_iff.mp hF').1, hF'⟩

/-- **Existential Big-Pieces superset theorem**: every set `E ∈ bigPiecesIter k ℱ 2` admits a
`k`-Ahlfors–David regular superset `F ⊇ E` belonging to `bigPieces k ℱ`. -/
theorem exists_superset_bigPieces_of_mem_bigPiecesIter_two
    {k : ℝ} {ℱ : Set (Set X)} {E : Set X}
    (hE : E ∈ bigPiecesIter k ℱ 2) :
    ∃ F : Set X, E ⊆ F ∧ IsADR k F ∧ F ∈ bigPieces k ℱ := by
  rcases mem_bigPiecesIter_two_iff.mp hE with ⟨C₁, θ₁, C₂, θ₂, hmem⟩
  obtain ⟨F, hEF, hADR, hBP⟩ := exists_superset_bigPiecesWith hmem
  exact ⟨F, hEF, hADR.isADR, mem_bigPieces_iff.mpr ⟨_, _, hBP⟩⟩

end UnboundedConstruction

section UnboundedWitness

/-- Every closed ray `[a, ∞) ⊆ ℝ` is `1`-Ahlfors–David regular with constant `3`. -/
theorem isADRWith_Ici_real (a : ℝ) : IsADRWith 1 3 (Set.Ici a) := by
  have h1 : (μH[(1 : ℝ)] : Measure ℝ) = volume := MeasureTheory.hausdorffMeasure_real
  refine ⟨isClosed_Ici, ⟨a, mem_Ici.mpr le_rfl, a + 1, by simp, by linarith⟩, by norm_num, ?_, ?_⟩
  · intro x hx r hr _
    rw [h1, Real.rpow_one, Real.ball_eq_Ioo]
    have hsub : Set.Ioo x (x + r) ⊆ Set.Ici a ∩ Set.Ioo (x - r) (x + r) :=
      fun z hz ↦ ⟨le_trans hx hz.1.le, by linarith [hz.1], hz.2⟩
    calc ENNReal.ofReal ((3 : ℝ)⁻¹ * r)
      _ < ENNReal.ofReal r := (ENNReal.ofReal_lt_ofReal_iff hr).mpr (by linarith)
      _ = volume (Set.Ioo x (x + r)) := by rw [Real.volume_Ioo]; ring_nf
      _ ≤ volume (Set.Ici a ∩ Set.Ioo (x - r) (x + r)) := measure_mono hsub
  · intro x _ r hr
    rw [h1, Real.rpow_one]
    calc volume (Set.Ici a ∩ Metric.ball x r)
      _ ≤ volume (Metric.ball x r) := measure_mono inter_subset_right
      _ = ENNReal.ofReal (2 * r) := by rw [Real.ball_eq_Ioo, Real.volume_Ioo]; congr 1; ring
      _ < ENNReal.ofReal (3 * r) :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)

/-- Concrete unbounded-diameter witness on `ℝ`: the ray `[0, ∞)` is unbounded, belongs to
`bigPiecesWith 1 3 1 (bigPiecesWith 1 3 1 {Set.univ})`, and admits a `1`-Ahlfors–David regular
superset in `bigPiecesWith 1 (supersetADRConst 1 3 1 3) (supersetBPConst 1 3 1 3 1) {Set.univ}`.
-/
theorem exists_superset_bigPiecesWith_Ici_real :
    ∃ F : Set ℝ, Set.Ici (0 : ℝ) ⊆ F ∧ ¬ Bornology.IsBounded (Set.Ici (0 : ℝ)) ∧
      F ∈ bigPiecesWith 1 (supersetADRConst 1 3 1 3) (supersetBPConst 1 3 1 3 1) {Set.univ} := by
  have hunbd : ¬ Bornology.IsBounded (Set.Ici (0 : ℝ)) := fun hbd ↦ by
    obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hbd
    let x : ℝ := max C 0 + 1
    have hx : (0 : ℝ) ≤ x := by dsimp only [x]; linarith [le_max_right C 0]
    have hle : dist x 0 ≤ C := hC (mem_Ici.mpr hx) (mem_Ici.mpr le_rfl)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hx] at hle
    dsimp only [x] at hle; linarith [le_max_left C 0]
  have huniv_bp : (Set.univ : Set ℝ) ∈ bigPiecesWith 1 3 1 {Set.univ} :=
    mem_bigPiecesWith_self (mem_singleton _) isADRWith_univ_real
  have hIci_bp : Set.Ici (0 : ℝ) ∈ bigPiecesWith 1 3 1 (bigPiecesWith 1 3 1 {Set.univ}) :=
    ⟨isADRWith_Ici_real 0, one_pos, fun _ _ _ _ ↦ ⟨Set.univ, huniv_bp, by simp⟩⟩
  obtain ⟨F, hsub, -, hF⟩ := exists_superset_bigPiecesWith hIci_bp
  exact ⟨F, hsub, hunbd, hF⟩

end UnboundedWitness

end Papers.arxiv_2108_01581
