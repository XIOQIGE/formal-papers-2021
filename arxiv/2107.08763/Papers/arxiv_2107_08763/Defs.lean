module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonious M. Girgis, Deepesh Data, Suhas
   Diggavi, "Renyi Differential Privacy of the Subsampled Shuffle Model in Distributed
   Learning", arXiv:2107.08763 (v1), https://arxiv.org/abs/2107.08763. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Convex.PerspectiveRecession
public import PaperLib.InformationTheory.DifferentialPrivacy.GroupPrivacy
public import PaperLib.InformationTheory.Renyi.Divergence
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Foundational Privacy and Optimization Definitions for Subsampled Shuffle RDP

This module formalizes the core privacy definitions, distributed empirical risk minimization
operators, and perspective power kernel for Girgis, Data, and Diggavi, *Renyi Differential
Privacy of the Subsampled Shuffle Model in Distributed Learning* (`arXiv:2107.08763v1`):

1. **Differential Privacy Notions**: $\varepsilon_0$-local differential privacy (`isLocalDP`),
   $(\varepsilon, \delta)$-central differential privacy (`isCentralDP`),
   $(\lambda, \varepsilon(\lambda))$-Rényi differential privacy (`isRenyiDP`), mutually adjacent
   dataset triples (`MutuallyAdjacentTriple`), ternary $|\chi|^\alpha$-divergence (`ternaryChiDiv`),
   and $\zeta$-ternary $|\chi|^\alpha$-differential privacy (`isTernaryChiDP`).
2. **Distributed ERM and CLDP-SGD**: $\ell_p$-norm balls `lpBall`, unbiased bounded-variance
   local randomizers `IsUnbiasedBoundedVarLdp`, empirical risk objective `ermObj`,
   $\ell_p$-gradient clipping `cldpClip`, and projected CLDP-SGD updates `cldpSgdStep`.
3. **Perspective Power Kernel**: `perspectiveRpow α`, packaging $(x, y) \mapsto |x|^\alpha /
   y^{\alpha - 1}$ via `TauCeti.realPerspective` for joint convexity proofs.

## Main declarations

- `Papers.arxiv_2107_08763.isLocalDP`, `Papers.arxiv_2107_08763.isCentralDP`,
  `Papers.arxiv_2107_08763.isRenyiDP`, `Papers.arxiv_2107_08763.isRenyiDP_iff_sum_pow_le`:
  local, central, and Rényi differential privacy predicates and finite-alphabet power-sum form.
- `Papers.arxiv_2107_08763.MutuallyAdjacentTriple`, `Papers.arxiv_2107_08763.ternaryChiDiv`,
  `Papers.arxiv_2107_08763.isTernaryChiDP`: mutually adjacent dataset triples and ternary
  $|\chi|^\alpha$-differential privacy.
- `Papers.arxiv_2107_08763.lpBall`, `Papers.arxiv_2107_08763.IsUnbiasedBoundedVarLdp`,
  `Papers.arxiv_2107_08763.ermObj`, `Papers.arxiv_2107_08763.cldpClip`,
  `Papers.arxiv_2107_08763.cldpSgdStep`: distributed ERM and CLDP-SGD operators.
- `Papers.arxiv_2107_08763.perspectiveRpow`: perspective power function
  $|x|^\alpha / y^{\alpha - 1}$.

## Source correspondence

From `arXiv:2107.08763v1`:
- `preliminaries.tex:7-12` (``): `isLocalDP`.
- `preliminaries.tex:15-20` (``): `isCentralDP` (repaired exponent
  $e^\varepsilon$).
- `preliminaries.tex:23-29` (``): `isRenyiDP`, `isRenyiDP_iff_sum_pow_le`.
- `preliminaries.tex:31-41` (``): `MutuallyAdjacentTriple`, `ternaryChiDiv`,
  `isTernaryChiDP`.
- `preliminaries.tex:54-83` (``, ``):
  `lpBall`, `IsUnbiasedBoundedVarLdp`, `ermObj`, `cldpClip`, `cldpSgdStep`.

## Formalization Notes

- `preliminaries.tex:18` (``): display (18) prints $e^{\epsilon_0}$ instead
  of $e^{\epsilon}$; `isCentralDP` uses the intended parameter `ε`.
- `preliminaries.tex:33` (``): prose repeats $\calM(\calD')$ in place of
  $\calM(\calD'')$; `isTernaryChiDP` matches the displayed ternary divergence formula.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal Finset InnerProductSpace

namespace Papers.arxiv_2107_08763

/-! ### 1. Local, Central, Rényi, and Ternary Differential Privacy -/

section PrivacyDefinitions

variable {X Y : Type*}

/-- A discrete Markov kernel `R : X → Y → ℝ` is `ε₀`-locally differentially private (`ε₀`-LDP) if
for every pair of inputs `d, d' : X` and finite event `S : Finset Y`,
`∑ y ∈ S, R d y ≤ Real.exp ε₀ * ∑ y ∈ S, R d' y`. -/
def isLocalDP (R : X → Y → ℝ) (ε₀ : ℝ) : Prop :=
  IsPureDP (fun _ _ : X ↦ True) R ε₀

/-- Unfolding formula for `isLocalDP`. -/
lemma isLocalDP_def (R : X → Y → ℝ) (ε₀ : ℝ) :
    isLocalDP R ε₀ = IsPureDP (fun _ _ : X ↦ True) R ε₀ :=
  rfl

/-- Pointwise characterization of `isLocalDP`: `R` is `ε₀`-LDP iff `R d y ≤ Real.exp ε₀ * R d' y`
for all `d, d' : X` and `y : Y`. -/
@[simp, grind =]
lemma isLocalDP_iff_pointwise {R : X → Y → ℝ} {ε₀ : ℝ} :
    isLocalDP R ε₀ ↔ ∀ d d' : X, ∀ y : Y, R d y ≤ Real.exp ε₀ * R d' y := by
  rw [isLocalDP_def, isPureDP_iff, isApproxDP_iff]
  refine ⟨fun h d d' y ↦ ?_, fun h d d' _ S ↦ ?_⟩
  · simpa using h (x := d) (x' := d') trivial {y}
  · rw [add_zero, Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ ↦ h d d' y

/-- Pointwise inequality extracted from `isLocalDP`. -/
lemma isLocalDP_pointwise {R : X → Y → ℝ} {ε₀ : ℝ} (hR : isLocalDP R ε₀) (d d' : X) (y : Y) :
    R d y ≤ Real.exp ε₀ * R d' y :=
  isLocalDP_iff_pointwise.mp hR d d' y

/-- If `R : X → Y → ℝ` is a discrete Markov kernel satisfying `isLocalDP R ε₀` on a nonempty
domain `X`, then `0 ≤ ε₀`. -/
lemma nonneg_of_isLocalDP [Nonempty X] [Fintype Y] {R : X → Y → ℝ} {ε₀ : ℝ}
    (hK : IsDiscreteMarkovKernel R) (hR : isLocalDP R ε₀) : 0 ≤ ε₀ := by
  obtain ⟨d₀⟩ := ‹Nonempty X›
  have hsum : ∑ y : Y, R d₀ y ≤ Real.exp ε₀ * ∑ y : Y, R d₀ y := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ ↦ isLocalDP_pointwise hR d₀ d₀ y
  rw [hK.sum_eq_one d₀, mul_one] at hsum
  exact Real.one_le_exp_iff.mp hsum

/-- A discrete mechanism `M : (Fin n → X) → Y → ℝ` is `(ε, δ)`-centrally differentially private
(`(ε, δ)`-DP) if it satisfies `IsApproxDP HammingDistOne M ε δ`. -/
def isCentralDP {n : ℕ} (M : (Fin n → X) → Y → ℝ) (ε δ : ℝ) : Prop :=
  IsApproxDP (HammingDistOne (Z := X) (n := n)) M ε δ

/-- Unfolding formula for `isCentralDP`. -/
lemma isCentralDP_def {n : ℕ} (M : (Fin n → X) → Y → ℝ) (ε δ : ℝ) :
    isCentralDP M ε δ = IsApproxDP (HammingDistOne (Z := X) (n := n)) M ε δ :=
  rfl

/-- Characterization of `isCentralDP`. -/
@[simp, grind =]
lemma isCentralDP_iff {n : ℕ} {M : (Fin n → X) → Y → ℝ} {ε δ : ℝ} :
    isCentralDP M ε δ ↔
      ∀ ⦃D D' : Fin n → X⦄, HammingDistOne D D' → ∀ S : Finset Y,
        ∑ y ∈ S, M D y ≤ Real.exp ε * (∑ y ∈ S, M D' y) + δ := by
  rw [isCentralDP_def, isApproxDP_iff]

/-- A discrete Markov kernel `M : (Fin n → X) → Y → ℝ` satisfies `(lam, eps)`-Rényi differential
privacy (`(λ, ε)`-RDP) if for all neighboring datasets `HammingDistOne D D'`,
`((renyiDiv (ENNReal.ofReal lam) (hM.toMeasure D) (hM.toMeasure D') : ℝ≥0∞) : EReal) ≤
(eps : EReal)`. Using `EReal` avoids `ENNReal.ofReal` truncation on negative `eps`. -/
noncomputable def isRenyiDP [Fintype Y] {n : ℕ} {M : (Fin n → X) → Y → ℝ}
    (hM : IsDiscreteMarkovKernel M) (lam eps : ℝ) : Prop :=
  ∀ ⦃D D' : Fin n → X⦄, HammingDistOne D D' →
    ((@renyiDiv Y ⊤ (ENNReal.ofReal lam)
      (@IsDiscreteMarkovKernel.toMeasure _ Y _ ⊤ _ hM D)
      (@IsDiscreteMarkovKernel.toMeasure _ Y _ ⊤ _ hM D') : ℝ≥0∞) : EReal) ≤ (eps : EReal)

/-- Unfolding formula for `isRenyiDP`. -/
lemma isRenyiDP_def [Fintype Y] {n : ℕ} {M : (Fin n → X) → Y → ℝ}
    (hM : IsDiscreteMarkovKernel M) (lam eps : ℝ) :
    isRenyiDP hM lam eps =
      (∀ ⦃D D' : Fin n → X⦄, HammingDistOne D D' →
        ((@renyiDiv Y ⊤ (ENNReal.ofReal lam)
          (@IsDiscreteMarkovKernel.toMeasure _ Y _ ⊤ _ hM D)
          (@IsDiscreteMarkovKernel.toMeasure _ Y _ ⊤ _ hM D') : ℝ≥0∞) : EReal) ≤
          (eps : EReal)) :=
  rfl

/-- Characterization of `isRenyiDP` for `1 < lam` in terms of the finite-alphabet power sum
`∑ y : Y, M D y ^ lam * M D' y ^ (1 - lam) ≤ Real.exp ((lam - 1) * eps)` under support
domination `M D' y = 0 → M D y = 0`. -/
theorem isRenyiDP_iff_sum_pow_le [Fintype Y] {n : ℕ} {M : (Fin n → X) → Y → ℝ}
    (hM : IsDiscreteMarkovKernel M) {lam eps : ℝ} (hlam : 1 < lam) :
    isRenyiDP hM lam eps ↔
      ∀ ⦃D D' : Fin n → X⦄, HammingDistOne D D' →
        (∀ y : Y, M D' y = 0 → M D y = 0) ∧
          ∑ y ∈ Finset.univ.filter (fun y : Y ↦ 0 < M D' y),
            M D y ^ lam * M D' y ^ (1 - lam) ≤ Real.exp ((lam - 1) * eps) := by
  let : MeasurableSpace Y := ⊤
  have : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  have hlam0 : 0 < lam := zero_lt_one.trans hlam
  have hlam1 : 0 < lam - 1 := sub_pos.mpr hlam
  rw [isRenyiDP_def]
  refine forall₃_congr fun D D' _ ↦ ?_
  have hsing_eq : ∀ (E : Fin n → X) (y : Y), hM.toMeasure E {y} = ENNReal.ofReal (M E y) :=
    fun E y ↦ by rw [hM.toMeasure_apply, (hM E).toMeasure_toPMF_singleton]
  have hdom_iff : (∀ y : Y, hM.toMeasure D' {y} = 0 → hM.toMeasure D {y} = 0) ↔
      (∀ y : Y, M D' y = 0 → M D y = 0) := by
    refine forall_congr' fun y ↦ ?_
    rw [hsing_eq D' y, hsing_eq D y,
      ENNReal.ofReal_eq_zero, ENNReal.ofReal_eq_zero]
    exact ⟨fun h h0 ↦ le_antisymm (h h0.le) (hM.nonneg D y),
      fun h h0 ↦ (h (le_antisymm h0 (hM.nonneg D' y))).le⟩
  rw [renyiDiv_ofReal hlam0 hlam.ne', hellingerIntegral_fintype_of_one_lt _ hlam, hdom_iff]
  split_ifs with hdom
  · refine (and_iff_right hdom).symm.trans ?_
    set S : Finset Y := Finset.univ.filter (fun y : Y ↦ 0 < M D' y)
    have hS_eq : Finset.univ.filter (fun y : Y ↦ 0 < hM.toMeasure D' {y}) = S := by
      ext y
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hsing_eq D' y, ENNReal.ofReal_pos]
    rw [hS_eq]
    have hsum_eq :
        ∑ y ∈ S, hM.toMeasure D {y} ^ lam * hM.toMeasure D' {y} ^ (1 - lam) =
          ENNReal.ofReal (∑ y ∈ S, M D y ^ lam * M D' y ^ (1 - lam)) := by
      rw [ENNReal.ofReal_sum_of_nonneg]
      · refine Finset.sum_congr rfl fun y hy ↦ ?_
        have hy_pos : 0 < M D' y := (Finset.mem_filter.mp hy).2
        rw [hsing_eq D y, hsing_eq D' y,
          ENNReal.ofReal_rpow_of_nonneg (hM.nonneg D y) hlam0.le,
          ENNReal.ofReal_rpow_of_pos hy_pos,
          ENNReal.ofReal_mul (Real.rpow_nonneg (hM.nonneg D y) lam)]
      · intro y _
        exact mul_nonneg (Real.rpow_nonneg (hM.nonneg D y) lam)
          (Real.rpow_nonneg (hM.nonneg D' y) (1 - lam))
    rw [hsum_eq]
    set Xsum : ℝ := ∑ y ∈ S, M D y ^ lam * M D' y ^ (1 - lam)
    have hX_nn : 0 ≤ Xsum := Finset.sum_nonneg fun y _ ↦
      mul_nonneg (Real.rpow_nonneg (hM.nonneg D y) lam)
        (Real.rpow_nonneg (hM.nonneg D' y) (1 - lam))
    have hX_ge_one : 1 ≤ Xsum := by
      have h1 := one_le_hellingerIntegral (μ := hM.toMeasure D) (ν := hM.toMeasure D') hlam
      rw [hellingerIntegral_fintype_of_one_lt _ hlam, hS_eq, hsum_eq] at h1
      split_ifs at h1 with h1dom
      · exact (ENNReal.ofReal_le_ofReal_iff hX_nn).mp (by simpa using h1)
      · exact absurd (hdom_iff.mpr hdom) h1dom
    have hX_pos : 0 < Xsum := zero_lt_one.trans_le hX_ge_one
    have hrhs_nn : 0 ≤ (lam - 1)⁻¹ * Real.log Xsum :=
      mul_nonneg (inv_nonneg.mpr hlam1.le) (Real.log_nonneg hX_ge_one)
    rw [ENNReal.log_ofReal_of_pos hX_pos, ← EReal.coe_mul, EReal.real_coe_toENNReal,
      EReal.coe_ennreal_ofReal, max_eq_left hrhs_nn, EReal.coe_le_coe_iff,
      inv_mul_le_iff₀ hlam1, Real.log_le_iff_le_exp hX_pos]
  · rw [ENNReal.log_top, EReal.coe_mul_top_of_pos (inv_pos.mpr hlam1), EReal.toENNReal_top,
      EReal.coe_ennreal_top, top_le_iff]
    simp [hdom]

/-- Three $k$-element datasets `D, D', D'' : Fin k → X` are mutually adjacent
(`MutuallyAdjacentTriple`) if there exists a single coordinate `i₀ : Fin k` such that all three
datasets agree on every coordinate `i ≠ i₀`. -/
def MutuallyAdjacentTriple {k : ℕ} (D D' D'' : Fin k → X) : Prop :=
  ∃ i₀ : Fin k, ∀ i : Fin k, i ≠ i₀ → D i = D' i ∧ D i = D'' i

/-- Unfolding formula for `MutuallyAdjacentTriple`. -/
lemma mutuallyAdjacentTriple_def {k : ℕ} (D D' D'' : Fin k → X) :
    MutuallyAdjacentTriple D D' D'' =
      (∃ i₀ : Fin k, ∀ i : Fin k, i ≠ i₀ → D i = D' i ∧ D i = D'' i) :=
  rfl

/-- Characterization of `MutuallyAdjacentTriple`. -/
@[simp, grind =]
lemma mutuallyAdjacentTriple_iff {k : ℕ} {D D' D'' : Fin k → X} :
    MutuallyAdjacentTriple D D' D'' ↔
      ∃ i₀ : Fin k, ∀ i : Fin k, i ≠ i₀ → D i = D' i ∧ D i = D'' i :=
  Iff.rfl

/-- Updating a single coordinate `i₀` of a dataset `D` to three values `x, x', x''` produces a
`MutuallyAdjacentTriple`. -/
lemma mutuallyAdjacentTriple_update {k : ℕ} (D : Fin k → X) (i₀ : Fin k) (x x' x'' : X) :
    MutuallyAdjacentTriple (Function.update D i₀ x) (Function.update D i₀ x')
      (Function.update D i₀ x'') :=
  ⟨i₀, fun i hi ↦ ⟨by simp [hi], by simp [hi]⟩⟩

/-- Extended-nonnegative ternary $|\chi|^\alpha$-divergence
$D_{|\chi|^\alpha}(P, Q \Vert R) = \sum_{y \in Y} |P(y) - Q(y)|^\alpha / R(y)^{\alpha - 1}$
on a finite alphabet $Y$, assigning `0` at points where `R y = 0` and `P y = Q y`, and `⊤` where
`R y = 0` and `P y ≠ Q y`. -/
noncomputable def ternaryChiDiv [Fintype Y] (α : ℝ) (P Q R : Y → ℝ) : ℝ≥0∞ :=
  ∑ y : Y,
    @ite ℝ≥0∞ (R y = 0) (Classical.propDecidable _)
      (@ite ℝ≥0∞ (P y = Q y) (Classical.propDecidable _) 0 ⊤)
      (ENNReal.ofReal (|P y - Q y| ^ α / R y ^ (α - 1)))

/-- Unfolding formula for `ternaryChiDiv`. -/
lemma ternaryChiDiv_def [Fintype Y] (α : ℝ) (P Q R : Y → ℝ) :
    ternaryChiDiv α P Q R =
      ∑ y : Y,
        @ite ℝ≥0∞ (R y = 0) (Classical.propDecidable _)
          (@ite ℝ≥0∞ (P y = Q y) (Classical.propDecidable _) 0 ⊤)
          (ENNReal.ofReal (|P y - Q y| ^ α / R y ^ (α - 1))) :=
  rfl

/-- When `R y = 0 → P y = Q y` for all `y : Y`, `ternaryChiDiv α P Q R` equals
`ENNReal.ofReal (∑ y ∈ Finset.univ.filter (fun y : Y ↦ R y ≠ 0), |P y - Q y| ^ α / R y ^ (α - 1))`
for `0 ≤ R y`. -/
lemma ternaryChiDiv_eq_ofReal_sum [Fintype Y] {α : ℝ} {P Q R : Y → ℝ}
    (hR : ∀ y : Y, 0 ≤ R y) (hdom : ∀ y : Y, R y = 0 → P y = Q y) :
    ternaryChiDiv α P Q R =
      ENNReal.ofReal (∑ y ∈ Finset.univ.filter (fun y : Y ↦ R y ≠ 0),
        |P y - Q y| ^ α / R y ^ (α - 1)) := by
  classical
  rw [ternaryChiDiv_def, ENNReal.ofReal_sum_of_nonneg, Finset.sum_filter]
  · refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : R y = 0
    · simp [hy, hdom y hy]
    · simp [hy]
  · intro y _
    exact div_nonneg (Real.rpow_nonneg (abs_nonneg _) α) (Real.rpow_nonneg (hR y) _)

/-- Every term of `ternaryChiDiv α P Q R` is finite when `∀ y, R y = 0 → P y = Q y`. -/
lemma ternaryChiDiv_ne_top [Fintype Y] (α : ℝ) {P Q R : Y → ℝ}
    (hdom : ∀ y : Y, R y = 0 → P y = Q y) :
    ternaryChiDiv α P Q R ≠ ⊤ := by
  rw [ternaryChiDiv_def, ENNReal.sum_ne_top]
  intro y _
  by_cases hy : R y = 0
  · simp [hy, hdom y hy]
  · simp [hy]

/-- A mechanism `M : (Fin k → X) → Y → ℝ` satisfies $\zeta$-ternary $|\chi|^\alpha$-differential
privacy (`isTernaryChiDP`) if for all `α ≥ 1`, `0 ≤ ζ α` ($\zeta : \mathbb{R}^+ \to \mathbb{R}^+$)
and for every `MutuallyAdjacentTriple D D' D''`,
`ternaryChiDiv α (M D) (M D') (M D'') ≤ ENNReal.ofReal (ζ α ^ α)`. -/
noncomputable def isTernaryChiDP [Fintype Y] {k : ℕ} (M : (Fin k → X) → Y → ℝ)
    (ζ : ℝ → ℝ) : Prop :=
  ∀ α : ℝ, 1 ≤ α → 0 ≤ ζ α ∧ ∀ ⦃D D' D'' : Fin k → X⦄, MutuallyAdjacentTriple D D' D'' →
    ternaryChiDiv α (M D) (M D') (M D'') ≤ ENNReal.ofReal (ζ α ^ α)

/-- Unfolding formula for `isTernaryChiDP`. -/
lemma isTernaryChiDP_def [Fintype Y] {k : ℕ} (M : (Fin k → X) → Y → ℝ) (ζ : ℝ → ℝ) :
    isTernaryChiDP M ζ =
      (∀ α : ℝ, 1 ≤ α → 0 ≤ ζ α ∧ ∀ ⦃D D' D'' : Fin k → X⦄, MutuallyAdjacentTriple D D' D'' →
        ternaryChiDiv α (M D) (M D') (M D'') ≤ ENNReal.ofReal (ζ α ^ α)) :=
  rfl

/-- Characterization of `isTernaryChiDP`. -/
@[simp, grind =]
lemma isTernaryChiDP_iff [Fintype Y] {k : ℕ} {M : (Fin k → X) → Y → ℝ} {ζ : ℝ → ℝ} :
    isTernaryChiDP M ζ ↔
      ∀ α : ℝ, 1 ≤ α → 0 ≤ ζ α ∧ ∀ ⦃D D' D'' : Fin k → X⦄, MutuallyAdjacentTriple D D' D'' →
        ternaryChiDiv α (M D) (M D') (M D'') ≤ ENNReal.ofReal (ζ α ^ α) :=
  Iff.rfl

end PrivacyDefinitions

/-! ### 2. Distributed ERM, CLDP-SGD, and Perspective Power Kernel -/

section OptimizationDefinitions

/-- The $\ell_p$-norm ball
$\mathcal{B}_p^d(a) = \{\mathbf{x} \in \mathrm{WithLp}\,p\,(\mathrm{Fin}\,d \to \mathbb{R}) \mid
\|\mathbf{x}\| \le a\}$ of radius $a$. -/
def lpBall (d : ℕ) (p : ℝ≥0∞) (a : ℝ) : Set (WithLp p (Fin d → ℝ)) :=
  {x | ‖x‖ ≤ a}

/-- Unfolding formula for `lpBall`. -/
lemma lpBall_def (d : ℕ) (p : ℝ≥0∞) (a : ℝ) :
    lpBall d p a = {x : WithLp p (Fin d → ℝ) | ‖x‖ ≤ a} :=
  rfl

/-- Membership characterization for `lpBall`. -/
@[simp, grind =]
lemma mem_lpBall_iff {d : ℕ} {p : ℝ≥0∞} {a : ℝ} {x : WithLp p (Fin d → ℝ)} :
    x ∈ lpBall d p a ↔ ‖x‖ ≤ a :=
  Iff.rfl

/-- Properties (i)–(iv) of an unbiased bounded-variance $\varepsilon_0$-LDP local randomizer `R` on
$\ell_p$-balls into `Fin B` with Euclidean decoding `decode : Fin B → EuclideanSpace ℝ (Fin d)`. -/
def IsUnbiasedBoundedVarLdp {d B : ℕ} (p : ℝ≥0∞) (a ε₀ : ℝ)
    (R : WithLp p (Fin d → ℝ) → Fin B → ℝ)
    (decode : Fin B → EuclideanSpace ℝ (Fin d)) (GpSq : ℝ → ℝ) : Prop :=
  IsDiscreteMarkovKernel R ∧
    isLocalDP R ε₀ ∧
    (∀ x ∈ lpBall d p a, ∀ j : Fin d, ∑ y : Fin B, R x y * decode y j = x.ofLp j) ∧
    (∀ x ∈ lpBall d p a,
      ∑ y : Fin B, R x y * ‖decode y - (WithLp.toLp 2 x.ofLp : EuclideanSpace ℝ (Fin d))‖ ^ 2 ≤
        GpSq a)

/-- Unfolding formula for `IsUnbiasedBoundedVarLdp`. -/
lemma isUnbiasedBoundedVarLdp_def {d B : ℕ} (p : ℝ≥0∞) (a ε₀ : ℝ)
    (R : WithLp p (Fin d → ℝ) → Fin B → ℝ)
    (decode : Fin B → EuclideanSpace ℝ (Fin d)) (GpSq : ℝ → ℝ) :
    IsUnbiasedBoundedVarLdp p a ε₀ R decode GpSq =
      (IsDiscreteMarkovKernel R ∧
        isLocalDP R ε₀ ∧
        (∀ x ∈ lpBall d p a, ∀ j : Fin d, ∑ y : Fin B, R x y * decode y j = x.ofLp j) ∧
        (∀ x ∈ lpBall d p a,
          ∑ y : Fin B, R x y * ‖decode y - (WithLp.toLp 2 x.ofLp : EuclideanSpace ℝ (Fin d))‖ ^ 2 ≤
            GpSq a)) :=
  rfl

/-- Empirical risk objective $F(\theta, \mathcal{D}) = \frac{1}{n} \sum_{i=1}^n f(\theta, d_i)$. -/
noncomputable def ermObj {n : ℕ} {E X : Type*} (f : E → X → ℝ) (D : Fin n → X) (θ : E) : ℝ :=
  ((n : ℝ)⁻¹) * ∑ i : Fin n, f θ (D i)

/-- Unfolding formula for `ermObj`. -/
lemma ermObj_def {n : ℕ} {E X : Type*} (f : E → X → ℝ) (D : Fin n → X) (θ : E) :
    ermObj f D θ = ((n : ℝ)⁻¹) * ∑ i : Fin n, f θ (D i) :=
  rfl

/-- Pointwise evaluation of `ermObj`. -/
@[simp, grind =]
lemma ermObj_apply {n : ℕ} {E X : Type*} (f : E → X → ℝ) (D : Fin n → X) (θ : E) :
    ermObj f D θ = ((n : ℝ)⁻¹) * ∑ i : Fin n, f θ (D i) :=
  rfl

/-- Gradient $\ell_p$-clipping operator
$\tilde{\mathbf{g}} = \mathbf{g} / \max\{1, \|\mathbf{g}\|_p / C\}$. -/
noncomputable def cldpClip {d : ℕ} {p : ℝ≥0∞} (C : ℝ)
    (g : WithLp p (Fin d → ℝ)) : WithLp p (Fin d → ℝ) :=
  (max 1 (‖g‖ / C))⁻¹ • g

/-- Unfolding formula for `cldpClip`. -/
lemma cldpClip_def {d : ℕ} {p : ℝ≥0∞} (C : ℝ) (g : WithLp p (Fin d → ℝ)) :
    cldpClip C g = (max 1 (‖g‖ / C))⁻¹ • g :=
  rfl

/-- For `1 ≤ p` and `0 < C`, `cldpClip C g` always lies in `lpBall d p C`. -/
lemma cldpClip_mem_lpBall {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {C : ℝ} (hC : 0 < C)
    (g : WithLp p (Fin d → ℝ)) : cldpClip C g ∈ lpBall d p C := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  rw [mem_lpBall_iff, cldpClip_def, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans (le_max_left 1 _)))]
  rcases le_or_gt ‖g‖ C with hle | hgt
  · have hdiv : ‖g‖ / C ≤ 1 := (div_le_one hC).mpr hle
    rw [max_eq_left hdiv, inv_one, one_mul]
    exact hle
  · have hdiv : 1 ≤ ‖g‖ / C := (one_le_div hC).mpr hgt.le
    have hg_pos : 0 < ‖g‖ := hC.trans hgt
    rw [max_eq_right hdiv, inv_div, div_mul_cancel₀ _ hg_pos.ne']

/-- Single projected CLDP-SGD update step
$\theta_{t+1} = \Pi_{\mathcal{C}}(\theta_t - \eta_t \overline{\mathbf{g}}_t)$
using `Optimization.metricProj`. -/
noncomputable def cldpSgdStep {d : ℕ} (Cset : Set (EuclideanSpace ℝ (Fin d)))
    (η : ℝ) (gBar θ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  Optimization.metricProj Cset (θ - η • gBar)

/-- Unfolding formula for `cldpSgdStep`. -/
lemma cldpSgdStep_def {d : ℕ} (Cset : Set (EuclideanSpace ℝ (Fin d)))
    (η : ℝ) (gBar θ : EuclideanSpace ℝ (Fin d)) :
    cldpSgdStep Cset η gBar θ = Optimization.metricProj Cset (θ - η • gBar) :=
  rfl

/-- Perspective power kernel
$(x, y) \mapsto \mathrm{realPerspective}\,(u \mapsto |u|^\alpha)\,(x, y)$,
which equals $|x|^\alpha / y^{\alpha - 1}$ for $y > 0$ and is jointly convex for $\alpha \ge 1$. -/
noncomputable def perspectiveRpow (α : ℝ) (p : ℝ × ℝ) : ℝ :=
  TauCeti.realPerspective (fun u : ℝ ↦ |u| ^ α) p

/-- Unfolding formula for `perspectiveRpow`. -/
lemma perspectiveRpow_def (α : ℝ) (p : ℝ × ℝ) :
    perspectiveRpow α p = TauCeti.realPerspective (fun u : ℝ ↦ |u| ^ α) p :=
  rfl

/-- For `0 < y`, `perspectiveRpow α (x, y) = |x| ^ α / y ^ (α - 1)`. -/
@[simp, grind =]
lemma perspectiveRpow_eq_div {α x y : ℝ} (hy : 0 < y) :
    perspectiveRpow α (x, y) = |x| ^ α / y ^ (α - 1) := by
  have hyinv : 0 < y⁻¹ := inv_pos.mpr hy
  rw [perspectiveRpow_def, TauCeti.realPerspective_of_pos _ hy, smul_eq_mul, abs_mul,
    abs_of_pos hyinv, Real.mul_rpow hyinv.le (abs_nonneg x), Real.inv_rpow hy.le,
    Real.rpow_sub hy, Real.rpow_one]
  field_simp [hy.ne', (Real.rpow_pos_of_pos hy α).ne']

/-- Joint convexity of `perspectiveRpow α` on `{p : ℝ × ℝ | 0 < p.2}` for `1 ≤ α`. -/
theorem convexOn_perspectiveRpow {α : ℝ} (hα : 1 ≤ α) :
    ConvexOn ℝ {p : ℝ × ℝ | 0 < p.2} (perspectiveRpow α) := by
  have hconv_abs : ConvexOn ℝ Set.univ (fun u : ℝ ↦ |u| ^ α) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have htri : |a * x + b * y| ≤ a * |x| + b * |y| := by
      calc
        |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
        _ = a * |x| + b * |y| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    calc
      |a * x + b * y| ^ α ≤ (a * |x| + b * |y|) ^ α :=
        Real.rpow_le_rpow (abs_nonneg _) htri (zero_le_one.trans hα)
      _ ≤ a * |x| ^ α + b * |y| ^ α := by
        simpa [smul_eq_mul] using
          (convexOn_rpow hα).2 (Set.mem_Ici.mpr (abs_nonneg x))
            (Set.mem_Ici.mpr (abs_nonneg y)) ha hb hab
  have hpersp := TauCeti.convexOn_realPerspective hconv_abs
  have hset : {p : ℝ × ℝ | 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ Set.univ} = {p : ℝ × ℝ | 0 < p.2} := by
    ext p
    simp
  rwa [hset] at hpersp

end OptimizationDefinitions

end Papers.arxiv_2107_08763
