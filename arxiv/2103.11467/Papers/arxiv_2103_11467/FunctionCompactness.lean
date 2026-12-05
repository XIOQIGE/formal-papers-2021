module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniyal Amir Awan, Renato L. G. Cavalcante,
   Slawomir Stanczak, "Robust Cell-Load Learning with a Small Sample Set", arXiv:2103.11467
   (v1), https://arxiv.org/abs/2103.11467. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Papers.arxiv_2103_11467.Defs

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Sequences

/-!
# Equicontinuity, Arzelà–Ascoli Compactness, and Compactness of the LIMF Class

Formalizes the finite-dimensional norm equivalence inequalities, uniform equicontinuity of
componentwise `L`-Lipschitz function families, the Arzelà–Ascoli compactness characterizations
and their contrast with finite-dimensional Heine–Borel compactness, closedness of the monotonic
and `L`-Lipschitz function sets under the uniform norm, and compactness of the `L`-Lipschitz-
monotonic (`LIMF`) function class from Awan, Cavalcante, and Stanczak (`arXiv:2103.11467v1`).
All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2103_11467.supNorm_le_euclideanNorm`,
  `Papers.arxiv_2103_11467.euclideanNorm_le_sqrt_mul_supNorm`,
  `Papers.arxiv_2103_11467.exists_norm_eq_on_compact`.
- `Papers.arxiv_2103_11467.isEquicontinuousAtOn_iff_equicontinuousAt`,
  `Papers.arxiv_2103_11467.isUniformlyEquicontinuousOn_iff_uniformEquicontinuous`,
  `Papers.arxiv_2103_11467.supNorm_sub_le_of_isVecLipschitzOnSet`,
  `Papers.arxiv_2103_11467.euclideanNorm_sub_le_of_isVecLipschitzOnSet`,
  `Papers.arxiv_2103_11467.isUniformlyEquicontinuousOn_of_isVecLipschitzOnSet`,
  `Papers.arxiv_2103_11467.equicontinuous_of_isVecLipschitzOnSet`,
  `Papers.arxiv_2103_11467.isUniformlyEquicontinuousOn_euclidean_of_isVecLipschitzOnSet`,
  `Papers.arxiv_2103_11467.equicontinuous_euclidean_of_isVecLipschitzOnSet`.
- `Papers.arxiv_2103_11467.arzela_ascoli_compact_of_isClosed_equicontinuous`,
  `Papers.arxiv_2103_11467.arzela_ascoli_compact_of_isBoundedSet_isClosed_equicontinuous`,
  `Papers.arxiv_2103_11467.arzela_ascoli_seq_subseq`,
  `Papers.arxiv_2103_11467.isCompact_iff_isClosed_and_isBoundedSet_finVec`,
  `Papers.arxiv_2103_11467.exists_closed_bounded_not_isCompact_bcf`.
- `Papers.arxiv_2103_11467.isClosed_monotoneBoundedContinuous`,
  `Papers.arxiv_2103_11467.isClosed_vecLipschitzBoundedContinuous`.
- `Papers.arxiv_2103_11467.limfBoundedContinuousSet`,
  `Papers.arxiv_2103_11467.mem_limfBoundedContinuousSet_iff_isLIMF`,
  `Papers.arxiv_2103_11467.norm_le_one_of_mapsTo_feasibleLoadSet`,
  `Papers.arxiv_2103_11467.isCompact_limfBoundedContinuousSet`,
  `Papers.arxiv_2103_11467.isSeqCompactSet_limfBoundedContinuousSet`.

## Source correspondence

Corresponds to `daniyal_jrnl_signal_processing_oct.tex`:
- Section II:
  - Eq.: `exists_norm_eq_on_compact`.
  - `\label{rem:one}` & Appendix A-A: `supNorm_le_euclideanNorm`,
    `euclideanNorm_le_sqrt_mul_supNorm`, `supNorm_sub_le_of_isVecLipschitzOnSet`,
    `euclideanNorm_sub_le_of_isVecLipschitzOnSet`,
    `isUniformlyEquicontinuousOn_of_isVecLipschitzOnSet`,
    `equicontinuous_of_isVecLipschitzOnSet`,
    `isUniformlyEquicontinuousOn_euclidean_of_isVecLipschitzOnSet`,
    `equicontinuous_euclidean_of_isVecLipschitzOnSet`,
    `uniformEquicontinuous_euclidean_eps_delta_of_isVecLipschitzOnSet`.
  - `\label{fact:arzela_ascoli}`: `arzela_ascoli_seq_subseq`,
    `arzela_ascoli_compact_of_isClosed_equicontinuous`,
    `arzela_ascoli_compact_of_isBoundedSet_isClosed_equicontinuous`.
  - `\label{rem:compactness}`: `isCompact_iff_isClosed_and_isBoundedSet_finVec`,
    `exists_closed_bounded_not_isCompact_bcf`.
- Section V & Appendix A-E:
  - `\label{lemma:theorem2}`: `isClosed_monotoneBoundedContinuous`,
    `isClosed_vecLipschitzBoundedContinuous`.
  - `\label{proposition:proposition_two}`: `limfBoundedContinuousSet`,
    `norm_le_one_of_mapsTo_feasibleLoadSet`, `isCompact_limfBoundedContinuousSet`,
    `isSeqCompactSet_limfBoundedContinuousSet`.

## Formalization notes

None.
-/

public section

open Filter Metric Set
open scoped BigOperators BoundedContinuousFunction Topology

namespace Papers.arxiv_2103_11467

/-! ### Finite-Dimensional Norm Equivalence and Uniform Norm Attainment -/

/-- The supremum norm `‖v‖` on `Fin d → ℝ` is bounded above by `euclideanNorm v`. -/
theorem supNorm_le_euclideanNorm {d : ℕ} (v : Fin d → ℝ) :
    ‖v‖ ≤ euclideanNorm v := by
  refine (pi_norm_le_iff_of_nonneg (euclideanNorm_nonneg v)).mpr fun i ↦ ?_
  have hsq : ‖v i‖ ^ 2 ≤ euclideanNorm v ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs, euclideanNorm_sq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i)
  nlinarith [norm_nonneg (v i), euclideanNorm_nonneg v]

/-- The Euclidean norm `euclideanNorm v` on `Fin d → ℝ` is bounded above by `√d * ‖v‖`. -/
theorem euclideanNorm_le_sqrt_mul_supNorm {d : ℕ} (v : Fin d → ℝ) :
    euclideanNorm v ≤ Real.sqrt d * ‖v‖ := by
  have hsq : euclideanNorm v ^ 2 ≤ (Real.sqrt d * ‖v‖) ^ 2 := by
    rw [euclideanNorm_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc
      ∑ j : Fin d, v j ^ 2 ≤ ∑ _j : Fin d, ‖v‖ ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hj : |v j| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v j
        have habs : |v j| ^ 2 = v j ^ 2 := sq_abs (v j)
        nlinarith [abs_nonneg (v j), norm_nonneg v]
      _ = d * ‖v‖ ^ 2 := by simp
  have hnonneg : 0 ≤ Real.sqrt d * ‖v‖ := by positivity
  nlinarith [euclideanNorm_nonneg v]

/-- On a nonempty compact domain `X`, the uniform norm of `f : ↥X →ᵇ (Fin M → ℝ)` is attained
at some point `x₀ : ↥X`, and if `[NeZero M]` and `f` is componentwise nonnegative then it is
attained by `f x₀ i₀` for some coordinate `i₀ : Fin M`. -/
theorem exists_norm_eq_on_compact {N M : ℕ} {X : Set (Fin N → ℝ)} (hX : IsCompact X)
    (hne : X.Nonempty) (f : ↥X →ᵇ (Fin M → ℝ)) :
    (∃ x₀ : ↥X, ‖f‖ = ‖f x₀‖) ∧
      (∀ [NeZero M], (∀ x i, 0 ≤ f x i) → ∃ (x₀ : ↥X) (i₀ : Fin M), ‖f‖ = f x₀ i₀) := by
  have hcomp : CompactSpace ↥X := isCompact_iff_compactSpace.mp hX
  have hne_sub : Nonempty ↥X := hne.to_subtype
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty f.continuous.norm.continuousOn
  have hnorm_eq : ‖f‖ = ‖f x₀‖ := le_antisymm
    ((BoundedContinuousFunction.norm_le (norm_nonneg (f x₀))).mpr fun x ↦ hx₀ (mem_univ x))
    (BoundedContinuousFunction.norm_coe_le_norm f x₀)
  refine ⟨⟨x₀, hnorm_eq⟩, ?_⟩
  intro _ hnonneg
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i ↦ f x₀ i) Finset.univ_nonempty
  refine ⟨x₀, i₀, hnorm_eq.trans (le_antisymm ?_ ?_)⟩
  · refine (pi_norm_le_iff_of_nonneg (hnonneg x₀ i₀)).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg x₀ i)]
    exact hi₀ i (Finset.mem_univ i)
  · have hle := norm_le_pi_norm (f x₀) i₀
    rwa [Real.norm_eq_abs, abs_of_nonneg (hnonneg x₀ i₀)] at hle

/-! ### Equicontinuity of `L`-Lipschitz Function Families (Remark 1 & Appendix A) -/

/-- `IsEquicontinuousAtOn F x₀` agrees with Mathlib's `EquicontinuousAt` on `((↑) : F → X → Y)`. -/
theorem isEquicontinuousAtOn_iff_equicontinuousAt {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (F : Set (X → Y)) (x₀ : X) :
    IsEquicontinuousAtOn F x₀ ↔ EquicontinuousAt ((↑) : F → X → Y) x₀ := by
  rw [isEquicontinuousAtOn_def, Metric.equicontinuousAt_iff]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, hbound⟩ := h ε hε
    exact ⟨δ, hδ, fun x hx f ↦ by rw [dist_comm]; exact hbound x hx f.1 f.2⟩
  · obtain ⟨δ, hδ, hbound⟩ := h ε hε
    exact ⟨δ, hδ, fun x hx f hf ↦ by rw [dist_comm]; exact hbound x hx ⟨f, hf⟩⟩

/-- `IsUniformlyEquicontinuousOn F` agrees with Mathlib's `UniformEquicontinuous` on
`((↑) : F → X → Y)`. -/
theorem isUniformlyEquicontinuousOn_iff_uniformEquicontinuous {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (F : Set (X → Y)) :
    IsUniformlyEquicontinuousOn F ↔ UniformEquicontinuous ((↑) : F → X → Y) := by
  rw [isUniformlyEquicontinuousOn_def, Metric.uniformEquicontinuous_iff]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, hbound⟩ := h ε hε
    exact ⟨δ, hδ, fun x x₀ hx f ↦ hbound x₀ x hx f.1 f.2⟩
  · obtain ⟨δ, hδ, hbound⟩ := h ε hε
    exact ⟨δ, hδ, fun x₀ x hx f hf ↦ hbound x x₀ hx ⟨f, hf⟩⟩

/-- Uniform equicontinuity implies pointwise equicontinuity at every point `x₀`. -/
theorem IsUniformlyEquicontinuousOn.isEquicontinuousAtOn {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {F : Set (X → Y)} (hF : IsUniformlyEquicontinuousOn F) (x₀ : X) :
    IsEquicontinuousAtOn F x₀ := by
  rw [isUniformlyEquicontinuousOn_def] at hF
  rw [isEquicontinuousAtOn_def]
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := hF ε hε
  exact ⟨δ, hδ, fun x hx f hf ↦ hbound x₀ x hx f hf⟩

/-- `IsUniformlyEquicontinuousOn F` implies Mathlib's `Equicontinuous ((↑) : F → X → Y)`. -/
theorem IsUniformlyEquicontinuousOn.equicontinuous {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {F : Set (X → Y)} (hF : IsUniformlyEquicontinuousOn F) :
    Equicontinuous ((↑) : F → X → Y) :=
  ((isUniformlyEquicontinuousOn_iff_uniformEquicontinuous F).mp hF).equicontinuous

/-- Supremum-norm Lipschitz bound `‖f x - f y‖ ≤ ‖L‖ * euclideanNorm (x - y)` for any
`L`-Lipschitz map `f` on `X`. -/
theorem supNorm_sub_le_of_isVecLipschitzOnSet {N M : ℕ} {X : Set (Fin N → ℝ)} {L : Fin M → ℝ}
    {f : (Fin N → ℝ) → (Fin M → ℝ)} (hf : IsVecLipschitzOnSet X L f) {x y : Fin N → ℝ}
    (hx : x ∈ X) (hy : y ∈ X) :
    ‖f x - f y‖ ≤ ‖L‖ * euclideanNorm (x - y) := by
  rw [isVecLipschitzOnSet_def] at hf
  rcases hf with ⟨hL_nonneg, hLip⟩
  refine (pi_norm_le_iff_of_nonneg
    (mul_nonneg (norm_nonneg L) (euclideanNorm_nonneg (x - y)))).mpr fun i ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]
  have hLi : L i ≤ ‖L‖ := by
    have h := norm_le_pi_norm L i
    rwa [Real.norm_eq_abs, abs_of_nonneg (hL_nonneg i)] at h
  exact (hLip i x hx y hy).trans (mul_le_mul_of_nonneg_right hLi (euclideanNorm_nonneg (x - y)))

/-- Euclidean-norm Lipschitz bound `euclideanNorm (f x - f y) ≤ √M * ‖L‖ * euclideanNorm (x - y)`
for any `L`-Lipschitz map `f` on `X`. -/
theorem euclideanNorm_sub_le_of_isVecLipschitzOnSet {N M : ℕ} {X : Set (Fin N → ℝ)}
    {L : Fin M → ℝ} {f : (Fin N → ℝ) → (Fin M → ℝ)} (hf : IsVecLipschitzOnSet X L f)
    {x y : Fin N → ℝ} (hx : x ∈ X) (hy : y ∈ X) :
    euclideanNorm (f x - f y) ≤ Real.sqrt M * ‖L‖ * euclideanNorm (x - y) := by
  calc
    euclideanNorm (f x - f y) ≤ Real.sqrt M * ‖f x - f y‖ :=
      euclideanNorm_le_sqrt_mul_supNorm (f x - f y)
    _ ≤ Real.sqrt M * (‖L‖ * euclideanNorm (x - y)) :=
      mul_le_mul_of_nonneg_left (supNorm_sub_le_of_isVecLipschitzOnSet hf hx hy)
        (Real.sqrt_nonneg M)
    _ = Real.sqrt M * ‖L‖ * euclideanNorm (x - y) := by ring

/-- Any family `F : Set (↥X → (Fin M → ℝ))` of `L`-Lipschitz functions on `X` is uniformly
equicontinuous with respect to the supremum norm on `Fin M → ℝ`. -/
theorem isUniformlyEquicontinuousOn_of_isVecLipschitzOnSet {N M : ℕ} {X : Set (Fin N → ℝ)}
    {L : Fin M → ℝ} {F : Set (↥X → (Fin M → ℝ))}
    (hF : ∀ f ∈ F, IsVecLipschitzOnSet X L (Function.extend Subtype.val f 0)) :
    IsUniformlyEquicontinuousOn F := by
  rw [isUniformlyEquicontinuousOn_def]
  intro ε hε
  let K : ℝ := ‖L‖ * Real.sqrt N
  have hK1_pos : 0 < K + 1 := by positivity
  refine ⟨ε / (K + 1), div_pos hε hK1_pos, fun x₀ x hdist f hf ↦ ?_⟩
  have hsub := supNorm_sub_le_of_isVecLipschitzOnSet (hF f hf) x.2 x₀.2
  rw [Subtype.coe_injective.extend_apply, Subtype.coe_injective.extend_apply] at hsub
  have hdom : euclideanNorm ((x : Fin N → ℝ) - (x₀ : Fin N → ℝ)) ≤ Real.sqrt N * dist x x₀ := by
    simpa [Subtype.dist_eq, dist_eq_norm] using
      euclideanNorm_le_sqrt_mul_supNorm ((x : Fin N → ℝ) - (x₀ : Fin N → ℝ))
  have hlt := (lt_div_iff₀ hK1_pos).mp hdist
  calc
    dist (f x) (f x₀) = ‖f x - f x₀‖ := dist_eq_norm (f x) (f x₀)
    _ ≤ ‖L‖ * euclideanNorm ((x : Fin N → ℝ) - (x₀ : Fin N → ℝ)) := hsub
    _ ≤ ‖L‖ * (Real.sqrt N * dist x x₀) := mul_le_mul_of_nonneg_left hdom (norm_nonneg L)
    _ = K * dist x x₀ := by ring
    _ ≤ (K + 1) * dist x x₀ := by nlinarith [dist_nonneg (x := x) (y := x₀)]
    _ < ε := by linarith

/-- Any family `F : Set (↥X → (Fin M → ℝ))` of `L`-Lipschitz functions on `X` is `Equicontinuous`
in Mathlib's sense with respect to the supremum norm on `Fin M → ℝ`. -/
theorem equicontinuous_of_isVecLipschitzOnSet {N M : ℕ} {X : Set (Fin N → ℝ)} {L : Fin M → ℝ}
    {F : Set (↥X → (Fin M → ℝ))}
    (hF : ∀ f ∈ F, IsVecLipschitzOnSet X L (Function.extend Subtype.val f 0)) :
    Equicontinuous ((↑) : F → ↥X → (Fin M → ℝ)) :=
  (isUniformlyEquicontinuousOn_of_isVecLipschitzOnSet hF).equicontinuous

/-- Explicit Euclidean-norm uniform equicontinuity of any family `F` of `L`-Lipschitz maps on `X`,
matching the `ε`–`δ` formulation in Euclidean distance on both domain and codomain. -/
theorem uniformEquicontinuous_euclidean_eps_delta_of_isVecLipschitzOnSet {N M : ℕ}
    {X : Set (Fin N → ℝ)} {L : Fin M → ℝ} {F : Set (↥X → (Fin M → ℝ))}
    (hF : ∀ f ∈ F, IsVecLipschitzOnSet X L (Function.extend Subtype.val f 0)) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x₀ : ↥X, ∀ x : ↥X, euclideanNorm ((x : Fin N → ℝ) - (x₀ : Fin N → ℝ)) < δ →
        ∀ f ∈ F, euclideanNorm (f x - f x₀) < ε := by
  intro ε hε
  let C : ℝ := Real.sqrt M * ‖L‖
  have hC1_pos : 0 < C + 1 := by positivity
  refine ⟨ε / (C + 1), div_pos hε hC1_pos, fun x₀ x hdist f hf ↦ ?_⟩
  have hsub := euclideanNorm_sub_le_of_isVecLipschitzOnSet (hF f hf) x.2 x₀.2
  rw [Subtype.coe_injective.extend_apply, Subtype.coe_injective.extend_apply] at hsub
  have hlt := (lt_div_iff₀ hC1_pos).mp hdist
  calc
    euclideanNorm (f x - f x₀) ≤ C * euclideanNorm ((x : Fin N → ℝ) - (x₀ : Fin N → ℝ)) := hsub
    _ ≤ (C + 1) * euclideanNorm ((x : Fin N → ℝ) - (x₀ : Fin N → ℝ)) := by
      nlinarith [euclideanNorm_nonneg ((x : Fin N → ℝ) - (x₀ : Fin N → ℝ))]
    _ < ε := by linarith

/-- Any family of `L`-Lipschitz maps on `X` is uniformly equicontinuous when the codomain is
equipped with the Euclidean `ℓ₂` metric (`EuclideanSpace ℝ (Fin M)`). -/
theorem isUniformlyEquicontinuousOn_euclidean_of_isVecLipschitzOnSet {N M : ℕ}
    {X : Set (Fin N → ℝ)} {L : Fin M → ℝ} {F : Set (↥X → EuclideanSpace ℝ (Fin M))}
    (hF : ∀ f ∈ F, IsVecLipschitzOnSet X L
      (Function.extend Subtype.val (fun x ↦ WithLp.equiv 2 (Fin M → ℝ) (f x)) 0)) :
    IsUniformlyEquicontinuousOn F := by
  rw [isUniformlyEquicontinuousOn_def]
  intro ε hε
  let K : ℝ := Real.sqrt M * ‖L‖ * Real.sqrt N
  have hK1_pos : 0 < K + 1 := by positivity
  refine ⟨ε / (K + 1), div_pos hε hK1_pos, fun x₀ x hdist f hf ↦ ?_⟩
  have hsub := euclideanNorm_sub_le_of_isVecLipschitzOnSet (hF f hf) x.2 x₀.2
  rw [Subtype.coe_injective.extend_apply, Subtype.coe_injective.extend_apply] at hsub
  have hcod : dist (f x) (f x₀) =
      euclideanNorm (WithLp.equiv 2 (Fin M → ℝ) (f x) - WithLp.equiv 2 (Fin M → ℝ) (f x₀)) := by
    rw [dist_eq_norm, euclideanNorm_def]
    rfl
  have hdom : euclideanNorm ((x : Fin N → ℝ) - (x₀ : Fin N → ℝ)) ≤ Real.sqrt N * dist x x₀ := by
    simpa [Subtype.dist_eq, dist_eq_norm] using
      euclideanNorm_le_sqrt_mul_supNorm ((x : Fin N → ℝ) - (x₀ : Fin N → ℝ))
  have hlt := (lt_div_iff₀ hK1_pos).mp hdist
  calc
    dist (f x) (f x₀) = euclideanNorm
        (WithLp.equiv 2 (Fin M → ℝ) (f x) - WithLp.equiv 2 (Fin M → ℝ) (f x₀)) := hcod
    _ ≤ Real.sqrt M * ‖L‖ * euclideanNorm ((x : Fin N → ℝ) - (x₀ : Fin N → ℝ)) := hsub
    _ ≤ Real.sqrt M * ‖L‖ * (Real.sqrt N * dist x x₀) :=
      mul_le_mul_of_nonneg_left hdom (by positivity)
    _ = K * dist x x₀ := by ring
    _ ≤ (K + 1) * dist x x₀ := by nlinarith [dist_nonneg (x := x) (y := x₀)]
    _ < ε := by linarith

/-- Any family of `L`-Lipschitz maps on `X` is `Equicontinuous` in Mathlib's sense when the
codomain is equipped with the Euclidean `ℓ₂` metric (`EuclideanSpace ℝ (Fin M)`). -/
theorem equicontinuous_euclidean_of_isVecLipschitzOnSet {N M : ℕ} {X : Set (Fin N → ℝ)}
    {L : Fin M → ℝ} {F : Set (↥X → EuclideanSpace ℝ (Fin M))}
    (hF : ∀ f ∈ F, IsVecLipschitzOnSet X L
      (Function.extend Subtype.val (fun x ↦ WithLp.equiv 2 (Fin M → ℝ) (f x)) 0)) :
    Equicontinuous ((↑) : F → ↥X → EuclideanSpace ℝ (Fin M)) :=
  (isUniformlyEquicontinuousOn_euclidean_of_isVecLipschitzOnSet hF).equicontinuous

/-! ### Arzelà–Ascoli Compactness and Finite-Dimensional Comparison (Fact 1 & Remark 2) -/

/-- On a compact domain `α`, any closed, equicontinuous, pointwise bounded subset
`A : Set (α →ᵇ (Fin M → ℝ))` is compact, proved from `BoundedContinuousFunction.arzela_ascoli₂`. -/
theorem arzela_ascoli_compact_of_isClosed_equicontinuous {α : Type*} [TopologicalSpace α]
    [CompactSpace α] {M : ℕ} {A : Set (α →ᵇ (Fin M → ℝ))} (hclosed : IsClosed A)
    (hbound : ∃ R : ℝ, ∀ f ∈ A, ∀ x : α, ‖f x‖ ≤ R)
    (hequi : Equicontinuous ((↑) : A → α → (Fin M → ℝ))) :
    IsCompact A := by
  obtain ⟨R, hR⟩ := hbound
  refine BoundedContinuousFunction.arzela_ascoli₂ (Metric.closedBall (0 : Fin M → ℝ) R)
    (isCompact_closedBall (0 : Fin M → ℝ) R) A hclosed ?_ hequi
  intro f x hf
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hR f hf x

/-- On a compact domain `α`, any subset `A : Set (α →ᵇ (Fin M → ℝ))` that is bounded in the
uniform norm (`IsBoundedSet A`), closed, and equicontinuous is compact. -/
theorem arzela_ascoli_compact_of_isBoundedSet_isClosed_equicontinuous {α : Type*}
    [TopologicalSpace α] [CompactSpace α] {M : ℕ} {A : Set (α →ᵇ (Fin M → ℝ))}
    (hbound : IsBoundedSet A) (hclosed : IsClosed A)
    (hequi : Equicontinuous ((↑) : A → α → (Fin M → ℝ))) :
    IsCompact A := by
  rw [isBoundedSet_def] at hbound
  obtain ⟨R, -, hR⟩ := hbound
  refine arzela_ascoli_compact_of_isClosed_equicontinuous hclosed ⟨R, fun f hf x ↦ ?_⟩ hequi
  exact (BoundedContinuousFunction.norm_coe_le_norm f x).trans (hR f hf)

/-- On a compact domain `α`, any closed, equicontinuous subset `A : Set (α →ᵇ (Fin M → ℝ))`
taking values in a compact set `Y : Set (Fin M → ℝ)` is compact. -/
theorem arzela_ascoli_compact_of_mapsTo_compact {α : Type*} [TopologicalSpace α] [CompactSpace α]
    {M : ℕ} {Y : Set (Fin M → ℝ)} (hY : IsCompact Y) {A : Set (α →ᵇ (Fin M → ℝ))}
    (hclosed : IsClosed A) (hmaps : ∀ f ∈ A, ∀ x : α, f x ∈ Y)
    (hequi : Equicontinuous ((↑) : A → α → (Fin M → ℝ))) :
    IsCompact A :=
  BoundedContinuousFunction.arzela_ascoli₂ Y hY A hclosed (fun f x hf ↦ hmaps f hf x) hequi

/-- Every norm-bounded and equicontinuous sequence `(f n)_{n : ℕ}` in `α →ᵇ (Fin M → ℝ)` on a
compact space `α` admits a uniformly convergent subsequence. -/
theorem arzela_ascoli_seq_subseq {α : Type*} [TopologicalSpace α] [CompactSpace α] {M : ℕ}
    (f : ℕ → (α →ᵇ (Fin M → ℝ))) (hbound : ∃ R : ℝ, ∀ n, ‖f n‖ ≤ R)
    (hequi : Equicontinuous (fun n x ↦ f n x)) :
    ∃ (g : α →ᵇ (Fin M → ℝ)) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (f ∘ φ) atTop (𝓝 g) := by
  obtain ⟨R, hR⟩ := hbound
  have hequi_range : Equicontinuous ((↑) : Set.range f → α → (Fin M → ℝ)) := by
    intro x₀
    rw [Metric.equicontinuousAt_iff_pair]
    intro ε hε
    obtain ⟨U, hU_nhds, hU⟩ := (Metric.equicontinuousAt_iff_pair.mp (hequi x₀)) ε hε
    refine ⟨U, hU_nhds, fun x hx x' hx' g ↦ ?_⟩
    obtain ⟨n, hn⟩ := g.2
    simpa [← hn] using hU x hx x' hx' n
  have hcomp_closure : IsCompact (closure (Set.range f)) := by
    refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : Fin M → ℝ) R)
      (isCompact_closedBall (0 : Fin M → ℝ) R) (Set.range f) ?_ hequi_range
    rintro g x ⟨n, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (BoundedContinuousFunction.norm_coe_le_norm (f n) x).trans (hR n)
  obtain ⟨g, -, φ, hφ_mono, hφ_tendsto⟩ :=
    hcomp_closure.tendsto_subseq fun n ↦ subset_closure (Set.mem_range_self n)
  exact ⟨g, φ, hφ_mono, hφ_tendsto⟩

/-- Heine–Borel characterization on `Fin M → ℝ`: a subset `K` is compact if and only if it is
closed and bounded (`IsBoundedSet K`). -/
theorem isCompact_iff_isClosed_and_isBoundedSet_finVec {M : ℕ} (K : Set (Fin M → ℝ)) :
    IsCompact K ↔ IsClosed K ∧ IsBoundedSet K := by
  rw [Metric.isCompact_iff_isClosed_bounded, isBounded_iff_forall_norm_le, isBoundedSet_def]
  refine and_congr_right' ⟨?_, ?_⟩
  · rintro ⟨C, hC⟩
    exact ⟨max C 0, le_max_right C 0, fun x hx ↦ (hC x hx).trans (le_max_left C 0)⟩
  · rintro ⟨L, -, hL⟩
    exact ⟨L, hL⟩

/-- In contrast to finite-dimensional Euclidean spaces, the closed unit ball in
`Set.Icc (0 : ℝ) 1 →ᵇ (Fin 1 → ℝ)` is closed and bounded (`IsBoundedSet`) yet not compact,
showing that equicontinuity cannot be dropped from Arzelà–Ascoli compactness. -/
theorem exists_closed_bounded_not_isCompact_bcf :
    ∃ A : Set (Set.Icc (0 : ℝ) 1 →ᵇ (Fin 1 → ℝ)),
      IsClosed A ∧ IsBoundedSet A ∧ ¬ IsCompact A := by
  let A : Set (Set.Icc (0 : ℝ) 1 →ᵇ (Fin 1 → ℝ)) := Metric.closedBall 0 1
  refine ⟨A, Metric.isClosed_closedBall, ?_, ?_⟩
  · rw [isBoundedSet_def]
    exact ⟨1, zero_le_one, fun f hf ↦ by simpa [A, Metric.mem_closedBall, dist_zero_right] using hf⟩
  · intro hcomp
    let seq : ℕ → (Set.Icc (0 : ℝ) 1 →ᵇ (Fin 1 → ℝ)) := fun n ↦
      BoundedContinuousFunction.ofNormedAddCommGroup
        (fun x : Set.Icc (0 : ℝ) 1 ↦ fun _ : Fin 1 ↦ (x : ℝ) ^ n)
        (continuous_pi fun _ ↦ continuous_subtype_val.pow n) 1
        (fun x ↦ (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg x.2.1 n)]
          exact pow_le_one₀ x.2.1 x.2.2)
    have hmem : ∀ n, seq n ∈ A := fun n ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ zero_le_one _
    obtain ⟨g, -, φ, hφ_mono, hφ_tendsto⟩ := hcomp.tendsto_subseq hmem
    have heval : ∀ x : Set.Icc (0 : ℝ) 1,
        Tendsto (fun k ↦ seq (φ k) x 0) atTop (𝓝 (g x 0)) := fun x ↦
      ((continuous_apply (0 : Fin 1)).comp (continuous_eval_const x)).tendsto g |>.comp hφ_tendsto
    let onePt : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
    have hg_one : g onePt 0 = 1 :=
      tendsto_nhds_unique (heval onePt)
        (by simp [seq, onePt, BoundedContinuousFunction.coe_ofNormedAddCommGroup])
    have hg_lt : ∀ x : Set.Icc (0 : ℝ) 1, (x : ℝ) < 1 → g x 0 = 0 := fun x hx ↦ by
      have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one x.2.1 hx).comp hφ_mono.tendsto_atTop
      exact tendsto_nhds_unique (heval x)
        (by simpa [seq, BoundedContinuousFunction.coe_ofNormedAddCommGroup,
          Function.comp_def] using hpow)
    let xSeq : ℕ → Set.Icc (0 : ℝ) 1 := fun k ↦
      ⟨1 - 1 / ((k : ℝ) + 2),
        ⟨by
          have hk : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
          linarith [div_le_one_of_le₀ hk (by positivity)],
         by
          have hpos : (0 : ℝ) ≤ 1 / ((k : ℝ) + 2) := by positivity
          linarith⟩⟩
    have hxSeq_tendsto : Tendsto xSeq atTop (𝓝 onePt) := by
      rw [tendsto_subtype_rng]
      have hinv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
        refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
          fun k ↦ ?_
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
        ring
      simpa [xSeq, onePt] using tendsto_const_nhds.sub hinv
    have hg_xSeq_tendsto : Tendsto (fun k ↦ g (xSeq k) 0) atTop (𝓝 (g onePt 0)) :=
      ((continuous_apply (0 : Fin 1)).comp g.continuous).tendsto onePt |>.comp hxSeq_tendsto
    have hg_xSeq_zero : ∀ k, g (xSeq k) 0 = 0 := fun k ↦ hg_lt (xSeq k) (by
      change 1 - 1 / ((k : ℝ) + 2) < 1
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      linarith)
    have hg_one_zero : g onePt 0 = 0 :=
      tendsto_nhds_unique hg_xSeq_tendsto (by simp [hg_xSeq_zero])
    linarith

/-! ### Closedness of Monotonic and `L`-Lipschitz Function Sets (Lemma 2) -/

/-- For any domain `X : Set (Fin N → ℝ)` and closed codomain `Y : Set (Fin M → ℝ)`, the subset
of `↥X →ᵇ (Fin M → ℝ)` taking values in `Y` and satisfying componentwise monotonicity on `X` is
closed in the uniform norm topology. -/
theorem isClosed_monotoneBoundedContinuous {N M : ℕ} {X : Set (Fin N → ℝ)}
    {Y : Set (Fin M → ℝ)} (hY : IsClosed Y) :
    IsClosed {f : ↥X →ᵇ (Fin M → ℝ) |
      (∀ x, f x ∈ Y) ∧ IsMonotoneOnSet X (Function.extend Subtype.val ⇑f 0)} := by
  rw [← isSeqClosed_iff_isClosed]
  intro u g hu hutendsto
  have heval : ∀ z : ↥X, Tendsto (fun n ↦ u n z) atTop (𝓝 (g z)) := fun z ↦
    (continuous_eval_const z).tendsto g |>.comp hutendsto
  refine ⟨fun z ↦ hY.mem_of_tendsto (heval z) (Filter.Eventually.of_forall fun n ↦ (hu n).1 z), ?_⟩
  rw [isMonotoneOnSet_def]
  intro x hx y hy hxy i
  rw [Function.extend_val_apply hx, Function.extend_val_apply hy]
  have hmono_n : ∀ n, u n ⟨x, hx⟩ i ≤ u n ⟨y, hy⟩ i := fun n ↦ by
    have hn := (hu n).2
    rw [isMonotoneOnSet_def] at hn
    have hle := hn x hx y hy hxy i
    rwa [Function.extend_val_apply hx, Function.extend_val_apply hy] at hle
  exact le_of_tendsto_of_tendsto
    ((continuous_apply i).tendsto _ |>.comp (heval ⟨x, hx⟩))
    ((continuous_apply i).tendsto _ |>.comp (heval ⟨y, hy⟩))
    (Filter.Eventually.of_forall hmono_n)

/-- For any domain `X : Set (Fin N → ℝ)`, closed codomain `Y : Set (Fin M → ℝ)`, and vector
`L : Fin M → ℝ`, the subset of `↥X →ᵇ (Fin M → ℝ)` taking values in `Y` and satisfying
`L`-Lipschitz continuity on `X` is closed in the uniform norm topology. -/
theorem isClosed_vecLipschitzBoundedContinuous {N M : ℕ} {X : Set (Fin N → ℝ)}
    {Y : Set (Fin M → ℝ)} (hY : IsClosed Y) (L : Fin M → ℝ) :
    IsClosed {f : ↥X →ᵇ (Fin M → ℝ) |
      (∀ x, f x ∈ Y) ∧ IsVecLipschitzOnSet X L (Function.extend Subtype.val ⇑f 0)} := by
  rw [← isSeqClosed_iff_isClosed]
  intro u g hu hutendsto
  have heval : ∀ z : ↥X, Tendsto (fun n ↦ u n z) atTop (𝓝 (g z)) := fun z ↦
    (continuous_eval_const z).tendsto g |>.comp hutendsto
  have hL0 := (hu 0).2
  rw [isVecLipschitzOnSet_def] at hL0
  refine ⟨fun z ↦ hY.mem_of_tendsto (heval z) (Filter.Eventually.of_forall fun n ↦ (hu n).1 z), ?_⟩
  rw [isVecLipschitzOnSet_def]
  refine ⟨hL0.1, fun i x hx y hy ↦ ?_⟩
  rw [Function.extend_val_apply hx, Function.extend_val_apply hy]
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨Nε, hNε⟩ := Metric.tendsto_atTop.mp hutendsto (ε / 2) (half_pos hε)
  have hdist_Nε : dist (u Nε) g < ε / 2 := hNε Nε le_rfl
  have hpt : ∀ z : ↥X, |g z i - u Nε z i| < ε / 2 := fun z ↦
    calc
      |g z i - u Nε z i| = ‖(g z - u Nε z) i‖ := by rw [Pi.sub_apply, Real.norm_eq_abs]
      _ ≤ ‖g z - u Nε z‖ := norm_le_pi_norm (g z - u Nε z) i
      _ = dist (g z) (u Nε z) := (dist_eq_norm (g z) (u Nε z)).symm
      _ ≤ dist g (u Nε) := BoundedContinuousFunction.dist_coe_le_dist z
      _ = dist (u Nε) g := dist_comm g (u Nε)
      _ < ε / 2 := hdist_Nε
  have hLip_Nε : |u Nε ⟨x, hx⟩ i - u Nε ⟨y, hy⟩ i| ≤ L i * euclideanNorm (x - y) := by
    have hn := (hu Nε).2
    rw [isVecLipschitzOnSet_def] at hn
    have hle := hn.2 i x hx y hy
    rwa [Function.extend_val_apply hx, Function.extend_val_apply hy] at hle
  have htri : |g ⟨x, hx⟩ i - g ⟨y, hy⟩ i| ≤
      |g ⟨x, hx⟩ i - u Nε ⟨x, hx⟩ i| + |u Nε ⟨x, hx⟩ i - u Nε ⟨y, hy⟩ i| +
        |g ⟨y, hy⟩ i - u Nε ⟨y, hy⟩ i| :=
    calc
      |g ⟨x, hx⟩ i - g ⟨y, hy⟩ i|
        = |(g ⟨x, hx⟩ i - u Nε ⟨x, hx⟩ i) + (u Nε ⟨x, hx⟩ i - u Nε ⟨y, hy⟩ i) -
            (g ⟨y, hy⟩ i - u Nε ⟨y, hy⟩ i)| := by ring_nf
      _ ≤ |(g ⟨x, hx⟩ i - u Nε ⟨x, hx⟩ i) + (u Nε ⟨x, hx⟩ i - u Nε ⟨y, hy⟩ i)| +
            |g ⟨y, hy⟩ i - u Nε ⟨y, hy⟩ i| := abs_sub _ _
      _ ≤ |g ⟨x, hx⟩ i - u Nε ⟨x, hx⟩ i| + |u Nε ⟨x, hx⟩ i - u Nε ⟨y, hy⟩ i| +
            |g ⟨y, hy⟩ i - u Nε ⟨y, hy⟩ i| := add_le_add (abs_add_le _ _) le_rfl
  linarith [hpt ⟨x, hx⟩, hpt ⟨y, hy⟩]

/-! ### Compactness of the `LIMF` Function Class (Proposition 1) -/

/-- The subset of `↥X →ᵇ (Fin M → ℝ)` consisting of bounded continuous functions mapping `X`
into `Y` that are componentwise monotonic and `L`-Lipschitz on `X`. -/
def limfBoundedContinuousSet {N M : ℕ} (X : Set (Fin N → ℝ)) (Y : Set (Fin M → ℝ))
    (L : Fin M → ℝ) : Set (↥X →ᵇ (Fin M → ℝ)) :=
  {f : ↥X →ᵇ (Fin M → ℝ) |
    (∀ x, f x ∈ Y) ∧
    IsMonotoneOnSet X (Function.extend Subtype.val ⇑f 0) ∧
    IsVecLipschitzOnSet X L (Function.extend Subtype.val ⇑f 0)}

/-- Definitional expansion of `limfBoundedContinuousSet`. -/
theorem limfBoundedContinuousSet_def {N M : ℕ} (X : Set (Fin N → ℝ)) (Y : Set (Fin M → ℝ))
    (L : Fin M → ℝ) :
    limfBoundedContinuousSet X Y L =
      {f : ↥X →ᵇ (Fin M → ℝ) |
        (∀ x, f x ∈ Y) ∧
        IsMonotoneOnSet X (Function.extend Subtype.val ⇑f 0) ∧
        IsVecLipschitzOnSet X L (Function.extend Subtype.val ⇑f 0)} := by
  rfl

/-- Membership characterization for `limfBoundedContinuousSet`. -/
@[simp, grind =]
theorem mem_limfBoundedContinuousSet_iff {N M : ℕ} {X : Set (Fin N → ℝ)}
    {Y : Set (Fin M → ℝ)} {L : Fin M → ℝ} {f : ↥X →ᵇ (Fin M → ℝ)} :
    f ∈ limfBoundedContinuousSet X Y L ↔
      (∀ x, f x ∈ Y) ∧
      IsMonotoneOnSet X (Function.extend Subtype.val ⇑f 0) ∧
      IsVecLipschitzOnSet X L (Function.extend Subtype.val ⇑f 0) := by
  rfl

/-- Membership in `limfBoundedContinuousSet X Y L` is equivalent to mapping `X` into `Y` and
satisfying `IsLIMF X L` for the zero-extended map on `Fin N → ℝ`. -/
theorem mem_limfBoundedContinuousSet_iff_isLIMF {N M : ℕ} {X : Set (Fin N → ℝ)}
    {Y : Set (Fin M → ℝ)} {L : Fin M → ℝ} {f : ↥X →ᵇ (Fin M → ℝ)} :
    f ∈ limfBoundedContinuousSet X Y L ↔
      (∀ x, f x ∈ Y) ∧ IsLIMF X L (Function.extend Subtype.val ⇑f 0) := by
  rw [mem_limfBoundedContinuousSet_iff, isLIMF_def]
  have hcont : ContinuousOn (Function.extend Subtype.val ⇑f 0) X := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact f.continuous.congr fun x ↦ (Subtype.coe_injective.extend_apply ⇑f 0 x).symm
  exact and_congr_right' ⟨fun h ↦ ⟨hcont, h⟩, fun h ↦ h.2⟩

/-- Decomposition of `limfBoundedContinuousSet X Y L` as the intersection of the monotonic and
`L`-Lipschitz subsets of `↥X →ᵇ (Fin M → ℝ)`. -/
theorem limfBoundedContinuousSet_eq_inter {N M : ℕ} (X : Set (Fin N → ℝ))
    (Y : Set (Fin M → ℝ)) (L : Fin M → ℝ) :
    limfBoundedContinuousSet X Y L =
      {f : ↥X →ᵇ (Fin M → ℝ) |
        (∀ x, f x ∈ Y) ∧ IsMonotoneOnSet X (Function.extend Subtype.val ⇑f 0)} ∩
      {f : ↥X →ᵇ (Fin M → ℝ) |
        (∀ x, f x ∈ Y) ∧ IsVecLipschitzOnSet X L (Function.extend Subtype.val ⇑f 0)} := by
  ext f
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, ⟨h1, h3⟩⟩, fun ⟨⟨h1, h2⟩, ⟨_, h3⟩⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- When `Y` is closed, `limfBoundedContinuousSet X Y L` is closed in `↥X →ᵇ (Fin M → ℝ)`. -/
theorem isClosed_limfBoundedContinuousSet {N M : ℕ} {X : Set (Fin N → ℝ)}
    {Y : Set (Fin M → ℝ)} (hY : IsClosed Y) (L : Fin M → ℝ) :
    IsClosed (limfBoundedContinuousSet X Y L) := by
  rw [limfBoundedContinuousSet_eq_inter]
  exact (isClosed_monotoneBoundedContinuous hY).inter
    (isClosed_vecLipschitzBoundedContinuous hY L)

/-- Every `limfBoundedContinuousSet X Y L` is equicontinuous in `↥X →ᵇ (Fin M → ℝ)`. -/
theorem equicontinuous_limfBoundedContinuousSet {N M : ℕ} (X : Set (Fin N → ℝ))
    (Y : Set (Fin M → ℝ)) (L : Fin M → ℝ) :
    Equicontinuous ((↑) : limfBoundedContinuousSet X Y L → ↥X → (Fin M → ℝ)) := by
  let F : Set (↥X → (Fin M → ℝ)) :=
    (fun f : ↥X →ᵇ (Fin M → ℝ) ↦ (f : ↥X → (Fin M → ℝ))) '' limfBoundedContinuousSet X Y L
  have hF : Equicontinuous ((↑) : F → ↥X → (Fin M → ℝ)) := by
    refine equicontinuous_of_isVecLipschitzOnSet (L := L) ?_
    rintro _ ⟨f, hf, rfl⟩
    exact (mem_limfBoundedContinuousSet_iff.mp hf).2.2
  exact hF.comp fun (g : limfBoundedContinuousSet X Y L) ↦
    ⟨(g.1 : ↥X → (Fin M → ℝ)), ⟨g.1, g.2, rfl⟩⟩

/-- Every bounded continuous function mapping into `net.feasibleLoadSet` has uniform norm at
most `1`. -/
theorem norm_le_one_of_mapsTo_feasibleLoadSet {M N : ℕ} (net : LoadCouplingNetwork M N)
    {X : Set (Fin N → ℝ)} {f : ↥X →ᵇ (Fin M → ℝ)}
    (hf : ∀ x : ↥X, f x ∈ net.feasibleLoadSet) :
    ‖f‖ ≤ 1 := by
  refine (BoundedContinuousFunction.norm_le zero_le_one).mpr fun x ↦ ?_
  have hx := hf x
  rw [LoadCouplingNetwork.feasibleLoadSet_def] at hx
  rcases hx with ⟨hpos, _, _, -, -, hle1⟩
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (hpos i).le]
  exact hle1 i

/-- For any domain `X` and vector `L`, `limfBoundedContinuousSet X net.feasibleLoadSet L` is
bounded in the uniform norm (`IsBoundedSet`). -/
theorem isBoundedSet_limfBoundedContinuousSet_feasibleLoadSet {M N : ℕ}
    (net : LoadCouplingNetwork M N) (X : Set (Fin N → ℝ)) (L : Fin M → ℝ) :
    IsBoundedSet (limfBoundedContinuousSet X net.feasibleLoadSet L) := by
  rw [isBoundedSet_def]
  exact ⟨1, zero_le_one, fun f hf ↦
    norm_le_one_of_mapsTo_feasibleLoadSet net (mem_limfBoundedContinuousSet_iff.mp hf).1⟩

/-- Whenever `X : Set (Fin N → ℝ)` and `Y : Set (Fin M → ℝ)` are compact, the `LIMF` function
class `limfBoundedContinuousSet X Y L` is compact in `↥X →ᵇ (Fin M → ℝ)`. -/
theorem isCompact_limfBoundedContinuousSet {N M : ℕ} {X : Set (Fin N → ℝ)}
    {Y : Set (Fin M → ℝ)} (hX : IsCompact X) (hY : IsCompact Y) (L : Fin M → ℝ) :
    IsCompact (limfBoundedContinuousSet X Y L) := by
  have : CompactSpace ↥X := isCompact_iff_compactSpace.mp hX
  exact arzela_ascoli_compact_of_mapsTo_compact hY
    (isClosed_limfBoundedContinuousSet hY.isClosed L)
    (fun _ hf x ↦ (mem_limfBoundedContinuousSet_iff.mp hf).1 x)
    (equicontinuous_limfBoundedContinuousSet X Y L)

/-- Whenever `X : Set (Fin N → ℝ)` and `Y : Set (Fin M → ℝ)` are compact, the `LIMF` function
class `limfBoundedContinuousSet X Y L` is sequentially compact (`IsSeqCompactSet`). -/
theorem isSeqCompactSet_limfBoundedContinuousSet {N M : ℕ} {X : Set (Fin N → ℝ)}
    {Y : Set (Fin M → ℝ)} (hX : IsCompact X) (hY : IsCompact Y) (L : Fin M → ℝ) :
    IsSeqCompactSet (limfBoundedContinuousSet X Y L) := by
  rw [isSeqCompactSet_def]
  intro u hu
  exact (isCompact_limfBoundedContinuousSet hX hY L).tendsto_subseq hu

/-- Non-vacuity witness: on the two-dimensional box `X = [1, 2]^2` with target `Y = [0, 1]^2`
and Lipschitz vector `L = (1/2, 1/2)`, `limfBoundedContinuousSet X Y L` is compact and contains
distinct non-constant monotone `L`-Lipschitz maps. -/
theorem exists_nontrivial_mem_limfBoundedContinuousSet :
    let X : Set (Fin 2 → ℝ) := Set.Icc (fun _ ↦ (1 : ℝ)) (fun _ ↦ 2)
    let Y : Set (Fin 2 → ℝ) := Set.Icc (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1)
    let L : Fin 2 → ℝ := fun _ ↦ 1 / 2
    IsCompact (limfBoundedContinuousSet X Y L) ∧
      ∃ f₁ ∈ limfBoundedContinuousSet X Y L, ∃ f₂ ∈ limfBoundedContinuousSet X Y L,
        f₁ ≠ f₂ ∧ ∃ x y : ↥X, f₁ x ≠ f₁ y := by
  intro X Y L
  have hX : IsCompact X := isCompact_Icc
  have hY : IsCompact Y := isCompact_Icc
  have : CompactSpace ↥X := isCompact_iff_compactSpace.mp hX
  let mkLinear : ℝ → (↥X →ᵇ (Fin 2 → ℝ)) := fun c ↦
    BoundedContinuousFunction.mkOfCompact
      (ContinuousMap.mk (fun (x : ↥X) (i : Fin 2) ↦ c * ((x : Fin 2 → ℝ) i - 1))
        (continuous_pi fun i ↦ continuous_const.mul
          (((continuous_apply i).comp continuous_subtype_val).sub continuous_const)))
  have hmem : ∀ c : ℝ, 0 ≤ c → c ≤ 1 / 2 → mkLinear c ∈ limfBoundedContinuousSet X Y L := by
    intro c hc0 hc1
    rw [mem_limfBoundedContinuousSet_iff]
    refine ⟨fun x ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩, ?_, ?_⟩
    · simp only [mkLinear, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk]
      exact mul_nonneg hc0 (sub_nonneg.mpr (x.2.1 i))
    · simp only [mkLinear, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk]
      nlinarith [x.2.1 i, x.2.2 i]
    · rw [isMonotoneOnSet_def]
      intro x hx y hy hxy i
      rw [Function.extend_val_apply hx, Function.extend_val_apply hy]
      simp only [mkLinear, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hxy i) 1) hc0
    · rw [isVecLipschitzOnSet_def]
      refine ⟨fun _ ↦ by norm_num [L], fun i x hx y hy ↦ ?_⟩
      rw [Function.extend_val_apply hx, Function.extend_val_apply hy]
      simp only [mkLinear, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk]
      have hsub : c * (x i - 1) - c * (y i - 1) = c * (x i - y i) := by ring
      rw [hsub, abs_mul, abs_of_nonneg hc0]
      have h1 : |x i - y i| ≤ ‖x - y‖ := by
        simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (x - y) i
      have hcoord : |x i - y i| ≤ euclideanNorm (x - y) :=
        h1.trans (supNorm_le_euclideanNorm (x - y))
      calc
        c * |x i - y i| ≤ (1 / 2 : ℝ) * |x i - y i| :=
          mul_le_mul_of_nonneg_right hc1 (abs_nonneg _)
        _ ≤ L i * euclideanNorm (x - y) := by
          have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
          simpa [L] using mul_le_mul_of_nonneg_left hcoord hhalf
  refine ⟨isCompact_limfBoundedContinuousSet hX hY L,
    mkLinear (1 / 2), hmem (1 / 2) (by norm_num) le_rfl,
    mkLinear (1 / 4), hmem (1 / 4) (by norm_num) (by norm_num), ?_, ?_⟩
  · intro heq
    let pt2 : ↥X := ⟨fun _ ↦ 2, ⟨fun _ ↦ by norm_num, fun _ ↦ le_rfl⟩⟩
    have hval : mkLinear (1 / 2) pt2 0 = mkLinear (1 / 4) pt2 0 := by rw [heq]
    simp only [pt2, mkLinear, BoundedContinuousFunction.mkOfCompact_apply,
      ContinuousMap.coe_mk] at hval
    norm_num at hval
  · let pt1 : ↥X := ⟨fun _ ↦ 1, ⟨fun _ ↦ le_rfl, fun _ ↦ by norm_num⟩⟩
    let pt2 : ↥X := ⟨fun _ ↦ 2, ⟨fun _ ↦ by norm_num, fun _ ↦ le_rfl⟩⟩
    refine ⟨pt1, pt2, fun heq ↦ ?_⟩
    have hval : mkLinear (1 / 2) pt1 0 = mkLinear (1 / 2) pt2 0 := congr_fun heq 0
    simp only [pt1, pt2, mkLinear, BoundedContinuousFunction.mkOfCompact_apply,
      ContinuousMap.coe_mk] at hval
    norm_num at hval

end Papers.arxiv_2103_11467
