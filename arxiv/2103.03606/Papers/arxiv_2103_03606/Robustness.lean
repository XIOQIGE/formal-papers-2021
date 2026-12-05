module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kilian Fatras, Thibault Séjourné, Nicolas
   Courty, Rémi Flamary, "Unbalanced minibatch Optimal Transport; applications to Domain
   Adaptation", arXiv:2103.03606 (v1), https://arxiv.org/abs/2103.03606. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Resampling.Subsampling
public import Papers.arxiv_2103_03606.Defs

import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Basic Minibatch Properties (Propositions 1 and 2, `arXiv:2103.03606v1`)

This module formalizes Section 4.1 (`minibatch.tex:11-58`) and Appendix A.2 (`appendix.tex:64-97`)
of Fatras, Séjourné, Courty, and Flamary, *Unbalanced minibatch Optimal Transport; applications to
Domain Adaptation* (`arXiv:2103.03606v1`):

## Main declarations

1. **Proposition 1 — Positivity, symmetry, unbiasedness, and non-definiteness**:
   - Kernel-level positivity (`completeMinibatchKernel_nonneg`, `incompleteMinibatchKernel_nonneg`,
     `expectedMinibatchKernel_nonneg`), symmetry (`completeMinibatchKernel_symm`,
     `expectedMinibatchKernel_symm`), and unbiasedness
     (`completeMinibatchKernel_eq_orderedUStatistic`,
     `integral_completeMinibatchKernel_eq_expectedMinibatchKernel`,
     `average_incompleteMinibatchKernel_eq_completeMinibatchKernel`).
   - Single-matrix OT/UOT specializations (`completeMinibatchOT_nonneg`,
     `incompleteMinibatchOT_nonneg`, `expectedMinibatchOT_nonneg`,
     `completeMinibatchOT_uotValue_nonneg`, `incompleteMinibatchOT_uotValue_nonneg`,
     `expectedMinibatchOT_uotValue_nonneg`, `completeMinibatchOT_symm`, `expectedMinibatchOT_symm`,
     `completeMinibatchOT_uotValue_symm`, `expectedMinibatchOT_uotValue_symm`,
     `completeMinibatchOT_eq_orderedUStatistic`,
     `integral_completeMinibatchOT_eq_expectedMinibatchOT`,
     `average_incompleteMinibatchOT_eq_completeMinibatchOT`).
   - Unbalanced Sinkhorn Divergence specializations (`minibatchSinkhornKernel_symm`,
     `completeMinibatchSinkhorn_symm`, `expectedMinibatchSinkhorn_symm`,
     `integral_completeMinibatchSinkhorn_eq_expectedMinibatchSinkhorn`,
     `average_incompleteMinibatchSinkhorn_eq_completeMinibatchSinkhorn`).
   - Plan unbiasedness (`average_incompleteMinibatchPlan_eq_averagedMinibatchPlan`),
     non-definiteness for $1 \le m < n$ (`completeMinibatchOT_uotValue_self_pos`,
     `completeMinibatchOT_uotValue_klFun_self_pos`,
     `completeMinibatchOT_uotValue_tvGenerator_self_pos`,
     `completeMinibatchOT_self_pos_fin3_witness`),
     and degenerate-generator counterexample (`hingeGenerator`,
     `completeMinibatchOT_self_eq_zero_hinge_counterexample`).
2. **Proposition 2 — Combinatorial averaging of lifted minibatch weights**:
   - Tuple-incidence counting (`sum_selectionMatrix_all_embeddings_mul_eq`,
     `card_embedding_mem_range_mul_eq`) and exact recovery of $\mathbf{u}_n(m_{\mathbf{a}})$ from
     averaged lifted minibatch weights (`average_indicator_scaledUniformWeight_eq`,
     `average_lifted_scaledUniformWeight_eq`, `averagedMinibatchPlan_leftMarginal_eq`,
     `averagedMinibatchPlan_rightMarginal_eq`).

## Source correspondence

- Proposition 1 (`minibatch.tex:55-57`, `appendix.tex:65-71`): Section 1 declarations above.
- Proposition 2 (`\label{app:num_i_all_tup}`, `minibatch.tex:28-30`, `appendix.tex:74-97`):
  Section 2 declarations above.

## Formalization notes

1. In Proposition 1 (`minibatch.tex:57`, `appendix.tex:65-71`) of `arXiv:2103.03606v1`, the
   standing hypotheses on the Csiszár generator $\phi$ (`appendix.tex:104`: convex, nonnegative,
   lower-semicontinuous, $\phi(1) = 0$) omit strict minimum at $1$ ($\phi(t) = 0 \implies t = 1$
   when $\varepsilon = 0$), allowing degenerate generators such as $\phi(t) = \max(0, t - 1)$
   for which $\phi(0) = 0$, $\phi'_\infty = 1 > 0$, and $\mathrm{OT}_\phi^{\tau, 0} = 0$
   identically for every nonnegative cost matrix. Theorem
   `completeMinibatchOT_self_eq_zero_hinge_counterexample` exhibits this counterexample, and Theorem
   `completeMinibatchOT_uotValue_self_pos` proves the repaired statement under either $\tau > 0$
   with $\phi(t) = 0 \implies t = 1$ or $\varepsilon > 0$.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Matrix Topology

namespace Papers.arxiv_2103_03606

/-! ### 1. Proposition 1: Positivity, Symmetry, Unbiasedness, and Non-Definiteness -/

/-- Positivity of `completeMinibatchKernel` for $K \ge 0$ (`appendix.tex:65-70`). -/
theorem completeMinibatchKernel_nonneg {m n : ℕ} {α β : Type*}
    {K : (Fin m → α) → (Fin m → β) → ℝ} (hK : ∀ xm ym, 0 ≤ K xm ym)
    (X : Fin n → α) (Y : Fin n → β) : 0 ≤ completeMinibatchKernel K X Y := by
  rw [completeMinibatchKernel_def]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hK _ _)

/-- Positivity of `incompleteMinibatchKernel` for $K \ge 0$ (`appendix.tex:65-70`). -/
theorem incompleteMinibatchKernel_nonneg {m n k : ℕ} {α β : Type*}
    {K : (Fin m → α) → (Fin m → β) → ℝ} (hK : ∀ xm ym, 0 ≤ K xm ym)
    (X : Fin n → α) (Y : Fin n → β) (D : Fin k → MinibatchIndexPair m n) :
    0 ≤ incompleteMinibatchKernel K X Y D := by
  rw [incompleteMinibatchKernel_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ hK _ _)

/-- Positivity of `expectedMinibatchKernel` for $K \ge 0$ (`appendix.tex:65-70`). -/
theorem expectedMinibatchKernel_nonneg {m : ℕ} {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    {K : (Fin m → α) → (Fin m → β) → ℝ} (hK : ∀ xm ym, 0 ≤ K xm ym)
    (μ : Measure α) (ν : Measure β) : 0 ≤ expectedMinibatchKernel K μ ν := by
  rw [expectedMinibatchKernel_def]; exact integral_nonneg fun p ↦ hK p.1 p.2

/-- Symmetry of `completeMinibatchKernel` for $K(x_m, y_m) = K(y_m, x_m)$ (`appendix.tex:65-70`). -/
theorem completeMinibatchKernel_symm {m n : ℕ} {α : Type*}
    {K : (Fin m → α) → (Fin m → α) → ℝ} (hK : ∀ xm ym, K xm ym = K ym xm) (X Y : Fin n → α) :
    completeMinibatchKernel K X Y = completeMinibatchKernel K Y X := by
  rw [completeMinibatchKernel_def, completeMinibatchKernel_def, Finset.sum_comm]
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ hK _ _)

/-- Symmetry of `expectedMinibatchKernel` for $K(x_m, y_m) = K(y_m, x_m)$ (`appendix.tex:65-70`). -/
theorem expectedMinibatchKernel_symm {m : ℕ} {α : Type*} [MeasurableSpace α]
    {K : (Fin m → α) → (Fin m → α) → ℝ} (hK : ∀ xm ym, K xm ym = K ym xm)
    (μ ν : Measure α) [SigmaFinite μ] [SigmaFinite ν] :
    expectedMinibatchKernel K μ ν = expectedMinibatchKernel K ν μ := by
  rw [expectedMinibatchKernel_def, expectedMinibatchKernel_def,
    ← integral_prod_swap (fun p : (Fin m → α) × (Fin m → α) ↦ K p.1 p.2)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ hK p.2 p.1)

/-- Representation of `completeMinibatchKernel` via nested `ProbabilityTheory.orderedUStatistic`. -/
theorem completeMinibatchKernel_eq_orderedUStatistic {m n : ℕ} {α β : Type*}
    (K : (Fin m → α) → (Fin m → β) → ℝ) (X : Fin n → α) (Y : Fin n → β) :
    completeMinibatchKernel K X Y =
      ProbabilityTheory.orderedUStatistic
        (fun xm : Fin m → α ↦
          ProbabilityTheory.orderedUStatistic (fun ym : Fin m → β ↦ K xm ym) Y) X := by
  rw [completeMinibatchKernel_def]
  simp only [ProbabilityTheory.orderedUStatistic_def, smul_eq_mul, ← Finset.mul_sum, sq,
    mul_inv_rev, ← mul_assoc]; rfl

/-- Unbiasedness of `completeMinibatchKernel` under $X \sim \mu^{\otimes n}$ and
$Y \sim \nu^{\otimes n}$ (`minibatch.tex:55-57`, `appendix.tex:65-71`). -/
theorem integral_completeMinibatchKernel_eq_expectedMinibatchKernel {m n : ℕ} {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hne : Nonempty (Fin m ↪ Fin n)) (K : (Fin m → α) → (Fin m → β) → ℝ)
    (hint : Integrable (fun p : (Fin m → α) × (Fin m → β) ↦ K p.1 p.2)
      ((Measure.pi fun _ : Fin m ↦ μ).prod (Measure.pi fun _ : Fin m ↦ ν))) :
    (∫ p : (Fin n → α) × (Fin n → β), completeMinibatchKernel K p.1 p.2
      ∂((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν))) =
      expectedMinibatchKernel K μ ν := by
  obtain ⟨e₀⟩ := hne
  set μn := Measure.pi fun _ : Fin n ↦ μ; set νn := Measure.pi fun _ : Fin n ↦ ν
  have hcard_ne : (Fintype.card (Fin m ↪ Fin n) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨e₀⟩)).ne'
  have hmp : ∀ I J : Fin m ↪ Fin n, MeasurePreserving
      (fun p : (Fin n → α) × (Fin n → β) ↦ (extractMinibatch p.1 I, extractMinibatch p.2 J))
      (μn.prod νn) ((Measure.pi fun _ : Fin m ↦ μ).prod (Measure.pi fun _ : Fin m ↦ ν)) :=
    fun I J ↦ (TauCeti.measurePreserving_pi_comp_embedding (fun _ ↦ μ) I).prod
      (TauCeti.measurePreserving_pi_comp_embedding (fun _ ↦ ν) J)
  have hint_IJ : ∀ I J, Integrable (fun p : (Fin n → α) × (Fin n → β) ↦
      K (extractMinibatch p.1 I) (extractMinibatch p.2 J)) (μn.prod νn) := fun I J ↦
    (hmp I J).integrable_comp_of_integrable hint
  have hInt_IJ : ∀ I J, (∫ p : (Fin n → α) × (Fin n → β),
      K (extractMinibatch p.1 I) (extractMinibatch p.2 J) ∂(μn.prod νn)) =
      expectedMinibatchKernel K μ ν := fun I J ↦
    (integral_map (hmp I J).measurable.aemeasurable
      (by rw [(hmp I J).map_eq]; exact hint.aestronglyMeasurable)).symm.trans
      (by rw [(hmp I J).map_eq, ← expectedMinibatchKernel_def])
  simp_rw [completeMinibatchKernel_def]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun I _ ↦
    integrable_finsetSum Finset.univ fun J _ ↦ hint_IJ I J]
  simp_rw [fun I ↦ integral_finsetSum Finset.univ (fun J _ ↦ hint_IJ I J), hInt_IJ,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hcard_ne]

private lemma average_pi_fin_eq {k : ℕ} (hk : 0 < k) {Ω : Type*} [Fintype Ω] (g : Ω → ℝ) :
    (Fintype.card (Fin k → Ω) : ℝ)⁻¹ * (∑ D : Fin k → Ω, (k : ℝ)⁻¹ * ∑ r : Fin k, g (D r)) =
      (Fintype.card Ω : ℝ)⁻¹ * ∑ p : Ω, g p := by
  have hsum_eval : ∀ r : Fin k,
      (∑ D : Fin k → Ω, g (D r)) = ((Fintype.card Ω : ℝ) ^ (k - 1)) * ∑ p : Ω, g p := fun r ↦ by
    let e := Equiv.piSplitAt r (fun _ : Fin k ↦ Ω)
    rw [← Equiv.sum_comp e.symm (fun D ↦ g (D r))]
    simp_rw [show ∀ q : Ω × ({j : Fin k // j ≠ r} → Ω), e.symm q r = q.1 from fun q ↦ by simp [e]]
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    have huniq : Unique {j : Fin k // j = r} := ⟨⟨⟨r, rfl⟩⟩, fun ⟨_, hj⟩ ↦ Subtype.ext hj⟩
    rw [Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_fin,
      @Fintype.card_unique _ huniq _, Nat.cast_pow]
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h0 | hpos
  · rw [Fintype.card_fun, h0, Fintype.card_fin, zero_pow hk.ne']; simp
  · set M : ℝ := (Fintype.card Ω : ℝ)
    have hM_ne : M ≠ 0 := (Nat.cast_pos.mpr hpos).ne'; have hk_ne : (k : ℝ) ≠ 0 := by positivity
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [hsum_eval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    change (M ^ k)⁻¹ * ((k : ℝ)⁻¹ * ((k : ℝ) * (M ^ (k - 1) * ∑ p : Ω, g p))) = M⁻¹ * ∑ p : Ω, g p
    rw [show M ^ k = M * M ^ (k - 1) from by rw [← pow_succ', Nat.sub_add_cancel hk]]
    field_simp [hk_ne, hM_ne, pow_ne_zero (k - 1) hM_ne]

/-- Conditional unbiasedness of `incompleteMinibatchKernel`: averaging over all $k$-tuples $D$ of
minibatch index pairs yields `completeMinibatchKernel K X Y` (`minibatch.tex:55-57`). -/
theorem average_incompleteMinibatchKernel_eq_completeMinibatchKernel {m n k : ℕ} (hk : 0 < k)
    {α β : Type*} (K : (Fin m → α) → (Fin m → β) → ℝ) (X : Fin n → α) (Y : Fin n → β) :
    (Fintype.card (Fin k → MinibatchIndexPair m n) : ℝ)⁻¹ *
      (∑ D : Fin k → MinibatchIndexPair m n, incompleteMinibatchKernel K X Y D) =
      completeMinibatchKernel K X Y := by
  simp_rw [incompleteMinibatchKernel_def]
  rw [average_pi_fin_eq hk (fun p : MinibatchIndexPair m n ↦
    K (extractMinibatch X p.fst) (extractMinibatch Y p.snd)),
    ← Equiv.sum_comp (MinibatchIndexPair.equivProd m n).symm
      (fun p : MinibatchIndexPair m n ↦ K (extractMinibatch X p.fst) (extractMinibatch Y p.snd)),
    Fintype.sum_prod_type, card_minibatchIndexPair m n, Nat.cast_pow, completeMinibatchKernel_def]
  rfl

/-- Non-definiteness criterion for `completeMinibatchKernel` (`appendix.tex:66-70`). -/
private theorem completeMinibatchKernel_self_pos_of_exists_offDiag {m n : ℕ} {α : Type*}
    {K : (Fin m → α) → (Fin m → α) → ℝ} {X : Fin n → α}
    (hnonneg : ∀ I J : Fin m ↪ Fin n, 0 ≤ K (extractMinibatch X I) (extractMinibatch X J))
    (hex : ∃ I₁ I₂ : Fin m ↪ Fin n, 0 < K (extractMinibatch X I₁) (extractMinibatch X I₂)) :
    0 < completeMinibatchKernel K X X := by
  obtain ⟨I₁, I₂, hpos⟩ := hex
  have hcard_pos : 0 < (Fintype.card (Fin m ↪ Fin n) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨I₁⟩)
  rw [completeMinibatchKernel_def]
  exact mul_pos (by positivity)
    (Finset.sum_pos' (fun I _ ↦ Finset.sum_nonneg fun J _ ↦ hnonneg I J)
      ⟨I₁, Finset.mem_univ _,
        Finset.sum_pos' (fun J _ ↦ hnonneg I₁ J) ⟨I₂, Finset.mem_univ _, hpos⟩⟩)

/-- Positivity of `completeMinibatchOT` when $h(\mathbf{u}_m, \mathbf{u}_m, C) \ge 0$ for $C \ge 0$
and $c \ge 0$ (`appendix.tex:65-70`). -/
theorem completeMinibatchOT_nonneg {m n : ℕ} {α β : Type*}
    {h : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ → ℝ} {c : α → β → ℝ}
    (hh : ∀ C : Matrix (Fin m) (Fin m) ℝ, (∀ i j, 0 ≤ C i j) →
      0 ≤ h (uniformWeight m) (uniformWeight m) C)
    (hc : ∀ x y, 0 ≤ c x y) (X : Fin n → α) (Y : Fin n → β) :
    0 ≤ completeMinibatchOT h c X Y :=
  completeMinibatchKernel_nonneg (fun xm ym ↦ hh _ fun i j ↦ hc (xm i) (ym j)) X Y

/-- Positivity of `incompleteMinibatchOT` when $h(\mathbf{u}_m, \mathbf{u}_m, C) \ge 0$ for
$C \ge 0$ and $c \ge 0$ (`appendix.tex:65-70`). -/
theorem incompleteMinibatchOT_nonneg {m n k : ℕ} {α β : Type*}
    {h : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ → ℝ} {c : α → β → ℝ}
    (hh : ∀ C : Matrix (Fin m) (Fin m) ℝ, (∀ i j, 0 ≤ C i j) →
      0 ≤ h (uniformWeight m) (uniformWeight m) C)
    (hc : ∀ x y, 0 ≤ c x y) (X : Fin n → α) (Y : Fin n → β)
    (D : Fin k → MinibatchIndexPair m n) :
    0 ≤ incompleteMinibatchOT h c X Y D :=
  incompleteMinibatchKernel_nonneg (fun xm ym ↦ hh _ fun i j ↦ hc (xm i) (ym j)) X Y D

/-- Positivity of `expectedMinibatchOT` when $h(\mathbf{u}_m, \mathbf{u}_m, C) \ge 0$ for $C \ge 0$
and $c \ge 0$ (`appendix.tex:65-70`). -/
theorem expectedMinibatchOT_nonneg {m : ℕ} {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    {h : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ → ℝ} {c : α → β → ℝ}
    (hh : ∀ C : Matrix (Fin m) (Fin m) ℝ, (∀ i j, 0 ≤ C i j) →
      0 ≤ h (uniformWeight m) (uniformWeight m) C)
    (hc : ∀ x y, 0 ≤ c x y) (μ : Measure α) (ν : Measure β) :
    0 ≤ expectedMinibatchOT h c μ ν :=
  expectedMinibatchKernel_nonneg (fun xm ym ↦ hh _ fun i j ↦ hc (xm i) (ym j)) μ ν

/-- Positivity of `completeMinibatchOT` specialized to `uotValue φ τ ε` (`appendix.tex:65-70`). -/
theorem completeMinibatchOT_uotValue_nonneg (m : ℕ) {n : ℕ} {α β : Type*}
    {φ : ℝ → ℝ} {τ ε : ℝ} (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    {c : α → β → ℝ} (hc : ∀ x y, 0 ≤ c x y) (X : Fin n → α) (Y : Fin n → β) :
    0 ≤ completeMinibatchOT (m := m) (uotValue φ τ ε) c X Y :=
  completeMinibatchOT_nonneg
    (fun _ hC ↦ hφ.uotValue_nonneg hτ hε (uniformWeight_nonneg m) (uniformWeight_nonneg m) hC)
    hc X Y

/-- Positivity of `incompleteMinibatchOT` specialized to `uotValue φ τ ε` (`appendix.tex:65-70`). -/
theorem incompleteMinibatchOT_uotValue_nonneg (m : ℕ) {n k : ℕ} {α β : Type*}
    {φ : ℝ → ℝ} {τ ε : ℝ} (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    {c : α → β → ℝ} (hc : ∀ x y, 0 ≤ c x y) (X : Fin n → α) (Y : Fin n → β)
    (D : Fin k → MinibatchIndexPair m n) :
    0 ≤ incompleteMinibatchOT (m := m) (uotValue φ τ ε) c X Y D :=
  incompleteMinibatchOT_nonneg
    (fun _ hC ↦ hφ.uotValue_nonneg hτ hε (uniformWeight_nonneg m) (uniformWeight_nonneg m) hC)
    hc X Y D

/-- Positivity of `expectedMinibatchOT` specialized to `uotValue φ τ ε` (`appendix.tex:65-70`). -/
theorem expectedMinibatchOT_uotValue_nonneg (m : ℕ) {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    {φ : ℝ → ℝ} {τ ε : ℝ} (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    {c : α → β → ℝ} (hc : ∀ x y, 0 ≤ c x y) (μ : Measure α) (ν : Measure β) :
    0 ≤ expectedMinibatchOT (m := m) (uotValue φ τ ε) c μ ν :=
  expectedMinibatchOT_nonneg
    (fun _ hC ↦ hφ.uotValue_nonneg hτ hε (uniformWeight_nonneg m) (uniformWeight_nonneg m) hC)
    hc μ ν

/-- Symmetry of `completeMinibatchOT` for transpose-invariant $h$ and symmetric $c$
(`appendix.tex:65-70`). -/
theorem completeMinibatchOT_symm {m n : ℕ} {α : Type*}
    {h : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ → ℝ} {c : α → α → ℝ}
    (hh : ∀ C : Matrix (Fin m) (Fin m) ℝ,
      h (uniformWeight m) (uniformWeight m) C.transpose = h (uniformWeight m) (uniformWeight m) C)
    (hc : ∀ x y, c x y = c y x) (X Y : Fin n → α) :
    completeMinibatchOT h c X Y = completeMinibatchOT h c Y X :=
  completeMinibatchKernel_symm
    (fun xm ym ↦ by rw [← groundCostMatrix_transpose_of_symm hc ym xm, hh]) X Y

/-- Symmetry of `expectedMinibatchOT` for transpose-invariant $h$ and symmetric $c$
(`appendix.tex:65-70`). -/
theorem expectedMinibatchOT_symm {m : ℕ} {α : Type*} [MeasurableSpace α]
    {h : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ → ℝ} {c : α → α → ℝ}
    (hh : ∀ C : Matrix (Fin m) (Fin m) ℝ,
      h (uniformWeight m) (uniformWeight m) C.transpose = h (uniformWeight m) (uniformWeight m) C)
    (hc : ∀ x y, c x y = c y x) (μ ν : Measure α) [SigmaFinite μ] [SigmaFinite ν] :
    expectedMinibatchOT h c μ ν = expectedMinibatchOT h c ν μ :=
  expectedMinibatchKernel_symm
    (fun xm ym ↦ by rw [← groundCostMatrix_transpose_of_symm hc ym xm, hh]) μ ν

/-- Symmetry of `completeMinibatchOT` specialized to `uotValue φ τ ε` (`appendix.tex:65-70`). -/
theorem completeMinibatchOT_uotValue_symm (m : ℕ) {n : ℕ} {α : Type*}
    (φ : ℝ → ℝ) (τ ε : ℝ) {c : α → α → ℝ} (hc : ∀ x y, c x y = c y x) (X Y : Fin n → α) :
    completeMinibatchOT (m := m) (uotValue φ τ ε) c X Y =
      completeMinibatchOT (m := m) (uotValue φ τ ε) c Y X :=
  completeMinibatchOT_symm (fun C ↦ uotValue_transpose_symm φ τ ε _ _ C) hc X Y

/-- Symmetry of `expectedMinibatchOT` specialized to `uotValue φ τ ε` (`appendix.tex:65-70`). -/
theorem expectedMinibatchOT_uotValue_symm (m : ℕ) {α : Type*} [MeasurableSpace α]
    (φ : ℝ → ℝ) (τ ε : ℝ) {c : α → α → ℝ} (hc : ∀ x y, c x y = c y x)
    (μ ν : Measure α) [SigmaFinite μ] [SigmaFinite ν] :
    expectedMinibatchOT (m := m) (uotValue φ τ ε) c μ ν =
      expectedMinibatchOT (m := m) (uotValue φ τ ε) c ν μ :=
  expectedMinibatchOT_symm (fun C ↦ uotValue_transpose_symm φ τ ε _ _ C) hc μ ν

/-- Representation of `completeMinibatchOT` via nested `ProbabilityTheory.orderedUStatistic`. -/
theorem completeMinibatchOT_eq_orderedUStatistic {m n : ℕ} {α β : Type*}
    (h : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ → ℝ)
    (c : α → β → ℝ) (X : Fin n → α) (Y : Fin n → β) :
    completeMinibatchOT h c X Y =
      ProbabilityTheory.orderedUStatistic
        (fun x : Fin m → α ↦
          ProbabilityTheory.orderedUStatistic
            (fun y : Fin m → β ↦
              h (uniformWeight m) (uniformWeight m) (groundCostMatrix c x y)) Y) X :=
  completeMinibatchKernel_eq_orderedUStatistic _ X Y

/-- Unbiasedness of `completeMinibatchOT` under $X \sim \mu^{\otimes n}$ and
$Y \sim \nu^{\otimes n}$ (`minibatch.tex:55-57`, `appendix.tex:65-71`). -/
theorem integral_completeMinibatchOT_eq_expectedMinibatchOT {m n : ℕ} {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hne : Nonempty (Fin m ↪ Fin n))
    (h : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ → ℝ) (c : α → β → ℝ)
    (hint : Integrable
      (fun p : (Fin m → α) × (Fin m → β) ↦
        h (uniformWeight m) (uniformWeight m) (groundCostMatrix c p.1 p.2))
      ((Measure.pi fun _ : Fin m ↦ μ).prod (Measure.pi fun _ : Fin m ↦ ν))) :
    (∫ p : (Fin n → α) × (Fin n → β), completeMinibatchOT h c p.1 p.2
      ∂((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν))) =
      expectedMinibatchOT h c μ ν :=
  integral_completeMinibatchKernel_eq_expectedMinibatchKernel μ ν hne _ hint

/-- Conditional unbiasedness of `incompleteMinibatchOT` (`minibatch.tex:55-57`). -/
theorem average_incompleteMinibatchOT_eq_completeMinibatchOT {m n k : ℕ} (hk : 0 < k)
    {α β : Type*} (h : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ → ℝ)
    (c : α → β → ℝ) (X : Fin n → α) (Y : Fin n → β) :
    (Fintype.card (Fin k → MinibatchIndexPair m n) : ℝ)⁻¹ *
      (∑ D : Fin k → MinibatchIndexPair m n, incompleteMinibatchOT h c X Y D) =
      completeMinibatchOT h c X Y :=
  average_incompleteMinibatchKernel_eq_completeMinibatchKernel hk _ X Y

/-- Symmetry of `minibatchSinkhornKernel` for symmetric ground cost $c$, via
`unbalancedSinkhornDiv_symm` (`appendix.tex:65-70`). -/
theorem minibatchSinkhornKernel_symm (m : ℕ) {α : Type*}
    (φ : ℝ → ℝ) (τ ε : ℝ) {c : α → α → ℝ} (hc : ∀ x y, c x y = c y x) (xm ym : Fin m → α) :
    minibatchSinkhornKernel m φ τ ε c xm ym = minibatchSinkhornKernel m φ τ ε c ym xm := by
  rw [minibatchSinkhornKernel_apply, minibatchSinkhornKernel_apply,
    ← groundCostMatrix_transpose_of_symm hc ym xm, unbalancedSinkhornDiv_symm]

/-- Symmetry of `completeMinibatchSinkhorn` for symmetric ground cost $c$ (`appendix.tex:65-70`). -/
theorem completeMinibatchSinkhorn_symm (m : ℕ) {n : ℕ} {α : Type*}
    (φ : ℝ → ℝ) (τ ε : ℝ) {c : α → α → ℝ} (hc : ∀ x y, c x y = c y x) (X Y : Fin n → α) :
    completeMinibatchSinkhorn m φ τ ε c X Y = completeMinibatchSinkhorn m φ τ ε c Y X :=
  completeMinibatchKernel_symm (minibatchSinkhornKernel_symm m φ τ ε hc) X Y

/-- Symmetry of `expectedMinibatchSinkhorn` for symmetric ground cost $c$ (`appendix.tex:65-70`). -/
theorem expectedMinibatchSinkhorn_symm (m : ℕ) {α : Type*} [MeasurableSpace α]
    (φ : ℝ → ℝ) (τ ε : ℝ) {c : α → α → ℝ} (hc : ∀ x y, c x y = c y x)
    (μ ν : Measure α) [SigmaFinite μ] [SigmaFinite ν] :
    expectedMinibatchSinkhorn m φ τ ε c μ ν = expectedMinibatchSinkhorn m φ τ ε c ν μ :=
  expectedMinibatchKernel_symm (minibatchSinkhornKernel_symm m φ τ ε hc) μ ν

/-- Unbiasedness of `completeMinibatchSinkhorn` under $X \sim \mu^{\otimes n}$ and
$Y \sim \nu^{\otimes n}$ (`minibatch.tex:55-57`, `appendix.tex:65-71`). -/
theorem integral_completeMinibatchSinkhorn_eq_expectedMinibatchSinkhorn
    {m n : ℕ} {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hne : Nonempty (Fin m ↪ Fin n)) (φ : ℝ → ℝ) (τ ε : ℝ) (c : α → α → ℝ)
    (hint : Integrable
      (fun p : (Fin m → α) × (Fin m → α) ↦ minibatchSinkhornKernel m φ τ ε c p.1 p.2)
      ((Measure.pi fun _ : Fin m ↦ μ).prod (Measure.pi fun _ : Fin m ↦ ν))) :
    (∫ p : (Fin n → α) × (Fin n → α), completeMinibatchSinkhorn m φ τ ε c p.1 p.2
      ∂((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν))) =
      expectedMinibatchSinkhorn m φ τ ε c μ ν :=
  integral_completeMinibatchKernel_eq_expectedMinibatchKernel μ ν hne _ hint

/-- Conditional unbiasedness of `incompleteMinibatchSinkhorn` (`minibatch.tex:55-57`). -/
theorem average_incompleteMinibatchSinkhorn_eq_completeMinibatchSinkhorn
    {m n k : ℕ} (hk : 0 < k) {α : Type*}
    (φ : ℝ → ℝ) (τ ε : ℝ) (c : α → α → ℝ) (X Y : Fin n → α) :
    (Fintype.card (Fin k → MinibatchIndexPair m n) : ℝ)⁻¹ *
      (∑ D : Fin k → MinibatchIndexPair m n,
        incompleteMinibatchSinkhorn m φ τ ε c X Y D) =
      completeMinibatchSinkhorn m φ τ ε c X Y :=
  average_incompleteMinibatchKernel_eq_completeMinibatchKernel hk _ X Y

/-- Conditional unbiasedness of `incompleteMinibatchPlan`: averaging $\widetilde{\Pi}_k^m(D)$
entrywise over all $k$-tuples $D$ equals `averagedMinibatchPlan` (`minibatch.tex:55-57`,
`appendix.tex:50-56`). -/
theorem average_incompleteMinibatchPlan_eq_averagedMinibatchPlan {m n k : ℕ} (hk : 0 < k)
    (planSolver : (Fin m ↪ Fin n) → (Fin m ↪ Fin n) → Matrix (Fin m) (Fin m) ℝ)
    (i j : Fin n) :
    (Fintype.card (Fin k → MinibatchIndexPair m n) : ℝ)⁻¹ *
      (∑ D : Fin k → MinibatchIndexPair m n, incompleteMinibatchPlan planSolver D i j) =
      averagedMinibatchPlan planSolver i j := by
  simp_rw [incompleteMinibatchPlan_apply]
  rw [average_pi_fin_eq hk (fun p : MinibatchIndexPair m n ↦
    liftMinibatchPlan p.fst p.snd (planSolver p.fst p.snd) i j),
    ← Equiv.sum_comp (MinibatchIndexPair.equivProd m n).symm
      (fun p : MinibatchIndexPair m n ↦
        liftMinibatchPlan p.fst p.snd (planSolver p.fst p.snd) i j),
    Fintype.sum_prod_type, card_minibatchIndexPair m n, Nat.cast_pow, averagedMinibatchPlan_apply]
  rfl

/-- Non-definiteness of `completeMinibatchOT` (`appendix.tex:66-70`). -/
private theorem completeMinibatchOT_self_pos_of_exists_offDiag {m n : ℕ} {α : Type*}
    {h : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ → ℝ}
    {c : α → α → ℝ} {X : Fin n → α}
    (hnonneg : ∀ I J : Fin m ↪ Fin n,
      0 ≤ h (uniformWeight m) (uniformWeight m)
        (groundCostMatrix c (extractMinibatch X I) (extractMinibatch X J)))
    (hex : ∃ I₁ I₂ : Fin m ↪ Fin n,
      0 < h (uniformWeight m) (uniformWeight m)
        (groundCostMatrix c (extractMinibatch X I₁) (extractMinibatch X I₂))) :
    0 < completeMinibatchOT h c X X :=
  completeMinibatchKernel_self_pos_of_exists_offDiag hnonneg hex

/-- Degenerate hinge Csiszár entropy generator $\phi(t) = \max(0, t - 1)$, satisfying
`IsEntropyGenerator hingeGenerator` and `recessionConstant hingeGenerator = 1` while vanishing
on all of $[0, 1]$. -/
def hingeGenerator (t : ℝ) : ℝ := max 0 (t - 1)

/-- Definitional unfolding of `hingeGenerator`. -/
theorem hingeGenerator_def (t : ℝ) : hingeGenerator t = max 0 (t - 1) := rfl

/-- Pointwise evaluation of `hingeGenerator`. -/
@[simp, grind =]
theorem hingeGenerator_apply (t : ℝ) : hingeGenerator t = max 0 (t - 1) := rfl

/-- `hingeGenerator` satisfies `IsEntropyGenerator` and has recession constant
`recessionConstant hingeGenerator = 1`. -/
theorem isEntropyGenerator_hingeGenerator :
    IsEntropyGenerator hingeGenerator ∧ recessionConstant hingeGenerator = 1 := by
  have hgen : IsEntropyGenerator hingeGenerator :=
    { convexOn := ⟨convex_Ici 0, fun x _ y _ a b ha hb hab ↦ by
        simp only [hingeGenerator_apply, smul_eq_mul, max_le_iff]
        exact ⟨by positivity, by nlinarith [le_max_right 0 (x - 1), le_max_right 0 (y - 1)]⟩⟩
      lowerSemicontinuousOn :=
        (continuous_const.max (continuous_id.sub continuous_const)).lowerSemicontinuous
          |>.lowerSemicontinuousOn _
      map_one := by simp [hingeGenerator_apply]
      nonneg := fun _ _ ↦ le_max_left 0 _ }
  refine ⟨hgen, tendsto_nhds_unique hgen.tendsto_recessionConstant ?_⟩
  have hreal : Tendsto (fun x : ℝ ↦ (x - 1) / x) atTop (𝓝 (1 : ℝ)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero).congr'
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; field_simp [hx.ne'])
  refine ((ENNReal.continuous_ofReal.continuousAt (x := 1)).tendsto.comp hreal
    |>.congr' ?_).trans (by simp)
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  simp only [Function.comp_def, hingeGenerator_apply, max_eq_right (sub_pos.mpr hx).le]

/-- Concrete 3-point sample $X = (0, 1, 2) : \mathrm{Fin}\,3 \to \mathbb{R}$ (`appendix.tex:69-70`).
-/
def prop1Fin3Sample : Fin 3 → ℝ := ![0, 1, 2]

/-- First minibatch $I_1 = (0, 1) : \mathrm{Fin}\,2 \hookrightarrow \mathrm{Fin}\,3$
(`appendix.tex:69-70`). -/
def prop1Emb1 : Fin 2 ↪ Fin 3 where toFun := ![0, 1]; inj' := by decide

/-- Second minibatch $I_2 = (0, 2) : \mathrm{Fin}\,2 \hookrightarrow \mathrm{Fin}\,3$
(`appendix.tex:69-70`). -/
def prop1Emb2 : Fin 2 ↪ Fin 3 where toFun := ![0, 2]; inj' := by decide

/-- Counterexample showing that Proposition 1 (`appendix.tex:65-71`) fails without strictness of
$\phi$ at $1$ when $\varepsilon = 0$: `hingeGenerator` is a valid `IsEntropyGenerator` with
$\phi'_\infty = 1 > 0$, yet `completeMinibatchOT (m := 2) (n := 3) (uotValue hingeGenerator 1 0)`
vanishes on the non-constant 3-point sample `prop1Fin3Sample`. -/
theorem completeMinibatchOT_self_eq_zero_hinge_counterexample :
    IsEntropyGenerator hingeGenerator ∧
      recessionConstant hingeGenerator = 1 ∧
      0 < recessionConstant hingeGenerator ∧
      completeMinibatchOT (m := 2) (n := 3) (uotValue hingeGenerator 1 0)
        (fun x y : ℝ ↦ (x - y) ^ 2) prop1Fin3Sample prop1Fin3Sample = 0 := by
  obtain ⟨hgen, hrec⟩ := isEntropyGenerator_hingeGenerator
  refine ⟨hgen, hrec, by rw [hrec]; exact zero_lt_one, ?_⟩
  have hu2 := uniformWeight_nonneg 2
  have hzero_val :
      ∀ C, uotEnergy hingeGenerator 1 0 (uniformWeight 2) (uniformWeight 2) C 0 = 0 := fun C ↦ by
    have hdiv0 : discreteCsiszarDiv hingeGenerator (0 : Fin 2 → ℝ) (uniformWeight 2) = 0 := by
      rw [discreteCsiszarDiv_of_pos hingeGenerator _ (uniformWeight_pos (by decide))]
      exact Finset.sum_eq_zero fun _ _ ↦ by simp [hingeGenerator_apply]
    rw [uotEnergy_def, transportPairing_zero_left,
      show planLeftMarginal (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 by
        ext i; simp [planLeftMarginal_apply],
      show planRightMarginal (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 by
        ext j; simp [planRightMarginal_apply],
      hdiv0]; ring
  have hterm : ∀ I J : Fin 2 ↪ Fin 3,
      uotValue hingeGenerator 1 0 (uniformWeight 2) (uniformWeight 2)
        (groundCostMatrix (fun x y : ℝ ↦ (x - y) ^ 2)
          (extractMinibatch prop1Fin3Sample I) (extractMinibatch prop1Fin3Sample J)) = 0 := by
    intro I J
    set C := groundCostMatrix (fun x y : ℝ ↦ (x - y) ^ 2)
      (extractMinibatch prop1Fin3Sample I) (extractMinibatch prop1Fin3Sample J)
    refine le_antisymm ?_ (hgen.uotValue_nonneg zero_le_one le_rfl hu2 hu2 fun _ _ ↦ sq_nonneg _)
    rw [uotValue_def]
    exact (csInf_le (s := uotEnergy hingeGenerator 1 0 (uniformWeight 2) (uniformWeight 2) C ''
        uotAdmissiblePlanSet hingeGenerator 1 0 (uniformWeight 2) (uniformWeight 2))
      ⟨0, fun _ ⟨P, hP, hEq⟩ ↦ hEq ▸
        hgen.uotEnergy_nonneg zero_le_one le_rfl hu2 hu2 (fun _ _ ↦ sq_nonneg _) hP.1⟩
      ⟨0, zero_mem_uotAdmissiblePlanSet hingeGenerator 1 0 _ _, rfl⟩).trans (hzero_val C).le
  rw [completeMinibatchOT_def]; simp only [hterm, Finset.sum_const_zero, mul_zero]

/-- Any entropy generator $\phi$ is antitone on $[0, 1]$. -/
theorem IsEntropyGenerator.antitoneOn_Icc_zero_one {φ : ℝ → ℝ}
    (hφ : IsEntropyGenerator φ) : AntitoneOn φ (Set.Icc 0 1) := by
  rintro s ⟨hs, _⟩ t ⟨_, ht⟩ hst
  rcases eq_or_lt_of_le hst with rfl | hlt; · exact le_rfl
  rcases eq_or_lt_of_le ht with rfl | ht1
  · rw [hφ.map_one]; exact hφ.nonneg s hs
  · have hs1 : 0 < 1 - s := by linarith
    have hu : 0 ≤ (1 - t) / (1 - s) := div_nonneg (by linarith) hs1.le
    have hv : 0 ≤ (t - s) / (1 - s) := div_nonneg (by linarith) hs1.le
    have huv : (1 - t) / (1 - s) + (t - s) / (1 - s) = 1 := by
      rw [← add_div, show 1 - t + (t - s) = 1 - s by ring, div_self hs1.ne']
    have hcvx := hφ.convexOn.2 (Set.mem_Ici.mpr hs) (Set.mem_Ici.mpr zero_le_one) hu hv huv
    rw [show ((1 - t) / (1 - s)) • s + ((t - s) / (1 - s)) • (1 : ℝ) = t by
      change (1 - t) / (1 - s) * s + (t - s) / (1 - s) * 1 = t; field_simp [hs1.ne']; ring,
      hφ.map_one] at hcvx
    simp only [smul_eq_mul, mul_zero, add_zero] at hcvx
    exact hcvx.trans (mul_le_of_le_one_left (hφ.nonneg s hs) ((div_le_one hs1).mpr (by linarith)))

/-- Any entropy generator $\phi$ is monotone nondecreasing on $[1, \infty)$. -/
theorem IsEntropyGenerator.monotoneOn_Ici_one {φ : ℝ → ℝ}
    (hφ : IsEntropyGenerator φ) : MonotoneOn φ (Set.Ici 1) := by
  rintro s hs t _ hst
  rcases eq_or_lt_of_le hst with rfl | hlt; · exact le_rfl
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hs) with rfl | hs1
  · rw [hφ.map_one]; exact hφ.nonneg t (zero_le_one.trans hst)
  · have h1 := (div_le_div_iff₀ (sub_pos.mpr hs1) (sub_pos.mpr (hs1.trans hlt))).mp
      (hφ.monotoneOn_div_sub_one hs1 (hs1.trans hlt) hst)
    nlinarith [mul_le_mul_of_nonneg_left (show s - 1 ≤ t - 1 by linarith)
      (hφ.nonneg s (zero_le_one.trans (Set.mem_Ici.mp hs)))]

private lemma IsEntropyGenerator.pos_lower_bound_of_abs_sub_one {φ : ℝ → ℝ}
    (hφ : IsEntropyGenerator φ) (hstrict : ∀ t ≥ 0, φ t = 0 → t = 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) : ∃ η > 0, ∀ t ≥ 0, δ ≤ |t - 1| → η ≤ φ t := by
  have hpos : ∀ {x : ℝ}, 0 ≤ x → x ≠ 1 → 0 < φ x := fun hx hne ↦
    lt_of_le_of_ne (hφ.nonneg _ hx) fun h0 ↦ hne (hstrict _ hx h0.symm)
  refine ⟨min (φ (1 - δ)) (φ (1 + δ)), lt_min (hpos (by linarith) (by linarith))
    (hpos (by linarith) (by linarith)), fun t ht htabs ↦ ?_⟩
  rcases le_or_gt t 1 with ht1 | ht1
  · exact (min_le_left _ _).trans (hφ.antitoneOn_Icc_zero_one
      ⟨ht, ht1⟩ ⟨by linarith, by linarith⟩
      (by rw [abs_of_nonpos (sub_nonpos.mpr ht1)] at htabs; linarith))
  · exact (min_le_right _ _).trans (hφ.monotoneOn_Ici_one (Set.mem_Ici.mpr (by linarith))
      (Set.mem_Ici.mpr ht1.le) (by rw [abs_of_pos (sub_pos.mpr ht1)] at htabs; linarith))

private lemma exists_offDiag_minibatches_of_ne {m n : ℕ} {α : Type*}
    (hm : 1 ≤ m) (hmn : m < n) {X : Fin n → α} {i₀ j₀ : Fin n} (hne : X i₀ ≠ X j₀) :
    ∃ I₁ I₂ : Fin m ↪ Fin n, I₁ ⟨0, hm⟩ = i₀ ∧ I₂ ⟨0, hm⟩ = j₀ ∧
      ∀ t : Fin m, t ≠ ⟨0, hm⟩ → I₁ t = I₂ t := by
  have hij : i₀ ≠ j₀ := fun h ↦ hne (congrArg X h)
  cases m with
  | zero => exact (Nat.not_lt_zero 0 hm).elim
  | succ k' =>
    let S := {x : Fin n // x ≠ i₀ ∧ x ≠ j₀}
    have hcard_S : Fintype.card S = n - 2 := by
      classical
      rw [Fintype.card_subtype, show (Finset.univ.filter fun x : Fin n ↦ x ≠ i₀ ∧ x ≠ j₀) =
          (Finset.univ.erase i₀).erase j₀ by ext x; simp [Finset.mem_erase, and_comm],
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j₀⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨e⟩ := (Function.Embedding.nonempty_iff_card_le (α := Fin k') (β := S)).mpr
      (by rw [Fintype.card_fin, hcard_S]; omega)
    have inj_of : ∀ z₀ : Fin n, (∀ t, (e t).1 ≠ z₀) →
        Function.Injective (Fin.cases z₀ (fun t ↦ (e t).1)) := fun z₀ hz a b hab ↦ by
      cases a using Fin.cases <;> cases b using Fin.cases <;> first
        | rfl | exact (hz _ (by simpa using hab)).elim
        | exact (hz _ (by simpa using hab.symm)).elim
        | exact congrArg Fin.succ (e.injective (Subtype.ext (by simpa using hab)))
    refine ⟨⟨Fin.cases i₀ (fun t ↦ (e t).1), inj_of i₀ fun t ↦ (e t).2.1⟩,
      ⟨Fin.cases j₀ (fun t ↦ (e t).1), inj_of j₀ fun t ↦ (e t).2.2⟩, rfl, rfl, fun t ht ↦ ?_⟩
    obtain ⟨t', rfl⟩ := Fin.exists_succ_eq.mpr ht; rfl

private lemma one_div_m_le_sum_abs_of_offDiag {m : ℕ} (hm : 0 < m)
    {R₁ R₂ : Finset (Fin m)} (hcard : R₁.card = R₂.card + 1)
    {P : Matrix (Fin m) (Fin m) ℝ} (hP : NonnegPlan P) :
    1 / (3 * (m : ℝ)) ≤ (∑ r ∈ R₁, ∑ s ∈ R₂ᶜ, P r s) ∨
      1 / (3 * (m : ℝ)) ≤ (∑ r : Fin m, |planLeftMarginal P r - 1 / (m : ℝ)|) ∨
      1 / (3 * (m : ℝ)) ≤ (∑ s : Fin m, |planRightMarginal P s - 1 / (m : ℝ)|) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmass : (∑ _ ∈ R₁, (1 / (m : ℝ))) - (∑ _ ∈ R₂, (1 / (m : ℝ))) = 1 / (m : ℝ) := by
    simp only [Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_add, Nat.cast_one]; ring
  have hP_sub : (∑ r ∈ R₁, planLeftMarginal P r) ≤
      (∑ s ∈ R₂, planRightMarginal P s) + ∑ r ∈ R₁, ∑ s ∈ R₂ᶜ, P r s := by
    have h1 : (∑ r ∈ R₁, planLeftMarginal P r) =
        (∑ r ∈ R₁, ∑ s ∈ R₂, P r s) + ∑ r ∈ R₁, ∑ s ∈ R₂ᶜ, P r s := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [planLeftMarginal_apply, Finset.sum_add_sum_compl]
    have h2 : (∑ r ∈ R₁, ∑ s ∈ R₂, P r s) ≤ ∑ s ∈ R₂, planRightMarginal P s := by
      have hcomm : (∑ r ∈ R₁, ∑ s ∈ R₂, P r s) = ∑ s ∈ R₂, ∑ r ∈ R₁, P r s := Finset.sum_comm
      rw [hcomm]
      exact Finset.sum_le_sum fun s _ ↦
        (planRightMarginal_apply P s).symm ▸ Finset.sum_le_univ_sum_of_nonneg fun r ↦ hP r s
    linarith
  have habs : ∀ (T : Finset (Fin m)) (g : Fin m → ℝ),
      |(∑ t ∈ T, g t) - ∑ _ ∈ T, (1 / (m : ℝ))| ≤ ∑ t : Fin m, |g t - 1 / (m : ℝ)| := fun T g ↦ by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _)
  by_contra! hlt; rcases hlt with ⟨h1, h2, h3⟩
  have hL : (∑ _ ∈ R₁, (1 / (m : ℝ))) - (∑ r ∈ R₁, planLeftMarginal P r) < 1 / (3 * (m : ℝ)) :=
    (le_abs_self _).trans_lt (by rw [abs_sub_comm]; exact (habs R₁ _).trans_lt h2)
  have hR : (∑ s ∈ R₂, planRightMarginal P s) - (∑ _ ∈ R₂, (1 / (m : ℝ))) < 1 / (3 * (m : ℝ)) :=
    (le_abs_self _).trans_lt ((habs R₂ _).trans_lt h3)
  have h3m : 1 / (3 * (m : ℝ)) + 1 / (3 * (m : ℝ)) + 1 / (3 * (m : ℝ)) = 1 / (m : ℝ) := by
    field_simp [hm_pos.ne']; ring
  linarith

private lemma exists_entry_ge_of_sum_ge {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → ℝ) {b : ℝ} (hb : (Fintype.card ι : ℝ) * b ≤ ∑ i : ι, f i) : ∃ i : ι, b ≤ f i := by
  by_contra! hlt
  have hsum := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hlt i
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum; linarith

private lemma discreteCsiszarDiv_lower_of_sum_abs_sub {m : ℕ} (hm : 0 < m)
    {φ : ℝ → ℝ} (hφ : IsEntropyGenerator φ) {η : ℝ}
    (hη_lb : ∀ t ≥ 0, 1 / (3 * (m : ℝ)) ≤ |t - 1| → η ≤ φ t) {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hsum : 1 / (3 * (m : ℝ)) ≤ ∑ i : Fin m, |w i - 1 / (m : ℝ)|) :
    η / (m : ℝ) ≤ discreteCsiszarDiv φ w (uniformWeight m) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm12 : (m : ℝ) * (1 / (3 * (m : ℝ) ^ 2)) = 1 / (3 * (m : ℝ)) := by field_simp [hm_pos.ne']
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨k₀, hk₀⟩ := exists_entry_ge_of_sum_ge (fun i ↦ |w i - 1 / (m : ℝ)|)
    (by rw [Fintype.card_fin, hm12]; exact hsum)
  have hratio : 1 / (3 * (m : ℝ)) ≤ |w k₀ / (1 / (m : ℝ)) - 1| := by
    rw [show w k₀ / (1 / (m : ℝ)) - 1 = (m : ℝ) * (w k₀ - 1 / (m : ℝ)) by field_simp [hm_pos.ne'],
      abs_mul, abs_of_pos hm_pos, ← hm12]; exact mul_le_mul_of_nonneg_left hk₀ hm_pos.le
  rw [discreteCsiszarDiv_of_pos φ _ (uniformWeight_pos hm)]
  have hu₀ : uniformWeight m k₀ = 1 / (m : ℝ) := by rw [uniformWeight_apply, one_div]
  have hterm : η / (m : ℝ) ≤ φ (w k₀ / uniformWeight m k₀) * uniformWeight m k₀ := by
    rw [hu₀, ← mul_one_div η (m : ℝ)]
    exact mul_le_mul_of_nonneg_right
      (hη_lb _ (div_nonneg (hw k₀) (by positivity)) hratio) (by positivity)
  exact hterm.trans (Finset.single_le_sum (fun i _ ↦ mul_nonneg
    (hφ.nonneg _ (div_nonneg (hw i) (uniformWeight_nonneg m i))) (uniformWeight_nonneg m i))
    (Finset.mem_univ k₀))

private lemma planKLDiv_lower_of_entry_abs_sub {m : ℕ} (hm : 0 < m) {η : ℝ}
    (hη_lb : ∀ t ≥ 0, 1 / (3 * (m : ℝ)) ≤ |t - 1| → η ≤ InformationTheory.klFun t)
    {P : Matrix (Fin m) (Fin m) ℝ} (hP : NonnegPlan P)
    {r s : Fin m} (hrs : 1 / (3 * (m : ℝ) ^ 3) ≤ |P r s - 1 / (m : ℝ) ^ 2|) :
    η / (m : ℝ) ^ 2 ≤ planKLDiv (uniformWeight m) (uniformWeight m) P := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm; have hu_nn := uniformWeight_nonneg m
  have hm2sq : (m : ℝ) ^ 2 * (1 / (3 * (m : ℝ) ^ 3)) = 1 / (3 * (m : ℝ)) := by
    field_simp [hm_pos.ne']
  have huu : uniformWeight m r * uniformWeight m s = 1 / (m : ℝ) ^ 2 := by
    rw [uniformWeight_apply, uniformWeight_apply]; ring
  have hratio : 1 / (3 * (m : ℝ)) ≤ |P r s / (uniformWeight m r * uniformWeight m s) - 1| := by
    rw [huu, show P r s / (1 / (m : ℝ) ^ 2) - 1 = (m : ℝ) ^ 2 * (P r s - 1 / (m : ℝ) ^ 2) by
      field_simp [hm_pos.ne'], abs_mul, abs_of_pos (sq_pos_of_pos hm_pos), ← hm2sq]
    exact mul_le_mul_of_nonneg_left hrs (sq_nonneg (m : ℝ))
  rw [planKLDiv_def]
  have hterm : ∀ i j,
      0 ≤ InformationTheory.klFun (P i j / (uniformWeight m i * uniformWeight m j)) *
        (uniformWeight m i * uniformWeight m j) := fun i j ↦ mul_nonneg
    (InformationTheory.klFun_nonneg (div_nonneg (hP i j) (mul_nonneg (hu_nn i) (hu_nn j))))
    (mul_nonneg (hu_nn i) (hu_nn j))
  have hsingle : η / (m : ℝ) ^ 2 ≤
      InformationTheory.klFun (P r s / (uniformWeight m r * uniformWeight m s)) *
        (uniformWeight m r * uniformWeight m s) := by
    rw [huu] at hratio ⊢; rw [← mul_one_div η ((m : ℝ) ^ 2)]
    exact mul_le_mul_of_nonneg_right
      (hη_lb _ (div_nonneg (hP r s) (by positivity)) hratio) (by positivity)
  exact hsingle.trans ((Finset.single_le_sum (fun j _ ↦ hterm r j) (Finset.mem_univ s)).trans
    (Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hterm i j) (Finset.mem_univ r)))

private lemma exists_entry_abs_sub_of_marginal_sum {m : ℕ} (hm : 0 < m)
    {P : Matrix (Fin m) (Fin m) ℝ} {g : Fin m → ℝ}
    (hg : (∀ r : Fin m, g r = ∑ s : Fin m, P r s) ∨ (∀ s : Fin m, g s = ∑ r : Fin m, P r s))
    (hsum : 1 / (3 * (m : ℝ)) ≤ ∑ r : Fin m, |g r - 1 / (m : ℝ)|) :
    ∃ r s : Fin m, 1 / (3 * (m : ℝ) ^ 3) ≤ |P r s - 1 / (m : ℝ) ^ 2| := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm12 : (m : ℝ) * (1 / (3 * (m : ℝ) ^ 2)) = 1 / (3 * (m : ℝ)) := by field_simp [hm_pos.ne']
  have hm23 : (m : ℝ) * (1 / (3 * (m : ℝ) ^ 3)) = 1 / (3 * (m : ℝ) ^ 2) := by
    field_simp [hm_pos.ne']
  have hsum_split : (1 / (m : ℝ)) = ∑ _ : Fin m, (1 / (m : ℝ) ^ 2) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm_pos.ne']
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨k, hk⟩ := exists_entry_ge_of_sum_ge (fun i ↦ |g i - 1 / (m : ℝ)|)
    (by rw [Fintype.card_fin, hm12]; exact hsum)
  have aux : ∀ (row : Fin m → ℝ), g k = ∑ t, row t →
      ∃ t, 1 / (3 * (m : ℝ) ^ 3) ≤ |row t - 1 / (m : ℝ) ^ 2| := fun row hrow ↦
    exists_entry_ge_of_sum_ge (fun t ↦ |row t - 1 / (m : ℝ) ^ 2|) (by
      rw [Fintype.card_fin, hm23]
      exact hk.trans (by
        rw [hrow, hsum_split, ← Finset.sum_sub_distrib]; exact Finset.abs_sum_le_sum_abs _ _))
  rcases hg with hrow | hcol
  · obtain ⟨s, hs⟩ := aux (P k) (hrow k); exact ⟨k, s, hs⟩
  · obtain ⟨r, hr⟩ := aux (fun r ↦ P r k) (hcol k); exact ⟨r, k, hr⟩

/-- **Proposition 1 (`minibatch.tex:57`, `appendix.tex:65-71`) — General Non-Definiteness of
Complete Minibatch UOT**: for any minibatch size $1 \le m < n$ (in particular $1 < m < n$), any
non-constant sample $X : \mathrm{Fin}\,n \to \alpha$, any definite nonnegative ground cost $c$, any
Csiszár entropy generator $\phi$, and parameters $\tau, \varepsilon \ge 0$ such that either
$\tau > 0$ with strict minimum $\phi(t) = 0 \implies t = 1$ or $\varepsilon > 0$,
$$\bar{h}_c^m(X, X) > 0.$$ -/
theorem completeMinibatchOT_uotValue_self_pos {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    {α : Type*} {φ : ℝ → ℝ} {τ ε : ℝ}
    (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hstrict : (0 < τ ∧ ∀ t ≥ 0, φ t = 0 → t = 1) ∨ 0 < ε)
    {c : α → α → ℝ} (hc_nonneg : ∀ x y, 0 ≤ c x y) (hc_def : ∀ x y, c x y = 0 → x = y)
    {X : Fin n → α} (hX : ∃ i j : Fin n, X i ≠ X j) :
    0 < completeMinibatchOT (m := m) (uotValue φ τ ε) c X X := by
  classical
  have hu_nn := uniformWeight_nonneg m
  refine completeMinibatchOT_self_pos_of_exists_offDiag
    (fun _ _ ↦ hφ.uotValue_nonneg hτ hε hu_nn hu_nn fun _ _ ↦ hc_nonneg _ _) ?_
  obtain ⟨i₀, j₀, hne⟩ := hX
  obtain ⟨I₁, I₂, hI₁0, hI₂0, hIeq⟩ := exists_offDiag_minibatches_of_ne hm hmn hne
  refine ⟨I₁, I₂, ?_⟩
  let v : α := X i₀; let m0 : Fin m := ⟨0, hm⟩
  let R₁ := Finset.univ.filter fun r : Fin m ↦ X (I₁ r) = v
  let R₂ := Finset.univ.filter fun s : Fin m ↦ X (I₂ s) = v
  have hm0_R₁ : m0 ∈ R₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg X hI₁0⟩
  have hm0_R₂ : m0 ∉ R₂ := fun h ↦ hne <| by
    rw [← hI₁0, ← hI₂0]; exact (congrArg X hI₁0).trans (Finset.mem_filter.mp h).2.symm
  have hcard : R₁.card = R₂.card + 1 := by
    rw [show R₁ = insert m0 R₂ by
      ext t; simp only [R₁, R₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases ht : t = m0
      · subst ht; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ congrArg X hI₁0⟩
      · simp [ht, hIeq t ht], Finset.card_insert_of_notMem hm0_R₂]
  set C := groundCostMatrix c (extractMinibatch X I₁) (extractMinibatch X I₂)
  let S : Finset (Fin m × Fin m) := R₁ ×ˢ R₂ᶜ
  have hS_ne : S.Nonempty :=
    ⟨(m0, m0), Finset.mem_product.mpr ⟨hm0_R₁, Finset.mem_compl.mpr hm0_R₂⟩⟩
  let c_min : ℝ := S.inf' hS_ne fun p ↦ C p.1 p.2
  have hc_min_pos : 0 < c_min := by
    refine (Finset.lt_inf'_iff hS_ne).mpr fun ⟨r, s⟩ hrs ↦ ?_
    rw [Finset.mem_product, Finset.mem_compl] at hrs
    have hs : X (I₂ s) ≠ v := by simpa [R₂] using hrs.2
    exact lt_of_le_of_ne (hc_nonneg _ _) fun h0 ↦
      hs ((Finset.mem_filter.mp hrs.1).2 ▸ (hc_def _ _ h0.symm).symm)
  have hδ1 : 1 / (3 * (m : ℝ)) < 1 := by
    rw [div_lt_one (by positivity)]; linarith [show (1 : ℝ) ≤ m by exact_mod_cast hm]
  have hcost : ∀ {P : Matrix (Fin m) (Fin m) ℝ}, NonnegPlan P →
      1 / (3 * (m : ℝ)) ≤ (∑ r ∈ R₁, ∑ s ∈ R₂ᶜ, P r s) →
      c_min / (3 * (m : ℝ)) ≤ transportPairing P C := fun {P} hP hsum ↦ by
    have hle : c_min * ∑ r ∈ R₁, ∑ s ∈ R₂ᶜ, P r s ≤ ∑ p ∈ S, P p.1 p.2 * C p.1 p.2 := by
      rw [← Finset.sum_product (s := R₁) (t := R₂ᶜ) (f := fun p ↦ P p.1 p.2), Finset.mul_sum]
      exact Finset.sum_le_sum fun p hp ↦ (mul_comm c_min _).symm ▸
        mul_le_mul_of_nonneg_left (Finset.inf'_le (f := fun q ↦ C q.1 q.2) hp) (hP p.1 p.2)
    have hsub : ∑ p ∈ S, P p.1 p.2 * C p.1 p.2 ≤ transportPairing P C := by
      rw [Finset.sum_product (f := fun p : Fin m × Fin m ↦ P p.1 p.2 * C p.1 p.2),
        transportPairing_def]
      exact (Finset.sum_le_univ_sum_of_nonneg fun r ↦ Finset.sum_nonneg fun s _ ↦
        mul_nonneg (hP r s) (hc_nonneg _ _)).trans' (Finset.sum_le_sum fun r _ ↦
          Finset.sum_le_univ_sum_of_nonneg fun s ↦ mul_nonneg (hP r s) (hc_nonneg _ _))
    exact ((mul_one_div c_min (3 * (m : ℝ))).symm ▸
      mul_le_mul_of_nonneg_left hsum hc_min_pos.le).trans (hle.trans hsub)
  have hB : ∃ B > 0, ∀ P ∈ uotAdmissiblePlanSet φ τ ε (uniformWeight m) (uniformWeight m),
      B ≤ uotEnergy φ τ ε (uniformWeight m) (uniformWeight m) C P := by
    have enn : ∀ {P : Matrix (Fin m) (Fin m) ℝ} (_ : NonnegPlan P), 0 ≤ transportPairing P C ∧
        0 ≤ τ * discreteCsiszarDiv φ (planLeftMarginal P) (uniformWeight m) ∧
        0 ≤ τ * discreteCsiszarDiv φ (planRightMarginal P) (uniformWeight m) ∧
        0 ≤ ε * planKLDiv (uniformWeight m) (uniformWeight m) P := fun {P} hP ↦
      ⟨Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun s _ ↦ mul_nonneg (hP r s) (hc_nonneg _ _),
        mul_nonneg hτ (hφ.discreteCsiszarDiv_nonneg hP.planLeftMarginal_nonneg),
        mul_nonneg hτ (hφ.discreteCsiszarDiv_nonneg hP.planRightMarginal_nonneg),
        mul_nonneg hε (planKLDiv_nonneg hu_nn hu_nn hP)⟩
    rcases hstrict with ⟨hτ_pos, hφ_strict⟩ | hε_pos
    · obtain ⟨η, hη_pos, hη_lb⟩ := hφ.pos_lower_bound_of_abs_sub_one hφ_strict (by positivity) hδ1
      refine ⟨min (c_min / (3 * (m : ℝ))) (τ * η / (m : ℝ)), by positivity, fun P hP_adm ↦ ?_⟩
      obtain ⟨_, _, _, _⟩ := enn hP_adm.1
      have hstep : ∀ w : Fin m → ℝ, (∀ i, 0 ≤ w i) →
          1 / (3 * (m : ℝ)) ≤ (∑ i : Fin m, |w i - 1 / (m : ℝ)|) →
          τ * η / (m : ℝ) ≤ τ * discreteCsiszarDiv φ w (uniformWeight m) := fun w hw hsum ↦ by
        rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left
          (discreteCsiszarDiv_lower_of_sum_abs_sub hm hφ hη_lb hw hsum) hτ_pos.le
      rcases one_div_m_le_sum_abs_of_offDiag hm hcard hP_adm.1 with h1 | h2 | h3
      · exact (min_le_left _ _).trans (by rw [uotEnergy_def]; linarith [hcost hP_adm.1 h1])
      · have := hstep _ hP_adm.1.planLeftMarginal_nonneg h2
        exact (min_le_right _ _).trans (by rw [uotEnergy_def]; linarith)
      · have := hstep _ hP_adm.1.planRightMarginal_nonneg h3
        exact (min_le_right _ _).trans (by rw [uotEnergy_def]; linarith)
    · obtain ⟨η, hη_pos, hη_lb⟩ := isEntropyGenerator_klFun.pos_lower_bound_of_abs_sub_one
        (fun _ ht h0 ↦ (InformationTheory.klFun_eq_zero_iff ht).mp h0) (by positivity) hδ1
      refine ⟨min (c_min / (3 * (m : ℝ))) (ε * η / (m : ℝ) ^ 2), by positivity, fun P hP_adm ↦ ?_⟩
      obtain ⟨_, _, _, _⟩ := enn hP_adm.1
      have hkl : ∀ {r s : Fin m}, 1 / (3 * (m : ℝ) ^ 3) ≤ |P r s - 1 / (m : ℝ) ^ 2| →
          ε * η / (m : ℝ) ^ 2 ≤ ε * planKLDiv (uniformWeight m) (uniformWeight m) P := fun hrs ↦ by
        rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left
          (planKLDiv_lower_of_entry_abs_sub hm hη_lb hP_adm.1 hrs) hε_pos.le
      rcases one_div_m_le_sum_abs_of_offDiag hm hcard hP_adm.1 with h1 | h2 | h3
      · exact (min_le_left _ _).trans (by rw [uotEnergy_def]; linarith [hcost hP_adm.1 h1])
      · obtain ⟨r, s, hrs⟩ := exists_entry_abs_sub_of_marginal_sum hm
          (Or.inl (planLeftMarginal_apply P)) h2
        have := hkl hrs; exact (min_le_right _ _).trans (by rw [uotEnergy_def]; linarith)
      · obtain ⟨r, s, hrs⟩ := exists_entry_abs_sub_of_marginal_sum hm
          (Or.inr (planRightMarginal_apply P)) h3
        have := hkl hrs; exact (min_le_right _ _).trans (by rw [uotEnergy_def]; linarith)
  obtain ⟨B, hB_pos, hB_lb⟩ := hB
  refine hB_pos.trans_le ?_; rw [uotValue_def]
  exact le_csInf ⟨_, 0, zero_mem_uotAdmissiblePlanSet φ τ ε _ _, rfl⟩
    fun _ ⟨P, hP, hEq⟩ ↦ hEq ▸ hB_lb P hP

/-- Specialization of Proposition 1 non-definiteness (`appendix.tex:65-71`) to the Kullback–Leibler
entropy generator `InformationTheory.klFun` when `0 < τ ∨ 0 < ε`. -/
theorem completeMinibatchOT_uotValue_klFun_self_pos {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    {α : Type*} {τ ε : ℝ} (hτ : 0 ≤ τ) (hε : 0 ≤ ε) (hpos : 0 < τ ∨ 0 < ε)
    {c : α → α → ℝ} (hc_nonneg : ∀ x y, 0 ≤ c x y) (hc_def : ∀ x y, c x y = 0 → x = y)
    {X : Fin n → α} (hX : ∃ i j : Fin n, X i ≠ X j) :
    0 < completeMinibatchOT (m := m) (uotValue InformationTheory.klFun τ ε) c X X :=
  completeMinibatchOT_uotValue_self_pos hm hmn isEntropyGenerator_klFun hτ hε
    (hpos.imp (fun hτp ↦ ⟨hτp, fun _ ht h0 ↦ (InformationTheory.klFun_eq_zero_iff ht).mp h0⟩) id)
    hc_nonneg hc_def hX

/-- Specialization of Proposition 1 non-definiteness (`appendix.tex:65-71`) to the Total Variation
entropy generator `tvGenerator` when `0 < τ ∨ 0 < ε`. -/
theorem completeMinibatchOT_uotValue_tvGenerator_self_pos {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    {α : Type*} {τ ε : ℝ} (hτ : 0 ≤ τ) (hε : 0 ≤ ε) (hpos : 0 < τ ∨ 0 < ε)
    {c : α → α → ℝ} (hc_nonneg : ∀ x y, 0 ≤ c x y) (hc_def : ∀ x y, c x y = 0 → x = y)
    {X : Fin n → α} (hX : ∃ i j : Fin n, X i ≠ X j) :
    0 < completeMinibatchOT (m := m) (uotValue tvGenerator τ ε) c X X :=
  completeMinibatchOT_uotValue_self_pos hm hmn isEntropyGenerator_tvGenerator hτ hε
    (hpos.imp (fun hτp ↦ ⟨hτp, fun _ _ h0 ↦ tvGenerator_eq_zero_iff.mp h0⟩) id)
    hc_nonneg hc_def hX

/-- Concrete 3-sample non-definiteness witness for UOT ($1 < m = 2 < n = 3$, `appendix.tex:66-70`):
for $X = (0, 1, 2) : \mathrm{Fin}\,3 \to \mathbb{R}$, minibatch size $m = 2$, squared-distance cost
$c(x, y) = (x - y)^2$, any entropy generator $\phi$ with $\phi(1/2) > 0$, and $\tau > 0$,
$\varepsilon \ge 0$, $\bar{h}_c^2(X, X) > 0$. -/
theorem completeMinibatchOT_self_pos_fin3_witness {φ : ℝ → ℝ} {τ ε : ℝ}
    (hφ : IsEntropyGenerator φ) (hφ_half : 0 < φ (1 / 2)) (hτ : 0 < τ) (hε : 0 ≤ ε) :
    0 < completeMinibatchOT (m := 2) (n := 3)
      (uotValue φ τ ε) (fun x y : ℝ ↦ (x - y) ^ 2) prop1Fin3Sample prop1Fin3Sample := by
  refine completeMinibatchOT_self_pos_of_exists_offDiag
    (fun _ _ ↦ hφ.uotValue_nonneg hτ.le hε (uniformWeight_nonneg 2) (uniformWeight_nonneg 2)
      fun _ _ ↦ sq_nonneg _)
    ⟨prop1Emb1, prop1Emb2, (lt_min (by norm_num) (by positivity) :
        0 < min (1 / 4) (τ * φ (1 / 2) / 2)).trans_le (by
      set C := groundCostMatrix (fun x y : ℝ ↦ (x - y) ^ 2)
        (extractMinibatch prop1Fin3Sample prop1Emb1) (extractMinibatch prop1Fin3Sample prop1Emb2)
      rw [uotValue_def]; refine le_csInf ⟨_, 0, zero_mem_uotAdmissiblePlanSet φ τ ε _ _, rfl⟩ ?_
      rintro _ ⟨P, hP_adm, rfl⟩; have hP := hP_adm.1
      have hpair_ge : planRightMarginal P 1 ≤ transportPairing P C := by
        rw [transportPairing_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
          planRightMarginal_apply, Fin.sum_univ_two,
          show C 0 0 = 0 by change ((0 : ℝ) - 0) ^ 2 = 0; ring,
          show C 0 1 = 4 by change ((0 : ℝ) - 2) ^ 2 = 4; ring,
          show C 1 0 = 1 by change ((1 : ℝ) - 0) ^ 2 = 1; ring,
          show C 1 1 = 1 by change ((1 : ℝ) - 2) ^ 2 = 1; ring]
        linarith [hP 0 0, hP 0 1, hP 1 0, hP 1 1]
      have hleft_nn : 0 ≤ τ * discreteCsiszarDiv φ (planLeftMarginal P) (uniformWeight 2) :=
        mul_nonneg hτ.le (hφ.discreteCsiszarDiv_nonneg hP.planLeftMarginal_nonneg)
      have hkl_nn :=
        mul_nonneg hε (planKLDiv_nonneg (uniformWeight_nonneg 2) (uniformWeight_nonneg 2) hP)
      by_cases hcol : (1 / 4 : ℝ) ≤ planRightMarginal P 1
      · have hright_nn : 0 ≤ τ * discreteCsiszarDiv φ (planRightMarginal P) (uniformWeight 2) :=
          mul_nonneg hτ.le (hφ.discreteCsiszarDiv_nonneg hP.planRightMarginal_nonneg)
        rw [uotEnergy_def]; linarith [min_le_left (1 / 4) (τ * φ (1 / 2) / 2)]
      · push Not at hcol
        have hpair_nn : 0 ≤ transportPairing P C := (hP.planRightMarginal_nonneg 1).trans hpair_ge
        have hright_ge : τ * φ (1 / 2) / 2 ≤
            τ * discreteCsiszarDiv φ (planRightMarginal P) (uniformWeight 2) := by
          rw [discreteCsiszarDiv_of_pos φ _ (uniformWeight_pos (by decide)), Fin.sum_univ_two,
            show uniformWeight 2 0 = 1 / 2 by rw [uniformWeight_apply]; norm_num,
            show uniformWeight 2 1 = 1 / 2 by rw [uniformWeight_apply]; norm_num]
          have hterm0 : 0 ≤ φ (planRightMarginal P 0 / (1 / 2)) * (1 / 2) := mul_nonneg
            (hφ.nonneg _ (div_nonneg (hP.planRightMarginal_nonneg 0) (by norm_num))) (by norm_num)
          have hφ_ge : φ (1 / 2) ≤ φ (planRightMarginal P 1 / (1 / 2)) := hφ.antitoneOn_Icc_zero_one
            ⟨div_nonneg (hP.planRightMarginal_nonneg 1) (by norm_num), by linarith⟩
            ⟨by norm_num, by norm_num⟩ (by linarith)
          nlinarith
        rw [uotEnergy_def]; linarith [min_le_right (1 / 4) (τ * φ (1 / 2) / 2)])⟩

/-! ### 2. Proposition 2: Combinatorial Averaging of Lifted Minibatch Weights -/

private lemma sum_selectionMatrix_row {m n : ℕ} (I : Fin m ↪ Fin n) (r : Fin m) :
    (∑ j : Fin n, selectionMatrix I r j) = 1 := by
  simp_rw [selectionMatrix_apply]
  exact (Finset.sum_eq_single (I r) (fun _ _ hj ↦ ite_eq_right (Ne.symm hj))
    fun h ↦ (h (Finset.mem_univ _)).elim).trans (ite_eq_left rfl)

/-- Column sum $\sum_r (Q_I)_{r, i}$ equals the indicator of $i \in \mathrm{Set.range}\,I$. -/
theorem sum_selectionMatrix_eq_ite_mem_range {m n : ℕ} (I : Fin m ↪ Fin n) (i : Fin n) :
    (∑ r : Fin m, selectionMatrix I r i) = if i ∈ Set.range I then (1 : ℝ) else 0 := by
  simp_rw [selectionMatrix_apply]
  by_cases hi : i ∈ Set.range I
  · obtain ⟨r₀, hr₀⟩ := hi; rw [ite_eq_left ⟨r₀, hr₀⟩]
    exact (Finset.sum_eq_single r₀
      (fun r _ hr ↦ ite_eq_right fun hIr ↦ hr (I.injective (hIr.trans hr₀.symm)))
      fun h ↦ (h (Finset.mem_univ _)).elim).trans (ite_eq_left hr₀)
  · rw [ite_eq_right hi]; exact Finset.sum_eq_zero fun r _ ↦ ite_eq_right fun hIr ↦ hi ⟨r, hIr⟩

/-- Action of $\sigma : \mathrm{Fin}\,n \simeq \mathrm{Fin}\,n$ on $\mathrm{Fin}\,m \hookrightarrow
\mathrm{Fin}\,n$. -/
def postcompEmbeddingEquiv {m n : ℕ} (σ : Fin n ≃ Fin n) :
    (Fin m ↪ Fin n) ≃ (Fin m ↪ Fin n) where
  toFun I := I.trans σ.toEmbedding
  invFun I := I.trans σ.symm.toEmbedding
  left_inv I := by ext r; simp
  right_inv I := by ext r; simp

/-- Permutation invariance of $\sum_I \sum_r (Q_I)_{r, i}$ across indices
$i, j \in \mathrm{Fin}\,n$. -/
theorem sum_selectionMatrix_all_embeddings_eq_of_indices {m n : ℕ} (i j : Fin n) :
    (∑ I : Fin m ↪ Fin n, ∑ r : Fin m, selectionMatrix I r i) =
      (∑ I : Fin m ↪ Fin n, ∑ r : Fin m, selectionMatrix I r j) := by
  let σ := Equiv.swap i j; rw [← Equiv.sum_comp (postcompEmbeddingEquiv σ)]
  refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [selectionMatrix_apply, postcompEmbeddingEquiv, Equiv.coe_fn_mk,
    Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
  have hiff : σ (I r) = i ↔ I r = j := by
    dsimp [σ]; rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
  by_cases hIr : I r = j <;> [rw [ite_eq_left (hiff.mpr hIr), ite_eq_left hIr];
    rw [ite_eq_right (mt hiff.mp hIr), ite_eq_right hIr]]

/-- Tuple-incidence counting identity (`\label{app:num_i_all_tup}`, `appendix.tex:81-86`). -/
theorem sum_selectionMatrix_all_embeddings_mul_eq {m n : ℕ} (i : Fin n) :
    (n : ℝ) * (∑ I : Fin m ↪ Fin n, ∑ r : Fin m, selectionMatrix I r i) =
      (m : ℝ) * (Fintype.card (Fin m ↪ Fin n) : ℝ) := by
  calc
    (n : ℝ) * (∑ I : Fin m ↪ Fin n, ∑ r : Fin m, selectionMatrix I r i)
      = ∑ _ : Fin n, (∑ I : Fin m ↪ Fin n, ∑ r : Fin m, selectionMatrix I r i) := by
          simp [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ j : Fin n, (∑ I : Fin m ↪ Fin n, ∑ r : Fin m, selectionMatrix I r j) :=
          Finset.sum_congr rfl fun j _ ↦ sum_selectionMatrix_all_embeddings_eq_of_indices i j
    _ = ∑ I : Fin m ↪ Fin n, ∑ r : Fin m, ∑ j : Fin n, selectionMatrix I r j := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = (m : ℝ) * (Fintype.card (Fin m ↪ Fin n) : ℝ) := by
          simp_rw [sum_selectionMatrix_row]; simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Cardinality of $m$-tuples containing index $i$ (`\label{app:num_i_all_tup}`,
`appendix.tex:81-86`). -/
theorem card_embedding_mem_range_mul_eq {m n : ℕ} (i : Fin n) :
    (n : ℝ) * (∑ I : Fin m ↪ Fin n, if i ∈ Set.range I then (1 : ℝ) else 0) =
      (m : ℝ) * (Fintype.card (Fin m ↪ Fin n) : ℝ) := by
  simp_rw [← sum_selectionMatrix_eq_ite_mem_range]
  exact sum_selectionMatrix_all_embeddings_mul_eq i

/-- Averaged minibatch uniform weight identity in indicator form (`appendix.tex:74-96`). -/
theorem average_indicator_scaledUniformWeight_eq {m n : ℕ} (hm : 0 < m)
    (hne : Nonempty (Fin m ↪ Fin n)) (mass : ℝ) (i : Fin n) :
    (Fintype.card (Fin m ↪ Fin n) : ℝ)⁻¹ *
      (∑ I : Fin m ↪ Fin n, if i ∈ Set.range I then mass / (m : ℝ) else 0) =
      scaledUniformWeight mass n i := by
  obtain ⟨e₀⟩ := hne
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (lt_of_lt_of_le hm
    (Fintype.card_fin m ▸ Fintype.card_fin n ▸ Fintype.card_le_of_injective e₀ e₀.injective)).ne'
  have hcard_ne : (Fintype.card (Fin m ↪ Fin n) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨e₀⟩)).ne'
  have hfactor : (∑ I : Fin m ↪ Fin n, if i ∈ Set.range I then mass / (m : ℝ) else 0) =
      (mass / (m : ℝ)) * (∑ I : Fin m ↪ Fin n, if i ∈ Set.range I then (1 : ℝ) else 0) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun I _ ↦ by split_ifs <;> simp
  rw [hfactor, scaledUniformWeight_apply]; apply mul_left_cancel₀ hn_ne
  rw [show (n : ℝ) * ((Fintype.card (Fin m ↪ Fin n) : ℝ)⁻¹ * (mass / (m : ℝ) *
      ∑ I : Fin m ↪ Fin n, if i ∈ Set.range I then (1 : ℝ) else 0)) =
      (Fintype.card (Fin m ↪ Fin n) : ℝ)⁻¹ * (mass / (m : ℝ)) *
        ((n : ℝ) * ∑ I : Fin m ↪ Fin n, if i ∈ Set.range I then (1 : ℝ) else 0) by ring,
    card_embedding_mem_range_mul_eq (m := m) i]; field_simp [hm_ne, hcard_ne, hn_ne]

/-- Averaging $Q_I^\top \mathbf{u}_m(m_{\mathbf{a}})$ over all $m$-tuples $I$ yields
$\mathbf{u}_n(m_{\mathbf{a}})$ (`minibatch.tex:28-30`, `appendix.tex:74-96`). -/
theorem average_lifted_scaledUniformWeight_eq {m n : ℕ} (hm : 0 < m)
    (hne : Nonempty (Fin m ↪ Fin n)) (mass : ℝ) (i : Fin n) :
    (Fintype.card (Fin m ↪ Fin n) : ℝ)⁻¹ *
      (∑ I : Fin m ↪ Fin n, ∑ r : Fin m,
        (selectionMatrix I).transpose i r * scaledUniformWeight mass m r) =
      scaledUniformWeight mass n i := by
  have hterm : ∀ I : Fin m ↪ Fin n,
      (∑ r : Fin m, (selectionMatrix I).transpose i r * scaledUniformWeight mass m r) =
        if i ∈ Set.range I then mass / (m : ℝ) else 0 := fun I ↦ by
    simp_rw [scaledUniformWeight_apply, ← Finset.sum_mul]
    rw [show (∑ r : Fin m, (selectionMatrix I).transpose i r) =
        ∑ r : Fin m, selectionMatrix I r i from rfl, sum_selectionMatrix_eq_ite_mem_range]
    split_ifs <;> simp
  simp_rw [hterm]; exact average_indicator_scaledUniformWeight_eq hm hne mass i

/-- Left marginal of a single lifted minibatch plan $Q_I^\top P^m Q_J$. -/
theorem planLeftMarginal_liftMinibatchPlan {m n : ℕ} (I J : Fin m ↪ Fin n)
    (Pm : Matrix (Fin m) (Fin m) ℝ) (i : Fin n) :
    planLeftMarginal (liftMinibatchPlan I J Pm) i =
      ∑ r : Fin m, (selectionMatrix I).transpose i r * planLeftMarginal Pm r := by
  simp_rw [planLeftMarginal_apply, liftMinibatchPlan_def, Matrix.mul_apply]
  calc
    (∑ j : Fin n, ∑ s : Fin m, (∑ r : Fin m,
        (selectionMatrix I).transpose i r * Pm r s) * selectionMatrix J s j)
      = ∑ s : Fin m, (∑ r : Fin m, (selectionMatrix I).transpose i r * Pm r s) *
          ∑ j : Fin n, selectionMatrix J s j := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ r : Fin m, (selectionMatrix I).transpose i r * ∑ s : Fin m, Pm r s := by
        simp_rw [sum_selectionMatrix_row, mul_one]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm

/-- Right marginal of a single lifted minibatch plan $Q_I^\top P^m Q_J$. -/
theorem planRightMarginal_liftMinibatchPlan {m n : ℕ} (I J : Fin m ↪ Fin n)
    (Pm : Matrix (Fin m) (Fin m) ℝ) (j : Fin n) :
    planRightMarginal (liftMinibatchPlan I J Pm) j =
      ∑ s : Fin m, (selectionMatrix J).transpose j s * planRightMarginal Pm s := by
  have htr : (liftMinibatchPlan I J Pm).transpose = liftMinibatchPlan J I Pm.transpose := by
    rw [liftMinibatchPlan_def, liftMinibatchPlan_def, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [← planLeftMarginal_transpose, htr, planLeftMarginal_liftMinibatchPlan,
    planLeftMarginal_transpose]

private lemma average_lifted_marginal_eq {m n : ℕ} (hm : 0 < m)
    (hne : Nonempty (Fin m ↪ Fin n)) (mass : ℝ)
    (f : (Fin m ↪ Fin n) → (Fin m ↪ Fin n) → Fin n → ℝ)
    (hf : ∀ I J i, f I J i =
      ∑ r : Fin m, (selectionMatrix I).transpose i r * scaledUniformWeight mass m r)
    (i : Fin n) :
    ((Fintype.card (Fin m ↪ Fin n) : ℝ) ^ 2)⁻¹ *
      (∑ I : Fin m ↪ Fin n, ∑ J : Fin m ↪ Fin n, f I J i) =
      scaledUniformWeight mass n i := by
  obtain ⟨e₀⟩ := hne; set N : ℝ := (Fintype.card (Fin m ↪ Fin n) : ℝ)
  have hN_ne : N ≠ 0 := (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨e₀⟩)).ne'
  simp_rw [hf, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  rw [show (N ^ 2)⁻¹ * (N * ∑ I : Fin m ↪ Fin n, ∑ r : Fin m,
      (selectionMatrix I).transpose i r * scaledUniformWeight mass m r) =
    N⁻¹ * ∑ I : Fin m ↪ Fin n, ∑ r : Fin m,
      (selectionMatrix I).transpose i r * scaledUniformWeight mass m r by field_simp [hN_ne]]
  exact average_lifted_scaledUniformWeight_eq hm ⟨e₀⟩ mass i

/-- Left marginal of `averagedMinibatchPlan` when every minibatch plan has uniform left marginal
$\mathbf{u}_m(m_{\mathbf{a}})$ (`minibatch.tex:28-30`, `appendix.tex:74-96`). -/
theorem averagedMinibatchPlan_leftMarginal_eq {m n : ℕ} (hm : 0 < m)
    (hne : Nonempty (Fin m ↪ Fin n)) (mass : ℝ)
    (planSolver : (Fin m ↪ Fin n) → (Fin m ↪ Fin n) → Matrix (Fin m) (Fin m) ℝ)
    (hleft : ∀ I J, planLeftMarginal (planSolver I J) = scaledUniformWeight mass m) (i : Fin n) :
    planLeftMarginal (averagedMinibatchPlan planSolver) i = scaledUniformWeight mass n i := by
  rw [show planLeftMarginal (averagedMinibatchPlan planSolver) i =
      ((Fintype.card (Fin m ↪ Fin n) : ℝ) ^ 2)⁻¹ * ∑ I : Fin m ↪ Fin n, ∑ J : Fin m ↪ Fin n,
        planLeftMarginal (liftMinibatchPlan I J (planSolver I J)) i by
    simp only [planLeftMarginal_apply, averagedMinibatchPlan_apply, ← Finset.mul_sum]
    rw [Finset.sum_comm]; exact congrArg (_ * ·) (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)]
  exact average_lifted_marginal_eq hm hne mass _
    (fun I J i ↦ by rw [planLeftMarginal_liftMinibatchPlan, hleft]) i

/-- Right marginal of `averagedMinibatchPlan` when every minibatch plan has uniform right marginal
$\mathbf{u}_m(m_{\mathbf{b}})$ (`minibatch.tex:28-30`, `appendix.tex:74-96`). -/
theorem averagedMinibatchPlan_rightMarginal_eq {m n : ℕ} (hm : 0 < m)
    (hne : Nonempty (Fin m ↪ Fin n)) (mass : ℝ)
    (planSolver : (Fin m ↪ Fin n) → (Fin m ↪ Fin n) → Matrix (Fin m) (Fin m) ℝ)
    (hright : ∀ I J, planRightMarginal (planSolver I J) = scaledUniformWeight mass m) (j : Fin n) :
    planRightMarginal (averagedMinibatchPlan planSolver) j = scaledUniformWeight mass n j := by
  obtain ⟨e₀⟩ := hne
  rw [show planRightMarginal (averagedMinibatchPlan planSolver) j =
      ((Fintype.card (Fin m ↪ Fin n) : ℝ) ^ 2)⁻¹ * ∑ J : Fin m ↪ Fin n, ∑ I : Fin m ↪ Fin n,
        planRightMarginal (liftMinibatchPlan I J (planSolver I J)) j by
    simp only [planRightMarginal_apply, averagedMinibatchPlan_apply, ← Finset.mul_sum]
    refine congrArg (((Fintype.card (Fin m ↪ Fin n) : ℝ) ^ 2)⁻¹ * ·) ?_
    calc
      (∑ i : Fin n, ∑ I : Fin m ↪ Fin n, ∑ J : Fin m ↪ Fin n,
          liftMinibatchPlan I J (planSolver I J) i j)
        = ∑ I : Fin m ↪ Fin n, ∑ i : Fin n, ∑ J : Fin m ↪ Fin n,
            liftMinibatchPlan I J (planSolver I J) i j := Finset.sum_comm
      _ = ∑ I : Fin m ↪ Fin n, ∑ J : Fin m ↪ Fin n, ∑ i : Fin n,
            liftMinibatchPlan I J (planSolver I J) i j :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ J : Fin m ↪ Fin n, ∑ I : Fin m ↪ Fin n, ∑ i : Fin n,
            liftMinibatchPlan I J (planSolver I J) i j := Finset.sum_comm]
  exact average_lifted_marginal_eq hm ⟨e₀⟩ mass
    (fun J I j ↦ planRightMarginal (liftMinibatchPlan I J (planSolver I J)) j)
    (fun J I j ↦ by rw [planRightMarginal_liftMinibatchPlan, hright]) j

end Papers.arxiv_2103_03606
