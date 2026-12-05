module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nihal TaŞ, Nihal Özgür, "A New
   Generalization of Rhoades' Condition", arXiv:2105.13129 (v1),
   https://arxiv.org/abs/2105.13129. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_13129.FixedPoint
public import Papers.arxiv_2105_13129.Examples

import Mathlib.Tactic

/-!
# Comparisons Between Rhoades' Conditions and Concrete Instantiation

This module formalizes Section 4 of Nihal Taş and Nihal Özgür, *A New Generalization of Rhoades'
Condition* (`arXiv:2105.13129v1`), together with an intended-domain instantiation of the main
fixed point theorem on a non-norm-induced reflexive $S$-Banach space:

1. **Proposition 4.1 (`SNormedSpace.satisfiesS25_of_satisfiesNS25`)**: Every self-mapping
   satisfying $(\mathbf{NS25})$ in an $S$-normed space satisfies $(\mathbf{S25})$ with respect to
   the generated $S$-metric `SNormedSpace.generatedSMetric`.
2. **Proposition 4.2 (`satisfiesNS25_snormOfNorm_of_satisfiesNR25`,
   `satisfiesNS25On_snormOfNorm_of_satisfiesNR25On`)**: Every self-mapping satisfying
   $(\mathbf{NR25})$ on a real normed space satisfies $(\mathbf{NS25})$ with respect to the
   norm-induced $S$-norm `snormOfNorm`.
3. **Theorem 4.1 (`existsUnique_fixedPoint_of_nr25`)**: Equivalence of classical normal
   structure `HasNormalStructure` and `(snormOfNorm X).HasSNormalStructure`
   (`hasNormalStructure_iff_hasSNormalStructure`), deducing Paula Oliveira's fixed point theorem
   for $(\mathbf{NR25})$ in reflexive Banach spaces directly from
   `SNormedSpace.existsUnique_fixedPoint_of_ns25`.
4. **Intended-domain instantiation (`existsUnique_fixedPoint_twistedSNorm_e2_ball`)**:
   Verification that `(E2, twistedSNorm E2)` is a reflexive $S$-Banach space with subadditive
   symmetric gauge and that `Metric.closedBall (0 : E2) 1` has $S$-normal structure, yielding
   a unique fixed point for $x \mapsto \frac{1}{2} x$ via
   `SNormedSpace.existsUnique_fixedPoint_of_ns25`.

## Main declarations

- `SNormedSpace.satisfiesS25_of_satisfiesNS25`.
- `satisfiesNS25_snormOfNorm_of_satisfiesNR25`,
  `satisfiesNS25On_snormOfNorm_of_satisfiesNR25On`.
- `HasNormalStructure`, `hasNormalStructure_def`, `sDiam_snormOfNorm_eq_two_mul_diam`,
  `sRadius_snormOfNorm_eq_two_mul_sSup`, `hasNormalStructure_iff_hasSNormalStructure`,
  `existsUnique_fixedPoint_of_nr25`.
- `isSubadditiveSymmetricGauge_twistedSNorm`, `isReflexiveSBanach_twistedSNorm_e2`,
  `hasNormalStructure_e2_closedBall`, `hasSNormalStructure_twistedSNorm_e2_closedBall`,
  `halfContractionE2Ball`, `existsUnique_fixedPoint_twistedSNorm_e2_ball`.

## Source correspondence

- `snormedspaces_son.tex` (`arXiv:2105.13129v1`, Section 4):
  - Proposition 4.1 (lines 1784–1808): `SNormedSpace.satisfiesS25_of_satisfiesNS25`.
  - Proposition 4.2 (lines 1813–1841): `satisfiesNS25_snormOfNorm_of_satisfiesNR25`,
    `satisfiesNS25On_snormOfNorm_of_satisfiesNR25On`.
  - Theorem 4.1 (lines 1846–1857): `HasNormalStructure`,
    `hasNormalStructure_iff_hasSNormalStructure`, `existsUnique_fixedPoint_of_nr25`.
-/

public section

namespace Papers.arxiv_2105_13129

open Filter Set Topology

/-! ### Proposition 4.1: $(\mathbf{NS25})$ Implies $(\mathbf{S25})$ -/

namespace SNormedSpace

variable {X : Type*} [AddCommGroup X] [Module ℝ X] (S : SNormedSpace X)

/-- Proposition 4.1: if a self-mapping $T : X \to X$ satisfies Rhoades' condition
$(\mathbf{NS25})$ in an $S$-normed space $(X, \Vert \cdot, \cdot, \cdot \Vert)$, then $T$
satisfies $(\mathbf{S25})$ with respect to the generated $S$-metric $S_{\Vert \cdot \Vert}$. -/
theorem satisfiesS25_of_satisfiesNS25 {T : X → X} (hns25 : S.SatisfiesNS25 T) :
    SatisfiesS25 S.generatedSMetric T := by
  rw [satisfiesS25_def]
  intro x y hxy
  have hlt := (S.satisfiesNS25_def T).mp hns25 x y hxy
  simpa only [S.generatedSMetric_self_left] using hlt

end SNormedSpace

/-! ### Proposition 4.2: $(\mathbf{NR25})$ Implies $(\mathbf{NS25})$ for `snormOfNorm` -/

section NormComparisons

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma snormOfNorm_zero_sub (x y : X) :
    (snormOfNorm X).snorm 0 (x - y) (y - x) = 2 * ‖x - y‖ := by
  rw [snormOfNorm_apply, norm_zero, zero_add, norm_sub_rev y x]
  ring

/-- Proposition 4.2 (restricted to a subset $A \subseteq X$): if $T : A \to A$
satisfies $(\mathbf{NR25})$ on a real normed space $X$, then $T$ satisfies $(\mathbf{NS25})$
with respect to the norm-induced $S$-norm `snormOfNorm X`. -/
theorem satisfiesNS25On_snormOfNorm_of_satisfiesNR25On {A : Set X} {T : A → A}
    (hnr25 : SatisfiesNR25On A T) :
    (snormOfNorm X).SatisfiesNS25On A T := by
  rw [(snormOfNorm X).satisfiesNS25On_def]
  intro x y hxy
  have hlt := (satisfiesNR25On_def A T).mp hnr25 x y hxy
  simp only [snormOfNorm_zero_sub, norm_sub_rev (T x : X) (x : X),
    norm_sub_rev (T y : X) (y : X), norm_sub_rev (T y : X) (x : X),
    norm_sub_rev (T x : X) (y : X)]
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  rw [← mul_max_of_nonneg _ _ h2, ← mul_max_of_nonneg _ _ h2, ← mul_max_of_nonneg _ _ h2,
    ← mul_max_of_nonneg _ _ h2]
  linarith

/-- Proposition 4.2: if $T : X \to X$ satisfies $(\mathbf{NR25})$ on a real normed
space $X$, then $T$ satisfies $(\mathbf{NS25})$ with respect to the norm-induced $S$-norm
`snormOfNorm X`. -/
theorem satisfiesNS25_snormOfNorm_of_satisfiesNR25 {T : X → X}
    (hnr25 : SatisfiesNR25 T) :
    (snormOfNorm X).SatisfiesNS25 T := by
  rw [(snormOfNorm X).satisfiesNS25_def]
  intro x y hxy
  have hlt := (satisfiesNR25_def T).mp hnr25 x y hxy
  simp only [snormOfNorm_zero_sub, norm_sub_rev (T x) x, norm_sub_rev (T y) y,
    norm_sub_rev (T y) x, norm_sub_rev (T x) y]
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  rw [← mul_max_of_nonneg _ _ h2, ← mul_max_of_nonneg _ _ h2, ← mul_max_of_nonneg _ _ h2,
    ← mul_max_of_nonneg _ _ h2]
  linarith

/-! ### Theorem 4.1: Normal Structure and Paula Oliveira's Fixed Point Theorem -/

/-- Classical normal structure of a subset $A$ of a real normed space $X$: every bounded, convex
subset $K \subseteq A$ with positive diameter $\mathrm{diam}(K) > 0$ contains a point $u \in K$
such that $\sup_{x \in K} \Vert u - x \Vert < \mathrm{diam}(K)$. -/
def HasNormalStructure (A : Set X) : Prop :=
  ∀ K : Set X, K ⊆ A → Bornology.IsBounded K → Convex ℝ K → 0 < Metric.diam K →
    ∃ u ∈ K, sSup { d : ℝ | ∃ x ∈ K, d = ‖u - x‖ } < Metric.diam K

/-- Definitional unfolding of `HasNormalStructure`. -/
lemma hasNormalStructure_def (A : Set X) :
    HasNormalStructure A =
      (∀ K : Set X, K ⊆ A → Bornology.IsBounded K → Convex ℝ K → 0 < Metric.diam K →
        ∃ u ∈ K, sSup { d : ℝ | ∃ x ∈ K, d = ‖u - x‖ } < Metric.diam K) := by
  unfold HasNormalStructure; rfl

private lemma isSBounded_snormOfNorm_iff {K : Set X} :
    (snormOfNorm X).IsSBounded K ↔ Bornology.IsBounded K := by
  rw [(snormOfNorm X).isSBounded_def, Metric.isBounded_iff]
  simp only [snormOfNorm_zero_sub, dist_eq_norm]
  constructor
  · rintro ⟨r, _, hr⟩
    exact ⟨r, fun x hx y hy ↦ by linarith [hr x hx y hy, norm_nonneg (x - y)]⟩
  · rintro ⟨C, hC⟩
    refine ⟨2 * max C 0 + 1, by positivity, fun x hx y hy ↦ ?_⟩
    have hCmax : C ≤ max C 0 := le_max_left C 0
    linarith [hC hx hy]

/-- On any nonempty bounded subset $K$ of a real normed space, the $S$-diameter with respect to
`snormOfNorm X` equals twice the metric diameter `Metric.diam K`. -/
theorem sDiam_snormOfNorm_eq_two_mul_diam {K : Set X}
    (hK : K.Nonempty) (hbdd : Bornology.IsBounded K) :
    (snormOfNorm X).sDiam K = 2 * Metric.diam K := by
  have hsbdd : (snormOfNorm X).IsSBounded K := isSBounded_snormOfNorm_iff.mpr hbdd
  refine le_antisymm ?_ ?_
  · refine (snormOfNorm X).sDiam_le hK fun x hx y hy ↦ ?_
    rw [snormOfNorm_zero_sub, ← dist_eq_norm]
    have hdist : dist x y ≤ Metric.diam K := Metric.dist_le_diam_of_mem' hbdd.ediam_ne_top hx hy
    linarith
  · have hdiam_le : Metric.diam K ≤ (snormOfNorm X).sDiam K / 2 := by
      refine Metric.diam_le_of_forall_dist_le_of_nonempty hK fun x hx y hy ↦ ?_
      rw [dist_eq_norm]
      have hsn : 2 * ‖x - y‖ ≤ (snormOfNorm X).sDiam K := by
        rw [← snormOfNorm_zero_sub]
        exact (snormOfNorm X).snorm_le_sDiam hsbdd hx hy
      linarith
    linarith

omit [NormedSpace ℝ X] in
private lemma norm_sub_set_nonempty {K : Set X} (hK : K.Nonempty) (u : X) :
    { d : ℝ | ∃ x ∈ K, d = ‖u - x‖ }.Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hK
  exact ⟨‖u - x₀‖, x₀, hx₀, rfl⟩

omit [NormedSpace ℝ X] in
private lemma norm_sub_set_bddAbove {K : Set X} (hbdd : Bornology.IsBounded K) (u : X) :
    BddAbove { d : ℝ | ∃ x ∈ K, d = ‖u - x‖ } := by
  obtain ⟨C, hC⟩ := hbdd.subset_closedBall u
  refine ⟨C, ?_⟩
  rintro d ⟨x, hx, rfl⟩
  have hmem : x ∈ Metric.closedBall u C := hC hx
  rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hmem
  exact hmem

/-- On any nonempty bounded subset $K$ of a real normed space, the $S$-radius relative to $u$
with respect to `snormOfNorm X` equals $2 \sup_{x \in K} \Vert u - x \Vert$. -/
theorem sRadius_snormOfNorm_eq_two_mul_sSup {K : Set X}
    (hK : K.Nonempty) (hbdd : Bornology.IsBounded K) (u : X) :
    (snormOfNorm X).sRadius K u = 2 * sSup { d : ℝ | ∃ x ∈ K, d = ‖u - x‖ } := by
  have hsbdd : (snormOfNorm X).IsSBounded K := isSBounded_snormOfNorm_iff.mpr hbdd
  refine le_antisymm ?_ ?_
  · refine (snormOfNorm X).sRadius_le hK u fun x hx ↦ ?_
    rw [snormOfNorm_zero_sub]
    have hle : ‖u - x‖ ≤ sSup { d : ℝ | ∃ y ∈ K, d = ‖u - y‖ } :=
      le_csSup (norm_sub_set_bddAbove hbdd u) ⟨x, hx, rfl⟩
    linarith
  · have hsup_le : sSup { d : ℝ | ∃ x ∈ K, d = ‖u - x‖ } ≤ (snormOfNorm X).sRadius K u / 2 := by
      refine csSup_le (norm_sub_set_nonempty hK u) ?_
      rintro d ⟨x, hx, rfl⟩
      have hsn : 2 * ‖u - x‖ ≤ (snormOfNorm X).sRadius K u := by
        rw [← snormOfNorm_zero_sub]
        exact (snormOfNorm X).snorm_le_sRadius hK hsbdd u hx
      linarith
    linarith

private lemma nonempty_of_sDiam_snormOfNorm_pos {K : Set X}
    (hpos : 0 < (snormOfNorm X).sDiam K) : K.Nonempty := by
  by_contra hemp
  rw [not_nonempty_iff_eq_empty] at hemp
  subst hemp
  rw [(snormOfNorm X).sDiam_def] at hpos
  have hemp_set : { d : ℝ | ∃ x ∈ (∅ : Set X), ∃ y ∈ (∅ : Set X),
      d = (snormOfNorm X).snorm 0 (x - y) (y - x) } = ∅ := by
    ext d
    simp
  rw [hemp_set, Real.sSup_empty] at hpos
  exact lt_irrefl 0 hpos

omit [NormedSpace ℝ X] in
private lemma nonempty_of_diam_pos {K : Set X} (hpos : 0 < Metric.diam K) : K.Nonempty := by
  by_contra hemp
  rw [not_nonempty_iff_eq_empty] at hemp
  subst hemp
  rw [Metric.diam_empty] at hpos
  exact lt_irrefl 0 hpos

/-- Equivalence of classical normal structure `HasNormalStructure A` and $S$-normal structure
`(snormOfNorm X).HasSNormalStructure A` on any subset $A$ of a real normed space $X$. -/
theorem hasNormalStructure_iff_hasSNormalStructure (A : Set X) :
    HasNormalStructure A ↔ (snormOfNorm X).HasSNormalStructure A := by
  rw [hasNormalStructure_def, (snormOfNorm X).hasSNormalStructure_def]
  constructor
  · intro hnorm K hKA hsbdd hconv hdiam_pos
    have hbdd : Bornology.IsBounded K := isSBounded_snormOfNorm_iff.mp hsbdd
    have hKne : K.Nonempty := nonempty_of_sDiam_snormOfNorm_pos hdiam_pos
    have hdiam_eq : (snormOfNorm X).sDiam K = 2 * Metric.diam K :=
      sDiam_snormOfNorm_eq_two_mul_diam hKne hbdd
    have hdiam_pos' : 0 < Metric.diam K := by linarith
    obtain ⟨u, huK, hu_rad⟩ := hnorm K hKA hbdd hconv hdiam_pos'
    refine ⟨u, (snormOfNorm X).isNonSDiametral_def K u |>.mpr ⟨huK, ?_⟩⟩
    rw [sRadius_snormOfNorm_eq_two_mul_sSup hKne hbdd u, hdiam_eq]
    linarith
  · intro hsnorm K hKA hbdd hconv hdiam_pos
    have hKne : K.Nonempty := nonempty_of_diam_pos hdiam_pos
    have hsbdd : (snormOfNorm X).IsSBounded K := isSBounded_snormOfNorm_iff.mpr hbdd
    have hdiam_eq : (snormOfNorm X).sDiam K = 2 * Metric.diam K :=
      sDiam_snormOfNorm_eq_two_mul_diam hKne hbdd
    have hdiam_pos' : 0 < (snormOfNorm X).sDiam K := by linarith
    obtain ⟨u, hu_nd⟩ := hsnorm K hKA hsbdd hconv hdiam_pos'
    obtain ⟨huK, hu_rad⟩ := ((snormOfNorm X).isNonSDiametral_def K u).mp hu_nd
    rw [sRadius_snormOfNorm_eq_two_mul_sSup hKne hbdd u, hdiam_eq] at hu_rad
    exact ⟨u, huK, by linarith⟩

private lemma sConvergesTo_snormOfNorm_iff {xseq : ℕ → X} {x : X} :
    (snormOfNorm X).SConvergesTo xseq x ↔ Tendsto xseq atTop (𝓝 x) := by
  rw [(snormOfNorm X).sConvergesTo_iff, Metric.tendsto_atTop]
  simp only [snormOfNorm_zero_sub, dist_eq_norm]
  constructor
  · intro h ε hε
    obtain ⟨n₀, hn₀⟩ := h (2 * ε) (by positivity)
    exact ⟨n₀, fun n hn ↦ by linarith [hn₀ n hn]⟩
  · intro h ε hε
    obtain ⟨n₀, hn₀⟩ := h (ε / 2) (half_pos hε)
    exact ⟨n₀, fun n hn ↦ by linarith [hn₀ n hn]⟩

private lemma isSClosed_snormOfNorm_iff {E : Set X} :
    (snormOfNorm X).IsSClosed E ↔ IsClosed E := by
  have hcl : (snormOfNorm X).sClosure E = closure E := by
    ext x
    rw [(snormOfNorm X).mem_sClosure_iff, mem_closure_iff_seq_limit]
    simp_rw [sConvergesTo_snormOfNorm_iff]
  rw [(snormOfNorm X).isSClosed_def, hcl, ← closure_eq_iff_isClosed, eq_comm]

private lemma sContinuousOn_snormOfNorm_iff {A : Set X} {T : A → A} :
    (snormOfNorm X).SContinuousOn A T ↔ Continuous T := by
  rw [(snormOfNorm X).sContinuousOn_def, continuous_iff_seqContinuous]
  simp_rw [sConvergesTo_snormOfNorm_iff]
  constructor
  · intro h xseq x hx
    rw [tendsto_subtype_rng] at hx ⊢
    exact h xseq x hx
  · intro h xseq x hx
    exact tendsto_subtype_rng.mp (h (tendsto_subtype_rng.mpr hx))

/-- Theorem 4.1 (Paula Oliveira's fixed point theorem): if $X$ is a reflexive Banach
space, $A \subseteq X$ is a nonempty, closed, bounded, convex subset with normal structure, and
$T : A \to A$ is continuous and satisfies $(\mathbf{NR25})$, then $T$ has a unique fixed point
in $A$. Deduced directly from `SNormedSpace.existsUnique_fixedPoint_of_ns25`. -/
theorem existsUnique_fixedPoint_of_nr25
    [CompleteSpace X]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    {A : Set X} (hA : A.Nonempty) (hclosed : IsClosed A) (hbdd : Bornology.IsBounded A)
    (hconv : Convex ℝ A) (hnorm : HasNormalStructure A)
    {T : A → A} (hcont : Continuous T) (hnr25 : SatisfiesNR25On A T) :
    ∃! x : A, T x = x := by
  have hsub : (snormOfNorm X).IsSubadditiveSymmetricGauge := by
    rw [(snormOfNorm X).isSubadditiveSymmetricGauge_def]
    intro x y
    simp only [SNormedSpace.symmGauge_apply, snormOfNorm_apply, norm_zero, zero_add, norm_neg]
    have htri := norm_add_le x y
    linarith
  exact (snormOfNorm X).existsUnique_fixedPoint_of_ns25
    ((SNormedSpace.isReflexiveSBanach_of_normed X).mpr hrefl)
    hsub
    hA
    (isSClosed_snormOfNorm_iff.mpr hclosed)
    (isSBounded_snormOfNorm_iff.mpr hbdd)
    hconv
    ((hasNormalStructure_iff_hasSNormalStructure A).mp hnorm)
    (sContinuousOn_snormOfNorm_iff.mpr hcont)
    (satisfiesNS25On_snormOfNorm_of_satisfiesNR25On hnr25)

end NormComparisons

/-! ### Intended-Domain Instantiation on `(E2, twistedSNorm E2)` -/

section ConcreteInstantiation

/-- On any real normed space $X$, `twistedSNorm X` has a subadditive symmetric gauge. -/
theorem isSubadditiveSymmetricGauge_twistedSNorm
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    (twistedSNorm X).IsSubadditiveSymmetricGauge := by
  rw [(twistedSNorm X).isSubadditiveSymmetricGauge_def]
  exact fun x y ↦ twistedSNorm_symmGauge_add_le x y

private lemma twistedSNorm_zero_sub {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (x y : X) :
    (twistedSNorm X).snorm 0 (x - y) (y - x) = 6 * ‖x - y‖ := by
  have h1 : (twistedSNorm X).snorm 0 (x - y) (y - x) = (twistedSNorm X).symmGauge (x - y) := by
    rw [SNormedSpace.symmGauge_apply, neg_sub]
  rw [h1, twistedSNorm_symmGauge]

private lemma sConvergesTo_twistedSNorm_iff
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {xseq : ℕ → X} {x : X} :
    (twistedSNorm X).SConvergesTo xseq x ↔ Tendsto xseq atTop (𝓝 x) := by
  rw [(twistedSNorm X).sConvergesTo_iff, Metric.tendsto_atTop]
  simp only [twistedSNorm_zero_sub, dist_eq_norm]
  constructor
  · intro h ε hε
    obtain ⟨n₀, hn₀⟩ := h (6 * ε) (by positivity)
    exact ⟨n₀, fun n hn ↦ by linarith [hn₀ n hn]⟩
  · intro h ε hε
    obtain ⟨n₀, hn₀⟩ := h (ε / 6) (by positivity)
    exact ⟨n₀, fun n hn ↦ by linarith [hn₀ n hn]⟩

private lemma isSCauchySeq_twistedSNorm_iff
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {xseq : ℕ → X} :
    (twistedSNorm X).IsSCauchySeq xseq ↔ CauchySeq xseq := by
  rw [(twistedSNorm X).isSCauchySeq_def, Metric.cauchySeq_iff]
  constructor
  · intro h ε hε
    obtain ⟨n₀, hn₀⟩ := h (6 * ε) (by positivity)
    refine ⟨n₀, fun m hm n hn ↦ ?_⟩
    have hdiag := hn₀ m m n hm hm hn
    rw [sub_self, twistedSNorm_zero_sub] at hdiag
    rw [dist_eq_norm]
    linarith
  · intro h ε hε
    obtain ⟨n₀, hn₀⟩ := h (ε / 36) (by positivity)
    refine ⟨n₀, fun n m l hn hm hl ↦ ?_⟩
    have htri := (twistedSNorm X).isSMetric_generatedSMetric.triangle (xseq n) (xseq m) (xseq l)
      (xseq n)
    have hself : (twistedSNorm X).generatedSMetric (xseq n) (xseq n) (xseq n) = 0 :=
      (twistedSNorm X).isSMetric_generatedSMetric.self (xseq n)
    have hmn : (twistedSNorm X).generatedSMetric (xseq m) (xseq m) (xseq n) =
        6 * dist (xseq m) (xseq n) := by
      rw [SNormedSpace.generatedSMetric_self_left, twistedSNorm_zero_sub, dist_eq_norm]
    have hln : (twistedSNorm X).generatedSMetric (xseq l) (xseq l) (xseq n) =
        6 * dist (xseq l) (xseq n) := by
      rw [SNormedSpace.generatedSMetric_self_left, twistedSNorm_zero_sub, dist_eq_norm]
    have hd1 : dist (xseq m) (xseq n) < ε / 36 := hn₀ m hm n hn
    have hd2 : dist (xseq l) (xseq n) < ε / 36 := hn₀ l hl n hn
    rw [SNormedSpace.generatedSMetric_apply] at htri
    linarith

private lemma isSComplete_twistedSNorm_of_complete
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] :
    (twistedSNorm X).IsSComplete := by
  rw [(twistedSNorm X).isSComplete_def]
  intro xseq hcauchy
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (isSCauchySeq_twistedSNorm_iff.mp hcauchy)
  exact ⟨x, sConvergesTo_twistedSNorm_iff.mpr hx⟩

private lemma isSClosed_twistedSNorm_iff
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {E : Set X} :
    (twistedSNorm X).IsSClosed E ↔ IsClosed E := by
  have hcl : (twistedSNorm X).sClosure E = closure E := by
    ext x
    rw [(twistedSNorm X).mem_sClosure_iff, mem_closure_iff_seq_limit]
    simp_rw [sConvergesTo_twistedSNorm_iff]
  rw [(twistedSNorm X).isSClosed_def, hcl, ← closure_eq_iff_isClosed, eq_comm]

private lemma isSBounded_twistedSNorm_iff
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X} :
    (twistedSNorm X).IsSBounded K ↔ Bornology.IsBounded K := by
  rw [(twistedSNorm X).isSBounded_def, Metric.isBounded_iff]
  simp only [twistedSNorm_zero_sub, dist_eq_norm]
  constructor
  · rintro ⟨r, _, hr⟩
    exact ⟨r, fun x hx y hy ↦ by linarith [hr x hx y hy, norm_nonneg (x - y)]⟩
  · rintro ⟨C, hC⟩
    refine ⟨6 * max C 0 + 1, by positivity, fun x hx y hy ↦ ?_⟩
    have hCmax : C ≤ max C 0 := le_max_left C 0
    linarith [hC hx hy]

/-- Two-dimensional Euclidean space `E2` equipped with the non-norm-induced $S$-norm
`twistedSNorm E2` is a reflexive $S$-Banach space. -/
theorem isReflexiveSBanach_twistedSNorm_e2 :
    (twistedSNorm E2).IsReflexiveSBanach := by
  have hcomp : (twistedSNorm E2).IsSComplete := isSComplete_twistedSNorm_of_complete E2
  rw [(twistedSNorm E2).sBanach_reflexive_iff hcomp]
  intro K hanti hK
  refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
    (fun n ↦ hanti (Nat.le_succ n)) (fun n ↦ (hK n).1) ?_
    (fun n ↦ isSClosed_twistedSNorm_iff.mp (hK n).2.2.1)
  have hcl0 : IsClosed (K 0) := isSClosed_twistedSNorm_iff.mp (hK 0).2.2.1
  have hbd0 : Bornology.IsBounded (K 0) := isSBounded_twistedSNorm_iff.mp (hK 0).2.1
  exact Metric.isCompact_of_isClosed_isBounded hcl0 hbd0

/-- The closed unit ball `Metric.closedBall (0 : E2) 1` in `E2` has classical normal
structure (via the parallelogram identity). -/
theorem hasNormalStructure_e2_closedBall :
    HasNormalStructure (Metric.closedBall (0 : E2) 1) := by
  rw [hasNormalStructure_def]
  intro K _ hbdd hconv hdiam_pos
  have hKne : K.Nonempty := nonempty_of_diam_pos hdiam_pos
  have hnot_subsing : ¬ K.Subsingleton := by
    intro hsub
    rw [Metric.diam_subsingleton hsub] at hdiam_pos
    exact lt_irrefl 0 hdiam_pos
  rw [Set.Subsingleton] at hnot_subsing
  push Not at hnot_subsing
  obtain ⟨x₁, hx₁K, x₂, hx₂K, hx₁₂⟩ := hnot_subsing
  let u : E2 := (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂
  have huK : u ∈ K := hconv hx₁K hx₂K (by norm_num) (by norm_num) (by norm_num)
  have hd_pos : 0 < ‖x₁ - x₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx₁₂)
  have hd_le_diam : ‖x₁ - x₂‖ ≤ Metric.diam K := by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem' hbdd.ediam_ne_top hx₁K hx₂K
  let r : ℝ := Real.sqrt ((Metric.diam K) ^ 2 - (1 / 4 : ℝ) * ‖x₁ - x₂‖ ^ 2)
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = (Metric.diam K) ^ 2 - (1 / 4 : ℝ) * ‖x₁ - x₂‖ ^ 2 := by
    refine Real.sq_sqrt ?_
    nlinarith [sq_nonneg (Metric.diam K - ‖x₁ - x₂‖)]
  have hr_lt : r < Metric.diam K := by
    have hlt_sq : r ^ 2 < (Metric.diam K) ^ 2 := by nlinarith [sq_pos_of_pos hd_pos]
    nlinarith [Metric.diam_nonneg (s := K)]
  have hsup_le : sSup { d : ℝ | ∃ x ∈ K, d = ‖u - x‖ } ≤ r := by
    refine csSup_le (norm_sub_set_nonempty hKne u) ?_
    rintro d ⟨x, hxK, rfl⟩
    have hpara := parallelogram_law_with_norm ℝ (x₁ - x) (x₂ - x)
    have hsum : (x₁ - x) + (x₂ - x) = (2 : ℝ) • (u - x) := by
      dsimp only [u]
      module
    have hdiff : (x₁ - x) - (x₂ - x) = x₁ - x₂ := by module
    rw [hsum, hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hpara
    have h1 : ‖x₁ - x‖ ≤ Metric.diam K := by
      rw [← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem' hbdd.ediam_ne_top hx₁K hxK
    have h2 : ‖x₂ - x‖ ≤ Metric.diam K := by
      rw [← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem' hbdd.ediam_ne_top hx₂K hxK
    have hsq_le : ‖u - x‖ ^ 2 ≤ r ^ 2 := by
      nlinarith [norm_nonneg (x₁ - x), norm_nonneg (x₂ - x)]
    nlinarith [norm_nonneg (u - x)]
  exact ⟨u, huK, hsup_le.trans_lt hr_lt⟩

/-- The closed unit ball `Metric.closedBall (0 : E2) 1` in `E2` has $S$-normal structure with
respect to `twistedSNorm E2`. -/
theorem hasSNormalStructure_twistedSNorm_e2_closedBall :
    (twistedSNorm E2).HasSNormalStructure (Metric.closedBall (0 : E2) 1) := by
  have hnorm_snormOfNorm :
      (snormOfNorm E2).HasSNormalStructure (Metric.closedBall (0 : E2) 1) :=
    (hasNormalStructure_iff_hasSNormalStructure (Metric.closedBall (0 : E2) 1)).mp
      hasNormalStructure_e2_closedBall
  rw [(twistedSNorm E2).hasSNormalStructure_def]
  rw [(snormOfNorm E2).hasSNormalStructure_def] at hnorm_snormOfNorm
  intro K hKA hsbdd hconv hdiam_pos
  have hbdd : Bornology.IsBounded K := isSBounded_twistedSNorm_iff.mp hsbdd
  have hsbdd_norm : (snormOfNorm E2).IsSBounded K := isSBounded_snormOfNorm_iff.mpr hbdd
  have hKne : K.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    subst hemp
    rw [(twistedSNorm E2).sDiam_def] at hdiam_pos
    have hemp_set : { d : ℝ | ∃ x ∈ (∅ : Set E2), ∃ y ∈ (∅ : Set E2),
        d = (twistedSNorm E2).snorm 0 (x - y) (y - x) } = ∅ := by
      ext d
      simp
    rw [hemp_set, Real.sSup_empty] at hdiam_pos
    exact lt_irrefl 0 hdiam_pos
  have hdiam_eq : (twistedSNorm E2).sDiam K = 3 * (snormOfNorm E2).sDiam K := by
    refine le_antisymm ?_ ?_
    · refine (twistedSNorm E2).sDiam_le hKne fun x hx y hy ↦ ?_
      rw [twistedSNorm_zero_sub]
      have hle : 2 * ‖x - y‖ ≤ (snormOfNorm E2).sDiam K := by
        rw [← snormOfNorm_zero_sub]
        exact (snormOfNorm E2).snorm_le_sDiam hsbdd_norm hx hy
      linarith
    · have hle : (snormOfNorm E2).sDiam K ≤ (twistedSNorm E2).sDiam K / 3 := by
        refine (snormOfNorm E2).sDiam_le hKne fun x hx y hy ↦ ?_
        rw [snormOfNorm_zero_sub]
        have hsn : 6 * ‖x - y‖ ≤ (twistedSNorm E2).sDiam K := by
          rw [← twistedSNorm_zero_sub]
          exact (twistedSNorm E2).snorm_le_sDiam hsbdd hx hy
        linarith
      linarith
  have hdiam_pos' : 0 < (snormOfNorm E2).sDiam K := by linarith
  obtain ⟨u, hu_nd⟩ := hnorm_snormOfNorm K hKA hsbdd_norm hconv hdiam_pos'
  obtain ⟨huK, hu_rad⟩ := ((snormOfNorm E2).isNonSDiametral_def K u).mp hu_nd
  have hrad_eq : (twistedSNorm E2).sRadius K u = 3 * (snormOfNorm E2).sRadius K u := by
    refine le_antisymm ?_ ?_
    · refine (twistedSNorm E2).sRadius_le hKne u fun x hx ↦ ?_
      rw [twistedSNorm_zero_sub]
      have hle : 2 * ‖u - x‖ ≤ (snormOfNorm E2).sRadius K u := by
        rw [← snormOfNorm_zero_sub]
        exact (snormOfNorm E2).snorm_le_sRadius hKne hsbdd_norm u hx
      linarith
    · have hle : (snormOfNorm E2).sRadius K u ≤ (twistedSNorm E2).sRadius K u / 3 := by
        refine (snormOfNorm E2).sRadius_le hKne u fun x hx ↦ ?_
        rw [snormOfNorm_zero_sub]
        have hsn : 6 * ‖u - x‖ ≤ (twistedSNorm E2).sRadius K u := by
          rw [← twistedSNorm_zero_sub]
          exact (twistedSNorm E2).snorm_le_sRadius hKne hsbdd u hx
        linarith
      linarith
  refine ⟨u, ((twistedSNorm E2).isNonSDiametral_def K u).mpr ⟨huK, ?_⟩⟩
  rw [hrad_eq, hdiam_eq]
  linarith

/-- The radial contraction $T(x) = \frac{1}{2} x$ on the closed unit ball
`Metric.closedBall (0 : E2) 1`. -/
noncomputable def halfContractionE2Ball :
    Metric.closedBall (0 : E2) 1 → Metric.closedBall (0 : E2) 1 :=
  fun x ↦ ⟨(1 / 2 : ℝ) • (x : E2), by
    have hx := x.property
    rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith⟩

/-- Definitional unfolding of `halfContractionE2Ball`. -/
lemma halfContractionE2Ball_def (x : Metric.closedBall (0 : E2) 1) :
    (halfContractionE2Ball x : E2) = (1 / 2 : ℝ) • (x : E2) := by
  unfold halfContractionE2Ball; rfl

/-- Coercion evaluation of `halfContractionE2Ball`. -/
@[simp, grind =]
lemma halfContractionE2Ball_coe (x : Metric.closedBall (0 : E2) 1) :
    (halfContractionE2Ball x : E2) = (1 / 2 : ℝ) • (x : E2) := by
  unfold halfContractionE2Ball; rfl

/-- Concrete intended-domain instantiation of Theorem 3.1
(`existsUnique_fixedPoint_of_ns25`): on `(E2, twistedSNorm E2)`, the radial contraction
$x \mapsto \frac{1}{2} x$ on `Metric.closedBall (0 : E2) 1` satisfies all hypotheses of
`SNormedSpace.existsUnique_fixedPoint_of_ns25` and admits a unique fixed point. -/
theorem existsUnique_fixedPoint_twistedSNorm_e2_ball :
    ∃! x : Metric.closedBall (0 : E2) 1, halfContractionE2Ball x = x := by
  let B : Set E2 := Metric.closedBall (0 : E2) 1
  have hB_ne : B.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hB_closed : (twistedSNorm E2).IsSClosed B :=
    isSClosed_twistedSNorm_iff.mpr Metric.isClosed_closedBall
  have hB_bdd : (twistedSNorm E2).IsSBounded B :=
    isSBounded_twistedSNorm_iff.mpr Metric.isBounded_closedBall
  have hB_conv : Convex ℝ B := convex_closedBall (0 : E2) 1
  have hT_cont : (twistedSNorm E2).SContinuousOn B halfContractionE2Ball := by
    rw [(twistedSNorm E2).sContinuousOn_def]
    intro xseq x hx
    rw [sConvergesTo_twistedSNorm_iff] at hx ⊢
    have hsmul : Tendsto (fun n ↦ (1 / 2 : ℝ) • (xseq n : E2)) atTop
        (𝓝 ((1 / 2 : ℝ) • (x : E2))) :=
      hx.const_smul (1 / 2 : ℝ)
    simpa only [halfContractionE2Ball_coe] using hsmul
  have hT_ns25 : (twistedSNorm E2).SatisfiesNS25On B halfContractionE2Ball := by
    rw [(twistedSNorm E2).satisfiesNS25On_def]
    intro x y hxy
    simp only [twistedSNorm_zero_sub, halfContractionE2Ball_coe]
    have hne : (x : E2) ≠ (y : E2) := Subtype.coe_ne_coe.mpr hxy
    have hpos : 0 < ‖(x : E2) - (y : E2)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hdiff : (1 / 2 : ℝ) • (x : E2) - (1 / 2 : ℝ) • (y : E2) =
        (1 / 2 : ℝ) • ((x : E2) - (y : E2)) := by module
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hlt : 6 * ((1 / 2 : ℝ) * ‖(x : E2) - (y : E2)‖) < 6 * ‖(x : E2) - (y : E2)‖ := by
      linarith
    exact lt_of_lt_of_le hlt (le_max_left _ _)
  exact (twistedSNorm E2).existsUnique_fixedPoint_of_ns25
    isReflexiveSBanach_twistedSNorm_e2
    (isSubadditiveSymmetricGauge_twistedSNorm E2)
    hB_ne
    hB_closed
    hB_bdd
    hB_conv
    hasSNormalStructure_twistedSNorm_e2_closedBall
    hT_cont
    hT_ns25

end ConcreteInstantiation

end Papers.arxiv_2105_13129
