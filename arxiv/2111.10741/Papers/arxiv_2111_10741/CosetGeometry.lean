module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salman Ashraf, Qaiser Jahan, "Dilation
   Operators in Besov Spaces over Local Fields", arXiv:2111.10741,
   https://arxiv.org/abs/2111.10741. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_10741.Defs
public import Mathlib.NumberTheory.Padics.PadicNumbers

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.RingHoms
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.NumberTheory.LocalField.Padic

/-!
# Coset Geometry, Discrete Minkowski Inequality, and $p$-adic Non-Vacuity Witness

This module establishes three foundational ingredients used in the localization theorem
(`Section 4`) and non-vacuity verification of Ashraf and Jahan
(`arXiv:2111.10741`):

1. **Countable Coset Enumeration of $K / \mathfrak{P}^i$ (`Section 4`, line 677)**:
   For any nonarchimedean local field $K$, uniformizer $\varpi \in K^\times$, and
   $i \in \mathbb{Z}$, we construct a sequence `cosetReps ϖ hϖ i : ℕ → K` of coset
   representatives of $K / \mathfrak{P}^i$ with `cosetReps ϖ hϖ i 0 = 0`, pairwise disjoint
   cosets $\mathfrak{P}^{k,i} = z^{k,i} + \mathfrak{P}^i$, and
   $\bigcup_{k=0}^\infty \mathfrak{P}^{k,i} = K$. We also prove the overlap multiplicity bound:
   every $x \in K$ lies in at most $\max(1, q^{(i - m)_+})$ translates $z^{k,i} + \mathfrak{P}^m$.
2. **Discrete Minkowski Inequality in $\ell^{r/t}$ (`Section 4`, lines 775--781)**:
   For all $0 < t \le r \le \infty$ and every double sequence $a : \mathbb{N} \to \mathbb{N} \to
   [0, \infty]$,
   $\| (\| a(k, \cdot) \|_{\ell^t})_{k} \|_{\ell^r} \le
   \| (\| a(\cdot, j) \|_{\ell^r})_{j} \|_{\ell^t}$.
3. **Concrete Non-Vacuity Witness on $\mathbb{Q}_p$**:
   For every prime $p$, we construct the standard uniformizer `padicUniformizer p` and an
   explicit fundamental additive character `fundamentalCharPadic p : FundamentalChar ℚ_[p]` of
   conductor $0$.

## Main declarations

* `Papers.arxiv_2111_10741.cosetReps`: countable coset enumeration $z^{k,i}$ of
  $K / \mathfrak{P}^i$.
* `Papers.arxiv_2111_10741.cosetReps_zero`,
  `Papers.arxiv_2111_10741.cosetReps_pairwiseDisjoint`,
  `Papers.arxiv_2111_10741.cosetReps_iUnion_eq`: partition properties of
  $\mathfrak{P}^{k,i} = z^{k,i} + \mathfrak{P}^i$.
* `Papers.arxiv_2111_10741.ncard_mem_cosetReps_vadd_valuationBall_le`,
  `Papers.arxiv_2111_10741.tsum_indicator_cosetReps_vadd_valuationBall_le`: overlap counting
  bounds for shifted balls $z^{k,i} + \mathfrak{P}^m$.
* `Papers.arxiv_2111_10741.eLpNorm_eLpNorm_count_le`: discrete Minkowski inequality for
  $\ell^r(\ell^t)$ when $0 < t \le r \le \infty$.
* `Papers.arxiv_2111_10741.padicUniformizer`,
  `Papers.arxiv_2111_10741.fundamentalCharPadic`: concrete uniformizer and conductor-$0$
  fundamental additive character on $\mathbb{Q}_p$.

## Source correspondence

* `main.tex` (`arXiv:2111.10741`):
  - `Section 4` (line 677): `cosetReps`, `cosetReps_zero`, `cosetReps_pairwiseDisjoint`,
    `cosetReps_iUnion_eq`.
  - `Section 4` (lines 775--781): `eLpNorm_eLpNorm_count_le`.
  - `Section 2.1` (lines 325--346): `padicUniformizer`, `fundamentalCharPadic`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Measure Set Topology ValuativeRel
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2111_10741

/-! ### Countable Coset Enumeration of $K / \mathfrak{P}^i$ -/

section CosetEnumeration

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

private lemma discreteTopology_quotient_valuationBall (i : ℤ) :
    DiscreteTopology (K ⧸ TauCeti.valuationBallAddSubgroup K i) := by
  rw [discreteTopology_iff_isOpen_singleton_zero]
  have himg : (QuotientAddGroup.mk : K → K ⧸ TauCeti.valuationBallAddSubgroup K i) ''
      (TauCeti.valuationBallAddSubgroup K i : Set K) = {0} := by
    ext y
    simp only [mem_image, SetLike.mem_coe, mem_singleton_iff]
    exact ⟨fun ⟨x, hx, hy⟩ ↦ hy ▸ (QuotientAddGroup.eq_zero_iff x).mpr hx,
      fun hy ↦ hy ▸ ⟨0, (TauCeti.valuationBallAddSubgroup K i).zero_mem, rfl⟩⟩
  rw [← himg]
  exact QuotientAddGroup.isOpenMap_coe _
    (TauCeti.valuationBallAddSubgroup_def (F := K) i ▸ isOpen_valuationBall i)

private lemma countable_quotient_valuationBall {ϖ : Kˣ}
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) (i : ℤ) :
    Countable (K ⧸ TauCeti.valuationBallAddSubgroup K i) := by
  let q : K → K ⧸ TauCeti.valuationBallAddSubgroup K i := QuotientAddGroup.mk
  have : DiscreteTopology (K ⧸ TauCeti.valuationBallAddSubgroup K i) :=
    discreteTopology_quotient_valuationBall i
  let B : ℕ → Set K := fun m ↦ ((ϖ ^ (i - (m : ℤ)) : Kˣ) : K) • (𝒪[K] : Set K)
  have hB_eq (m : ℕ) : B m = TauCeti.valuationBall K (i - (m : ℤ)) :=
    (TauCeti.valuationBall_eq_smul_integer hϖ (i - (m : ℤ))).symm
  have hfin (m : ℕ) : (q '' B m).Finite := by
    rw [hB_eq m]
    exact ((isCompact_valuationBall (i - (m : ℤ))).image continuous_quotient_mk').finite_of_discrete
  have huniv : (⋃ m : ℕ, q '' B m) = Set.univ := by
    ext c
    simp only [mem_iUnion, mem_image, mem_univ, iff_true]
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    obtain ⟨n, hn⟩ := TauCeti.exists_mem_localLatticeBox (F := K) (d := 1) (fun _ ↦ x)
    have hxn : x ∈ TauCeti.valuationBall K n :=
      (TauCeti.mem_localLatticeBox_iff.mp hn) 0
    refine ⟨(i - n).toNat, x, ?_, rfl⟩
    rw [hB_eq]
    have hle : i - ((i - n).toNat : ℤ) ≤ n := by omega
    rw [TauCeti.mem_valuationBall_iff] at hxn ⊢
    exact hxn.imp id (WithZero.exp_le_exp.mpr hle).trans
  have hcnt : (Set.univ : Set (K ⧸ TauCeti.valuationBallAddSubgroup K i)).Countable := by
    rw [← huniv]
    exact Set.countable_iUnion fun m ↦ (hfin m).countable
  exact Set.countable_univ_iff.mp hcnt

private lemma infinite_quotient_valuationBall {ϖ : Kˣ}
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) (i : ℤ) :
    Infinite (K ⧸ TauCeti.valuationBallAddSubgroup K i) := by
  let f : ℕ → K ⧸ TauCeti.valuationBallAddSubgroup K i :=
    fun m ↦ QuotientAddGroup.mk (((ϖ ^ (i - (m : ℤ) - 1) : Kˣ) : K))
  refine Infinite.of_injective f fun m₁ m₂ hEq ↦ ?_
  by_contra hne
  wlog hlt : m₁ < m₂ generalizing m₁ m₂
  · exact this m₂ m₁ hEq.symm (Ne.symm hne) (by omega)
  have hdiff : -((ϖ ^ (i - (m₁ : ℤ) - 1) : Kˣ) : K) + ((ϖ ^ (i - (m₂ : ℤ) - 1) : Kˣ) : K) ∈
      TauCeti.valuationBall K i := by
    simpa [f] using QuotientAddGroup.eq.mp hEq
  have hdiff' : -((ϖ ^ (i - (m₁ : ℤ) - 1) : Kˣ) : K) + ((ϖ ^ (i - (m₂ : ℤ) - 1) : Kˣ) : K) ∈
      TauCeti.valuationBall K (i - (m₂ : ℤ)) := by
    rw [TauCeti.mem_valuationBall_iff] at hdiff ⊢
    exact hdiff.imp id (WithZero.exp_le_exp.mpr (by omega)).trans
  have hterm₁ : ((ϖ ^ (i - (m₁ : ℤ) - 1) : Kˣ) : K) ∈
      TauCeti.valuationBall K (i - (m₂ : ℤ)) := by
    have hle1 : i - (m₂ : ℤ) ≤ i - (m₁ : ℤ) - 1 := by omega
    rw [TauCeti.mem_valuationBall_iff]; right
    rw [TauCeti.normalizedValuationWithZero_coe, map_zpow, hϖ, ← ofAdd_zsmul, zsmul_eq_mul,
      mul_one, WithZero.exp_eq_coe_ofAdd]
    exact WithZero.coe_le_coe.mpr (Multiplicative.ofAdd_le.mpr hle1)
  have hterm₂ : ((ϖ ^ (i - (m₂ : ℤ) - 1) : Kˣ) : K) ∈
      TauCeti.valuationBall K (i - (m₂ : ℤ)) := by
    have hsum := TauCeti.add_mem_valuationBall hterm₁ hdiff'
    simpa using hsum
  rw [TauCeti.mem_valuationBall_iff] at hterm₂
  rcases hterm₂ with h0 | hle
  · exact (ϖ ^ (i - (m₂ : ℤ) - 1)).ne_zero h0
  · have hlt2 : ¬ (i - (m₂ : ℤ) ≤ i - (m₂ : ℤ) - 1) := by omega
    rw [TauCeti.normalizedValuationWithZero_coe, map_zpow, hϖ, ← ofAdd_zsmul, zsmul_eq_mul,
      mul_one, WithZero.exp_eq_coe_ofAdd, WithZero.coe_le_coe, Multiplicative.ofAdd_le] at hle
    exact hlt2 hle

private noncomputable def cosetQuotientEquiv {ϖ : Kˣ}
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) (i : ℤ) :
    ℕ ≃ (K ⧸ TauCeti.valuationBallAddSubgroup K i) := by
  have : Countable (K ⧸ TauCeti.valuationBallAddSubgroup K i) :=
    countable_quotient_valuationBall hϖ i
  have : Infinite (K ⧸ TauCeti.valuationBallAddSubgroup K i) :=
    infinite_quotient_valuationBall hϖ i
  let _ : Encodable (K ⧸ TauCeti.valuationBallAddSubgroup K i) := Encodable.ofCountable _
  let _ : Denumerable (K ⧸ TauCeti.valuationBallAddSubgroup K i) :=
    Denumerable.ofEncodableOfInfinite _
  let e : ℕ ≃ (K ⧸ TauCeti.valuationBallAddSubgroup K i) :=
    (Denumerable.eqv (K ⧸ TauCeti.valuationBallAddSubgroup K i)).symm
  exact (Equiv.swap 0 (e.symm 0)).trans e

private lemma cosetQuotientEquiv_zero {ϖ : Kˣ}
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) (i : ℤ) :
    cosetQuotientEquiv hϖ i 0 = 0 := by
  simp [cosetQuotientEquiv]

/-- Countable sequence of coset representatives $z^{k,i} \in K$ ($k \in \mathbb{N}_0$) for
$K / \mathfrak{P}^i$, normalized by $z^{0,i} = 0$ so that $\mathfrak{P}^{0,i} = \mathfrak{P}^i$
(`Section 4`, line 677). -/
noncomputable def cosetReps (ϖ : Kˣ)
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) (i : ℤ) (k : ℕ) : K :=
  if k = 0 then 0 else (cosetQuotientEquiv hϖ i k).out

/-- The zeroth coset representative satisfies $z^{0,i} = 0$. -/
@[simp]
theorem cosetReps_zero (ϖ : Kˣ)
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) (i : ℤ) :
    cosetReps ϖ hϖ i 0 = 0 := by
  simp [cosetReps]

private lemma mk_cosetReps (ϖ : Kˣ)
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) (i : ℤ) (k : ℕ) :
    (QuotientAddGroup.mk (cosetReps ϖ hϖ i k) : K ⧸ TauCeti.valuationBallAddSubgroup K i) =
      cosetQuotientEquiv hϖ i k := by
  by_cases hk : k = 0
  · subst hk
    rw [cosetReps_zero, QuotientAddGroup.mk_zero, cosetQuotientEquiv_zero]
  · simp only [cosetReps, hk, ↓reduceIte]
    exact QuotientAddGroup.out_eq' _

/-- Distinct indices yield disjoint cosets $\mathfrak{P}^{k,i} = z^{k,i} + \mathfrak{P}^i$. -/
theorem cosetReps_pairwiseDisjoint (ϖ : Kˣ)
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) (i : ℤ) :
    Pairwise fun k l ↦
      Disjoint (cosetReps ϖ hϖ i k +ᵥ TauCeti.valuationBall K i)
        (cosetReps ϖ hϖ i l +ᵥ TauCeti.valuationBall K i) := by
  intro k l hkl
  rw [Set.disjoint_left]
  intro x hxk hxl
  rcases hxk with ⟨uk, huk, rfl⟩
  rcases hxl with ⟨ul, hul, heq⟩
  dsimp only at heq
  rw [vadd_eq_add, vadd_eq_add] at heq
  have hsub : -cosetReps ϖ hϖ i k + cosetReps ϖ hϖ i l ∈
      TauCeti.valuationBallAddSubgroup K i := by
    rw [TauCeti.mem_valuationBallAddSubgroup_iff]
    have h1 : -cosetReps ϖ hϖ i k + cosetReps ϖ hϖ i l = uk - ul := by
      calc -cosetReps ϖ hϖ i k + cosetReps ϖ hϖ i l
        _ = (cosetReps ϖ hϖ i l + ul) - cosetReps ϖ hϖ i k - ul := by abel
        _ = (cosetReps ϖ hϖ i k + uk) - cosetReps ϖ hϖ i k - ul := by rw [heq]
        _ = uk - ul := by abel
    rw [h1, sub_eq_add_neg]
    exact TauCeti.add_mem_valuationBall huk (TauCeti.neg_mem_valuationBall hul)
  have hmk : (QuotientAddGroup.mk (cosetReps ϖ hϖ i k) :
      K ⧸ TauCeti.valuationBallAddSubgroup K i) =
      QuotientAddGroup.mk (cosetReps ϖ hϖ i l) :=
    QuotientAddGroup.eq.mpr hsub
  rw [mk_cosetReps, mk_cosetReps] at hmk
  exact hkl ((cosetQuotientEquiv hϖ i).injective hmk)

/-- In particular, the map $k \mapsto z^{k,i}$ is injective. -/
theorem cosetReps_injective (ϖ : Kˣ)
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) (i : ℤ) :
    Function.Injective (cosetReps ϖ hϖ i) := by
  intro k l hkl
  by_contra hne
  have hdisj := cosetReps_pairwiseDisjoint ϖ hϖ i hne
  have hmem : cosetReps ϖ hϖ i k ∈ cosetReps ϖ hϖ i k +ᵥ TauCeti.valuationBall K i :=
    ⟨0, TauCeti.zero_mem_valuationBall i, by simp⟩
  have hmem' : cosetReps ϖ hϖ i k ∈ cosetReps ϖ hϖ i l +ᵥ TauCeti.valuationBall K i := by
    rw [hkl]; exact ⟨0, TauCeti.zero_mem_valuationBall i, by simp⟩
  exact Set.disjoint_left.mp hdisj hmem hmem'

/-- The cosets $\mathfrak{P}^{k,i} = z^{k,i} + \mathfrak{P}^i$ cover $K$:
$\bigcup_{k=0}^\infty \mathfrak{P}^{k,i} = K$. -/
theorem cosetReps_iUnion_eq (ϖ : Kˣ)
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) (i : ℤ) :
    (⋃ k : ℕ, cosetReps ϖ hϖ i k +ᵥ TauCeti.valuationBall K i) = Set.univ := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  let k : ℕ := (cosetQuotientEquiv hϖ i).symm (QuotientAddGroup.mk x)
  refine ⟨k, x - cosetReps ϖ hϖ i k, ?_, by simp⟩
  have hmk : (QuotientAddGroup.mk (cosetReps ϖ hϖ i k) :
      K ⧸ TauCeti.valuationBallAddSubgroup K i) = QuotientAddGroup.mk x := by
    rw [mk_cosetReps]
    exact (cosetQuotientEquiv hϖ i).apply_symm_apply _
  have hmem := QuotientAddGroup.eq.mp hmk
  rw [TauCeti.mem_valuationBallAddSubgroup_iff] at hmem
  rwa [neg_add_eq_sub] at hmem

section OverlapCounting

variable [MeasurableSpace K] [BorelSpace K]

private lemma finset_card_mem_cosetReps_vadd_le (ϖ : Kˣ)
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) (m i : ℤ) (x : K)
    (F : Finset ℕ)
    (hF : ∀ k ∈ F, x ∈ cosetReps ϖ hϖ i k +ᵥ TauCeti.valuationBall K m) :
    F.card ≤ max 1 (Nat.card 𝓀[K] ^ (i - m).toNat) := by
  by_cases him : i ≤ m
  · refine le_trans ?_ (le_max_left 1 _)
    rw [Finset.card_le_one]
    intro k hk l hl
    by_contra hkl
    have hdisj := cosetReps_pairwiseDisjoint ϖ hϖ i hkl
    have hsub : TauCeti.valuationBall K m ⊆ TauCeti.valuationBall K i := fun y hy ↦ by
      rw [TauCeti.mem_valuationBall_iff] at hy ⊢
      exact hy.imp id (WithZero.exp_le_exp.mpr him).trans
    exact Set.disjoint_left.mp hdisj
      (Set.vadd_set_mono hsub (hF k hk)) (Set.vadd_set_mono hsub (hF l hl))
  · push Not at him
    refine le_trans ?_ (le_max_right 1 _)
    let μ : Measure K := TauCeti.localAddHaar K
    let d : ℕ := (i - m).toNat
    have hsub_union : (⋃ k ∈ F, cosetReps ϖ hϖ i k +ᵥ TauCeti.valuationBall K i) ⊆
        x +ᵥ TauCeti.valuationBall K m := by
      intro y hy
      simp only [mem_iUnion, exists_prop] at hy
      rcases hy with ⟨k, hkF, u, hu, rfl⟩
      rcases hF k hkF with ⟨v, hv, hxv⟩
      dsimp only at hxv ⊢
      rw [vadd_eq_add] at hxv ⊢
      refine ⟨u - v, ?_, ?_⟩
      · have hu_m : u ∈ TauCeti.valuationBall K m := by
          rw [TauCeti.mem_valuationBall_iff] at hu ⊢
          exact hu.imp id (WithZero.exp_le_exp.mpr him.le).trans
        rw [sub_eq_add_neg]
        exact TauCeti.add_mem_valuationBall hu_m (TauCeti.neg_mem_valuationBall hv)
      · calc x + (u - v) = (cosetReps ϖ hϖ i k + v) + (u - v) := by rw [← hxv]
          _ = cosetReps ϖ hϖ i k + u := by abel
    have hmeas_ball (n : ℤ) : MeasurableSet (TauCeti.valuationBall K n) :=
      (isOpen_valuationBall n).measurableSet
    have hmeas_coset (k : ℕ) :
        MeasurableSet (cosetReps ϖ hϖ i k +ᵥ TauCeti.valuationBall K i) :=
      (hmeas_ball i).const_vadd _
    have hvol_le : (∑ k ∈ F, μ (cosetReps ϖ hϖ i k +ᵥ TauCeti.valuationBall K i)) ≤
        μ (x +ᵥ TauCeti.valuationBall K m) := by
      rw [← measure_biUnion_finset (fun k _ l _ hkl ↦ cosetReps_pairwiseDisjoint ϖ hϖ i hkl)
        (fun k _ ↦ hmeas_coset k)]
      exact measure_mono hsub_union
    have hmeas_coset_eq (k : ℕ) :
        μ (cosetReps ϖ hϖ i k +ᵥ TauCeti.valuationBall K i) =
          (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-i : ℤ) := by
      rw [measure_vadd, TauCeti.localAddHaar_valuationBall]
    have hmeas_rhs : μ (x +ᵥ TauCeti.valuationBall K m) =
        (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-m : ℤ) := by
      rw [measure_vadd, TauCeti.localAddHaar_valuationBall]
    rw [Finset.sum_congr rfl (fun k _ ↦ hmeas_coset_eq k), Finset.sum_const, nsmul_eq_mul,
      hmeas_rhs] at hvol_le
    have hq_ne_zero : (Nat.card 𝓀[K] : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hq_ne_top : (Nat.card 𝓀[K] : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hmul := mul_le_mul_right hvol_le ((Nat.card 𝓀[K] : ℝ≥0∞) ^ i)
    rw [mul_left_comm ((Nat.card 𝓀[K] : ℝ≥0∞) ^ i) (F.card : ℝ≥0∞),
      ← ENNReal.zpow_add hq_ne_zero hq_ne_top, add_neg_cancel, zpow_zero, mul_one,
      ← ENNReal.zpow_add hq_ne_zero hq_ne_top, show i + -m = (d : ℤ) by omega,
      zpow_natCast] at hmul
    exact_mod_cast hmul

/-- For any $m, i \in \mathbb{Z}$ and $x \in K$, only finitely many translates
$z^{k,i} + \mathfrak{P}^m$ contain $x$. -/
theorem finite_mem_cosetReps_vadd_valuationBall (ϖ : Kˣ)
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) (m i : ℤ) (x : K) :
    {k : ℕ | x ∈ cosetReps ϖ hϖ i k +ᵥ TauCeti.valuationBall K m}.Finite := by
  by_contra hinf
  rw [Set.not_finite] at hinf
  obtain ⟨F, hFsub, hFcard⟩ :=
    hinf.exists_subset_card_eq (max 1 (Nat.card 𝓀[K] ^ (i - m).toNat) + 1)
  have hle := finset_card_mem_cosetReps_vadd_le ϖ hϖ m i x F (fun k hk ↦ hFsub hk)
  omega

/-- Every point $x \in K$ belongs to at most $\max(1, q^{(i - m)_+})$ translates
$z^{k,i} + \mathfrak{P}^m$ (`Section 4`). -/
theorem ncard_mem_cosetReps_vadd_valuationBall_le (ϖ : Kˣ)
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) (m i : ℤ) (x : K) :
    {k : ℕ | x ∈ cosetReps ϖ hϖ i k +ᵥ TauCeti.valuationBall K m}.ncard ≤
      max 1 (Nat.card 𝓀[K] ^ (i - m).toNat) := by
  have hfin := finite_mem_cosetReps_vadd_valuationBall ϖ hϖ m i x
  rw [← hfin.coe_toFinset, Set.ncard_coe_finset]
  exact finset_card_mem_cosetReps_vadd_le ϖ hϖ m i x hfin.toFinset
    (fun k hk ↦ (hfin.mem_toFinset).mp hk)

/-- Counting-sum form of the coset overlap bound:
$\sum_{k=0}^\infty \mathbf{1}_{z^{k,i} + \mathfrak{P}^m}(x) \le \max(1, q^{(i - m)_+})$. -/
theorem tsum_indicator_cosetReps_vadd_valuationBall_le (ϖ : Kˣ)
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) (m i : ℤ) (x : K) :
    (∑' k : ℕ, (cosetReps ϖ hϖ i k +ᵥ TauCeti.valuationBall K m).indicator (1 : K → ℝ≥0∞) x) ≤
      max 1 (Nat.card 𝓀[K] ^ (i - m).toNat) := by
  have hfin := finite_mem_cosetReps_vadd_valuationBall ϖ hϖ m i x
  rw [tsum_eq_sum (s := hfin.toFinset)]
  · calc (∑ k ∈ hfin.toFinset,
          (cosetReps ϖ hϖ i k +ᵥ TauCeti.valuationBall K m).indicator (1 : K → ℝ≥0∞) x)
      _ ≤ ∑ _k ∈ hfin.toFinset, (1 : ℝ≥0∞) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          by_cases hx : x ∈ cosetReps ϖ hϖ i k +ᵥ TauCeti.valuationBall K m
          · simp [hx]
          · simp [hx]
      _ = (hfin.toFinset.card : ℝ≥0∞) := by simp
      _ ≤ (max 1 (Nat.card 𝓀[K] ^ (i - m).toNat) : ℕ) := by
          exact_mod_cast finset_card_mem_cosetReps_vadd_le ϖ hϖ m i x hfin.toFinset
            (fun k hk ↦ (hfin.mem_toFinset).mp hk)
      _ = max 1 (Nat.card 𝓀[K] ^ (i - m).toNat) := rfl
  · intro k hk
    have hnot : x ∉ cosetReps ϖ hϖ i k +ᵥ TauCeti.valuationBall K m := by
      simpa [hfin.mem_toFinset] using hk
    simp [hnot]

end OverlapCounting

end CosetEnumeration

/-! ### Discrete Minkowski Inequality in $\ell^{r/t}$ -/

section DiscreteMinkowski

private lemma eLpNorm_top_count_eq_iSup (f : ℕ → ℝ≥0∞) :
    MeasureTheory.eLpNorm f ⊤ Measure.count = ⨆ k : ℕ, f k := by
  rw [MeasureTheory.eLpNorm_exponent_top Measurable.of_discrete.aestronglyMeasurable,
    MeasureTheory.eLpNormEssSup_count]
  simp only [eNorm_eq_self]

private lemma eLpNorm_count_eq_lintegral_rpow {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤)
    (f : ℕ → ℝ≥0∞) :
    MeasureTheory.eLpNorm f p Measure.count =
      (∫⁻ k : ℕ, (f k) ^ p.toReal ∂Measure.count) ^ (1 / p.toReal) := by
  rw [MeasureTheory.eLpNorm_eq_eLpNorm' hp0 hptop Measurable.of_discrete.aestronglyMeasurable,
    MeasureTheory.eLpNorm'_eq_lintegral_eNorm]
  simp only [eNorm_eq_self]

private lemma eLpNorm_tsum_count_le {q : ℝ≥0∞} (hq1 : 1 ≤ q) (b : ℕ → ℕ → ℝ≥0∞) :
    MeasureTheory.eLpNorm (fun k : ℕ ↦ ∑' j : ℕ, b j k) q Measure.count ≤
      ∑' j : ℕ, MeasureTheory.eLpNorm (fun k : ℕ ↦ b j k) q Measure.count := by
  let s : ℕ → ℕ → ℝ≥0∞ := fun N k ↦ ∑ j ∈ Finset.range N, b j k
  have hmono : ∀ k : ℕ, Monotone (fun N : ℕ ↦ s N k) := fun k M N hMN ↦
    Finset.sum_le_sum_of_subset (Finset.range_mono hMN)
  have hsup : (fun k : ℕ ↦ ∑' j : ℕ, b j k) = fun k : ℕ ↦ ⨆ N : ℕ, s N k := by
    ext k
    exact ENNReal.tsum_eq_iSup_nat
  rw [hsup, MeasureTheory.eLpNorm_iSup_eq_iSup_eLpNorm
    (fun _ ↦ Measurable.of_discrete.aemeasurable) (Filter.Eventually.of_forall hmono)]
  refine iSup_le fun N ↦ ?_
  have hfin : MeasureTheory.eLpNorm (s N) q Measure.count ≤
      ∑ j ∈ Finset.range N, MeasureTheory.eLpNorm (fun k : ℕ ↦ b j k) q Measure.count := by
    induction N with
    | zero =>
      simp [s]
    | succ N ih =>
      have hs_eq : s (N + 1) = s N + fun k : ℕ ↦ b N k := by
        ext k
        simp [s, Finset.sum_range_succ]
      rw [hs_eq, Finset.sum_range_succ]
      exact (MeasureTheory.eLpNorm_add_le hq1).trans (add_le_add_left ih _)
  exact hfin.trans (sum_le_tsum _)

/-- Discrete Minkowski inequality in $\ell^{r/t}$ (`Section 4`, lines 775--781): for all
$0 < t \le r \le \infty$ and every nonnegative double sequence $a : \mathbb{N} \to \mathbb{N}
\to [0, \infty]$,
$$\| (\| a(k, \cdot) \|_{\ell^t})_{k \in \mathbb{N}_0} \|_{\ell^r} \le
  \| (\| a(\cdot, j) \|_{\ell^r})_{j \in \mathbb{N}_0} \|_{\ell^t}.$$ -/
theorem eLpNorm_eLpNorm_count_le {t r : ℝ≥0∞} (ht : 0 < t) (htr : t ≤ r)
    (a : ℕ → ℕ → ℝ≥0∞) :
    MeasureTheory.eLpNorm (fun k : ℕ ↦ MeasureTheory.eLpNorm (fun j : ℕ ↦ a k j) t Measure.count)
      r Measure.count ≤
    MeasureTheory.eLpNorm (fun j : ℕ ↦ MeasureTheory.eLpNorm (fun k : ℕ ↦ a k j) r Measure.count)
      t Measure.count := by
  by_cases hr_top : r = ⊤
  · subst hr_top
    rw [eLpNorm_top_count_eq_iSup]
    refine iSup_le fun k ↦
      MeasureTheory.eLpNorm_mono_eNorm Measurable.of_discrete.aestronglyMeasurable fun j ↦ ?_
    simp only [eNorm_eq_self, eLpNorm_top_count_eq_iSup]
    exact le_iSup (fun k' ↦ a k' j) k
  · have ht_top : t ≠ ⊤ := ne_top_of_le_ne_top hr_top htr
    have ht0 : t ≠ 0 := ht.ne'
    have hr0 : r ≠ 0 := (lt_of_lt_of_le ht htr).ne'
    set τ : ℝ := t.toReal
    set ρ : ℝ := r.toReal
    have hτ_pos : 0 < τ := ENNReal.toReal_pos ht0 ht_top
    have hρ_pos : 0 < ρ := ENNReal.toReal_pos hr0 hr_top
    have hτρ : τ ≤ ρ := (ENNReal.toReal_le_toReal ht_top hr_top).mpr htr
    set p : ℝ := ρ / τ
    have hp1 : 1 ≤ p := (one_le_div hτ_pos).mpr hτρ
    have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp1
    let q : ℝ≥0∞ := ENNReal.ofReal p
    have hq1 : 1 ≤ q := by simpa [q] using ENNReal.ofReal_le_ofReal hp1
    have hq0 : q ≠ 0 := (lt_of_lt_of_le zero_lt_one hq1).ne'
    have hq_top : q ≠ ⊤ := ENNReal.ofReal_ne_top
    have hq_toReal : q.toReal = p := ENNReal.toReal_ofReal hp_pos.le
    rw [← ENNReal.rpow_le_rpow_iff hτ_pos]
    let b : ℕ → ℕ → ℝ≥0∞ := fun j k ↦ (a k j) ^ τ
    have hlhs_eq : (MeasureTheory.eLpNorm
        (fun k : ℕ ↦ MeasureTheory.eLpNorm (fun j : ℕ ↦ a k j) t Measure.count)
        r Measure.count) ^ τ =
        MeasureTheory.eLpNorm (fun k : ℕ ↦ ∫⁻ j : ℕ, b j k ∂Measure.count) q Measure.count := by
      rw [eLpNorm_count_eq_lintegral_rpow hr0 hr_top,
        eLpNorm_count_eq_lintegral_rpow hq0 hq_top, hq_toReal, ← ENNReal.rpow_mul,
        show (1 / ρ) * τ = 1 / p by dsimp [p]; field_simp]
      congr 1
      refine lintegral_congr fun k ↦ ?_
      rw [eLpNorm_count_eq_lintegral_rpow ht0 ht_top, ← ENNReal.rpow_mul,
        show (1 / τ) * ρ = p by dsimp [p]; field_simp]
    have hrhs_eq : (MeasureTheory.eLpNorm
        (fun j : ℕ ↦ MeasureTheory.eLpNorm (fun k : ℕ ↦ a k j) r Measure.count)
        t Measure.count) ^ τ =
        ∫⁻ j : ℕ, MeasureTheory.eLpNorm (fun k : ℕ ↦ b j k) q Measure.count ∂Measure.count := by
      rw [eLpNorm_count_eq_lintegral_rpow ht0 ht_top, ← ENNReal.rpow_mul,
        one_div_mul_cancel hτ_pos.ne', ENNReal.rpow_one]
      refine lintegral_congr fun j ↦ ?_
      rw [eLpNorm_count_eq_lintegral_rpow hr0 hr_top,
        eLpNorm_count_eq_lintegral_rpow hq0 hq_top, hq_toReal, ← ENNReal.rpow_mul,
        show (1 / ρ) * τ = 1 / p by dsimp [p]; field_simp]
      congr 1
      refine lintegral_congr fun k ↦ ?_
      dsimp only [b]
      rw [← ENNReal.rpow_mul]
      change (a k j) ^ ρ = (a k j) ^ (τ * p)
      congr 1
      dsimp only [p, ρ, τ]
      exact (mul_div_cancel₀ r.toReal hτ_pos.ne').symm
    rw [hlhs_eq, hrhs_eq, lintegral_count]
    calc MeasureTheory.eLpNorm (fun k : ℕ ↦ ∫⁻ j : ℕ, b j k ∂Measure.count) q Measure.count
      _ = MeasureTheory.eLpNorm (fun k : ℕ ↦ ∑' j : ℕ, b j k) q Measure.count := by
          congr 1; ext k; exact lintegral_count _
      _ ≤ ∑' j : ℕ, MeasureTheory.eLpNorm (fun k : ℕ ↦ b j k) q Measure.count :=
          eLpNorm_tsum_count_le hq1 b

end DiscreteMinkowski

/-! ### Concrete Non-Vacuity Witness on $\mathbb{Q}_p$ -/

section PadicWitness

variable (p : ℕ) [Fact (Nat.Prime p)]

/-- The standard uniformizer $\varpi = p \in \mathbb{Q}_p^\times$. -/
noncomputable def padicUniformizer : ℚ_[p]ˣ :=
  Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero)

theorem padicUniformizer_def :
    padicUniformizer p =
      Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero) := by
  rw [padicUniformizer]

@[simp]
theorem coe_padicUniformizer : ((padicUniformizer p : ℚ_[p]ˣ) : ℚ_[p]) = (p : ℚ_[p]) := by
  rw [padicUniformizer_def, Units.val_mk0]

/-- The standard uniformizer $p \in \mathbb{Q}_p^\times$ has normalized valuation `ofAdd 1`. -/
theorem normalizedValuation_padicUniformizer :
    TauCeti.normalizedValuation ℚ_[p] (padicUniformizer p) = .ofAdd 1 := by
  have h := Padic.toAdd_normalizedValuation_mk0_natCast_pow (p := p) 1
    (by simp [(Fact.out : Nat.Prime p).ne_zero])
  simp only [pow_one] at h
  rw [← ofAdd_toAdd (TauCeti.normalizedValuation ℚ_[p] (padicUniformizer p)),
    padicUniformizer_def, h]
  rfl

private lemma exists_nat_pow_mul_norm_le_one (x : ℚ_[p]) :
    ∃ n : ℕ, ‖(p : ℚ_[p]) ^ n * x‖ ≤ 1 := by
  have hp_gt_one : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖x‖ hp_gt_one
  refine ⟨n, ?_⟩
  rw [norm_mul, norm_pow, Padic.norm_p]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  calc ((p : ℝ)⁻¹) ^ n * ‖x‖
    _ ≤ ((p : ℝ)⁻¹) ^ n * (p : ℝ) ^ n :=
        mul_le_mul_of_nonneg_left hn.le (by positivity)
    _ = ((p : ℝ)⁻¹ * (p : ℝ)) ^ n := by rw [mul_pow]
    _ = 1 := by rw [inv_mul_cancel₀ hp_pos.ne', one_pow]

private noncomputable def padicPrincipalShift (x : ℚ_[p]) : ℕ := by
  classical
  exact Nat.find (exists_nat_pow_mul_norm_le_one p x)

private lemma padicPrincipalShift_spec (x : ℚ_[p]) :
    ‖(p : ℚ_[p]) ^ padicPrincipalShift p x * x‖ ≤ 1 := by
  classical
  exact Nat.find_spec (exists_nat_pow_mul_norm_le_one p x)

private lemma padicPrincipalShift_le {x : ℚ_[p]} {n : ℕ}
    (hn : ‖(p : ℚ_[p]) ^ n * x‖ ≤ 1) :
    padicPrincipalShift p x ≤ n := by
  classical
  exact Nat.find_min' (exists_nat_pow_mul_norm_le_one p x) hn

private noncomputable def padicPrincipalRat (x : ℚ_[p]) : ℚ :=
  let n := padicPrincipalShift p x
  let y : ℤ_[p] := Padic.lift ((p : ℚ_[p]) ^ n * x) (padicPrincipalShift_spec p x)
  (PadicInt.appr y n : ℚ) / (p ^ n : ℚ)

private lemma padicPrincipalRat_eq_div (x : ℚ_[p]) (N : ℕ) (hN : padicPrincipalShift p x ≤ N) :
    padicPrincipalRat p x =
      (((PadicInt.appr (Padic.lift ((p : ℚ_[p]) ^ padicPrincipalShift p x * x)
        (padicPrincipalShift_spec p x)) (padicPrincipalShift p x) : ℤ) *
        (p : ℤ) ^ (N - padicPrincipalShift p x) : ℤ) : ℚ) / (p ^ N : ℚ) := by
  have hp_rat_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero
  dsimp only [padicPrincipalRat]
  rw [Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_natCast]
  conv_rhs => rhs; rw [← Nat.add_sub_of_le hN, pow_add]
  exact (mul_div_mul_right _ _ (pow_ne_zero (N - padicPrincipalShift p x) hp_rat_ne)).symm

private lemma padicPrincipalRat_approx (x : ℚ_[p]) :
    ‖x - (padicPrincipalRat p x : ℚ_[p])‖ ≤ 1 := by
  dsimp only [padicPrincipalRat]
  set n := padicPrincipalShift p x
  set y : ℤ_[p] := Padic.lift ((p : ℚ_[p]) ^ n * x) (padicPrincipalShift_spec p x)
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec n y)
  have hcoe : ((p : ℚ_[p]) ^ n * x) - (PadicInt.appr y n : ℚ_[p]) =
      (p : ℚ_[p]) ^ n * (w : ℚ_[p]) := by
    have h := congrArg ((↑) : ℤ_[p] → ℚ_[p]) hw
    simpa [y] using h
  have hp_pow_ne : (p : ℚ_[p]) ^ n ≠ 0 :=
    pow_ne_zero n (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero)
  have hdiff_eq : x - (((PadicInt.appr y n : ℚ) / (p ^ n : ℚ) : ℚ) : ℚ_[p]) = (w : ℚ_[p]) := by
    push_cast
    apply mul_left_cancel₀ hp_pow_ne
    calc (p : ℚ_[p]) ^ n * (x - (PadicInt.appr y n : ℚ_[p]) / (p : ℚ_[p]) ^ n)
      _ = (p : ℚ_[p]) ^ n * x -
            (p : ℚ_[p]) ^ n * ((PadicInt.appr y n : ℚ_[p]) / (p : ℚ_[p]) ^ n) := by ring
      _ = (p : ℚ_[p]) ^ n * x - (PadicInt.appr y n : ℚ_[p]) := by
          rw [mul_div_cancel₀ _ hp_pow_ne]
      _ = (p : ℚ_[p]) ^ n * (w : ℚ_[p]) := hcoe
  rw [hdiff_eq]
  exact w.2

private lemma padicPrincipalRat_of_norm_le_one {x : ℚ_[p]} (hx : ‖x‖ ≤ 1) :
    padicPrincipalRat p x = 0 := by
  have hn0 : padicPrincipalShift p x = 0 :=
    Nat.eq_zero_of_le_zero (padicPrincipalShift_le p (by simpa using hx))
  dsimp only [padicPrincipalRat]
  simp [hn0, PadicInt.appr]

private lemma padicPrincipalRat_inv_prime :
    padicPrincipalRat p ((p : ℚ_[p])⁻¹) = 1 / (p : ℚ) := by
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero
  have hn1 : padicPrincipalShift p ((p : ℚ_[p])⁻¹) = 1 := by
    have h1 : ‖(p : ℚ_[p]) ^ 1 * (p : ℚ_[p])⁻¹‖ ≤ 1 := by
      rw [pow_one, mul_inv_cancel₀ hp_ne, norm_one]
    have hnot0 : ¬ ‖(p : ℚ_[p]) ^ 0 * (p : ℚ_[p])⁻¹‖ ≤ 1 := by
      rw [pow_zero, one_mul, norm_inv, Padic.norm_p, inv_inv]
      have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
      linarith
    have hle := padicPrincipalShift_le p h1
    have hne0 : padicPrincipalShift p ((p : ℚ_[p])⁻¹) ≠ 0 := by
      intro h0
      exact hnot0 (h0 ▸ padicPrincipalShift_spec p ((p : ℚ_[p])⁻¹))
    omega
  rw [padicPrincipalRat_eq_div p ((p : ℚ_[p])⁻¹) 1 (by omega)]
  have hlift_eq : Padic.lift ((p : ℚ_[p]) ^ padicPrincipalShift p ((p : ℚ_[p])⁻¹) * (p : ℚ_[p])⁻¹)
      (padicPrincipalShift_spec p ((p : ℚ_[p])⁻¹)) = (1 : ℤ_[p]) := by
    ext
    simp [hn1, mul_inv_cancel₀ hp_ne]
  have happr_eq : (1 : ℤ_[p]).appr 1 = 1 := by
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec 1 (1 : ℤ_[p]))
    have happr_lt : ((1 : ℤ_[p]).appr 1 : ℤ) < p := by
      have h := PadicInt.appr_lt (1 : ℤ_[p]) 1
      rw [pow_one] at h
      exact_mod_cast h
    have happr_nonneg : (0 : ℤ) ≤ ((1 : ℤ_[p]).appr 1 : ℤ) := Nat.cast_nonneg _
    have hw_eq : (1 : ℤ_[p]) - ((1 : ℤ_[p]).appr 1 : ℤ_[p]) = (p : ℤ_[p]) * w := by
      simpa using hw
    have hmod : ((1 - ((1 : ℤ_[p]).appr 1 : ℤ) : ℤ) : ZMod p) = 0 := by
      have h := congrArg (PadicInt.toZMod (p := p)) hw_eq
      simpa [map_sub, map_one, map_natCast, map_mul, ZMod.natCast_self] using h
    have hdvd : (p : ℤ) ∣ (1 - ((1 : ℤ_[p]).appr 1 : ℤ)) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hmod
    rcases hdvd with ⟨k, hk⟩
    have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast (Fact.out : Nat.Prime p).two_le
    rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
    · have : k ≤ -1 := by omega
      nlinarith
    · simp at hk
      omega
    · have : 1 ≤ k := by omega
      nlinarith
  simp_rw [hlift_eq, hn1, happr_eq]
  simp

private lemma exists_int_sub_padicPrincipalRat_add (x y : ℚ_[p]) :
    ∃ k : ℤ, padicPrincipalRat p (x + y) - (padicPrincipalRat p x + padicPrincipalRat p y) = k := by
  let n₁ := padicPrincipalShift p x
  let n₂ := padicPrincipalShift p y
  let n₃ := padicPrincipalShift p (x + y)
  let N := max n₃ (max n₁ n₂)
  let a₁ : ℤ := (PadicInt.appr (Padic.lift ((p : ℚ_[p]) ^ n₁ * x)
    (padicPrincipalShift_spec p x)) n₁ : ℤ) * (p : ℤ) ^ (N - n₁)
  let a₂ : ℤ := (PadicInt.appr (Padic.lift ((p : ℚ_[p]) ^ n₂ * y)
    (padicPrincipalShift_spec p y)) n₂ : ℤ) * (p : ℤ) ^ (N - n₂)
  let a₃ : ℤ := (PadicInt.appr (Padic.lift ((p : ℚ_[p]) ^ n₃ * (x + y))
    (padicPrincipalShift_spec p (x + y))) n₃ : ℤ) * (p : ℤ) ^ (N - n₃)
  have hp_rat_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero
  set z : ℚ := padicPrincipalRat p (x + y) - (padicPrincipalRat p x + padicPrincipalRat p y)
  have hz_form : z = ((a₃ - (a₁ + a₂) : ℤ) : ℚ) / (p ^ N : ℚ) := by
    dsimp only [z]
    rw [padicPrincipalRat_eq_div p (x + y) N (le_max_left _ _),
      padicPrincipalRat_eq_div p x N (le_trans (le_max_left _ _) (le_max_right _ _)),
      padicPrincipalRat_eq_div p y N (le_trans (le_max_right _ _) (le_max_right _ _))]
    dsimp only [a₁, a₂, a₃, n₁, n₂, n₃]
    push_cast
    ring
  have hz_norm : ‖(z : ℚ_[p])‖ ≤ 1 := by
    have hdecomp : (z : ℚ_[p]) =
        ((padicPrincipalRat p (x + y) : ℚ_[p]) - (x + y)) +
        (x - (padicPrincipalRat p x : ℚ_[p])) +
        (y - (padicPrincipalRat p y : ℚ_[p])) := by
      simp only [z]; push_cast; ring
    rw [hdecomp]
    refine (Padic.nonarchimedean _ _).trans (max_le ?_ (padicPrincipalRat_approx p y))
    refine (Padic.nonarchimedean _ _).trans (max_le ?_ (padicPrincipalRat_approx p x))
    rw [norm_sub_rev]
    exact padicPrincipalRat_approx p (x + y)
  let w : ℤ_[p] := Padic.lift (z : ℚ_[p]) hz_norm
  have hw_eq : w * (p : ℤ_[p]) ^ N = ((a₃ - (a₁ + a₂) : ℤ) : ℤ_[p]) := by
    ext
    have hw_coe : (w : ℚ_[p]) = (z : ℚ_[p]) := rfl
    rw [PadicInt.coe_mul, hw_coe, hz_form]
    push_cast
    exact div_mul_cancel₀ _ (pow_ne_zero N (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero))
  have hmod : ((a₃ - (a₁ + a₂) : ℤ) : ZMod (p ^ N)) = 0 := by
    have h := congrArg (PadicInt.toZModPow (p := p) N) hw_eq
    have hpN_zero : PadicInt.toZModPow (p := p) N ((p : ℤ_[p]) ^ N) = 0 := by
      rw [map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self]
    rw [map_mul, hpN_zero, mul_zero, map_intCast] at h
    exact h.symm
  have hdvd : ((p ^ N : ℕ) : ℤ) ∣ (a₃ - (a₁ + a₂)) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ N)).mp hmod
  rcases hdvd with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  rw [hz_form, hk]
  push_cast
  exact mul_div_cancel_left₀ _ (pow_ne_zero N hp_rat_ne)

private noncomputable def padicAddCharFun (x : ℚ_[p]) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (padicPrincipalRat p x : ℝ))

private lemma padicAddCharFun_zero : padicAddCharFun p 0 = 1 := by
  simp [padicAddCharFun, padicPrincipalRat_of_norm_le_one p (by simp : ‖(0 : ℚ_[p])‖ ≤ 1)]

private lemma padicAddCharFun_add (x y : ℚ_[p]) :
    padicAddCharFun p (x + y) = padicAddCharFun p x * padicAddCharFun p y := by
  obtain ⟨k, hk⟩ := exists_int_sub_padicPrincipalRat_add p x y
  have hrat : (padicPrincipalRat p (x + y) : ℝ) =
      (padicPrincipalRat p x : ℝ) + (padicPrincipalRat p y : ℝ) + (k : ℝ) := by
    have hk' : padicPrincipalRat p (x + y) =
        padicPrincipalRat p x + padicPrincipalRat p y + k := sub_eq_iff_eq_add'.mp hk
    exact_mod_cast hk'
  simp only [padicAddCharFun, hrat]
  have hexp_eq : 2 * Real.pi * Complex.I *
      (((padicPrincipalRat p x : ℝ) + (padicPrincipalRat p y : ℝ) + (k : ℝ) : ℝ) : ℂ) =
      (2 * Real.pi * Complex.I * (padicPrincipalRat p x : ℝ) +
       2 * Real.pi * Complex.I * (padicPrincipalRat p y : ℝ)) +
      (k : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [Complex.ofReal_add, Complex.ofReal_add, Complex.ofReal_intCast]
    ring
  rw [hexp_eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_add]

private noncomputable def padicAddChar : AddChar ℚ_[p] ℂ where
  toFun := padicAddCharFun p
  map_zero_eq_one' := padicAddCharFun_zero p
  map_add_eq_mul' := padicAddCharFun_add p

private lemma padicAddChar_apply (x : ℚ_[p]) :
    padicAddChar p x = Complex.exp (2 * Real.pi * Complex.I * (padicPrincipalRat p x : ℝ)) :=
  rfl

private lemma padicAddChar_eq_one_of_mem_valuationBall_zero {x : ℚ_[p]}
    (hx : x ∈ TauCeti.valuationBall ℚ_[p] 0) : padicAddChar p x = 1 := by
  rw [TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le] at hx
  have hx' : (TauCeti.normalizedAbsoluteValue ℚ_[p] x : ℝ≥0) ≤
      ((Nat.card 𝓀[ℚ_[p]] : ℚ≥0) ^ (-0 : ℤ) : ℝ≥0) := by
    exact_mod_cast hx
  rw [Padic.normalizedAbsoluteValue_eq_nnnorm p x] at hx'
  simp only [neg_zero, zpow_zero] at hx'
  have hx1 : ‖x‖ ≤ 1 := hx'
  simp [padicAddChar_apply, padicPrincipalRat_of_norm_le_one p hx1]

private lemma exp_two_pi_I_div_prime_ne_one :
    Complex.exp (2 * Real.pi * Complex.I / (p : ℂ)) ≠ 1 := by
  rw [ne_eq, Complex.exp_eq_one_iff]
  rintro ⟨k, hk⟩
  have h2pi : (2 * Real.pi * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h1 : 1 / (p : ℂ) = (k : ℂ) := by
    apply mul_left_cancel₀ h2pi
    calc (2 * Real.pi * Complex.I) * (1 / (p : ℂ))
      _ = 2 * Real.pi * Complex.I / (p : ℂ) := by ring
      _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
      _ = (2 * Real.pi * Complex.I) * (k : ℂ) := by ring
  have h2 : (1 : ℝ) = (k : ℝ) * (p : ℝ) := by
    have hp_c : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero
    have h1' : (1 : ℂ) = (k : ℂ) * (p : ℂ) := (div_eq_iff hp_c).mp h1
    exact_mod_cast h1'
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).two_le
  rcases le_or_gt k 0 with hk0 | hk1
  · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
    nlinarith
  · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    nlinarith

/-- Explicit fundamental additive character $\chi_p : \mathbb{Q}_p \to \mathbb{C}^\times$ of
conductor $0$, defined by $\chi_p(x) = \exp(2\pi i \{x\}_p)$ via the $p$-adic principal part. -/
noncomputable def fundamentalCharPadic : FundamentalChar ℚ_[p] where
  χ := padicAddChar p
  isSmoothUnitary := by
    rw [TauCeti.isSmoothUnitaryAddChar_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [continuous_iff_continuousAt]
      intro x₀
      have hopen : IsOpen (x₀ +ᵥ TauCeti.valuationBall ℚ_[p] 0) :=
        (isOpen_valuationBall 0).vadd _
      have hmem : x₀ ∈ x₀ +ᵥ TauCeti.valuationBall ℚ_[p] 0 :=
        ⟨0, TauCeti.zero_mem_valuationBall 0, by simp⟩
      have hev : ∀ᶠ x in 𝓝 x₀, padicAddChar p x = padicAddChar p x₀ := by
        filter_upwards [hopen.mem_nhds hmem] with x hx
        rcases hx with ⟨u, hu, rfl⟩
        change padicAddChar p (x₀ + u) = padicAddChar p x₀
        rw [AddChar.map_add_eq_mul, padicAddChar_eq_one_of_mem_valuationBall_zero p hu, mul_one]
      exact continuousAt_const.congr (EventuallyEq.symm hev)
    · intro x
      rw [padicAddChar_apply]
      have harg : 2 * Real.pi * Complex.I * (padicPrincipalRat p x : ℝ) =
          ((2 * Real.pi * (padicPrincipalRat p x : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg]
      exact Complex.norm_exp_ofReal_mul_I _
    · refine ⟨(p : ℚ_[p])⁻¹, ?_⟩
      rw [padicAddChar_apply, padicPrincipalRat_inv_prime]
      have harg : 2 * Real.pi * Complex.I * ((1 / (p : ℚ) : ℚ) : ℝ) =
          2 * Real.pi * Complex.I / (p : ℂ) := by
        push_cast; ring
      rw [harg]
      exact exp_two_pi_I_div_prime_ne_one p
  trivial_on_integer := fun _ hx ↦ padicAddChar_eq_one_of_mem_valuationBall_zero p hx
  nontrivial_on_inv_prime := by
    refine ⟨(p : ℚ_[p])⁻¹, ?_, ?_⟩
    · rw [TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le]
      have hle : (TauCeti.normalizedAbsoluteValue ℚ_[p] ((p : ℚ_[p])⁻¹) : ℝ≥0) ≤
          ((Nat.card 𝓀[ℚ_[p]] : ℚ≥0) ^ (-(-1 : ℤ)) : ℝ≥0) := by
        rw [Padic.normalizedAbsoluteValue_eq_nnnorm p ((p : ℚ_[p])⁻¹), Padic.natCard_residueField p]
        have hnorm : ‖(p : ℚ_[p])⁻¹‖₊ = (p : ℝ≥0) := by
          ext
          simp [Padic.norm_p]
        rw [hnorm]
        norm_num
      exact_mod_cast hle
    · rw [padicAddChar_apply, padicPrincipalRat_inv_prime]
      have harg : 2 * Real.pi * Complex.I * ((1 / (p : ℚ) : ℚ) : ℝ) =
          2 * Real.pi * Complex.I / (p : ℂ) := by
        push_cast; ring
      rw [harg]
      exact exp_two_pi_I_div_prime_ne_one p

/-- Concrete evaluation of `fundamentalCharPadic p` on $\mathcal{O}_{\mathbb{Q}_p} = \mathbb{Z}_p$:
equals $1$. -/
theorem fundamentalCharPadic_apply_of_mem_valuationBall_zero {x : ℚ_[p]}
    (hx : x ∈ TauCeti.valuationBall ℚ_[p] 0) :
    (fundamentalCharPadic p).χ x = 1 :=
  (fundamentalCharPadic p).trivial_on_integer x hx

/-- Concrete evaluation of `fundamentalCharPadic p` at $p^{-1} \in \mathfrak{P}^{-1}$:
equals $\exp(2\pi i / p)$. -/
theorem fundamentalCharPadic_apply_inv_prime :
    (fundamentalCharPadic p).χ ((p : ℚ_[p])⁻¹) =
      Complex.exp (2 * Real.pi * Complex.I / (p : ℂ)) := by
  change padicAddChar p ((p : ℚ_[p])⁻¹) = _
  rw [padicAddChar_apply, padicPrincipalRat_inv_prime]
  push_cast
  ring_nf

end PadicWitness

end Papers.arxiv_2111_10741
