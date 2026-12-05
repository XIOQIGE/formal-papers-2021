module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David McCarthy, Kalle Mikkola, Teruji
   Thomas, "Expected utility theory on mixture spaces without the completeness axiom",
   arXiv:2102.06898 (v1), https://arxiv.org/abs/2102.06898. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.MetricSpace.Thickening
public import Papers.arxiv_2102_06898.ConeCharacterization
public import Papers.arxiv_2102_06898.EfficientEmbedding
public import Papers.arxiv_2102_06898.MixturePreorder
public import Papers.arxiv_2102_06898.MixtureSpace
public import Papers.arxiv_2102_06898.PositiveCone

/-!
# Weak Closure and Multi-Representations in Countable Dimension

This module formalizes Proposition `\ref{p:count}` and Theorem `\ref{t:count}` of McCarthy,
Mikkola, and Thomas (`arXiv:2102.06898v1`, Section 2 and Appendix C.3):
1. In any finite-dimensional real normed space, every convex algebraically closed set is closed
   (`isClosed_normed_of_isAlgebraicallyClosed`), and hence weakly closed in any finite-dimensional
   real vector space (`isWeaklyClosed_of_finiteDimensional`).
2. In any real vector space of countable dimension (`Module.rank ℝ V ≤ Cardinal.aleph0`), every
   convex algebraically closed set is weakly closed via an inductive weighted `ℓ¹`-seminorm
   separating any exterior point from the set
   (`isWeaklyClosed_of_isAlgebraicallyClosed_of_countable_rank`, Proposition `\ref{p:count}`).
3. Every countable-dimensional mixture preorder satisfying mixture continuity (`MC`) admits a
   mixture-preserving multi-representation (`MR`), and this implication is not reversible even
   when `MC` holds (`isMixtureContinuous_imp_hasMultiRep_of_countable_mixDim`,
   `not_forall_hasMultiRep_imp_countable_mixDim`, Theorem `\ref{t:count}`).

## Main declarations

* `isClosed_normed_of_isAlgebraicallyClosed`: finite-dimensional normed convex algebraically
  closed sets are closed.
* `isWeaklyClosed_of_finiteDimensional`: finite-dimensional convex algebraically closed sets are
  weakly closed.
* `isWeaklyClosed_of_isAlgebraicallyClosed_of_countable_rank`: Proposition `\ref{p:count}`.
* `isMixtureContinuous_imp_hasMultiRep_of_countable_mixDim`,
  `finsupp_indifferent_hasMultiRep_of_uncountable`,
  `exists_isMixtureContinuous_hasMultiRep_uncountable_mixDim`,
  `not_forall_hasMultiRep_imp_countable_mixDim`: Theorem `\ref{t:count}`.

## Source correspondence

* `main.tex`:
  * Section 2 (lines 848–854) and Section 4.2.3 (lines 1741–1764): Theorem `\ref{t:count}` and
    Proposition `\ref{p:count}`.
  * Appendix C.3 (lines 3045–3078): Proof of Proposition `\ref{p:count}`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_06898

open Set

universe u

section FiniteDim

private theorem isAlgebraicallyClosed_preimage
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (f : E →ₗ[ℝ] F) {S : Set F} (hS : IsAlgebraicallyClosed S) :
    IsAlgebraicallyClosed (f ⁻¹' S) := by
  rw [isAlgebraicallyClosed_iff] at hS ⊢
  intro v w hseg
  rw [Set.mem_preimage]
  apply hS (f v) (f w)
  intro α hα0 hα1
  have hmem := hseg α hα0 hα1
  rw [Set.mem_preimage, map_add, map_smul, map_smul] at hmem
  exact hmem

private theorem isAlgebraicallyClosed_translate
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} (hS : IsAlgebraicallyClosed S) (z : E) :
    IsAlgebraicallyClosed ((fun x : E ↦ x + z) ⁻¹' S) := by
  rw [isAlgebraicallyClosed_iff] at hS ⊢
  intro v w hseg
  rw [Set.mem_preimage]
  apply hS (v + z) (w + z)
  intro α hα0 hα1
  have hmem := hseg α hα0 hα1
  rw [Set.mem_preimage] at hmem
  have heq : (1 - α) • (v + z) + α • (w + z) = ((1 - α) • v + α • w) + z := by
    simp only [smul_add]
    have hz : (1 - α) • z + α • z = z := by
      rw [← add_smul, sub_add_cancel, one_smul]
    calc (1 - α) • v + (1 - α) • z + (α • w + α • z)
        = (1 - α) • v + α • w + ((1 - α) • z + α • z) := by abel
      _ = (1 - α) • v + α • w + z := by rw [hz]
  rwa [heq]

private theorem isWeaklyClosed_of_forall_notMem_exists_linearMap
    {V : Type*} [AddCommGroup V] [Module ℝ V] {C : Set V}
    (hsep : ∀ v₀ ∉ C, ∃ (L : V →ₗ[ℝ] ℝ) (u : ℝ), L v₀ < u ∧ ∀ v ∈ C, u < L v) :
    @IsClosed V (weakTopology V) C := by
  let _ : TopologicalSpace V := weakTopology V
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro v₀ hv₀
  obtain ⟨L, u, hv₀L, hCL⟩ := hsep v₀ hv₀
  let g : V → ℝ := fun v ↦ dualEvalPairing V v L
  refine ⟨g ⁻¹' Set.Iio u, ?_, isOpen_Iio.preimage (WeakBilin.eval_continuous _ L), hv₀L⟩
  intro v hv hC
  exact absurd (hCL v hC) (not_lt.mpr (le_of_lt hv))

/-- In a finite-dimensional real normed space, every convex algebraically closed set is closed
(`main.tex` lines 3050–3066). -/
theorem isClosed_normed_of_isAlgebraicallyClosed
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} (hCconv : Convex ℝ C) (hCalg : IsAlgebraicallyClosed C) :
    IsClosed C := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  rcases C.eq_empty_or_nonempty with rfl | hCne
  · simp at hx
  obtain ⟨y, hy⟩ := hCne.intrinsicInterior hCconv
  have hx_intr : x ∈ intrinsicClosure ℝ C := by
    rwa [intrinsicClosure_eq_closure]
  have hseg : openSegment ℝ y x ⊆ intrinsicInterior ℝ C :=
    hCconv.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hy hx_intr
  rw [isAlgebraicallyClosed_iff] at hCalg
  apply hCalg x y
  intro α hα0 hα1
  rcases eq_or_lt_of_le hα1 with rfl | hα_lt
  · simpa using intrinsicInterior_subset hy
  · have hmem_Ioo : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hα_lt, sub_lt_self 1 hα0⟩
    have hmem_seg : (1 - α) • x + α • y ∈ openSegment ℝ y x := by
      rw [openSegment_eq_image]
      refine ⟨1 - α, hmem_Ioo, ?_⟩
      simp only [sub_sub_cancel]
      exact add_comm _ _
    exact intrinsicInterior_subset (hseg hmem_seg)

/-- In any finite-dimensional real vector space, every convex algebraically closed set is weakly
closed (`main.tex` lines 3050–3066). -/
theorem isWeaklyClosed_of_finiteDimensional
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {C : Set V} (hCconv : Convex ℝ C) (hCalg : IsAlgebraicallyClosed C) :
    @IsClosed V (weakTopology V) C := by
  let n : ℕ := Module.finrank ℝ V
  let e : V ≃ₗ[ℝ] (Fin n → ℝ) := (Module.finBasis ℝ V).equivFun
  let D : Set (Fin n → ℝ) := e.symm ⁻¹' C
  have hDconv : Convex ℝ D := hCconv.linear_preimage e.symm.toLinearMap
  have hDalg : IsAlgebraicallyClosed D := isAlgebraicallyClosed_preimage e.symm.toLinearMap hCalg
  have hDclosed : IsClosed D := isClosed_normed_of_isAlgebraicallyClosed hDconv hDalg
  refine isWeaklyClosed_of_forall_notMem_exists_linearMap fun v₀ hv₀ ↦ ?_
  have hv₀D : e v₀ ∉ D := fun h ↦ hv₀ (by simpa [D] using h)
  obtain ⟨f, u, hfv₀, hfD⟩ := geometric_hahn_banach_point_closed hDconv hDclosed hv₀D
  refine ⟨f.toLinearMap.comp e.toLinearMap, u, hfv₀, fun v hv ↦ ?_⟩
  exact hfD (e v) (by simpa [D] using hv)

end FiniteDim

section CountableDim

private noncomputable def padFin (N : ℕ) : (Fin N → ℝ) →ₗ[ℝ] (ℕ →₀ ℝ) where
  toFun x := ∑ k : Fin N, Finsupp.single (k : ℕ) (x k)
  map_add' x y := by
    simp only [Pi.add_apply, Finsupp.single_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, Finsupp.smul_single, Finset.smul_sum, RingHom.id_apply]

private theorem padFin_zero (x : Fin 0 → ℝ) : padFin 0 x = 0 := by
  simp [padFin]

private theorem padFin_snoc_zero {N : ℕ} (x : Fin N → ℝ) :
    padFin (N + 1) (Fin.snoc x 0) = padFin N x := by
  change (∑ k : Fin (N + 1), Finsupp.single (k : ℕ) (Fin.snoc x 0 k)) =
    ∑ k : Fin N, Finsupp.single (k : ℕ) (x k)
  rw [Fin.sum_univ_castSucc]
  simp

private theorem padFin_eq_of_support_lt (f : ℕ →₀ ℝ) {N : ℕ}
    (hN : ∀ n ∈ f.support, n < N) :
    padFin N (fun k : Fin N ↦ f k) = f := by
  ext m
  change (∑ k : Fin N, Finsupp.single (k : ℕ) (f k)) m = f m
  rw [Finsupp.coe_finsetSum, Finset.sum_apply]
  by_cases hm : m < N
  · rw [Finset.sum_eq_single ⟨m, hm⟩]
    · simp
    · intro k _ hk
      have hkm : (k : ℕ) ≠ m := fun h ↦ hk (Fin.ext h)
      simp [hkm]
    · intro hm_mem
      exact False.elim (hm_mem (Finset.mem_univ _))
  · have hm_supp : m ∉ f.support := fun h ↦ hm (hN m h)
    rw [Finsupp.notMem_support_iff.mp hm_supp]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hkm : (k : ℕ) ≠ m := fun h ↦ hm (h ▸ k.isLt)
    simp [hkm]

private def weightedL1Box (N : ℕ) (w : Fin N → ℝ) : Set (Fin N → ℝ) :=
  {x : Fin N → ℝ | ∑ k : Fin N, |x k| / w k ≤ 1}

private theorem isCompact_weightedL1Box (N : ℕ) (w : Fin N → ℝ) (hw : ∀ k, 0 < w k) :
    IsCompact (weightedL1Box N w) := by
  have hclosed : IsClosed (weightedL1Box N w) := by
    have hcont : Continuous (fun x : Fin N → ℝ ↦ ∑ k : Fin N, |x k| / w k) := by
      classical
      refine Finset.induction_on (Finset.univ : Finset (Fin N)) ?_ ?_
      · simp [continuous_const]
      · intro a s ha ih
        simp_rw [Finset.sum_insert ha]
        exact (((continuous_apply a).abs).div_const (w a)).add ih
    exact isClosed_Iic.preimage hcont
  let R : ℝ := 1 + ∑ k : Fin N, w k
  have hR : 0 ≤ R := add_nonneg zero_le_one (Finset.sum_nonneg fun k _ ↦ (hw k).le)
  have hsub : weightedL1Box N w ⊆ Metric.closedBall (0 : Fin N → ℝ) R := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR]
    intro k
    have hterm : |x k| / w k ≤ 1 := by
      have hle : |x k| / w k ≤ ∑ j : Fin N, |x j| / w j :=
        Finset.single_le_sum (fun j _ ↦ div_nonneg (abs_nonneg _) (hw j).le) (Finset.mem_univ k)
      exact hle.trans hx
    have hxk : |x k| ≤ w k := (div_le_one (hw k)).mp hterm
    have hwk : w k ≤ ∑ j : Fin N, w j :=
      Finset.single_le_sum (fun j _ ↦ (hw j).le) (Finset.mem_univ k)
    change |x k| ≤ R
    linarith
  exact (isCompact_closedBall (0 : Fin N → ℝ) R).of_isClosed_subset hclosed hsub

private theorem exists_snoc_disjoint_weightedL1Box
    {C' : Set (ℕ →₀ ℝ)} (hC'conv : Convex ℝ C') (hC'alg : IsAlgebraicallyClosed C')
    (N : ℕ) (w : Fin N → ℝ) (hw : ∀ k, 0 < w k)
    (hdisj : Disjoint (weightedL1Box N w) (padFin N ⁻¹' C')) :
    ∃ δ > 0, Disjoint (weightedL1Box (N + 1) (Fin.snoc (α := fun _ ↦ ℝ) w δ))
      (padFin (N + 1) ⁻¹' C') := by
  let D : Set (Fin (N + 1) → ℝ) := padFin (N + 1) ⁻¹' C'
  have hDconv : Convex ℝ D := hC'conv.linear_preimage (padFin (N + 1))
  have hDalg : IsAlgebraicallyClosed D := isAlgebraicallyClosed_preimage (padFin (N + 1)) hC'alg
  have hDclosed : IsClosed D := isClosed_normed_of_isAlgebraicallyClosed hDconv hDalg
  let snoc0 : (Fin N → ℝ) → (Fin (N + 1) → ℝ) := fun x ↦ Fin.snoc x 0
  have hsnoc_cont : Continuous snoc0 := by
    refine continuous_pi fun i ↦ ?_
    refine Fin.lastCases ?_ ?_ i
    · simp only [snoc0, Fin.snoc_last]
      exact continuous_const
    · intro j
      simp only [snoc0, Fin.snoc_castSucc]
      exact continuous_apply j
  let K' : Set (Fin (N + 1) → ℝ) := snoc0 '' weightedL1Box N w
  have hK'_compact : IsCompact K' := (isCompact_weightedL1Box N w hw).image hsnoc_cont
  have hK'_sub : K' ⊆ Dᶜ := by
    rintro _ ⟨x, hx, rfl⟩ hxD
    apply Set.disjoint_left.mp hdisj hx
    change padFin N x ∈ C'
    rw [← padFin_snoc_zero x]
    exact hxD
  obtain ⟨δ, hδ, hthick⟩ :=
    hK'_compact.exists_cthickening_subset_open hDclosed.isOpen_compl hK'_sub
  refine ⟨δ, hδ, ?_⟩
  rw [Set.disjoint_left]
  intro u hu huD
  let x : Fin N → ℝ := fun k ↦ u k.castSucc
  have hsum : (∑ k : Fin N, |x k| / w k) + |u (Fin.last N)| / δ ≤ 1 := by
    have hu' : ∑ k : Fin (N + 1), |u k| / Fin.snoc (α := fun _ ↦ ℝ) w δ k ≤ 1 := hu
    rw [Fin.sum_univ_castSucc, Fin.snoc_last] at hu'
    have hcong :
        ∑ k : Fin N, |u k.castSucc| / Fin.snoc (α := fun _ ↦ ℝ) w δ k.castSucc =
          ∑ k : Fin N, |x k| / w k :=
      Finset.sum_congr rfl fun k _ ↦ by rw [Fin.snoc_castSucc]
    linarith
  have hnonneg_last : 0 ≤ |u (Fin.last N)| / δ := div_nonneg (abs_nonneg _) hδ.le
  have hnonneg_init : 0 ≤ ∑ k : Fin N, |x k| / w k :=
    Finset.sum_nonneg fun k _ ↦ div_nonneg (abs_nonneg _) (hw k).le
  have hx_mem : x ∈ weightedL1Box N w := by
    change ∑ k : Fin N, |x k| / w k ≤ 1
    linarith
  have hlast_le : |u (Fin.last N)| ≤ δ := (div_le_one hδ).mp (by linarith)
  have hdist : dist u (snoc0 x) ≤ δ := by
    rw [dist_eq_norm, pi_norm_le_iff_of_nonneg hδ.le]
    refine Fin.lastCases ?_ ?_
    · simp only [Pi.sub_apply, snoc0, Fin.snoc_last, sub_zero]
      exact hlast_le
    · intro k
      simp only [Pi.sub_apply, snoc0, Fin.snoc_castSucc, x, sub_self, norm_zero]
      exact hδ.le
  have hu_thick : u ∈ Metric.cthickening δ K' :=
    Metric.mem_cthickening_of_dist_le u (snoc0 x) δ K' ⟨x, hx_mem, rfl⟩ hdist
  exact hthick hu_thick huD

private theorem exists_pos_seq_disjoint_weightedL1Box
    {C' : Set (ℕ →₀ ℝ)} (h0 : (0 : ℕ →₀ ℝ) ∉ C')
    (hC'conv : Convex ℝ C') (hC'alg : IsAlgebraicallyClosed C') :
    ∃ r : ℕ → ℝ, (∀ n, 0 < r n) ∧
      ∀ N : ℕ, Disjoint (weightedL1Box N (fun k : Fin N ↦ r k)) (padFin N ⁻¹' C') := by
  let P (N : ℕ) : Type :=
    {w : Fin N → ℝ // (∀ k, 0 < w k) ∧ Disjoint (weightedL1Box N w) (padFin N ⁻¹' C')}
  let seq : ∀ N : ℕ, P N := Nat.rec
    ⟨Fin.elim0, fun k ↦ Fin.elim0 k, by
      rw [Set.disjoint_left]
      intro x _ hx
      change padFin 0 x ∈ C' at hx
      rw [padFin_zero] at hx
      exact h0 hx⟩
    (fun N prev ↦
      let hex := exists_snoc_disjoint_weightedL1Box hC'conv hC'alg N prev.1 prev.2.1 prev.2.2
      let δ := Classical.choose hex
      let hδ := Classical.choose_spec hex
      ⟨Fin.snoc (α := fun _ ↦ ℝ) prev.1 δ,
        fun i ↦ Fin.lastCases (motive := fun i ↦ 0 < Fin.snoc (α := fun _ ↦ ℝ) prev.1 δ i)
          (by simpa using hδ.1) (fun k ↦ by simpa using prev.2.1 k) i,
        hδ.2⟩)
  let r : ℕ → ℝ := fun n ↦ (seq (n + 1)).1 (Fin.last n)
  have hseq_eq : ∀ (N : ℕ) (k : Fin N), (seq N).1 k = r k := by
    intro N
    induction N with
    | zero => intro k; exact Fin.elim0 k
    | succ N ih =>
      refine Fin.lastCases (motive := fun k ↦ (seq (N + 1)).1 k = r k) ?_ ?_
      · rfl
      · intro k
        change Fin.snoc (α := fun _ ↦ ℝ) (seq N).1 _ k.castSucc = r k
        rw [Fin.snoc_castSucc]
        exact ih k
  refine ⟨r, fun n ↦ (seq (n + 1)).2.1 (Fin.last n), fun N ↦ ?_⟩
  have hfun : (fun k : Fin N ↦ r k) = (seq N).1 := funext fun k ↦ (hseq_eq N k).symm
  rw [hfun]
  exact (seq N).2.2

private theorem exists_strongDual_sep_of_notMem_finsupp
    {C' : Set (ℕ →₀ ℝ)} (h0 : (0 : ℕ →₀ ℝ) ∉ C')
    (hC'conv : Convex ℝ C') (hC'alg : IsAlgebraicallyClosed C') :
    ∃ (L : (ℕ →₀ ℝ) →ₗ[ℝ] ℝ) (u : ℝ), 0 < u ∧ ∀ y ∈ C', u < L y := by
  obtain ⟨r, hr, hdisj⟩ := exists_pos_seq_disjoint_weightedL1Box h0 hC'conv hC'alg
  let q : Seminorm ℝ (ℕ →₀ ℝ) :=
    Seminorm.of (fun f : ℕ →₀ ℝ ↦ f.sum (fun n c ↦ |c| / r n))
      (fun f g ↦ by
        let s : Finset ℕ := f.support ∪ g.support
        have hf : f.sum (fun n c ↦ |c| / r n) = ∑ n ∈ s, |f n| / r n := by
          rw [Finsupp.sum]
          exact Finset.sum_subset Finset.subset_union_left fun n _ hn ↦ by
            simp [Finsupp.notMem_support_iff.mp hn]
        have hg : g.sum (fun n c ↦ |c| / r n) = ∑ n ∈ s, |g n| / r n := by
          rw [Finsupp.sum]
          exact Finset.sum_subset Finset.subset_union_right fun n _ hn ↦ by
            simp [Finsupp.notMem_support_iff.mp hn]
        have hfg : (f + g).sum (fun n c ↦ |c| / r n) = ∑ n ∈ s, |f n + g n| / r n := by
          rw [Finsupp.sum]
          refine Finset.sum_subset Finsupp.support_add fun n _ hn ↦ ?_
          have h0_val : (f + g) n = 0 := Finsupp.notMem_support_iff.mp hn
          rw [h0_val, abs_zero, zero_div]
        rw [hf, hg, hfg, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun n _ ↦ ?_
        rw [← add_div]
        exact div_le_div_of_nonneg_right (abs_add_le (f n) (g n)) (hr n).le)
      (fun a f ↦ by
        rw [Finsupp.sum_smul_index' (fun _ ↦ by simp)]
        simp_rw [smul_eq_mul, abs_mul, mul_div_assoc, ← Finsupp.mul_sum, Real.norm_eq_abs])
  have hq_disj : ∀ f : ℕ →₀ ℝ, q f ≤ 1 → f ∉ C' := by
    intro f hqf hfC'
    let N : ℕ := f.support.sup Nat.succ
    have hN : ∀ n ∈ f.support, n < N := fun n hn ↦
      Nat.lt_of_succ_le (Finset.le_sup (f := Nat.succ) hn)
    let x : Fin N → ℝ := fun k ↦ f k
    have hx_sum : ∑ k : Fin N, |x k| / r k = q f := by
      change ∑ k : Fin N, |f k| / r k = f.sum (fun n c ↦ |c| / r n)
      rw [Finsupp.sum]
      have himg :
          ∑ k : Fin N, |f k| / r k =
            ∑ n ∈ Finset.univ.image (Fin.val : Fin N → ℕ), |f n| / r n := by
        symm
        exact Finset.sum_image (fun k₁ _ k₂ _ h ↦ Fin.ext h)
      have hsub : f.support ⊆ Finset.univ.image (Fin.val : Fin N → ℕ) := by
        intro n hn
        exact Finset.mem_image.mpr ⟨⟨n, hN n hn⟩, Finset.mem_univ _, rfl⟩
      rw [himg]
      symm
      exact Finset.sum_subset hsub fun n _ hn ↦ by
        simp [Finsupp.notMem_support_iff.mp hn]
    have hx_mem : x ∈ weightedL1Box N (fun k : Fin N ↦ r k) := by
      change ∑ k : Fin N, |x k| / r k ≤ 1
      rw [hx_sum]
      exact hqf
    apply Set.disjoint_left.mp (hdisj N) hx_mem
    change padFin N x ∈ C'
    rwa [padFin_eq_of_support_lt f hN]
  let p : SeminormFamily ℝ (ℕ →₀ ℝ) Unit := fun _ ↦ q
  let _ : TopologicalSpace (ℕ →₀ ℝ) := p.moduleFilterBasis.topology
  have hws : WithSeminorms p := ⟨rfl⟩
  have := hws.isTopologicalAddGroup
  have := hws.continuousSMul
  have := hws.toLocallyConvexSpace
  have hq_cont : Continuous q := hws.continuous_seminorm ()
  have h0_not_cl : (0 : ℕ →₀ ℝ) ∉ closure C' := by
    intro hcl
    have hU_open : IsOpen (q ⁻¹' Set.Iio 1) := isOpen_Iio.preimage hq_cont
    have h0U : (0 : ℕ →₀ ℝ) ∈ q ⁻¹' Set.Iio 1 := by simp [map_zero]
    obtain ⟨y, hyU, hyC'⟩ := mem_closure_iff.mp hcl _ hU_open h0U
    exact hq_disj y (le_of_lt hyU) hyC'
  obtain ⟨f, u, hf0, hfcl⟩ :=
    geometric_hahn_banach_point_closed hC'conv.closure isClosed_closure h0_not_cl
  refine ⟨f.toLinearMap, u, by simpa using hf0, fun y hy ↦ hfcl y (subset_closure hy)⟩

/-- Proposition `\ref{p:count}`: in any real vector space of countable dimension, every convex
algebraically closed set is weakly closed. -/
theorem isWeaklyClosed_of_isAlgebraicallyClosed_of_countable_rank
    {V : Type u} [AddCommGroup V] [Module ℝ V]
    (hrank : Module.rank ℝ V ≤ Cardinal.aleph0)
    {C : Set V} (hCconv : Convex ℝ C) (hCalg : IsAlgebraicallyClosed C) :
    @IsClosed V (weakTopology V) C := by
  rcases lt_or_eq_of_le hrank with hlt | heq
  · have : FiniteDimensional ℝ V := Module.rank_lt_aleph0_iff.mp hlt
    exact isWeaklyClosed_of_finiteDimensional hCconv hCalg
  · let b := Module.Basis.ofVectorSpace ℝ V
    have hcard :
        Cardinal.lift.{0, u} (Cardinal.mk (Module.Basis.ofVectorSpaceIndex ℝ V)) =
          Cardinal.lift.{u, 0} (Cardinal.mk ℕ) := by
      rw [b.mk_eq_rank'', heq, Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_aleph0]
    obtain ⟨eIdx⟩ := Cardinal.lift_mk_eq'.mp hcard
    let Φ : V ≃ₗ[ℝ] (ℕ →₀ ℝ) := b.repr.trans (Finsupp.domLCongr eIdx)
    refine isWeaklyClosed_of_forall_notMem_exists_linearMap fun v₀ hv₀ ↦ ?_
    let C' : Set (ℕ →₀ ℝ) := (fun y : ℕ →₀ ℝ ↦ y + Φ v₀) ⁻¹' (Φ.symm ⁻¹' C)
    have h0 : (0 : ℕ →₀ ℝ) ∉ C' := by
      intro hmem
      have hv₀C : v₀ ∈ C := by simpa [C'] using hmem
      exact hv₀ hv₀C
    have hC'conv : Convex ℝ C' :=
      (hCconv.linear_preimage Φ.symm.toLinearMap).translate_preimage_left (Φ v₀)
    have hC'alg : IsAlgebraicallyClosed C' :=
      isAlgebraicallyClosed_translate
        (isAlgebraicallyClosed_preimage Φ.symm.toLinearMap hCalg) (Φ v₀)
    obtain ⟨L₀, u, hu, hC'L₀⟩ := exists_strongDual_sep_of_notMem_finsupp h0 hC'conv hC'alg
    let L : V →ₗ[ℝ] ℝ := L₀.comp Φ.toLinearMap
    refine ⟨L, L v₀ + u, lt_add_of_pos_right _ hu, fun v hv ↦ ?_⟩
    have hmem : Φ v - Φ v₀ ∈ C' := by
      change Φ.symm ((Φ v - Φ v₀) + Φ v₀) ∈ C
      simpa using hv
    have hlt := hC'L₀ (Φ v - Φ v₀) hmem
    have hdiff : L₀ (Φ v - Φ v₀) = L v - L v₀ := by
      change L₀ (Φ v - Φ v₀) = L₀ (Φ v) - L₀ (Φ v₀)
      exact map_sub L₀ (Φ v) (Φ v₀)
    linarith

end CountableDim

section MainTheorem

/-- Theorem `\ref{t:count}` (forward direction): every countable-dimensional mixture preorder
satisfying mixture continuity (`MC`) admits a mixture-preserving multi-representation (`MR`). -/
theorem isMixtureContinuous_imp_hasMultiRep_of_countable_mixDim
    {M : Type*} [MixtureSpace M] [Preorder M] [IsMixturePreorder M]
    (hdim : mixDim M ≤ Cardinal.aleph0) (hMC : IsMixtureContinuous M) :
    HasMultiRep M := by
  let e := EfficientEmbedding.canonicalEfficientEmbedding M
  let V := EfficientEmbedding.EfficientVectorSpace M
  have hrank : Module.rank ℝ V ≤ Cardinal.aleph0 := by
    rw [← mixDim_eq_rank e]
    exact hdim
  have halg : IsAlgebraicallyClosed (positiveCone e : Set V) :=
    (isMixtureContinuous_iff_isAlgebraicallyClosed e).mp hMC
  have hclosed : @IsClosed V (weakTopology V) (positiveCone e : Set V) :=
    isWeaklyClosed_of_isAlgebraicallyClosed_of_countable_rank hrank
      (positiveCone e).convex halg
  exact (hasMultiRep_iff_isWeaklyClosed e).mpr hclosed

/-- Witness for the irreversibility of Theorem `\ref{t:count}` (`main.tex` lines 1761–1763): an
uncountable-dimensional real vector space `(S →₀ ℝ)` with the complete indifference preorder
(`x ≤ y := True`) satisfies strong independence (`IsMixturePreorder`), mixture continuity
(`MC`), and `MR`, yet has `Cardinal.aleph0 < mixDim _`. -/
theorem finsupp_indifferent_hasMultiRep_of_uncountable (S : Type u) [Uncountable S] :
    ∃ (P : Preorder (S →₀ ℝ)) (_ : @IsMixturePreorder (S →₀ ℝ) MixtureSpace.ofModule P),
      @IsMixtureContinuous (S →₀ ℝ) MixtureSpace.ofModule P ∧
      @HasMultiRep (S →₀ ℝ) MixtureSpace.ofModule P ∧
      Cardinal.aleph0 < @mixDim (S →₀ ℝ) MixtureSpace.ofModule := by
  let _ : MixtureSpace (S →₀ ℝ) := MixtureSpace.ofModule
  let _ : MixtureSpace.IsModuleMixtureSpace (S →₀ ℝ) :=
    MixtureSpace.isModuleMixtureSpace_ofModule (S →₀ ℝ)
  let P : Preorder (S →₀ ℝ) :=
    { le := fun _ _ ↦ True
      lt := fun _ _ ↦ False
      le_refl := fun _ ↦ trivial
      le_trans := fun _ _ _ _ _ ↦ trivial
      lt_iff_le_not_ge := fun _ _ ↦ by simp }
  let _ : Preorder (S →₀ ℝ) := P
  let hMP : IsMixturePreorder (S →₀ ℝ) := ⟨fun _ _ _ _ _ _ ↦ Iff.rfl⟩
  refine ⟨P, hMP, ?_, ?_, ?_⟩
  · intro _ _ _ _
    trivial
  · refine ⟨{(0 : MixtureHom (S →₀ ℝ) ℝ)}, Set.singleton_nonempty _, fun x y ↦ ?_⟩
    change True ↔ _
    simp
  · have hdim : mixDim (S →₀ ℝ) = Module.rank ℝ (S →₀ ℝ) :=
      mixDim_eq_rank (EfficientEmbedding.self (S →₀ ℝ))
    rw [hdim, rank_finsupp_self, Cardinal.aleph0_lt_lift]
    exact Cardinal.aleph0_lt_mk

/-- Concrete uncountable-dimensional witness on `ULift ℝ →₀ ℝ` (`ℝ →₀ ℝ` at universe `0`)
satisfying `MC`, `MR`, and `Cardinal.aleph0 < mixDim M` (`main.tex` lines 1761–1763). -/
theorem exists_isMixtureContinuous_hasMultiRep_uncountable_mixDim :
    ∃ (M : Type u) (_ : MixtureSpace M) (P : Preorder M) (_ : @IsMixturePreorder M _ P),
      @IsMixtureContinuous M _ P ∧ @HasMultiRep M _ P ∧ Cardinal.aleph0 < mixDim M := by
  have : Uncountable (ULift.{u} ℝ) := Equiv.ulift.symm.injective.uncountable
  obtain ⟨P, hMP, hMC, hMR, hdim⟩ := finsupp_indifferent_hasMultiRep_of_uncountable (ULift.{u} ℝ)
  exact ⟨ULift.{u} ℝ →₀ ℝ, MixtureSpace.ofModule, P, hMP, hMC, hMR, hdim⟩

/-- Theorem `\ref{t:count}` (irreversibility): `MR` does not imply that `mixDim M` is
countable. -/
theorem not_forall_hasMultiRep_imp_countable_mixDim :
    ¬ ∀ (M : Type u) [MixtureSpace M] [Preorder M] [IsMixturePreorder M],
      HasMultiRep M → mixDim M ≤ Cardinal.aleph0 := by
  intro h
  obtain ⟨M, _, P, _, _, hMR, hdim⟩ :=
    exists_isMixtureContinuous_hasMultiRep_uncountable_mixDim.{u}
  exact absurd (h M hMR) (not_le_of_gt hdim)

end MainTheorem

end Papers.arxiv_2102_06898
