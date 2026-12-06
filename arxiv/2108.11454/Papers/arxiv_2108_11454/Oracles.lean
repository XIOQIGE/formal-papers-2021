module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ciarán M. Gilligan-Lee, "Computation in a
   general physical setting", arXiv:2108.11454, https://arxiv.org/abs/2108.11454, DOI:
   https://doi.org/10.1088/1751-8121/ac2007. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Matrix.Basic
import CslibFrontier.Computability.QueryComplexity.NisanSzegedy
import CslibFrontier.Computability.QueryComplexity.Threshold
import CslibFrontier.Foundations.BooleanAnalysis.Degree
import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Higher-Order Interference and Oracle Query Lower Bounds

This module formalizes Section 3.2 (`main.tex:202-243`) of Ciarán M. Gilligan-Lee, *"Computation in
a general physical setting"* (`arXiv:2108.11454`), establishing query-complexity lower bounds for
generalised probabilistic theories with maximal interference order `k`:

## Main definitions

* `Papers.arxiv_2108_11454.SlitProjectorSystem`: physical slit-blocking projectors `P_I`
  satisfying `P_I ∘ P_J = P_{I ∩ J}`, `P_∅ = 0`, and `P_univ = id` (`main.tex:221`).
* `Papers.arxiv_2108_11454.coherenceProj`: coherence projectors
  `ω_I := ∑ J ⊆ I, (-1)^(|I| + |J|) P_J` (`main.tex:228`).
* `Papers.arxiv_2108_11454.HasMaxInterferenceOrder`: rank-`k` coherence decomposition
  `|s) = ∑_{1 ≤ |I| ≤ k} ω_I |s)` (Eq. `\ref{coherence decomposition}`, `main.tex:231-233`).
* `Papers.arxiv_2108_11454.quantumSlitSystem`: concrete quantum density-matrix slit projectors
  (recovering the qutrit `P_{0,1}` and `ω_{0,1}` example at `main.tex:222-225` and Sorkin's `k = 2`
  bound at `main.tex:219`).
* `Papers.arxiv_2108_11454.RankKOracle` and `Papers.arxiv_2108_11454.OracleQueryAlgorithm`:
  generalised slit-local oracles and `T`-query algorithms.
* `Papers.arxiv_2108_11454.rankKSpace` and `Papers.arxiv_2108_11454.rankKSlitSystem`:
  concrete non-degenerate rank-`k` theories for all `N, k ≥ 1`, attaining the `⌈N / k⌉` `PARITY`
  query bound.

## Main results

* `Papers.arxiv_2108_11454.sum_coherenceProj_powerset` &
  `Papers.arxiv_2108_11454.coherenceProj_comp_coherenceProj`: Möbius inversion and mutual
  orthogonality of the coherence projectors `ω_I`.
* `Papers.arxiv_2108_11454.qutrit_proj_01` & `Papers.arxiv_2108_11454.qutrit_coherence_01`:
  the explicit `3 × 3` qutrit slit and coherence projectors (`main.tex:222-225`).
* `Papers.arxiv_2108_11454.quantumSlitSystem_hasMaxInterferenceOrder_two`: Sorkin's `k = 2`
  bound for quantum theory (`main.tex:219`).
* `Papers.arxiv_2108_11454.acceptProb_mem_lowDegree`: every `T`-query algorithm in a rank-`k`
  theory has acceptance probability in `Cslib.BitString.lowDegree ℝ (Fin N) (k * T)`.
* `Papers.arxiv_2108_11454.parity_query_lower_bound` &
  `Papers.arxiv_2108_11454.parity_boundedError_query_lower_bound`:
  **New Theorem (Section 3.2, PARITY)** (`main.tex:238-240`): solving `PARITY` requires at least
  `⌈N / k⌉` queries (both exact and bounded-error `< 1 / 2`).
* `Papers.arxiv_2108_11454.search_query_lower_bound_poly` &
  `Papers.arxiv_2108_11454.search_query_lower_bound_hybrid`:
  **New Theorem (Section 3.2, SEARCH)** (`main.tex:238-240`): polynomial-method lower bound
  `(1 - 2 ε) N ≤ 2 (k T)^2` via `Cslib.QueryComplexity` and sharp Lee–Selby orthogonal-coherence
  hybrid lower bound `(δ / 2) √(N / k) ≤ T`.
* `Papers.arxiv_2108_11454.rankK_parity_upper_bound`: non-vacuity and sharpness witness
  computing `PARITY` in `⌈N / k⌉` queries in `rankKSpace N k`.
-/

public section

namespace Papers.arxiv_2108_11454

open scoped BigOperators
open Cslib Cslib.BitString

/-! ### Part 1: Slit Projectors, Coherence Projectors, and Möbius Inversion -/

/-- A system of `N`-slit physical projectors `P_I` (`I ⊆ Fin N`) on a real vector space `V`
satisfying `P_I ∘ P_J = P_{I ∩ J}`, `P_∅ = 0`, and `P_univ = id` (`main.tex:221`). -/
structure SlitProjectorSystem (N : ℕ) (V : Type*) [AddCommGroup V] [Module ℝ V] where
  /-- Physical projector `P_I` keeping open precisely the slits in `I`. -/
  proj : Finset (Fin N) → (V →ₗ[ℝ] V)
  /-- Sequential slit blocking intersects open subsets: `P_I ∘ P_J = P_{I ∩ J}`. -/
  proj_comp : ∀ I J : Finset (Fin N), (proj I).comp (proj J) = proj (I ∩ J)
  /-- Closing all slits annihilates every state: `P_∅ = 0`. -/
  proj_empty : proj ∅ = 0
  /-- Leaving all slits open acts as the identity: `P_univ = id`. -/
  proj_univ : proj Finset.univ = LinearMap.id

variable {N : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Every slit projector `P_I` is idempotent: `P_I ∘ P_I = P_I` (`main.tex:221`). -/
theorem SlitProjectorSystem.proj_idem (P : SlitProjectorSystem N V) (I : Finset (Fin N)) :
    (P.proj I).comp (P.proj I) = P.proj I := by
  rw [P.proj_comp, Finset.inter_self]

/-- The coherence projector `ω_I := ∑ J ⊆ I, (-1)^(|I| + |J|) P_J` (`main.tex:228`). -/
@[expose] def coherenceProj (P : SlitProjectorSystem N V) (I : Finset (Fin N)) : V →ₗ[ℝ] V :=
  ∑ J ∈ I.powerset, ((-1 : ℝ) ^ (I.card + J.card)) • P.proj J

/-- The empty-set coherence projector vanishes: `ω_∅ = 0`. -/
@[simp]
theorem coherenceProj_empty (P : SlitProjectorSystem N V) :
    coherenceProj P ∅ = 0 := by
  simp [coherenceProj, P.proj_empty]

/-- Alternating sum over a Boolean interval `[K, I]` vanishes unless `K = I`. -/
private theorem sum_powerset_neg_one_pow_interval {K I : Finset (Fin N)} (hKI : K ⊆ I) :
    (∑ J ∈ I.powerset.filter (fun J => K ⊆ J), (-1 : ℝ) ^ (J.card + K.card)) =
      if K = I then 1 else 0 := by
  let D : Finset (Fin N) := I \ K
  let e : Finset (Fin N) → Finset (Fin N) := fun T => K ∪ T
  have hsum :
      (∑ J ∈ I.powerset.filter (fun J => K ⊆ J), (-1 : ℝ) ^ (J.card + K.card)) =
      ∑ T ∈ D.powerset, (-1 : ℝ) ^ T.card := by
    refine Finset.sum_nbij' (fun J => J \ K) e ?_ ?_ ?_ ?_ ?_
    · intro J hJ
      simp only [Finset.mem_filter, Finset.mem_powerset] at hJ ⊢
      exact Finset.sdiff_subset_sdiff hJ.1 Finset.Subset.rfl
    · intro T hT
      simp only [Finset.mem_powerset, Finset.mem_filter, e, D] at hT ⊢
      exact ⟨Finset.union_subset hKI (hT.trans Finset.sdiff_subset), Finset.subset_union_left⟩
    · intro J hJ
      simp only [Finset.mem_filter, Finset.mem_powerset, e] at hJ ⊢
      exact Finset.union_sdiff_of_subset hJ.2
    · intro T hT
      simp only [Finset.mem_powerset, D] at hT
      have hdisj : Disjoint K T := Finset.disjoint_of_subset_right hT disjoint_sdiff_self_right
      exact Finset.union_sdiff_cancel_left hdisj
    · intro J hJ
      simp only [Finset.mem_filter, Finset.mem_powerset] at hJ
      have hcard : J.card = (J \ K).card + K.card := by
        have := Finset.card_sdiff_add_card_eq_card hJ.2
        omega
      rw [hcard, add_assoc, pow_add, ← two_mul, pow_mul]
      norm_num
  rw [hsum]
  by_cases hEq : K = I
  · subst hEq
    simp [D]
  · rw [ite_eq_right_iff.mpr fun h => (hEq h).elim]
    have hDne : D.Nonempty := Finset.sdiff_nonempty.mpr fun h => hEq (Finset.Subset.antisymm hKI h)
    obtain ⟨a, ha⟩ := hDne
    have hD := Finset.insert_erase ha
    have hnot : a ∉ D.erase a := Finset.notMem_erase a D
    rw [← hD, Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have hneg : ∑ x ∈ (D.erase a).powerset, (-1 : ℝ) ^ (insert a x).card =
            -∑ x ∈ (D.erase a).powerset, (-1 : ℝ) ^ x.card := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hax : a ∉ x := fun h => hnot (Finset.mem_powerset.mp hx h)
          rw [Finset.card_insert_of_notMem hax, pow_succ]
          ring
        rw [hneg, add_neg_cancel]
      · intro x hx y hy hxy
        have hax : a ∉ x := fun h => hnot (Finset.mem_powerset.mp hx h)
        have hay : a ∉ y := fun h => hnot (Finset.mem_powerset.mp hy h)
        have := congrArg (fun s => s.erase a) hxy
        simpa [Finset.erase_insert hax, Finset.erase_insert hay] using this
    · rw [Finset.disjoint_left]
      intro s hs hmem
      rcases Finset.mem_image.mp hmem with ⟨t, _, rfl⟩
      exact hnot (Finset.mem_powerset.mp hs (Finset.mem_insert_self a t))

/-- **Möbius inversion for coherence projectors**: `∑_{J ⊆ I} ω_J = P_I`. -/
theorem sum_coherenceProj_powerset (P : SlitProjectorSystem N V) (I : Finset (Fin N)) :
    ∑ J ∈ I.powerset, coherenceProj P J = P.proj I := by
  simp only [coherenceProj]
  have hexpand : ∀ J ∈ I.powerset,
      (∑ K ∈ J.powerset, ((-1 : ℝ) ^ (J.card + K.card)) • P.proj K) =
      ∑ K ∈ I.powerset, if K ⊆ J then ((-1 : ℝ) ^ (J.card + K.card)) • P.proj K else 0 := by
    intro J hJ
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext K
    simp only [Finset.mem_powerset, Finset.mem_filter]
    exact ⟨fun hKJ => ⟨hKJ.trans (Finset.mem_powerset.mp hJ), hKJ⟩, fun h => h.2⟩
  rw [Finset.sum_congr rfl hexpand, Finset.sum_comm]
  have hinner : ∀ K ∈ I.powerset,
      (∑ J ∈ I.powerset, if K ⊆ J then ((-1 : ℝ) ^ (J.card + K.card)) • P.proj K else 0) =
      if K = I then P.proj I else 0 := by
    intro K hK
    rw [← Finset.sum_filter, ← Finset.sum_smul,
      sum_powerset_neg_one_pow_interval (Finset.mem_powerset.mp hK)]
    split_ifs with hEq
    · subst hEq; simp
    · simp
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
  simp

/-- The coherence projectors partition the identity: `∑_I ω_I = id`. -/
theorem sum_coherenceProj_univ (P : SlitProjectorSystem N V) :
    ∑ I : Finset (Fin N), coherenceProj P I = LinearMap.id := by
  have hpow : (Finset.univ : Finset (Finset (Fin N))) =
      (Finset.univ : Finset (Fin N)).powerset := by
    ext I; simp
  rw [hpow, sum_coherenceProj_powerset, P.proj_univ]

private theorem linearMap_comp_sum {ι : Type*} (s : Finset ι) (L : V →ₗ[ℝ] V)
    (f : ι → V →ₗ[ℝ] V) :
    L.comp (∑ i ∈ s, f i) = ∑ i ∈ s, L.comp (f i) := by
  ext v
  simp [LinearMap.comp_apply, map_sum]

private theorem linearMap_sum_comp {ι : Type*} (s : Finset ι) (f : ι → V →ₗ[ℝ] V)
    (L : V →ₗ[ℝ] V) :
    (∑ i ∈ s, f i).comp L = ∑ i ∈ s, (f i).comp L := by
  ext v
  simp [LinearMap.comp_apply]

/-- Left action of a slit projector on a coherence projector: `P_J ∘ ω_I = ω_I` if `I ⊆ J`,
and `0` otherwise. -/
theorem proj_comp_coherenceProj (P : SlitProjectorSystem N V) (J I : Finset (Fin N)) :
    (P.proj J).comp (coherenceProj P I) = if I ⊆ J then coherenceProj P I else 0 := by
  unfold coherenceProj
  rw [linearMap_comp_sum]
  simp_rw [LinearMap.comp_smul, P.proj_comp]
  by_cases hIJ : I ⊆ J
  · rw [ite_eq_left_iff.mpr fun h => (h hIJ).elim]
    refine Finset.sum_congr rfl fun K hK => ?_
    have hKJ : K ⊆ J := (Finset.mem_powerset.mp hK).trans hIJ
    rw [Finset.inter_eq_right.mpr hKJ]
  · rw [ite_eq_right_iff.mpr fun h => (hIJ h).elim]
    obtain ⟨a, haI, haJ⟩ := Finset.not_subset.mp hIJ
    let Ia := I.erase a
    have hIa : insert a Ia = I := Finset.insert_erase haI
    have haIa : a ∉ Ia := Finset.notMem_erase a I
    rw [← hIa, Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun K hK => ?_
        have haK : a ∉ K := fun h => haIa (Finset.mem_powerset.mp hK h)
        have hinter : J ∩ insert a K = J ∩ K := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_insert]
          exact ⟨fun ⟨hxJ, hx⟩ => ⟨hxJ, hx.resolve_left fun h => haJ (h ▸ hxJ)⟩,
            fun ⟨hxJ, hxK⟩ => ⟨hxJ, Or.inr hxK⟩⟩
        rw [hinter, Finset.card_insert_of_notMem haK, ← add_assoc, pow_succ]
        rw [← add_smul]
        have hz : (-1 : ℝ) ^ ((insert a Ia).card + K.card) +
            (-1 : ℝ) ^ ((insert a Ia).card + K.card) * -1 = 0 := by ring
        rw [hz, zero_smul]
      · intro x hx y hy hxy
        have hax : a ∉ x := fun h => haIa (Finset.mem_powerset.mp hx h)
        have hay : a ∉ y := fun h => haIa (Finset.mem_powerset.mp hy h)
        have := congrArg (fun s => s.erase a) hxy
        simpa [Finset.erase_insert hax, Finset.erase_insert hay] using this
    · rw [Finset.disjoint_left]
      intro s hs hmem
      rcases Finset.mem_image.mp hmem with ⟨t, _, rfl⟩
      exact haIa (Finset.mem_powerset.mp hs (Finset.mem_insert_self a t))

/-- Right action of a slit projector on a coherence projector: `ω_I ∘ P_J = ω_I` if `I ⊆ J`,
and `0` otherwise. -/
theorem coherenceProj_comp_proj (P : SlitProjectorSystem N V) (I J : Finset (Fin N)) :
    (coherenceProj P I).comp (P.proj J) = if I ⊆ J then coherenceProj P I else 0 := by
  have hcomm : ∀ K L : Finset (Fin N), (P.proj K).comp (P.proj L) = (P.proj L).comp (P.proj K) := by
    intro K L
    rw [P.proj_comp, P.proj_comp, Finset.inter_comm]
  have hEq : (coherenceProj P I).comp (P.proj J) = (P.proj J).comp (coherenceProj P I) := by
    unfold coherenceProj
    rw [linearMap_sum_comp, linearMap_comp_sum]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [LinearMap.smul_comp, LinearMap.comp_smul, hcomm]
  rw [hEq, proj_comp_coherenceProj]

/-- **Idempotence and mutual orthogonality of coherence projectors**:
`ω_I ∘ ω_J = δ_{I, J} ω_I`. -/
theorem coherenceProj_comp_coherenceProj (P : SlitProjectorSystem N V) (I J : Finset (Fin N)) :
    (coherenceProj P I).comp (coherenceProj P J) = if I = J then coherenceProj P I else 0 := by
  calc (coherenceProj P I).comp (coherenceProj P J)
      = ∑ K ∈ I.powerset, ((-1 : ℝ) ^ (I.card + K.card)) •
          (P.proj K).comp (coherenceProj P J) := by
        conv_lhs => arg 1; unfold coherenceProj
        rw [linearMap_sum_comp]
        refine Finset.sum_congr rfl fun K _ => by rw [LinearMap.smul_comp]
    _ = ∑ K ∈ I.powerset, ((-1 : ℝ) ^ (I.card + K.card)) •
          (if J ⊆ K then coherenceProj P J else 0) := by
        refine Finset.sum_congr rfl fun K _ => by rw [proj_comp_coherenceProj]
    _ = if I = J then coherenceProj P I else 0 := by
        by_cases hJI : J ⊆ I
        · have hrew : (∑ K ∈ I.powerset, ((-1 : ℝ) ^ (I.card + K.card)) •
              (if J ⊆ K then coherenceProj P J else 0)) =
              (∑ K ∈ I.powerset.filter (fun K => J ⊆ K),
                (-1 : ℝ) ^ (I.card + K.card)) • coherenceProj P J := by
            rw [Finset.sum_smul, Finset.sum_filter]
            refine Finset.sum_congr rfl fun K _ => by split_ifs <;> simp
          rw [hrew]
          have hsign : (∑ K ∈ I.powerset.filter (fun K => J ⊆ K),
              (-1 : ℝ) ^ (I.card + K.card)) =
              (-1 : ℝ) ^ (I.card + J.card) *
              (∑ K ∈ I.powerset.filter (fun K => J ⊆ K), (-1 : ℝ) ^ (K.card + J.card)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun K _ => ?_
            have heven : I.card + J.card + (K.card + J.card) =
                (I.card + K.card) + 2 * J.card := by omega
            conv_rhs => rw [← pow_add, heven, pow_add, pow_mul]
            norm_num
          rw [hsign, sum_powerset_neg_one_pow_interval hJI]
          by_cases hEq : I = J
          · subst hEq
            have h2 : (-1 : ℝ) ^ (I.card + I.card) = 1 := by
              rw [← two_mul, pow_mul]; norm_num
            simp [h2]
          · have hne : J ≠ I := Ne.symm hEq
            simp [hEq, hne]
        · have hne : I ≠ J := fun h => hJI (h ▸ Finset.Subset.rfl)
          rw [ite_eq_right_iff.mpr fun h => (hne h).elim]
          refine Finset.sum_eq_zero fun K hK => ?_
          have hnot : ¬ J ⊆ K := fun h => hJI (h.trans (Finset.mem_powerset.mp hK))
          simp [hnot]

/-! ### Part 2: Maximal Interference Order `k` and the Quantum / Qutrit Example -/

/-- **Rank-`k` coherence decomposition (Eq. `\ref{coherence decomposition}`, `main.tex:231-233`)**:
every vector `s ∈ V` decomposes into coherence terms of order `1 ≤ |I| ≤ k`. -/
@[expose] def HasMaxInterferenceOrder (P : SlitProjectorSystem N V) (k : ℕ) : Prop :=
  ∀ s : V, s = ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin N) => 1 ≤ I.card ∧ I.card ≤ k),
    coherenceProj P I s

/-- A slit projector system has maximal interference order `k` if and only if every coherence
projector `ω_I` with `|I| > k` vanishes. -/
theorem hasMaxInterferenceOrder_iff (P : SlitProjectorSystem N V) (k : ℕ) :
    HasMaxInterferenceOrder P k ↔ ∀ I : Finset (Fin N), k < I.card → coherenceProj P I = 0 := by
  constructor
  · intro hord I hIk
    ext s
    have hs := hord s
    have hcomp := congrArg (coherenceProj P I) hs
    rw [map_sum] at hcomp
    have hzero : (∑ J ∈ Finset.univ.filter (fun J : Finset (Fin N) => 1 ≤ J.card ∧ J.card ≤ k),
        coherenceProj P I (coherenceProj P J s)) = 0 := by
      refine Finset.sum_eq_zero fun J hJ => ?_
      have hJk : J.card ≤ k := (Finset.mem_filter.mp hJ).2.2
      have hne : I ≠ J := fun h => by subst h; omega
      have := congrArg (fun f => f s) (coherenceProj_comp_coherenceProj P I J)
      simpa [LinearMap.comp_apply, hne] using this
    rw [hzero] at hcomp
    exact hcomp
  · intro hzero s
    have hid := congrArg (fun f => f s) (sum_coherenceProj_univ P)
    simp only [LinearMap.sum_apply, LinearMap.id_apply] at hid
    conv_lhs => rw [← hid]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun I _ hI => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] at hI
    rcases hI with hlt1 | hgt
    · have hI0 : I = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hI0; simp
    · rw [hzero I hgt, LinearMap.zero_apply]

/-- Concrete quantum slit-blocking projectors `P_I` on `N × N` real matrices (`main.tex:221-225`):
`(P_I ρ)_{ij} = ρ_{ij}` if `i ∈ I ∧ j ∈ I`, and `0` otherwise. -/
@[expose] def quantumSlitSystem (N : ℕ) :
    SlitProjectorSystem N (Matrix (Fin N) (Fin N) ℝ) where
  proj I :=
    { toFun := fun M => Matrix.of fun i j => if i ∈ I ∧ j ∈ I then M i j else 0
      map_add' := fun A B => by
        ext i j; simp only [Matrix.of_apply, Matrix.add_apply]; split_ifs <;> ring
      map_smul' := fun c A => by
        ext i j; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }
  proj_comp I J := by
    ext M i j
    simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
      Finset.mem_inter]
    by_cases hiI : i ∈ I <;> by_cases hjI : j ∈ I <;>
      by_cases hiJ : i ∈ J <;> by_cases hjJ : j ∈ J <;> simp [hiI, hjI, hiJ, hjJ]
  proj_empty := by
    ext M i j; simp
  proj_univ := by
    ext M i j; simp

/-- Entrywise formula for quantum coherence projectors `ω_I(ρ)` on `N × N` matrices:
`ω_I(ρ)_{ij} = ρ_{ij}` precisely when `I = {i, j}` (`main.tex:223-225`). -/
theorem quantumSlitSystem_coherenceProj_apply {N : ℕ} (I : Finset (Fin N))
    (ρ : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    coherenceProj (quantumSlitSystem N) I ρ i j =
      if I = {i, j} then ρ i j else 0 := by
  unfold coherenceProj
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, quantumSlitSystem, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
  by_cases hsub : ({i, j} : Finset (Fin N)) ⊆ I
  · have hrew : (∑ J ∈ I.powerset, (-1 : ℝ) ^ (I.card + J.card) *
        if i ∈ J ∧ j ∈ J then ρ i j else 0) =
        (∑ J ∈ I.powerset.filter (fun J => ({i, j} : Finset (Fin N)) ⊆ J),
          (-1 : ℝ) ^ (I.card + J.card)) * ρ i j := by
      rw [Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun J _ => ?_
      have hiff : ({i, j} : Finset (Fin N)) ⊆ J ↔ i ∈ J ∧ j ∈ J := by
        simp [Finset.insert_subset_iff]
      simp [hiff]
    rw [hrew]
    have hsign : (∑ J ∈ I.powerset.filter (fun J => ({i, j} : Finset (Fin N)) ⊆ J),
        (-1 : ℝ) ^ (I.card + J.card)) =
        (-1 : ℝ) ^ (I.card + ({i, j} : Finset (Fin N)).card) *
        (∑ J ∈ I.powerset.filter (fun J => ({i, j} : Finset (Fin N)) ⊆ J),
          (-1 : ℝ) ^ (J.card + ({i, j} : Finset (Fin N)).card)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun J _ => ?_
      have heven : I.card + ({i, j} : Finset (Fin N)).card +
          (J.card + ({i, j} : Finset (Fin N)).card) =
          (I.card + J.card) + 2 * ({i, j} : Finset (Fin N)).card := by omega
      conv_rhs => rw [← pow_add, heven, pow_add, pow_mul]
      norm_num
    rw [hsign, sum_powerset_neg_one_pow_interval hsub]
    by_cases hEq : I = {i, j}
    · subst hEq
      have h2 : (-1 : ℝ) ^
          (({i, j} : Finset (Fin N)).card + ({i, j} : Finset (Fin N)).card) = 1 := by
        rw [← two_mul, pow_mul]; norm_num
      simp [h2]
    · have hne : ({i, j} : Finset (Fin N)) ≠ I := Ne.symm hEq
      simp [hEq, hne]
  · have hne : I ≠ {i, j} := fun h => hsub (h ▸ Finset.Subset.rfl)
    rw [ite_eq_right_iff.mpr fun h => (hne h).elim]
    refine Finset.sum_eq_zero fun J hJ => ?_
    have hnot : ¬ (i ∈ J ∧ j ∈ J) := fun ⟨hiJ, hjJ⟩ =>
      hsub (Finset.insert_subset_iff.mpr ⟨Finset.mem_powerset.mp hJ hiJ,
        Finset.singleton_subset_iff.mpr (Finset.mem_powerset.mp hJ hjJ)⟩)
    simp [hnot]

/-- **Qutrit slit projector `P_{0,1}` (`main.tex:222`)**: projects a `3 × 3` density matrix onto
its top-left `2 × 2` block, zeroing row `2` and column `2`. -/
theorem qutrit_proj_01 (ρ : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    (quantumSlitSystem 3).proj ({0, 1} : Finset (Fin 3)) ρ i j =
      if i ≠ 2 ∧ j ≠ 2 then ρ i j else 0 := by
  simp only [quantumSlitSystem, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
    Finset.mem_insert, Finset.mem_singleton]
  fin_cases i <;> fin_cases j <;> simp

/-- **Qutrit coherence projector `ω_{0,1}` (`main.tex:224-225`)**: equals `P_{0,1} - P_0 - P_1` and
isolates the off-diagonal coherences `ρ_{01}` and `ρ_{10}`. -/
theorem qutrit_coherence_01 (ρ : Matrix (Fin 3) (Fin 3) ℝ) :
    coherenceProj (quantumSlitSystem 3) ({0, 1} : Finset (Fin 3)) ρ =
      (quantumSlitSystem 3).proj {0, 1} ρ - (quantumSlitSystem 3).proj {0} ρ -
        (quantumSlitSystem 3).proj {1} ρ ∧
    ∀ i j : Fin 3,
      coherenceProj (quantumSlitSystem 3) ({0, 1} : Finset (Fin 3)) ρ i j =
        if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then ρ i j else 0 := by
  have hentry : ∀ i j : Fin 3,
      coherenceProj (quantumSlitSystem 3) ({0, 1} : Finset (Fin 3)) ρ i j =
        if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then ρ i j else 0 := by
    intro i j
    rw [quantumSlitSystem_coherenceProj_apply]
    fin_cases i <;> fin_cases j <;>
      first
      | (rw [ite_eq_left_iff.mpr (fun h => (h (by decide)).elim),
          ite_eq_left_iff.mpr (fun h => (h (by decide)).elim)])
      | (rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide)),
          ite_eq_right_iff.mpr (fun h => absurd h (by decide))])
  refine ⟨?_, hentry⟩
  ext i j
  rw [hentry i j]
  simp only [Matrix.sub_apply, quantumSlitSystem, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- **Sorkin's theorem (`main.tex:219`)**: quantum theory has maximal interference order `k = 2`
for every number of slits `N`. -/
theorem quantumSlitSystem_hasMaxInterferenceOrder_two (N : ℕ) :
    HasMaxInterferenceOrder (quantumSlitSystem N) 2 := by
  rw [hasMaxInterferenceOrder_iff]
  intro I hI
  ext ρ i j
  rw [quantumSlitSystem_coherenceProj_apply]
  have hne : I ≠ {i, j} := by
    intro hEq
    have hcard : ({i, j} : Finset (Fin N)).card ≤ 2 := Finset.card_le_two
    rw [hEq] at hI
    omega
  simp [hne]

/-! ### Part 3: Slit-Local Oracles and Polynomial Degree Bound (`k * T`) -/

/-- A generalised oracle `O : BitString N → (V →ₗ[ℝ] V)` respecting the slit-projector structure
`P`: when slits outside `I` are closed (`P_I`), the oracle action depends only on the restriction
`f|_I` (`main.tex:203-215, 236-240`). -/
structure RankKOracle (P : SlitProjectorSystem N V) where
  /-- Linear transformation `O_f` representing a single query to oracle `f : BitString N`. -/
  op : BitString N → (V →ₗ[ℝ] V)
  /-- Slit-locality: if `f` and `g` agree on all open slits `i ∈ I`, then
  `O_f ∘ P_I = O_g ∘ P_I`. -/
  local_on_slits : ∀ (f g : BitString N) (I : Finset (Fin N)),
    (∀ i ∈ I, f i = g i) → (op f).comp (P.proj I) = (op g).comp (P.proj I)

/-- A `T`-query oracle algorithm in a real vector space `V` with slit projectors `P` and oracle `O`:
starts from initial state `init`, interleaves `T` oracle calls `O_f` with `f`-independent linear
transformations `step t`, and applies a final linear effect `acceptEff` (`main.tex:238-240`). -/
structure OracleQueryAlgorithm {P : SlitProjectorSystem N V} (O : RankKOracle P) (T : ℕ) where
  /-- Initial state vector `|s_0)`. -/
  init : V
  /-- `T` oracle-independent linear transformations `U_t` applied after each query. -/
  step : Fin T → (V →ₗ[ℝ] V)
  /-- Final measurement effect `e` giving acceptance probability `e(|s_T(f)))`. -/
  acceptEff : V →ₗ[ℝ] ℝ

/-- State vector `|s_t(f))` after `t ≤ T` queries to oracle `f`. -/
@[expose] def OracleQueryAlgorithm.stateAt {P : SlitProjectorSystem N V} {O : RankKOracle P} {T : ℕ}
    (A : OracleQueryAlgorithm O T) (f : BitString N) : (t : ℕ) → t ≤ T → V
  | 0, _ => A.init
  | t + 1, ht => A.step ⟨t, ht⟩ (O.op f (A.stateAt f t (Nat.le_of_lt ht)))

/-- Acceptance probability `P_acc(f) = e(|s_T(f)))` of a `T`-query algorithm on oracle `f`. -/
@[expose] def OracleQueryAlgorithm.acceptProb {P : SlitProjectorSystem N V} {O : RankKOracle P}
    {T : ℕ} (A : OracleQueryAlgorithm O T) (f : BitString N) : ℝ :=
  A.acceptEff (A.stateAt f T le_rfl)

/-- A `BitString N`-parametrized family of vectors in `V` is a degree-`≤ D` polynomial state if it
is a finite linear combination of constant vectors with coefficients in `lowDegree ℝ (Fin N) D`. -/
private def IsPolyState (D : ℕ) (S : BitString N → V) : Prop :=
  ∃ (m : ℕ) (p : Fin m → BitString N → ℝ) (v : Fin m → V),
    (∀ j, p j ∈ lowDegree ℝ (Fin N) D) ∧ ∀ f, S f = ∑ j, p j f • v j

/-- Indicator polynomial of the restriction `f|_I = a` on a slit subset `I`. -/
private def restrictInd {N : ℕ} (I : Finset (Fin N)) (a : I → Bool) (f : BitString N) : ℝ :=
  ∏ i : I, if a i then bitVal ℝ (f i.1) else 1 - bitVal ℝ (f i.1)

private theorem restrictInd_apply {N : ℕ} (I : Finset (Fin N)) (a : I → Bool) (f : BitString N) :
    restrictInd I a f = if (∀ i : I, f i.1 = a i) then 1 else 0 := by
  unfold restrictInd
  by_cases h : ∀ i : I, f i.1 = a i
  · rw [ite_eq_left_iff.mpr fun hn => (hn h).elim]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [h i]
    cases a i <;> simp [bitVal]
  · rw [ite_eq_right_iff.mpr fun hp => (h hp).elim]
    push Not at h
    obtain ⟨i, hi⟩ := h
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    cases ha : a i <;> cases hf : f i.1 <;> simp_all [bitVal]

private theorem restrictInd_mem_lowDegree {N : ℕ} (I : Finset (Fin N)) (a : I → Bool) :
    restrictInd I a ∈ lowDegree ℝ (Fin N) I.card := by
  have hfac : ∀ i : I, (fun f : BitString N =>
      if a i then bitVal ℝ (f i.1) else 1 - bitVal ℝ (f i.1)) ∈ lowDegree ℝ (Fin N) 1 := by
    intro i
    cases a i
    · exact one_sub_mem_lowDegree (bitVal_mem_lowDegree (R := ℝ) i.1)
    · exact bitVal_mem_lowDegree (R := ℝ) i.1
  have hprod := prod_mem_lowDegree (R := ℝ) (Finset.univ : Finset I) (a := 1)
    (fun i _ => hfac i)
  have hcard : (Finset.univ : Finset I).card * 1 = I.card := by simp
  rw [hcard] at hprod
  convert hprod using 1
  funext f
  simp [restrictInd, Finset.prod_apply]

/-- Extend a partial assignment `a : I → Bool` by `false` outside `I`. -/
private def extendAssign {N : ℕ} (I : Finset (Fin N)) (a : I → Bool) : BitString N :=
  fun i => if hi : i ∈ I then a ⟨i, hi⟩ else false

private theorem oracle_coherence_expand {P : SlitProjectorSystem N V} (O : RankKOracle P)
    (I : Finset (Fin N)) (v : V) (f : BitString N) :
    O.op f (coherenceProj P I v) =
      ∑ a : I → Bool, restrictInd I a f • O.op (extendAssign I a) (coherenceProj P I v) := by
  let af : I → Bool := fun i => f i.1
  rw [Finset.sum_eq_single af]
  · have h1 : restrictInd I af f = 1 := by
      rw [restrictInd_apply]
      simp [af]
    rw [h1, one_smul]
    have hproj : coherenceProj P I v = P.proj I (coherenceProj P I v) := by
      have := congrArg (fun L => L v) (proj_comp_coherenceProj P I I)
      simpa [LinearMap.comp_apply] using this.symm
    rw [hproj]
    have hloc := congrArg (fun L => L (coherenceProj P I v))
      (O.local_on_slits f (extendAssign I af) I fun i hi => by simp [extendAssign, hi, af])
    simpa [LinearMap.comp_apply] using hloc
  · intro a _ hne
    have h0 : restrictInd I a f = 0 := by
      rw [restrictInd_apply]
      have hnot : ¬ ∀ i : I, f i.1 = a i := fun h => hne (funext fun i => (h i).symm)
      rw [ite_eq_right_iff.mpr fun hp => (hnot hp).elim]
    rw [h0, zero_smul]
  · intro h; exact (h (Finset.mem_univ af)).elim

private theorem isPolyState_linearMap {D : ℕ} {S : BitString N → V}
    (hS : IsPolyState D S) (L : V →ₗ[ℝ] V) :
    IsPolyState D (fun f => L (S f)) := by
  rcases hS with ⟨m, p, v, hp, hSf⟩
  refine ⟨m, p, fun j => L (v j), hp, fun f => ?_⟩
  dsimp only
  rw [hSf f, map_sum]
  exact Finset.sum_congr rfl fun j _ => map_smul L (p j f) (v j)

private theorem isPolyState_oracle {P : SlitProjectorSystem N V} (O : RankKOracle P)
    {k D : ℕ} (hord : HasMaxInterferenceOrder P k) {S : BitString N → V}
    (hS : IsPolyState D S) :
    IsPolyState (D + k) (fun f => O.op f (S f)) := by
  rcases hS with ⟨m, p, v, hp, hSf⟩
  let IdxK : Finset (Finset (Fin N)) :=
    Finset.univ.filter fun I : Finset (Fin N) => 1 ≤ I.card ∧ I.card ≤ k
  let SigmaIdx := (j : Fin m) × (I : IdxK) × (I.1 → Bool)
  let e : SigmaIdx ≃ Fin (Fintype.card SigmaIdx) := Fintype.equivFin SigmaIdx
  refine ⟨Fintype.card SigmaIdx,
    fun idx => let s := e.symm idx; p s.1 * restrictInd s.2.1.1 s.2.2,
    fun idx => let s := e.symm idx;
      O.op (extendAssign s.2.1.1 s.2.2) (coherenceProj P s.2.1.1 (v s.1)),
    fun idx => ?_, fun f => ?_⟩
  · dsimp only
    have hI : (e.symm idx).2.1.1.card ≤ k := (Finset.mem_filter.mp (e.symm idx).2.1.2).2.2
    exact mul_mem_lowDegree (hp _) (lowDegree_mono hI (restrictInd_mem_lowDegree _ _))
  · dsimp only
    rw [hSf f, map_sum]
    have hstep1 : (∑ j : Fin m, O.op f (p j f • v j)) =
        ∑ j : Fin m, ∑ I : IdxK, ∑ a : I.1 → Bool,
          (p j f * restrictInd I.1 a f) •
            O.op (extendAssign I.1 a) (coherenceProj P I.1 (v j)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul]
      conv_lhs => rw [hord (v j)]
      rw [map_sum, Finset.smul_sum]
      rw [← Finset.sum_coe_sort IdxK]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [oracle_coherence_expand O I.1 (v j) f, Finset.smul_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [smul_smul]
    rw [hstep1]
    symm
    exact (Fintype.sum_equiv e.symm
      (fun idx => (p (e.symm idx).1 f * restrictInd (e.symm idx).2.1.1 (e.symm idx).2.2 f) •
        O.op (extendAssign (e.symm idx).2.1.1 (e.symm idx).2.2)
          (coherenceProj P (e.symm idx).2.1.1 (v (e.symm idx).1)))
      (fun s : SigmaIdx => (p s.1 f * restrictInd s.2.1.1 s.2.2 f) •
        O.op (extendAssign s.2.1.1 s.2.2) (coherenceProj P s.2.1.1 (v s.1)))
      (fun _ => rfl)).trans (by
        dsimp only [SigmaIdx]
        rw [Fintype.sum_sigma]
        exact Finset.sum_congr rfl fun j _ => Fintype.sum_sigma _)

private theorem stateAt_isPolyState {P : SlitProjectorSystem N V} {O : RankKOracle P} {T k : ℕ}
    (hord : HasMaxInterferenceOrder P k) (A : OracleQueryAlgorithm O T) :
    ∀ (t : ℕ) (ht : t ≤ T), IsPolyState (k * t) (fun f => A.stateAt f t ht)
  | 0, _ => by
    refine ⟨1, fun _ => 1, fun _ => A.init, fun _ => one_mem_lowDegree 0, fun f => ?_⟩
    simp [OracleQueryAlgorithm.stateAt]
  | t + 1, ht => by
    have hih := stateAt_isPolyState hord A t (Nat.le_of_lt ht)
    have hor := isPolyState_oracle O hord hih
    have hlin := isPolyState_linearMap hor (A.step ⟨t, ht⟩)
    simpa [OracleQueryAlgorithm.stateAt, Nat.mul_succ] using hlin

/-- **Degree bound for rank-`k` oracle algorithms (`main.tex:238-240`)**:
every `T`-query algorithm in a theory with maximal interference order `k` has acceptance
probability represented by a real multilinear polynomial of degree at most `k * T`. -/
theorem acceptProb_mem_lowDegree {P : SlitProjectorSystem N V} {O : RankKOracle P} {T k : ℕ}
    (hord : HasMaxInterferenceOrder P k) (A : OracleQueryAlgorithm O T) :
    A.acceptProb ∈ lowDegree ℝ (Fin N) (k * T) := by
  rcases stateAt_isPolyState hord A T le_rfl with ⟨m, p, v, hp, hSf⟩
  have heq : A.acceptProb = ∑ j : Fin m, (A.acceptEff (v j)) • p j := by
    funext f
    simp only [OracleQueryAlgorithm.acceptProb, hSf f, map_sum, map_smul, smul_eq_mul,
      Finset.sum_apply, Pi.smul_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [heq]
  exact sum_mem_lowDegree Finset.univ fun j _ => Submodule.smul_mem _ _ (hp j)

/-! ### Part 4: Section 3.2 New Theorem — `PARITY` and `SEARCH` Bounds (`main.tex:238-240`) -/

/-- Exact Fourier coefficient of `bitVal ℝ ∘ parity N` at the top character `Finset.univ`:
equals `-1 / 2` for `N ≥ 1`. -/
private theorem fourierCoeff_bitVal_parity_univ (N : ℕ) (hN : 1 ≤ N) :
    fourierCoeff (fun x : BitString N => bitVal ℝ (parity N x)) Finset.univ = -(1 / 2 : ℝ) := by
  have hbit : ∀ x : BitString N, bitVal ℝ (parity N x) = (1 - chi ℝ Finset.univ x) / 2 :=
    fun x => by
    have hchi : chi ℝ (Finset.univ : Finset (Fin N)) x = signVal (parity N x) :=
      chi_eq_signVal_parityOn Finset.univ x
    rw [hchi, signVal_eq_one_sub_two_mul_bitVal]
    ring
  rw [fourierCoeff_eq_sum]
  have hsum : (∑ x : BitString N, bitVal ℝ (parity N x) * chi ℝ Finset.univ x) =
      -((2 : ℝ) ^ N) / 2 := by
    have h1 : (∑ x : BitString N, bitVal ℝ (parity N x) * chi ℝ Finset.univ x) =
        (∑ x : BitString N, chi ℝ Finset.univ x - ∑ x : BitString N, (1 : ℝ)) / 2 := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hbit x]
      have hsq : chi ℝ (Finset.univ : Finset (Fin N)) x * chi ℝ Finset.univ x = 1 :=
        chi_mul_self Finset.univ x
      linear_combination -(1 / 2 : ℝ) * hsq
    rw [h1, sum_chi]
    have hne : (Finset.univ : Finset (Fin N)) ≠ ∅ :=
      Finset.Nonempty.ne_empty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩)
    simp [hne]
  rw [hsum, Fintype.card_fin]
  have hpos : (2 : ℝ) ^ N ≠ 0 := by positivity
  field_simp [hpos]

/-- **New Theorem (Section 3.2, `PARITY`, bounded error `< 1 / 2`, `main.tex:238-240`)**:
in any theory whose states satisfy the rank-`k` coherence decomposition
(Eq. `\ref{coherence decomposition}`), any `T`-query algorithm solving `PARITY` on `N` bits
with error `ε < 1 / 2` satisfies `N ≤ k * T` (hence `⌈N / k⌉ ≤ T` for `k ≥ 1`). -/
theorem parity_boundedError_query_lower_bound {P : SlitProjectorSystem N V} {O : RankKOracle P}
    {T k : ℕ} (hord : HasMaxInterferenceOrder P k) (A : OracleQueryAlgorithm O T)
    {ε : ℝ} (hε : ε < 1 / 2)
    (hsolve : ∀ x : BitString N, |A.acceptProb x - bitVal ℝ (parity N x)| ≤ ε) :
    N ≤ k * T := by
  by_contra hlt
  push Not at hlt
  have hN : 1 ≤ N := by omega
  have hdeg := acceptProb_mem_lowDegree hord A
  have hf0 : fourierCoeff A.acceptProb Finset.univ = 0 :=
    fourierCoeff_eq_zero_of_mem_lowDegree hdeg (by simpa using hlt)
  have hfP : fourierCoeff (fun x => bitVal ℝ (parity N x)) Finset.univ = -(1 / 2 : ℝ) :=
    fourierCoeff_bitVal_parity_univ N hN
  have hdiff : |fourierCoeff A.acceptProb Finset.univ -
      fourierCoeff (fun x => bitVal ℝ (parity N x)) Finset.univ| ≤ ε := by
    rw [← fourierCoeff_sub, fourierCoeff_eq_sum, Fintype.card_fin]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    calc |∑ x : BitString N, (A.acceptProb x - bitVal ℝ (parity N x)) * chi ℝ Finset.univ x|
        ≤ ∑ x : BitString N, |(A.acceptProb x - bitVal ℝ (parity N x)) * chi ℝ Finset.univ x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x : BitString N, ε := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [abs_mul, abs_chi, mul_one]
          exact hsolve x
      _ = ε * (2 : ℝ) ^ N := by
          simp [Finset.sum_const, mul_comm]
  rw [hf0, hfP] at hdiff
  norm_num at hdiff
  linarith

/-- **New Theorem (Section 3.2, `PARITY`, exact & ceiling form, `main.tex:238-240`)**:
for `k ≥ 1`, solving `PARITY` on `N` bits (with any error `ε < 1 / 2`, in particular exact `ε = 0`)
requires at least `⌈(N : ℝ) / k⌉₊` oracle queries. -/
theorem parity_query_lower_bound {P : SlitProjectorSystem N V} {O : RankKOracle P}
    {T k : ℕ} (hk : 1 ≤ k) (hord : HasMaxInterferenceOrder P k) (A : OracleQueryAlgorithm O T)
    {ε : ℝ} (hε : ε < 1 / 2)
    (hsolve : ∀ x : BitString N, |A.acceptProb x - bitVal ℝ (parity N x)| ≤ ε) :
    ⌈(N : ℝ) / (k : ℝ)⌉₊ ≤ T := by
  have hmul : N ≤ k * T := parity_boundedError_query_lower_bound hord A hε hsolve
  rw [Nat.ceil_le]
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [div_le_iff₀ hkpos]
  exact_mod_cast (by linarith : N ≤ T * k)

/-- **New Theorem (Section 3.2, `SEARCH`, polynomial method, `main.tex:238-240`)**:
in any theory with maximal interference order `k` (with no additional norm assumptions), any
`T`-query algorithm deciding the unordered search problem `OR_N` (`Cslib.threshold N 1`) with
bounded error `ε` satisfies `(1 - 2 ε) N ≤ 2 (k T)^2`. -/
theorem search_query_lower_bound_poly {P : SlitProjectorSystem N V} {O : RankKOracle P}
    {T k : ℕ} (hord : HasMaxInterferenceOrder P k) (A : OracleQueryAlgorithm O T)
    {ε : ℝ} (hsolve : ∀ x : BitString N, |A.acceptProb x - bitVal ℝ (threshold N 1 x)| ≤ ε) :
    (1 - 2 * ε) * (N : ℝ) ≤ 2 * ((k * T : ℕ) : ℝ) ^ 2 := by
  have h := Cslib.QueryComplexity.one_sub_two_mul_mul_blockSensitivity_le_of_mem_lowDegree
    (acceptProb_mem_lowDegree hord A) hsolve
  rwa [Cslib.QueryComplexity.blockSensitivity_threshold_one_right] at h

/-- **New Theorem (Sec. 3.2, `SEARCH`, sharp Lee–Selby `Ω(√(N / k))` bound, `main.tex:238-240`)**:
in a rank-`k` inner-product state space where the coherence projectors `ω_I` are mutually
orthogonal (`⟨ω_I u, ω_J v⟩ = 0` for `I ≠ J`), all evolution steps and oracle calls are
contractive (`‖U_t v‖ ≤ ‖v‖`, `‖O_f v‖ ≤ ‖v‖`), `‖s_0‖ ≤ 1`, and the final effect is
`1`-Lipschitz (`|e(u) - e(v)| ≤ ‖u - v‖`), any `T`-query algorithm separating every single-marked
oracle `e_j` from the empty oracle `0` by gap `δ` satisfies `(δ / 2) √(N / k) ≤ T`. -/
theorem search_query_lower_bound_hybrid {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {P : SlitProjectorSystem N W} {O : RankKOracle P} {T k : ℕ}
    (hk : 1 ≤ k) (hord : HasMaxInterferenceOrder P k) (A : OracleQueryAlgorithm O T)
    (horth : ∀ (I J : Finset (Fin N)), I ≠ J →
      ∀ u v : W, inner ℝ (coherenceProj P I u) (coherenceProj P J v) = 0)
    (hinit : ‖A.init‖ ≤ 1)
    (hstep : ∀ (t : Fin T) (v : W), ‖A.step t v‖ ≤ ‖v‖)
    (horacle : ∀ (f : BitString N) (v : W), ‖O.op f v‖ ≤ ‖v‖)
    (heff : ∀ u v : W, |A.acceptEff u - A.acceptEff v| ≤ ‖u - v‖)
    {δ : ℝ}
    (hsep : ∀ j : Fin N,
      δ ≤ |A.acceptProb (fun i => decide (i = j)) - A.acceptProb (fun _ => false)|) :
    (δ / 2) * Real.sqrt ((N : ℝ) / (k : ℝ)) ≤ (T : ℝ) := by
  let f0 : BitString N := fun _ => false
  let fj : Fin N → BitString N := fun j i => decide (i = j)
  let IdxK : Finset (Finset (Fin N)) :=
    Finset.univ.filter fun I : Finset (Fin N) => 1 ≤ I.card ∧ I.card ≤ k
  -- Helper: orthogonality gives `‖∑_{I ∈ s} ω_I v‖^2 = ∑_{I ∈ s} ‖ω_I v‖^2`.
  have hpyth : ∀ (s : Finset (Finset (Fin N))) (v : W),
      ‖∑ I ∈ s, coherenceProj P I v‖ ^ 2 = ∑ I ∈ s, ‖coherenceProj P I v‖ ^ 2 := by
    intro s v
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert I s hIs ih =>
      rw [Finset.sum_insert hIs, Finset.sum_insert hIs]
      have horth_sum : inner ℝ (coherenceProj P I v) (∑ J ∈ s, coherenceProj P J v) = 0 := by
        rw [inner_sum]
        exact Finset.sum_eq_zero fun J hJ => horth I J (fun h => hIs (h ▸ hJ)) v v
      rw [norm_add_sq_real, horth_sum, mul_zero, add_zero, ih]
  -- Contractive evolution preserves `‖stateAt f0 t‖ ≤ 1`.
  have hnorm_state : ∀ (t : ℕ) (ht : t ≤ T), ‖A.stateAt f0 t ht‖ ≤ 1 := by
    intro t
    induction t with
    | zero => intro _; exact hinit
    | succ t ih =>
      intro ht
      calc ‖A.stateAt f0 (t + 1) ht‖
          = ‖A.step ⟨t, ht⟩ (O.op f0 (A.stateAt f0 t (Nat.le_of_lt ht)))‖ := rfl
        _ ≤ ‖O.op f0 (A.stateAt f0 t (Nat.le_of_lt ht))‖ := hstep ⟨t, ht⟩ _
        _ ≤ ‖A.stateAt f0 t (Nat.le_of_lt ht)‖ := horacle f0 _
        _ ≤ 1 := ih (Nat.le_of_lt ht)
  -- Hybrid inequality: `‖s_t(fj j) - s_t(f0)‖ ≤ ∑_{r < t} ‖(O_{fj j} - O_{f0}) s_r(f0)‖`.
  have hhybrid : ∀ (j : Fin N) (t : ℕ) (ht : t ≤ T),
      ‖A.stateAt (fj j) t ht - A.stateAt f0 t ht‖ ≤
        ∑ r : Fin t, ‖O.op (fj j) (A.stateAt f0 r.val (by omega)) -
          O.op f0 (A.stateAt f0 r.val (by omega))‖ := by
    intro j t
    induction t with
    | zero => intro _; simp [OracleQueryAlgorithm.stateAt]
    | succ t ih =>
      intro ht
      rw [Fin.sum_univ_castSucc]
      have h1 : A.stateAt (fj j) (t + 1) ht - A.stateAt f0 (t + 1) ht =
          A.step ⟨t, ht⟩ (O.op (fj j) (A.stateAt (fj j) t (Nat.le_of_lt ht)) -
            O.op f0 (A.stateAt f0 t (Nat.le_of_lt ht))) := by
        simp [OracleQueryAlgorithm.stateAt, map_sub]
      have hsplit : O.op (fj j) (A.stateAt (fj j) t (Nat.le_of_lt ht)) -
            O.op f0 (A.stateAt f0 t (Nat.le_of_lt ht)) =
          O.op (fj j) (A.stateAt (fj j) t (Nat.le_of_lt ht) - A.stateAt f0 t (Nat.le_of_lt ht)) +
          (O.op (fj j) (A.stateAt f0 t (Nat.le_of_lt ht)) -
            O.op f0 (A.stateAt f0 t (Nat.le_of_lt ht))) := by
        rw [map_sub]; abel
      calc ‖A.stateAt (fj j) (t + 1) ht - A.stateAt f0 (t + 1) ht‖
          ≤ ‖O.op (fj j) (A.stateAt (fj j) t (Nat.le_of_lt ht)) -
              O.op f0 (A.stateAt f0 t (Nat.le_of_lt ht))‖ := by
            rw [h1]; exact hstep ⟨t, ht⟩ _
        _ ≤ ‖O.op (fj j) (A.stateAt (fj j) t (Nat.le_of_lt ht) -
                A.stateAt f0 t (Nat.le_of_lt ht))‖ +
            ‖O.op (fj j) (A.stateAt f0 t (Nat.le_of_lt ht)) -
              O.op f0 (A.stateAt f0 t (Nat.le_of_lt ht))‖ := by
            rw [hsplit]; exact norm_add_le _ _
        _ ≤ ‖A.stateAt (fj j) t (Nat.le_of_lt ht) - A.stateAt f0 t (Nat.le_of_lt ht)‖ +
            ‖O.op (fj j) (A.stateAt f0 t (Nat.le_of_lt ht)) -
              O.op f0 (A.stateAt f0 t (Nat.le_of_lt ht))‖ := by
            gcongr; exact horacle (fj j) _
        _ ≤ (∑ r : Fin t, ‖O.op (fj j) (A.stateAt f0 r.val (by omega)) -
                O.op f0 (A.stateAt f0 r.val (by omega))‖) +
            ‖O.op (fj j) (A.stateAt f0 t (Nat.le_of_lt ht)) -
              O.op f0 (A.stateAt f0 t (Nat.le_of_lt ht))‖ := by
            gcongr; exact ih (Nat.le_of_lt ht)
  -- At each query step `r`, `∑_j ‖(O_{fj j} - O_{f0}) v‖^2 ≤ 4 k ‖v‖^2`.
  have hstep_sq : ∀ v : W,
      ∑ j : Fin N, ‖O.op (fj j) v - O.op f0 v‖ ^ 2 ≤ 4 * (k : ℝ) * ‖v‖ ^ 2 := by
    intro v
    have hsingle : ∀ j : Fin N,
        ‖O.op (fj j) v - O.op f0 v‖ ^ 2 ≤
          4 * ∑ I ∈ IdxK.filter (fun I => j ∈ I), ‖coherenceProj P I v‖ ^ 2 := by
      intro j
      let wj : W := ∑ I ∈ IdxK.filter (fun I => j ∈ I), coherenceProj P I v
      have hdiff_eq : O.op (fj j) v - O.op f0 v = O.op (fj j) wj - O.op f0 wj := by
        conv_lhs => rw [hord v]
        rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
        rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun I hI hnot => ?_
        have hjnot : j ∉ I := fun hj => hnot (Finset.mem_filter.mpr ⟨hI, hj⟩)
        have hproj : coherenceProj P I v = P.proj I (coherenceProj P I v) := by
          have := congrArg (fun L => L v) (proj_comp_coherenceProj P I I)
          simpa [LinearMap.comp_apply] using this.symm
        rw [hproj]
        have hloc := congrArg (fun L => L (coherenceProj P I v))
          (O.local_on_slits (fj j) f0 I fun i hi => by
            have hne : i ≠ j := fun h => hjnot (h ▸ hi)
            simp [fj, f0, hne])
        simp only [LinearMap.comp_apply] at hloc
        rw [hloc, sub_self]
      have hnorm_le : ‖O.op (fj j) wj - O.op f0 wj‖ ≤ 2 * ‖wj‖ := by
        calc ‖O.op (fj j) wj - O.op f0 wj‖
            ≤ ‖O.op (fj j) wj‖ + ‖O.op f0 wj‖ := norm_sub_le _ _
          _ ≤ ‖wj‖ + ‖wj‖ := add_le_add (horacle (fj j) wj) (horacle f0 wj)
          _ = 2 * ‖wj‖ := by ring
      rw [hdiff_eq]
      calc ‖O.op (fj j) wj - O.op f0 wj‖ ^ 2
          ≤ (2 * ‖wj‖) ^ 2 := by gcongr
        _ = 4 * ‖wj‖ ^ 2 := by ring
        _ = 4 * ∑ I ∈ IdxK.filter (fun I => j ∈ I), ‖coherenceProj P I v‖ ^ 2 := by
            rw [hpyth]
    calc ∑ j : Fin N, ‖O.op (fj j) v - O.op f0 v‖ ^ 2
        ≤ ∑ j : Fin N, 4 * ∑ I ∈ IdxK.filter (fun I => j ∈ I), ‖coherenceProj P I v‖ ^ 2 :=
          Finset.sum_le_sum fun j _ => hsingle j
      _ = 4 * ∑ j : Fin N, ∑ I ∈ IdxK, if j ∈ I then ‖coherenceProj P I v‖ ^ 2 else 0 := by
          rw [← Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun j _ => Finset.sum_filter _ _
      _ = 4 * ∑ I ∈ IdxK, (I.card : ℝ) * ‖coherenceProj P I v‖ ^ 2 := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun I _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hfilt : Finset.univ.filter (fun j : Fin N => j ∈ I) = I := by
            ext j; simp
          rw [hfilt]
      _ ≤ 4 * ∑ I ∈ IdxK, (k : ℝ) * ‖coherenceProj P I v‖ ^ 2 := by
          gcongr with I hI
          exact_mod_cast (Finset.mem_filter.mp hI).2.2
      _ = 4 * (k : ℝ) * ∑ I ∈ IdxK, ‖coherenceProj P I v‖ ^ 2 := by
          rw [← Finset.mul_sum, mul_assoc]
      _ = 4 * (k : ℝ) * ‖v‖ ^ 2 := by
          rw [← hpyth IdxK v, ← hord v]
  -- Cauchy–Schwarz at each step `r < T`: `∑_j ‖(O_{fj j} - O_{f0}) s_r(f0)‖ ≤ 2 √(N k)`.
  have hstep_sum : ∀ r : Fin T,
      ∑ j : Fin N, ‖O.op (fj j) (A.stateAt f0 r.val (Nat.le_of_lt r.isLt)) -
        O.op f0 (A.stateAt f0 r.val (Nat.le_of_lt r.isLt))‖ ≤
        2 * Real.sqrt ((N : ℝ) * (k : ℝ)) := by
    intro r
    let a : Fin N → ℝ := fun j =>
      ‖O.op (fj j) (A.stateAt f0 r.val (Nat.le_of_lt r.isLt)) -
        O.op f0 (A.stateAt f0 r.val (Nat.le_of_lt r.isLt))‖
    have hcs : (∑ j : Fin N, a j) ^ 2 ≤ (N : ℝ) * ∑ j : Fin N, a j ^ 2 := by
      have h0 : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, (a i - a j) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : (∑ i : Fin N, ∑ j : Fin N, (a i - a j) ^ 2) =
          2 * (N : ℝ) * (∑ i : Fin N, a i ^ 2) - 2 * (∑ i : Fin N, a i) ^ 2 := by
        have h1 : ∀ i j : Fin N, (a i - a j) ^ 2 = a i ^ 2 + a j ^ 2 - 2 * (a i * a j) :=
          fun i j => by ring
        simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul,
          ← sq]
        ring
      linarith
    have hsum_sq : ∑ j : Fin N, a j ^ 2 ≤ 4 * (k : ℝ) := by
      calc ∑ j : Fin N, a j ^ 2
          ≤ 4 * (k : ℝ) * ‖A.stateAt f0 r.val (Nat.le_of_lt r.isLt)‖ ^ 2 := hstep_sq _
        _ ≤ 4 * (k : ℝ) * 1 ^ 2 := by
            gcongr
            exact hnorm_state r.val (Nat.le_of_lt r.isLt)
        _ = 4 * (k : ℝ) := by ring
    have hsq_bound : (∑ j : Fin N, a j) ^ 2 ≤ (2 * Real.sqrt ((N : ℝ) * (k : ℝ))) ^ 2 := by
      calc (∑ j : Fin N, a j) ^ 2
          ≤ (N : ℝ) * ∑ j : Fin N, a j ^ 2 := hcs
        _ ≤ (N : ℝ) * (4 * (k : ℝ)) := by gcongr
        _ = 4 * ((N : ℝ) * (k : ℝ)) := by ring
        _ = (2 * Real.sqrt ((N : ℝ) * (k : ℝ))) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hnonneg : 0 ≤ 2 * Real.sqrt ((N : ℝ) * (k : ℝ)) := by positivity
    nlinarith [sq_nonneg (∑ j : Fin N, a j - 2 * Real.sqrt ((N : ℝ) * (k : ℝ))),
      Finset.sum_nonneg (s := (Finset.univ : Finset (Fin N))) (f := a) (fun _ _ => norm_nonneg _)]
  -- Combine separation, Lipschitz effect, hybrid inequality, and Cauchy–Schwarz.
  have htotal : (N : ℝ) * δ ≤ (T : ℝ) * (2 * Real.sqrt ((N : ℝ) * (k : ℝ))) := by
    calc (N : ℝ) * δ
        = ∑ _j : Fin N, δ := by simp
      _ ≤ ∑ j : Fin N, |A.acceptProb (fj j) - A.acceptProb f0| :=
          Finset.sum_le_sum fun j _ => hsep j
      _ ≤ ∑ j : Fin N, ‖A.stateAt (fj j) T le_rfl - A.stateAt f0 T le_rfl‖ :=
          Finset.sum_le_sum fun j _ => heff _ _
      _ ≤ ∑ j : Fin N, ∑ r : Fin T,
            ‖O.op (fj j) (A.stateAt f0 r.val (Nat.le_of_lt r.isLt)) -
              O.op f0 (A.stateAt f0 r.val (Nat.le_of_lt r.isLt))‖ :=
          Finset.sum_le_sum fun j _ => hhybrid j T le_rfl
      _ = ∑ r : Fin T, ∑ j : Fin N,
            ‖O.op (fj j) (A.stateAt f0 r.val (Nat.le_of_lt r.isLt)) -
              O.op f0 (A.stateAt f0 r.val (Nat.le_of_lt r.isLt))‖ :=
          Finset.sum_comm
      _ ≤ ∑ _r : Fin T, 2 * Real.sqrt ((N : ℝ) * (k : ℝ)) :=
          Finset.sum_le_sum fun r _ => hstep_sum r
      _ = (T : ℝ) * (2 * Real.sqrt ((N : ℝ) * (k : ℝ))) := by simp
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  by_cases hN0 : N = 0
  · subst hN0; simp
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
    have hsqrt_pos : 0 < Real.sqrt ((N : ℝ) * (k : ℝ)) := Real.sqrt_pos.mpr (mul_pos hNpos hkpos)
    have hdiv : (δ / 2) * Real.sqrt ((N : ℝ) / (k : ℝ)) =
        (N : ℝ) * δ / (2 * Real.sqrt ((N : ℝ) * (k : ℝ))) := by
      rw [Real.sqrt_div (le_of_lt hNpos), Real.sqrt_mul (le_of_lt hNpos)]
      have hsN : Real.sqrt (N : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hNpos)
      have hsK : Real.sqrt (k : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hkpos)
      field_simp [hsN, hsK]
      rw [Real.sq_sqrt (le_of_lt hNpos)]
    rw [hdiv, div_le_iff₀ (by positivity)]
    linarith

/-! ### Part 5: Non-Vacuous Rank-`k` Witness and Sharp `⌈N / k⌉` `PARITY` Upper Bound -/

/-- Index type of non-empty slit subsets of cardinality at most `k`. -/
abbrev RankKIdx (N k : ℕ) : Type :=
  { I : Finset (Fin N) // 1 ≤ I.card ∧ I.card ≤ k }

/-- Concrete Euclidean state space `ℝ^{RankKIdx N k × Bool}` of a rank-`k` interference theory
carrying a slit-coherence register and a target ancilla bit (`main.tex:205, 231-233`). -/
abbrev RankKSpace (N k : ℕ) : Type :=
  EuclideanSpace ℝ (RankKIdx N k × Bool)

/-- Concrete rank-`k` slit projector system on `RankKSpace N k`:
`P_J` retains exactly the coordinates `(K, b)` with `K ⊆ J`. -/
noncomputable def rankKSlitSystem (N k : ℕ) : SlitProjectorSystem N (RankKSpace N k) where
  proj J :=
    { toFun := fun v => WithLp.toLp 2 fun p => if p.1.1 ⊆ J then v p else 0
      map_add' := fun u v => by
        ext p; simp only [PiLp.add_apply]; split_ifs <;> ring
      map_smul' := fun c u => by
        ext p; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }
  proj_comp I J := by
    ext v p
    simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, Finset.subset_inter_iff]
    by_cases hI : p.1.1 ⊆ I <;> by_cases hJ : p.1.1 ⊆ J <;> simp [hI, hJ]
  proj_empty := by
    ext v p
    have hne : p.1.1 ≠ ∅ := Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by
      have := p.1.2.1; omega))
    simp [hne]
  proj_univ := by
    ext v p; simp

/-- Coherence projectors of `rankKSlitSystem N k` are the exact slit-sector projections. -/
theorem rankKSlitSystem_coherenceProj_apply {N k : ℕ} (I : Finset (Fin N))
    (v : RankKSpace N k) (p : RankKIdx N k × Bool) :
    coherenceProj (rankKSlitSystem N k) I v p = if I = p.1.1 then v p else 0 := by
  have hsum_apply : ∀ (s : Finset (Finset (Fin N))) (f : Finset (Fin N) → RankKSpace N k),
      (∑ d ∈ s, f d) p = ∑ d ∈ s, f d p := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]
  unfold coherenceProj
  rw [LinearMap.sum_apply, hsum_apply]
  simp only [LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul,
    rankKSlitSystem, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hKI : p.1.1 ⊆ I
  · have hrew : (∑ J ∈ I.powerset, (-1 : ℝ) ^ (I.card + J.card) *
        if p.1.1 ⊆ J then v p else 0) =
        (∑ J ∈ I.powerset.filter (fun J => p.1.1 ⊆ J),
          (-1 : ℝ) ^ (I.card + J.card)) * v p := by
      rw [Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun J _ => by split_ifs <;> simp
    rw [hrew]
    have hsign : (∑ J ∈ I.powerset.filter (fun J => p.1.1 ⊆ J),
        (-1 : ℝ) ^ (I.card + J.card)) =
        (-1 : ℝ) ^ (I.card + p.1.1.card) *
        (∑ J ∈ I.powerset.filter (fun J => p.1.1 ⊆ J), (-1 : ℝ) ^ (J.card + p.1.1.card)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun J _ => ?_
      have heven : I.card + p.1.1.card + (J.card + p.1.1.card) =
          (I.card + J.card) + 2 * p.1.1.card := by omega
      conv_rhs => rw [← pow_add, heven, pow_add, pow_mul]
      norm_num
    rw [hsign, sum_powerset_neg_one_pow_interval hKI]
    by_cases hEq : I = p.1.1
    · subst hEq
      have h2 : (-1 : ℝ) ^ (p.1.1.card + p.1.1.card) = 1 := by rw [← two_mul, pow_mul]; norm_num
      simp [h2]
    · have hne : p.1.1 ≠ I := Ne.symm hEq
      simp [hEq, hne]
  · have hne : I ≠ p.1.1 := fun h => hKI (h ▸ Finset.Subset.rfl)
    rw [ite_eq_right_iff.mpr fun h => (hne h).elim]
    refine Finset.sum_eq_zero fun J hJ => ?_
    have hnot : ¬ p.1.1 ⊆ J := fun h => hKI (h.trans (Finset.mem_powerset.mp hJ))
    simp [hnot]

/-- `rankKSlitSystem N k` satisfies `HasMaxInterferenceOrder` with order `k`. -/
theorem rankKSlitSystem_hasMaxInterferenceOrder (N k : ℕ) :
    HasMaxInterferenceOrder (rankKSlitSystem N k) k := by
  rw [hasMaxInterferenceOrder_iff]
  intro I hI
  ext v p
  rw [rankKSlitSystem_coherenceProj_apply]
  have hne : I ≠ p.1.1 := fun h => by have := p.1.2.2; rw [h] at hI; omega
  simp [hne]

/-- Coherence projectors of `rankKSlitSystem N k` are mutually orthogonal in the Euclidean inner
product. -/
theorem rankKSlitSystem_coherence_orthogonal (N k : ℕ) (I J : Finset (Fin N)) (hIJ : I ≠ J)
    (u v : RankKSpace N k) :
    inner ℝ (coherenceProj (rankKSlitSystem N k) I u)
      (coherenceProj (rankKSlitSystem N k) J v) = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [rankKSlitSystem_coherenceProj_apply, rankKSlitSystem_coherenceProj_apply]
  by_cases hI : I = p.1.1
  · have hJ : J ≠ p.1.1 := fun h => hIJ (hI.trans h.symm)
    simp [hI, hJ]
  · simp [hI]

/-- Concrete isometric phase oracle on `RankKSpace N k`: acts trivially on target bit `false`,
and multiplies `(K, true)` by `χ_K(f) = ∏_{i ∈ K} (-1)^{f(i)}`. -/
noncomputable def rankKPhaseOracle (N k : ℕ) : RankKOracle (rankKSlitSystem N k) where
  op f :=
    { toFun := fun v => WithLp.toLp 2 fun p =>
        if p.2 then chi ℝ p.1.1 f * v p else v p
      map_add' := fun u v => by
        ext p; simp only [PiLp.add_apply]; split_ifs <;> ring
      map_smul' := fun c u => by
        ext p; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }
  local_on_slits f g I hfg := by
    ext v p
    simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, rankKSlitSystem]
    by_cases hKI : p.1.1 ⊆ I
    · simp only [hKI, ↓reduceIte]
      split_ifs
      · congr 1
        simp only [chi_eq_prod_signVal]
        exact Finset.prod_congr rfl fun i hi => by rw [hfg i (hKI hi)]
      · rfl
    · simp [hKI]

/-- `rankKPhaseOracle N k` is an exact isometry (`‖O_f v‖ = ‖v‖`, hence contractive). -/
theorem rankKPhaseOracle_norm (N k : ℕ) (f : BitString N) (v : RankKSpace N k) :
    ‖(rankKPhaseOracle N k).op f v‖ = ‖v‖ := by
  have hsq : ‖(rankKPhaseOracle N k).op f v‖ ^ 2 = ‖v‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, rankKPhaseOracle, LinearMap.coe_mk, AddHom.coe_mk,
      Real.norm_eq_abs]
    refine Finset.sum_congr rfl fun p _ => ?_
    cases p.2
    · simp
    · simp [abs_mul, abs_chi]
  nlinarith [norm_nonneg ((rankKPhaseOracle N k).op f v), norm_nonneg v]

/-- Contractive shift operator on `RankKSpace N k` moving sector `I` to sector `J`. -/
private noncomputable def rankKShiftOp {N k : ℕ} (I J : RankKIdx N k) :
    RankKSpace N k →ₗ[ℝ] RankKSpace N k where
  toFun v := WithLp.toLp 2 fun p => if p.1 = J then v (I, p.2) else 0
  map_add' u v := by ext p; simp only [PiLp.add_apply]; split_ifs <;> ring
  map_smul' c u := by
    ext p; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

private theorem rankKShiftOp_norm_le {N k : ℕ} (I J : RankKIdx N k) (v : RankKSpace N k) :
    ‖rankKShiftOp I J v‖ ≤ ‖v‖ := by
  have hsq : ‖rankKShiftOp I J v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, rankKShiftOp, LinearMap.coe_mk, AddHom.coe_mk,
      Real.norm_eq_abs, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single J]
    · simp only [↓reduceIte]
      exact Finset.single_le_sum (f := fun K : RankKIdx N k => ∑ b : Bool, |v (K, b)| ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ I)
    · intro K _ hKJ; simp [hKJ]
    · intro h; exact (h (Finset.mem_univ J)).elim
  nlinarith [norm_nonneg (rankKShiftOp I J v), norm_nonneg v]

private theorem rankKPhaseOracle_apply {N k : ℕ} (f : BitString N) (v : RankKSpace N k)
    (p : RankKIdx N k × Bool) :
    (rankKPhaseOracle N k).op f v p = if p.2 then chi ℝ p.1.1 f * v p else v p := rfl

private theorem rankKShiftOp_apply {N k : ℕ} (I J : RankKIdx N k) (v : RankKSpace N k)
    (p : RankKIdx N k × Bool) :
    rankKShiftOp I J v p = if p.1 = J then v (I, p.2) else 0 := rfl

/-- Linear acceptance effect on `RankKSpace N k` reading out `(v(I, false) - v(I, true)) / √2`. -/
private noncomputable def rankKAcceptEff {N k : ℕ} (lastIdx : RankKIdx N k) :
    RankKSpace N k →ₗ[ℝ] ℝ where
  toFun v := (v (lastIdx, false) - v (lastIdx, true)) * (Real.sqrt 2)⁻¹
  map_add' u v := by simp only [PiLp.add_apply]; ring
  map_smul' r u := by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private theorem rankKAcceptEff_lipschitz {N k : ℕ} (lastIdx : RankKIdx N k)
    (u v : RankKSpace N k) :
    |rankKAcceptEff lastIdx u - rankKAcceptEff lastIdx v| ≤ ‖u - v‖ := by
  set w := u - v
  set c : ℝ := (Real.sqrt 2)⁻¹
  have hc2 : c ^ 2 = 1 / 2 := by
    simp only [c, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  have hdiff : rankKAcceptEff lastIdx u - rankKAcceptEff lastIdx v =
      (w (lastIdx, false) - w (lastIdx, true)) * c := by
    simp only [rankKAcceptEff, LinearMap.coe_mk, AddHom.coe_mk, w, PiLp.sub_apply, c]; ring
  rw [hdiff]
  have h1 : ((w (lastIdx, false) - w (lastIdx, true)) * c) ^ 2 ≤
      (w (lastIdx, false)) ^ 2 + (w (lastIdx, true)) ^ 2 := by
    rw [mul_pow, hc2]
    nlinarith [sq_nonneg (w (lastIdx, false) + w (lastIdx, true))]
  have h2 : (w (lastIdx, false)) ^ 2 + (w (lastIdx, true)) ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hle := Finset.single_le_sum (f := fun K : RankKIdx N k =>
        ∑ b : Bool, ‖w (K, b)‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ lastIdx)
    rw [Fintype.sum_bool] at hle
    simp only [Real.norm_eq_abs, sq_abs] at hle ⊢
    linarith
  have habs : |(w (lastIdx, false) - w (lastIdx, true)) * c| ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [sq_abs]
    exact h1.trans h2
  nlinarith [abs_nonneg ((w (lastIdx, false) - w (lastIdx, true)) * c), norm_nonneg w]

private theorem rankK_parity_upper_bound_aux (N k T : ℕ) (hN : 1 ≤ N) (hk : 1 ≤ k)
    (hT : T = ⌈(N : ℝ) / (k : ℝ)⌉₊) :
    ∃ A : OracleQueryAlgorithm (rankKPhaseOracle N k) T,
      ‖A.init‖ = 1 ∧
      (∀ t v, ‖A.step t v‖ ≤ ‖v‖) ∧
      (∀ u v, |A.acceptEff u - A.acceptEff v| ≤ ‖u - v‖) ∧
      (∀ x : BitString N, A.acceptProb x = bitVal ℝ (parity N x)) := by
  classical
  have hTpos : 1 ≤ T := by
    rw [hT]
    have hpos : (0 : ℝ) < (N : ℝ) / (k : ℝ) := div_pos (Nat.cast_pos.mpr hN) (Nat.cast_pos.mpr hk)
    exact Nat.ceil_pos.mpr hpos
  have hNT : N ≤ k * T := by
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hle : (N : ℝ) / (k : ℝ) ≤ (T : ℝ) := by rw [hT]; exact Nat.le_ceil _
    rw [div_le_iff₀ hkpos] at hle
    exact_mod_cast (by linarith : (N : ℝ) ≤ (k : ℝ) * (T : ℝ))
  let B : Fin T → Finset (Fin N) := fun t =>
    Finset.univ.filter fun i : Fin N => t.val * k ≤ i.val ∧ i.val < (t.val + 1) * k
  have hB_card_le : ∀ t : Fin T, (B t).card ≤ k := fun t => by
    have hsub : (B t).image Fin.val ⊆ Finset.Ico (t.val * k) ((t.val + 1) * k) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_Ico.mpr hi
    calc (B t).card = ((B t).image Fin.val).card :=
          (Finset.card_image_of_injective _ Fin.val_injective).symm
      _ ≤ (Finset.Ico (t.val * k) ((t.val + 1) * k)).card := Finset.card_le_card hsub
      _ = (t.val + 1) * k - t.val * k := Nat.card_Ico _ _
      _ = k := by rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]
  have hB_nonempty : ∀ t : Fin T, (B t).Nonempty := fun t => by
    have htlt : t.val * k < N := by
      by_contra hge
      push Not at hge
      have hceil : ⌈(N : ℝ) / (k : ℝ)⌉₊ ≤ t.val := by
        rw [Nat.ceil_le]
        have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
        rw [div_le_iff₀ hkpos]
        exact_mod_cast hge
      have hTle : T ≤ t.val := hT ▸ hceil
      exact absurd hTle (not_le_of_gt t.isLt)
    refine ⟨⟨t.val * k, htlt⟩, ?_⟩
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨le_rfl, by nlinarith⟩
  let idxB : Fin T → RankKIdx N k := fun t =>
    ⟨B t, Finset.one_le_card.mpr (hB_nonempty t), hB_card_le t⟩
  have hB_disj : Pairwise fun t₁ t₂ : Fin T => Disjoint (B t₁) (B t₂) := by
    intro t₁ t₂ hne
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    have h1 : t₁.val < t₂.val ∨ t₂.val < t₁.val := lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
    rcases h1 with hlt | hgt
    · have : (t₁.val + 1) * k ≤ t₂.val * k := Nat.mul_le_mul_right k hlt
      omega
    · have : (t₂.val + 1) * k ≤ t₁.val * k := Nat.mul_le_mul_right k hgt
      omega
  have hB_cover : Finset.univ.biUnion B = (Finset.univ : Finset (Fin N)) := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, B, Finset.mem_filter]
    have hq : i.val / k < T := by
      have hlt : i.val < k * T := lt_of_lt_of_le i.isLt hNT
      exact Nat.div_lt_of_lt_mul hlt
    refine ⟨⟨i.val / k, hq⟩, Nat.div_mul_le_self i.val k, ?_⟩
    have := Nat.lt_mul_div_succ i.val (by omega : 0 < k)
    linarith
  let c : ℝ := (Real.sqrt 2)⁻¹
  have hc2 : c ^ 2 = 1 / 2 := by
    simp only [c, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  let initVec : RankKSpace N k := WithLp.toLp 2 fun p => if p.1 = idxB ⟨0, by omega⟩ then c else 0
  let lastIdx : RankKIdx N k := idxB ⟨T - 1, by omega⟩
  let A : OracleQueryAlgorithm (rankKPhaseOracle N k) T :=
    { init := initVec
      step := fun t =>
        if hlt : t.val + 1 < T then rankKShiftOp (idxB t) (idxB ⟨t.val + 1, hlt⟩)
        else LinearMap.id
      acceptEff := rankKAcceptEff lastIdx }
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · have hsq : ‖A.init‖ ^ 2 = 1 := by
      simp only [A, initVec, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (idxB ⟨0, by omega⟩)]
      · simp [sq_abs, hc2]
      · intro K _ hne; simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    nlinarith [norm_nonneg A.init]
  · intro t v
    dsimp only [A]
    split_ifs
    · exact rankKShiftOp_norm_le _ _ v
    · simp
  · exact rankKAcceptEff_lipschitz lastIdx
  · intro x
    let prodUpTo : ℕ → ℝ := fun t =>
      ∏ r ∈ Finset.univ.filter (fun r : Fin T => r.val < t), chi ℝ (B r) x
    have hprod_step : ∀ (t : ℕ) (ht : t < T),
        prodUpTo (t + 1) = chi ℝ (B ⟨t, ht⟩) x * prodUpTo t := fun t ht => by
      dsimp only [prodUpTo]
      have hins : Finset.univ.filter (fun r : Fin T => r.val < t + 1) =
          insert ⟨t, ht⟩ (Finset.univ.filter (fun r : Fin T => r.val < t)) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      rw [hins, Finset.prod_insert]
      simp
    have hstate : ∀ (t : ℕ) (ht : t ≤ T) (p : RankKIdx N k × Bool),
        A.stateAt x t ht p =
          if p.1 = (if hlt : t < T then idxB ⟨t, hlt⟩ else lastIdx) then
            if p.2 then prodUpTo t * c else c
          else 0 := by
      intro t
      induction t with
      | zero =>
        intro _ p
        have h0lt : 0 < T := by omega
        dsimp only [OracleQueryAlgorithm.stateAt, A, initVec]
        simp only [h0lt, ↓reduceDIte]
        by_cases hp : p.1 = idxB ⟨0, by omega⟩
        · have hp0 : prodUpTo 0 = 1 := by simp [prodUpTo, Finset.filter_false]
          cases p.2 <;> simp [hp, hp0]
        · simp [hp]
      | succ t ih =>
        intro ht p
        have hlt_t : t < T := ht
        have hstep_eq : A.step ⟨t, ht⟩ =
            if hlt : t + 1 < T then rankKShiftOp (idxB ⟨t, ht⟩) (idxB ⟨t + 1, hlt⟩)
            else LinearMap.id := rfl
        rw [OracleQueryAlgorithm.stateAt, hstep_eq]
        by_cases hlt1 : t + 1 < T
        · simp only [hlt1, ↓reduceDIte]
          rw [rankKShiftOp_apply, rankKPhaseOracle_apply]
          by_cases hp : p.1 = idxB ⟨t + 1, hlt1⟩
          · rw [ite_eq_left_iff.mpr fun h => (h hp).elim,
              ite_eq_left_iff.mpr fun h => (h hp).elim]
            have hih := ih (Nat.le_of_lt ht) (idxB ⟨t, hlt_t⟩, p.2)
            simp only [hlt_t, ↓reduceDIte, ↓reduceIte] at hih
            rw [hih, hprod_step t hlt_t]
            cases p.2
            · simp
            · change chi ℝ (B ⟨t, hlt_t⟩) x * (prodUpTo t * c) =
                chi ℝ (B ⟨t, hlt_t⟩) x * prodUpTo t * c
              ring
          · rw [ite_eq_right_iff.mpr fun h => (hp h).elim,
              ite_eq_right_iff.mpr fun h => (hp h).elim]
        · simp only [hlt1, ↓reduceDIte]
          rw [LinearMap.id_apply, rankKPhaseOracle_apply]
          have hih := ih (Nat.le_of_lt ht) p
          simp only [hlt_t, ↓reduceDIte] at hih
          have heq_idx : idxB ⟨t, hlt_t⟩ = lastIdx :=
            congrArg idxB (Fin.ext (show t = T - 1 by omega))
          rw [heq_idx] at hih
          by_cases hp : p.1 = lastIdx
          · rw [ite_eq_left_iff.mpr fun h => (h hp).elim] at hih ⊢
            rw [hih, hprod_step t hlt_t]
            cases p.2
            · simp
            · have hp1 : p.1.1 = B ⟨t, hlt_t⟩ := by rw [hp, ← heq_idx]
              simp only [↓reduceIte, hp1]
              ring
          · rw [ite_eq_right_iff.mpr fun h => (hp h).elim] at hih ⊢
            rw [hih]
            cases p.2 <;> simp
    have hprod_chi : prodUpTo T = chi ℝ (Finset.univ : Finset (Fin N)) x := by
      dsimp only [prodUpTo]
      have hfilt_all : Finset.univ.filter (fun r : Fin T => r.val < T) = Finset.univ := by
        ext r; simp
      rw [hfilt_all, ← hB_cover]
      have hchi_biUnion : ∀ (s : Finset (Fin T)),
          chi ℝ (s.biUnion B) x = ∏ r ∈ s, chi ℝ (B r) x := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ihs =>
          rw [Finset.biUnion_insert, Finset.prod_insert ha, ← ihs]
          refine chi_union ?_ x
          rw [Finset.disjoint_biUnion_right]
          exact fun b hb => hB_disj fun h => ha (h ▸ hb)
      exact (hchi_biUnion Finset.univ).symm
    have hF := hstate T le_rfl (lastIdx, false)
    have hT' := hstate T le_rfl (lastIdx, true)
    simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true] at hF hT'
    change (A.stateAt x T le_rfl (lastIdx, false) - A.stateAt x T le_rfl (lastIdx, true)) * c = _
    rw [hF, hT', hprod_chi]
    have hchi : chi ℝ (Finset.univ : Finset (Fin N)) x = 1 - 2 * bitVal ℝ (parity N x) := by
      rw [chi_eq_signVal_parityOn Finset.univ x, signVal_eq_one_sub_two_mul_bitVal]
      rfl
    rw [hchi]
    have hstep : (c - (1 - 2 * bitVal ℝ (parity N x)) * c) * c =
        2 * bitVal ℝ (parity N x) * c ^ 2 := by ring
    rw [hstep, hc2]
    ring

/-- **Sharpness & non-vacuity witness for Section 3.2 New Theorem (`PARITY`, `main.tex:238-240`)**:
for every `N ≥ 1` and `k ≥ 1`, there exists an exact `T`-query algorithm in `RankKSpace N k`
with `T = ⌈(N : ℝ) / k⌉₊` (with `‖init‖ = 1`, contractive steps, and `1`-Lipschitz linear effect)
computing `parity N` with zero error. -/
theorem rankK_parity_upper_bound (N k : ℕ) (hN : 1 ≤ N) (hk : 1 ≤ k) :
    ∃ A : OracleQueryAlgorithm (rankKPhaseOracle N k) ⌈(N : ℝ) / (k : ℝ)⌉₊,
      ‖A.init‖ = 1 ∧
      (∀ t v, ‖A.step t v‖ ≤ ‖v‖) ∧
      (∀ u v, |A.acceptEff u - A.acceptEff v| ≤ ‖u - v‖) ∧
      (∀ x : BitString N, A.acceptProb x = bitVal ℝ (parity N x)) :=
  rankK_parity_upper_bound_aux N k ⌈(N : ℝ) / (k : ℝ)⌉₊ hN hk rfl

end Papers.arxiv_2108_11454
