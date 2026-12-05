module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Kuan, Zhengye Zhou,
   "Three-dimensional Gaussian fluctuations of spectra of overlapping stochastic Wishart
   matrices", arXiv:2112.13728 (v1), https://arxiv.org/abs/2112.13728. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_13728.PairwiseCovariance
public import TauCeti.Combinatorics.Enumerative.PerfectMatching

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Wick Pairing Partitions and Higher-Order Cluster Vanishing

This module establishes the bijection between all-pair edge-sharing partitions and perfect matchings
on `Fin N`, evaluates symmetric pair-product sums over index tuples, and proves the uniform
`O(L^{2τ - 1})` vanishing of walk-family tuples whose edge-sharing partition contains no singleton
and at least one merged cluster of cardinality `≥ 3`.

## Main declarations

- `Papers.arxiv_2112_13728.matchingPairs`: unordered pair partition associated with a perfect
  matching on `Fin N`.
- `Papers.arxiv_2112_13728.matchingPairMin`: canonical minimum element of a pair in
  `matchingPairs D`.
- `Papers.arxiv_2112_13728.sum_idx_prod_matchingPairs_eq`: evaluation of symmetric pair-product
  sums over `idx : Fin (2 * m) → Fin k`.
- `Papers.arxiv_2112_13728.tendsto_mergedCluster_sum_zero`: vanishing of walk-family tuples with
  no singletons and at least one component of cardinality `≥ 3`.

## Source correspondence

- `Wishart.tex` (`arXiv:2112.13728v1`): Section 2 (higher-order
  Wick pairing reduction and vanishing of clusters of size `≥ 3`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_13728

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology Nat

/-! ### Partitions into Pairs and Perfect Matchings -/

section MatchingPartitions

/-- Set of unordered pairs `{{a, D.val a}}` determined by a perfect matching `D` on `Fin N`. -/
noncomputable def matchingPairs {N : ℕ} (D : TauCeti.PerfectMatching (Fin N)) :
    Finset (Finset (Fin N)) := by
  classical
  exact Finset.univ.image fun a : Fin N ↦ ({a, D.val a} : Finset (Fin N))

theorem mem_matchingPairs_iff {N : ℕ} (D : TauCeti.PerfectMatching (Fin N))
    {C : Finset (Fin N)} :
    C ∈ matchingPairs D ↔ ∃ a : Fin N, ({a, D.val a} : Finset (Fin N)) = C := by
  classical
  simp [matchingPairs]

theorem card_eq_two_of_mem_matchingPairs {N : ℕ} (D : TauCeti.PerfectMatching (Fin N))
    {C : Finset (Fin N)} (hC : C ∈ matchingPairs D) : C.card = 2 := by
  rcases (mem_matchingPairs_iff D).mp hC with ⟨a, rfl⟩
  exact Finset.card_pair (D.apply_ne a).symm

/-- Canonical minimum element of a pair `C : matchingPairs D`. -/
def matchingPairMin {N : ℕ} {D : TauCeti.PerfectMatching (Fin N)} (C : matchingPairs D) : Fin N :=
  C.1.min' (Finset.card_pos.mp (by rw [card_eq_two_of_mem_matchingPairs D C.2]; omega))

theorem matchingPairMin_mem {N : ℕ} {D : TauCeti.PerfectMatching (Fin N)} (C : matchingPairs D) :
    matchingPairMin C ∈ C.1 :=
  Finset.min'_mem C.1 _

theorem matchingPair_eq_insert {N : ℕ} (D : TauCeti.PerfectMatching (Fin N))
    (C : matchingPairs D) :
    C.1 = {matchingPairMin C, D.val (matchingPairMin C)} := by
  have haC : matchingPairMin C ∈ C.1 := matchingPairMin_mem C
  rcases (mem_matchingPairs_iff D).mp C.2 with ⟨x, hx⟩
  have hax : matchingPairMin C = x ∨ matchingPairMin C = D.val x := by
    simpa [← hx] using haC
  rcases hax with h1 | h2
  · rw [h1, hx]
  · rw [h2, D.apply_apply, Finset.pair_comm, hx]

theorem matchingPairs_pairwiseDisjoint {N : ℕ} (D : TauCeti.PerfectMatching (Fin N)) :
    (matchingPairs D : Set (Finset (Fin N))).PairwiseDisjoint id := by
  intro C₁ hC₁ C₂ hC₂ hne
  rcases (mem_matchingPairs_iff D).mp hC₁ with ⟨a₁, rfl⟩
  rcases (mem_matchingPairs_iff D).mp hC₂ with ⟨a₂, rfl⟩
  rw [Function.onFun, id_eq, id_eq, Finset.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
  rcases hx₁ with rfl | rfl <;> rcases hx₂ with rfl | h2
  · rfl
  · rw [h2, D.apply_apply, Finset.pair_comm]
  · rw [D.apply_apply, Finset.pair_comm]
  · have ha : a₁ = a₂ := D.val.injective h2
    rw [ha]

theorem matchingPairs_biUnion_eq_univ {N : ℕ} (D : TauCeti.PerfectMatching (Fin N)) :
    (matchingPairs D).biUnion id = Finset.univ := by
  ext a
  simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
  exact ⟨{a, D.val a}, (mem_matchingPairs_iff D).mpr ⟨a, rfl⟩, Finset.mem_insert_self _ _⟩

theorem matchingPairs_injective {N : ℕ} :
    Function.Injective (matchingPairs (N := N)) := by
  intro D₁ D₂ hEq
  refine Subtype.ext (Equiv.ext fun a ↦ ?_)
  have hmem : ({a, D₁.val a} : Finset (Fin N)) ∈ matchingPairs D₂ := by
    rw [← hEq]; exact (mem_matchingPairs_iff D₁).mpr ⟨a, rfl⟩
  rcases (mem_matchingPairs_iff D₂).mp hmem with ⟨b, hb⟩
  have ha_mem : a ∈ ({b, D₂.val b} : Finset (Fin N)) := by
    rw [hb]; exact Finset.mem_insert_self _ _
  have hDa_mem : D₁.val a ∈ ({b, D₂.val b} : Finset (Fin N)) := by
    rw [hb]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hDa_mem
  rcases ha_mem with rfl | rfl
  · rcases hDa_mem with h1 | h2
    · exact absurd h1 (D₁.apply_ne a)
    · exact h2
  · rw [D₂.apply_apply]
    rcases hDa_mem with h1 | h2
    · exact h1
    · exact absurd h2 (D₁.apply_ne (D₂.val b))

theorem exists_perfectMatching_of_all_card_two {N : ℕ} {Pset : Finset (Finset (Fin N))}
    (hdisj : (Pset : Set (Finset (Fin N))).PairwiseDisjoint id)
    (hcover : Pset.biUnion id = Finset.univ)
    (hcard2 : ∀ C ∈ Pset, C.card = 2) :
    ∃ D : TauCeti.PerfectMatching (Fin N), matchingPairs D = Pset := by
  classical
  have huniq_C (a : Fin N) : ∃! C, C ∈ Pset ∧ a ∈ C := by
    have ha : a ∈ Pset.biUnion id := hcover ▸ Finset.mem_univ a
    rcases Finset.mem_biUnion.mp ha with ⟨C, hCP, haC⟩
    refine ⟨C, ⟨hCP, haC⟩, fun C' ⟨hC'P, haC'⟩ ↦ ?_⟩
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj hC'P hCP hne) haC' haC
  have hpartner (a : Fin N) : ∃! b : Fin N, b ≠ a ∧ ∃ C ∈ Pset, C = {a, b} := by
    rcases huniq_C a with ⟨C, ⟨hCP, haC⟩, hCuniq⟩
    rcases Finset.card_eq_two.mp (hcard2 C hCP) with ⟨x, y, hxy, rfl⟩
    have hmem : a = x ∨ a = y := by simpa using haC
    rcases hmem with rfl | rfl
    · refine ⟨y, ⟨hxy.symm, {a, y}, hCP, rfl⟩, fun b ⟨hba, C', hC'P, hC'eq⟩ ↦ ?_⟩
      have hCeq : C' = {a, y} := hCuniq C' ⟨hC'P, by rw [hC'eq]; exact Finset.mem_insert_self _ _⟩
      have hb : b ∈ ({a, y} : Finset (Fin N)) := by
        rw [← hCeq, hC'eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      exact hb.resolve_left hba
    · refine ⟨x, ⟨hxy, {x, a}, hCP, Finset.pair_comm x a⟩, fun b ⟨hba, C', hC'P, hC'eq⟩ ↦ ?_⟩
      have hCeq : C' = {x, a} := hCuniq C' ⟨hC'P, by rw [hC'eq]; exact Finset.mem_insert_self _ _⟩
      have hb : b ∈ ({x, a} : Finset (Fin N)) := by
        rw [← hCeq, hC'eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      exact hb.resolve_right hba
  let f : Fin N → Fin N := fun a ↦ Classical.choose (hpartner a)
  have hf_spec (a : Fin N) : f a ≠ a ∧ ∃ C ∈ Pset, C = {a, f a} :=
    (Classical.choose_spec (hpartner a)).1
  have hf_inv : Function.Involutive f := fun a ↦ by
    rcases (hf_spec a).2 with ⟨C, hCP, hCeq⟩
    have ha_sat : a ≠ f a ∧ ∃ C' ∈ Pset, C' = {f a, a} :=
      ⟨(hf_spec a).1.symm, C, hCP, hCeq.trans (Finset.pair_comm _ _)⟩
    exact ((Classical.choose_spec (hpartner (f a))).2 a ha_sat).symm
  let D : TauCeti.PerfectMatching (Fin N) :=
    TauCeti.PerfectMatching.ofInvolutive hf_inv fun a ↦ (hf_spec a).1
  refine ⟨D, ?_⟩
  ext C
  rw [mem_matchingPairs_iff]
  constructor
  · rintro ⟨a, rfl⟩
    rcases (hf_spec a).2 with ⟨C', hC'P, hC'eq⟩
    have hDa : D.val a = f a := TauCeti.PerfectMatching.ofInvolutive_apply hf_inv _ a
    rw [hDa, ← hC'eq]
    exact hC'P
  · intro hCP
    rcases Finset.card_eq_two.mp (hcard2 C hCP) with ⟨a, b, hab, rfl⟩
    have hb_sat : b ≠ a ∧ ∃ C' ∈ Pset, C' = {a, b} := ⟨hab.symm, {a, b}, hCP, rfl⟩
    have hfa : f a = b := ((Classical.choose_spec (hpartner a)).2 b hb_sat).symm
    refine ⟨a, ?_⟩
    rw [TauCeti.PerfectMatching.ofInvolutive_apply, hfa]

/-- Evaluating a pair product over `matchingPairs D` and summing over `idx : Fin (2 * m) → Fin k`
yields `(∑ i j, t i * t j * S i j) ^ m`. -/
theorem sum_idx_prod_matchingPairs_eq {k m : ℕ} (t : Fin k → ℝ) (S : Fin k → Fin k → ℝ)
    (D : TauCeti.PerfectMatching (Fin (2 * m))) :
    (∑ idx : Fin (2 * m) → Fin k,
      (∏ s : Fin (2 * m), t (idx s)) *
      ∏ C : matchingPairs D,
        S (idx (matchingPairMin C)) (idx (D.val (matchingPairMin C)))) =
      (∑ i : Fin k, ∑ j : Fin k, t i * t j * S i j) ^ m := by
  classical
  have hcard_mp : (matchingPairs D).card = m := by
    have hsum : ∑ C ∈ matchingPairs D, C.card = 2 * m := by
      have h1 := Finset.card_biUnion (s := matchingPairs D) (t := id)
        (matchingPairs_pairwiseDisjoint D)
      rw [matchingPairs_biUnion_eq_univ D, Finset.card_univ, Fintype.card_fin] at h1
      exact h1.symm
    have h2 : ∑ C ∈ matchingPairs D, C.card = (matchingPairs D).card * 2 := by
      rw [Finset.sum_congr rfl fun C hC ↦ card_eq_two_of_mem_matchingPairs D hC,
        Finset.sum_const, smul_eq_mul]
    omega
  have hC_eq (C : matchingPairs D) : C.1 = {matchingPairMin C, D.val (matchingPairMin C)} :=
    matchingPair_eq_insert D C
  have hprod_t (idx : Fin (2 * m) → Fin k) :
      (∏ s : Fin (2 * m), t (idx s)) =
        ∏ C : matchingPairs D,
          (t (idx (matchingPairMin C)) * t (idx (D.val (matchingPairMin C)))) := by
    rw [← matchingPairs_biUnion_eq_univ D, Finset.prod_biUnion (matchingPairs_pairwiseDisjoint D),
      ← Finset.prod_coe_sort]
    refine Finset.prod_congr rfl fun C _ ↦ ?_
    conv_lhs => rw [id_eq, hC_eq C]
    rw [Finset.prod_pair (D.apply_ne (matchingPairMin C)).symm]
  let pairOf (s : Fin (2 * m)) : matchingPairs D :=
    ⟨{s, D.val s}, (mem_matchingPairs_iff D).mpr ⟨s, rfl⟩⟩
  let toPair : (Fin (2 * m) → Fin k) ≃ (matchingPairs D → Fin k × Fin k) :=
    { toFun := fun idx C ↦ (idx (matchingPairMin C), idx (D.val (matchingPairMin C)))
      invFun := fun f s ↦
        if s = matchingPairMin (pairOf s) then (f (pairOf s)).1 else (f (pairOf s)).2
      left_inv := fun idx ↦ by
        ext s
        dsimp only
        by_cases hs : s = matchingPairMin (pairOf s)
        · rw [ite_eq_left hs]
          exact congrArg Fin.val (congrArg idx hs.symm)
        · rw [ite_eq_right hs]
          have hs_mem : s ∈ (pairOf s).1 := Finset.mem_insert_self _ _
          rw [hC_eq (pairOf s), Finset.mem_insert, Finset.mem_singleton] at hs_mem
          exact congrArg Fin.val (congrArg idx (hs_mem.resolve_left hs).symm)
      right_inv := fun f ↦ by
        ext C
        · have hsub : pairOf (matchingPairMin C) = C := Subtype.ext (hC_eq C).symm
          dsimp only
          rw [hsub, ite_eq_left rfl]
        · have hC2 :
              ({D.val (matchingPairMin C), D.val (D.val (matchingPairMin C))} :
                Finset (Fin (2 * m))) = C.1 := by
            rw [D.apply_apply, Finset.pair_comm, ← hC_eq C]
          have hsub : pairOf (D.val (matchingPairMin C)) = C := Subtype.ext hC2
          have hne : D.val (matchingPairMin C) ≠ matchingPairMin C :=
            D.apply_ne (matchingPairMin C)
          dsimp only
          rw [hsub, ite_eq_right hne] }
  have hsum_eq :
      (∑ idx : Fin (2 * m) → Fin k,
        (∏ s : Fin (2 * m), t (idx s)) *
        ∏ C : matchingPairs D, S (idx (matchingPairMin C)) (idx (D.val (matchingPairMin C)))) =
      ∑ f : matchingPairs D → Fin k × Fin k,
        ∏ C : matchingPairs D, (t (f C).1 * t (f C).2 * S (f C).1 (f C).2) := by
    refine Fintype.sum_equiv toPair _ _ fun idx ↦ ?_
    rw [hprod_t idx, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun C _ ↦ rfl
  have hprod_sum :
      (∑ f : matchingPairs D → Fin k × Fin k,
        ∏ C : matchingPairs D, (t (f C).1 * t (f C).2 * S (f C).1 (f C).2)) =
      ∏ _C : matchingPairs D, ∑ p : Fin k × Fin k, (t p.1 * t p.2 * S p.1 p.2) :=
    (Fintype.prod_sum fun (_ : matchingPairs D) (p : Fin k × Fin k) ↦
      t p.1 * t p.2 * S p.1 p.2).symm
  rw [hsum_eq, hprod_sum, Finset.prod_const, Finset.card_univ, Fintype.card_coe, hcard_mp]
  congr 1
  exact Fintype.sum_prod_type _

end MatchingPartitions

/-! ### Higher-Order Merged-Cluster Vanishing -/

section ClusterVanishing

theorem walksOn_mono_clt {R₁ R₂ C₁ C₂ : Finset ℕ} (hR : R₁ ⊆ R₂) (hC : C₁ ⊆ C₂) (p : ℕ) :
    walksOn R₁ C₁ p ⊆ walksOn R₂ C₂ p := by
  intro w hw
  rw [mem_walksOn] at hw ⊢
  exact ⟨hw.1.trans hR, hw.2.trans hC⟩

/-- **Uniform vanishing of walk-family tuples with at least one component of size `≥ 3`**: for
every fixed tuple of matrix indices `idx : Fin N → Fin k` and positive exponents `q : Fin N → ℕ`,
the sum of `(L⁻¹)^Q * |𝔼[∏_{s : Fin N} Z_{w_s}]|` over all walk families `w` whose edge-sharing
partition contains no singleton and at least one component of cardinality `≥ 3` (which includes
all edge-connected-non-singleton partitions when `N` is odd) vanishes at rate `O(L^{2τ - 1})`. -/
theorem tendsto_mergedCluster_sum_zero {k N : ℕ}
    {Ω 𝔽 : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] [BorelSpace 𝔽]
    {m n : Fin k → ℕ → ℕ} {Z : Fin k → ℕ → ℕ → Ω → 𝔽} {ε M : ℝ}
    (hZ_ind : IsJointDysonEntryArray Z P)
    (hZ_mom : ∀ i, HasDysonEntryMoments (Z i) P ε M)
    {μ ν : Fin k → ℝ}
    (hm : ∀ i, Tendsto (fun L : ℕ ↦ (m i L : ℝ) / L) atTop (𝓝 (μ i)))
    (hn : ∀ i, Tendsto (fun L : ℕ ↦ (n i L : ℝ) / L) atTop (𝓝 (ν i)))
    (rIdx : ∀ i : Fin k, ∀ L : ℕ, Fin (m i L) ↪ ℕ)
    (cIdx : ∀ i : Fin k, ∀ L : ℕ, Fin (n i L) ↪ ℕ)
    (idx : Fin N → Fin k) {q : Fin N → ℕ} (hq : ∀ s, 0 < q s) :
    Tendsto (fun L : ℕ ↦
      (L : ℝ)⁻¹ ^ (∑ s : Fin N, q s) *
        ∑ w ∈ (Fintype.piFinset fun s : Fin N ↦
            walksOn (rowPool (rIdx (idx s) L)) (colPool (cIdx (idx s) L)) (q s)).filter
          (fun w ↦ (∀ C ∈ componentSet w, 2 ≤ C.card) ∧
            ∃ C ∈ componentSet w, 3 ≤ C.card),
          |∫ ω, (∏ s : Fin N,
              centeredWalkMonomial P
                (recenteredTruncArray (Z (idx s)) P (L : ℝ) (truncTau ε)) (w s) ω) ∂P|)
      atTop (𝓝 0) := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · refine tendsto_const_nhds.congr fun L ↦ ?_
    have hemp : ((Fintype.piFinset fun s : Fin 0 ↦
        walksOn (rowPool (rIdx (idx s) L)) (colPool (cIdx (idx s) L)) (q s)).filter
      (fun w ↦ (∀ C ∈ componentSet w, 2 ≤ C.card) ∧ ∃ C ∈ componentSet w, 3 ≤ C.card)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro w _ ⟨_, C, _, hC3⟩
      have hle : C.card ≤ 0 := by simpa using Finset.card_le_univ C
      omega
    rw [hemp, Finset.sum_empty, mul_zero]
  have hε : 0 < ε := (hZ_mom (idx ⟨0, hN_pos⟩)).1
  let τ := truncTau ε
  have hτ_pos : 0 < τ := truncTau_pos hε
  have hτ_half : τ < 1 / 2 := truncTau_lt_half hε
  have hBR : ∀ s : Fin N, ∃ B : ℝ, ∀ᶠ L : ℕ in atTop, (m (idx s) L : ℝ) ≤ B * (L : ℝ) :=
    fun s ↦ exists_nat_le_mul_of_tendsto_div (hm (idx s))
  have hBC : ∀ s : Fin N, ∃ B : ℝ, ∀ᶠ L : ℕ in atTop, (n (idx s) L : ℝ) ≤ B * (L : ℝ) :=
    fun s ↦ exists_nat_le_mul_of_tendsto_div (hn (idx s))
  choose BR hBR using hBR
  choose BC hBC using hBC
  let Bpool : ℝ := (∑ s : Fin N, (max (BR s) 0 + max (BC s) 0)) + 1
  have hBpool_nn : 0 ≤ Bpool := by
    dsimp [Bpool]
    have : 0 ≤ ∑ s : Fin N, (max (BR s) 0 + max (BC s) 0) :=
      Finset.sum_nonneg fun s _ ↦ add_nonneg (le_max_right _ _) (le_max_right _ _)
    linarith
  -- Uniform component constant `Kmax ≥ max_{C} K_C` over all `C ⊆ Fin N` with `2 ≤ C.card`
  have hKC_ex (C : Finset (Fin N)) (hC : 2 ≤ C.card) :
      ∃ K : ℝ, 0 ≤ K ∧
        ∀ (w : ∀ s : Fin N, BipartiteClosedWalk ℕ ℕ (q s)),
          IsEdgeConnectedFamily w C →
          ∀ {L : ℕ}, 1 ≤ L →
            let D_C : ℤ := (∑ s ∈ C, (q s : ℤ)) - ((unionVertexFinset w C).card : ℤ)
            (L : ℝ)⁻¹ ^ (∑ s ∈ C, q s) *
              |∫ ω, (∏ s ∈ C, centeredWalkMonomial P
                (recenteredTruncArray (Z (idx s)) P (L : ℝ) τ) (w s) ω) ∂P| ≤
              K * (L : ℝ) ^ ((2 * τ - 1) * (D_C : ℝ) - ((unionVertexFinset w C).card : ℝ)) :=
    scaled_component_expectation_le hZ_ind hZ_mom idx hq hC
  let Kset : Finset (Finset (Fin N)) :=
    (Finset.univ : Finset (Fin N)).powerset.filter fun C ↦ 2 ≤ C.card
  let K_of : Finset (Fin N) → ℝ := fun C ↦
    if hC : 2 ≤ C.card then Classical.choose (hKC_ex C hC) else 1
  have hK_nn : ∀ C, 0 ≤ K_of C := fun C ↦ by
    dsimp [K_of]; split_ifs with hC
    · exact (Classical.choose_spec (hKC_ex C hC)).1
    · positivity
  let Kmax : ℝ := (∑ C ∈ Kset, K_of C) + 1
  have hKmax_ge1 : 1 ≤ Kmax := by
    dsimp [Kmax]
    have : 0 ≤ ∑ C ∈ Kset, K_of C := Finset.sum_nonneg fun C _ ↦ hK_nn C
    linarith
  have hK_le_Kmax (C : Finset (Fin N)) (hC : 2 ≤ C.card) : K_of C ≤ Kmax := by
    have hmem : C ∈ Kset :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hC⟩
    have hle : K_of C ≤ ∑ C' ∈ Kset, K_of C' :=
      Finset.single_le_sum (fun C' _ ↦ hK_nn C') hmem
    dsimp [Kmax]; linarith
  let Q : ℕ := ∑ s : Fin N, q s
  let Ktot : ℝ := Kmax ^ N
  have hKtot_nn : 0 ≤ Ktot := pow_nonneg (by linarith) N
  let Ctot : ℝ := (Q : ℝ) * Ktot * (Bpool + 1) ^ Q * ((Q : ℝ) + 1) ^ (2 * Q)
  have hexp_pos : 0 < 1 - 2 * τ := by linarith
  have hlim0 : Tendsto (fun L : ℕ ↦ Ctot * (L : ℝ) ^ (2 * τ - 1)) atTop (𝓝 0) := by
    have hrpow : Tendsto (fun L : ℕ ↦ (L : ℝ) ^ (-(1 - 2 * τ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hexp_pos).comp tendsto_natCast_atTop_atTop
    have heq_exp : -(1 - 2 * τ) = 2 * τ - 1 := by ring
    rw [heq_exp] at hrpow
    simpa only [mul_zero] using hrpow.const_mul Ctot
  refine squeeze_zero' (Eventually.of_forall fun L ↦ by positivity) ?_ hlim0
  have hBR_all : ∀ᶠ L : ℕ in atTop, ∀ s : Fin N, (m (idx s) L : ℝ) ≤ BR s * (L : ℝ) :=
    eventually_all.mpr hBR
  have hBC_all : ∀ᶠ L : ℕ in atTop, ∀ s : Fin N, (n (idx s) L : ℝ) ≤ BC s * (L : ℝ) :=
    eventually_all.mpr hBC
  filter_upwards [hBR_all, hBC_all, eventually_ge_atTop 1] with L hBR_L hBC_L hL
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
  let A : Fin k → ℕ → ℕ → Ω → 𝔽 := fun i ↦ recenteredTruncArray (Z i) P (L : ℝ) τ
  have hA_ind : IsJointDysonEntryArray A P :=
    IsJointDysonEntryArray.recenteredTruncArray hZ_ind (L : ℝ) τ
  have hA_bd : ∀ i a b ω, ‖A i a b ω‖ ≤ 2 * (L : ℝ) ^ τ :=
    fun i a b ω ↦ (hZ_mom i).norm_recenteredTruncArray_le hL1 hτ_pos.le a b ω
  have hA_zero : ∀ i a b, ∫ ω, A i a b ω ∂P = 0 :=
    fun i a b ↦ integral_recenteredTruncArray_eq_zero (P := P) (hZ_mom i).2.2.1 (L : ℝ) τ a b
  let Rpool : Finset ℕ := Finset.univ.biUnion fun s : Fin N ↦ rowPool (rIdx (idx s) L)
  let Cpool : Finset ℕ := Finset.univ.biUnion fun s : Fin N ↦ colPool (cIdx (idx s) L)
  have hpool_card : (Rpool.card + Cpool.card : ℝ) ≤ Bpool * (L : ℝ) := by
    have hRle : Rpool.card ≤ ∑ s : Fin N, m (idx s) L := by
      calc
        Rpool.card ≤ ∑ s : Fin N, (rowPool (rIdx (idx s) L)).card := Finset.card_biUnion_le
        _ = ∑ s : Fin N, m (idx s) L := Finset.sum_congr rfl fun s _ ↦ card_rowPool _
    have hCle : Cpool.card ≤ ∑ s : Fin N, n (idx s) L := by
      calc
        Cpool.card ≤ ∑ s : Fin N, (colPool (cIdx (idx s) L)).card := Finset.card_biUnion_le
        _ = ∑ s : Fin N, n (idx s) L := Finset.sum_congr rfl fun s _ ↦ card_colPool _
    have hR_r : (Rpool.card : ℝ) ≤ ∑ s : Fin N, (m (idx s) L : ℝ) := by exact_mod_cast hRle
    have hC_r : (Cpool.card : ℝ) ≤ ∑ s : Fin N, (n (idx s) L : ℝ) := by exact_mod_cast hCle
    have hsum_le : (∑ s : Fin N, (m (idx s) L : ℝ)) + (∑ s : Fin N, (n (idx s) L : ℝ)) ≤
        (∑ s : Fin N, (max (BR s) 0 + max (BC s) 0)) * (L : ℝ) := by
      rw [← Finset.sum_add_distrib, Finset.sum_mul]
      refine Finset.sum_le_sum fun s _ ↦ ?_
      have h1 : (m (idx s) L : ℝ) ≤ max (BR s) 0 * (L : ℝ) :=
        (hBR_L s).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hLpos.le)
      have h2 : (n (idx s) L : ℝ) ≤ max (BC s) 0 * (L : ℝ) :=
        (hBC_L s).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hLpos.le)
      linarith
    dsimp [Bpool]; linarith
  let S_mrg := (Fintype.piFinset fun s : Fin N ↦
      walksOn (rowPool (rIdx (idx s) L)) (colPool (cIdx (idx s) L)) (q s)).filter
    fun w ↦ (∀ C ∈ componentSet w, 2 ≤ C.card) ∧ ∃ C ∈ componentSet w, 3 ≤ C.card
  -- Pointwise bound on each `w ∈ S_mrg`
  have hterm_le (w : ∀ s : Fin N, BipartiteClosedWalk ℕ ℕ (q s)) (hw : w ∈ S_mrg) :
      (L : ℝ)⁻¹ ^ Q * |∫ ω, (∏ s : Fin N, centeredWalkMonomial P (A (idx s)) (w s) ω) ∂P| ≤
      ∑ V ∈ Finset.range Q,
        if (unionVertexFinset w Finset.univ).card = V then
          Ktot * (L : ℝ) ^ (2 * τ - 1 - (V : ℝ))
        else 0 := by
    by_cases huniq : ∃ e ∈ unionEdgeFinset w Finset.univ, totalEdgeMult w Finset.univ e = 1
    · rcases huniq with ⟨e₀, _, he₀⟩
      have hint0 := integral_prod_centeredWalkMonomial_eq_zero_of_unique_edge hA_ind
        (by positivity) hA_bd hA_zero idx w he₀
      rw [hint0, abs_zero, mul_zero]
      exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    · push Not at huniq
      have hmult2_all : ∀ e ∈ unionEdgeFinset w Finset.univ, 2 ≤ totalEdgeMult w Finset.univ e := by
        intro e he
        have hpos := (mem_unionEdgeFinset_iff_pos w Finset.univ e).mp he
        have hne1 := huniq e he
        omega
      -- Every edge inside `C ∈ componentSet w` has multiplicity `≥ 2` within `C`
      have hmult2_C (C : Finset (Fin N)) (hC : C ∈ componentSet w) :
          ∀ e ∈ unionEdgeFinset w C, 2 ≤ totalEdgeMult w C e := by
        intro e heC
        have he_univ : e ∈ unionEdgeFinset w Finset.univ := by
          rcases (mem_unionEdgeFinset w C e).mp heC with ⟨s, _, hes⟩
          exact (mem_unionEdgeFinset w Finset.univ e).mpr ⟨s, Finset.mem_univ s, hes⟩
        have heq : totalEdgeMult w C e = totalEdgeMult w Finset.univ e := by
          rw [totalEdgeMult_def, totalEdgeMult_def]
          refine Finset.sum_subset (Finset.subset_univ C) fun s _ hsC ↦ ?_
          by_contra hne
          have hes : e ∈ (w s).edgeFinset :=
            (BipartiteClosedWalk.mem_edgeFinset _ _).mpr (Nat.pos_of_ne_zero hne)
          rcases (mem_unionEdgeFinset w C e).mp heC with ⟨s', hs', hes'⟩
          have hcomp := isEdgeSharingComponent_of_mem_componentSet w hC
          exact hcomp.2.2.2 s' hs' s (Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hsC⟩)
            ((edgeSharingRel_iff w s' s).mpr ⟨e, hes', hes⟩)
        rw [heq]; exact hmult2_all e he_univ
      rcases (Finset.mem_filter.mp hw).2 with ⟨hge2, C₀, hC₀_mem, hC₀_3⟩
      have hV_C_le (C : Finset (Fin N)) (hC : C ∈ componentSet w) :
          (unionVertexFinset w C).card ≤ ∑ s ∈ C, q s := by
        have hconn := (isEdgeSharingComponent_of_mem_componentSet w hC).isEdgeConnectedFamily
        exact hconn.card_unionVertexFinset_le (hge2 C hC) (fun s _ ↦ hq s) (hmult2_C C hC)
      have hV_C₀_lt : (unionVertexFinset w C₀).card < ∑ s ∈ C₀, q s := by
        have hconn := (isEdgeSharingComponent_of_mem_componentSet w hC₀_mem).isEdgeConnectedFamily
        exact hconn.card_unionVertexFinset_lt hC₀_3 (fun s _ ↦ hq s) (hmult2_C C₀ hC₀_mem)
      let V : ℕ := (unionVertexFinset w Finset.univ).card
      have hV_le_sum : V ≤ ∑ C ∈ componentSet w, (unionVertexFinset w C).card := by
        have hsub : unionVertexFinset w Finset.univ ⊆
            (componentSet w).biUnion fun C ↦ unionVertexFinset w C := by
          intro v hv
          rcases (mem_unionVertexFinset w Finset.univ v).mp hv with ⟨s, _, hvs⟩
          have hs_mem : s ∈ (componentSet w).biUnion id := by
            rw [componentSet_biUnion_eq_univ w]; exact Finset.mem_univ s
          rcases Finset.mem_biUnion.mp hs_mem with ⟨C, hC, hsC⟩
          exact Finset.mem_biUnion.mpr ⟨C, hC, (mem_unionVertexFinset w C v).mpr ⟨s, hsC, hvs⟩⟩
        exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      have hQ_sum : ∑ C ∈ componentSet w, ∑ s ∈ C, q s = Q := by
        have hb := Finset.sum_biUnion (s := componentSet w) (t := id) (f := q)
          (componentSet_pairwiseDisjoint w)
        rw [componentSet_biUnion_eq_univ w] at hb
        exact hb.symm
      have hsumV_lt_Q : (∑ C ∈ componentSet w, (unionVertexFinset w C).card) < Q := by
        rw [← hQ_sum]
        exact Finset.sum_lt_sum (fun C hC ↦ hV_C_le C hC) ⟨C₀, hC₀_mem, hV_C₀_lt⟩
      have hV_lt_Q : V < Q := lt_of_le_of_lt hV_le_sum hsumV_lt_Q
      have hfact := integral_prod_centeredWalkMonomial_eq_prod_componentSet hA_ind idx w
      have hpow_split : (L : ℝ)⁻¹ ^ Q = ∏ C ∈ componentSet w, (L : ℝ)⁻¹ ^ (∑ s ∈ C, q s) := by
        rw [← hQ_sum, ← Finset.prod_pow_eq_pow_sum]
      have hcard_comp_le : (componentSet w).card ≤ N := by
        have hsub_u : ∀ C ∈ componentSet w, 1 ≤ C.card := fun C hC ↦ by
          have := hge2 C hC; omega
        calc
          (componentSet w).card = ∑ _C ∈ componentSet w, 1 := by simp
          _ ≤ ∑ C ∈ componentSet w, C.card := Finset.sum_le_sum hsub_u
          _ = ((componentSet w).biUnion id).card :=
            (Finset.card_biUnion (componentSet_pairwiseDisjoint w)).symm
          _ = N := by rw [componentSet_biUnion_eq_univ w, Finset.card_univ, Fintype.card_fin]
      have hprod_K : (∏ C ∈ componentSet w, K_of C) ≤ Ktot := by
        calc
          ∏ C ∈ componentSet w, K_of C ≤ ∏ _C ∈ componentSet w, Kmax :=
            Finset.prod_le_prod₀ (fun C _ ↦ hK_nn C) fun C hC ↦ hK_le_Kmax C (hge2 C hC)
          _ = Kmax ^ (componentSet w).card := Finset.prod_const _
          _ ≤ Kmax ^ N := pow_le_pow_right₀ hKmax_ge1 hcard_comp_le
      have hprod_bd :
          (L : ℝ)⁻¹ ^ Q * |∫ ω, (∏ s : Fin N, centeredWalkMonomial P (A (idx s)) (w s) ω) ∂P| ≤
          (∏ C ∈ componentSet w, K_of C) *
            (L : ℝ) ^ (∑ C ∈ componentSet w,
              ((2 * τ - 1) * (((∑ s ∈ C, (q s : ℤ)) -
                  ((unionVertexFinset w C).card : ℤ) : ℤ) : ℝ) -
                ((unionVertexFinset w C).card : ℝ))) := by
        rw [hfact, Finset.abs_prod, hpow_split, ← Finset.prod_mul_distrib,
          Real.rpow_sum_of_pos hLpos, ← Finset.prod_mul_distrib]
        refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun C hC ↦ ?_
        have hC2 : 2 ≤ C.card := hge2 C hC
        have hcomp := isEdgeSharingComponent_of_mem_componentSet w hC
        have hspec := (Classical.choose_spec (hKC_ex C hC2)).2 w hcomp.isEdgeConnectedFamily hL
        simpa [K_of, hC2, A] using hspec
      have hexp_le :
          (∑ C ∈ componentSet w,
            ((2 * τ - 1) * (((∑ s ∈ C, (q s : ℤ)) -
                ((unionVertexFinset w C).card : ℤ) : ℤ) : ℝ) -
              ((unionVertexFinset w C).card : ℝ))) ≤
          2 * τ - 1 - (V : ℝ) := by
        have hsum_D :
            (∑ C ∈ componentSet w,
              (((∑ s ∈ C, (q s : ℤ)) - ((unionVertexFinset w C).card : ℤ) : ℤ) : ℝ)) =
            (Q : ℝ) - ((∑ C ∈ componentSet w, (unionVertexFinset w C).card : ℕ) : ℝ) := by
          have h1 : ∀ C ∈ componentSet w,
              (((∑ s ∈ C, (q s : ℤ)) - ((unionVertexFinset w C).card : ℤ) : ℤ) : ℝ) =
              ((∑ s ∈ C, q s : ℕ) : ℝ) - ((unionVertexFinset w C).card : ℝ) := fun C _ ↦ by
            push_cast; rfl
          rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Nat.cast_sum, hQ_sum,
            ← Nat.cast_sum]
        have hexp_rw :
            (∑ C ∈ componentSet w,
              ((2 * τ - 1) * (((∑ s ∈ C, (q s : ℤ)) -
                  ((unionVertexFinset w C).card : ℤ) : ℤ) : ℝ) -
                ((unionVertexFinset w C).card : ℝ))) =
            (2 * τ - 1) *
                ((Q : ℝ) - ((∑ C ∈ componentSet w, (unionVertexFinset w C).card : ℕ) : ℝ)) -
              ((∑ C ∈ componentSet w, (unionVertexFinset w C).card : ℕ) : ℝ) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_D, ← Nat.cast_sum]
        rw [hexp_rw]
        have hD_ge1 : (1 : ℝ) ≤ (Q : ℝ) -
            ((∑ C ∈ componentSet w, (unionVertexFinset w C).card : ℕ) : ℝ) := by
          have h1le : (∑ C ∈ componentSet w, (unionVertexFinset w C).card) + 1 ≤ Q := hsumV_lt_Q
          have hcast : ((∑ C ∈ componentSet w, (unionVertexFinset w C).card : ℕ) : ℝ) + 1 ≤
              (Q : ℝ) := by exact_mod_cast h1le
          linarith
        have hV_le_r : (V : ℝ) ≤
            ((∑ C ∈ componentSet w, (unionVertexFinset w C).card : ℕ) : ℝ) := by
          exact_mod_cast hV_le_sum
        nlinarith
      rw [Finset.sum_eq_single V]
      · simp only [V, ↓reduceIte]
        exact hprod_bd.trans (mul_le_mul hprod_K
          (Real.rpow_le_rpow_of_exponent_le hL1 hexp_le)
          (Real.rpow_nonneg hLpos.le _) hKtot_nn)
      · intro V' _ hne; simp [V, hne.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr hV_lt_Q) hnot
  calc
    (L : ℝ)⁻¹ ^ Q *
        ∑ w ∈ S_mrg, |∫ ω, (∏ s : Fin N, centeredWalkMonomial P (A (idx s)) (w s) ω) ∂P|
        = ∑ w ∈ S_mrg, (L : ℝ)⁻¹ ^ Q *
            |∫ ω, (∏ s : Fin N, centeredWalkMonomial P (A (idx s)) (w s) ω) ∂P| := by
          rw [Finset.mul_sum]
    _ ≤ ∑ w ∈ S_mrg, ∑ V ∈ Finset.range Q,
          if (unionVertexFinset w Finset.univ).card = V then
            Ktot * (L : ℝ) ^ (2 * τ - 1 - (V : ℝ))
          else 0 := Finset.sum_le_sum fun w hw ↦ hterm_le w hw
    _ = ∑ V ∈ Finset.range Q,
          ((S_mrg.filter fun w ↦ (unionVertexFinset w Finset.univ).card = V).card : ℝ) *
            (Ktot * (L : ℝ) ^ (2 * τ - 1 - (V : ℝ))) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun V _ ↦ ?_
          simp [Finset.sum_ite]
    _ ≤ ∑ V ∈ Finset.range Q,
          (Ktot * (Bpool + 1) ^ Q * ((Q : ℝ) + 1) ^ (2 * Q)) * (L : ℝ) ^ (2 * τ - 1) := by
          refine Finset.sum_le_sum fun V hV ↦ ?_
          have hV_lt : V < Q := Finset.mem_range.mp hV
          have hsub_fam :
              (S_mrg.filter fun w ↦ (unionVertexFinset w Finset.univ).card = V) ⊆
              (Fintype.piFinset fun s : Fin N ↦ walksOn Rpool Cpool (q s)).filter fun w ↦
                (unionVertexFinset w Finset.univ).card ≤ V := by
            intro w hw
            rcases Finset.mem_filter.mp hw with ⟨hwS, hwV⟩
            have hw_pi := (Finset.mem_filter.mp hwS).1
            refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun s ↦ ?_, hwV.le⟩
            exact walksOn_mono_clt
              (Finset.subset_biUnion_of_mem (fun s : Fin N ↦ rowPool (rIdx (idx s) L))
                (Finset.mem_univ s))
              (Finset.subset_biUnion_of_mem (fun s : Fin N ↦ colPool (cIdx (idx s) L))
                (Finset.mem_univ s))
              (q s) (Fintype.mem_piFinset.mp hw_pi s)
          have hcard_le := (Finset.card_le_card hsub_fam).trans
            (card_walkFamily_le_of_card_unionVertexFinset_le q Rpool Cpool V)
          have hcard_cast :
              ((S_mrg.filter fun w ↦ (unionVertexFinset w Finset.univ).card = V).card : ℝ) ≤
                (Bpool + 1) ^ Q * ((Q : ℝ) + 1) ^ (2 * Q) * (L : ℝ) ^ (V : ℝ) := by
            have h1 : (Rpool.card + Cpool.card + 1 : ℝ) ≤ (Bpool + 1) * (L : ℝ) := by nlinarith
            have h2 : ((V : ℝ) + 1) ≤ ((Q : ℝ) + 1) := by
              have : (V : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hV_lt.le
              linarith
            have hcast0 :
                ((S_mrg.filter fun w ↦ (unionVertexFinset w Finset.univ).card = V).card : ℝ) ≤
                  ((Rpool.card + Cpool.card + 1 : ℝ)) ^ V * ((V : ℝ) + 1) ^ (2 * Q) := by
              exact_mod_cast hcard_le
            calc
              _ ≤ ((Bpool + 1) * (L : ℝ)) ^ V * ((Q : ℝ) + 1) ^ (2 * Q) :=
                    hcast0.trans (mul_le_mul (pow_le_pow_left₀ (by positivity) h1 V)
                      (pow_le_pow_left₀ (by positivity) h2 _) (by positivity) (by positivity))
              _ = (Bpool + 1) ^ V * ((Q : ℝ) + 1) ^ (2 * Q) * (L : ℝ) ^ V := by
                    rw [mul_pow]; ring
              _ ≤ (Bpool + 1) ^ Q * ((Q : ℝ) + 1) ^ (2 * Q) * (L : ℝ) ^ (V : ℝ) := by
                    rw [Real.rpow_natCast]
                    exact mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right
                        (pow_le_pow_right₀ (by linarith) hV_lt.le) (by positivity))
                      (pow_nonneg hLpos.le _)
          have hpow_comb : (L : ℝ) ^ (V : ℝ) * (L : ℝ) ^ (2 * τ - 1 - (V : ℝ)) =
              (L : ℝ) ^ (2 * τ - 1) := by
            rw [← Real.rpow_add hLpos]; congr 1; ring
          calc
            ((S_mrg.filter fun w ↦ (unionVertexFinset w Finset.univ).card = V).card : ℝ) *
                (Ktot * (L : ℝ) ^ (2 * τ - 1 - (V : ℝ)))
                ≤ ((Bpool + 1) ^ Q * ((Q : ℝ) + 1) ^ (2 * Q) * (L : ℝ) ^ (V : ℝ)) *
                  (Ktot * (L : ℝ) ^ (2 * τ - 1 - (V : ℝ))) :=
                mul_le_mul_of_nonneg_right hcard_cast (by positivity)
            _ = (Ktot * (Bpool + 1) ^ Q * ((Q : ℝ) + 1) ^ (2 * Q)) *
                ((L : ℝ) ^ (V : ℝ) * (L : ℝ) ^ (2 * τ - 1 - (V : ℝ))) := by ring
            _ = (Ktot * (Bpool + 1) ^ Q * ((Q : ℝ) + 1) ^ (2 * Q)) * (L : ℝ) ^ (2 * τ - 1) := by
                rw [hpow_comb]
    _ = Ctot * (L : ℝ) ^ (2 * τ - 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          dsimp [Ctot]; ring

end ClusterVanishing

end Papers.arxiv_2112_13728
