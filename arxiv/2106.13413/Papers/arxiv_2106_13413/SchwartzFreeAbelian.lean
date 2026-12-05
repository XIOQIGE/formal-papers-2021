module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arkady Leiderman, Vladimir Uspenskij, "Is
   the free locally convex space $L(X)$ nuclear?", arXiv:2106.13413,
   https://arxiv.org/abs/2106.13413. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_13413.Defs
import PaperLib.Topology.Dimension.TotallyNormal
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Schwartz Free Abelian Topological Groups (`arXiv:2106.13413`, Section 4)

This module formalizes all results in Section 4 of Leiderman--Uspenskij (`arXiv:2106.13413`)
under standard Lean axioms:

- Lemma 4.2 (`arensEellsInt_zsmul_eq_abs_mul`): integer homogeneity
  `\overline{d}(n t) = |n| \overline{d}(t)` of the Arens--Eells seminorm on `A_0(X)`;
- Fact 4.4 (`not_isSchwartzGroup_freeAbelianTopologicalGroup_metricFan`): the free abelian
  topological group `A(M)` on the metric fan `M` is not a Schwartz group;
- Fact 4.5 (`not_isSchwartzGroup_freeAbelianTopologicalGroup_onePoint_nat_prod`): the free abelian
  topological group `A(S × W)` on the disjoint union of uncountably many convergent sequences is
  not a Schwartz group;
- Theorem 4.3 (`isSchwartzGroup_freeAbelianTopologicalGroup_iff_of_firstCountable_paracompact`):
  for a first-countable paracompact Tychonoff space `X`, `A(X)` is a Schwartz group if and only
  if `X` is locally compact and its set `X^{(1)}` of non-isolated points is `σ`-compact;
- Corollary 4.6 (`isSchwartzGroup_freeAbelianTopologicalGroup_iff_of_metrizableSpace`): for a
  metrizable space `X`, `A(X)` is a Schwartz group if and only if `X` decomposes into disjoint
  clopen sets `D` and `Y` where `D` consists of isolated points and `Y` is locally compact and
  second-countable;
- Theorem 4.8 (`isSchwartzSpace_freeLcs_of_isQSPseudocompact`): if `X` is `QS`-pseudocompact,
  then `L(X)` is a Schwartz locally convex space;
- Corollary 4.9 (`isSchwartzGroup_freeAbelianTopologicalGroup_sum_discrete_isQSPseudocompact`):
  if `X = D ⊕ Y` is the free sum of a discrete space `D` and a `QS`-pseudocompact space `Y`, then
  `A(X)` is a Schwartz group;
- Example 4.10 (`firstUncountableOrdinal_topological_properties`,
  `isQSPseudocompact_firstUncountableOrdinal`, `isSchwartzSpace_freeLcs_firstUncountableOrdinal`):
  the ordinal space `[0, ω_1)` is first-countable, locally compact, pseudocompact, and
  `QS`-pseudocompact (so `L([0, ω_1))` is Schwartz), while neither `σ`-compact nor paracompact.
-/

public section

namespace Papers.arxiv_2106_13413

universe u v

open Filter Topology Pointwise Function BoundedContinuousFunction
open scoped NNReal BoundedContinuousFunction

/-! ### Integer Homogeneity of the Arens--Eells Seminorm (Lemma 4.2) -/

/-- Lemma 4.2: for any pseudometric `d` on `X`, integer `n : ℤ`, and element
`t ∈ A_0(X)`, the canonical Arens--Eells seminorm satisfies
`\overline{d}(n t) = |n| \overline{d}(t)`.
Source correspondence: `main.tex`, Section 4, Lemma 4.2. -/
theorem arensEellsInt_zsmul_eq_abs_mul {X : Type u} [TopologicalSpace X]
    {d : X → X → ℝ} (hd : FreeLocallyConvexSpace.IsPseudoMetric d) (n : ℤ)
    (t : FreeAbelianTopologicalGroup.zeroAddSubgroup X) :
    FreeLocallyConvexSpace.arensEellsInt d hd (n • t) =
      |(n : ℝ)| * FreeLocallyConvexSpace.arensEellsInt d hd t :=
  FreeLocallyConvexSpace.arensEellsInt_zsmul hd n t

/-! ### Non-Schwartz Counterexamples `A(M)` and `A(S × W)` (Facts 4.4 and 4.5) -/

private def arensEellsUnitBall (X : Type u) [TopologicalSpace X]
    {d : X → X → ℝ} (hd : FreeLocallyConvexSpace.IsPseudoMetric d) :
    Set (FreeAbelianTopologicalGroup X) :=
  {t : FreeAbelianTopologicalGroup X |
    ∃ h : t ∈ FreeAbelianTopologicalGroup.zeroAddSubgroup X,
      FreeLocallyConvexSpace.arensEellsInt d hd ⟨t, h⟩ < 1}

private theorem arensEellsUnitBall_mem_nhds {X : Type u} [TopologicalSpace X]
    {d : X → X → ℝ} (hd : FreeLocallyConvexSpace.IsContinuousPseudoMetric d) :
    arensEellsUnitBall X hd.toIsPseudoMetric ∈ 𝓝 (0 : FreeAbelianTopologicalGroup X) := by
  let p := FreeLocallyConvexSpace.arensEellsSeminorm d hd.toIsPseudoMetric
  have hp_cont : Continuous p := FreeLocallyConvexSpace.continuous_arensEellsSeminorm hd
  let f : FreeAbelianTopologicalGroup.zeroAddSubgroup X → ℝ :=
    fun t ↦ p (FreeLocallyConvexSpace.toFreeLcsZero X t)
  have hf_cont : Continuous f :=
    hp_cont.comp (FreeLocallyConvexSpace.toFreeLcsZero X).continuous
  have hf0 : f 0 = 0 := by simp [f]
  have hsub_nhds : {t : FreeAbelianTopologicalGroup.zeroAddSubgroup X | f t < 1} ∈
      𝓝 (0 : FreeAbelianTopologicalGroup.zeroAddSubgroup X) := by
    change f ⁻¹' Set.Iio (1 : ℝ) ∈ 𝓝 (0 : FreeAbelianTopologicalGroup.zeroAddSubgroup X)
    refine hf_cont.continuousAt.preimage_mem_nhds ?_
    rw [hf0]
    exact Iio_mem_nhds zero_lt_one
  have hopen_val : IsOpenMap
      (Subtype.val :
        FreeAbelianTopologicalGroup.zeroAddSubgroup X → FreeAbelianTopologicalGroup X) :=
    IsOpen.isOpenMap_subtype_val FreeAbelianTopologicalGroup.isOpen_zeroAddSubgroup
  have himg_nhds : Subtype.val '' {t : FreeAbelianTopologicalGroup.zeroAddSubgroup X | f t < 1} ∈
      𝓝 (0 : FreeAbelianTopologicalGroup X) := by
    simpa using hopen_val.image_mem_nhds hsub_nhds
  refine Filter.mem_of_superset himg_nhds ?_
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨t.2, ?_⟩
  rw [FreeLocallyConvexSpace.arensEellsInt_eq_arensEellsSeminorm]
  exact ht

/-- Fact 4.4: the free abelian topological group `A(M)` on the metric fan
`TopologicalSpace.MetricFan` is not a Schwartz group.
Source correspondence: `main.tex`, Section 4, Fact 4.4. -/
theorem not_isSchwartzGroup_freeAbelianTopologicalGroup_metricFan :
    ¬ IsSchwartzGroup (FreeAbelianTopologicalGroup TopologicalSpace.MetricFan) := by
  intro hSch
  let M := TopologicalSpace.MetricFan
  let d : M → M → ℝ := dist
  have hd_cont : FreeLocallyConvexSpace.IsContinuousPseudoMetric d :=
    FreeLocallyConvexSpace.IsContinuousPseudoMetric.dist
  let hd : FreeLocallyConvexSpace.IsPseudoMetric d := hd_cont.toIsPseudoMetric
  let U : Set (FreeAbelianTopologicalGroup M) := arensEellsUnitBall M hd
  have hU : U ∈ 𝓝 (0 : FreeAbelianTopologicalGroup M) := arensEellsUnitBall_mem_nhds hd_cont
  rw [isSchwartzGroup_iff_pos] at hSch
  obtain ⟨V, hV, hcov⟩ := hSch U hU
  have hdiff_cont : Continuous (fun x : M ↦
      FreeAbelianTopologicalGroup.of x - FreeAbelianTopologicalGroup.of
        TopologicalSpace.MetricFan.top) :=
    FreeAbelianTopologicalGroup.continuous_of.sub continuous_const
  have hnhds_top : {x : M |
      FreeAbelianTopologicalGroup.of x - FreeAbelianTopologicalGroup.of
        TopologicalSpace.MetricFan.top ∈ V} ∈ 𝓝 TopologicalSpace.MetricFan.top :=
    hdiff_cont.continuousAt.preimage_mem_nhds (by simpa using hV)
  obtain ⟨k₀, -, hk₀⟩ := TopologicalSpace.MetricFan.hasBasis_nhds_top.mem_iff.mp hnhds_top
  let k : ℕ := k₀ + 1
  let n : ℕ := k + 2
  have hn1 : 1 ≤ n := by omega
  obtain ⟨F, hFV⟩ := hcov n hn1
  have hbranch_mem : ∀ a : ℕ,
      FreeAbelianTopologicalGroup.of (TopologicalSpace.MetricFan.branch a k) -
        FreeAbelianTopologicalGroup.of TopologicalSpace.MetricFan.top ∈
          (F : Set (FreeAbelianTopologicalGroup M)) + AddCommGroup.nsmulShrink U n := by
    intro a
    refine hFV (hk₀ ?_)
    rw [TopologicalSpace.MetricFan.mem_topNhds_iff]
    exact Or.inr ⟨a, k, Nat.lt_succ_self k₀, rfl⟩
  classical
  choose f hfF u huU hfu using fun a : ℕ ↦ Set.mem_add.mp (hbranch_mem a)
  obtain ⟨a₁, a₂, ha_ne, hf_eq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun a : ℕ ↦ (⟨f a, hfF a⟩ : F))
  have hf_val : f a₁ = f a₂ := congrArg Subtype.val hf_eq
  have hnu₁ : (n : ℤ) • u a₁ ∈ U := by
    simpa [natCast_zsmul] using (AddCommGroup.mem_nsmulShrink_iff.mp (huU a₁)) n hn1 le_rfl
  have hnu₂ : (n : ℤ) • u a₂ ∈ U := by
    simpa [natCast_zsmul] using (AddCommGroup.mem_nsmulShrink_iff.mp (huU a₂)) n hn1 le_rfl
  rcases hnu₁ with ⟨hnu₁_mem, hnu₁_lt⟩
  rcases hnu₂ with ⟨hnu₂_mem, hnu₂_lt⟩
  have hdiff_u : u a₁ - u a₂ =
      FreeAbelianTopologicalGroup.of (TopologicalSpace.MetricFan.branch a₁ k) -
        FreeAbelianTopologicalGroup.of (TopologicalSpace.MetricFan.branch a₂ k) := by
    have h1 : u a₁ =
        (FreeAbelianTopologicalGroup.of (TopologicalSpace.MetricFan.branch a₁ k) -
          FreeAbelianTopologicalGroup.of TopologicalSpace.MetricFan.top) - f a₁ :=
      eq_sub_of_add_eq' (hfu a₁)
    have h2 : u a₂ =
        (FreeAbelianTopologicalGroup.of (TopologicalSpace.MetricFan.branch a₂ k) -
          FreeAbelianTopologicalGroup.of TopologicalSpace.MetricFan.top) - f a₂ :=
      eq_sub_of_add_eq' (hfu a₂)
    rw [h1, h2, hf_val]
    abel
  let t₀ : FreeAbelianTopologicalGroup.zeroAddSubgroup M :=
    ⟨FreeAbelianTopologicalGroup.of (TopologicalSpace.MetricFan.branch a₁ k) -
      FreeAbelianTopologicalGroup.of (TopologicalSpace.MetricFan.branch a₂ k),
      FreeAbelianTopologicalGroup.of_sub_of_mem_zeroAddSubgroup _ _⟩
  have hnt₀_eq : (n : ℤ) • t₀ = ⟨(n : ℤ) • u a₁, hnu₁_mem⟩ - ⟨(n : ℤ) • u a₂, hnu₂_mem⟩ := by
    apply Subtype.ext
    change (n : ℤ) • (FreeAbelianTopologicalGroup.of (TopologicalSpace.MetricFan.branch a₁ k) -
      FreeAbelianTopologicalGroup.of (TopologicalSpace.MetricFan.branch a₂ k)) =
      (n : ℤ) • u a₁ - (n : ℤ) • u a₂
    rw [← hdiff_u, smul_sub]
  have h_upper : FreeLocallyConvexSpace.arensEellsInt d hd ((n : ℤ) • t₀) < 2 := by
    rw [hnt₀_eq, FreeLocallyConvexSpace.arensEellsInt_eq_arensEellsSeminorm, map_sub]
    have h1 := map_sub_le_add (FreeLocallyConvexSpace.arensEellsSeminorm d hd)
      (FreeLocallyConvexSpace.toFreeLcsZero M ⟨(n : ℤ) • u a₁, hnu₁_mem⟩)
      (FreeLocallyConvexSpace.toFreeLcsZero M ⟨(n : ℤ) • u a₂, hnu₂_mem⟩)
    rw [← FreeLocallyConvexSpace.arensEellsInt_eq_arensEellsSeminorm,
      ← FreeLocallyConvexSpace.arensEellsInt_eq_arensEellsSeminorm] at h1
    linarith
  have h_lower : (2 : ℝ) < FreeLocallyConvexSpace.arensEellsInt d hd ((n : ℤ) • t₀) := by
    rw [arensEellsInt_zsmul_eq_abs_mul hd (n : ℤ) t₀]
    have ht₀_val : FreeLocallyConvexSpace.arensEellsInt d hd t₀ =
        2 / ((k : ℝ) + 1) := by
      rw [FreeLocallyConvexSpace.arensEellsInt_of_sub_of]
      dsimp only [d]
      rw [TopologicalSpace.MetricFan.dist_branch_branch]
      have hpair : (a₁, k) ≠ (a₂, k) := fun h ↦ ha_ne (Prod.mk.inj h).1
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hpair h))]
      ring
    rw [ht₀_val]
    have hn_nonneg : (0 : ℝ) ≤ ((n : ℤ) : ℝ) := by positivity
    rw [abs_of_nonneg hn_nonneg]
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [← mul_div_assoc, lt_div_iff₀ hk_pos]
    have hn_cast : ((n : ℤ) : ℝ) = (k : ℝ) + 2 := by
      dsimp only [n]; push_cast; ring
    rw [hn_cast]
    linarith
  linarith

private noncomputable def onePointNatVal : OnePoint ℕ → ℝ
  | OnePoint.infty => 0
  | (k : ℕ) => 1 / ((k : ℝ) + 1)

private theorem continuous_onePointNatVal : Continuous onePointNatVal := by
  rw [OnePoint.continuous_iff_from_nat]
  change Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0)
  exact tendsto_one_div_add_atTop_nhds_zero_nat

private theorem onePointNatVal_nonneg (s : OnePoint ℕ) : 0 ≤ onePointNatVal s := by
  cases s with
  | infty => simp [onePointNatVal]
  | coe k => simp only [onePointNatVal]; positivity

private theorem onePointNatVal_le_one (s : OnePoint ℕ) : onePointNatVal s ≤ 1 := by
  cases s with
  | infty => simp [onePointNatVal]
  | coe k =>
    simp only [onePointNatVal]
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)

private noncomputable def convergentSeqProdMetric {W : Type*} (p q : OnePoint ℕ × W) : ℝ :=
  by
    classical
    exact if p.2 = q.2 then |onePointNatVal p.1 - onePointNatVal q.1| else 1

private theorem isContinuousPseudoMetric_convergentSeqProdMetric
    {W : Type*} [TopologicalSpace W] [DiscreteTopology W] :
    FreeLocallyConvexSpace.IsContinuousPseudoMetric (convergentSeqProdMetric (W := W)) := by
  classical
  refine ⟨⟨fun p q ↦ ?_, fun p ↦ ?_, fun p q ↦ ?_, fun p q r ↦ ?_⟩, ?_⟩
  · dsimp only [convergentSeqProdMetric]
    split_ifs <;> positivity
  · simp [convergentSeqProdMetric]
  · dsimp only [convergentSeqProdMetric]
    split_ifs with h1 h2 h3
    · exact abs_sub_comm _ _
    · exact False.elim (h2 h1.symm)
    · exact False.elim (h1 h3.symm)
    · rfl
  · dsimp only [convergentSeqProdMetric]
    split_ifs
    · exact abs_sub_le _ _ _
    · exact False.elim (by simp_all)
    · exact False.elim (by simp_all)
    · have hle : |onePointNatVal p.1 - onePointNatVal r.1| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [onePointNatVal_nonneg p.1, onePointNatVal_le_one p.1,
          onePointNatVal_nonneg r.1, onePointNatVal_le_one r.1]
      linarith
    · exact False.elim (by simp_all)
    · linarith [abs_nonneg (onePointNatVal p.1 - onePointNatVal q.1)]
    · linarith [abs_nonneg (onePointNatVal q.1 - onePointNatVal r.1)]
    · norm_num
  · have hclopen : IsClopen {pq : (OnePoint ℕ × W) × (OnePoint ℕ × W) | pq.1.2 = pq.2.2} :=
      (isClopen_discrete {q : W × W | q.1 = q.2}).preimage
        ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))
    have hcont1 : Continuous
        (fun pq : (OnePoint ℕ × W) × (OnePoint ℕ × W) ↦
          |onePointNatVal pq.1.1 - onePointNatVal pq.2.1|) :=
      ((continuous_onePointNatVal.comp (continuous_fst.comp continuous_fst)).sub
        (continuous_onePointNatVal.comp (continuous_fst.comp continuous_snd))).abs
    refine Continuous.if (fun pq hpq ↦ ?_) hcont1 continuous_const
    rw [hclopen.frontier_eq] at hpq
    exact False.elim hpq

private theorem le_convergentSeqProdMetric_of_ne {W : Type*} (k : ℕ) (w : W)
    {z : OnePoint ℕ × W} (hz : z ≠ ((k : OnePoint ℕ), w)) :
    1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤ convergentSeqProdMetric ((k : OnePoint ℕ), w) z := by
  classical
  dsimp only [convergentSeqProdMetric]
  by_cases hw : w = z.2
  · simp only [hw, ↓reduceIte]
    have hz1 : z.1 ≠ (k : OnePoint ℕ) := fun h ↦ hz (Prod.ext h hw.symm)
    rcases z with ⟨s, w'⟩
    dsimp only at hz1 ⊢
    cases s with
    | infty =>
      simp only [onePointNatVal, sub_zero]
      rw [abs_of_pos (by positivity)]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity)
        (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
    | coe m =>
      have hmk : m ≠ k := fun h ↦ hz1 (congrArg ((↑) : ℕ → OnePoint ℕ) h)
      simp only [onePointNatVal]
      rcases lt_or_gt_of_ne hmk with hlt | hgt
      · have hle : (m : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hlt.le
        have hdiff : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) - 1 / ((k : ℝ) + 1) :=
          sub_nonneg.mpr (div_le_div_of_nonneg_left zero_le_one (by positivity) hle)
        rw [abs_sub_comm, abs_of_nonneg hdiff]
        have hm1 : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hstep : 1 / ((k : ℝ) * ((k : ℝ) + 1)) ≤ 1 / ((m : ℝ) + 1) - 1 / ((k : ℝ) + 1) := by
          have hk0 : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le hm_pos hm1
          calc 1 / ((k : ℝ) * ((k : ℝ) + 1)) = 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) := by
                field_simp; ring
            _ ≤ 1 / ((m : ℝ) + 1) - 1 / ((k : ℝ) + 1) :=
                sub_le_sub_right (div_le_div_of_nonneg_left zero_le_one hm_pos hm1) _
        refine le_trans ?_ hstep
        have hk0 : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le hm_pos hm1
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
      · have hle : (k : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hgt.le
        have hdiff : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) - 1 / ((m : ℝ) + 1) :=
          sub_nonneg.mpr (div_le_div_of_nonneg_left zero_le_one (by positivity) hle)
        rw [abs_of_nonneg hdiff]
        have hm1 : (k : ℝ) + 2 ≤ (m : ℝ) + 1 := by
          have h1 : k + 2 ≤ m + 1 := Nat.succ_le_succ (Nat.succ_le_of_lt hgt)
          have h2 : ((k + 2 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast h1
          push_cast at h2
          linarith
        have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        calc 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) =
              1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) := by
                field_simp; ring
          _ ≤ 1 / ((k : ℝ) + 1) - 1 / ((m : ℝ) + 1) :=
            sub_le_sub_left (div_le_div_of_nonneg_left zero_le_one hk2_pos hm1) _
  · simp only [hw, ↓reduceIte]
    exact div_le_one_of_le₀ (by nlinarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)

/-- Fact 4.5: if `W` is an uncountable discrete space and `S = OnePoint ℕ` is
the convergent sequence with its limit, then the free abelian topological group `A(S × W)` is not
a Schwartz group.
Source correspondence: `main.tex`, Section 4, Fact 4.5. -/
theorem not_isSchwartzGroup_freeAbelianTopologicalGroup_onePoint_nat_prod
    {W : Type*} [TopologicalSpace W] [DiscreteTopology W] (hW : ¬ Countable W) :
    ¬ IsSchwartzGroup (FreeAbelianTopologicalGroup (OnePoint ℕ × W)) := by
  intro hSch
  let Y := OnePoint ℕ × W
  let d := convergentSeqProdMetric (W := W)
  have hd_cont : FreeLocallyConvexSpace.IsContinuousPseudoMetric d :=
    isContinuousPseudoMetric_convergentSeqProdMetric
  let hd : FreeLocallyConvexSpace.IsPseudoMetric d := hd_cont.toIsPseudoMetric
  let U : Set (FreeAbelianTopologicalGroup Y) := arensEellsUnitBall Y hd
  have hU : U ∈ 𝓝 (0 : FreeAbelianTopologicalGroup Y) := arensEellsUnitBall_mem_nhds hd_cont
  rw [isSchwartzGroup_iff_pos] at hSch
  obtain ⟨V, hV, hcov⟩ := hSch U hU
  have hsub_cont : ContinuousAt
      (fun p : FreeAbelianTopologicalGroup Y × FreeAbelianTopologicalGroup Y ↦ p.1 - p.2) (0, 0) :=
    by fun_prop
  have hV_prod : (fun p : FreeAbelianTopologicalGroup Y × FreeAbelianTopologicalGroup Y ↦
      p.1 - p.2) ⁻¹' V ∈
        𝓝 ((0 : FreeAbelianTopologicalGroup Y), (0 : FreeAbelianTopologicalGroup Y)) :=
    hsub_cont.preimage_mem_nhds (by simpa using hV)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hV_prod
  rcases hV_prod with ⟨V₁, hV₁, V₂, hV₂, hV₁₂⟩
  let V₀ : Set (FreeAbelianTopologicalGroup Y) := V₁ ∩ V₂
  have hV₀ : V₀ ∈ 𝓝 (0 : FreeAbelianTopologicalGroup Y) := Filter.inter_mem hV₁ hV₂
  have hV₀_sub : ∀ a b : FreeAbelianTopologicalGroup Y, a ∈ V₀ → b ∈ V₀ → a - b ∈ V :=
    fun a b ha hb ↦ hV₁₂ (Set.mk_mem_prod ha.1 hb.2)
  have hfat_each : ∀ w : W, ∃ k : ℕ, ∀ m : ℕ, k ≤ m →
      FreeAbelianTopologicalGroup.of ((m : OnePoint ℕ), w) -
        FreeAbelianTopologicalGroup.of (OnePoint.infty, w) ∈ V₀ := by
    intro w
    have hcont_w : Continuous (fun s : OnePoint ℕ ↦
        FreeAbelianTopologicalGroup.of (s, w) -
          FreeAbelianTopologicalGroup.of (OnePoint.infty, w)) :=
      (FreeAbelianTopologicalGroup.continuous_of.comp
        (continuous_id.prodMk continuous_const)).sub continuous_const
    have htend : Tendsto (fun m : ℕ ↦
        FreeAbelianTopologicalGroup.of ((m : OnePoint ℕ), w) -
          FreeAbelianTopologicalGroup.of (OnePoint.infty, w)) atTop (𝓝 0) := by
      simpa using (OnePoint.continuous_iff_from_nat _).mp hcont_w
    exact Filter.eventually_atTop.mp (htend.eventually hV₀)
  choose kw hkw using hfat_each
  have hex_k : ∃ k : ℕ, {w : W | kw w = k}.Infinite := by
    by_contra! hfin
    apply hW
    have huniv : (Set.univ : Set W) = ⋃ k : ℕ, {w : W | kw w = k} := by
      ext w; simp
    have hcnt_univ : (Set.univ : Set W).Countable := by
      rw [huniv]
      exact Set.countable_iUnion fun k ↦ (hfin k).countable
    exact Set.countable_univ_iff.mp hcnt_univ
  obtain ⟨k, hJ_inf⟩ := hex_k
  let J : Set W := {w : W | kw w = k}
  let n : ℕ := (k + 1) * (k + 2)
  have hn1 : 1 ≤ n := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  obtain ⟨F, hFV⟩ := hcov n hn1
  let xw : W → Y := fun w ↦ ((k : OnePoint ℕ), w)
  let yw : W → Y := fun w ↦ (((k + 1 : ℕ) : OnePoint ℕ), w)
  have hdiff_mem : ∀ w ∈ J, FreeAbelianTopologicalGroup.of (xw w) -
      FreeAbelianTopologicalGroup.of (yw w) ∈
        (F : Set (FreeAbelianTopologicalGroup Y)) + AddCommGroup.nsmulShrink U n := by
    intro w hwJ
    have hkw_eq : kw w = k := hwJ
    have hxV₀ : FreeAbelianTopologicalGroup.of (xw w) -
        FreeAbelianTopologicalGroup.of (OnePoint.infty, w) ∈ V₀ :=
      hkw w k (by omega)
    have hyV₀ : FreeAbelianTopologicalGroup.of (yw w) -
        FreeAbelianTopologicalGroup.of (OnePoint.infty, w) ∈ V₀ :=
      hkw w (k + 1) (by omega)
    have hsubV : FreeAbelianTopologicalGroup.of (xw w) -
        FreeAbelianTopologicalGroup.of (yw w) ∈ V := by
      have heq : FreeAbelianTopologicalGroup.of (xw w) -
          FreeAbelianTopologicalGroup.of (yw w) =
          (FreeAbelianTopologicalGroup.of (xw w) -
            FreeAbelianTopologicalGroup.of (OnePoint.infty, w)) -
          (FreeAbelianTopologicalGroup.of (yw w) -
            FreeAbelianTopologicalGroup.of (OnePoint.infty, w)) := by abel
      rw [heq]
      exact hV₀_sub _ _ hxV₀ hyV₀
    exact hFV hsubV
  classical
  have hsupp_each : ∀ w ∈ J, ∃ t ∈ F,
      xw w ∈ (FreeAbelianTopologicalGroup.toFreeAbelianGroup t).support := by
    intro w hwJ
    obtain ⟨t, htF, u, huU, htu⟩ := Set.mem_add.mp (hdiff_mem w hwJ)
    have hu1 : u ∈ U := by
      simpa using (AddCommGroup.mem_nsmulShrink_iff.mp huU) 1 le_rfl hn1
    have hun : (n : ℤ) • u ∈ U := by
      simpa [natCast_zsmul] using (AddCommGroup.mem_nsmulShrink_iff.mp huU) n hn1 le_rfl
    rcases hu1 with ⟨hu1_mem, _⟩
    rcases hun with ⟨_, hun_lt⟩
    have hxw_not_u : xw w ∉ (FreeAbelianTopologicalGroup.toFreeAbelianGroup u).support := by
      intro hx_supp
      have hge := FreeLocallyConvexSpace.le_arensEellsInt_of_mem_support hd
        (t := ⟨u, hu1_mem⟩) hx_supp
        (by positivity : (0 : ℝ) ≤ 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)))
        fun z hz ↦ le_convergentSeqProdMetric_of_ne k w hz
      have hmul : 1 ≤ FreeLocallyConvexSpace.arensEellsInt d hd
          ((n : ℤ) • (⟨u, hu1_mem⟩ : FreeAbelianTopologicalGroup.zeroAddSubgroup Y)) := by
        rw [arensEellsInt_zsmul_eq_abs_mul hd (n : ℤ) ⟨u, hu1_mem⟩]
        have hn_nonneg : (0 : ℝ) ≤ ((n : ℤ) : ℝ) := by positivity
        rw [abs_of_nonneg hn_nonneg]
        have hn_cast : ((n : ℤ) : ℝ) = ((k : ℝ) + 1) * ((k : ℝ) + 2) := by
          dsimp only [n]; push_cast; ring
        calc (1 : ℝ) = ((n : ℤ) : ℝ) * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
              rw [hn_cast]; field_simp
          _ ≤ ((n : ℤ) : ℝ) * FreeLocallyConvexSpace.arensEellsInt d hd ⟨u, hu1_mem⟩ :=
              mul_le_mul_of_nonneg_left hge hn_nonneg
      exact not_lt_of_ge hmul hun_lt
    refine ⟨t, htF, ?_⟩
    rw [FreeAbelianGroup.mem_support_iff] at hxw_not_u ⊢
    push Not at hxw_not_u
    have hcoeff_sum := congrArg (fun g : FreeAbelianTopologicalGroup Y ↦
      FreeAbelianGroup.coeff (xw w) (FreeAbelianTopologicalGroup.toFreeAbelianGroup g)) htu
    simp only [map_sub, map_add, FreeAbelianTopologicalGroup.toFreeAbelianGroup_of,
      FreeAbelianGroup.coeff_of_self, hxw_not_u, add_zero] at hcoeff_sum
    have hxy_ne : xw w ≠ yw w := by
      intro h
      have h1 : (k : OnePoint ℕ) = ((k + 1 : ℕ) : OnePoint ℕ) := (Prod.mk.inj h).1
      exact Nat.ne_of_lt (Nat.lt_succ_self k) (OnePoint.coe_eq_coe.mp h1)
    rw [FreeAbelianGroup.coeff_of] at hcoeff_sum
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hxy_ne h)), sub_zero] at hcoeff_sum
    omega
  let allSupp : Finset Y :=
    F.biUnion fun t ↦ (FreeAbelianTopologicalGroup.toFreeAbelianGroup t).support
  have hsub_all : xw '' J ⊆ (allSupp : Set Y) := by
    rintro _ ⟨w, hwJ, rfl⟩
    obtain ⟨t, htF, hxt⟩ := hsupp_each w hwJ
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨t, htF, hxt⟩)
  have hxw_inj : Function.Injective xw := fun w₁ w₂ h ↦ (Prod.mk.inj h).2
  exact (hJ_inf.image hxw_inj.injOn) (allSupp.finite_toSet.subset hsub_all)

/-! ### Compact, `k_ω`, and Locally Compact `σ`-Compact Schwartz `L(X)` Helpers -/

private theorem exists_nonneg_bound_of_isContinuousPseudoMetric {X : Type*} [TopologicalSpace X]
    [CompactSpace X] {d : X → X → ℝ} (hd : FreeLocallyConvexSpace.IsContinuousPseudoMetric d) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x y : X, d x y ≤ M := by
  by_cases hX : IsEmpty X
  · exact ⟨0, le_rfl, fun x _ ↦ hX.elim x⟩
  · rw [not_isEmpty_iff] at hX
    obtain ⟨M₀, hM₀⟩ :=
      isCompact_univ.bddAbove_image (f := fun p : X × X ↦ d p.1 p.2) hd.continuous.continuousOn
    refine ⟨max M₀ 0, le_max_right M₀ 0, fun x y ↦ ?_⟩
    exact (hM₀ ⟨(x, y), Set.mem_univ _, rfl⟩).trans (le_max_left M₀ 0)

private def pointedLipschitzSet {X : Type u} [TopologicalSpace X] (d : X → X → ℝ) (x₀ : X) :
    Set (BoundedContinuousFunction X ℝ) :=
  {f : BoundedContinuousFunction X ℝ | f x₀ = 0 ∧ ∀ x y : X, |f x - f y| ≤ d x y}

private theorem isCompact_pointedLipschitzSet {X : Type u} [TopologicalSpace X] [CompactSpace X]
    {d : X → X → ℝ} (hd : FreeLocallyConvexSpace.IsContinuousPseudoMetric d) (x₀ : X) :
    IsCompact (pointedLipschitzSet d x₀) := by
  obtain ⟨M, _, hM⟩ := exists_nonneg_bound_of_isContinuousPseudoMetric hd
  refine BoundedContinuousFunction.arzela_ascoli₂
    (Metric.closedBall (0 : ℝ) M) (isCompact_closedBall 0 M)
    (pointedLipschitzSet d x₀) ?_ ?_ ?_
  · have heq_set : pointedLipschitzSet d x₀ =
        {f : BoundedContinuousFunction X ℝ | f x₀ = 0} ∩
          ⋂ (x : X) (y : X), {f : BoundedContinuousFunction X ℝ | |f x - f y| ≤ d x y} := by
      ext f; simp [pointedLipschitzSet]
    have heval : ∀ x : X, Continuous (fun f : BoundedContinuousFunction X ℝ ↦ f x) := fun x ↦
      (continuous_apply x).comp BoundedContinuousFunction.continuous_coe
    rw [heq_set]
    exact IsClosed.inter (isClosed_eq (heval x₀) continuous_const)
      (isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
        isClosed_le ((heval x).sub (heval y)).abs continuous_const)
  · intro f x hf
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, ← sub_zero (f x), ← hf.1]
    exact (hf.2 x x₀).trans (hM x x₀)
  · intro x
    rw [Metric.equicontinuousAt_iff_right]
    intro δ hδ
    have hcont_x : Continuous (fun y : X ↦ d y x) :=
      hd.continuous.comp (continuous_id.prodMk continuous_const)
    have hmem_nhds : {y : X | d y x < δ} ∈ 𝓝 x := by
      change (fun y : X ↦ d y x) ⁻¹' Set.Iio δ ∈ 𝓝 x
      refine hcont_x.continuousAt.preimage_mem_nhds ?_
      rw [hd.self x]
      exact Iio_mem_nhds hδ
    filter_upwards [hmem_nhds] with y hy ⟨f, hf⟩
    rw [Real.dist_eq, abs_sub_comm]
    exact lt_of_le_of_lt (hf.2 y x) hy

private theorem abs_sub_le_sqrt_of_dist_lt {X : Type*} [TopologicalSpace X] {d : X → X → ℝ}
    (hd : FreeLocallyConvexSpace.IsPseudoMetric d)
    {h g : BoundedContinuousFunction X ℝ} (hh : ∀ x y : X, |h x - h y| ≤ d x y)
    (hg : ∀ x y : X, |g x - g y| ≤ d x y) {ε : ℝ} (hε : 0 < ε)
    (hdist : dist h g < ε ^ 2 / 256) (x y : X) :
    |(h x - g x) - (h y - g y)| ≤ (ε / 8) * Real.sqrt (d x y) := by
  have hd_nonneg : 0 ≤ d x y := hd.nonneg x y
  by_cases hsmall : d x y ≤ ε ^ 2 / 256
  · have h2d : |(h x - g x) - (h y - g y)| ≤ 2 * d x y := by
      calc |(h x - g x) - (h y - g y)| = |(h x - h y) - (g x - g y)| := by ring_nf
        _ ≤ |h x - h y| + |g x - g y| := abs_sub _ _
        _ ≤ d x y + d x y := add_le_add (hh x y) (hg x y)
        _ = 2 * d x y := (two_mul _).symm
    have hsqrt_le : Real.sqrt (d x y) ≤ ε / 16 := by
      have hsq : Real.sqrt (ε ^ 2 / 256) = ε / 16 := by
        have heq : ε ^ 2 / 256 = (ε / 16) ^ 2 := by ring
        rw [heq, Real.sqrt_sq (by positivity)]
      exact (Real.sqrt_le_sqrt hsmall).trans_eq hsq
    calc |(h x - g x) - (h y - g y)| ≤ 2 * d x y := h2d
      _ = 2 * (Real.sqrt (d x y) * Real.sqrt (d x y)) := by rw [Real.mul_self_sqrt hd_nonneg]
      _ ≤ 2 * (ε / 16) * Real.sqrt (d x y) := by
          have : 2 * (Real.sqrt (d x y) * Real.sqrt (d x y)) =
              (2 * Real.sqrt (d x y)) * Real.sqrt (d x y) := by ring
          rw [this]; gcongr
      _ = (ε / 8) * Real.sqrt (d x y) := by ring
  · push Not at hsmall
    have hconst : |(h x - g x) - (h y - g y)| ≤ ε ^ 2 / 128 := by
      have hx : |h x - g x| ≤ dist h g := by
        simpa [Real.dist_eq] using BoundedContinuousFunction.dist_coe_le_dist (f := h) (g := g) x
      have hy : |h y - g y| ≤ dist h g := by
        simpa [Real.dist_eq] using BoundedContinuousFunction.dist_coe_le_dist (f := h) (g := g) y
      calc |(h x - g x) - (h y - g y)| ≤ |h x - g x| + |h y - g y| := abs_sub _ _
        _ ≤ dist h g + dist h g := add_le_add hx hy
        _ ≤ ε ^ 2 / 256 + ε ^ 2 / 256 := add_le_add hdist.le hdist.le
        _ = ε ^ 2 / 128 := by ring
    have hsqrt_ge : ε / 16 ≤ Real.sqrt (d x y) := by
      have hsq : Real.sqrt (ε ^ 2 / 256) = ε / 16 := by
        have heq : ε ^ 2 / 256 = (ε / 16) ^ 2 := by ring
        rw [heq, Real.sqrt_sq (by positivity)]
      exact hsq.symm.trans_le (Real.sqrt_le_sqrt hsmall.le)
    calc |(h x - g x) - (h y - g y)| ≤ ε ^ 2 / 128 := hconst
      _ = (ε / 8) * (ε / 16) := by ring
      _ ≤ (ε / 8) * Real.sqrt (d x y) := by gcongr

private theorem exists_finset_approx_arensEells {X : Type u} [TopologicalSpace X] [CompactSpace X]
    {d : X → X → ℝ} (hd : FreeLocallyConvexSpace.IsContinuousPseudoMetric d) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset (BoundedContinuousFunction X ℝ)) (hs_ne : s.Nonempty),
      (∀ g ∈ s, ∀ x y : X, |g x - g y| ≤ d x y) ∧
      ∀ v : FreeLocallyConvexSpace.zeroSubspace X,
        FreeLocallyConvexSpace.arensEellsSeminorm
          (fun x y ↦ Real.sqrt (d x y)) hd.sqrt.toIsPseudoMetric v ≤ 1 →
        FreeLocallyConvexSpace.arensEellsSeminorm d hd.toIsPseudoMetric v ≤
          (s.sup' hs_ne fun g ↦ |FreeLocallyConvexSpace.evalFun g (v : FreeLocallyConvexSpace X)|) +
            ε / 8 := by
  classical
  by_cases hX : IsEmpty X
  · refine ⟨{0}, Finset.singleton_nonempty 0, fun _ _ x _ ↦ hX.elim x, fun v _ ↦ ?_⟩
    have hv0 : v = 0 := Subsingleton.elim v 0
    subst hv0
    simp only [map_zero, Finset.sup'_singleton]
    positivity
  · rw [not_isEmpty_iff] at hX
    obtain ⟨x₀⟩ := hX
    obtain ⟨M, _, hM⟩ := exists_nonneg_bound_of_isContinuousPseudoMetric hd
    have hK_comp : IsCompact (pointedLipschitzSet d x₀) := isCompact_pointedLipschitzSet hd x₀
    let η : ℝ := ε ^ 2 / 512
    have hη : 0 < η := by positivity
    obtain ⟨S, hS_fin, hS_cov⟩ := Metric.totallyBounded_iff.mp hK_comp.totallyBounded η hη
    let S' : Set (BoundedContinuousFunction X ℝ) :=
      {f ∈ S | (Metric.ball f η ∩ pointedLipschitzSet d x₀).Nonempty}
    have hS'_fin : S'.Finite := hS_fin.subset fun _ hf ↦ hf.1
    choose g_pick hg_ball hg_mem using fun f : S' ↦ f.2.2
    let s : Finset (BoundedContinuousFunction X ℝ) :=
      insert 0 (hS'_fin.toFinset.attach.image fun f ↦
        g_pick ⟨f.1, hS'_fin.mem_toFinset.mp f.2⟩)
    have hs_ne : s.Nonempty := Finset.insert_nonempty _ _
    have hs_lip : ∀ g ∈ s, ∀ x y : X, |g x - g y| ≤ d x y := by
      intro g hg x y
      simp only [s, Finset.mem_insert, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.exists, Set.Finite.mem_toFinset] at hg
      rcases hg with rfl | ⟨f, hf, rfl⟩
      · simp [hd.nonneg x y]
      · exact (hg_mem ⟨f, hf⟩).2 x y
    refine ⟨s, hs_ne, hs_lip, fun v hv ↦ ?_⟩
    rw [FreeLocallyConvexSpace.arensEellsSeminorm_eq_sSup_lipschitz_at hd.toIsPseudoMetric x₀ v]
    refine csSup_le ?_ ?_
    · refine ⟨0, fun _ ↦ 0, rfl, fun x y ↦ by simp [hd.nonneg x y], ?_⟩
      simp [FreeLocallyConvexSpace.evalFun_eq_sum]
    · rintro r ⟨h_fn, hh0, hhlip, rfl⟩
      have hh_cont : Continuous h_fn := by
        rw [continuous_iff_continuousAt]
        intro x
        rw [ContinuousAt, Metric.tendsto_nhds]
        intro δ hδ
        have hcont_x : Continuous (fun y : X ↦ d y x) :=
          hd.continuous.comp (continuous_id.prodMk continuous_const)
        have hmem_nhds : {y : X | d y x < δ} ∈ 𝓝 x := by
          change (fun y : X ↦ d y x) ⁻¹' Set.Iio δ ∈ 𝓝 x
          refine hcont_x.continuousAt.preimage_mem_nhds ?_
          rw [hd.self x]
          exact Iio_mem_nhds hδ
        filter_upwards [hmem_nhds] with y hy
        rw [Real.dist_eq]
        exact lt_of_le_of_lt (hhlip y x) hy
      have hh_bdd : ∀ x y : X, dist (h_fn x) (h_fn y) ≤ 2 * M := fun x y ↦ by
        rw [Real.dist_eq]
        have hx : |h_fn x| ≤ M := by
          simpa [hh0] using (hhlip x x₀).trans (hM x x₀)
        have hy : |h_fn y| ≤ M := by
          simpa [hh0] using (hhlip y x₀).trans (hM y x₀)
        calc |h_fn x - h_fn y| ≤ |h_fn x| + |h_fn y| := abs_sub _ _
          _ ≤ M + M := add_le_add hx hy
          _ = 2 * M := (two_mul M).symm
      let h_bcf : BoundedContinuousFunction X ℝ := ⟨⟨h_fn, hh_cont⟩, 2 * M, hh_bdd⟩
      have hh_mem_K : h_bcf ∈ pointedLipschitzSet d x₀ := ⟨hh0, hhlip⟩
      obtain ⟨f, hfS, hhf⟩ := Set.mem_iUnion₂.mp (hS_cov hh_mem_K)
      have hfS' : f ∈ S' := ⟨hfS, ⟨h_bcf, hhf, hh_mem_K⟩⟩
      let g : BoundedContinuousFunction X ℝ := g_pick ⟨f, hfS'⟩
      have hg_in_s : g ∈ s := by
        simp only [s, Finset.mem_insert, Finset.mem_image, Finset.mem_attach, true_and,
          Subtype.exists, Set.Finite.mem_toFinset]
        exact Or.inr ⟨f, hfS', rfl⟩
      have hdist_hg : dist h_bcf g < ε ^ 2 / 256 := by
        have h1 : dist h_bcf f < η := hhf
        have h2 : dist f g < η := by rw [dist_comm]; exact hg_ball ⟨f, hfS'⟩
        calc dist h_bcf g ≤ dist h_bcf f + dist f g := dist_triangle _ _ _
          _ < η + η := add_lt_add h1 h2
          _ = ε ^ 2 / 256 := by dsimp only [η]; ring
      have hdiff_lip : ∀ x y : X,
          |(h_fn x - g x) - (h_fn y - g y)| ≤ (ε / 8) * Real.sqrt (d x y) := fun x y ↦
        abs_sub_le_sqrt_of_dist_lt hd.toIsPseudoMetric hhlip (hg_mem ⟨f, hfS'⟩).2
          hε hdist_hg x y
      let c_nn : ℝ≥0 := ⟨ε / 8, by positivity⟩
      have hc_pm :
          FreeLocallyConvexSpace.IsPseudoMetric (fun x y ↦ (ε / 8) * Real.sqrt (d x y)) :=
        { nonneg := fun x y ↦ mul_nonneg (by positivity) (Real.sqrt_nonneg _)
          self := fun x ↦ by simp [hd.self x]
          symm := fun x y ↦ by rw [hd.symm x y]
          triangle := fun x y z ↦ by
            calc (ε / 8) * Real.sqrt (d x z) ≤
                  (ε / 8) * (Real.sqrt (d x y) + Real.sqrt (d y z)) :=
                mul_le_mul_of_nonneg_left (hd.sqrt.triangle x y z) (by positivity)
              _ = (ε / 8) * Real.sqrt (d x y) + (ε / 8) * Real.sqrt (d y z) := mul_add _ _ _ }
      have hdiff_bound :
          |FreeLocallyConvexSpace.evalFun (fun x ↦ h_fn x - g x)
            (v : FreeLocallyConvexSpace X)| ≤ ε / 8 := by
        calc |FreeLocallyConvexSpace.evalFun (fun x ↦ h_fn x - g x)
              (v : FreeLocallyConvexSpace X)| ≤
              FreeLocallyConvexSpace.arensEellsSeminorm
                (fun x y ↦ (ε / 8) * Real.sqrt (d x y)) hc_pm v :=
            FreeLocallyConvexSpace.abs_evalFun_le_arensEellsSeminorm hc_pm hdiff_lip v
          _ ≤ (c_nn • FreeLocallyConvexSpace.arensEellsSeminorm
                (fun x y ↦ Real.sqrt (d x y)) hd.sqrt.toIsPseudoMetric) v :=
            FreeLocallyConvexSpace.arensEellsSeminorm_le_smul_of_le
              hc_pm hd.sqrt.toIsPseudoMetric (fun x y ↦ le_rfl) v
          _ = (ε / 8) * FreeLocallyConvexSpace.arensEellsSeminorm
                (fun x y ↦ Real.sqrt (d x y)) hd.sqrt.toIsPseudoMetric v := rfl
          _ ≤ (ε / 8) * 1 := mul_le_mul_of_nonneg_left hv (by positivity)
          _ = ε / 8 := mul_one _
      have heval_split :
          FreeLocallyConvexSpace.evalFun h_fn (v : FreeLocallyConvexSpace X) =
            FreeLocallyConvexSpace.evalFun (fun x ↦ h_fn x - g x) (v : FreeLocallyConvexSpace X) +
              FreeLocallyConvexSpace.evalFun g (v : FreeLocallyConvexSpace X) := by
        simp only [FreeLocallyConvexSpace.evalFun_eq_sum]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ ↦ by ring
      calc |FreeLocallyConvexSpace.evalFun h_fn (v : FreeLocallyConvexSpace X)| ≤
            |FreeLocallyConvexSpace.evalFun (fun x ↦ h_fn x - g x) (v : FreeLocallyConvexSpace X)| +
              |FreeLocallyConvexSpace.evalFun g (v : FreeLocallyConvexSpace X)| := by
                rw [heval_split]; exact abs_add_le _ _
        _ ≤ ε / 8 + (s.sup' hs_ne fun g' : BoundedContinuousFunction X ℝ ↦
              |FreeLocallyConvexSpace.evalFun g' (v : FreeLocallyConvexSpace X)|) :=
          add_le_add hdiff_bound (Finset.le_sup'
            (fun g' : BoundedContinuousFunction X ℝ ↦
              |FreeLocallyConvexSpace.evalFun g' (v : FreeLocallyConvexSpace X)|) hg_in_s)
        _ = (s.sup' hs_ne fun g' : BoundedContinuousFunction X ℝ ↦
              |FreeLocallyConvexSpace.evalFun g' (v : FreeLocallyConvexSpace X)|) + ε / 8 :=
          add_comm _ _

private theorem exists_unit_approx_localCompletion {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : Seminorm ℝ E) {z : p.LocalCompletion}
    (hz : z ∈ Metric.closedBall (0 : p.LocalCompletion) 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ v : E, p v ≤ 1 ∧ ‖z - p.toLocalCompletion v‖ < δ := by
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  let η : ℝ := min (δ / 3) (1 / 2)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨_, ⟨v₀, rfl⟩, hv₀⟩ :=
    Metric.mem_closure_iff.mp (p.denseRange_toLocalCompletion z) η hη
  rw [dist_eq_norm] at hv₀
  have hpv₀ : p v₀ ≤ 1 + η := by
    calc p v₀ = ‖p.toLocalCompletion v₀‖ := (p.norm_toLocalCompletion v₀).symm
      _ = ‖z + (p.toLocalCompletion v₀ - z)‖ := by rw [add_sub_cancel]
      _ ≤ ‖z‖ + ‖p.toLocalCompletion v₀ - z‖ := norm_add_le _ _
      _ ≤ 1 + η := add_le_add hz (by simpa [norm_sub_rev] using hv₀.le)
  let c : ℝ := (1 + η)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (by linarith)
  refine ⟨c • v₀, ?_, ?_⟩
  · rw [map_smul_eq_mul, Real.norm_of_nonneg hc_pos.le]
    calc c * p v₀ ≤ c * (1 + η) := mul_le_mul_of_nonneg_left hpv₀ hc_pos.le
      _ = 1 := inv_mul_cancel₀ (by linarith)
  · have hv_diff : p.toLocalCompletion (c • v₀) - p.toLocalCompletion v₀ =
        (c - 1) • p.toLocalCompletion v₀ := by rw [map_smul, sub_smul, one_smul]
    have hc_sub : |c - 1| = η / (1 + η) := by
      have h1 : c - 1 = -(η / (1 + η)) := by dsimp only [c]; field_simp; ring
      rw [h1, abs_neg, abs_of_pos (div_pos hη (by linarith))]
    have hstep2 : ‖p.toLocalCompletion v₀ - p.toLocalCompletion (c • v₀)‖ ≤ η := by
      rw [norm_sub_rev, hv_diff, norm_smul, Real.norm_eq_abs, hc_sub, p.norm_toLocalCompletion]
      calc (η / (1 + η)) * p v₀ ≤ (η / (1 + η)) * (1 + η) :=
            mul_le_mul_of_nonneg_left hpv₀ (by positivity)
        _ = η := div_mul_cancel₀ _ (by linarith)
    calc ‖z - p.toLocalCompletion (c • v₀)‖ ≤
          ‖z - p.toLocalCompletion v₀‖ +
            ‖p.toLocalCompletion v₀ - p.toLocalCompletion (c • v₀)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < η + η := add_lt_add_of_lt_of_le hv₀ hstep2
      _ ≤ δ / 3 + δ / 3 := add_le_add (min_le_left _ _) (min_le_left _ _)
      _ < δ := by linarith

private theorem isCompactOperator_arensEells_sqrt_to_dist {X : Type u} [TopologicalSpace X]
    [CompactSpace X] {d : X → X → ℝ} (hd : FreeLocallyConvexSpace.IsContinuousPseudoMetric d)
    {C : ℝ≥0}
    (hC : FreeLocallyConvexSpace.arensEellsSeminorm d hd.toIsPseudoMetric ≤
      C • FreeLocallyConvexSpace.arensEellsSeminorm
        (fun x y ↦ Real.sqrt (d x y)) hd.sqrt.toIsPseudoMetric) :
    IsCompactOperator (Seminorm.localLinking hC) := by
  let p_sqrt := FreeLocallyConvexSpace.arensEellsSeminorm
    (fun x y ↦ Real.sqrt (d x y)) hd.sqrt.toIsPseudoMetric
  let p_d := FreeLocallyConvexSpace.arensEellsSeminorm d hd.toIsPseudoMetric
  let T : p_sqrt.LocalCompletion →L[ℝ] p_d.LocalCompletion := Seminorm.localLinking hC
  change IsCompactOperator T.toLinearMap
  rw [isCompactOperator_iff_totallyBounded_image_closedBall T.toLinearMap zero_lt_one,
    Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨s, hs_ne, hs_lip, hs_bound⟩ := exists_finset_approx_arensEells hd hε
  let Φ_lin : FreeLocallyConvexSpace.zeroSubspace X →ₗ[ℝ] (s → ℝ) :=
    { toFun := fun v g ↦
        FreeLocallyConvexSpace.evalFun (g : BoundedContinuousFunction X ℝ)
          (v : FreeLocallyConvexSpace X)
      map_add' := fun v₁ v₂ ↦ by ext g; simp [map_add]
      map_smul' := fun r v ↦ by ext g; simp [map_smul] }
  have hΦ_bound : ∀ v : FreeLocallyConvexSpace.zeroSubspace X, ‖Φ_lin v‖ ≤ 1 * p_d v := by
    intro v
    rw [one_mul, pi_norm_le_iff_of_nonneg (apply_nonneg _ _)]
    intro g
    rw [Real.norm_eq_abs]
    exact FreeLocallyConvexSpace.abs_evalFun_le_arensEellsSeminorm
      hd.toIsPseudoMetric (hs_lip g g.2) v
  let Φ : p_d.LocalCompletion →L[ℝ] (s → ℝ) := p_d.localCompletionLift Φ_lin 1 hΦ_bound
  have hΦ_bdd : Bornology.IsBounded (Φ '' (T '' Metric.closedBall 0 1)) :=
    Φ.lipschitzWith.isBounded_image (T.lipschitzWith.isBounded_image Metric.isBounded_closedBall)
  obtain ⟨t_fin, ht_finite, ht_cov⟩ :=
    Metric.totallyBounded_iff.mp (hΦ_bdd.isCompact_closure.totallyBounded.subset subset_closure)
      (ε / 8) (by positivity)
  let t' : Set (s → ℝ) :=
    {y ∈ t_fin | (Metric.ball y (ε / 8) ∩ (Φ '' (T '' Metric.closedBall 0 1))).Nonempty}
  have ht'_finite : t'.Finite := ht_finite.subset fun _ hy ↦ hy.1
  have _ : Finite t' := ht'_finite.to_subtype
  have hex_z : ∀ y : t', ∃ z ∈ Metric.closedBall (0 : p_sqrt.LocalCompletion) 1,
      Φ (T z) ∈ Metric.ball y.1 (ε / 8) := by
    rintro ⟨y, -, hy_ne⟩
    rcases hy_ne with ⟨_, hy_ball, _, ⟨z, hz_ball, rfl⟩, rfl⟩
    exact ⟨z, hz_ball, hy_ball⟩
  choose z_pick hz_mem hz_ball using hex_z
  refine ⟨Set.range (fun y : t' ↦ T (z_pick y)), Set.finite_range _, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hΦTz : Φ (T z) ∈ Φ '' (T '' Metric.closedBall 0 1) := ⟨T z, ⟨z, hz, rfl⟩, rfl⟩
  obtain ⟨y₀, hy₀_fin, hΦ_dist⟩ := Set.mem_iUnion₂.mp (ht_cov hΦTz)
  let hy₀' : t' := ⟨y₀, hy₀_fin, ⟨Φ (T z), hΦ_dist, hΦTz⟩⟩
  let z₀ : p_sqrt.LocalCompletion := z_pick hy₀'
  have hz₀_ball : z₀ ∈ Metric.closedBall (0 : p_sqrt.LocalCompletion) 1 := hz_mem hy₀'
  have hT_opNorm : ‖T‖ ≤ C := Seminorm.norm_localLinking_le hC
  let δ : ℝ := ε / (8 * ((C : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨v, hpv, hzv⟩ := exists_unit_approx_localCompletion p_sqrt hz hδ
  obtain ⟨v₀, hpv₀, hz₀v₀⟩ := exists_unit_approx_localCompletion p_sqrt hz₀_ball hδ
  have hTz_Tv : ‖T z - T (p_sqrt.toLocalCompletion v)‖ < ε / 8 := by
    rw [← map_sub]
    calc ‖T (z - p_sqrt.toLocalCompletion v)‖ ≤ ‖T‖ * ‖z - p_sqrt.toLocalCompletion v‖ :=
          T.le_opNorm _
      _ ≤ (C : ℝ) * ‖z - p_sqrt.toLocalCompletion v‖ :=
          mul_le_mul_of_nonneg_right hT_opNorm (norm_nonneg _)
      _ ≤ ((C : ℝ) + 1) * ‖z - p_sqrt.toLocalCompletion v‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < ((C : ℝ) + 1) * δ := mul_lt_mul_of_pos_left hzv (by positivity)
      _ = ε / 8 := by dsimp only [δ]; field_simp
  have hTz₀_Tv₀ : ‖T z₀ - T (p_sqrt.toLocalCompletion v₀)‖ < ε / 8 := by
    rw [← map_sub]
    calc ‖T (z₀ - p_sqrt.toLocalCompletion v₀)‖ ≤ ‖T‖ * ‖z₀ - p_sqrt.toLocalCompletion v₀‖ :=
          T.le_opNorm _
      _ ≤ (C : ℝ) * ‖z₀ - p_sqrt.toLocalCompletion v₀‖ :=
          mul_le_mul_of_nonneg_right hT_opNorm (norm_nonneg _)
      _ ≤ ((C : ℝ) + 1) * ‖z₀ - p_sqrt.toLocalCompletion v₀‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < ((C : ℝ) + 1) * δ := mul_lt_mul_of_pos_left hz₀v₀ (by positivity)
      _ = ε / 8 := by dsimp only [δ]; field_simp
  have hΦ_lip : ∀ w₁ w₂ : p_d.LocalCompletion, ‖Φ w₁ - Φ w₂‖ ≤ ‖w₁ - w₂‖ := fun w₁ w₂ ↦ by
    rw [← map_sub]
    have h := p_d.norm_localCompletionLift_apply_le Φ_lin 1 hΦ_bound (w₁ - w₂)
    rwa [one_mul] at h
  have hΦ_vv₀ : ‖Φ_lin (v - v₀)‖ < ε / 2 := by
    have hΦ_eq_v : Φ (T (p_sqrt.toLocalCompletion v)) = Φ_lin v := by
      simp only [T, Φ, Seminorm.localLinking_apply_toLocalCompletion,
        Seminorm.localCompletionLift_apply_toLocalCompletion]
    have hΦ_eq_v₀ : Φ (T (p_sqrt.toLocalCompletion v₀)) = Φ_lin v₀ := by
      simp only [T, Φ, Seminorm.localLinking_apply_toLocalCompletion,
        Seminorm.localCompletionLift_apply_toLocalCompletion]
    rw [map_sub, ← hΦ_eq_v, ← hΦ_eq_v₀]
    have h1 : ‖Φ (T (p_sqrt.toLocalCompletion v)) - Φ (T z)‖ < ε / 8 :=
      (hΦ_lip _ _).trans_lt (by rw [norm_sub_rev]; exact hTz_Tv)
    have h2 : ‖Φ (T z) - Φ (T z₀)‖ < ε / 4 := by
      have h2b : dist y₀ (Φ (T z₀)) < ε / 8 := by rw [dist_comm]; exact hz_ball hy₀'
      calc ‖Φ (T z) - Φ (T z₀)‖ = dist (Φ (T z)) (Φ (T z₀)) := (dist_eq_norm _ _).symm
        _ ≤ dist (Φ (T z)) y₀ + dist y₀ (Φ (T z₀)) := dist_triangle _ _ _
        _ < ε / 8 + ε / 8 := add_lt_add hΦ_dist h2b
        _ = ε / 4 := by ring
    have h3 : ‖Φ (T z₀) - Φ (T (p_sqrt.toLocalCompletion v₀))‖ < ε / 8 :=
      (hΦ_lip _ _).trans_lt hTz₀_Tv₀
    calc ‖Φ (T (p_sqrt.toLocalCompletion v)) - Φ (T (p_sqrt.toLocalCompletion v₀))‖ ≤
          ‖Φ (T (p_sqrt.toLocalCompletion v)) - Φ (T z)‖ +
            ‖Φ (T z) - Φ (T (p_sqrt.toLocalCompletion v₀))‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ‖Φ (T (p_sqrt.toLocalCompletion v)) - Φ (T z)‖ +
            (‖Φ (T z) - Φ (T z₀)‖ + ‖Φ (T z₀) - Φ (T (p_sqrt.toLocalCompletion v₀))‖) :=
          add_le_add_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) _
      _ < ε / 8 + (ε / 4 + ε / 8) := add_lt_add h1 (add_lt_add h2 h3)
      _ = ε / 2 := by ring
  let w_half : FreeLocallyConvexSpace.zeroSubspace X := (1 / 2 : ℝ) • (v - v₀)
  have hpw_half : p_sqrt w_half ≤ 1 := by
    rw [map_smul_eq_mul, Real.norm_of_nonneg (by positivity)]
    calc (1 / 2 : ℝ) * p_sqrt (v - v₀) ≤ (1 / 2 : ℝ) * (p_sqrt v + p_sqrt v₀) :=
          mul_le_mul_of_nonneg_left (map_sub_le_add p_sqrt v v₀) (by positivity)
      _ ≤ (1 / 2 : ℝ) * (1 + 1) := mul_le_mul_of_nonneg_left (add_le_add hpv hpv₀) (by positivity)
      _ = 1 := by ring
  have hpd_half := hs_bound w_half hpw_half
  have hpd_diff : p_d (v - v₀) ≤ ‖Φ_lin (v - v₀)‖ + ε / 4 := by
    have h2w : v - v₀ = (2 : ℝ) • w_half := by dsimp only [w_half]; rw [smul_smul]; norm_num
    conv_lhs => rw [h2w]
    rw [map_smul_eq_mul, Real.norm_of_nonneg (by positivity)]
    have hsup_eq :
        (2 : ℝ) * (s.sup' hs_ne fun g ↦
          |FreeLocallyConvexSpace.evalFun (g : BoundedContinuousFunction X ℝ)
            (w_half : FreeLocallyConvexSpace X)|) =
          s.sup' hs_ne fun g ↦
            |FreeLocallyConvexSpace.evalFun (g : BoundedContinuousFunction X ℝ)
              ((v - v₀ : FreeLocallyConvexSpace.zeroSubspace X) : FreeLocallyConvexSpace X)| := by
      rw [h2w]
      have hterm : ∀ g ∈ s,
          (2 : ℝ) *
            |FreeLocallyConvexSpace.evalFun (g : BoundedContinuousFunction X ℝ)
              (w_half : FreeLocallyConvexSpace X)| =
          |FreeLocallyConvexSpace.evalFun (g : BoundedContinuousFunction X ℝ)
            (((2 : ℝ) • w_half : FreeLocallyConvexSpace.zeroSubspace X) :
              FreeLocallyConvexSpace X)| := fun g _ ↦ by
        simp only [Submodule.coe_smul, map_smul, smul_eq_mul, abs_mul,
          abs_of_pos (by positivity : (0 : ℝ) < 2)]
      refine le_antisymm ?_ ?_
      · have hle : s.sup' hs_ne (fun g ↦
            |FreeLocallyConvexSpace.evalFun (g : BoundedContinuousFunction X ℝ)
              (w_half : FreeLocallyConvexSpace X)|) ≤
            (1 / 2 : ℝ) * (s.sup' hs_ne fun g' ↦
              |FreeLocallyConvexSpace.evalFun (g' : BoundedContinuousFunction X ℝ)
                (((2 : ℝ) • w_half : FreeLocallyConvexSpace.zeroSubspace X) :
                  FreeLocallyConvexSpace X)|) := by
          rw [Finset.sup'_le_iff]
          intro g hg
          have h1 := Finset.le_sup' (fun g' ↦
            |FreeLocallyConvexSpace.evalFun (g' : BoundedContinuousFunction X ℝ)
              (((2 : ℝ) • w_half : FreeLocallyConvexSpace.zeroSubspace X) :
                FreeLocallyConvexSpace X)|) hg
          rw [← hterm g hg] at h1
          linarith
        linarith
      · rw [Finset.sup'_le_iff]
        intro g hg; rw [← hterm g hg]
        exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun g' ↦
          |FreeLocallyConvexSpace.evalFun (g' : BoundedContinuousFunction X ℝ)
            (w_half : FreeLocallyConvexSpace X)|) hg) (by positivity)
    have hsup_le_norm :
        (s.sup' hs_ne fun g ↦
          |FreeLocallyConvexSpace.evalFun (g : BoundedContinuousFunction X ℝ)
            ((v - v₀ : FreeLocallyConvexSpace.zeroSubspace X) : FreeLocallyConvexSpace X)|) ≤
          ‖Φ_lin (v - v₀)‖ := by
      rw [Finset.sup'_le_iff]
      intro g hg
      have hcomp :
          |FreeLocallyConvexSpace.evalFun (g : BoundedContinuousFunction X ℝ)
            ((v - v₀ : FreeLocallyConvexSpace.zeroSubspace X) : FreeLocallyConvexSpace X)| =
            ‖Φ_lin (v - v₀) ⟨g, hg⟩‖ := by simp [Φ_lin, Real.norm_eq_abs]
      rw [hcomp]
      exact norm_le_pi_norm (Φ_lin (v - v₀)) ⟨g, hg⟩
    calc (2 : ℝ) * p_d w_half ≤
          (2 : ℝ) * ((s.sup' hs_ne fun g ↦
            |FreeLocallyConvexSpace.evalFun (g : BoundedContinuousFunction X ℝ)
              (w_half : FreeLocallyConvexSpace X)|) + ε / 8) :=
        mul_le_mul_of_nonneg_left hpd_half (by positivity)
      _ = (2 : ℝ) * (s.sup' hs_ne fun g ↦
            |FreeLocallyConvexSpace.evalFun (g : BoundedContinuousFunction X ℝ)
              (w_half : FreeLocallyConvexSpace X)|) + ε / 4 := by ring
      _ = (s.sup' hs_ne fun g ↦
            |FreeLocallyConvexSpace.evalFun (g : BoundedContinuousFunction X ℝ)
              ((v - v₀ : FreeLocallyConvexSpace.zeroSubspace X) : FreeLocallyConvexSpace X)|) +
            ε / 4 := by rw [hsup_eq]
      _ ≤ ‖Φ_lin (v - v₀)‖ + ε / 4 := add_le_add_left hsup_le_norm _
  have hTv_Tv₀ :
      ‖T (p_sqrt.toLocalCompletion v) - T (p_sqrt.toLocalCompletion v₀)‖ < 3 * ε / 4 := by
    have heq_pd : ‖T (p_sqrt.toLocalCompletion v) - T (p_sqrt.toLocalCompletion v₀)‖ =
        p_d (v - v₀) := by
      simp only [T, Seminorm.localLinking_apply_toLocalCompletion, ← map_sub,
        p_d.norm_toLocalCompletion]
    rw [heq_pd]; linarith
  refine Set.mem_iUnion₂.mpr ⟨T z₀, ⟨hy₀', rfl⟩, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  calc ‖T z - T z₀‖ ≤
        ‖T z - T (p_sqrt.toLocalCompletion v)‖ +
          ‖T (p_sqrt.toLocalCompletion v) - T z₀‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖T z - T (p_sqrt.toLocalCompletion v)‖ +
          (‖T (p_sqrt.toLocalCompletion v) - T (p_sqrt.toLocalCompletion v₀)‖ +
            ‖T (p_sqrt.toLocalCompletion v₀) - T z₀‖) :=
        add_le_add_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) _
    _ < ε / 8 + (3 * ε / 4 + ε / 8) :=
        add_lt_add hTz_Tv (add_lt_add hTv_Tv₀ (by rw [norm_sub_rev]; exact hTz₀_Tv₀))
    _ = ε := by ring

private theorem isSchwartzSpace_freeLcs_of_compactSpace (X : Type u) [TopologicalSpace X]
    [CompactSpace X] : IsSchwartzSpace ℝ (FreeLocallyConvexSpace X) := by
  rw [isSchwartzSpace_iff_forall_clm_isCompactOperator]
  intro B _ _ _ T
  by_cases hX : IsEmpty X
  · rw [isCompactOperator_iff_exists_mem_nhds_image_subset_compact]
    refine ⟨Set.univ, Filter.univ_mem, {0}, isCompact_singleton, ?_⟩
    rintro _ ⟨w, _, rfl⟩
    have hw : w = 0 := Subsingleton.elim w 0
    simp [hw]
  · rw [not_isEmpty_iff] at hX
    obtain ⟨x₀⟩ := hX
    let ι₀ : FreeLocallyConvexSpace.zeroSubspace X →L[ℝ] FreeLocallyConvexSpace X :=
      (FreeLocallyConvexSpace.zeroSubspace X).subtypeL
    let T₀ : FreeLocallyConvexSpace.zeroSubspace X →L[ℝ] B := T.comp ι₀
    let T₁ : ℝ →L[ℝ] B :=
      T.comp ((ContinuousLinearMap.id ℝ ℝ).smulRight (FreeLocallyConvexSpace.of x₀))
    have hsplit : T =
        T₀.comp (FreeLocallyConvexSpace.projZeroSubspace x₀) +
          T₁.comp (FreeLocallyConvexSpace.augmentation X) := by
      ext w
      simp only [add_apply, ContinuousLinearMap.comp_apply, T₀, T₁, ι₀,
        Submodule.coe_subtypeL, Submodule.coe_subtype, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply, ← map_add, FreeLocallyConvexSpace.projZeroSubspace_apply,
        sub_add_cancel]
    have hT₁_comp : IsCompactOperator T₁ :=
      (LinearMap.HasFiniteRange.of_finite_dom (f := (T₁ : ℝ →ₗ[ℝ] B))).isCompactOperator
    let q : Seminorm ℝ (FreeLocallyConvexSpace.zeroSubspace X) :=
      (normSeminorm ℝ B).comp T₀.toLinearMap
    have hq_cont : Continuous q := continuous_norm.comp T₀.continuous
    obtain ⟨d, hqd⟩ := FreeLocallyConvexSpace.seminorm_le_arensEellsSeminorm_of_continuous q hq_cont
    let p_d := FreeLocallyConvexSpace.arensEellsSeminorm
      d.dist d.isContinuousPseudoMetric.toIsPseudoMetric
    let p_sqrt := FreeLocallyConvexSpace.arensEellsSeminorm
      (fun x y ↦ Real.sqrt (d.dist x y)) d.isContinuousPseudoMetric.sqrt.toIsPseudoMetric
    obtain ⟨M, _, hM⟩ := exists_nonneg_bound_of_isContinuousPseudoMetric d.isContinuousPseudoMetric
    let C : ℝ≥0 := ⟨Real.sqrt M, Real.sqrt_nonneg M⟩
    have hC : p_d ≤ C • p_sqrt := by
      refine FreeLocallyConvexSpace.arensEellsSeminorm_le_smul_of_le
        d.isContinuousPseudoMetric.toIsPseudoMetric
        d.isContinuousPseudoMetric.sqrt.toIsPseudoMetric fun x y ↦ ?_
      have hd_nonneg : 0 ≤ d.dist x y := d.isContinuousPseudoMetric.nonneg x y
      calc d.dist x y = Real.sqrt (d.dist x y) * Real.sqrt (d.dist x y) :=
            (Real.mul_self_sqrt hd_nonneg).symm
        _ ≤ Real.sqrt M * Real.sqrt (d.dist x y) :=
            mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hM x y)) (Real.sqrt_nonneg _)
    have hT₀_bound : ∀ v : FreeLocallyConvexSpace.zeroSubspace X, ‖T₀ v‖ ≤ 1 * p_d v := by
      intro v
      simpa [q, Seminorm.comp_apply, coe_normSeminorm] using hqd v
    let T_lift : p_d.LocalCompletion →L[ℝ] B := p_d.localCompletionLift T₀.toLinearMap 1 hT₀_bound
    let ι_sqrt : FreeLocallyConvexSpace.zeroSubspace X →L[ℝ] p_sqrt.LocalCompletion :=
      ⟨p_sqrt.toLocalCompletion, p_sqrt.continuous_toLocalCompletion
        (FreeLocallyConvexSpace.continuous_arensEellsSeminorm d.isContinuousPseudoMetric.sqrt)⟩
    have hT₀_eq : (T₀ : FreeLocallyConvexSpace.zeroSubspace X → B) =
        T_lift ∘ (Seminorm.localLinking hC ∘ ι_sqrt) := by
      ext v
      simp only [Function.comp_apply, ι_sqrt, ContinuousLinearMap.coe_mk',
        Seminorm.localLinking_apply_toLocalCompletion]
      exact (p_d.localCompletionLift_apply_toLocalCompletion T₀.toLinearMap 1 hT₀_bound v).symm
    have hT₀_comp : IsCompactOperator T₀ := by
      rw [hT₀_eq]
      exact ((isCompactOperator_arensEells_sqrt_to_dist d.isContinuousPseudoMetric hC).comp_clm
        ι_sqrt).clm_comp T_lift
    rw [hsplit]
    exact (hT₀_comp.comp_clm (FreeLocallyConvexSpace.projZeroSubspace x₀)).add
      (hT₁_comp.comp_clm (FreeLocallyConvexSpace.augmentation X))

private theorem isSchwartzSpace_freeLcs_of_isQuotientMap_sigma
    {Y : ℕ → Type u} [∀ n, TopologicalSpace (Y n)]
    (hY : ∀ n, IsSchwartzSpace ℝ (FreeLocallyConvexSpace (Y n)))
    {X : Type u} [TopologicalSpace X] {q : (Σ n : ℕ, Y n) → X} (hq : IsQuotientMap q) :
    IsSchwartzSpace ℝ (FreeLocallyConvexSpace X) := by
  let f : ∀ n : ℕ, FreeLocallyConvexSpace (Y n) →ₗ[ℝ] FreeLocallyConvexSpace (Σ n : ℕ, Y n) :=
    fun n ↦ (FreeLocallyConvexSpace.map ⟨Sigma.mk n, continuous_sigmaMk⟩).toLinearMap
  have hspan : (⨆ n : ℕ, LinearMap.range (f n)) = ⊤ := by
    rw [eq_top_iff, ← FreeLocallyConvexSpace.span_range_of, Submodule.span_le]
    rintro _ ⟨⟨n, y⟩, rfl⟩
    refine Submodule.mem_iSup_of_mem n ⟨FreeLocallyConvexSpace.of y, ?_⟩
    simp [f, FreeLocallyConvexSpace.map_of]
  have hS_schwartz : IsSchwartzSpace ℝ (FreeLocallyConvexSpace (Σ n : ℕ, Y n)) := by
    have hfin := IsSchwartzSpace.of_finalLocallyConvexTopology_nat f hspan
    have htop := FreeLocallyConvexSpace.topologicalSpace_sigma_eq_finalLocallyConvexTopology Y
    rw [← htop] at hfin
    exact hfin
  let q_map : C(Σ n : ℕ, Y n, X) := ⟨q, hq.continuous⟩
  exact IsSchwartzSpace.of_isOpenMap_surjective (FreeLocallyConvexSpace.map q_map)
    (FreeLocallyConvexSpace.isOpenMap_map hq)

private theorem isSchwartzSpace_freeLcs_of_locallyCompact_sigmaCompact
    (X : Type u) [TopologicalSpace X] [LocallyCompactSpace X] [SigmaCompactSpace X] :
    IsSchwartzSpace ℝ (FreeLocallyConvexSpace X) := by
  have : TopologicalSpace.IsKOmegaSpace X :=
    TopologicalSpace.IsKOmegaSpace.of_locallyCompact_sigmaCompact
  obtain ⟨K, hK_comp, hq⟩ := TopologicalSpace.isQuotientMap_sigma_of_isKOmegaSpace (X := X)
  refine isSchwartzSpace_freeLcs_of_isQuotientMap_sigma (Y := fun n ↦ K n) (fun n ↦ ?_) hq
  have : CompactSpace (K n) := isCompact_iff_compactSpace.mp (hK_comp n)
  exact isSchwartzSpace_freeLcs_of_compactSpace (K n)

private theorem isSchwartzGroup_freeAbelianTopologicalGroup_of_discreteTopology
    (D : Type u) [TopologicalSpace D] [DiscreteTopology D] :
    IsSchwartzGroup (FreeAbelianTopologicalGroup D) := by
  have : DiscreteTopology (FreeAbelianTopologicalGroup D) :=
    ⟨le_bot_iff.mp <| FreeAbelianTopologicalGroup.topologicalSpace_le ⊥
      (⊥ : AddGroupTopology (FreeAbelianTopologicalGroup D)).toIsTopologicalAddGroup
      (continuous_def.mpr fun _ _ ↦ isOpen_discrete _)⟩
  exact IsSchwartzGroup.of_discreteTopology

private theorem isSchwartzGroup_freeAbelianTopologicalGroup_of_isSchwartzSpace_freeLcs
    (Y : Type u) [TopologicalSpace Y] [IsSchwartzSpace ℝ (FreeLocallyConvexSpace Y)] :
    IsSchwartzGroup (FreeAbelianTopologicalGroup Y) := by
  have hL : IsSchwartzGroup (FreeLocallyConvexSpace Y) := IsSchwartzGroup.of_isSchwartzSpace
  exact IsSchwartzGroup.of_isInducing (FreeLocallyConvexSpace.toFreeLcs Y)
    (FreeLocallyConvexSpace.isEmbedding_toFreeLcs Y).isInducing

/-! ### Characterization of Schwartz `A(X)` (Theorem 4.3 and Corollary 4.6) -/

/-- Theorem 4.3: for a first-countable paracompact Tychonoff space `X`,
`A(X)` is a Schwartz group if and only if `X` is locally compact and its set `X^{(1)}` of
non-isolated points is `σ`-compact.
Source correspondence: `main.tex`, Section 4, Theorem 4.3. -/
theorem isSchwartzGroup_freeAbelianTopologicalGroup_iff_of_firstCountable_paracompact
    {X : Type u} [TopologicalSpace X] [T35Space X] [FirstCountableTopology X]
    [ParacompactSpace X] :
    IsSchwartzGroup (FreeAbelianTopologicalGroup X) ↔
      LocallyCompactSpace X ∧ IsSigmaCompact {x : X | ¬ IsOpen ({x} : Set X)} := by
  constructor
  · intro hSch
    have hlc : LocallyCompactSpace X := by
      rw [TopologicalSpace.locallyCompactSpace_iff_not_exists_isClosedEmbedding_metricFan]
      rintro ⟨f, hf⟩
      have hsub_sch : IsSchwartzGroup (FreeAbelianTopologicalGroup (Set.range f)) :=
        IsSchwartzGroup.of_isInducing
          (FreeAbelianTopologicalGroup.map ⟨(Subtype.val : Set.range f → X),
            continuous_subtype_val⟩)
          (FreeAbelianTopologicalGroup.isEmbedding_map_subtype_of_isClosed_paracompact
            hf.isClosed_range).isInducing
      have hfan_sch : IsSchwartzGroup (FreeAbelianTopologicalGroup TopologicalSpace.MetricFan) :=
        @IsSchwartzGroup.of_continuousAddEquiv _ _ _ _ _ _ hsub_sch
          (FreeAbelianTopologicalGroup.congr hf.toHomeomorph)
      exact not_isSchwartzGroup_freeAbelianTopologicalGroup_metricFan hfan_sch
    let X₁ : Set X := {x : X | ¬ IsOpen ({x} : Set X)}
    have hX₁_closed : IsClosed X₁ := TopologicalSpace.isClosed_setOf_not_isOpen_singleton X
    have hX₁_lc : LocallyCompactSpace X₁ := hX₁_closed.locallyCompactSpace
    have hX₁_para : ParacompactSpace X₁ :=
      hX₁_closed.isClosedEmbedding_subtypeVal.paracompactSpace
    have hX₁_sigma : SigmaCompactSpace X₁ := by
      open TopologicalSpace in
      refine sigmaCompactSpace_of_locallyCompact_paracompact_of_countable_closed_discrete
        fun W₁ hW₁_closed hW₁_disc ↦ ?_
      by_contra hW₁_not_cnt
      let W : Set X := Subtype.val '' W₁
      have hW_closed : IsClosed W :=
        hX₁_closed.isClosedEmbedding_subtypeVal.isClosedMap W₁ hW₁_closed
      have hW_not_cnt : ¬ W.Countable := fun hcnt ↦
        hW₁_not_cnt ((hcnt.preimage Subtype.val_injective).mono (Set.subset_preimage_image _ _))
      have hW_cnt_false : ¬ Countable W := fun _ ↦ hW_not_cnt (Set.to_countable W)
      have hW_disc : DiscreteTopology W := by
        let eW : W₁ ≃ₜ W :=
          { toFun := fun y ↦ ⟨y.1.1, ⟨y.1, y.2, rfl⟩⟩
            invFun := fun z ↦ ⟨Classical.choose z.2, (Classical.choose_spec z.2).1⟩
            left_inv := fun y ↦ Subtype.ext
              (Subtype.ext (Classical.choose_spec (⟨y.1, y.2, rfl⟩ : y.1.1 ∈ W)).2)
            right_inv := fun z ↦ Subtype.ext (Classical.choose_spec z.2).2
            continuous_toFun := Continuous.subtype_mk
              (continuous_subtype_val.comp continuous_subtype_val) _
            continuous_invFun := by
              refine Continuous.subtype_mk ?_ _
              rw [Topology.IsInducing.subtypeVal.continuous_iff]
              have hcomp : (Subtype.val ∘ fun z : W ↦ Classical.choose z.2) =
                  (Subtype.val : W → X) := funext fun z ↦ (Classical.choose_spec z.2).2
              rw [hcomp]
              exact continuous_subtype_val }
        exact eW.discreteTopology
      have hW_noniso : ∀ w ∈ W, ¬ IsOpen ({w} : Set X) := by
        rintro _ ⟨y, _, rfl⟩
        exact y.2
      obtain ⟨e, he⟩ :=
        TopologicalSpace.exists_isClosedEmbedding_onePoint_nat_prod_of_nonisolated_closed_discrete
          hW_noniso hW_closed hW_disc
      have hsub_sch : IsSchwartzGroup (FreeAbelianTopologicalGroup (Set.range e)) :=
        IsSchwartzGroup.of_isInducing
          (FreeAbelianTopologicalGroup.map ⟨(Subtype.val : Set.range e → X),
            continuous_subtype_val⟩)
          (FreeAbelianTopologicalGroup.isEmbedding_map_subtype_of_isClosed_paracompact
            he.isClosed_range).isInducing
      have hprod_sch : IsSchwartzGroup (FreeAbelianTopologicalGroup (OnePoint ℕ × W)) :=
        @IsSchwartzGroup.of_continuousAddEquiv _ _ _ _ _ _ hsub_sch
          (FreeAbelianTopologicalGroup.congr he.toHomeomorph)
      exact not_isSchwartzGroup_freeAbelianTopologicalGroup_onePoint_nat_prod hW_cnt_false hprod_sch
    exact ⟨hlc, isSigmaCompact_iff_sigmaCompactSpace.mpr hX₁_sigma⟩
  · rintro ⟨hlc, hσ⟩
    obtain ⟨D, Y, hdisj, huniv, hD_clopen, hY_clopen, -, hD_disc, hY_lc, hY_sigma⟩ :=
      TopologicalSpace.exists_clopen_decomp_isolated_sigmaCompact hσ
    have hD_sch : IsSchwartzGroup (FreeAbelianTopologicalGroup D) :=
      isSchwartzGroup_freeAbelianTopologicalGroup_of_discreteTopology D
    have hY_lcs_sch : IsSchwartzSpace ℝ (FreeLocallyConvexSpace Y) :=
      isSchwartzSpace_freeLcs_of_locallyCompact_sigmaCompact Y
    have hY_sch : IsSchwartzGroup (FreeAbelianTopologicalGroup Y) :=
      isSchwartzGroup_freeAbelianTopologicalGroup_of_isSchwartzSpace_freeLcs Y
    have hprod_sch :
        IsSchwartzGroup (FreeAbelianTopologicalGroup D × FreeAbelianTopologicalGroup Y) :=
      IsSchwartzGroup.prod
    exact @IsSchwartzGroup.of_continuousAddEquiv _ _ _ _ _ _ hprod_sch
      (FreeAbelianTopologicalGroup.clopenEquivProd hdisj huniv hD_clopen hY_clopen)

/-- Corollary 4.6: for a metrizable space `X`, `A(X)` is a Schwartz group if
and only if `X` can be represented as a disjoint union of two clopen subsets `D` and `Y` where `D`
consists of isolated points of `X` and `Y` is locally compact and second-countable.
Source correspondence: `main.tex`, Section 4, Corollary 4.6. -/
theorem isSchwartzGroup_freeAbelianTopologicalGroup_iff_of_metrizableSpace
    {X : Type u} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] :
    IsSchwartzGroup (FreeAbelianTopologicalGroup X) ↔
      ∃ D Y : Set X, Disjoint D Y ∧ D ∪ Y = Set.univ ∧ IsClopen D ∧ IsClopen Y ∧
        (∀ x ∈ D, IsOpen ({x} : Set X)) ∧ LocallyCompactSpace Y ∧ SecondCountableTopology Y := by
  constructor
  · intro hSch
    obtain ⟨_, hσ⟩ :=
      isSchwartzGroup_freeAbelianTopologicalGroup_iff_of_firstCountable_paracompact.mp hSch
    obtain ⟨D, Y, hdisj, huniv, hD_clopen, hY_clopen, hD_iso, -, hY_lc, hY_sigma⟩ :=
      TopologicalSpace.exists_clopen_decomp_isolated_sigmaCompact hσ
    have hY_sc : SecondCountableTopology Y :=
      TopologicalSpace.secondCountableTopology_of_sigmaCompactSpace_of_metrizableSpace
    exact ⟨D, Y, hdisj, huniv, hD_clopen, hY_clopen, hD_iso, hY_lc, hY_sc⟩
  · rintro ⟨D, Y, hdisj, huniv, hD_clopen, hY_clopen, hD_iso, hY_lc, hY_sc⟩
    have hY_sigma : SigmaCompactSpace Y :=
      (TopologicalSpace.locallyCompact_sigmaCompact_iff_secondCountable_of_metrizable.mpr
        ⟨hY_lc, hY_sc⟩).2
    have hlc : LocallyCompactSpace X := by
      refine ⟨fun x r hr ↦ ?_⟩
      rcases Set.mem_union x D Y |>.mp (huniv ▸ Set.mem_univ x) with hxD | hxY
      · refine ⟨{x}, ?_, Set.singleton_subset_iff.mpr (mem_of_mem_nhds hr), isCompact_singleton⟩
        exact (hD_iso x hxD).mem_nhds rfl
      · have hrY : Subtype.val ⁻¹' r ∈ 𝓝 (⟨x, hxY⟩ : Y) :=
          continuous_subtype_val.continuousAt.preimage_mem_nhds hr
        obtain ⟨K, hK_nhds, hKr, hK_comp⟩ := hY_lc.local_compact_nhds ⟨x, hxY⟩ _ hrY
        refine ⟨Subtype.val '' K, ?_, Set.image_subset_iff.mpr hKr,
          hK_comp.image continuous_subtype_val⟩
        have hopen_Y : IsOpenMap (Subtype.val : Y → X) := IsOpen.isOpenMap_subtype_val hY_clopen.2
        have himg_nhds : Subtype.val '' K ∈ 𝓝 x := by
          simpa using hopen_Y.image_mem_nhds hK_nhds
        exact himg_nhds
    let X₁ : Set X := {x : X | ¬ IsOpen ({x} : Set X)}
    have hX₁_sub_Y : X₁ ⊆ Y := fun x hx ↦ by
      rcases Set.mem_union x D Y |>.mp (huniv ▸ Set.mem_univ x) with hxD | hxY
      · exact False.elim (hx (hD_iso x hxD))
      · exact hxY
    have hX₁_pre_closed : IsClosed (Subtype.val ⁻¹' X₁ : Set Y) :=
      (TopologicalSpace.isClosed_setOf_not_isOpen_singleton X).preimage continuous_subtype_val
    have hX₁_pre_sigma : IsSigmaCompact (Subtype.val ⁻¹' X₁ : Set Y) := by
      obtain ⟨K, hK_comp, hK_cov⟩ := @SigmaCompactSpace.exists_compact_covering Y _ hY_sigma
      refine ⟨fun n ↦ K n ∩ (Subtype.val ⁻¹' X₁),
        fun n ↦ (hK_comp n).inter_right hX₁_pre_closed, ?_⟩
      rw [← Set.iUnion_inter, hK_cov, Set.univ_inter]
    have hX₁_sigma : IsSigmaCompact X₁ := by
      have heq : X₁ = Subtype.val '' (Subtype.val ⁻¹' X₁ : Set Y) :=
        (Set.image_preimage_eq_of_subset (by simpa using hX₁_sub_Y)).symm
      rw [heq]
      exact hX₁_pre_sigma.image continuous_subtype_val
    exact isSchwartzGroup_freeAbelianTopologicalGroup_iff_of_firstCountable_paracompact.mpr
      ⟨hlc, hX₁_sigma⟩

/-! ### `QS`-Pseudocompact Spaces and `[0, ω_1)` (Theorem 4.8, Corollary 4.9, Example 4.10) -/

/-- Theorem 4.8: if `X` is a `QS`-pseudocompact space, then `L(X)` is a Schwartz
locally convex space.
Source correspondence: `main.tex`, Section 4, Theorem 4.8. -/
theorem isSchwartzSpace_freeLcs_of_isQSPseudocompact
    {X : Type u} [TopologicalSpace X] (hQS : IsQSPseudocompact X) :
    IsSchwartzSpace ℝ (FreeLocallyConvexSpace X) := by
  rw [isQSPseudocompact_def] at hQS
  obtain ⟨Y, instY, hY_props, q, hq⟩ := hQS
  refine isSchwartzSpace_freeLcs_of_isQuotientMap_sigma (Y := Y) (fun n ↦ ?_) hq
  let _ : TopologicalSpace (Y n) := instY n
  have _ : T35Space (Y n) := (hY_props n).1
  have _ : TopologicalSpace.IsPseudocompact (Y n) := (hY_props n).2
  have _ : IsSchwartzSpace ℝ (FreeLocallyConvexSpace (StoneCech (Y n))) :=
    isSchwartzSpace_freeLcs_of_compactSpace (StoneCech (Y n))
  exact IsSchwartzSpace.of_isEmbedding (FreeLocallyConvexSpace.toStoneCech (Y n))
    FreeLocallyConvexSpace.isEmbedding_toStoneCech_of_isPseudocompact

/-- Corollary 4.9: if `X = D ⊕ Y` is the free sum of a discrete space `D` and a
`QS`-pseudocompact space `Y`, then `A(X)` is a Schwartz group.
Source correspondence: `main.tex`, Section 4, Corollary 4.9. -/
theorem isSchwartzGroup_freeAbelianTopologicalGroup_sum_discrete_isQSPseudocompact
    {D : Type u} {Y : Type v} [TopologicalSpace D] [DiscreteTopology D]
    [TopologicalSpace Y] (hY : IsQSPseudocompact Y) :
    IsSchwartzGroup (FreeAbelianTopologicalGroup (D ⊕ Y)) := by
  have hD_sch : IsSchwartzGroup (FreeAbelianTopologicalGroup D) :=
    isSchwartzGroup_freeAbelianTopologicalGroup_of_discreteTopology D
  have _ : IsSchwartzSpace ℝ (FreeLocallyConvexSpace Y) :=
    isSchwartzSpace_freeLcs_of_isQSPseudocompact hY
  have hY_sch : IsSchwartzGroup (FreeAbelianTopologicalGroup Y) :=
    isSchwartzGroup_freeAbelianTopologicalGroup_of_isSchwartzSpace_freeLcs Y
  have hprod_sch :
      IsSchwartzGroup (FreeAbelianTopologicalGroup D × FreeAbelianTopologicalGroup Y) :=
    IsSchwartzGroup.prod
  exact @IsSchwartzGroup.of_continuousAddEquiv _ _ _ _ _ _ hprod_sch
    (FreeAbelianTopologicalGroup.sumEquiv D Y)

/-- Example 4.10 (`\label{omega_1}`, topological properties): the ordinal space `[0, ω_1)`
(`TopologicalSpace.FirstUncountableOrdinal`) is first-countable, locally compact, and pseudocompact,
while neither `σ`-compact nor paracompact.
Source correspondence: `main.tex`, Section 4, Example 4.10. -/
theorem firstUncountableOrdinal_topological_properties :
    FirstCountableTopology TopologicalSpace.FirstUncountableOrdinal ∧
      LocallyCompactSpace TopologicalSpace.FirstUncountableOrdinal ∧
      TopologicalSpace.IsPseudocompact TopologicalSpace.FirstUncountableOrdinal ∧
      ¬ SigmaCompactSpace TopologicalSpace.FirstUncountableOrdinal ∧
      ¬ ParacompactSpace TopologicalSpace.FirstUncountableOrdinal :=
  TopologicalSpace.firstUncountableOrdinal_properties

/-- Example 4.10 (`\label{omega_1}`, `QS`-pseudocompactness): the ordinal space `[0, ω_1)`
(`TopologicalSpace.FirstUncountableOrdinal`) is `QS`-pseudocompact.
Source correspondence: `main.tex`, Section 4, Example 4.10. -/
theorem isQSPseudocompact_firstUncountableOrdinal :
    IsQSPseudocompact TopologicalSpace.FirstUncountableOrdinal := by
  rw [isQSPseudocompact_def]
  have _ : T4Space TopologicalSpace.FirstUncountableOrdinal :=
    TopologicalSpace.t4Space_firstUncountableOrdinal
  refine ⟨fun _ : ℕ ↦ TopologicalSpace.FirstUncountableOrdinal, fun _ ↦ inferInstance,
    fun _ ↦ ⟨inferInstance, TopologicalSpace.isPseudocompact_firstUncountableOrdinal⟩,
    Sigma.snd, ?_⟩
  refine IsOpenMap.isQuotientMap (fun U hU ↦ ?_)
    (continuous_sigma_iff.mpr fun _ ↦ continuous_id) (fun x ↦ ⟨⟨0, x⟩, rfl⟩)
  have heq : (Sigma.snd '' U : Set TopologicalSpace.FirstUncountableOrdinal) =
      ⋃ n : ℕ, (Sigma.mk n) ⁻¹' U := by
    ext x
    simp
  rw [heq]
  exact isOpen_iUnion fun n ↦ hU.preimage continuous_sigmaMk

/-- Example 4.10 (`\label{omega_1}`, Schwartz property): the free locally convex space
`L([0, ω_1))` on the ordinal space `[0, ω_1)` (`TopologicalSpace.FirstUncountableOrdinal`) is a
Schwartz locally convex space.
Source correspondence: `main.tex`, Section 4, Example 4.10. -/
theorem isSchwartzSpace_freeLcs_firstUncountableOrdinal :
    IsSchwartzSpace ℝ (FreeLocallyConvexSpace TopologicalSpace.FirstUncountableOrdinal) :=
  isSchwartzSpace_freeLcs_of_isQSPseudocompact isQSPseudocompact_firstUncountableOrdinal

end Papers.arxiv_2106_13413
