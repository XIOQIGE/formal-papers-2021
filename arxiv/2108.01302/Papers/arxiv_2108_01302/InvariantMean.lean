module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John T. Griesmer, "Bohr Neighborhoods in
   Generalized Difference Sets", arXiv:2108.01302, https://arxiv.org/abs/2108.01302, DOI:
   https://doi.org/10.37236/10622. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Amenable.DayFixedPoint
public import PaperLib.GroupTheory.Amenable.DiscreteMean
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Papers.arxiv_2108_01302.FolnerDensity

import Mathlib.Analysis.Convex.KreinMilman
import TauCeti.Algebra.BigOperators.Finset.LayerCake.Real

/-!
# Invariant Means, Extreme Invariant Means, and the Ergodic Mean Identity

This module formalizes translation-invariant means on `ℓ^∞(G)` via `lp.DiscreteMean G` and
`Semigroup.IsLeftInvariantMean (S := Multiplicative G)`, weak-* compactness, Følner-limit
extensions, the dual characterization of upper Banach density `d*(A)`, Krein–Milman attainment by
extreme invariant means, and Scholium 4.4 (`ergodicMean_eq_mul`) from
`BohrNhoodsGeneralDiffs.tex`.

## Main declarations

- `lInftyIndicator`, `lInftyTranslate`, `map_lInftyTranslate_of_isLeftInvariantMean`,
  `IsExtremeInvariantMean`, `lInftyMeanConv`
- `exists_invariantMean_extending_folnerLimit`, `apply_indicator_le_folnerUpperBanachDensity`,
  `exists_invariantMean_apply_indicator_eq`, `folnerUpperBanachDensity_eq_sSup_invariantMean`,
  `isExtremeInvariantMean_iff_mem_extremePoints`,
  `exists_isExtremeInvariantMean_apply_indicator_eq`, `ergodicMean_eq_mul`

## Source correspondence

- `BohrNhoodsGeneralDiffs.tex`: lines 284–293
  (`\label{eqn:ErgodicMean}`).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Finset Set
open scoped BigOperators ENNReal Pointwise symmDiff Topology

namespace Papers.arxiv_2108_01302

private lemma folnerDensityRatio_nonneg {G : Type*} (F : ℕ → Finset G) (A : Set G) (n : ℕ) :
    0 ≤ ((((F n : Set G) ∩ A).ncard : ℝ) / ((F n).card : ℝ)) := by positivity

private lemma folnerDensityRatio_le_one {G : Type*} (F : ℕ → Finset G) (A : Set G) (n : ℕ) :
    ((((F n : Set G) ∩ A).ncard : ℝ) / ((F n).card : ℝ)) ≤ 1 := by
  by_cases h0 : (F n).card = 0
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))]
    have hle : ((F n : Set G) ∩ A).ncard ≤ (F n).card := by
      simpa [Set.ncard_coe_finset] using Set.ncard_le_ncard Set.inter_subset_left (F n).finite_toSet
    exact_mod_cast hle

private lemma isBoundedUnder_folnerDensityRatio {G : Type*} (F : ℕ → Finset G) (A : Set G) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n ↦ ((((F n : Set G) ∩ A).ncard : ℝ) / ((F n).card : ℝ))) :=
  Filter.isBoundedUnder_of ⟨1, folnerDensityRatio_le_one F A⟩

private lemma isCoboundedUnder_folnerDensityRatio {G : Type*} (F : ℕ → Finset G) (A : Set G) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun n ↦ ((((F n : Set G) ∩ A).ncard : ℝ) / ((F n).card : ℝ))) :=
  Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
    (Filter.Eventually.of_forall (folnerDensityRatio_nonneg F A))

/-! ### 3. Invariant means, extreme invariant means, and the ergodic mean identity -/

section lInftyIndicator
variable {G : Type*}

/-- The indicator function `1_A ∈ ℓ^∞(G)` of a subset `A ⊆ G`. -/
abbrev lInftyIndicator (A : Set G) : lp (fun _ : G ↦ ℝ) ⊤ :=
  lp.DiscreteMean.indicatorInfty A

/-- Definitional unfolding of `lInftyIndicator`. -/
theorem lInftyIndicator_def (A : Set G) : (lInftyIndicator A : G → ℝ) = A.indicator 1 :=
  lp.DiscreteMean.indicatorInfty_def A

/-- Pointwise evaluation of `lInftyIndicator`. -/
theorem lInftyIndicator_apply (A : Set G) (g : G) : lInftyIndicator A g = A.indicator 1 g :=
  lp.DiscreteMean.indicatorInfty_apply A g

end lInftyIndicator

section lInftyTranslate
variable {G : Type*} [AddCommGroup G]

/-- Translation of `φ ∈ ℓ^∞(G)` by `t : G`, sending `g ↦ φ (g + t)`. -/
def lInftyTranslate (t : G) (φ : lp (fun _ : G ↦ ℝ) ⊤) : lp (fun _ : G ↦ ℝ) ⊤ :=
  ⟨fun g ↦ φ (g + t), memℓp_infty ⟨‖φ‖, by
    rintro _ ⟨g, rfl⟩; exact lp.norm_apply_le_norm ENNReal.top_ne_zero φ (g + t)⟩⟩

/-- Definitional unfolding of `lInftyTranslate`. -/
theorem lInftyTranslate_def (t : G) (φ : lp (fun _ : G ↦ ℝ) ⊤) :
    (lInftyTranslate t φ : G → ℝ) = fun g ↦ φ (g + t) := by rfl

@[simp, grind =]
theorem lInftyTranslate_apply (t : G) (φ : lp (fun _ : G ↦ ℝ) ⊤) (g : G) :
    lInftyTranslate t φ g = φ (g + t) := by rfl

@[simp] theorem lInftyTranslate_zero (φ : lp (fun _ : G ↦ ℝ) ⊤) : lInftyTranslate 0 φ = φ := by
  ext g; simp

theorem lInftyTranslate_add (s t : G) (φ : lp (fun _ : G ↦ ℝ) ⊤) :
    lInftyTranslate s (lInftyTranslate t φ) = lInftyTranslate (s + t) φ := by
  ext g; simp [add_assoc]

@[simp] theorem lInftyTranslate_one (t : G) : lInftyTranslate t (1 : lp (fun _ : G ↦ ℝ) ⊤) = 1 := by
  ext g; simp

private lemma norm_lInftyTranslate_le (t : G) (φ : lp (fun _ : G ↦ ℝ) ⊤) :
    ‖lInftyTranslate t φ‖ ≤ ‖φ‖ :=
  lp.norm_le_of_forall_le (norm_nonneg φ) fun g ↦
    lp.norm_apply_le_norm ENNReal.top_ne_zero φ (g + t)

/-- Translation of `1_A` by `t` equals `1_{(-t) +ᵥ A}`. -/
theorem lInftyTranslate_indicator (t : G) (A : Set G) :
    lInftyTranslate t (lInftyIndicator A) = lInftyIndicator ((-t) +ᵥ A) := by
  ext g; simp only [lInftyTranslate_apply, lInftyIndicator_apply]
  have hiff : g + t ∈ A ↔ g ∈ (-t) +ᵥ A := by
    rw [Set.mem_vadd_set]
    exact ⟨fun h ↦ ⟨g + t, h, by rw [vadd_eq_add]; abel⟩,
      fun ⟨y, hy, hyg⟩ ↦ (by rw [← hyg, vadd_eq_add]; abel : g + t = y) ▸ hy⟩
  by_cases h : g + t ∈ A
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.mp h)]; rfl
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hiff.mpr h)]

private lemma compRightInfty_multiplicative_mul_eq
    (s : Multiplicative G) (φ : lp (fun _ : Multiplicative G ↦ ℝ) ⊤) :
    lp.compRightInfty (s * ·) φ = lInftyTranslate (Multiplicative.toAdd s) φ := by
  let φ₀ : lp (fun _ : G ↦ ℝ) ⊤ := φ
  refine lp.ext (funext fun g ↦ ?_)
  change lp.compRightInfty (s * ·) φ g =
    lInftyTranslate (Multiplicative.toAdd s) φ₀ (Multiplicative.toAdd g)
  rw [lp.compRightInfty_apply, lInftyTranslate_apply]
  change φ (s * g) = φ (Multiplicative.ofAdd (Multiplicative.toAdd g + Multiplicative.toAdd s))
  rw [← ofAdd_toAdd (s * g), toAdd_mul, add_comm]

/-- A left-invariant discrete mean on `Multiplicative G` is invariant under `lInftyTranslate`. -/
theorem map_lInftyTranslate_of_isLeftInvariantMean {m : lp.DiscreteMean G}
    (hm : Semigroup.IsLeftInvariantMean (S := Multiplicative G) m)
    (t : G) (φ : lp (fun _ : G ↦ ℝ) ⊤) :
    m (lInftyTranslate t φ) = m φ := by
  let m' : lp.DiscreteMean (Multiplicative G) := m
  let φ' : lp (fun _ : Multiplicative G ↦ ℝ) ⊤ := φ
  have hm' : Semigroup.IsLeftInvariantMean m' := hm
  have hinv := DFunLike.congr_fun
    (Semigroup.isLeftInvariantMean_iff.mp hm' (Multiplicative.ofAdd t)) φ'
  rwa [lp.DiscreteMean.map_apply, compRightInfty_multiplicative_mul_eq, toAdd_ofAdd] at hinv

private lemma isLeftInvariantMean_of_map_translate {m : lp.DiscreteMean G}
    (htr : ∀ (t : G) (φ : lp (fun _ : G ↦ ℝ) ⊤), m (lInftyTranslate t φ) = m φ) :
    Semigroup.IsLeftInvariantMean (S := Multiplicative G) m := by
  let m' : lp.DiscreteMean (Multiplicative G) := m
  change Semigroup.IsLeftInvariantMean m'
  rw [Semigroup.isLeftInvariantMean_iff]
  intro s
  ext φ
  rw [lp.DiscreteMean.map_apply, compRightInfty_multiplicative_mul_eq]
  exact htr (Multiplicative.toAdd s) φ

end lInftyTranslate

section MeanTheorems

variable {G : Type*} [AddCommGroup G]

private lemma isCompact_invariantMean_toWeakDual :
    IsCompact (lp.DiscreteMean.toWeakDual ''
      {η : lp.DiscreteMean G | Semigroup.IsLeftInvariantMean (S := Multiplicative G) η}) := by
  have heq :
      (lp.DiscreteMean.toWeakDual ''
        {η : lp.DiscreteMean G | Semigroup.IsLeftInvariantMean (S := Multiplicative G) η}) =
        Set.range (lp.DiscreteMean.toWeakDual (X := G)) ∩
          ⋂ (t : G) (φ : lp (fun _ : G ↦ ℝ) ⊤), {w | w (lInftyTranslate t φ) = w φ} := by
    ext w
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_range, Set.mem_iInter]
    refine ⟨?_, fun ⟨⟨η, hη_eq⟩, htr⟩ ↦ ⟨η, ?_, hη_eq⟩⟩
    · rintro ⟨η, hη, rfl⟩
      refine ⟨⟨η, rfl⟩, fun t φ ↦ ?_⟩
      simp only [lp.DiscreteMean.toWeakDual_apply, map_lInftyTranslate_of_isLeftInvariantMean hη]
    · refine isLeftInvariantMean_of_map_translate fun t φ ↦ ?_
      simpa only [← hη_eq, lp.DiscreteMean.toWeakDual_apply] using htr t φ
  rw [heq]
  refine lp.DiscreteMean.isCompact_range_toWeakDual.inter_right ?_
  exact isClosed_iInter fun t ↦ isClosed_iInter fun φ ↦
    isClosed_eq (WeakDual.eval_continuous (lInftyTranslate t φ)) (WeakDual.eval_continuous φ)

/-- For every Følner sequence `F` in `G`, there exists a left-invariant discrete mean `η` on
`ℓ^∞(G)` whose value at `φ` agrees with `lim_{n → ∞} |F n|⁻¹ ∑_{g ∈ F n} φ(g)` whenever that
limit exists. -/
theorem exists_invariantMean_extending_folnerLimit {F : ℕ → Finset G} (hF : IsFolnerSeq F) :
    ∃ η : lp.DiscreteMean G, Semigroup.IsLeftInvariantMean (S := Multiplicative G) η ∧
      ∀ (φ : lp (fun _ : G ↦ ℝ) ⊤) (L : ℝ),
        Filter.Tendsto (fun n ↦ (((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, φ g)) Filter.atTop (nhds L) →
        η φ = L := by
  classical
  let ms : ℕ → lp.DiscreteMean G := fun n ↦ lp.DiscreteMean.finsetUniform (hF.nonempty n)
  let msM : ℕ → lp.DiscreteMean (Multiplicative G) := ms
  have htend : ∀ (s : Multiplicative G) (φ : lp (fun _ : Multiplicative G ↦ ℝ) ⊤),
      Filter.Tendsto (fun n ↦ (msM n).map (s * ·) φ - (msM n).map id φ) Filter.atTop (nhds 0) := by
    intro s φ
    let t : G := Multiplicative.toAdd s
    let φ₀ : lp (fun _ : G ↦ ℝ) ⊤ := φ
    obtain ⟨_, hF_symm⟩ := isFolnerSeq_iff_finset_symmDiff.mp hF
    have hdom : Filter.Tendsto
        (fun n ↦ ‖φ₀‖ * ((((F n) ∆ (t +ᵥ F n)).card : ℝ) / ((F n).card : ℝ)))
        Filter.atTop (nhds 0) := by simpa using (hF_symm t).const_mul ‖φ₀‖
    refine squeeze_zero_norm (fun n ↦ ?_) hdom
    rw [Real.norm_eq_abs]
    have hdiff_eq : (msM n).map (s * ·) φ - (msM n).map id φ =
        ((F n).card : ℝ)⁻¹ * ((∑ x ∈ t +ᵥ F n, φ₀ x) - ∑ x ∈ F n, φ₀ x) := by
      rw [lp.DiscreteMean.map_apply, lp.DiscreteMean.map_id, compRightInfty_multiplicative_mul_eq]
      change ms n (lInftyTranslate t φ₀) - ms n φ₀ = _
      simp only [ms, lp.DiscreteMean.finsetUniform_apply, ← mul_sub]
      congr 2
      have hmap : t +ᵥ F n = (F n).map ⟨(· + t), add_left_injective t⟩ := by
        ext x; simp [Finset.mem_vadd_finset, vadd_eq_add, add_comm t]
      rw [hmap, Finset.sum_map]
      rfl
    rw [hdiff_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
      ← Finset.sum_sdiff_sub_sum_sdiff]
    have hb (S : Finset G) : |∑ x ∈ S, φ₀ x| ≤ ‖φ₀‖ * (S.card : ℝ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun x _ ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero φ₀ x).trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]))
    have hdiff_le : |(∑ x ∈ (t +ᵥ F n) \ F n, φ₀ x) - ∑ x ∈ F n \ (t +ᵥ F n), φ₀ x| ≤
        ‖φ₀‖ * (((F n) ∆ (t +ᵥ F n)).card : ℝ) :=
      ((abs_sub _ _).trans (add_le_add (hb _) (hb _))).trans_eq (by
        rw [← mul_add, add_comm (((t +ᵥ F n) \ F n).card : ℝ), ← Nat.cast_add,
          ← Finset.card_union_of_disjoint disjoint_sdiff_sdiff, ← symmDiff_def])
    exact (mul_le_mul_of_nonneg_left hdiff_le (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq
      (by ring)
  obtain ⟨η, hη_cl, hη_inv⟩ := lp.DiscreteMean.exists_mapClusterPt_map_eq (l := Filter.atTop) htend
  refine ⟨η, Semigroup.isLeftInvariantMean_iff.mpr fun s ↦ by
    simpa [lp.DiscreteMean.map_id] using hη_inv s, fun φ L hlim ↦ ?_⟩
  let η' : lp.DiscreteMean G := η
  have hcl := MapClusterPt.continuousAt_comp (continuous_eval_const φ).continuousAt
    (hη_cl : MapClusterPt η' Filter.atTop ms)
  have hlim' : Filter.Tendsto (fun n ↦ ms n φ) Filter.atTop (nhds L) := by
    simpa only [ms, lp.DiscreteMean.finsetUniform_apply] using hlim
  exact eq_of_nhds_neBot (ClusterPt.mono hcl hlim').neBot

private lemma exists_invariantMean_apply_indicator_eq_folnerUpperDensity
    {F : ℕ → Finset G} (hF : IsFolnerSeq F) (A : Set G) :
    ∃ η : lp.DiscreteMean G,
      Semigroup.IsLeftInvariantMean (S := Multiplicative G) η ∧
      η (lInftyIndicator A) = folnerUpperDensity F A := by
  classical
  let u : ℕ → ℝ := fun n ↦ ((((F n : Set G) ∩ A).ncard : ℝ) / ((F n).card : ℝ))
  let L : ℝ := folnerUpperDensity F A
  have hLu : Filter.limsup u Filter.atTop = L := (folnerUpperDensity_def F A).symm
  have hstep : ∀ (m N : ℕ), ∃ n ≥ N, |u n - L| < 1 / (m + 1 : ℝ) := fun m N ↦ by
    have hpos : (0 : ℝ) < 1 / (m + 1 : ℝ) := by positivity
    have hfreq := Filter.frequently_lt_of_lt_limsup (isCoboundedUnder_folnerDensityRatio F A)
      (show L - 1 / (m + 1 : ℝ) < Filter.limsup u Filter.atTop by rw [hLu]; linarith)
    have hev := Filter.eventually_lt_of_limsup_lt
      (show Filter.limsup u Filter.atTop < L + 1 / (m + 1 : ℝ) by rw [hLu]; linarith)
      (isBoundedUnder_folnerDensityRatio F A)
    obtain ⟨n, hn1, hn2, hnN⟩ :=
      (hfreq.and_eventually (hev.and (Filter.eventually_ge_atTop N))).exists
    exact ⟨n, hnN, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose nxt hnxt_ge hnxt_lt using hstep
  let k : ℕ → ℕ := Nat.rec (nxt 0 0) (fun m prev ↦ nxt (m + 1) (prev + 1))
  have hk_mono : StrictMono k := strictMono_nat_of_lt_succ fun m ↦
    Nat.lt_of_succ_le (hnxt_ge (m + 1) (k m + 1))
  have hk_lt : ∀ m, |u (k m) - L| < 1 / (m + 1 : ℝ) := by
    rintro (_ | m); · exact hnxt_lt 0 0
    exact hnxt_lt (m + 1) (k m + 1)
  have hulim : Filter.Tendsto (u ∘ k) Filter.atTop (nhds L) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun m ↦ (hk_lt m).le) tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨η, hη_inv, hη⟩ :=
    exists_invariantMean_extending_folnerLimit (hF.comp_tendsto hk_mono.tendsto_atTop)
  refine ⟨η, hη_inv, hη (lInftyIndicator A) L (hulim.congr fun m ↦ ?_)⟩
  have hset : (F (k m) : Set G) ∩ A = (((F (k m)).filter (· ∈ A) : Finset G) : Set G) := by
    ext g; simp
  dsimp [u]; rw [hset, Set.ncard_coe_finset, div_eq_inv_mul]
  simp [Set.indicator_apply, Finset.sum_boole]

private lemma zero_mem_closure_convexHull_translateAndEvalVec [DecidableEq G]
    {η : lp.DiscreteMean G} (hη : Semigroup.IsLeftInvariantMean (S := Multiplicative G) η)
    (K : Finset G) (A : Set G) :
    (0 : (K → lp (fun _ : G ↦ ℝ) 1) × ℝ) ∈ closure (convexHull ℝ (Set.range fun x : G ↦
      ((fun g : K ↦ lp.single 1 ((g : G) + x) (1 : ℝ) - lp.single 1 x (1 : ℝ)),
        lInftyIndicator A x - η (lInftyIndicator A)))) := by
  by_contra h0
  obtain ⟨Λ, u, hΛ0, hΛ⟩ :=
    geometric_hahn_banach_point_closed (convex_convexHull ℝ _).closure isClosed_closure h0
  rw [map_zero] at hΛ0
  let singleK (g : K) (y : G) : K → lp (fun _ : G ↦ ℝ) 1 := Pi.single g (lp.single 1 y (1 : ℝ))
  let r : ℝ := Λ (0, 1)
  let f : K → G → ℝ := fun g y ↦ Λ (singleK g y, 0)
  have hf_bound (g : K) (y : G) : ‖f g y‖ ≤ ‖Λ‖ := by
    have hnorm : ‖singleK g y‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k ↦ by
      by_cases hk : k = g <;> simp [singleK, hk, lp.norm_single zero_lt_one]
    have hpnorm : ‖(singleK g y, (0 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def, hnorm]
    exact (Λ.le_opNorm _).trans ((mul_le_mul_of_nonneg_left hpnorm (norm_nonneg Λ)).trans_eq
      (mul_one _))
  let F (g : K) : lp (fun _ : G ↦ ℝ) ⊤ :=
    ⟨f g, memℓp_infty ⟨‖Λ‖, by rintro _ ⟨y, rfl⟩; exact hf_bound g y⟩⟩
  let α : ℝ := η (lInftyIndicator A)
  let Ψ : lp (fun _ : G ↦ ℝ) ⊤ :=
    (∑ g : K, (lInftyTranslate (g : G) (F g) - F g)) + r • (lInftyIndicator A - α • 1)
  have hΨ_eq (x : G) :
      Λ ((fun g : K ↦ lp.single 1 ((g : G) + x) 1 - lp.single 1 x 1), lInftyIndicator A x - α) =
        Ψ x := by
    let target : K → lp (fun _ : G ↦ ℝ) 1 :=
      fun g : K ↦ lp.single 1 ((g : G) + x) (1 : ℝ) - lp.single 1 x (1 : ℝ)
    have hfst : target = ∑ g : K, (singleK g (x + (g : G)) - singleK g x) := by
      funext g; rw [Finset.sum_apply]
      have hterm : ∀ k : K, (singleK k (x + (k : G)) - singleK k x) g =
          Pi.single (M := fun _ : K ↦ lp (fun _ : G ↦ ℝ) 1) k (target k) g := fun k ↦ by
        by_cases hkg : g = k <;> simp [singleK, target, hkg, add_comm x]
      simp_rw [hterm]; rw [← Finset.sum_apply, Finset.univ_sum_single]
    have hprod : ((∑ g : K, (singleK g (x + (g : G)) - singleK g x)), lInftyIndicator A x - α) =
        (∑ g : K, ((singleK g (x + (g : G)), (0 : ℝ)) - (singleK g x, (0 : ℝ)))) +
          (lInftyIndicator A x - α) • ((0 : K → lp (fun _ : G ↦ ℝ) 1), (1 : ℝ)) := by
      ext1 <;> simp [Prod.fst_sum, Prod.snd_sum]
    change Λ (target, lInftyIndicator A x - α) = Ψ x
    rw [hfst, hprod, map_add, map_sum, map_smul, smul_eq_mul]
    simp only [map_sub, Ψ, lp.coeFn_add, lp.coeFn_sum, lp.coeFn_sub, lp.coeFn_smul,
      lp.infty_coeFn_one, Pi.add_apply, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply,
      Pi.one_apply, smul_eq_mul, mul_one, lInftyTranslate_apply, F, f, r]
    ring
  have hη0 : η Ψ = 0 := by
    simp only [Ψ, α, map_add, map_sum, map_sub, map_smul, η.map_const, smul_eq_mul,
      map_lInftyTranslate_of_isLeftInvariantMean hη, sub_self, Finset.sum_const_zero, zero_add,
      mul_zero]
  have hu_le : u ≤ η Ψ := η.le_apply_of_forall_le fun x ↦ by
    rw [← hΨ_eq x]; exact (hΛ _ (subset_closure (subset_convexHull ℝ _ ⟨x, rfl⟩))).le
  linarith

private lemma exists_finset_folner_and_density_ge
    {η : lp.DiscreteMean G} (hη : Semigroup.IsLeftInvariantMean (S := Multiplicative G) η)
    (K : Finset G) (A : Set G) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset G, S.Nonempty ∧
      (∀ g ∈ K, ((((S : Set G) ∆ (g +ᵥ (S : Set G))).ncard : ℝ)) < ε * (S.card : ℝ)) ∧
      (η (lInftyIndicator A) - ε) * (S.card : ℝ) ≤ (((S : Set G) ∩ A).ncard : ℝ) := by
  classical
  let α : ℝ := η (lInftyIndicator A)
  have hα0 : 0 ≤ α := η.apply_nonneg (lp.DiscreteMean.indicatorInfty_nonneg A)
  let ε' : ℝ := min ε 1
  have hε'pos : 0 < ε' := lt_min hε zero_lt_one
  have hε'le1 : ε' ≤ 1 := min_le_right ε 1
  have hε'le : ε' ≤ ε := min_le_left ε 1
  let δ : ℝ := ε' ^ 2 / 4
  have hδ : 0 < δ := by positivity
  let v (x : G) : (K → lp (fun _ : G ↦ ℝ) 1) × ℝ :=
    (fun g : K ↦ lp.single 1 ((g : G) + x) 1 - lp.single 1 x 1, lInftyIndicator A x - α)
  obtain ⟨c, hc, hcδ⟩ := Metric.mem_closure_iff.mp
    (zero_mem_closure_convexHull_translateAndEvalVec hη K A)
    (δ / ((K.card : ℝ) + 1)) (by positivity)
  rw [dist_zero_left] at hcδ; rw [convexHull_range_eq_exists_affineCombination] at hc
  obtain ⟨s, u, hu0, hu1, rfl⟩ := hc
  rw [affineCombination_eq_linear_combination _ _ _ hu1] at hcδ
  let p (y : G) : ℝ := if y ∈ s then u y else 0
  have hp0 (y : G) : 0 ≤ p y := by by_cases hy : y ∈ s <;> simp [p, hy, hu0]
  have hp_out (y : G) (hy : y ∉ s) : p y = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hy
  have hpsum : (∑ y ∈ s, p y) = 1 :=
    (Finset.sum_congr rfl fun y hy ↦ by simp [p, hy]).trans hu1
  have hcomp_fst (g : K) :
      ⇑(((∑ x ∈ s, u x • v x).1) g) = fun y ↦ p (-(g : G) + y) - p y := by
    ext y; rw [Prod.fst_sum, Finset.sum_apply, lp.coeFn_sum, Finset.sum_apply]
    simp only [v, Prod.smul_fst, Pi.smul_apply, lp.coeFn_smul, lp.coeFn_sub, lp.coeFn_single,
      Pi.sub_apply, Pi.single_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, mul_ite,
      mul_one, mul_zero, p]
    congr 1
    · have hiff : ∀ x, y = (g : G) + x ↔ -(g : G) + y = x := fun x ↦
        ⟨fun h ↦ by rw [h, neg_add_cancel_left], fun h ↦ by rw [← h, add_neg_cancel_left]⟩
      simp only [hiff, Finset.sum_ite_eq]
    · simp only [Finset.sum_ite_eq]
  have hnorm_fst (g : K) :
      (∑ y ∈ s ∪ ((g : G) +ᵥ s), |p (-(g : G) + y) - p y|) ≤ ‖(∑ x ∈ s, u x • v x).1‖ := by
    refine le_of_eq_of_le ?_ (norm_le_pi_norm _ g)
    rw [lp.norm_eq_tsum_rpow (by simp), hcomp_fst g]; simp only [ENNReal.toReal_one,
      Real.rpow_one, one_div, inv_one, Real.norm_eq_abs]
    refine (tsum_eq_sum fun y hy ↦ ?_).symm
    have h1 : p (-(g : G) + y) = 0 := hp_out _ fun hmem ↦ hy <| Finset.mem_union_right _
      (Finset.mem_vadd_finset.mpr ⟨-(g : G) + y, hmem, by rw [vadd_eq_add, add_neg_cancel_left]⟩)
    have h2 : p y = 0 := hp_out y fun hmem ↦ hy (Finset.mem_union_left _ hmem)
    simp [h1, h2]
  have hbdry : (∑ g ∈ K, ∑ y ∈ s ∪ (g +ᵥ s), |p ((-g) + y) - p y|) < δ := by
    calc (∑ g ∈ K, ∑ y ∈ s ∪ (g +ᵥ s), |p ((-g) + y) - p y|)
        = ∑ g : K, ∑ y ∈ s ∪ ((g : G) +ᵥ s), |p (-(g : G) + y) - p y| :=
          (Finset.sum_coe_sort K _).symm
      _ ≤ ∑ _g : K, ‖(∑ x ∈ s, u x • v x).1‖ := Finset.sum_le_sum fun g _ ↦ hnorm_fst g
      _ = (K.card : ℝ) * ‖(∑ x ∈ s, u x • v x).1‖ := by simp
      _ ≤ (K.card : ℝ) * (δ / ((K.card : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left ((norm_fst_le _).trans hcδ.le) (Nat.cast_nonneg _)
      _ < δ := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; linarith
  have hcomp_snd : (∑ x ∈ s, u x • v x).2 = (∑ y ∈ s, p y * lInftyIndicator A y) - α := by
    rw [Prod.snd_sum]
    simp only [v, Prod.smul_snd, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hu1, one_mul]
    congr 1; exact Finset.sum_congr rfl fun x hx ↦ by simp [p, hx]
  have hsnd_lt : |(∑ y ∈ s, p y * lInftyIndicator A y) - α| < δ :=
    (by rw [hcomp_snd, Real.norm_eq_abs] : _ = ‖(∑ x ∈ s, u x • v x).2‖).trans_lt
      ((norm_snd_le _).trans_lt (hcδ.trans_le
        (div_le_self hδ.le (le_add_of_nonneg_left (Nat.cast_nonneg _)))))
  have heval : α - δ < ∑ y ∈ s, p y * lInftyIndicator A y := by linarith [(abs_lt.mp hsnd_lt).1]
  obtain ⟨w, hw, hws, hwe⟩ := (insert 0 (s.image p)).exists_finsupp_sum_ite_lt_eq fun a ha ↦ by
    rcases Finset.mem_insert.mp ha with rfl | ha; · exact le_rfl
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha; exact hp0 x
  have hrep (x : G) : w.sum (fun t c ↦ if t < p x then c else 0) = p x := hwe _ <| by
    by_cases hx : x ∈ s
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx)
    · simp [hp_out x hx]
  let St (t : ℝ) : Finset G := s.filter (fun x ↦ t < p x)
  have hcake_mass : (∑ x ∈ s, p x) = ∑ t ∈ w.support, w t * ((St t).card : ℝ) := by
    rw [Finset.sum_congr rfl fun x _ ↦ (hrep x).symm]; simp only [Finsupp.sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ ↦ by simp [St, Finset.sum_ite, mul_comm]
  have hcake_eval : (∑ x ∈ s, p x * lInftyIndicator A x) =
      ∑ t ∈ w.support, w t * ((((St t : Set G) ∩ A).ncard : ℝ)) := by
    rw [Finset.sum_congr rfl fun x _ ↦ by rw [← hrep x]]
    simp only [Finsupp.sum, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hset : (St t : Set G) ∩ A = (((St t).filter (· ∈ A) : Finset G) : Set G) := by ext x; simp
    rw [hset, Set.ncard_coe_finset]
    have hterm : ∀ x ∈ s, (if t < p x then w t else 0) * lInftyIndicator A x =
        if x ∈ (St t).filter (· ∈ A) then w t else 0 := fun x hx ↦ by
      by_cases h1 : t < p x <;> by_cases h2 : x ∈ A <;> simp [St, hx, h1, h2]
    have hsub : (St t).filter (· ∈ A) ⊆ s :=
      (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr hsub]
    simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcake_bdry (g : G) : (∑ x ∈ s ∪ (g +ᵥ s), |p ((-g) + x) - p x|) =
      ∑ t ∈ w.support, w t * (((St t) ∆ (g +ᵥ St t)).card : ℝ) := by
    let U : Finset G := s ∪ (g +ᵥ s)
    have hlevel (t : ℝ) (ht : 0 ≤ t) (x : G) : x ∈ St t ↔ t < p x :=
      ⟨fun h ↦ (Finset.mem_filter.mp h).2, fun h ↦ Finset.mem_filter.mpr
        ⟨by by_contra hxs; exact (ht.trans_lt h).ne' (hp_out x hxs), h⟩⟩
    have hbdry_t (t : ℝ) (ht : 0 ≤ t) :
        (∑ x ∈ U, |(if t < p ((-g) + x) then (1 : ℝ) else 0) - (if t < p x then (1 : ℝ) else 0)|) =
          (((St t) ∆ (g +ᵥ St t)).card : ℝ) := by
      let B : Finset G := (St t) ∆ (g +ᵥ St t)
      have hBU : B ⊆ U := symmDiff_subset_union.trans (Finset.union_subset
        ((Finset.filter_subset _ _).trans Finset.subset_union_left)
        ((Finset.vadd_finset_subset_vadd_finset (Finset.filter_subset _ _)).trans
          Finset.subset_union_right))
      have hg_iff (x : G) : x ∈ g +ᵥ St t ↔ t < p ((-g) + x) := by
        rw [Finset.mem_vadd_finset]
        exact ⟨fun ⟨y, hy, hyx⟩ ↦ (by rw [← hyx, vadd_eq_add, neg_add_cancel_left] :
            y = (-g) + x) ▸ (hlevel t ht y).mp hy,
          fun h ↦ ⟨(-g) + x, (hlevel t ht _).mpr h, by rw [vadd_eq_add, add_neg_cancel_left]⟩⟩
      have hind (x : G) : |(if t < p ((-g) + x) then (1 : ℝ) else 0) -
          (if t < p x then (1 : ℝ) else 0)| = if x ∈ B then 1 else 0 := by
        by_cases h1 : t < p ((-g) + x) <;> by_cases h2 : t < p x <;>
          simp [B, Finset.mem_symmDiff, hg_iff, hlevel t ht, h1, h2]
      simp_rw [hind]
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hBU]
    rw [Finset.sum_congr rfl fun x _ ↦ by rw [← hrep ((-g) + x), ← hrep x, w.abs_sum_ite_lt_sub hw]]
    simp only [Finsupp.sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t ht ↦ by rw [← Finset.mul_sum, hbdry_t t (hws t ht).1]
  let Lval (t : ℝ) : ℝ := ((((St t : Set G) ∩ A).ncard : ℝ)) -
    (2 / ε') * (∑ g ∈ K, (((St t) ∆ (g +ᵥ St t)).card : ℝ)) - (α - ε') * ((St t).card : ℝ)
  have hsum_L : 0 < ∑ t ∈ w.support, w t * Lval t := by
    have hid : (∑ t ∈ w.support, w t * Lval t) = (∑ x ∈ s, p x * lInftyIndicator A x) -
        (2 / ε') * (∑ g ∈ K, ∑ x ∈ s ∪ (g +ᵥ s), |p ((-g) + x) - p x|) -
        (α - ε') * (∑ x ∈ s, p x) := by
      rw [hcake_eval, hcake_mass]
      have hbdry_sum : (∑ g ∈ K, ∑ x ∈ s ∪ (g +ᵥ s), |p ((-g) + x) - p x|) =
          ∑ t ∈ w.support, w t * (∑ g ∈ K, (((St t) ∆ (g +ᵥ St t)).card : ℝ)) := by
        simp_rw [hcake_bdry]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun t _ ↦ (Finset.mul_sum _ _ _).symm
      rw [hbdry_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t _ ↦ by dsimp [Lval]; ring
    rw [hid, hpsum, mul_one]
    have h2δ : (2 / ε') * (∑ g ∈ K, ∑ x ∈ s ∪ (g +ᵥ s), |p ((-g) + x) - p x|) < (2 / ε') * δ :=
      mul_lt_mul_of_pos_left hbdry (by positivity)
    have h2δ_eq : (2 / ε') * δ = ε' / 2 := by dsimp [δ]; field_simp; ring
    have hδ_le : δ ≤ ε' / 4 := by dsimp [δ]; nlinarith
    linarith
  obtain ⟨t, _, ht_pos⟩ : ∃ t ∈ w.support, 0 < w t * Lval t := by
    by_contra hall; push Not at hall; exact hsum_L.not_ge (Finset.sum_nonpos hall)
  have hL_pos : 0 < Lval t := by
    by_contra hle; push Not at hle
    exact ht_pos.not_ge (mul_nonpos_of_nonneg_of_nonpos (hw t) hle)
  have hSt_ne : (St t).Nonempty := by
    by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [Lval, hne] at hL_pos
  refine ⟨St t, hSt_ne, fun g hg ↦ ?_, ?_⟩
  · rw [← Finset.coe_vadd_finset, ← Finset.coe_symmDiff, Set.ncard_coe_finset]
    have hcard_inter : (((St t : Set G) ∩ A).ncard : ℝ) ≤ ((St t).card : ℝ) := by
      have hle : ((St t : Set G) ∩ A).ncard ≤ (St t).card := by
        simpa [Set.ncard_coe_finset] using
          Set.ncard_le_ncard Set.inter_subset_left (St t).finite_toSet
      exact_mod_cast hle
    have hlt_sum : (2 / ε') * (∑ g' ∈ K, (((St t) ∆ (g' +ᵥ St t)).card : ℝ)) <
        2 * ((St t).card : ℝ) := by
      dsimp [Lval] at hL_pos; nlinarith [(Nat.cast_nonneg (St t).card : (0 : ℝ) ≤ (St t).card)]
    have hsum_lt : (∑ g' ∈ K, (((St t) ∆ (g' +ᵥ St t)).card : ℝ)) < ε' * ((St t).card : ℝ) := by
      have hmul := mul_lt_mul_of_pos_left hlt_sum (half_pos hε'pos)
      have hleft : (ε' / 2) * ((2 / ε') * (∑ g' ∈ K, (((St t) ∆ (g' +ᵥ St t)).card : ℝ))) =
          ∑ g' ∈ K, (((St t) ∆ (g' +ᵥ St t)).card : ℝ) := by field_simp
      rw [hleft] at hmul; linarith
    have hsingle := Finset.single_le_sum (f := fun g' ↦ (((St t) ∆ (g' +ᵥ St t)).card : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _) hg
    exact (hsingle.trans_lt hsum_lt).trans_le
      (mul_le_mul_of_nonneg_right hε'le (Nat.cast_nonneg _))
  · have hnonneg_mid : 0 ≤ (2 / ε') * (∑ g ∈ K, (((St t) ∆ (g +ᵥ St t)).card : ℝ)) :=
      mul_nonneg (div_nonneg (zero_le_two : (0 : ℝ) ≤ 2) hε'pos.le)
        (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    have hgt : (α - ε') * ((St t).card : ℝ) < (((St t : Set G) ∩ A).ncard : ℝ) := by
      dsimp [Lval] at hL_pos; linarith
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hε'le α) (Nat.cast_nonneg _)).trans hgt.le

/-- On a countable additive commutative group, every left-invariant discrete mean evaluates `1_A`
to at most `folnerUpperBanachDensity A`. -/
theorem apply_indicator_le_folnerUpperBanachDensity [Countable G]
    {η : lp.DiscreteMean G} (hη : Semigroup.IsLeftInvariantMean (S := Multiplicative G) η)
    (A : Set G) :
    η (lInftyIndicator A) ≤ folnerUpperBanachDensity A := by
  obtain ⟨Kseq, -, hKseq⟩ := exists_seq_monotone_tendsto_atTop_atTop (Finset G)
  have hex : ∀ n : ℕ, ∃ S : Finset G, S.Nonempty ∧
      (∀ g ∈ Kseq n, ((((S : Set G) ∆ (g +ᵥ (S : Set G))).ncard : ℝ)) <
        (1 / (n + 1 : ℝ)) * (S.card : ℝ)) ∧
      (η (lInftyIndicator A) - 1 / (n + 1 : ℝ)) * (S.card : ℝ) ≤ (((S : Set G) ∩ A).ncard : ℝ) :=
    fun n ↦ exists_finset_folner_and_density_ge hη (Kseq n) A
      (one_div_pos.mpr (by exact_mod_cast Nat.succ_pos n))
  choose F hFne hFbdry hFdens using hex
  have hFolner : IsFolnerSeq F := by
    rw [isFolnerSeq_iff]
    refine ⟨hFne, fun g ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (Filter.Eventually.of_forall fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_⟩
    filter_upwards [hKseq.eventually (Filter.eventually_ge_atTop {g})] with n hn
    exact ((div_lt_iff₀ (Nat.cast_pos.mpr (hFne n).card_pos)).mpr
      (hFbdry n g (hn (Finset.mem_singleton_self g)))).le
  have hlower_lim : Filter.Tendsto (fun n : ℕ ↦ η (lInftyIndicator A) - 1 / (n + 1 : ℝ))
      Filter.atTop (nhds (η (lInftyIndicator A))) := by
    simpa using (tendsto_const_nhds (x := η (lInftyIndicator A))).sub
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hle_pt : ∀ n : ℕ, η (lInftyIndicator A) - 1 / (n + 1 : ℝ) ≤
      ((((F n : Set G) ∩ A).ncard : ℝ) / ((F n).card : ℝ)) := fun n ↦
    (le_div_iff₀ (Nat.cast_pos.mpr (hFne n).card_pos)).mpr (hFdens n)
  have hle_limsup : η (lInftyIndicator A) ≤ folnerUpperDensity F A := by
    rw [← hlower_lim.limsup_eq, folnerUpperDensity_def]
    exact Filter.limsup_le_limsup (Filter.Eventually.of_forall hle_pt)
      hlower_lim.isCoboundedUnder_le (isBoundedUnder_folnerDensityRatio F A)
  exact hle_limsup.trans (hFolner.folnerUpperDensity_le_folnerUpperBanachDensity A)

/-- On a countable additive commutative group, there exists a left-invariant discrete mean `η` on
`ℓ^∞(G)` with `η (1_A) = folnerUpperBanachDensity A`. -/
theorem exists_invariantMean_apply_indicator_eq [Countable G] (A : Set G) :
    ∃ η : lp.DiscreteMean G,
      Semigroup.IsLeftInvariantMean (S := Multiplicative G) η ∧
      η (lInftyIndicator A) = folnerUpperBanachDensity A := by
  obtain ⟨F₀, hF₀⟩ := exists_isFolnerSeq G
  obtain ⟨η₀, hη₀_inv, -⟩ := exists_invariantMean_extending_folnerLimit hF₀
  obtain ⟨_, ⟨η_max, hη_max_inv, rfl⟩, hmax⟩ := isCompact_invariantMean_toWeakDual.exists_isMaxOn
    ⟨η₀.toWeakDual, η₀, hη₀_inv, rfl⟩ (WeakDual.eval_continuous (lInftyIndicator A)).continuousOn
  refine ⟨η_max, hη_max_inv,
    le_antisymm (apply_indicator_le_folnerUpperBanachDensity hη_max_inv A) ?_⟩
  rw [folnerUpperBanachDensity_def]
  have : Nonempty {F : ℕ → Finset G // IsFolnerSeq F} := ⟨⟨F₀, hF₀⟩⟩
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨F, rfl⟩
  obtain ⟨ηF, hηF_inv, hηF⟩ := exists_invariantMean_apply_indicator_eq_folnerUpperDensity F.2 A
  have hle := hmax ⟨ηF, hηF_inv, rfl⟩
  change ηF.toWeakDual (lInftyIndicator A) ≤ η_max.toWeakDual (lInftyIndicator A) at hle
  simp only [lp.DiscreteMean.toWeakDual_apply] at hle
  exact hηF.symm.trans_le hle

/-- Dual representation of upper Banach density on countable additive commutative groups:
`d*(A) = sup { η(1_A) : η is a left-invariant discrete mean on ℓ^∞(G) }`. -/
theorem folnerUpperBanachDensity_eq_sSup_invariantMean [Countable G] (A : Set G) :
    folnerUpperBanachDensity A =
      sSup (Set.range fun η :
        {η : lp.DiscreteMean G // Semigroup.IsLeftInvariantMean (S := Multiplicative G) η} ↦
          η.1 (lInftyIndicator A)) := by
  obtain ⟨η₀, hη₀_inv, hη₀⟩ := exists_invariantMean_apply_indicator_eq A
  refine le_antisymm
    (hη₀ ▸ le_csSup ⟨1, by
      rintro _ ⟨η, rfl⟩
      have hle := η.1.setMeasure_le_one A
      rwa [lp.DiscreteMean.setMeasure_def] at hle⟩
      ⟨⟨η₀, hη₀_inv⟩, rfl⟩)
    (csSup_le ⟨_, ⟨⟨η₀, hη₀_inv⟩, rfl⟩⟩ (by
      rintro _ ⟨η, rfl⟩; exact apply_indicator_le_folnerUpperBanachDensity η.2 A))

/-- A discrete mean `m` on `ℓ^∞(G)` is an extreme invariant mean if it is left-invariant on
`Multiplicative G` and cannot be written as a nontrivial convex combination of distinct
left-invariant discrete means. -/
def IsExtremeInvariantMean (m : lp.DiscreteMean G) : Prop :=
  Semigroup.IsLeftInvariantMean (S := Multiplicative G) m ∧
    ∀ (m₁ m₂ : lp.DiscreteMean G) (a b : ℝ),
      Semigroup.IsLeftInvariantMean (S := Multiplicative G) m₁ →
      Semigroup.IsLeftInvariantMean (S := Multiplicative G) m₂ →
      0 < a → 0 < b → a + b = 1 →
      (∀ φ : lp (fun _ : G ↦ ℝ) ⊤, m φ = a * m₁ φ + b * m₂ φ) → m₁ = m ∧ m₂ = m

/-- Definitional unfolding of `IsExtremeInvariantMean`. -/
theorem isExtremeInvariantMean_def (m : lp.DiscreteMean G) :
    IsExtremeInvariantMean m =
      (Semigroup.IsLeftInvariantMean (S := Multiplicative G) m ∧
        ∀ (m₁ m₂ : lp.DiscreteMean G) (a b : ℝ),
          Semigroup.IsLeftInvariantMean (S := Multiplicative G) m₁ →
          Semigroup.IsLeftInvariantMean (S := Multiplicative G) m₂ →
          0 < a → 0 < b → a + b = 1 →
          (∀ φ : lp (fun _ : G ↦ ℝ) ⊤, m φ = a * m₁ φ + b * m₂ φ) → m₁ = m ∧ m₂ = m) := by
  rfl

@[simp, grind =]
theorem isExtremeInvariantMean_iff {m : lp.DiscreteMean G} :
    IsExtremeInvariantMean m ↔
      (Semigroup.IsLeftInvariantMean (S := Multiplicative G) m ∧
        ∀ (m₁ m₂ : lp.DiscreteMean G) (a b : ℝ),
          Semigroup.IsLeftInvariantMean (S := Multiplicative G) m₁ →
          Semigroup.IsLeftInvariantMean (S := Multiplicative G) m₂ →
          0 < a → 0 < b → a + b = 1 →
          (∀ φ : lp (fun _ : G ↦ ℝ) ⊤, m φ = a * m₁ φ + b * m₂ φ) → m₁ = m ∧ m₂ = m) := by
  rfl

/-- `IsExtremeInvariantMean m` is equivalent to `m.toWeakDual` being an extreme point
of the weak-* compact convex set of invariant means in `WeakDual ℝ ℓ^∞(G)`. -/
theorem isExtremeInvariantMean_iff_mem_extremePoints {m : lp.DiscreteMean G} :
    IsExtremeInvariantMean m ↔
      m.toWeakDual ∈ Set.extremePoints ℝ
        (lp.DiscreteMean.toWeakDual ''
          {η : lp.DiscreteMean G | Semigroup.IsLeftInvariantMean (S := Multiplicative G) η}) := by
  rw [mem_extremePoints, isExtremeInvariantMean_iff]
  constructor
  · rintro ⟨hm_inv, hm⟩
    refine ⟨⟨m, hm_inv, rfl⟩, ?_⟩
    rintro _ ⟨m₁, hm₁, rfl⟩ _ ⟨m₂, hm₂, rfl⟩ ⟨a, b, ha, hb, hab, hseg⟩
    have hpt : ∀ φ : lp (fun _ : G ↦ ℝ) ⊤, m φ = a * m₁ φ + b * m₂ φ := fun φ ↦ by
      have h := congrArg (fun w : WeakDual ℝ (lp (fun _ : G ↦ ℝ) ⊤) ↦ w φ) hseg.symm
      change m.toWeakDual φ = a * m₁.toWeakDual φ + b * m₂.toWeakDual φ at h
      simpa only [lp.DiscreteMean.toWeakDual_apply] using h
    obtain ⟨rfl, rfl⟩ := hm m₁ m₂ a b hm₁ hm₂ ha hb hab hpt
    exact ⟨rfl, rfl⟩
  · rintro ⟨⟨η, hη, hη_eq⟩, hex⟩
    have hm_inv : Semigroup.IsLeftInvariantMean (S := Multiplicative G) m := by
      rwa [← lp.DiscreteMean.toWeakDual_injective hη_eq]
    refine ⟨hm_inv, fun m₁ m₂ a b hm₁ hm₂ ha hb hab hcomb ↦ ?_⟩
    have hseg : a • m₁.toWeakDual + b • m₂.toWeakDual = m.toWeakDual :=
      DFunLike.ext _ _ fun φ ↦ by
        change a * m₁.toWeakDual φ + b * m₂.toWeakDual φ = m.toWeakDual φ
        simpa only [lp.DiscreteMean.toWeakDual_apply] using (hcomb φ).symm
    exact (hex m₁.toWeakDual ⟨m₁, hm₁, rfl⟩ m₂.toWeakDual ⟨m₂, hm₂, rfl⟩
      ⟨a, b, ha, hb, hab, hseg⟩).imp
      (fun h1 ↦ lp.DiscreteMean.toWeakDual_injective h1)
      (fun h2 ↦ lp.DiscreteMean.toWeakDual_injective h2)

/-- For every subset `A` of a countable additive commutative group `G`, there exists an extreme
invariant mean `m` on `ℓ^∞(G)` satisfying `m (1_A) = folnerUpperBanachDensity A`. -/
theorem exists_isExtremeInvariantMean_apply_indicator_eq [Countable G] (A : Set G) :
    ∃ m : lp.DiscreteMean G,
      IsExtremeInvariantMean m ∧ m (lInftyIndicator A) = folnerUpperBanachDensity A := by
  let valₗ : WeakDual ℝ (lp (fun _ : G ↦ ℝ) ⊤) →ₗ[ℝ] (lp (fun _ : G ↦ ℝ) ⊤ → ℝ) :=
    { toFun := (⇑), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have instLCS : LocallyConvexSpace ℝ (WeakDual ℝ (lp (fun _ : G ↦ ℝ) ⊤)) :=
    Topology.IsInducing.locallyConvexSpace (f := valₗ) ⟨rfl⟩
  let S : Set (WeakDual ℝ (lp (fun _ : G ↦ ℝ) ⊤)) :=
    lp.DiscreteMean.toWeakDual ''
      {η : lp.DiscreteMean G | Semigroup.IsLeftInvariantMean (S := Multiplicative G) η}
  let evalA : StrongDual ℝ (WeakDual ℝ (lp (fun _ : G ↦ ℝ) ⊤)) :=
    { toFun := fun w ↦ w (lInftyIndicator A), map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl, cont := WeakDual.eval_continuous (lInftyIndicator A) }
  let face : Set (WeakDual ℝ (lp (fun _ : G ↦ ℝ) ⊤)) := {w ∈ S | ∀ z ∈ S, evalA z ≤ evalA w}
  have hExp : IsExposed ℝ S face := fun _ ↦ ⟨evalA, rfl⟩
  obtain ⟨η₀, hη₀_inv, hη₀⟩ := exists_invariantMean_apply_indicator_eq A
  have hη₀_face : η₀.toWeakDual ∈ face := ⟨⟨η₀, hη₀_inv, rfl⟩, by
    rintro _ ⟨η, hη, rfl⟩
    change η.toWeakDual (lInftyIndicator A) ≤ η₀.toWeakDual (lInftyIndicator A)
    simp only [lp.DiscreteMean.toWeakDual_apply]
    exact hη₀ ▸ apply_indicator_le_folnerUpperBanachDensity hη A⟩
  obtain ⟨w_ext, hw_ext⟩ :=
    (hExp.isCompact isCompact_invariantMean_toWeakDual).extremePoints_nonempty
      ⟨η₀.toWeakDual, hη₀_face⟩
  have hw_in_S_ext : w_ext ∈ S.extremePoints ℝ :=
    hExp.isExtreme.extremePoints_subset_extremePoints hw_ext
  have hw_in_face : w_ext ∈ face := extremePoints_subset hw_ext
  obtain ⟨m, hm_inv, rfl⟩ := hw_in_face.1
  refine ⟨m, isExtremeInvariantMean_iff_mem_extremePoints.mpr hw_in_S_ext,
    le_antisymm (apply_indicator_le_folnerUpperBanachDensity hm_inv A) ?_⟩
  have hge := hw_in_face.2 η₀.toWeakDual ⟨η₀, hη₀_inv, rfl⟩
  change η₀.toWeakDual (lInftyIndicator A) ≤ m.toWeakDual (lInftyIndicator A) at hge
  simp only [lp.DiscreteMean.toWeakDual_apply] at hge
  linarith

/-- Mean convolution `h ↦ m (φ₁ * lInftyTranslate h φ₂)` of `φ₁, φ₂ ∈ ℓ^∞(G)` with respect to a
discrete mean `m`. -/
def lInftyMeanConv (m : lp.DiscreteMean G) (φ₁ φ₂ : lp (fun _ : G ↦ ℝ) ⊤) :
    lp (fun _ : G ↦ ℝ) ⊤ :=
  ⟨fun h ↦ m (φ₁ * lInftyTranslate h φ₂), memℓp_infty ⟨‖φ₁‖ * ‖φ₂‖, by
    rintro _ ⟨h, rfl⟩
    exact ((Real.norm_eq_abs _).trans_le (m.abs_apply_le_norm _)).trans
      ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left (norm_lInftyTranslate_le h φ₂) (norm_nonneg φ₁)))⟩⟩

/-- Definitional unfolding of `lInftyMeanConv`. -/
theorem lInftyMeanConv_def (m : lp.DiscreteMean G) (φ₁ φ₂ : lp (fun _ : G ↦ ℝ) ⊤) :
    (lInftyMeanConv m φ₁ φ₂ : G → ℝ) = fun h ↦ m (φ₁ * lInftyTranslate h φ₂) := by rfl

@[simp, grind =]
theorem lInftyMeanConv_apply (m : lp.DiscreteMean G) (φ₁ φ₂ : lp (fun _ : G ↦ ℝ) ⊤) (h : G) :
    lInftyMeanConv m φ₁ φ₂ h = m (φ₁ * lInftyTranslate h φ₂) := by rfl

private lemma norm_lInftyMeanConv_le (m : lp.DiscreteMean G) (φ₁ φ₂ : lp (fun _ : G ↦ ℝ) ⊤) :
    ‖lInftyMeanConv m φ₁ φ₂‖ ≤ ‖φ₁‖ * ‖φ₂‖ :=
  lp.norm_le_of_forall_le (mul_nonneg (norm_nonneg φ₁) (norm_nonneg φ₂)) fun h ↦
    ((Real.norm_eq_abs _).trans_le (m.abs_apply_le_norm _)).trans ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (norm_lInftyTranslate_le h φ₂) (norm_nonneg φ₁)))

private lemma lInftyMeanConv_one_left {m : lp.DiscreteMean G}
    (hm : Semigroup.IsLeftInvariantMean (S := Multiplicative G) m)
    (φ₂ : lp (fun _ : G ↦ ℝ) ⊤) :
    lInftyMeanConv m 1 φ₂ = (m φ₂) • 1 := by
  ext h
  simp [map_lInftyTranslate_of_isLeftInvariantMean hm]

private lemma lInftyMeanConv_one_right (m : lp.DiscreteMean G) (φ₁ : lp (fun _ : G ↦ ℝ) ⊤) :
    lInftyMeanConv m φ₁ 1 = (m φ₁) • 1 := by ext h; simp

private lemma lInftyMeanConv_add_left (m : lp.DiscreteMean G) (φ₁ ψ₁ φ₂ : lp (fun _ : G ↦ ℝ) ⊤) :
    lInftyMeanConv m (φ₁ + ψ₁) φ₂ = lInftyMeanConv m φ₁ φ₂ + lInftyMeanConv m ψ₁ φ₂ := by
  ext h; simp [add_mul, map_add]

private lemma lInftyMeanConv_sub_left (m : lp.DiscreteMean G) (φ₁ ψ₁ φ₂ : lp (fun _ : G ↦ ℝ) ⊤) :
    lInftyMeanConv m (φ₁ - ψ₁) φ₂ = lInftyMeanConv m φ₁ φ₂ - lInftyMeanConv m ψ₁ φ₂ := by
  ext h; simp [sub_mul, map_sub]

private lemma lInftyMeanConv_smul_left (m : lp.DiscreteMean G) (c : ℝ)
    (φ₁ φ₂ : lp (fun _ : G ↦ ℝ) ⊤) :
    lInftyMeanConv m (c • φ₁) φ₂ = c • lInftyMeanConv m φ₁ φ₂ := by ext h; simp [map_smul]

private lemma lInftyMeanConv_add_right (m : lp.DiscreteMean G) (φ₁ φ₂ ψ₂ : lp (fun _ : G ↦ ℝ) ⊤) :
    lInftyMeanConv m φ₁ (φ₂ + ψ₂) = lInftyMeanConv m φ₁ φ₂ + lInftyMeanConv m φ₁ ψ₂ := by
  ext h
  have htr : lInftyTranslate h (φ₂ + ψ₂) = lInftyTranslate h φ₂ + lInftyTranslate h ψ₂ := by
    ext g; simp
  simp [htr, mul_add, map_add]

private lemma lInftyMeanConv_smul_right (m : lp.DiscreteMean G) (c : ℝ)
    (φ₁ φ₂ : lp (fun _ : G ↦ ℝ) ⊤) :
    lInftyMeanConv m φ₁ (c • φ₂) = c • lInftyMeanConv m φ₁ φ₂ := by
  ext h
  have htr : lInftyTranslate h (c • φ₂) = c • lInftyTranslate h φ₂ := by ext g; simp
  simp [htr, map_smul]

private lemma lInftyMeanConv_translate_right (m : lp.DiscreteMean G) (t : G)
    (φ₁ φ₂ : lp (fun _ : G ↦ ℝ) ⊤) :
    lInftyMeanConv m φ₁ (lInftyTranslate t φ₂) = lInftyTranslate t (lInftyMeanConv m φ₁ φ₂) := by
  ext h; simp [lInftyTranslate_add]

private def weightedConvMean (m η : lp.DiscreteMean G) (ψ : lp (fun _ : G ↦ ℝ) ⊤)
    (hψ0 : ∀ g : G, 0 ≤ ψ g) (hα : 0 < m ψ) : lp.DiscreteMean G :=
  lp.DiscreteMean.mk₀
    { toFun := fun φ ↦ (m ψ)⁻¹ * η (lInftyMeanConv m ψ φ)
      map_add' := fun φ₁ φ₂ ↦ by rw [lInftyMeanConv_add_right, map_add, mul_add]
      map_smul' := fun c φ ↦ by
        simp only [lInftyMeanConv_smul_right, map_smul, smul_eq_mul, RingHom.id_apply]; ring }
    (fun φ hφ ↦ mul_nonneg (inv_nonneg.mpr hα.le)
      (η.apply_nonneg (lp.nonneg_def.2 fun h ↦ m.apply_nonneg (lp.nonneg_def.2 fun g ↦
        mul_nonneg (hψ0 g) (lp.nonneg_def.1 hφ (g + h))))))
    (by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, lInftyMeanConv_one_right, η.map_const]
      exact inv_mul_cancel₀ hα.ne')

private lemma isLeftInvariantMean_weightedConvMean (m η : lp.DiscreteMean G)
    (hη : Semigroup.IsLeftInvariantMean (S := Multiplicative G) η)
    (ψ : lp (fun _ : G ↦ ℝ) ⊤) (hψ0 : ∀ g : G, 0 ≤ ψ g) (hα : 0 < m ψ) :
    Semigroup.IsLeftInvariantMean (S := Multiplicative G)
      (weightedConvMean (G := G) m η ψ hψ0 hα) :=
  isLeftInvariantMean_of_map_translate (G := G) fun t φ ↦ by
    simp only [weightedConvMean, lp.DiscreteMean.mk₀_apply, LinearMap.coe_mk, AddHom.coe_mk,
      lInftyMeanConv_translate_right, map_lInftyTranslate_of_isLeftInvariantMean (G := G) hη]

private lemma lInftyMeanConv_eq_zero_of_apply_eq_zero (m : lp.DiscreteMean G)
    {ψ : lp (fun _ : G ↦ ℝ) ⊤} (hψ0 : ∀ g : G, 0 ≤ ψ g) (hm0 : m ψ = 0)
    (φ₂ : lp (fun _ : G ↦ ℝ) ⊤) : lInftyMeanConv m ψ φ₂ = 0 := by
  ext h; simp only [lInftyMeanConv_apply, lp.coeFn_zero, Pi.zero_apply]
  have habs : |m (ψ * lInftyTranslate h φ₂)| ≤ ‖φ₂‖ * m ψ := by
    rw [abs_le]; refine ⟨?_, ?_⟩
    · have hle : (-(‖φ₂‖ • ψ) : lp (fun _ : G ↦ ℝ) ⊤) ≤ ψ * lInftyTranslate h φ₂ :=
        lp.le_def.2 fun g ↦ by
          simp only [lp.coeFn_neg, lp.coeFn_smul, lp.infty_coeFn_mul, Pi.neg_apply, Pi.smul_apply,
            Pi.mul_apply, smul_eq_mul, lInftyTranslate_apply]
          nlinarith [hψ0 g, neg_le_of_abs_le (lp.norm_apply_le_norm ENNReal.top_ne_zero φ₂ (g + h))]
      simpa [map_neg, map_smul, smul_eq_mul] using OrderHomClass.mono m hle
    · have hle : ψ * lInftyTranslate h φ₂ ≤ (‖φ₂‖ • ψ : lp (fun _ : G ↦ ℝ) ⊤) :=
        lp.le_def.2 fun g ↦ by
          simp only [lp.coeFn_smul, lp.infty_coeFn_mul, Pi.smul_apply, Pi.mul_apply, smul_eq_mul,
            lInftyTranslate_apply]
          nlinarith [hψ0 g, le_of_abs_le (lp.norm_apply_le_norm ENNReal.top_ne_zero φ₂ (g + h))]
      simpa [map_smul, smul_eq_mul] using OrderHomClass.mono m hle
  rw [hm0, mul_zero, abs_nonpos_iff] at habs; exact habs

private lemma ergodicMean_eq_mul_of_unitInterval {m : lp.DiscreteMean G}
    (hm : IsExtremeInvariantMean m) {η : lp.DiscreteMean G}
    (hη : Semigroup.IsLeftInvariantMean (S := Multiplicative G) η)
    {ψ : lp (fun _ : G ↦ ℝ) ⊤} (hψ0 : ∀ g : G, 0 ≤ ψ g) (hψ1 : ∀ g : G, ψ g ≤ 1)
    (φ₂ : lp (fun _ : G ↦ ℝ) ⊤) : η (lInftyMeanConv m ψ φ₂) = m ψ * m φ₂ := by
  have hα0 : 0 ≤ m ψ := m.apply_nonneg (lp.nonneg_def.2 hψ0)
  have hα1 : m ψ ≤ 1 := m.apply_le_of_forall_le hψ1
  rcases eq_or_lt_of_le hα0 with hm0 | hα_pos
  · rw [lInftyMeanConv_eq_zero_of_apply_eq_zero m hψ0 hm0.symm φ₂, map_zero, ← hm0, zero_mul]
  · rcases eq_or_lt_of_le hα1 with hm1 | hα_lt1
    · have h1ψ0 : ∀ g : G, 0 ≤ (1 - ψ) g := fun g ↦ sub_nonneg.mpr (hψ1 g)
      have hm1ψ : m (1 - ψ) = 0 := by rw [map_sub, m.map_one, hm1, sub_self]
      have hconv0 := lInftyMeanConv_eq_zero_of_apply_eq_zero m h1ψ0 hm1ψ φ₂
      rw [lInftyMeanConv_sub_left, lInftyMeanConv_one_left hm.1] at hconv0
      have hη_sub : η ((m φ₂) • 1 - lInftyMeanConv m ψ φ₂) = 0 := by rw [hconv0, map_zero]
      rw [map_sub, η.map_const] at hη_sub; rw [hm1, one_mul]; linarith
    · have h1ψ0 : ∀ g : G, 0 ≤ (1 - ψ) g := fun g ↦ sub_nonneg.mpr (hψ1 g)
      have hm1ψ_eq : m (1 - ψ) = 1 - m ψ := by rw [map_sub, m.map_one]
      have h1α_pos : 0 < m (1 - ψ) := by linarith
      let m₁ : lp.DiscreteMean G := weightedConvMean m η ψ hψ0 hα_pos
      let m₂ : lp.DiscreteMean G := weightedConvMean m η (1 - ψ) h1ψ0 h1α_pos
      have hm₁_inv : Semigroup.IsLeftInvariantMean (S := Multiplicative G) m₁ :=
        isLeftInvariantMean_weightedConvMean m η hη ψ hψ0 hα_pos
      have hm₂_inv : Semigroup.IsLeftInvariantMean (S := Multiplicative G) m₂ :=
        isLeftInvariantMean_weightedConvMean m η hη (1 - ψ) h1ψ0 h1α_pos
      have hcomb : ∀ φ : lp (fun _ : G ↦ ℝ) ⊤, m φ = m ψ * m₁ φ + m (1 - ψ) * m₂ φ := fun φ ↦ by
        have h1 : m ψ * m₁ φ = η (lInftyMeanConv m ψ φ) := by
          simp only [m₁, weightedConvMean, lp.DiscreteMean.mk₀_apply, LinearMap.coe_mk,
            AddHom.coe_mk]
          exact mul_inv_cancel_left₀ hα_pos.ne' (η (lInftyMeanConv m ψ φ))
        have h2 : m (1 - ψ) * m₂ φ = η (lInftyMeanConv m (1 - ψ) φ) := by
          simp only [m₂, weightedConvMean, lp.DiscreteMean.mk₀_apply, LinearMap.coe_mk,
            AddHom.coe_mk]
          exact mul_inv_cancel_left₀ h1α_pos.ne' (η (lInftyMeanConv m (1 - ψ) φ))
        rw [h1, h2, ← map_add, ← lInftyMeanConv_add_left, add_sub_cancel,
          lInftyMeanConv_one_left hm.1, η.map_const]
      obtain ⟨hm₁_eq, -⟩ :=
        hm.2 m₁ m₂ (m ψ) (m (1 - ψ)) hm₁_inv hm₂_inv hα_pos h1α_pos (by linarith) hcomb
      have heval : (m ψ)⁻¹ * η (lInftyMeanConv m ψ φ₂) = m φ₂ := by
        have hcon := congrArg (fun μ : lp.DiscreteMean G ↦ μ φ₂) hm₁_eq
        simpa only [m₁, weightedConvMean, lp.DiscreteMean.mk₀_apply, LinearMap.coe_mk,
          AddHom.coe_mk] using hcon
      rw [← mul_inv_cancel_left₀ hα_pos.ne' (η (lInftyMeanConv m ψ φ₂)), heval]

/-- **Ergodic mean factorization identity** (Björklund–Fish Scholium 4.4): if `m` is an extreme
invariant mean on `ℓ^∞(G)` and `η` is any left-invariant discrete mean on `ℓ^∞(G)`, then for all
`φ₁, φ₂ ∈ ℓ^∞(G)`, `η (h ↦ m (φ₁ * lInftyTranslate h φ₂)) = m φ₁ * m φ₂`. -/
theorem ergodicMean_eq_mul {m : lp.DiscreteMean G} (hm : IsExtremeInvariantMean m)
    {η : lp.DiscreteMean G} (hη : Semigroup.IsLeftInvariantMean (S := Multiplicative G) η)
    (φ₁ φ₂ : lp (fun _ : G ↦ ℝ) ⊤) :
    η (lInftyMeanConv m φ₁ φ₂) = m φ₁ * m φ₂ := by
  let C : ℝ := 2 * ‖φ₁‖ + 1
  have hC_pos : 0 < C := by linarith [norm_nonneg φ₁]
  obtain ⟨ψ, hψ_def⟩ : ∃ ψ : lp (fun _ : G ↦ ℝ) ⊤, ψ = C⁻¹ • (φ₁ + ‖φ₁‖ • 1) := ⟨_, rfl⟩
  have hψ0 : ∀ g : G, 0 ≤ ψ g := fun g ↦ by
    simp only [hψ_def, lp.coeFn_smul, lp.coeFn_add, lp.infty_coeFn_one, Pi.smul_apply,
      Pi.add_apply, Pi.one_apply, smul_eq_mul, mul_one]
    exact mul_nonneg (inv_nonneg.mpr hC_pos.le)
      (by linarith [neg_le_of_abs_le (lp.norm_apply_le_norm ENNReal.top_ne_zero φ₁ g)])
  have hψ1 : ∀ g : G, ψ g ≤ 1 := fun g ↦ by
    simp only [hψ_def, lp.coeFn_smul, lp.coeFn_add, lp.infty_coeFn_one, Pi.smul_apply,
      Pi.add_apply, Pi.one_apply, smul_eq_mul, mul_one]
    rw [inv_mul_le_iff₀ hC_pos]; dsimp [C]
    linarith [le_of_abs_le (lp.norm_apply_le_norm ENNReal.top_ne_zero φ₁ g)]
  have hφ₁_eq : φ₁ = C • ψ - ‖φ₁‖ • 1 := by
    ext g
    simp only [hψ_def, lp.coeFn_sub, lp.coeFn_smul, lp.coeFn_add, lp.infty_coeFn_one,
      Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← mul_assoc, mul_inv_cancel₀ hC_pos.ne', one_mul, add_sub_cancel_right]
  have hunit := ergodicMean_eq_mul_of_unitInterval hm hη hψ0 hψ1 φ₂
  have hlhs : η (lInftyMeanConv m (C • ψ - ‖φ₁‖ • 1) φ₂) =
      C * η (lInftyMeanConv m ψ φ₂) - ‖φ₁‖ * m φ₂ := by
    rw [lInftyMeanConv_sub_left, lInftyMeanConv_smul_left, lInftyMeanConv_smul_left,
      lInftyMeanConv_one_left hm.1, map_sub, map_smul, map_smul, η.map_const, smul_eq_mul,
      smul_eq_mul]
  have hrhs : m (C • ψ - ‖φ₁‖ • 1) = C * m ψ - ‖φ₁‖ := by
    rw [map_sub, map_smul, m.map_const, smul_eq_mul]
  calc η (lInftyMeanConv m φ₁ φ₂)
      = η (lInftyMeanConv m (C • ψ - ‖φ₁‖ • 1) φ₂) :=
        congrArg (fun x ↦ η (lInftyMeanConv m x φ₂)) hφ₁_eq
    _ = C * (m ψ * m φ₂) - ‖φ₁‖ * m φ₂ := by rw [hlhs, hunit]
    _ = m (C • ψ - ‖φ₁‖ • 1) * m φ₂ := by rw [hrhs]; ring
    _ = m φ₁ * m φ₂ := congrArg (fun x ↦ m x * m φ₂) hφ₁_eq.symm

end MeanTheorems

end Papers.arxiv_2108_01302

end
