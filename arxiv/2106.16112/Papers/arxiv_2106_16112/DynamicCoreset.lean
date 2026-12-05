module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Braverman, Shaofeng H. -C. Jiang,
   Robert Krauthgamer, Xuan Wu, "Coresets for Clustering with Missing Values", arXiv:2106.16112,
   https://arxiv.org/abs/2106.16112. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_16112.CoordinateFamily
public import Papers.arxiv_2106_16112.DynamicGonzalez
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dynamic $k$-Center Coresets with Missing Values (Algorithm 4 & Lemma 3.6)

This module formalizes **Algorithm 4** and
**Lemma 3.6** by composing dynamic Gonzalez (`DynamicGonzalez`)
across a strong `(j, k, d)`-family (`CoordinateFamily`), maintaining a subset `Y ⊆ X` of size
`≤ (k + 1) * |ℐ| = O(((j+k)^{j+k+1} / (j^j k^{k-1})) log d)` that is an `O(k √(d log q))`-coreset
for `k`-Center on `X` after every update.
-/

public section

open scoped BigOperators RealInnerProductSpace ENNReal
open MeasureTheory ProbabilityTheory Cslib.DataStructure

namespace Papers.arxiv_2106_16112

/-! ### Algorithm 4 & Lemma 3.6 -/

/-- Canonical isometric identification `EuclideanSpace ℝ I ≃ EuclideanSpace ℝ (Fin I.card)`
via `I.orderIsoOfFin rfl`. -/
def restrictToFin {d : ℕ} (I : Finset (Fin d)) (y : EuclideanSpace ℝ I) :
    EuclideanSpace ℝ (Fin I.card) :=
  WithLp.toLp 2 fun r : Fin I.card ↦ y.ofLp (I.orderIsoOfFin rfl r)

/-- Inverse of `restrictToFin`. -/
def restrictFromFin {d : ℕ} (I : Finset (Fin d)) (y : EuclideanSpace ℝ (Fin I.card)) :
    EuclideanSpace ℝ I :=
  WithLp.toLp 2 fun i : I ↦ y.ofLp ((I.orderIsoOfFin rfl).symm i)

theorem restrictFromFin_restrictToFin {d : ℕ} (I : Finset (Fin d)) (y : EuclideanSpace ℝ I) :
    restrictFromFin I (restrictToFin I y) = y := by
  ext i
  simp [restrictFromFin, restrictToFin]

theorem restrictToFin_restrictFromFin {d : ℕ} (I : Finset (Fin d))
    (y : EuclideanSpace ℝ (Fin I.card)) :
    restrictToFin I (restrictFromFin I y) = y := by
  ext r
  simp [restrictFromFin, restrictToFin]

theorem dist_restrictToFin {d : ℕ} (I : Finset (Fin d)) (u v : EuclideanSpace ℝ I) :
    dist (restrictToFin I u) (restrictToFin I v) = dist u v := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  congr 1
  exact Finset.sum_equiv (I.orderIsoOfFin rfl).toEquiv (fun _ ↦ by simp) fun _ _ ↦ rfl

/-- `I`-restriction of `p ∈ ℝ_?^d` directly into `EuclideanSpace ℝ (Fin I.card)`. -/
def restrictPointFin {d : ℕ} (I : Finset (Fin d)) (p : MissingPoint d) :
    EuclideanSpace ℝ (Fin I.card) :=
  restrictToFin I (restrictPoint I p)

/-- `I`-restricted dataset in `EuclideanSpace ℝ (Fin I.card)`. -/
noncomputable def restrictDatasetFin {d : ℕ} (I : Finset (Fin d)) (X : Finset (MissingPoint d)) :
    Finset (EuclideanSpace ℝ (Fin I.card)) :=
  (restrictDataset I X).image (restrictToFin I)

theorem restrictDatasetFin_card_le {d : ℕ} (I : Finset (Fin d)) (X : Finset (MissingPoint d)) :
    (restrictDatasetFin I X).card ≤ X.card := by
  classical
  have hsub : restrictDataset I X ⊆
      (X.filter fun p ↦ I ⊆ presentCoords p).image (restrictPoint I) := by
    intro q hq
    obtain ⟨p, hp, hIp, rfl⟩ := mem_restrictDataset.1 hq
    exact Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨hp, hIp⟩, rfl⟩
  calc (restrictDatasetFin I X).card
      ≤ (restrictDataset I X).card := Finset.card_image_le
    _ ≤ ((X.filter fun p ↦ I ⊆ presentCoords p).image (restrictPoint I)).card :=
        Finset.card_le_card hsub
    _ ≤ (X.filter fun p ↦ I ⊆ presentCoords p).card := Finset.card_image_le
    _ ≤ X.card := Finset.card_filter_le _ _

/-- Transfer a metric `k`-Center coreset from `EuclideanSpace ℝ (Fin I.card)` back to
`EuclideanSpace ℝ I`. -/
private lemma isMetricKCenterCoreset_fromFin {d k : ℕ} (hk : 1 ≤ k) (I : Finset (Fin d)) {α : ℝ}
    {X : Finset (MissingPoint d)} {B : Finset (EuclideanSpace ℝ (Fin I.card))}
    (hB : IsMetricKCenterCoreset k α (restrictDatasetFin I X) B) :
    IsMetricKCenterCoreset k α (restrictDataset I X) (B.image (restrictFromFin I)) := by
  classical
  rw [isMetricKCenterCoreset_iff] at hB ⊢
  refine ⟨?_, fun C hC ↦ ?_⟩
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
    have hz' := hB.1 hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz'
    rwa [restrictFromFin_restrictToFin]
  · let Cfin := C.image (restrictToFin I)
    have hCne : C.Nonempty := Finset.card_pos.1 (by omega)
    have hCfin_ne : Cfin.Nonempty := hCne.image _
    have hCfin_card : Cfin.card = k := by
      have hinj : Function.Injective (restrictToFin I) :=
        Function.LeftInverse.injective (restrictFromFin_restrictToFin I)
      rw [Finset.card_image_of_injective _ hinj, hC]
    have hdist_eq : ∀ y : EuclideanSpace ℝ I,
        metricDistToSet (restrictToFin I y) Cfin = metricDistToSet y C := by
      intro y
      apply le_antisymm
      · obtain ⟨c, hc, hmin⟩ := exists_dist_eq_metricDistToSet y hCne
        calc metricDistToSet (restrictToFin I y) Cfin
            ≤ dist (restrictToFin I y) (restrictToFin I c) :=
              metricDistToSet_le_dist (Finset.mem_image_of_mem _ hc)
          _ = dist y c := dist_restrictToFin I y c
          _ = metricDistToSet y C := hmin
      · obtain ⟨c', hc', hmin⟩ := exists_dist_eq_metricDistToSet (restrictToFin I y) hCfin_ne
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hc'
        calc metricDistToSet y C
            ≤ dist y c := metricDistToSet_le_dist hc
          _ = dist (restrictToFin I y) (restrictToFin I c) := (dist_restrictToFin I y c).symm
          _ = metricDistToSet (restrictToFin I y) Cfin := hmin
    have hmax1 : metricMaxDistToSet (restrictDataset I X) C =
        metricMaxDistToSet (restrictDatasetFin I X) Cfin := by
      by_cases hne : (restrictDataset I X).Nonempty
      · have hne' : (restrictDatasetFin I X).Nonempty := hne.image _
        apply le_antisymm
        · rw [metricMaxDistToSet_le_iff hne]
          intro y hy
          rw [← hdist_eq y]
          exact metricDistToSet_le_metricMaxDistToSet (Finset.mem_image_of_mem _ hy)
        · rw [metricMaxDistToSet_le_iff hne']
          intro z hz
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
          rw [hdist_eq y]
          exact metricDistToSet_le_metricMaxDistToSet hy
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        simp [restrictDatasetFin, hne]
    have hmax2 : metricMaxDistToSet (B.image (restrictFromFin I)) C =
        metricMaxDistToSet B Cfin := by
      by_cases hne : B.Nonempty
      · have hne' : (B.image (restrictFromFin I)).Nonempty := hne.image _
        apply le_antisymm
        · rw [metricMaxDistToSet_le_iff hne']
          intro y hy
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
          have := hdist_eq (restrictFromFin I z)
          rw [restrictToFin_restrictFromFin] at this
          rw [← this]
          exact metricDistToSet_le_metricMaxDistToSet hz
        · rw [metricMaxDistToSet_le_iff hne]
          intro z hz
          have := hdist_eq (restrictFromFin I z)
          rw [restrictToFin_restrictFromFin] at this
          rw [this]
          exact metricDistToSet_le_metricMaxDistToSet (Finset.mem_image_of_mem _ hz)
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        simp [hne]
    rw [hmax1, hmax2]
    exact hB.2 Cfin hCfin_card

/-- Single-representative refinement of Lemma 3.7 (`strongFamily2coreset`): lifting only ONE
preimage `p ∈ X` per restricted coreset point `y ∈ Y I` still yields an `α √d`-coreset for
`k`-Center on `X`, keeping total size strictly `≤ ∑_{I ∈ ℐ} (Y I).card`. -/
theorem strongFamily2coreset_of_reps {d j k : ℕ} (hk : 1 ≤ k) {α : ℝ} (hα : 0 ≤ α)
    {ℐ : Finset (Finset (Fin d))} (hℐ : IsStrongJKDFamily j k d ℐ)
    {X : Finset (MissingPoint d)} (hX : ∀ x ∈ X, IsJPoint j x)
    (Y : ∀ I : Finset (Fin d), Finset (EuclideanSpace ℝ I))
    (hY : ∀ I ∈ ℐ, IsMetricKCenterCoreset k α (restrictDataset I X) (Y I))
    (Ylift : Finset (Fin d) → Finset (MissingPoint d))
    (hYlift_sub : ∀ I ∈ ℐ, Ylift I ⊆ X)
    (hYlift_cov : ∀ I ∈ ℐ, ∀ y ∈ Y I, ∃ p ∈ Ylift I, I ⊆ presentCoords p ∧ restrictPoint I p = y) :
    IsKCenterCoreset k (α * Real.sqrt d) X (ℐ.biUnion Ylift) := by
  classical
  set Yall := ℐ.biUnion Ylift
  rw [isKCenterCoreset_iff]
  refine ⟨?_, fun C hC ↦ ?_⟩
  · intro p hp
    obtain ⟨I, hI, hpI⟩ := Finset.mem_biUnion.1 hp
    exact hYlift_sub I hI hpI
  · by_cases hXne : X.Nonempty
    · rw [maxDistToSet_le_iff hXne]
      intro x hx
      set r := distToSet x C
      have hr_nonneg : 0 ≤ r := distToSet_nonneg x C
      by_cases hr0 : r = 0
      · rw [hr0]
        exact mul_nonneg (mul_nonneg hα (Real.sqrt_nonneg _)) (maxDistToSet_nonneg Yall C)
      have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hr0)
      have hCne : C.Nonempty := Finset.card_pos.1 (by omega)
      have hIx_ne : (presentCoords x).Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        obtain ⟨c, hc⟩ := hCne
        have hzero : centerDist x c = 0 := centerDist_eq_zero_of_presentCoords_empty h c
        have hle : r ≤ 0 := (distToSet_le_centerDist hc).trans_eq hzero
        linarith
      have hhd_pos : (0 : ℝ) < Real.sqrt d := by
        have hd_pos : 0 < d := by
          obtain ⟨i, _⟩ := hIx_ne
          exact Nat.pos_of_ne_zero (Fin.pos i).ne'
        exact Real.sqrt_pos.2 (Nat.cast_pos.2 hd_pos)
      have hpick : ∀ c ∈ C, ∃ i ∈ presentCoords x, r / Real.sqrt d ≤ |coordVal x i - c.ofLp i| := by
        intro c hc
        obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (presentCoords x)
          (fun i ↦ (coordVal x i - c.ofLp i) ^ 2) hIx_ne
        refine ⟨i, hi, ?_⟩
        have hrc : r ≤ centerDist x c := distToSet_le_centerDist hc
        have hsq : r ^ 2 ≤ (d : ℝ) * (coordVal x i - c.ofLp i) ^ 2 := by
          calc r ^ 2 ≤ centerDist x c ^ 2 := pow_le_pow_left₀ hr_nonneg hrc 2
            _ = ∑ t ∈ presentCoords x, (coordVal x t - c.ofLp t) ^ 2 := centerDist_sq x c
            _ ≤ ∑ _t ∈ presentCoords x, (coordVal x i - c.ofLp i) ^ 2 :=
                Finset.sum_le_sum fun t ht ↦ hmax t ht
            _ = ((presentCoords x).card : ℝ) * (coordVal x i - c.ofLp i) ^ 2 := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (d : ℝ) * (coordVal x i - c.ofLp i) ^ 2 := by
                gcongr
                exact_mod_cast (Finset.card_le_univ (presentCoords x)).trans_eq (Fintype.card_fin d)
        rw [div_le_iff₀ hhd_pos]
        have hmul_nonneg : 0 ≤ |coordVal x i - c.ofLp i| * Real.sqrt d := by positivity
        nlinarith [sq_nonneg (r - |coordVal x i - c.ofLp i| * Real.sqrt d),
          mul_pow |coordVal x i - c.ofLp i| (Real.sqrt d) 2,
          Real.sq_sqrt (Nat.cast_nonneg d), sq_abs (coordVal x i - c.ofLp i)]
      choose t ht_mem ht_bound using fun c : C ↦ hpick c.1 c.2
      let K : Finset (Fin d) := C.attach.image t
      have hK_sub : K ⊆ presentCoords x := by
        intro i hi
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 hi
        exact ht_mem c
      have hK_card : K.card ≤ k :=
        (Finset.card_image_le.trans_eq (Finset.card_attach)).trans_eq hC
      have hK_ne : K.Nonempty := by
        obtain ⟨c, hc⟩ := hCne
        exact ⟨t ⟨c, hc⟩, Finset.mem_image.2 ⟨⟨c, hc⟩, Finset.mem_attach _ _, rfl⟩⟩
      let J : Finset (Fin d) := missingCoords x
      have hJ_card : J.card ≤ j := isJPoint_iff.1 (hX x hx)
      have hJK_disj : Disjoint J K := by
        rw [Finset.disjoint_left]
        intro i hiJ hiK
        have hiI := hK_sub hiK
        rw [mem_missingCoords] at hiJ
        rw [mem_presentCoords_iff_ne_none] at hiI
        exact hiI hiJ
      obtain ⟨I, hI_mem, hIJ, hKI⟩ := isStrongJKDFamily_iff.1 hℐ J K hJK_disj hJ_card hK_card
      have hI_sub : I ⊆ presentCoords x := by
        intro i hi
        rw [mem_presentCoords_iff_ne_none]
        intro hnone
        exact Finset.disjoint_left.1 hIJ hi (mem_missingCoords.2 hnone)
      have hI_ne : I.Nonempty := hK_ne.mono hKI
      -- Project `C` onto `ℝ^I` and pad to size `k` using far-away centers if `|C₀| < k`.
      let C₀ : Finset (EuclideanSpace ℝ I) := C.image (restrictCenter I)
      have hC₀_ne : C₀.Nonempty := hCne.image _
      have hC₀_card : C₀.card ≤ k := Finset.card_image_le.trans hC.le
      have hpad : ∃ C' : Finset (EuclideanSpace ℝ I), C'.card = k ∧ C₀ ⊆ C' ∧
          ∀ q ∈ restrictDataset I X, metricDistToSet q C' = metricDistToSet q C₀ := by
        obtain ⟨i₀, hi₀⟩ := hI_ne
        let R : ℝ := ((restrictDataset I X).sup' ⟨restrictPoint I x,
          restrictPoint_mem_restrictDataset hx hI_sub⟩ fun q ↦ ‖q‖) +
          (C₀.sup' hC₀_ne fun c ↦ ‖c‖) + 1
        let far : ℕ → EuclideanSpace ℝ I := fun n ↦
          WithLp.toLp 2 fun i : I ↦ if i.1 = i₀ then R * (n + 2 : ℝ) else 0
        have hfar_inj : Function.Injective far := by
          intro m n hmn
          have hval : (far m).ofLp ⟨i₀, hi₀⟩ = (far n).ofLp ⟨i₀, hi₀⟩ := by rw [hmn]
          simp only [far, ↓reduceIte] at hval
          have hRpos : 0 < R := by
            have h1 : (0 : ℝ) ≤ (restrictDataset I X).sup' _ fun q ↦ ‖q‖ :=
              (norm_nonneg _).trans (Finset.le_sup' (fun q ↦ ‖q‖)
                (restrictPoint_mem_restrictDataset hx hI_sub))
            have h2 : (0 : ℝ) ≤ C₀.sup' hC₀_ne fun c ↦ ‖c‖ := by
              obtain ⟨c, hc⟩ := hC₀_ne
              exact (norm_nonneg _).trans (Finset.le_sup' (fun c ↦ ‖c‖) hc)
            linarith
          have : (m : ℝ) + 2 = (n : ℝ) + 2 := mul_left_cancel₀ hRpos.ne' hval
          exact_mod_cast (by linarith : (m : ℝ) = (n : ℝ))
        have hfar_norm : ∀ n : ℕ, R * (n + 2 : ℝ) ≤ ‖far n‖ := by
          intro n
          have h1 : |(far n).ofLp ⟨i₀, hi₀⟩| ≤ ‖far n‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (far n) ⟨i₀, hi₀⟩
          have hRpos : 0 < R := by
            have hsup1 : (0 : ℝ) ≤ (restrictDataset I X).sup' _ fun q ↦ ‖q‖ :=
              (norm_nonneg _).trans (Finset.le_sup' (fun q ↦ ‖q‖)
                (restrictPoint_mem_restrictDataset hx hI_sub))
            have ⟨c, hc⟩ := hC₀_ne
            have hsup2 : (0 : ℝ) ≤ C₀.sup' hC₀_ne fun c ↦ ‖c‖ :=
              (norm_nonneg _).trans (Finset.le_sup' (fun c ↦ ‖c‖) hc)
            dsimp only [R]; linarith
          simp only [far, ↓reduceIte] at h1
          rwa [abs_of_pos (by positivity)] at h1
        have hfar_dist : ∀ n : ℕ, ∀ q ∈ restrictDataset I X,
            metricDistToSet q C₀ < dist q (far n) := by
          intro n q hq
          have ⟨c, hc⟩ := hC₀_ne
          have hq_le : ‖q‖ ≤ (restrictDataset I X).sup' _ fun q ↦ ‖q‖ :=
            Finset.le_sup' (fun q ↦ ‖q‖) hq
          have hc_le : ‖c‖ ≤ C₀.sup' hC₀_ne fun c ↦ ‖c‖ := Finset.le_sup' (fun c ↦ ‖c‖) hc
          have hRge : ‖q‖ + ‖c‖ + 1 ≤ R := by dsimp only [R]; linarith
          have htri : ‖far n‖ - ‖q‖ ≤ dist q (far n) := by
            rw [dist_comm, dist_eq_norm]
            exact norm_sub_norm_le (far n) q
          have hd_le : metricDistToSet q C₀ ≤ ‖q‖ + ‖c‖ :=
            (metricDistToSet_le_dist hc).trans (by rw [dist_eq_norm]; exact norm_sub_le q c)
          have hfn := hfar_norm n
          have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          have hq0 : (0 : ℝ) ≤ ‖q‖ := norm_nonneg _
          have hc0 : (0 : ℝ) ≤ ‖c‖ := norm_nonneg _
          nlinarith
        have hfar_notMem : ∀ n : ℕ, far n ∉ C₀ := by
          intro n hmem
          have hle_sup : ‖far n‖ ≤ C₀.sup' hC₀_ne fun c ↦ ‖c‖ :=
            Finset.le_sup' (fun c ↦ ‖c‖) hmem
          have hsup1 : (0 : ℝ) ≤ (restrictDataset I X).sup' _ fun q ↦ ‖q‖ :=
            (norm_nonneg _).trans (Finset.le_sup' (fun q ↦ ‖q‖)
              (restrictPoint_mem_restrictDataset hx hI_sub))
          have hsup2 : (0 : ℝ) ≤ C₀.sup' hC₀_ne fun c ↦ ‖c‖ :=
            (norm_nonneg _).trans hle_sup
          have hfn := hfar_norm n
          have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          have hRdef : R = ((restrictDataset I X).sup' _ fun q ↦ ‖q‖) +
              (C₀.sup' hC₀_ne fun c ↦ ‖c‖) + 1 := rfl
          nlinarith
        let extra := (Finset.range (k - C₀.card)).image far
        have hdisj : Disjoint C₀ extra := by
          rw [Finset.disjoint_right]
          intro c hc
          obtain ⟨n, _, rfl⟩ := Finset.mem_image.1 hc
          exact hfar_notMem n
        refine ⟨C₀ ∪ extra, ?_, Finset.subset_union_left, fun q hq ↦ ?_⟩
        · rw [Finset.card_union_of_disjoint hdisj,
            Finset.card_image_of_injective _ hfar_inj, Finset.card_range]
          omega
        · apply le_antisymm
          · exact metricDistToSet_anti q hC₀_ne Finset.subset_union_left
          · rw [le_metricDistToSet_iff (hC₀_ne.mono Finset.subset_union_left)]
            intro c hc
            rcases Finset.mem_union.1 hc with hc0 | hce
            · exact metricDistToSet_le_dist hc0
            · obtain ⟨n, _, rfl⟩ := Finset.mem_image.1 hce
              exact (hfar_dist n q hq).le
      obtain ⟨C', hC'_card, hC₀_sub, hC'_dist⟩ := hpad
      have hx_in_rest : restrictPoint I x ∈ restrictDataset I X :=
        restrictPoint_mem_restrictDataset hx hI_sub
      have hdist_xI : r / Real.sqrt d ≤ metricDistToSet (restrictPoint I x) C₀ := by
        rw [le_metricDistToSet_iff hC₀_ne]
        intro c₀ hc₀
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hc₀
        rw [dist_restrictPoint_restrictCenter]
        have htc : t ⟨c, hc⟩ ∈ I :=
          hKI (Finset.mem_image.2 ⟨⟨c, hc⟩, Finset.mem_attach _ _, rfl⟩)
        exact (ht_bound ⟨c, hc⟩).trans (abs_sub_le_inducedCenterDist htc x c)
      have hcore_I := (isMetricKCenterCoreset_iff.1 (hY I hI_mem)).2 C' hC'_card
      have hsub_I := (isMetricKCenterCoreset_iff.1 (hY I hI_mem)).1
      have hle_max : r / Real.sqrt d ≤ α * metricMaxDistToSet (Y I) C' := by
        calc r / Real.sqrt d
            ≤ metricDistToSet (restrictPoint I x) C₀ := hdist_xI
          _ = metricDistToSet (restrictPoint I x) C' := (hC'_dist _ hx_in_rest).symm
          _ ≤ metricMaxDistToSet (restrictDataset I X) C' :=
              metricDistToSet_le_metricMaxDistToSet hx_in_rest
          _ ≤ α * metricMaxDistToSet (Y I) C' := hcore_I
      have hmax_Y : metricMaxDistToSet (Y I) C' ≤ maxDistToSet Yall C := by
        by_cases hYI : (Y I).Nonempty
        · rw [metricMaxDistToSet_le_iff hYI]
          intro y hy
          obtain ⟨p, hp_lift, hIp, hp_eq⟩ := hYlift_cov I hI_mem y hy
          have hp_all : p ∈ Yall := Finset.mem_biUnion.2 ⟨I, hI_mem, hp_lift⟩
          have hdist_p : metricDistToSet y C' ≤ distToSet p C := by
            rw [hC'_dist y (hsub_I hy), le_distToSet_iff hCne]
            intro c hc
            calc metricDistToSet y C₀
                ≤ dist y (restrictCenter I c) :=
                  metricDistToSet_le_dist (Finset.mem_image_of_mem _ hc)
              _ = dist (restrictPoint I p) (restrictCenter I c) := by rw [hp_eq]
              _ = inducedCenterDist I p c := dist_restrictPoint_restrictCenter I p c
              _ ≤ centerDist p c := inducedCenterDist_le_centerDist hIp c
          exact hdist_p.trans (distToSet_le_maxDistToSet hp_all C)
        · rw [Finset.not_nonempty_iff_eq_empty] at hYI
          rw [hYI, metricMaxDistToSet_empty]
          exact maxDistToSet_nonneg Yall C
      have hr_div : r / Real.sqrt d ≤ α * maxDistToSet Yall C :=
        hle_max.trans (mul_le_mul_of_nonneg_left hmax_Y hα)
      rw [div_le_iff₀ hhd_pos] at hr_div
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hXne
      rw [hXne, maxDistToSet_empty]
      exact mul_nonneg (mul_nonneg hα (Real.sqrt_nonneg _)) (maxDistToSet_nonneg Yall C)

/-- State of Algorithm 4 maintaining one `DynamicGonzalezState`
per coordinate subset `I ∈ ℐ` over a fixed coordinate family `ℐ`. -/
@[ext]
structure DynamicMissingKCenterState (d l : ℕ) (ℐ : Finset (Finset (Fin d))) where
  /-- Dynamic Gonzalez state on `X_{|I}` for each `I ∈ ℐ`. -/
  substates : ∀ I : ℐ, DynamicGonzalezState I.1.card l
  /-- Current active point set `X ⊆ ℝ_?^d`. -/
  active : Finset (MissingPoint d)

/-- Structural invariant of `DynamicMissingKCenterState`: each `substates I` satisfies
`DynamicGonzalezState.ValidInv` and stores the exact `I`-restricted active dataset. -/
def DynamicMissingKCenterState.ValidInv {d l : ℕ} {ℐ : Finset (Finset (Fin d))}
    (st : DynamicMissingKCenterState d l ℐ) : Prop :=
  ∀ I : ℐ, (st.substates I).ValidInv ∧
    (st.substates I).points = restrictDatasetFin I.1 st.active

/-- `Init` of Algorithm 4 (`main.tex:949-955`) given projection vectors `V I` for each `I ∈ ℐ`. -/
def DynamicMissingKCenterState.init {d l : ℕ} {ℐ : Finset (Finset (Fin d))}
    (V : ∀ I : ℐ, Fin l → EuclideanSpace ℝ (Fin I.1.card)) :
    DynamicMissingKCenterState d l ℐ :=
  ⟨fun I ↦ DynamicGonzalezState.init (V I), ∅⟩

/-- Point insertion into Algorithm 4 (`main.tex:956-962`). -/
noncomputable def DynamicMissingKCenterState.insertPoint {d l : ℕ} {ℐ : Finset (Finset (Fin d))}
    (st : DynamicMissingKCenterState d l ℐ) (x : MissingPoint d) :
    DynamicMissingKCenterState d l ℐ :=
  ⟨fun I ↦
    if I.1 ⊆ presentCoords x then
      (st.substates I).insertPoint (restrictPointFin I.1 x)
    else
      st.substates I,
   insert x st.active⟩

/-- Point deletion from Algorithm 4 (`main.tex:956-962`): deletes `x_{|I}` from `substates I`
when no other remaining active point shares the same `I`-restriction. -/
noncomputable def DynamicMissingKCenterState.deletePoint {d l : ℕ} {ℐ : Finset (Finset (Fin d))}
    (st : DynamicMissingKCenterState d l ℐ) (x : MissingPoint d) :
    DynamicMissingKCenterState d l ℐ :=
  let active' := st.active.erase x
  ⟨fun I ↦
    if I.1 ⊆ presentCoords x ∧ restrictPointFin I.1 x ∉ restrictDatasetFin I.1 active' then
      (st.substates I).deletePoint (restrictPointFin I.1 x)
    else
      st.substates I,
   active'⟩

/-- Apply a single insertion or deletion to `DynamicMissingKCenterState`. -/
noncomputable def DynamicMissingKCenterState.applyUpdate {d l : ℕ} {ℐ : Finset (Finset (Fin d))}
    (st : DynamicMissingKCenterState d l ℐ) (op : DynamicUpdateOp (MissingPoint d)) :
    DynamicMissingKCenterState d l ℐ :=
  if op.1 then st.insertPoint op.2 else st.deletePoint op.2

/-- Apply a sequence of adaptive updates to `DynamicMissingKCenterState`. -/
noncomputable def DynamicMissingKCenterState.applyUpdates {d l : ℕ} {ℐ : Finset (Finset (Fin d))}
    (st : DynamicMissingKCenterState d l ℐ) (ops : List (DynamicUpdateOp (MissingPoint d))) :
    DynamicMissingKCenterState d l ℐ :=
  ops.foldl DynamicMissingKCenterState.applyUpdate st

/-- Choose one active preimage `p ∈ st.active` for a restricted point `y ∈ restrictDatasetFin I`. -/
private noncomputable def liftOnePoint {d : ℕ} (I : Finset (Fin d))
    (X : Finset (MissingPoint d)) (y : EuclideanSpace ℝ (Fin I.card)) :
    Option (MissingPoint d) := by
  classical
  exact if h : ∃ p ∈ X, I ⊆ presentCoords p ∧ restrictPointFin I p = y then
    some (Classical.choose h)
  else
    none

/-- Lift each `y ∈ (st.substates I).getCoreset k` to a single representative in `st.active`. -/
noncomputable def DynamicMissingKCenterState.liftCoresetFor {d l : ℕ}
    {ℐ : Finset (Finset (Fin d))} (st : DynamicMissingKCenterState d l ℐ)
    (k : ℕ) (I : ℐ) : Finset (MissingPoint d) :=
  ((st.substates I).getCoreset k).biUnion fun y ↦
    match liftOnePoint I.1 st.active y with
    | some p => {p}
    | none => ∅

/-- `Get-Coreset` of Algorithm 4 (`main.tex:963-966`): union of single-representative lifts across
all `I ∈ ℐ`. -/
noncomputable def DynamicMissingKCenterState.getCoreset {d l : ℕ}
    {ℐ : Finset (Finset (Fin d))} (st : DynamicMissingKCenterState d l ℐ) (k : ℕ) :
    Finset (MissingPoint d) :=
  ℐ.attach.biUnion fun I ↦ st.liftCoresetFor k I

/-- Total per-update AVL visits across all `I ∈ ℐ`. -/
noncomputable def DynamicMissingKCenterState.updateTreeVisits {d l : ℕ}
    {ℐ : Finset (Finset (Fin d))} (st : DynamicMissingKCenterState d l ℐ)
    (op : DynamicUpdateOp (MissingPoint d)) : ℕ :=
  ∑ I : ℐ, (st.substates I).updateTreeVisits (op.1, restrictPointFin I.1 op.2)

/-- Total `Get-Coreset` AVL visits across all `I ∈ ℐ`. -/
noncomputable def DynamicMissingKCenterState.getCoresetVisits {d l : ℕ}
    {ℐ : Finset (Finset (Fin d))} (st : DynamicMissingKCenterState d l ℐ) (k : ℕ) : ℕ :=
  ∑ I : ℐ, (st.substates I).getCoresetVisits k

/-- Total per-update full coordinate + AVL operations across all `I ∈ ℐ`
(Algorithm 4 + Algorithm 5). -/
noncomputable def DynamicMissingKCenterState.perUpdateFullOps {d l : ℕ}
    {ℐ : Finset (Finset (Fin d))} (st : DynamicMissingKCenterState d l ℐ) (k : ℕ)
    (op : DynamicUpdateOp (MissingPoint d)) : ℕ :=
  ∑ I : ℐ, ((st.substates I).updateTreeVisits (op.1, restrictPointFin I.1 op.2) +
    DynamicGonzalezState.updateInnerProdOps I.1.card l + (st.substates I).getCoresetFullOps k)

private lemma mem_restrictDatasetFin {d : ℕ} {I : Finset (Fin d)}
    {X : Finset (MissingPoint d)} {y : EuclideanSpace ℝ (Fin I.card)} :
    y ∈ restrictDatasetFin I X ↔ ∃ p ∈ X, I ⊆ presentCoords p ∧ restrictPointFin I p = y := by
  classical
  simp only [restrictDatasetFin, Finset.mem_image, mem_restrictDataset]
  constructor
  · rintro ⟨q, ⟨p, hp, hIp, rfl⟩, rfl⟩
    exact ⟨p, hp, hIp, rfl⟩
  · rintro ⟨p, hp, hIp, rfl⟩
    exact ⟨restrictPoint I p, ⟨p, hp, hIp, rfl⟩, rfl⟩

theorem DynamicMissingKCenterState.active_init {d l : ℕ} {ℐ : Finset (Finset (Fin d))}
    (V : ∀ I : ℐ, Fin l → EuclideanSpace ℝ (Fin I.1.card)) :
    (DynamicMissingKCenterState.init V).active = ∅ := by rfl

theorem DynamicMissingKCenterState.active_applyUpdate_true {d l : ℕ}
    {ℐ : Finset (Finset (Fin d))} (st : DynamicMissingKCenterState d l ℐ) (x : MissingPoint d) :
    (st.applyUpdate (true, x)).active = insert x st.active := by
  simp [applyUpdate, insertPoint]

theorem DynamicMissingKCenterState.active_applyUpdate_false {d l : ℕ}
    {ℐ : Finset (Finset (Fin d))} (st : DynamicMissingKCenterState d l ℐ) (x : MissingPoint d) :
    (st.applyUpdate (false, x)).active = st.active.erase x := by
  simp [applyUpdate, deletePoint]

theorem DynamicMissingKCenterState.applyUpdates_nil {d l : ℕ} {ℐ : Finset (Finset (Fin d))}
    (st : DynamicMissingKCenterState d l ℐ) :
    st.applyUpdates [] = st := by rfl

theorem DynamicMissingKCenterState.applyUpdates_cons {d l : ℕ} {ℐ : Finset (Finset (Fin d))}
    (st : DynamicMissingKCenterState d l ℐ) (op : DynamicUpdateOp (MissingPoint d))
    (rest : List (DynamicUpdateOp (MissingPoint d))) :
    st.applyUpdates (op :: rest) = (st.applyUpdate op).applyUpdates rest := by rfl

theorem DynamicMissingKCenterState.applyUpdates_append {d l : ℕ} {ℐ : Finset (Finset (Fin d))}
    (st : DynamicMissingKCenterState d l ℐ) (ops₁ ops₂ : List (DynamicUpdateOp (MissingPoint d))) :
    st.applyUpdates (ops₁ ++ ops₂) = (st.applyUpdates ops₁).applyUpdates ops₂ := by
  simp [applyUpdates]

theorem DynamicMissingKCenterState.validInv_init {d l : ℕ} {ℐ : Finset (Finset (Fin d))}
    (V : ∀ I : ℐ, Fin l → EuclideanSpace ℝ (Fin I.1.card)) :
    (DynamicMissingKCenterState.init V).ValidInv := by
  intro I
  refine ⟨DynamicGonzalezState.validInv_init (V I), ?_⟩
  ext y
  simp [init, DynamicGonzalezState.points_init, mem_restrictDatasetFin]

theorem DynamicMissingKCenterState.validInv_insertPoint {d l : ℕ} {ℐ : Finset (Finset (Fin d))}
    {st : DynamicMissingKCenterState d l ℐ} (h : st.ValidInv) (x : MissingPoint d) :
    (st.insertPoint x).ValidInv := by
  classical
  intro I
  obtain ⟨hinvI, hptsI⟩ := h I
  unfold insertPoint
  dsimp only
  split_ifs with hIx
  · refine ⟨DynamicGonzalezState.validInv_insertPoint hinvI _, ?_⟩
    rw [DynamicGonzalezState.points_insertPoint, hptsI]
    ext y
    simp only [Finset.mem_insert, mem_restrictDatasetFin]
    constructor
    · rintro (rfl | ⟨p, hp, hIp, rfl⟩)
      · exact ⟨x, Or.inl rfl, hIx, rfl⟩
      · exact ⟨p, Or.inr hp, hIp, rfl⟩
    · rintro ⟨p, rfl | hp, hIp, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨p, hp, hIp, rfl⟩
  · refine ⟨hinvI, ?_⟩
    rw [hptsI]
    ext y
    simp only [mem_restrictDatasetFin, Finset.mem_insert]
    constructor
    · rintro ⟨p, hp, hIp, rfl⟩
      exact ⟨p, Or.inr hp, hIp, rfl⟩
    · rintro ⟨p, rfl | hp, hIp, rfl⟩
      · exact absurd hIp hIx
      · exact ⟨p, hp, hIp, rfl⟩

theorem DynamicMissingKCenterState.validInv_deletePoint {d l : ℕ} {ℐ : Finset (Finset (Fin d))}
    {st : DynamicMissingKCenterState d l ℐ} (h : st.ValidInv) (x : MissingPoint d) :
    (st.deletePoint x).ValidInv := by
  classical
  intro I
  obtain ⟨hinvI, hptsI⟩ := h I
  unfold deletePoint
  dsimp only
  split_ifs with hcond
  · refine ⟨DynamicGonzalezState.validInv_deletePoint hinvI _, ?_⟩
    rw [DynamicGonzalezState.points_deletePoint, hptsI]
    ext y
    simp only [Finset.mem_erase, mem_restrictDatasetFin]
    constructor
    · rintro ⟨hne, p, hp, hIp, rfl⟩
      have hpx : p ≠ x := fun hEq ↦ hne (by subst hEq; rfl)
      exact ⟨p, ⟨hpx, hp⟩, hIp, rfl⟩
    · rintro ⟨p, ⟨hpx, hp⟩, hIp, rfl⟩
      refine ⟨fun hEq ↦ hcond.2 ?_, p, hp, hIp, rfl⟩
      exact mem_restrictDatasetFin.2 ⟨p, Finset.mem_erase.2 ⟨hpx, hp⟩, hIp, hEq⟩
  · refine ⟨hinvI, ?_⟩
    rw [hptsI]
    ext y
    simp only [mem_restrictDatasetFin, Finset.mem_erase]
    constructor
    · rintro ⟨p, hp, hIp, rfl⟩
      by_cases hpx : p = x
      · subst hpx
        push Not at hcond
        have hmem := hcond hIp
        obtain ⟨p', hp', hIp', hEq'⟩ := mem_restrictDatasetFin.1 hmem
        exact ⟨p', Finset.mem_erase.1 hp', hIp', hEq'⟩
      · exact ⟨p, ⟨hpx, hp⟩, hIp, rfl⟩
    · rintro ⟨p, ⟨_, hp⟩, hIp, rfl⟩
      exact ⟨p, hp, hIp, rfl⟩

theorem DynamicMissingKCenterState.validInv_applyUpdate {d l : ℕ} {ℐ : Finset (Finset (Fin d))}
    {st : DynamicMissingKCenterState d l ℐ} (h : st.ValidInv)
    (op : DynamicUpdateOp (MissingPoint d)) :
    (st.applyUpdate op).ValidInv := by
  unfold applyUpdate
  split_ifs
  · exact DynamicMissingKCenterState.validInv_insertPoint h op.2
  · exact DynamicMissingKCenterState.validInv_deletePoint h op.2

theorem DynamicMissingKCenterState.validInv_applyUpdates {d l : ℕ} {ℐ : Finset (Finset (Fin d))}
    {st : DynamicMissingKCenterState d l ℐ} (h : st.ValidInv)
    (ops : List (DynamicUpdateOp (MissingPoint d))) :
    (st.applyUpdates ops).ValidInv := by
  induction ops generalizing st with
  | nil => exact h
  | cons op rest ih => exact ih (DynamicMissingKCenterState.validInv_applyUpdate h op)

theorem DynamicMissingKCenterState.active_subset_of_applyUpdates {d l : ℕ}
    {ℐ : Finset (Finset (Fin d))} {st : DynamicMissingKCenterState d l ℐ}
    {U : Finset (MissingPoint d)} (hsub : st.active ⊆ U)
    (ops : List (DynamicUpdateOp (MissingPoint d)))
    (hops : ∀ op ∈ ops, op.1 = true → op.2 ∈ U) :
    (st.applyUpdates ops).active ⊆ U := by
  induction ops generalizing st with
  | nil => exact hsub
  | cons op rest ih =>
    apply ih
    · unfold applyUpdate
      split_ifs with h1
      · intro x hx
        simp only [insertPoint, Finset.mem_insert] at hx
        rcases hx with rfl | hx'
        · exact hops op (by simp) h1
        · exact hsub hx'
      · intro x hx
        simp only [deletePoint] at hx
        exact hsub (Finset.mem_of_mem_erase hx)
    · intro op' hop' h1
      exact hops op' (List.mem_cons_of_mem op hop') h1

/-- Projection vectors of each `substates I` remain invariant across arbitrary update sequences. -/
theorem DynamicMissingKCenterState.vectors_applyUpdates {d l : ℕ} {ℐ : Finset (Finset (Fin d))}
    (st : DynamicMissingKCenterState d l ℐ) (ops : List (DynamicUpdateOp (MissingPoint d)))
    (I : ℐ) :
    ((st.applyUpdates ops).substates I).vectors = (st.substates I).vectors := by
  induction ops generalizing st with
  | nil => rfl
  | cons op rest ih =>
    rw [applyUpdates, List.foldl_cons]
    refine (ih (st.applyUpdate op)).trans ?_
    unfold applyUpdate
    split_ifs
    · unfold insertPoint; dsimp only
      split_ifs
      · exact DynamicGonzalezState.vectors_insertPoint _ _
      · rfl
    · unfold deletePoint; dsimp only
      split_ifs
      · exact DynamicGonzalezState.vectors_deletePoint _ _
      · rfl

/-- `Get-Coreset(k)` of Algorithm 4 returns a subset of `st.active` of size at most
`(k + 1) * ℐ.card`. -/
theorem DynamicMissingKCenterState.getCoreset_subset_and_card {d l : ℕ} (hl : 1 ≤ l)
    {ℐ : Finset (Finset (Fin d))} {st : DynamicMissingKCenterState d l ℐ} (hinv : st.ValidInv)
    (k : ℕ) :
    st.getCoreset k ⊆ st.active ∧ (st.getCoreset k).card ≤ (k + 1) * ℐ.card := by
  classical
  have hlift_sub : ∀ I : ℐ, st.liftCoresetFor k I ⊆ st.active := by
    intro I p hp
    unfold liftCoresetFor at hp
    obtain ⟨y, _, hpy⟩ := Finset.mem_biUnion.1 hp
    unfold liftOnePoint at hpy
    split_ifs at hpy with hex
    · simp only [Finset.mem_singleton] at hpy
      exact hpy ▸ (Classical.choose_spec hex).1
    · exact absurd hpy (Finset.notMem_empty p)
  have hlift_card : ∀ I : ℐ, (st.liftCoresetFor k I).card ≤ k + 1 := by
    intro I
    unfold liftCoresetFor
    calc (((st.substates I).getCoreset k).biUnion fun y ↦
            match liftOnePoint I.1 st.active y with
            | some p => {p}
            | none => ∅).card
        ≤ ∑ y ∈ (st.substates I).getCoreset k,
            (match liftOnePoint I.1 st.active y with
              | some p => ({p} : Finset (MissingPoint d))
              | none => ∅).card := Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ (st.substates I).getCoreset k, 1 := by
          refine Finset.sum_le_sum fun y _ ↦ ?_
          cases liftOnePoint I.1 st.active y <;> simp
      _ = ((st.substates I).getCoreset k).card := by simp
      _ ≤ k + 1 := ((st.substates I).getCoreset_subset_and_card hl (hinv I).1 k).2
  refine ⟨?_, ?_⟩
  · intro p hp
    obtain ⟨I, _, hpI⟩ := Finset.mem_biUnion.1 hp
    exact hlift_sub I hpI
  · calc (st.getCoreset k).card
        ≤ ∑ I ∈ ℐ.attach, (st.liftCoresetFor k I).card := Finset.card_biUnion_le
      _ ≤ ∑ _I ∈ ℐ.attach, (k + 1) := Finset.sum_le_sum fun I _ ↦ hlift_card I
      _ = (k + 1) * ℐ.card := by rw [Finset.sum_const, Finset.card_attach, smul_eq_mul, mul_comm]

/-- Whenever `ℐ` is a strong `(j, k, d)`-family and `st.active` is a nonempty set of `j`-points,
Algorithm 4's `getCoreset k` is nonempty. -/
theorem DynamicMissingKCenterState.getCoreset_nonempty {d j k l : ℕ} (hl : 1 ≤ l)
    {ℐ : Finset (Finset (Fin d))} (hℐ : IsStrongJKDFamily j k d ℐ)
    {st : DynamicMissingKCenterState d l ℐ} (hinv : st.ValidInv)
    (hJ : ∀ x ∈ st.active, IsJPoint j x) (hne : st.active.Nonempty) :
    (st.getCoreset k).Nonempty := by
  classical
  obtain ⟨x, hx⟩ := hne
  have hJcard : (missingCoords x).card ≤ j := isJPoint_iff.1 (hJ x hx)
  obtain ⟨I, hI_mem, hIJ, _⟩ := isStrongJKDFamily_iff.1 hℐ
    (missingCoords x) ∅ (Finset.disjoint_empty_right _) hJcard (Nat.zero_le k)
  have hIsub : I ⊆ presentCoords x := by
    intro i hi
    rw [mem_presentCoords_iff_ne_none]
    intro hnone
    exact Finset.disjoint_left.1 hIJ hi (mem_missingCoords.2 hnone)
  have hpts_ne : (st.substates ⟨I, hI_mem⟩).points.Nonempty := by
    rw [(hinv ⟨I, hI_mem⟩).2]
    exact ⟨restrictPointFin I x, mem_restrictDatasetFin.2 ⟨x, hx, hIsub, rfl⟩⟩
  obtain ⟨y, hy⟩ :=
    (st.substates ⟨I, hI_mem⟩).getCoreset_nonempty hl (hinv ⟨I, hI_mem⟩).1 hpts_ne k
  have hy_in : y ∈ restrictDatasetFin I st.active := by
    have :=
      ((st.substates ⟨I, hI_mem⟩).getCoreset_subset_and_card hl (hinv ⟨I, hI_mem⟩).1 k).1 hy
    rwa [(hinv ⟨I, hI_mem⟩).2] at this
  have hex : ∃ p ∈ st.active, I ⊆ presentCoords p ∧ restrictPointFin I p = y :=
    mem_restrictDatasetFin.1 hy_in
  refine ⟨Classical.choose hex, Finset.mem_biUnion.2 ⟨⟨I, hI_mem⟩, Finset.mem_attach _ _, ?_⟩⟩
  unfold liftCoresetFor
  refine Finset.mem_biUnion.2 ⟨y, hy, ?_⟩
  simp only [liftOnePoint, hex, ↓reduceDIte, Finset.mem_singleton]

/-- Per-update full operation bound for Algorithm 4:
`≤ ℐ.card * (2 l log₂(q + 1) + l d + 4 (k + 1) max 1 k · l log₂(q + 1) + (k + 1) k l d)`. -/
theorem DynamicMissingKCenterState.perUpdateFullOps_le {d l : ℕ} {ℐ : Finset (Finset (Fin d))}
    {st : DynamicMissingKCenterState d l ℐ} (hinv : st.ValidInv) {q : ℕ}
    (hq : st.active.card ≤ q) (k : ℕ) (op : DynamicUpdateOp (MissingPoint d)) :
    st.perUpdateFullOps k op ≤
      ℐ.card * (2 * l * Nat.log 2 (q + 1) + l * d +
        4 * (k + 1) * max 1 k * l * Nat.log 2 (q + 1) + (k + 1) * k * l * d) := by
  have hterm : ∀ I : ℐ,
      (st.substates I).updateTreeVisits (op.1, restrictPointFin I.1 op.2) +
        DynamicGonzalezState.updateInnerProdOps I.1.card l +
        (st.substates I).getCoresetFullOps k ≤
      2 * l * Nat.log 2 (q + 1) + l * d +
        4 * (k + 1) * max 1 k * l * Nat.log 2 (q + 1) + (k + 1) * k * l * d := by
    intro I
    have hcard_I : (st.substates I).points.card ≤ q := by
      rw [(hinv I).2]
      exact (restrictDatasetFin_card_le I.1 st.active).trans hq
    have hI_le_d : I.1.card ≤ d :=
      (Finset.card_le_univ I.1).trans_eq (Fintype.card_fin d)
    have h1 := (st.substates I).updateTreeVisits_le (hinv I).1 hcard_I
      (op.1, restrictPointFin I.1 op.2)
    have h2 : DynamicGonzalezState.updateInnerProdOps I.1.card l ≤ l * d := by
      rw [DynamicGonzalezState.updateInnerProdOps_eq]
      exact Nat.mul_le_mul_left l hI_le_d
    have h3 := (st.substates I).getCoresetVisits_le (hinv I).1 hcard_I k
    have h4 : (k + 1) * k * l * I.1.card ≤ (k + 1) * k * l * d :=
      Nat.mul_le_mul_left _ hI_le_d
    rw [DynamicGonzalezState.getCoresetFullOps_eq]
    omega
  calc st.perUpdateFullOps k op
      ≤ ∑ _I : ℐ, (2 * l * Nat.log 2 (q + 1) + l * d +
          4 * (k + 1) * max 1 k * l * Nat.log 2 (q + 1) + (k + 1) * k * l * d) :=
        Finset.sum_le_sum fun I _ ↦ hterm I
    _ = ℐ.card * (2 * l * Nat.log 2 (q + 1) + l * d +
          4 * (k + 1) * max 1 k * l * Nat.log 2 (q + 1) + (k + 1) * k * l * d) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]

/-- Deterministic coreset guarantee for Algorithm 4: given a strong `(j, k, d)`-family `ℐ`,
if every `substates I` satisfies the `α`-coreset property on `restrictDatasetFin I.1 st.active`,
then `st.getCoreset k` is an `α √d`-coreset for `k`-Center on `st.active`. -/
theorem dynamicMissingKCenter_isCoreset_of_sub {d j k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    {α : ℝ} (hα : 0 ≤ α)
    {ℐ : Finset (Finset (Fin d))} (hℐ : IsStrongJKDFamily j k d ℐ)
    {st : DynamicMissingKCenterState d l ℐ} (hinv : st.ValidInv)
    (hJ : ∀ x ∈ st.active, IsJPoint j x)
    (hsub : ∀ I : ℐ,
      IsMetricKCenterCoreset k α (restrictDatasetFin I.1 st.active)
        ((st.substates I).getCoreset k)) :
    IsKCenterCoreset k (α * Real.sqrt d) st.active (st.getCoreset k) := by
  classical
  let Y : ∀ I : Finset (Fin d), Finset (EuclideanSpace ℝ I) := fun I ↦
    if hI : I ∈ ℐ then ((st.substates ⟨I, hI⟩).getCoreset k).image (restrictFromFin I) else ∅
  let Ylift : Finset (Fin d) → Finset (MissingPoint d) := fun I ↦
    if hI : I ∈ ℐ then st.liftCoresetFor k ⟨I, hI⟩ else ∅
  have hY : ∀ I ∈ ℐ, IsMetricKCenterCoreset k α (restrictDataset I st.active) (Y I) := by
    intro I hI
    simp only [Y, hI, ↓reduceDIte]
    exact isMetricKCenterCoreset_fromFin hk I (hsub ⟨I, hI⟩)
  have hYlift_sub : ∀ I ∈ ℐ, Ylift I ⊆ st.active := by
    intro I hI
    simp only [Ylift, hI, ↓reduceDIte]
    intro p hp
    have hmem : p ∈ st.getCoreset k := Finset.mem_biUnion.2 ⟨⟨I, hI⟩, Finset.mem_attach _ _, hp⟩
    exact (st.getCoreset_subset_and_card hl hinv k).1 hmem
  have hYlift_cov : ∀ I ∈ ℐ, ∀ y ∈ Y I,
      ∃ p ∈ Ylift I, I ⊆ presentCoords p ∧ restrictPoint I p = y := by
    intro I hI y hy
    simp only [Y, hI, ↓reduceDIte, Finset.mem_image] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    have hz_in : z ∈ restrictDatasetFin I st.active := by
      have := ((st.substates ⟨I, hI⟩).getCoreset_subset_and_card hl (hinv ⟨I, hI⟩).1 k).1 hz
      rwa [(hinv ⟨I, hI⟩).2] at this
    have hex : ∃ p ∈ st.active, I ⊆ presentCoords p ∧ restrictPointFin I p = z :=
      mem_restrictDatasetFin.1 hz_in
    let p := Classical.choose hex
    obtain ⟨hp_act, hpI, hp_eq⟩ := Classical.choose_spec hex
    refine ⟨p, ?_, hpI, ?_⟩
    · simp only [Ylift, hI, ↓reduceDIte, DynamicMissingKCenterState.liftCoresetFor]
      refine Finset.mem_biUnion.2 ⟨z, hz, ?_⟩
      simp only [liftOnePoint, hex, ↓reduceDIte, Finset.mem_singleton]
      rfl
    · calc restrictPoint I p
          = restrictFromFin I (restrictPointFin I p) := (restrictFromFin_restrictToFin I _).symm
        _ = restrictFromFin I z := by rw [hp_eq]
  have hbi_eq : ℐ.biUnion Ylift = st.getCoreset k := by
    ext p
    simp only [Finset.mem_biUnion, DynamicMissingKCenterState.getCoreset, Finset.mem_attach,
      true_and, Subtype.exists]
    constructor
    · rintro ⟨I, hI, hp⟩
      simp only [Ylift, hI, ↓reduceDIte] at hp
      exact ⟨I, hI, hp⟩
    · rintro ⟨I, hI, hp⟩
      exact ⟨I, hI, by simp only [Ylift, hI, ↓reduceDIte]; exact hp⟩
  rw [← hbi_eq]
  exact strongFamily2coreset_of_reps hk hα hℐ hJ Y hY Ylift hYlift_sub hYlift_cov

/-- **Lemma 3.6 (`\label{lemma:dynamic_full}`, fixed strong family form)**:
Given any strong `(j, k, d)`-family `ℐ`, fixed universe `U ⊆ ℝ_?^d` of `j`-points with
`U.card ≤ q`, `1 ≤ k`, `0 < δ`, and
`l ≥ max 1 (projectionVectorCount q k (δ / max 1 ℐ.card))`, sampling `l` independent standard
Gaussian vectors for each `I ∈ ℐ` guarantees with failure probability at most `δ` that for EVERY
adaptive sequence of insertions/deletions from `U`, Algorithm 4 maintains a subset `Y ⊆ P` of size
`≤ (k + 1) * ℐ.card` that is a `((1 + 16 √2 · k · √(log (max 1 q))) * √d)`-coreset for `k`-Center
on `P`. -/
theorem lemma_dynamic_missing_kcenter_given_family {d j k l q : ℕ} (hk : 1 ≤ k) (hl1 : 1 ≤ l)
    {ℐ : Finset (Finset (Fin d))} (hℐ : IsStrongJKDFamily j k d ℐ)
    {U : Finset (MissingPoint d)} (hU_j : ∀ x ∈ U, IsJPoint j x) (hUq : U.card ≤ q)
    {δ : ℝ} (hδ : 0 < δ)
    (hl : ∀ I : ℐ, projectionVectorCount (restrictDatasetFin I.1 U).card k
      (δ / (max 1 ℐ.card : ℕ)) ≤ l) :
    (Measure.pi fun I : ℐ ↦
        Measure.pi fun _ : Fin l ↦ stdGaussian (EuclideanSpace ℝ (Fin I.1.card)))
      {V | ¬ ∀ ops : List (DynamicUpdateOp (MissingPoint d)),
        (∀ op ∈ ops, op.1 = true → op.2 ∈ U) →
          let st := (DynamicMissingKCenterState.init V).applyUpdates ops
          (st.getCoreset k).card ≤ (k + 1) * ℐ.card ∧
          IsKCenterCoreset k
            ((1 + 16 * Real.sqrt 2 * (k : ℝ) * Real.sqrt (Real.log (max 1 q : ℕ))) *
              Real.sqrt d)
            st.active (st.getCoreset k)} ≤ ENNReal.ofReal δ := by
  set μI : ∀ I : ℐ, Measure (Fin l → EuclideanSpace ℝ (Fin I.1.card)) := fun I ↦
    Measure.pi fun _ : Fin l ↦ stdGaussian (EuclideanSpace ℝ (Fin I.1.card))
  set μ := Measure.pi μI
  set δI : ℝ := δ / (max 1 ℐ.card : ℕ)
  have hδI_pos : 0 < δI := by
    dsimp only [δI]
    have : 0 < (max 1 ℐ.card : ℕ) := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
    positivity
  set α : ℝ := 1 + 16 * Real.sqrt 2 * (k : ℝ) * Real.sqrt (Real.log (max 1 q : ℕ))
  have hα_nonneg : 0 ≤ α := by dsimp only [α]; positivity
  -- Define the per-`I` good event matching `lemma_dynamic_gonzalez`.
  let badI : ∀ I : ℐ, Set (Fin l → EuclideanSpace ℝ (Fin I.1.card)) := fun I ↦
    {vI | ¬ ∀ opsI : List (DynamicUpdateOp (EuclideanSpace ℝ (Fin I.1.card))),
      (∀ op ∈ opsI, op.1 = true → op.2 ∈ restrictDatasetFin I.1 U) →
        let stI := (DynamicGonzalezState.init vI).applyUpdates opsI
        (stI.getCoreset k).card ≤ k + 1 ∧
        IsMetricKCenterCoreset k α stI.points (stI.getCoreset k)}
  -- Key observation: every state `(DynamicMissingKCenterState.init V).applyUpdates ops` has
  -- `st.substates I = (DynamicGonzalezState.init (V I)).applyUpdates opsI` for some valid `opsI`!
  have hsubstate_reachable : ∀ (V : ∀ I : ℐ, Fin l → EuclideanSpace ℝ (Fin I.1.card))
      (ops : List (DynamicUpdateOp (MissingPoint d))),
      (∀ op ∈ ops, op.1 = true → op.2 ∈ U) →
      ∀ I : ℐ, ∃ opsI : List (DynamicUpdateOp (EuclideanSpace ℝ (Fin I.1.card))),
        (∀ op ∈ opsI, op.1 = true → op.2 ∈ restrictDatasetFin I.1 U) ∧
        ((DynamicMissingKCenterState.init V).applyUpdates ops).substates I =
          (DynamicGonzalezState.init (V I)).applyUpdates opsI := by
    intro V ops hops I
    -- Induct on `ops` from the end (`List.reverseRecOn`).
    induction ops using List.reverseRecOn with
    | nil =>
      exact ⟨[], fun _ h ↦ by simp at h, by
        rw [DynamicGonzalezState.applyUpdates_nil]; rfl⟩
    | append_singleton initOps op ih =>
      have hinit : ∀ op' ∈ initOps, op'.1 = true → op'.2 ∈ U :=
        fun op' h' ↦ hops op' (List.mem_append_left _ h')
      obtain ⟨opsI, hopsI, heq⟩ := ih hinit
      have hstep :
          (DynamicMissingKCenterState.init V).applyUpdates (initOps ++ [op]) =
            ((DynamicMissingKCenterState.init V).applyUpdates initOps).applyUpdate op := by
        simp [DynamicMissingKCenterState.applyUpdates]
      rw [hstep]
      set st0 := (DynamicMissingKCenterState.init V).applyUpdates initOps
      unfold DynamicMissingKCenterState.applyUpdate
      split_ifs with h1
      · unfold DynamicMissingKCenterState.insertPoint
        dsimp only
        split_ifs with hIx
        · refine ⟨opsI ++ [(true, restrictPointFin I.1 op.2)], ?_, ?_⟩
          · intro op' hop' htrue
            rcases List.mem_append.1 hop' with h' | h'
            · exact hopsI op' h' htrue
            · simp only [List.mem_singleton] at h'
              rw [h']
              exact mem_restrictDatasetFin.2
                ⟨op.2, hops op (by simp) h1, hIx, rfl⟩
          · rw [DynamicGonzalezState.applyUpdates_append_singleton,
              DynamicGonzalezState.applyUpdate_true, ← heq]
        · exact ⟨opsI, hopsI, heq⟩
      · unfold DynamicMissingKCenterState.deletePoint
        dsimp only
        split_ifs with hcond
        · refine ⟨opsI ++ [(false, restrictPointFin I.1 op.2)], ?_, ?_⟩
          · intro op' hop' htrue
            rcases List.mem_append.1 hop' with h' | h'
            · exact hopsI op' h' htrue
            · simp only [List.mem_singleton] at h'
              rw [h'] at htrue
              simp at htrue
          · rw [DynamicGonzalezState.applyUpdates_append_singleton,
              DynamicGonzalezState.applyUpdate_false, ← heq]
        · exact ⟨opsI, hopsI, heq⟩
  -- Union bound over `I : ℐ`.
  have hsub_union :
      {V : ∀ I : ℐ, Fin l → EuclideanSpace ℝ (Fin I.1.card) |
        ¬ ∀ ops : List (DynamicUpdateOp (MissingPoint d)),
          (∀ op ∈ ops, op.1 = true → op.2 ∈ U) →
            let st := (DynamicMissingKCenterState.init V).applyUpdates ops
            (st.getCoreset k).card ≤ (k + 1) * ℐ.card ∧
            IsKCenterCoreset k (α * Real.sqrt d) st.active (st.getCoreset k)} ⊆
      ⋃ I : ℐ, (fun V : ∀ J : ℐ, Fin l → EuclideanSpace ℝ (Fin J.1.card) ↦ V I) ⁻¹' badI I := by
    intro V hfail
    by_contra hnone
    simp only [Set.mem_iUnion, Set.mem_preimage, not_exists] at hnone
    apply hfail
    intro ops hops
    set st := (DynamicMissingKCenterState.init V).applyUpdates ops
    have hinv : st.ValidInv :=
      DynamicMissingKCenterState.validInv_applyUpdates
        (DynamicMissingKCenterState.validInv_init V) ops
    have hact_sub : st.active ⊆ U :=
      DynamicMissingKCenterState.active_subset_of_applyUpdates (Finset.empty_subset U) ops hops
    refine ⟨(st.getCoreset_subset_and_card hl1 hinv k).2,
      dynamicMissingKCenter_isCoreset_of_sub hk hl1 hα_nonneg hℐ hinv
        (fun x hx ↦ hU_j x (hact_sub hx)) fun I ↦ ?_⟩
    obtain ⟨opsI, hopsI, hstI⟩ := hsubstate_reachable V ops hops I
    have hgoodI := hnone I
    simp only [badI, Set.mem_ofPred_eq, not_not] at hgoodI
    have hcoreI := (hgoodI opsI hopsI).2
    rw [← hstI, (hinv I).2] at hcoreI
    exact hcoreI
  have hproj_meas : ∀ I : ℐ,
      μ ((fun V : ∀ J : ℐ, Fin l → EuclideanSpace ℝ (Fin J.1.card) ↦ V I) ⁻¹' badI I) ≤
        ENNReal.ofReal δI := by
    intro I
    have hmp := measurePreserving_eval μI I
    have heq : μ ((fun V ↦ V I) ⁻¹' badI I) = μI I (badI I) := by
      -- Since `μI` are probability measures, `measurePreserving_eval` preserves outer measure
      -- (and `preimage` equals `Set.univ.pi` with `badI I` at coordinate `I`).
      have hset : (fun V : ∀ J : ℐ, Fin l → EuclideanSpace ℝ (Fin J.1.card) ↦ V I) ⁻¹' badI I =
          Set.univ.pi fun J : ℐ ↦ if h : J = I then h ▸ badI I else Set.univ := by
        ext V
        simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
        constructor
        · intro hV J
          split_ifs with h
          · subst h; exact hV
          · trivial
        · intro hV
          simpa using hV I
      rw [hset, Measure.pi_pi]
      calc ∏ J : ℐ, μI J (if h : J = I then h ▸ badI I else Set.univ)
          = μI I (badI I) * ∏ J ∈ Finset.univ.erase I, μI J Set.univ := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ I)]
            simp only [↓reduceDIte]
            congr 1
            refine Finset.prod_congr rfl fun J hJ ↦ ?_
            have hne : J ≠ I := (Finset.mem_erase.1 hJ).1
            simp [hne]
        _ = μI I (badI I) := by simp [measure_univ]
    rw [heq]
    exact lemma_dynamic_gonzalez hk hl1
      ((restrictDatasetFin_card_le I.1 U).trans hUq) hδI_pos (hl I)
  calc μ {V | ¬ ∀ ops : List (DynamicUpdateOp (MissingPoint d)),
          (∀ op ∈ ops, op.1 = true → op.2 ∈ U) →
            let st := (DynamicMissingKCenterState.init V).applyUpdates ops
            (st.getCoreset k).card ≤ (k + 1) * ℐ.card ∧
            IsKCenterCoreset k (α * Real.sqrt d) st.active (st.getCoreset k)}
      ≤ μ (⋃ I : ℐ, (fun V ↦ V I) ⁻¹' badI I) := measure_mono hsub_union
    _ ≤ ∑ I : ℐ, μ ((fun V ↦ V I) ⁻¹' badI I) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _I : ℐ, ENNReal.ofReal δI := Finset.sum_le_sum fun I _ ↦ hproj_meas I
    _ = (ℐ.card : ℝ≥0∞) * ENNReal.ofReal δI := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    _ = ENNReal.ofReal ((ℐ.card : ℝ) * δI) := by
        rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ENNReal.ofReal δ := by
        apply ENNReal.ofReal_le_ofReal
        dsimp only [δI]
        rw [mul_div_assoc', div_le_iff₀ (by
          have : 0 < (max 1 ℐ.card : ℕ) := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
          positivity)]
        have hle : (ℐ.card : ℝ) ≤ (max 1 ℐ.card : ℕ) := by exact_mod_cast le_max_right 1 ℐ.card
        nlinarith

/-- **Lemma 3.6 (`\label{lemma:dynamic_full}`, Full Dynamic Missing-Value $k$-Center Coreset)**:
For any `d ≥ 1, j ≥ 1, k ≥ 1`, failure probability `δ > 0`, and fixed universe `U ⊆ ℝ_?^d` of
`j`-points with `|U| ≤ q`, there exists a strong `(j, k, d)`-family `ℐ` of size
`|ℐ| ≤ if 2 ≤ d then familySampleCount j k d else 2` (and for `d ≥ 2`, `randomFamilyPMF` produces
such `ℐ` with probability `≥ 1 - 1 / d^{j+k} ≥ 3/4`) such that with `l` Gaussian projections per
`I ∈ ℐ`, Algorithm 4 succeeds with probability `≥ 1 - δ` on ALL adaptive sequences of updates from
`U`, maintaining a `((1 + 16 √2 · k · √(log (max 1 q))) * √d)`-coreset of size
`≤ (k + 1) * |ℐ| = O(((j+k)^{j+k+1} / (j^j k^{k-1})) log d)`. -/
theorem lemma_dynamic_missing_kcenter {d j k q : ℕ} (hd : 1 ≤ d) (hj : 1 ≤ j) (hk : 1 ≤ k)
    {U : Finset (MissingPoint d)} (hU_j : ∀ x ∈ U, IsJPoint j x) (hUq : U.card ≤ q)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ℐ : Finset (Finset (Fin d))) (l : ℕ),
      IsStrongJKDFamily j k d ℐ ∧
      ℐ.card ≤ max 2 (familySampleCount j k d) ∧
      1 ≤ l ∧
      l = max 1 (projectionVectorCount q k (δ / (max 1 ℐ.card : ℕ))) ∧
      (Measure.pi fun I : ℐ ↦
          Measure.pi fun _ : Fin l ↦ stdGaussian (EuclideanSpace ℝ (Fin I.1.card)))
        {V | ¬ ∀ ops : List (DynamicUpdateOp (MissingPoint d)),
          (∀ op ∈ ops, op.1 = true → op.2 ∈ U) →
            let st := (DynamicMissingKCenterState.init V).applyUpdates ops
            (st.getCoreset k).card ≤ (k + 1) * ℐ.card ∧
            IsKCenterCoreset k
              ((1 + 16 * Real.sqrt 2 * (k : ℝ) * Real.sqrt (Real.log (max 1 q : ℕ))) *
                Real.sqrt d)
              st.active (st.getCoreset k)} ≤ ENNReal.ofReal δ := by
  obtain ⟨ℐ, hℐ, hcard⟩ := exists_strongJKDFamily hj hk hd
  let l := max 1 (projectionVectorCount q k (δ / (max 1 ℐ.card : ℕ)))
  refine ⟨ℐ, l, hℐ, hcard, le_max_left 1 _, rfl, ?_⟩
  refine lemma_dynamic_missing_kcenter_given_family hk (le_max_left 1 _) hℐ hU_j hUq hδ fun I ↦ ?_
  exact (projectionVectorCount_mono_n ((restrictDatasetFin_card_le I.1 U).trans hUq) k _).trans
    (le_max_right 1 _)

end Papers.arxiv_2106_16112
