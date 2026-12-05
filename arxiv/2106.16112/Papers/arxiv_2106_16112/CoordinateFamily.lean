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

public import CslibFrontier.Probability.IID
public import Papers.arxiv_2106_16112.Defs

import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `(j, k, d)`-Families and `k`-Center Coreset Reduction (Lemmas 3.7 and 3.8 of `arXiv:2106.16112`)

This module formalizes Section 3.3's combinatorial coordinate-family reduction:

## Main definitions

- `bernoulliSubsetPMF`: the product `PMF` over `Finset (Fin d)` including each coordinate
  independently with probability `k / (j + k)`.
- `randomFamilyPMF`: `t` i.i.d. draws from `bernoulliSubsetPMF`.
- `familySampleCount`: the explicit sample count
  `⌈3 * ((j + k)^(j + k + 1) / (j^j * k^k)) * log d⌉₊` achieving failure probability `≤ d^{-(j+k)}`.

## Main results

- `counterexample_family2coreset_of_gt`: Formalization note showing that under the literal
  exact-size condition `|J| = j, |K| = k` of Definition 3.4, Lemma 3.7
  fails when `j + k > d` (for instance `d = 2, j = 1, k = 2`, where `ℐ = ∅` is vacuously a
  `(1, 2, 2)`-family).
- `strongFamily2coreset` and `family2coreset_of_le`: **Lemma 3.7**, proved for all `d, j, k ≥ 1`
  under `IsStrongJKDFamily`,
  and verbatim under `IsJKDFamily` whenever `j + k ≤ d`.
- `randomFamily_isStrongJKDFamily_prob` and `exists_strongJKDFamily`: **Lemma 3.8**, showing
  that `t = familySampleCount j k d` random subsets form a
  strong `(j, k, d)`-family with probability at least `1 - 1 / d^(j + k)` (for `d ≥ 2`, plus the
  trivial size-`2` deterministic family for `d = 1`), and establishing existence.
- `familyRatio_le_exp_mul_pow_min`: the Section 3 remark (`main.tex:392`) bounding
  `(j + k)^(j + k) / (j^j * k^k) ≤ (e * (j + k))^(min j k)`.
-/

public section

open scoped BigOperators NNReal ENNReal

namespace Papers.arxiv_2106_16112

/-! ### Lemma 3.7: Padding centers in `ℝ^I` and reducing `k`-Center to restricted sets -/

/-- Padding a nonempty center set `C₀ ⊂ ℝ^I` with `|C₀| ≤ k` to a center set `C'` of cardinality
exactly `k` without changing `metricDistToSet p` for any `p ∈ A`, provided `I` is nonempty. -/
private theorem exists_pad_centers_same_dist {d k : ℕ} {I : Finset (Fin d)} (hI : I.Nonempty)
    (A C₀ : Finset (EuclideanSpace ℝ I)) (hC₀ : C₀.Nonempty) (hcard : C₀.card ≤ k) :
    ∃ C' : Finset (EuclideanSpace ℝ I), C'.card = k ∧ C₀ ⊆ C' ∧
      ∀ p ∈ A, metricDistToSet p C' = metricDistToSet p C₀ := by
  classical
  obtain ⟨i₀, hi₀⟩ := hI
  let idx₀ : I := ⟨i₀, hi₀⟩
  let maxA : ℝ := if hA : A.Nonempty then A.sup' hA (fun p ↦ |p.ofLp idx₀|) else 0
  let maxC : ℝ := C₀.sup' hC₀ (fun c ↦ |c.ofLp idx₀|)
  let maxR : ℝ := metricMaxDistToSet A C₀
  let M : ℝ := maxA + maxC + maxR + 1
  have hmaxA_nonneg : 0 ≤ maxA := by
    dsimp only [maxA]
    split_ifs with hA
    · obtain ⟨p, hp⟩ := hA
      exact (abs_nonneg _).trans
        (Finset.le_sup' (f := fun q : EuclideanSpace ℝ I ↦ |q.ofLp idx₀|) hp)
    · exact le_rfl
  have hmaxC_nonneg : 0 ≤ maxC := by
    obtain ⟨c, hc⟩ := hC₀
    exact (abs_nonneg _).trans (Finset.le_sup' (f := fun q : EuclideanSpace ℝ I ↦ |q.ofLp idx₀|) hc)
  have hmaxR_nonneg : 0 ≤ maxR := metricMaxDistToSet_nonneg A C₀
  let far : ℕ → EuclideanSpace ℝ I := fun t ↦
    WithLp.toLp 2 (fun i : I ↦ if i = idx₀ then M + (t : ℝ) + 1 else 0)
  have hfar_inj : Function.Injective far := by
    intro t₁ t₂ h
    have hcoord := congr_arg (fun v : EuclideanSpace ℝ I ↦ v.ofLp idx₀) h
    simp only [far, ↓reduceIte] at hcoord
    exact Nat.cast_injective (by linarith : (t₁ : ℝ) = t₂)
  let pad : Finset (EuclideanSpace ℝ I) := (Finset.range (k - C₀.card)).image far
  have hdisj : Disjoint C₀ pad := by
    rw [Finset.disjoint_left]
    intro c hc hpad
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 hpad
    have hcle : |(far t).ofLp idx₀| ≤ maxC :=
      Finset.le_sup' (f := fun q : EuclideanSpace ℝ I ↦ |q.ofLp idx₀|) hc
    have hfar_val : (far t).ofLp idx₀ = M + (t : ℝ) + 1 := by simp [far]
    have hpos : 0 ≤ (t : ℝ) := Nat.cast_nonneg t
    have hlt : maxC < M + (t : ℝ) + 1 := by linarith
    have habs : M + (t : ℝ) + 1 ≤ |(far t).ofLp idx₀| := by
      rw [hfar_val]
      exact le_abs_self _
    linarith [hcle, hlt, habs]
  refine ⟨C₀ ∪ pad, ?_, Finset.subset_union_left, fun p hp ↦ ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hfar_inj,
      Finset.card_range]
    omega
  · apply le_antisymm
    · exact metricDistToSet_anti p hC₀ Finset.subset_union_left
    · have hne : (C₀ ∪ pad).Nonempty := hC₀.mono Finset.subset_union_left
      rw [le_metricDistToSet_iff hne]
      intro c hc
      rcases Finset.mem_union.1 hc with hc₀ | hcpad
      · exact metricDistToSet_le_dist hc₀
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 hcpad
        have hp_le : |p.ofLp idx₀| ≤ maxA := by
          have hA : A.Nonempty := ⟨p, hp⟩
          dsimp only [maxA]
          simp only [hA, ↓reduceDIte]
          exact Finset.le_sup' (f := fun q : EuclideanSpace ℝ I ↦ |q.ofLp idx₀|) hp
        have hdist_le : metricDistToSet p C₀ ≤ maxR :=
          metricDistToSet_le_metricMaxDistToSet (C := C₀) hp
        have hcoord_dist : |p.ofLp idx₀ - (far t).ofLp idx₀| ≤ dist p (far t) := by
          rw [EuclideanSpace.dist_eq, ← Real.sqrt_sq_eq_abs]
          refine Real.sqrt_le_sqrt ?_
          have hterm := Finset.single_le_sum (f := fun i : I ↦ dist (p.ofLp i) ((far t).ofLp i) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ idx₀)
          simpa only [Real.dist_eq, sq_abs] using hterm
        have hfar_val : (far t).ofLp idx₀ = M + (t : ℝ) + 1 := by simp [far]
        have hlower : maxR ≤ |p.ofLp idx₀ - (far t).ofLp idx₀| := by
          rw [hfar_val]
          have h1 : p.ofLp idx₀ ≤ maxA := (le_abs_self _).trans hp_le
          have hpos : 0 ≤ (t : ℝ) := Nat.cast_nonneg t
          rw [abs_sub_comm]
          exact le_trans (by linarith) (le_abs_self _)
        exact hdist_le.trans (hlower.trans hcoord_dist)

/-- **Formalization Note (counterexample to literal Lemma 3.7 when `j + k > d`)**:
Under the literal exact-size condition `|J| = j, |K| = k` of Definition 3.4, when `d = 2, j = 1,
k = 2` (so `j + k > d`), the empty family `ℐ = ∅`
is vacuously a `(1, 2, 2)`-family, every point of `X = {(0,0), (1,0), (2,0)}` is a `1`-point, yet
`⋃_{I ∈ ∅} Y_I^{-1} = ∅` is not an `α * √2`-coreset for `2`-Center on `X` for any `α : ℝ`. -/
theorem counterexample_family2coreset_of_gt :
    ∃ (X : Finset (MissingPoint 2)) (ℐ : Finset (Finset (Fin 2))),
      X.Nonempty ∧
      (∀ x ∈ X, IsJPoint 1 x) ∧
      IsJKDFamily 1 2 2 ℐ ∧
      (∀ α : ℝ, ¬ IsKCenterCoreset 2 (α * Real.sqrt 2) X ∅) := by
  let p₀ : MissingPoint 2 := fun _ ↦ some 0
  let p₁ : MissingPoint 2 := fun i ↦ if i.1 = 0 then some 1 else some 0
  let p₂ : MissingPoint 2 := fun i ↦ if i.1 = 0 then some 2 else some 0
  let X : Finset (MissingPoint 2) := {p₀, p₁, p₂}
  refine ⟨X, ∅, ⟨p₀, by simp [X]⟩, ?_, ?_, ?_⟩
  · intro x hx
    have hnone : missingCoords x = ∅ := by
      ext i
      simp only [mem_missingCoords, Finset.notMem_empty, iff_false]
      simp only [X, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · simp [p₀]
      · dsimp only [p₁]; split_ifs <;> simp
      · dsimp only [p₂]; split_ifs <;> simp
    rw [isJPoint_iff, hnone]
    simp
  · rw [isJKDFamily_iff]
    intro J K hJK hJ hK
    have hle : (J ∪ K).card ≤ 2 := by
      simpa only [Fintype.card_fin] using Finset.card_le_univ (J ∪ K)
    rw [Finset.card_union_of_disjoint hJK, hJ, hK] at hle
    omega
  · intro α hcore
    let c₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ (0 : ℝ))
    let c₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i ↦ if i.1 = 0 then 1 else 0)
    have hne : c₀ ≠ c₁ := by
      intro h
      have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp ⟨0, by omega⟩) h
      simp [c₀, c₁] at h0
    let C : Finset (EuclideanSpace ℝ (Fin 2)) := {c₀, c₁}
    have hCcard : C.card = 2 := Finset.card_pair hne
    have hbound := (isKCenterCoreset_iff.1 hcore).2 C hCcard
    rw [maxDistToSet_empty, mul_zero] at hbound
    have hp₂ : p₂ ∈ X := by simp [X]
    have hdist_le : distToSet p₂ C ≤ 0 := (distToSet_le_maxDistToSet hp₂ C).trans hbound
    have hpos : (1 : ℝ) ≤ distToSet p₂ C := by
      rw [le_distToSet_iff (⟨c₀, by simp [C]⟩ : C.Nonempty)]
      intro c hc
      simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
      have h0mem : (⟨0, by omega⟩ : Fin 2) ∈ presentCoords p₂ := by simp [p₂]
      rcases hc with rfl | rfl
      · have h := abs_sub_le_centerDist h0mem c₀
        have hval : coordVal p₂ ⟨0, by omega⟩ = 2 := coordVal_of_some (by simp [p₂])
        have hcval : c₀.ofLp ⟨0, by omega⟩ = 0 := rfl
        rw [hval, hcval] at h
        norm_num at h
        linarith
      · have h := abs_sub_le_centerDist h0mem c₁
        have hval : coordVal p₂ ⟨0, by omega⟩ = 2 := coordVal_of_some (by simp [p₂])
        have hcval : c₁.ofLp ⟨0, by omega⟩ = 1 := by simp [c₁]
        rw [hval, hcval] at h
        norm_num at h
        linarith
    linarith

/-- **Lemma 3.7 (`\label{lemma:family2coreset_full}`, strong family version for all `d, j, k`)**:
If `ℐ` is a strong `(j, k, d)`-family, `X ⊂ ℝ_?^d` consists of `j`-points, and `Y_I` is an
`α`-coreset for `k`-Center on `X_{|I}` for every `I ∈ ℐ`, then `⋃_{I ∈ ℐ} Y_I^{-1}` is an
`α √d`-coreset for `k`-Center on `X`. -/
theorem strongFamily2coreset {d j k : ℕ} (hk : 1 ≤ k) {α : ℝ} (hα : 0 ≤ α)
    {ℐ : Finset (Finset (Fin d))} (hℐ : IsStrongJKDFamily j k d ℐ)
    {X : Finset (MissingPoint d)} (hX : ∀ x ∈ X, IsJPoint j x)
    (Y : ∀ I : Finset (Fin d), Finset (EuclideanSpace ℝ I))
    (hY : ∀ I ∈ ℐ, IsMetricKCenterCoreset k α (restrictDataset I X) (Y I)) :
    IsKCenterCoreset k (α * Real.sqrt d) X
      (ℐ.biUnion fun I ↦ preimageRestrict I X (Y I)) := by
  classical
  set Yall := ℐ.biUnion fun I ↦ preimageRestrict I X (Y I)
  rw [isKCenterCoreset_iff]
  refine ⟨?_, fun C hC ↦ ?_⟩
  · intro y hy
    obtain ⟨I, _, hyI⟩ := Finset.mem_biUnion.1 hy
    exact preimageRestrict_subset I X (Y I) hyI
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
      -- For each center `c ∈ C`, pick the coordinate `t c ∈ I_x` maximizing `|x_i - c_i|`.
      have hpick : ∀ c ∈ C, ∃ i ∈ presentCoords x, r / Real.sqrt d ≤ |coordVal x i - c.ofLp i| := by
        intro c hc
        obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (presentCoords x)
          (fun i ↦ (coordVal x i - c.ofLp i) ^ 2) hIx_ne
        refine ⟨i, hi, ?_⟩
        have hrc : r ≤ centerDist x c := distToSet_le_centerDist hc
        have hsq : r ^ 2 ≤ (d : ℝ) * (coordVal x i - c.ofLp i) ^ 2 := by
          calc r ^ 2 ≤ centerDist x c ^ 2 := pow_le_pow_left₀ hr_nonneg hrc 2
            _ = ∑ j ∈ presentCoords x, (coordVal x j - c.ofLp j) ^ 2 := centerDist_sq x c
            _ ≤ ∑ _j ∈ presentCoords x, (coordVal x i - c.ofLp i) ^ 2 :=
                Finset.sum_le_sum fun j hj ↦ hmax j hj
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
      have hK_card : K.card ≤ k := by
        calc K.card ≤ C.attach.card := Finset.card_image_le
          _ = C.card := Finset.card_attach
          _ = k := hC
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
      -- Project `C` onto `ℝ^I` and pad to size `k`.
      let C₀ : Finset (EuclideanSpace ℝ I) := C.image (restrictCenter I)
      have hC₀_ne : C₀.Nonempty := hCne.image _
      have hC₀_card : C₀.card ≤ k := Finset.card_image_le.trans hC.le
      obtain ⟨C', hC'_card, hC₀_sub, hC'_dist⟩ :=
        exists_pad_centers_same_dist hI_ne (restrictDataset I X) C₀ hC₀_ne hC₀_card
      -- Show `metricDistToSet (restrictPoint I x) C₀ ≥ r / √d`.
      have hx_in_rest : restrictPoint I x ∈ restrictDataset I X :=
        restrictPoint_mem_restrictDataset hx hI_sub
      have hdist_xI : r / Real.sqrt d ≤ metricDistToSet (restrictPoint I x) C₀ := by
        rw [le_metricDistToSet_iff hC₀_ne]
        intro cI hcI
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hcI
        rw [dist_restrictPoint_restrictCenter]
        have hti : t ⟨c, hc⟩ ∈ I := hKI (Finset.mem_image.2 ⟨⟨c, hc⟩, Finset.mem_attach _ _, rfl⟩)
        exact (ht_bound ⟨c, hc⟩).trans (abs_sub_le_inducedCenterDist hti x c)
      -- Apply the `α`-coreset property of `Y I` on `restrictDataset I X`.
      have hcoreI := (isMetricKCenterCoreset_iff.1 (hY I hI_mem)).2 C' hC'_card
      have hstep : r / Real.sqrt d ≤ α * metricMaxDistToSet (Y I) C' := by
        calc r / Real.sqrt d
            ≤ metricDistToSet (restrictPoint I x) C₀ := hdist_xI
          _ = metricDistToSet (restrictPoint I x) C' := (hC'_dist _ hx_in_rest).symm
          _ ≤ metricMaxDistToSet (restrictDataset I X) C' :=
              metricDistToSet_le_metricMaxDistToSet hx_in_rest
          _ ≤ α * metricMaxDistToSet (Y I) C' := hcoreI
      have hYI_ne : (Y I).Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        rw [h, metricMaxDistToSet_empty, mul_zero] at hstep
        have : 0 < r / Real.sqrt d := div_pos hr_pos hhd_pos
        linarith
      obtain ⟨q, hq_mem, hq_eq⟩ := exists_metricDistToSet_eq_metricMaxDistToSet (C := C') hYI_ne
      have hq_rest : q ∈ restrictDataset I X :=
        (isMetricKCenterCoreset_iff.1 (hY I hI_mem)).1 hq_mem
      obtain ⟨y, hyX, hIy, hy_eq⟩ := mem_restrictDataset.1 hq_rest
      have hy_Yall : y ∈ Yall :=
        Finset.mem_biUnion.2 ⟨I, hI_mem, mem_preimageRestrict.2 ⟨hyX, hIy, hy_eq.symm ▸ hq_mem⟩⟩
      have hq_le_y : metricDistToSet q C' ≤ distToSet y C := by
        rw [hC'_dist q hq_rest, le_distToSet_iff hCne]
        intro c hc
        calc metricDistToSet q C₀
            ≤ dist q (restrictCenter I c) := metricDistToSet_le_dist (Finset.mem_image_of_mem _ hc)
          _ = dist (restrictPoint I y) (restrictCenter I c) := by rw [hy_eq]
          _ = inducedCenterDist I y c := dist_restrictPoint_restrictCenter I y c
          _ ≤ centerDist y c := inducedCenterDist_le_centerDist hIy c
      have hfinal : r / Real.sqrt d ≤ α * maxDistToSet Yall C := by
        calc r / Real.sqrt d
            ≤ α * metricMaxDistToSet (Y I) C' := hstep
          _ = α * metricDistToSet q C' := by rw [hq_eq]
          _ ≤ α * distToSet y C := mul_le_mul_of_nonneg_left hq_le_y hα
          _ ≤ α * maxDistToSet Yall C :=
              mul_le_mul_of_nonneg_left (distToSet_le_maxDistToSet hy_Yall C) hα
      rw [div_le_iff₀ hhd_pos] at hfinal
      linarith [mul_assoc α (Real.sqrt d) (maxDistToSet Yall C),
        mul_comm (Real.sqrt d) (maxDistToSet Yall C)]
    · rw [Finset.not_nonempty_iff_eq_empty] at hXne
      subst hXne
      rw [maxDistToSet_empty]
      exact mul_nonneg (mul_nonneg hα (Real.sqrt_nonneg _)) (maxDistToSet_nonneg Yall C)

/-- **Lemma 3.7 (`\label{lemma:family2coreset_full}`, literal `IsJKDFamily` under `j + k ≤ d`)**:
When `j + k ≤ d`, every `(j, k, d)`-family satisfies the coreset-union theorem. -/
theorem family2coreset_of_le {d j k : ℕ} (hk : 1 ≤ k) (hjk : j + k ≤ d) {α : ℝ} (hα : 0 ≤ α)
    {ℐ : Finset (Finset (Fin d))} (hℐ : IsJKDFamily j k d ℐ)
    {X : Finset (MissingPoint d)} (hX : ∀ x ∈ X, IsJPoint j x)
    (Y : ∀ I : Finset (Fin d), Finset (EuclideanSpace ℝ I))
    (hY : ∀ I ∈ ℐ, IsMetricKCenterCoreset k α (restrictDataset I X) (Y I)) :
    IsKCenterCoreset k (α * Real.sqrt d) X
      (ℐ.biUnion fun I ↦ preimageRestrict I X (Y I)) :=
  strongFamily2coreset hk hα ((isStrongJKDFamily_iff_isJKDFamily hjk).2 hℐ) hX Y hY

/-! ### Lemma 3.8: Probabilistic construction of small `(j, k, d)`-families -/

/-- Bernoulli distribution on `Bool` with `true` probability `p = k / (j + k)` (and `pure false`
when `j + k = 0`). -/
noncomputable def coordBernoulliPMF (j k : ℕ) : PMF Bool :=
  if hjk : 0 < j + k then
    ⟨fun b ↦ if b then (k : ℝ≥0∞) / ((j + k : ℕ) : ℝ≥0∞)
      else (j : ℝ≥0∞) / ((j + k : ℕ) : ℝ≥0∞), by
      have hne : ((j + k : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hjk.ne'
      have htop : ((j + k : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      convert hasSum_fintype (fun b : Bool ↦ if b then (k : ℝ≥0∞) / ((j + k : ℕ) : ℝ≥0∞)
        else (j : ℝ≥0∞) / ((j + k : ℕ) : ℝ≥0∞))
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, ← ENNReal.add_div,
        ← Nat.cast_add, add_comm k j]
      exact (ENNReal.div_self hne htop).symm⟩
  else PMF.pure false

/-- Product `PMF` over `Fin d → Bool` choosing each coordinate independently with probability
`k / (j + k)`. -/
noncomputable def randomMaskPMF (j k d : ℕ) : PMF (Fin d → Bool) :=
  Cslib.Probability.PMF.pi (fun _ : Fin d ↦ coordBernoulliPMF j k)

/-- Convert a Boolean mask `b : Fin d → Bool` to the subset `{i | b i = true}`. -/
def maskToFinset {d : ℕ} (b : Fin d → Bool) : Finset (Fin d) :=
  Finset.univ.filter fun i ↦ b i = true

/-- Product `PMF` over `Fin t → Fin d → Bool` representing `t` independent random coordinate
subsets. -/
noncomputable def randomFamilyPMF (j k d t : ℕ) : PMF (Fin t → Fin d → Bool) :=
  Cslib.Probability.PMF.iid (randomMaskPMF j k d) t

/-- The family of coordinate subsets extracted from `t` masks. -/
def masksToFamily {d t : ℕ} (S : Fin t → Fin d → Bool) : Finset (Finset (Fin d)) :=
  Finset.univ.image fun r ↦ maskToFinset (S r)

/-- Explicit sample count for Lemma 3.8 achieving failure probability at most `1 / d^(j + k)` for
all `d ≥ 2, j ≥ 1, k ≥ 1` (covering the strong `|J| ≤ j, |K| ≤ k` property). -/
noncomputable def familySampleCount (j k d : ℕ) : ℕ :=
  ⌈3 * (((j + k : ℝ) ^ (j + k + 1)) / ((j : ℝ) ^ j * (k : ℝ) ^ k)) * Real.log d⌉₊

/-- The single-draw hit probability `q(j, k) = (j^j * k^k) / (j + k)^(j + k)`. -/
noncomputable def singleHitProb (j k : ℕ) : ℝ :=
  ((j : ℝ) ^ j * (k : ℝ) ^ k) / ((j + k : ℝ) ^ (j + k))

lemma singleHitProb_pos {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) : 0 < singleHitProb j k := by
  unfold singleHitProb
  positivity

private lemma coordBernoulliPMF_true {j k : ℕ} (hjk : 0 < j + k) :
    (coordBernoulliPMF j k true).toReal = (k : ℝ) / ((j + k : ℕ) : ℝ) := by
  have heq : coordBernoulliPMF j k true = (k : ℝ≥0∞) / ((j + k : ℕ) : ℝ≥0∞) := by
    unfold coordBernoulliPMF
    simp only [hjk, ↓reduceDIte]
    rfl
  rw [heq, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

private lemma coordBernoulliPMF_false {j k : ℕ} (hjk : 0 < j + k) :
    (coordBernoulliPMF j k false).toReal = (j : ℝ) / ((j + k : ℕ) : ℝ) := by
  have heq : coordBernoulliPMF j k false = (j : ℝ≥0∞) / ((j + k : ℕ) : ℝ≥0∞) := by
    unfold coordBernoulliPMF
    simp only [hjk, ↓reduceDIte]
    rfl
  rw [heq, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- For any disjoint `J, K ⊆ Fin d` with `|J| ≤ j, |K| ≤ k`, a single random mask avoids `J` and
contains `K` with probability at least `singleHitProb j k`. -/
theorem randomMask_hit_prob_ge {j k d : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k)
    {J K : Finset (Fin d)} (hJK : Disjoint J K) (hJ : J.card ≤ j) (hK : K.card ≤ k) :
    singleHitProb j k ≤
      ((randomMaskPMF j k d).toOuterMeasure
        {b | Disjoint (maskToFinset b) J ∧ K ⊆ maskToFinset b}).toReal := by
  classical
  have hjk : 0 < j + k := by omega
  set E : Set (Fin d → Bool) := {b | Disjoint (maskToFinset b) J ∧ K ⊆ maskToFinset b}
  have hE_eq : E = {b | ∀ i : Fin d, (i ∈ J → b i = false) ∧ (i ∈ K → b i = true)} := by
    ext b
    simp only [E, Set.mem_ofPred_eq, Finset.disjoint_left, Finset.subset_iff, maskToFinset,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩ i
      exact ⟨fun hiJ ↦ Bool.eq_false_iff.2 fun htrue ↦ h1 htrue hiJ, fun hiK ↦ h2 hiK⟩
    · intro h
      exact ⟨fun i hi hiJ ↦ Bool.noConfusion ((h i).1 hiJ ▸ hi), fun i hiK ↦ (h i).2 hiK⟩
  let A : Fin d → Set Bool := fun i ↦
    if i ∈ J then {false} else if i ∈ K then {true} else Set.univ
  have hE_pi : E = Set.univ.pi A := by
    rw [hE_eq]
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left, A]
    constructor
    · intro h i
      split_ifs with hiJ hiK
      · exact (h i).1 hiJ
      · exact (h i).2 hiK
      · trivial
    · intro h i
      refine ⟨fun hiJ ↦ ?_, fun hiK ↦ ?_⟩
      · simpa only [hiJ, ↓reduceIte, Set.mem_singleton_iff] using h i
      · have hnotJ : i ∉ J := fun hiJ ↦ Finset.disjoint_left.1 hJK hiJ hiK
        simpa only [hnotJ, hiK, ↓reduceIte, Set.mem_singleton_iff] using h i
  -- Compute exact probability of the cylinder set `Set.univ.pi A`.
  have hmeas_pi : (randomMaskPMF j k d).toOuterMeasure (Set.univ.pi A) =
      ∏ i : Fin d, (coordBernoulliPMF j k).toOuterMeasure (A i) := by
    rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply (hs := MeasurableSet.of_discrete)]
    have hto : (randomMaskPMF j k d).toMeasure =
        MeasureTheory.Measure.pi (fun _ : Fin d ↦ (coordBernoulliPMF j k).toMeasure) :=
      Cslib.Probability.PMF.toMeasure_pi (fun _ : Fin d ↦ coordBernoulliPMF j k)
    rw [hto, MeasureTheory.Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (MeasurableSet.of_discrete)
  rw [hE_pi, hmeas_pi, ENNReal.toReal_prod]
  have hfactor : ∀ i : Fin d,
      ((coordBernoulliPMF j k).toOuterMeasure (A i)).toReal =
        if i ∈ J then (j : ℝ) / ((j + k : ℕ) : ℝ)
        else if i ∈ K then (k : ℝ) / ((j + k : ℕ) : ℝ) else 1 := by
    intro i
    dsimp only [A]
    split_ifs with hiJ hiK
    · rw [PMF.toOuterMeasure_apply_singleton]
      exact coordBernoulliPMF_false hjk
    · rw [PMF.toOuterMeasure_apply_singleton]
      exact coordBernoulliPMF_true hjk
    · rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply (hs := MeasurableSet.univ),
        MeasureTheory.measure_univ, ENNReal.toReal_one]
  rw [Finset.prod_congr rfl fun i _ ↦ hfactor i]
  have hprod_eval :
      ∏ i : Fin d, (if i ∈ J then (j : ℝ) / ((j + k : ℕ) : ℝ)
        else if i ∈ K then (k : ℝ) / ((j + k : ℕ) : ℝ) else 1) =
        ((j : ℝ) / ((j + k : ℕ) : ℝ)) ^ J.card * ((k : ℝ) / ((j + k : ℕ) : ℝ)) ^ K.card := by
    have h1 : ∀ i : Fin d,
        (if i ∈ J then (j : ℝ) / ((j + k : ℕ) : ℝ)
          else if i ∈ K then (k : ℝ) / ((j + k : ℕ) : ℝ) else 1) =
        (if i ∈ J then (j : ℝ) / ((j + k : ℕ) : ℝ) else 1) *
        (if i ∈ K then (k : ℝ) / ((j + k : ℕ) : ℝ) else 1) := by
      intro i
      by_cases hiJ : i ∈ J
      · have hiK : i ∉ K := fun h ↦ Finset.disjoint_left.1 hJK hiJ h
        simp [hiJ, hiK]
      · simp [hiJ]
    simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter,
      Finset.prod_const]
  rw [hprod_eval]
  have hjp : (j : ℝ) / ((j + k : ℕ) : ℝ) ≤ 1 :=
    (div_le_one (Nat.cast_pos.2 hjk)).2 (by exact_mod_cast Nat.le_add_right j k)
  have hkp : (k : ℝ) / ((j + k : ℕ) : ℝ) ≤ 1 :=
    (div_le_one (Nat.cast_pos.2 hjk)).2 (by exact_mod_cast Nat.le_add_left k j)
  have hjp0 : 0 ≤ (j : ℝ) / ((j + k : ℕ) : ℝ) := by positivity
  have hkp0 : 0 ≤ (k : ℝ) / ((j + k : ℕ) : ℝ) := by positivity
  have hj_pow : ((j : ℝ) / ((j + k : ℕ) : ℝ)) ^ j ≤ ((j : ℝ) / ((j + k : ℕ) : ℝ)) ^ J.card :=
    pow_le_pow_of_le_one hjp0 hjp hJ
  have hk_pow : ((k : ℝ) / ((j + k : ℕ) : ℝ)) ^ k ≤ ((k : ℝ) / ((j + k : ℕ) : ℝ)) ^ K.card :=
    pow_le_pow_of_le_one hkp0 hkp hK
  calc singleHitProb j k
      = ((j : ℝ) / ((j + k : ℕ) : ℝ)) ^ j * ((k : ℝ) / ((j + k : ℕ) : ℝ)) ^ k := by
        unfold singleHitProb
        push_cast
        rw [div_pow, div_pow, div_mul_div_comm, ← pow_add]
    _ ≤ ((j : ℝ) / ((j + k : ℕ) : ℝ)) ^ J.card * ((k : ℝ) / ((j + k : ℕ) : ℝ)) ^ K.card :=
        mul_le_mul hj_pow hk_pow (by positivity) (by positivity)

/-- Upper bound on the number of subsets of `Fin d` of size at most `m`:
`∑_{r ≤ m} C(d, r) ≤ (d + 1)^m`. -/
private lemma card_subsets_le_pow {d m : ℕ} :
    (Finset.univ.filter fun S : Finset (Fin d) ↦ S.card ≤ m).card ≤ (d + 1) ^ m := by
  induction m with
  | zero =>
    have hsub : (Finset.univ.filter fun S : Finset (Fin d) ↦ S.card ≤ 0) ⊆ {∅} := by
      intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.le_zero,
        Finset.card_eq_zero] at hS
      simp [hS]
    exact (Finset.card_le_card hsub).trans (by simp)
  | succ m ih =>
    let A := Finset.univ.filter fun S : Finset (Fin d) ↦ S.card ≤ m
    let B := Finset.univ.filter fun S : Finset (Fin d) ↦ S.card = m + 1
    have hsplit : (Finset.univ.filter fun S : Finset (Fin d) ↦ S.card ≤ m + 1) = A ∪ B := by
      ext S
      simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rw [hsplit]
    have hB_le : B.card ≤ d * A.card := by
      -- Map each `(m+1)`-set `S` to a pair `(i, S.erase i)` with `i ∈ S` and `|S.erase i| = m`.
      let f : Fin d × Finset (Fin d) → Finset (Fin d) := fun p ↦ insert p.1 p.2
      have hsub : B ⊆ (Finset.univ ×ˢ A).image f := by
        intro S hS
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hS
        have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
        obtain ⟨i, hi⟩ := hSne
        refine Finset.mem_image.2 ⟨(i, S.erase i), Finset.mem_product.2 ⟨Finset.mem_univ i, ?_⟩, ?_⟩
        · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_erase_of_mem hi]
          omega
        · exact Finset.insert_erase hi
      calc B.card ≤ ((Finset.univ ×ˢ A).image f).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ ×ˢ A).card := Finset.card_image_le
        _ = d * A.card := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    calc (A ∪ B).card ≤ A.card + B.card := Finset.card_union_le A B
      _ ≤ A.card + d * A.card := Nat.add_le_add_left hB_le _
      _ = (d + 1) * A.card := by ring
      _ ≤ (d + 1) * (d + 1) ^ m := Nat.mul_le_mul_left _ ih
      _ = (d + 1) ^ (m + 1) := by rw [pow_succ']

/-- **Lemma 3.8 (`\label{lemma:family_full}`, probabilistic guarantee)**:
For `d ≥ 2, j ≥ 1, k ≥ 1` and `t ≥ familySampleCount j k d`, `t` independent random coordinate
subsets form a strong `(j, k, d)`-family with failure probability at most `1 / d^(j + k)`. -/
theorem randomFamily_isStrongJKDFamily_prob {j k d t : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) (hd : 2 ≤ d)
    (ht : familySampleCount j k d ≤ t) :
    ((randomFamilyPMF j k d t).toOuterMeasure
      {S | ¬ IsStrongJKDFamily j k d (masksToFamily S)}).toReal ≤
      1 / (d : ℝ) ^ (j + k) := by
  classical
  let pairs : Finset (Finset (Fin d) × Finset (Fin d)) :=
    (Finset.univ.filter fun J : Finset (Fin d) ↦ J.card ≤ j) ×ˢ
      (Finset.univ.filter fun K : Finset (Fin d) ↦ K.card ≤ k)
  let goodPairs := pairs.filter fun p ↦ Disjoint p.1 p.2
  have hbad_sub :
      {S : Fin t → Fin d → Bool | ¬ IsStrongJKDFamily j k d (masksToFamily S)} ⊆
        ⋃ p ∈ goodPairs,
          {S : Fin t → Fin d → Bool |
            ∀ r : Fin t, ¬ (Disjoint (maskToFinset (S r)) p.1 ∧ p.2 ⊆ maskToFinset (S r))} := by
    intro S hS
    simp only [Set.mem_ofPred_eq, isStrongJKDFamily_iff] at hS
    push Not at hS
    obtain ⟨J, K, hJK, hJ, hK, hmiss⟩ := hS
    refine Set.mem_biUnion (show (J, K) ∈ goodPairs from ?_) ?_
    · exact Finset.mem_filter.2 ⟨Finset.mem_product.2
        ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hJ⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hK⟩⟩, hJK⟩
    · intro r hr
      exact hmiss (maskToFinset (S r)) (Finset.mem_image_of_mem _ (Finset.mem_univ r)) hr.1 hr.2
  have hsingle_miss : ∀ p ∈ goodPairs,
      ((randomFamilyPMF j k d t).toOuterMeasure
        {S : Fin t → Fin d → Bool |
          ∀ r : Fin t, ¬ (Disjoint (maskToFinset (S r)) p.1 ∧ p.2 ⊆ maskToFinset (S r))}).toReal ≤
        Real.exp (-(singleHitProb j k * (t : ℝ))) := by
    intro p hp
    have hp_prod := (Finset.mem_filter.1 hp).1
    have hJK : Disjoint p.1 p.2 := (Finset.mem_filter.1 hp).2
    have hJ : p.1.card ≤ j := (Finset.mem_filter.1 (Finset.mem_product.1 hp_prod).1).2
    have hK : p.2.card ≤ k := (Finset.mem_filter.1 (Finset.mem_product.1 hp_prod).2).2
    let missSet : Set (Fin d → Bool) :=
      {b | ¬ (Disjoint (maskToFinset b) p.1 ∧ p.2 ⊆ maskToFinset b)}
    have hprod_eq :
        (randomFamilyPMF j k d t).toOuterMeasure
          {S : Fin t → Fin d → Bool |
            ∀ r : Fin t, ¬ (Disjoint (maskToFinset (S r)) p.1 ∧ p.2 ⊆ maskToFinset (S r))} =
          ((randomMaskPMF j k d).toOuterMeasure missSet) ^ t := by
      have hset : {S : Fin t → Fin d → Bool |
          ∀ r : Fin t, ¬ (Disjoint (maskToFinset (S r)) p.1 ∧ p.2 ⊆ maskToFinset (S r))} =
          Set.univ.pi (fun _ : Fin t ↦ missSet) := by
        ext S
        simp [missSet]
      rw [hset, ← PMF.toMeasure_apply_eq_toOuterMeasure_apply (hs := MeasurableSet.of_discrete)]
      have hto : (randomFamilyPMF j k d t).toMeasure =
          MeasureTheory.Measure.pi (fun _ : Fin t ↦ (randomMaskPMF j k d).toMeasure) := by
        unfold randomFamilyPMF
        rw [Cslib.Probability.PMF.iid_eq_pi]
        exact Cslib.Probability.PMF.toMeasure_pi _
      rw [hto, MeasureTheory.Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      exact PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (MeasurableSet.of_discrete)
    rw [hprod_eq, ENNReal.toReal_pow]
    have hcompl : ((randomMaskPMF j k d).toOuterMeasure missSet).toReal =
        1 - ((randomMaskPMF j k d).toOuterMeasure missSetᶜ).toReal := by
      rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply (hs := MeasurableSet.of_discrete),
        ← PMF.toMeasure_apply_eq_toOuterMeasure_apply (hs := MeasurableSet.of_discrete)]
      rw [MeasureTheory.prob_compl_eq_one_sub (MeasurableSet.of_discrete)]
      rw [ENNReal.toReal_sub_of_le (MeasureTheory.prob_le_one) ENNReal.one_ne_top,
        ENNReal.toReal_one]
      simp [missSet]
    have hmiss_le : ((randomMaskPMF j k d).toOuterMeasure missSet).toReal ≤
        1 - singleHitProb j k := by
      rw [hcompl]
      have hhit := randomMask_hit_prob_ge (d := d) hj hk hJK hJ hK
      have hceq : missSetᶜ = {b | Disjoint (maskToFinset b) p.1 ∧ p.2 ⊆ maskToFinset b} := by
        ext b; simp [missSet]
      rw [hceq]
      linarith
    have hnonneg : 0 ≤ ((randomMaskPMF j k d).toOuterMeasure missSet).toReal :=
      ENNReal.toReal_nonneg
    calc ((randomMaskPMF j k d).toOuterMeasure missSet).toReal ^ t
        ≤ (1 - singleHitProb j k) ^ t := pow_le_pow_left₀ hnonneg hmiss_le t
      _ ≤ (Real.exp (-singleHitProb j k)) ^ t := by
          refine pow_le_pow_left₀ ?_ ?_ t
          · linarith [hnonneg, hmiss_le]
          · linarith [Real.add_one_le_exp (-singleHitProb j k)]
      _ = Real.exp (-(singleHitProb j k * (t : ℝ))) := by
          rw [← Real.exp_nat_mul]
          ring_nf
  -- Apply finite union bound over `goodPairs`.
  have hunion :
      ((randomFamilyPMF j k d t).toOuterMeasure
        {S | ¬ IsStrongJKDFamily j k d (masksToFamily S)}).toReal ≤
        (goodPairs.card : ℝ) * Real.exp (-(singleHitProb j k * (t : ℝ))) := by
    have hle_enn :
        (randomFamilyPMF j k d t).toOuterMeasure
          {S | ¬ IsStrongJKDFamily j k d (masksToFamily S)} ≤
          ∑ p ∈ goodPairs, (randomFamilyPMF j k d t).toOuterMeasure
            {S | ∀ r : Fin t,
              ¬ (Disjoint (maskToFinset (S r)) p.1 ∧ p.2 ⊆ maskToFinset (S r))} := by
      rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply (hs := MeasurableSet.of_discrete)]
      have hsum_eq :
          ∑ p ∈ goodPairs, (randomFamilyPMF j k d t).toOuterMeasure
            {S | ∀ r : Fin t,
              ¬ (Disjoint (maskToFinset (S r)) p.1 ∧ p.2 ⊆ maskToFinset (S r))} =
          ∑ p ∈ goodPairs, (randomFamilyPMF j k d t).toMeasure
            {S | ∀ r : Fin t,
              ¬ (Disjoint (maskToFinset (S r)) p.1 ∧ p.2 ⊆ maskToFinset (S r))} :=
        Finset.sum_congr rfl fun _ _ ↦
          (PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSet.of_discrete).symm
      rw [hsum_eq]
      exact (MeasureTheory.measure_mono hbad_sub).trans
        (MeasureTheory.measure_biUnion_finset_le _ _)
    have hfin : ∀ p ∈ goodPairs,
        (randomFamilyPMF j k d t).toOuterMeasure
          {S | ∀ r : Fin t,
            ¬ (Disjoint (maskToFinset (S r)) p.1 ∧ p.2 ⊆ maskToFinset (S r))} ≠ ⊤ :=
      fun _ _ ↦ Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
    calc ((randomFamilyPMF j k d t).toOuterMeasure
            {S | ¬ IsStrongJKDFamily j k d (masksToFamily S)}).toReal
        ≤ (∑ p ∈ goodPairs, (randomFamilyPMF j k d t).toOuterMeasure
            {S | ∀ r : Fin t,
              ¬ (Disjoint (maskToFinset (S r)) p.1 ∧ p.2 ⊆ maskToFinset (S r))}).toReal :=
          ENNReal.toReal_mono (ENNReal.sum_ne_top.2 hfin) hle_enn
      _ = ∑ p ∈ goodPairs, ((randomFamilyPMF j k d t).toOuterMeasure
            {S | ∀ r : Fin t,
              ¬ (Disjoint (maskToFinset (S r)) p.1 ∧ p.2 ⊆ maskToFinset (S r))}).toReal :=
          ENNReal.toReal_sum hfin
      _ ≤ ∑ _p ∈ goodPairs, Real.exp (-(singleHitProb j k * (t : ℝ))) :=
          Finset.sum_le_sum fun p hp ↦ hsingle_miss p hp
      _ = (goodPairs.card : ℝ) * Real.exp (-(singleHitProb j k * (t : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  -- Bound `goodPairs.card ≤ (d + 1)^(j + k) ≤ d^(2*(j+k))` and `exp(-q*t) ≤ d^(-3*(j+k))`.
  have hcard_pairs : (goodPairs.card : ℝ) ≤ (d : ℝ) ^ (2 * (j + k)) := by
    have hnat : goodPairs.card ≤ d ^ (2 * (j + k)) := by
      calc goodPairs.card ≤ pairs.card := Finset.card_filter_le _ _
        _ = (Finset.univ.filter fun J : Finset (Fin d) ↦ J.card ≤ j).card *
            (Finset.univ.filter fun K : Finset (Fin d) ↦ K.card ≤ k).card :=
            Finset.card_product _ _
        _ ≤ (d + 1) ^ j * (d + 1) ^ k :=
            Nat.mul_le_mul card_subsets_le_pow card_subsets_le_pow
        _ = (d + 1) ^ (j + k) := (pow_add (d + 1) j k).symm
        _ ≤ (d ^ 2) ^ (j + k) := Nat.pow_le_pow_left (by nlinarith) (j + k)
        _ = d ^ (2 * (j + k)) := by rw [← pow_mul]
    exact_mod_cast hnat
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have hqt : 3 * ((j + k : ℕ) : ℝ) * Real.log d ≤ singleHitProb j k * (t : ℝ) := by
    have ht_real :
        3 * (((j + k : ℝ) ^ (j + k + 1)) / ((j : ℝ) ^ j * (k : ℝ) ^ k)) * Real.log d ≤
          (t : ℝ) := by
      unfold familySampleCount at ht
      exact (Nat.le_ceil _).trans (Nat.cast_le.2 ht)
    have hq_pos : 0 < singleHitProb j k := singleHitProb_pos hj hk
    have hmul := mul_le_mul_of_nonneg_left ht_real hq_pos.le
    have hcancel :
        singleHitProb j k *
          (3 * (((j + k : ℝ) ^ (j + k + 1)) / ((j : ℝ) ^ j * (k : ℝ) ^ k)) * Real.log d) =
          3 * ((j + k : ℕ) : ℝ) * Real.log d := by
      unfold singleHitProb
      have hjne : (j : ℝ) ^ j ≠ 0 := by positivity
      have hkne : (k : ℝ) ^ k ≠ 0 := by positivity
      have hjkne : ((j + k : ℝ) ^ (j + k)) ≠ 0 := by positivity
      rw [pow_succ]
      push_cast
      field_simp
    linarith
  have hexp_le : Real.exp (-(singleHitProb j k * (t : ℝ))) ≤ 1 / (d : ℝ) ^ (3 * (j + k)) := by
    calc Real.exp (-(singleHitProb j k * (t : ℝ)))
        ≤ Real.exp (-(3 * ((j + k : ℕ) : ℝ) * Real.log d)) :=
          Real.exp_le_exp.2 (neg_le_neg hqt)
      _ = (Real.exp (Real.log d))⁻¹ ^ (3 * (j + k)) := by
          rw [← Real.exp_neg, ← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
      _ = 1 / (d : ℝ) ^ (3 * (j + k)) := by
          rw [Real.exp_log hd_pos, inv_pow, one_div]
  calc ((randomFamilyPMF j k d t).toOuterMeasure
          {S | ¬ IsStrongJKDFamily j k d (masksToFamily S)}).toReal
      ≤ (goodPairs.card : ℝ) * Real.exp (-(singleHitProb j k * (t : ℝ))) := hunion
    _ ≤ (d : ℝ) ^ (2 * (j + k)) * (1 / (d : ℝ) ^ (3 * (j + k))) :=
        mul_le_mul hcard_pairs hexp_le (Real.exp_pos _).le (by positivity)
    _ = 1 / (d : ℝ) ^ (j + k) := by
        have h3 : 3 * (j + k) = 2 * (j + k) + (j + k) := by omega
        rw [h3, pow_add]
        have hne : (d : ℝ) ^ (2 * (j + k)) ≠ 0 := by positivity
        field_simp

/-- **Lemma 3.8 (`\label{lemma:family_full}`, existence)**:
For every `d ≥ 1, j ≥ 1, k ≥ 1`, there exists a strong `(j, k, d)`-family `ℐ` of size at most
`familySampleCount j k d` (when `d ≥ 2`) and at most `2` (when `d = 1`), hence at most
`max 2 (familySampleCount j k d)` in all cases. -/
theorem exists_strongJKDFamily {j k d : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) (hd : 1 ≤ d) :
    ∃ ℐ : Finset (Finset (Fin d)),
      IsStrongJKDFamily j k d ℐ ∧ ℐ.card ≤ max 2 (familySampleCount j k d) := by
  by_cases hd2 : 2 ≤ d
  · set t := familySampleCount j k d
    have hprob := randomFamily_isStrongJKDFamily_prob hj hk hd2 (le_refl t)
    have hlt1 : 1 / (d : ℝ) ^ (j + k) < 1 := by
      rw [div_lt_one (by positivity)]
      have h2 : (2 : ℝ) ^ 2 ≤ (d : ℝ) ^ (j + k) := by
        calc (2 : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := by
              gcongr
              exact_mod_cast hd2
          _ ≤ (d : ℝ) ^ (j + k) := pow_le_pow_right₀ (by exact_mod_cast hd) (by omega)
      linarith
    have hex : ∃ S : Fin t → Fin d → Bool, IsStrongJKDFamily j k d (masksToFamily S) := by
      by_contra hall
      push Not at hall
      have huniv : {S : Fin t → Fin d → Bool | ¬ IsStrongJKDFamily j k d (masksToFamily S)} =
          Set.univ := by
        ext S
        simp [hall S]
      rw [huniv, ← PMF.toMeasure_apply_eq_toOuterMeasure_apply (hs := MeasurableSet.univ),
        MeasureTheory.measure_univ, ENNReal.toReal_one] at hprob
      linarith
    obtain ⟨S, hS⟩ := hex
    refine ⟨masksToFamily S, hS, ?_⟩
    calc (masksToFamily S).card
        ≤ (Finset.univ : Finset (Fin t)).card := Finset.card_image_le
      _ = t := by simp
      _ ≤ max 2 t := le_max_right _ _
  · have hd1 : d = 1 := by omega
    subst hd1
    refine ⟨{∅, Finset.univ}, ?_, ?_⟩
    · rw [isStrongJKDFamily_iff]
      intro J K hJK _ _
      by_cases hK : K.Nonempty
      · have hKuniv : K = Finset.univ := by
          ext i
          obtain ⟨a, ha⟩ := hK
          have hi : i = a := Subsingleton.elim i a
          exact ⟨fun _ ↦ Finset.mem_univ i, fun _ ↦ hi ▸ ha⟩
        have hJempty : J = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro i hiJ
          exact Finset.disjoint_left.1 hJK hiJ (hKuniv ▸ Finset.mem_univ i)
        refine ⟨Finset.univ, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_, ?_⟩
        · simp [hJempty]
        · exact Finset.subset_univ K
      · rw [Finset.not_nonempty_iff_eq_empty] at hK
        exact ⟨∅, Finset.mem_insert_self _ _, by simp, by simp [hK]⟩
    · exact (Finset.card_le_two).trans (le_max_left _ _)

/-! ### Section 3 remark (`main.tex:392`): `(j + k)^(j + k) / (j^j * k^k) = (jk)^{O(min(j, k))}` -/

/-- **Section 3 remark (`main.tex:392`)**:
For all `j, k ≥ 1`, `(j + k)^(j + k) / (j^j * k^k) ≤ (e · (j + k))^(min j k)`. -/
theorem familyRatio_le_exp_mul_pow_min {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) :
    ((j + k : ℝ) ^ (j + k)) / ((j : ℝ) ^ j * (k : ℝ) ^ k) ≤
      (Real.exp 1 * (j + k : ℝ)) ^ min j k := by
  have helper : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → b ≤ a →
      ((a + b : ℝ) ^ (a + b)) / ((a : ℝ) ^ a * (b : ℝ) ^ b) ≤
        (Real.exp 1 * (a + b : ℝ)) ^ b := by
    intro a b ha hb _
    have ha_pos : (0 : ℝ) < a := Nat.cast_pos.2 (by omega)
    have hb_pos : (0 : ℝ) < b := Nat.cast_pos.2 (by omega)
    have h1 : ((a + b : ℝ) / a) ^ a ≤ Real.exp b := by
      calc ((a + b : ℝ) / a) ^ a
          = (1 + (b : ℝ) / a) ^ a := by congr 1; field_simp
        _ ≤ (Real.exp ((b : ℝ) / a)) ^ a :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp ((b : ℝ) / a)]) a
        _ = Real.exp ((a : ℝ) * ((b : ℝ) / a)) := (Real.exp_nat_mul _ a).symm
        _ = Real.exp b := by congr 1; field_simp
    have h2 : ((a + b : ℝ) / b) ^ b ≤ (a + b : ℝ) ^ b := by
      refine pow_le_pow_left₀ (by positivity) ?_ b
      exact div_le_self (by positivity) (by exact_mod_cast hb)
    calc ((a + b : ℝ) ^ (a + b)) / ((a : ℝ) ^ a * (b : ℝ) ^ b)
        = ((a + b : ℝ) / a) ^ a * ((a + b : ℝ) / b) ^ b := by
          rw [pow_add, div_pow, div_pow, div_mul_div_comm]
      _ ≤ Real.exp b * (a + b : ℝ) ^ b :=
          mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le
      _ = (Real.exp 1 * (a + b : ℝ)) ^ b := by
          rw [mul_pow, ← Real.exp_nat_mul, mul_one]
  rcases le_total j k with hjk | hkj
  · rw [min_eq_left hjk]
    simpa only [add_comm (j : ℝ) (k : ℝ), add_comm j k, mul_comm ((j : ℝ) ^ j)] using
      helper k j hk hj hjk
  · rw [min_eq_right hkj]
    exact helper j k hj hk hkj

/-- Coarse logarithmic bound: `log ((j + k)^(j + k) / (j^j * k^k)) ≤ j + k` for all `j, k ≥ 1`. -/
theorem log_familyRatio_le_add {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) :
    Real.log (((j + k : ℝ) ^ (j + k)) / ((j : ℝ) ^ j * (k : ℝ) ^ k)) ≤ (j + k : ℝ) := by
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.2 (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have h1 : Real.log ((j + k : ℝ) / j) ≤ (k : ℝ) / j := by
    have := Real.log_le_sub_one_of_pos (by positivity : 0 < (j + k : ℝ) / j)
    have heq : (j + k : ℝ) / j - 1 = (k : ℝ) / j := by field_simp; ring
    linarith
  have h2 : Real.log ((j + k : ℝ) / k) ≤ (j : ℝ) / k := by
    have := Real.log_le_sub_one_of_pos (by positivity : 0 < (j + k : ℝ) / k)
    have heq : (j + k : ℝ) / k - 1 = (j : ℝ) / k := by field_simp; ring
    linarith
  have heq : ((j + k : ℝ) ^ (j + k)) / ((j : ℝ) ^ j * (k : ℝ) ^ k) =
      ((j + k : ℝ) / j) ^ j * ((j + k : ℝ) / k) ^ k := by
    rw [pow_add, div_pow, div_pow, div_mul_div_comm]
  rw [heq, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have hmul1 : (j : ℝ) * Real.log ((j + k : ℝ) / j) ≤ k := by
    calc (j : ℝ) * Real.log ((j + k : ℝ) / j)
        ≤ (j : ℝ) * ((k : ℝ) / j) := mul_le_mul_of_nonneg_left h1 hj_pos.le
      _ = k := mul_div_cancel₀ _ hj_pos.ne'
  have hmul2 : (k : ℝ) * Real.log ((j + k : ℝ) / k) ≤ j := by
    calc (k : ℝ) * Real.log ((j + k : ℝ) / k)
        ≤ (k : ℝ) * ((j : ℝ) / k) := mul_le_mul_of_nonneg_left h2 hk_pos.le
      _ = j := mul_div_cancel₀ _ hk_pos.ne'
  linarith

/-- Explicit `(jk)^{O(min(j, k))}` upper bound on `familySampleCount j k d` (used in Theorem 1.1):
for `2 ≤ d`, `1 ≤ j`, `1 ≤ k`,
`familySampleCount j k d ≤ ⌈3 * (j + k) * (e * (j + k))^{min j k} * log d⌉₊`. -/
theorem familySampleCount_le_exp_pow_min {j k d : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) (hd : 2 ≤ d) :
    familySampleCount j k d ≤
      ⌈3 * ((j + k : ℝ) * (Real.exp 1 * (j + k : ℝ)) ^ min j k) * Real.log d⌉₊ := by
  unfold familySampleCount
  apply Nat.ceil_mono
  have hrat := familyRatio_le_exp_mul_pow_min hj hk
  have hlog_nn : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
  have hsplit : ((j + k : ℝ) ^ (j + k + 1)) / ((j : ℝ) ^ j * (k : ℝ) ^ k) =
      (j + k : ℝ) * (((j + k : ℝ) ^ (j + k)) / ((j : ℝ) ^ j * (k : ℝ) ^ k)) := by
    rw [pow_succ']
    ring
  rw [hsplit]
  have hmul : (j + k : ℝ) * (((j + k : ℝ) ^ (j + k)) / ((j : ℝ) ^ j * (k : ℝ) ^ k)) ≤
      (j + k : ℝ) * (Real.exp 1 * (j + k : ℝ)) ^ min j k :=
    mul_le_mul_of_nonneg_left hrat (by positivity)
  nlinarith

end Papers.arxiv_2106_16112
