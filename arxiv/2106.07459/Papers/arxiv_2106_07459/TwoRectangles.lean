module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Dumitrescu, Josef Tkadlec, "Piercing
   All Translates of a Set of Axis-Parallel Rectangles", arXiv:2106.07459,
   https://arxiv.org/abs/2106.07459. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_07459.TwoRectanglesLattices

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 1: Piercing Two Axis-Parallel Rectangles

Integral upper-bound argument (Claims 1–3, `main.tex:417-531`) and complete proof of Theorem 1
(`thm:two`, `main.tex:317-328`) from *Piercing All Translates of a Set of Axis-Parallel Rectangles*
(`arXiv:2106.07459`) by Adrian Dumitrescu and Josef Tkadlec.

## Main definitions

- `Papers.arxiv_2106_07459.rectAt`, `zoneInterval`, `zoneSet`, `zoneAt`, `regionX`, `regionW`:
  rectangles `R_a`, zone `Z_a`, and corner regions `X`, `W` (`main.tex:427-455`).
- `Papers.arxiv_2106_07459.countZone`, `countOutside`: point counts `I_a`, `J_a`
  (`main.tex:454`).

## Main results

- `Papers.arxiv_2106_07459.claim1`, `claim2`, `claim3`: Claims 1–3 (`main.tex:459-516`).
- `Papers.arxiv_2106_07459.theorem_two_part_i`, `theorem_two_part_ii`, `theorem_two`:
  Theorem 1 (`thm:two`, `main.tex:317-324`), equality cases `k = 1` and `min(x, y) = 0`
  (`main.tex:326-328`), and the `2 × 3` battleship density witness (`main.tex:157`).
-/

public section

open scoped ENNReal Pointwise Topology
open MeasureTheory Filter

namespace Papers.arxiv_2106_07459

/-! ### Zone, regions X and W, and Claims 1–3 (`main.tex:427-516`) -/

/-- The `w × h` rectangle `R_a = [a_x - w, a_x] × [a_y - h, a_y]` with top-right corner `a`
(`main.tex:427`). -/
public noncomputable def rectAt (a : Plane) (w h : ℝ) : Set Plane :=
  (a - pt w h) +ᵥ axisRectSet w h

public theorem mem_rectAt_iff {a p : Plane} {w h : ℝ} :
    p ∈ rectAt a w h ↔ (a 0 - w ≤ p 0 ∧ p 0 ≤ a 0) ∧ (a 1 - h ≤ p 1 ∧ p 1 ≤ a 1) := by
  rw [rectAt, mem_vadd_axisRectSet_iff]
  simp only [PiLp.sub_apply, pt_zero, pt_one, sub_add_cancel]

/-- The 1D zone union `⋃_{i=0}^{k-1} [i + t, i + 1]` inside `[0, k + t]`. -/
public def zoneInterval (k : ℕ) (t : ℝ) : Set ℝ :=
  ⋃ i : Fin k, Set.Icc ((i : ℝ) + t) ((i : ℝ) + 1)

/-- The zone `Z ⊆ [0, k + x] × [0, k + y]` consisting of `k²` closed rectangles of size
`(1 - x) × (1 - y)` (`main.tex:451-453`). -/
public def zoneSet (k : ℕ) (x y : ℝ) : Set Plane :=
  {p : Plane | p 0 ∈ zoneInterval k x ∧ p 1 ∈ zoneInterval k y}

/-- The translated zone `Z_a ⊆ R_a` for top-right corner `a` (`main.tex:451`). -/
public noncomputable def zoneAt (a : Plane) (k : ℕ) (x y : ℝ) : Set Plane :=
  (a - pt ((k : ℝ) + x) ((k : ℝ) + y)) +ᵥ zoneSet k x y

/-- Region `X = {a ∈ ℝ² | R_a ∩ D_r ≠ ∅}` (`main.tex:433`). -/
public def regionX (r w h : ℝ) : Set Plane :=
  {a : Plane | (rectAt a w h ∩ disk r).Nonempty}

/-- Region `W = {a ∈ ℝ² | R_a ⊆ D_r}` (`main.tex:434`). -/
public def regionW (r w h : ℝ) : Set Plane :=
  {a : Plane | rectAt a w h ⊆ disk r}

public theorem zoneSet_subset_axisRectSet {k : ℕ} {x y : ℝ}
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) :
    zoneSet k x y ⊆ axisRectSet ((k : ℝ) + x) ((k : ℝ) + y) := by
  intro p ⟨hpx, hpy⟩
  rw [mem_axisRectSet_iff]
  rcases Set.mem_iUnion.mp hpx with ⟨i, hi1, hi2⟩
  rcases Set.mem_iUnion.mp hpy with ⟨j, hj1, hj2⟩
  have hiR : ((i : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast i.isLt
  have hjR : ((j : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast j.isLt
  have hi0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

public theorem zoneSet_measurableSet (k : ℕ) (x y : ℝ) : MeasurableSet (zoneSet k x y) := by
  have hI : ∀ t : ℝ, MeasurableSet (zoneInterval k t) := fun t ↦
    MeasurableSet.iUnion fun _ ↦ measurableSet_Icc
  have hpre : zoneSet k x y =
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹'
        Set.pi Set.univ (fun c : Fin 2 ↦ if c = 0 then zoneInterval k x else zoneInterval k y) := by
    ext p
    simp [zoneSet, Fin.forall_fin_two]
  rw [hpre]
  exact (MeasurableSet.pi Set.countable_univ fun c _ ↦ by
    fin_cases c <;> exact hI _).preimage (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.measurable

private lemma volume_zoneInterval {k : ℕ} {t : ℝ} (ht0 : 0 ≤ t) :
    volume (zoneInterval k t) = ENNReal.ofReal ((k : ℝ) * (1 - t)) := by
  let f : Fin k → Set ℝ := fun i ↦ Set.Ico ((i : ℝ) + t) ((i : ℝ) + 1)
  have hae : (zoneInterval k t : Set ℝ) =ᵐ[volume] ⋃ i : Fin k, f i := by
    refine Filter.EventuallyEqSet.countable_iUnion fun i ↦ ?_
    exact MeasureTheory.Ico_ae_eq_Icc.symm
  have hdisj : Pairwise (Function.onFun Disjoint f) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro u hui huj
    apply hij
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hlt
      linarith [hui.2, huj.1]
    · have hle : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast hgt
      linarith [huj.2, hui.1]
  rw [measure_congr hae, measure_iUnion hdisj (fun _ ↦ measurableSet_Ico), tsum_fintype]
  have hterm : ∀ i : Fin k, volume (f i) = ENNReal.ofReal (1 - t) := fun i ↦ by
    dsimp only [f]
    rw [Real.volume_Ico]
    congr 1
    ring
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k)]

/-- Area of the zone `Z` (`main.tex:453`): `Area(Z) = k² (1 - x) (1 - y)`. -/
public theorem volume_zoneSet {k : ℕ} {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) :
    volume (zoneSet k x y) = ENNReal.ofReal ((k : ℝ) ^ 2 * (1 - x) * (1 - y)) := by
  have hpre : zoneSet k x y =
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹'
        Set.pi Set.univ (fun c : Fin 2 ↦ if c = 0 then zoneInterval k x else zoneInterval k y) := by
    ext p
    simp [zoneSet, Fin.forall_fin_two]
  have hI : ∀ t : ℝ, MeasurableSet (zoneInterval k t) := fun t ↦
    MeasurableSet.iUnion fun _ ↦ measurableSet_Icc
  have hmeas : MeasurableSet (Set.pi Set.univ
      (fun c : Fin 2 ↦ if c = 0 then zoneInterval k x else zoneInterval k y)) :=
    MeasurableSet.pi Set.countable_univ fun c _ ↦ by fin_cases c <;> exact hI _
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 2)
  rw [hpre, hmp.measure_preimage hmeas.nullMeasurableSet, volume_pi, Measure.pi_pi,
    Fin.prod_univ_two]
  have hne : (1 : Fin 2) ≠ 0 := by decide
  simp only [↓reduceIte, hne, volume_zoneInterval hx0, volume_zoneInterval hy0]
  rw [← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg k) (by linarith))]
  congr 1
  ring

public theorem regionW_subset_regionX {r w h : ℝ} (hw : 0 ≤ w) (hh : 0 ≤ h) :
    regionW r w h ⊆ regionX r w h := by
  intro a ha
  have ha_mem : a ∈ rectAt a w h := by
    rw [mem_rectAt_iff]
    exact ⟨⟨by linarith, le_rfl⟩, ⟨by linarith, le_rfl⟩⟩
  exact ⟨a, ha_mem, ha ha_mem⟩

public theorem regionW_measurableSet (r w h : ℝ) : MeasurableSet (regionW r w h) := by
  have hEq : regionW r w h = ⋂ q ∈ axisRectSet w h, (q +ᵥ disk r) := by
    ext a
    simp only [regionW, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro ha q hq
      have hmem : a - q ∈ rectAt a w h := by
        rw [mem_rectAt_iff]
        rw [mem_axisRectSet_iff] at hq
        simp only [PiLp.sub_apply]
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      exact ⟨a - q, ha hmem, by simp [vadd_eq_add]⟩
    · intro ha p hp
      rw [mem_rectAt_iff] at hp
      have hq : a - p ∈ axisRectSet w h := by
        rw [mem_axisRectSet_iff]
        simp only [PiLp.sub_apply]
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      obtain ⟨d, hd, hEq⟩ := ha (a - p) hq
      have hdp : d = p := by
        have hEq' : (a - p) + d = a := hEq
        calc
          d = (a - p + d) - (a - p) := by abel
          _ = a - (a - p) := by rw [hEq']
          _ = p := by abel
      exact hdp ▸ hd
  rw [hEq]
  refine (isClosed_biInter fun q _ ↦ ?_).measurableSet
  have hpre : q +ᵥ disk r = (fun x : Plane ↦ x - q) ⁻¹' Metric.closedBall 0 r := by
    ext x
    simp [disk_eq_closedBall, dist_eq_norm]
  rw [hpre]
  exact Metric.isClosed_closedBall.preimage (continuous_sub_right q)

public theorem disk_sub_subset_regionW {r w h : ℝ} (hw : 0 ≤ w) (hh : 0 ≤ h) :
    disk (r - (w + h)) ⊆ regionW r w h := by
  intro a ha p hp
  rw [mem_rectAt_iff] at hp
  rw [mem_disk_iff] at ha ⊢
  have hdiff : p - a = pt (p 0 - a 0) (p 1 - a 1) := by apply pt_ext <;> simp
  have hnorm : ‖p - a‖ ≤ w + h := by
    rw [hdiff]
    have h0 : |p 0 - a 0| ≤ w := by rw [abs_le]; exact ⟨by linarith, by linarith⟩
    have h1 : |p 1 - a 1| ≤ h := by rw [abs_le]; exact ⟨by linarith, by linarith⟩
    linarith [norm_pt_le (p 0 - a 0) (p 1 - a 1)]
  calc
    ‖p‖ = ‖a + (p - a)‖ := by simp
    _ ≤ ‖a‖ + ‖p - a‖ := norm_add_le _ _
    _ ≤ (r - (w + h)) + (w + h) := add_le_add ha hnorm
    _ = r := by ring

public theorem regionX_measurableSet (r w h : ℝ) : MeasurableSet (regionX r w h) := by
  have hEq : regionX r w h = disk r + axisRectSet w h := by
    ext a
    simp only [regionX, Set.mem_ofPred_eq, Set.Nonempty, Set.mem_inter_iff, Set.mem_add]
    constructor
    · rintro ⟨p, hpR, hpD⟩
      rw [mem_rectAt_iff] at hpR
      refine ⟨p, hpD, a - p, ?_, by abel⟩
      rw [mem_axisRectSet_iff]
      simp only [PiLp.sub_apply]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rintro ⟨d, hd, q, hq, rfl⟩
      refine ⟨d, ?_, hd⟩
      rw [mem_rectAt_iff]
      rw [mem_axisRectSet_iff] at hq
      simp only [PiLp.add_apply]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  rw [hEq]
  exact ((disk_isCompact r).add (axisRectSet_isCompact w h)).isClosed.measurableSet

private lemma exists_k_disjoint_unit_Icc {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t) :
    ∃ s : Fin k → ℝ,
      (∀ i, 0 ≤ s i ∧ s i + 1 ≤ (k : ℝ) + t) ∧
      Pairwise (fun i j ↦ Disjoint (Set.Icc (s i) (s i + 1)) (Set.Icc (s j) (s j + 1))) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  let ε : ℝ := t / k
  have hε : 0 < ε := div_pos ht hkpos
  refine ⟨fun i ↦ (i : ℕ) * (1 + ε), ?_, ?_⟩
  · intro i
    have hi0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    have hi_le : ((i : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast i.isLt
    have hmul : ((i : ℕ) : ℝ) * ε ≤ t := by
      have : ((i : ℕ) : ℝ) * ε ≤ (k : ℝ) * ε := mul_le_mul_of_nonneg_right (by linarith) hε.le
      rwa [mul_div_cancel₀ _ hkpos.ne'] at this
    exact ⟨mul_nonneg hi0 (by linarith), by linarith⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro u hui huj
    apply hij
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hlt
      have : ((i : ℕ) : ℝ) * (1 + ε) + 1 < ((j : ℕ) : ℝ) * (1 + ε) := by nlinarith
      linarith [hui.2, huj.1]
    · have hle : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast hgt
      have : ((j : ℕ) : ℝ) * (1 + ε) + 1 < ((i : ℕ) : ℝ) * (1 + ε) := by nlinarith
      linarith [huj.2, hui.1]

private lemma exists_k_disjoint_unit_Icc_avoiding {k : ℕ} (hk : 1 ≤ k) {t u : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 ≤ u) (hu1 : u ≤ (k : ℝ) + t)
    (hunot : u ∉ zoneInterval k t) :
    ∃ s : Fin k → ℝ,
      (∀ i, 0 ≤ s i ∧ s i + 1 ≤ (k : ℝ) + t ∧ u ∉ Set.Icc (s i) (s i + 1)) ∧
      Pairwise (fun i j ↦ Disjoint (Set.Icc (s i) (s i + 1)) (Set.Icc (s j) (s j + 1))) := by
  let m : ℕ := Nat.floor u
  have hm_le : (m : ℝ) ≤ u := Nat.floor_le hu0
  have hm_lt : u < (m : ℝ) + 1 := Nat.lt_floor_add_one u
  have hm_le_k : m ≤ k := by
    have hlt : (m : ℝ) < (k : ℝ) + 1 := by linarith
    have hltN : m < k + 1 := by exact_mod_cast hlt
    omega
  by_cases hmk : m = k
  · have hku : (k : ℝ) < u := by
      have hge : (k : ℝ) ≤ u := hmk ▸ hm_le
      refine lt_of_le_of_ne hge ?_
      intro heq
      apply hunot
      refine Set.mem_iUnion.mpr ⟨⟨k - 1, by omega⟩, ?_⟩
      have hk1 : ((k - 1 : ℕ) : ℝ) + 1 = k := by
        have : (k - 1 : ℕ) + 1 = k := by omega
        exact_mod_cast this
      exact ⟨by linarith, by linarith⟩
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
    let ε : ℝ := (u - k) / k
    have hε : 0 < ε := div_pos (by linarith) hkpos
    refine ⟨fun i ↦ (i : ℕ) * (1 + ε), ?_, ?_⟩
    · intro i
      have hi0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
      have hi_le : ((i : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast i.isLt
      have hright : ((i : ℕ) : ℝ) * (1 + ε) + 1 < u := by
        have h1 : ((i : ℕ) : ℝ) * ε < (k : ℝ) * ε := mul_lt_mul_of_pos_right (by linarith) hε
        rw [mul_div_cancel₀ _ hkpos.ne'] at h1
        linarith
      exact ⟨mul_nonneg hi0 (by linarith), by linarith, fun hmem ↦ by linarith [hmem.2]⟩
    · intro i j hij
      rw [Set.disjoint_left]
      intro v hvi hvj
      apply hij
      apply Fin.ext
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hlt
        have : ((i : ℕ) : ℝ) * (1 + ε) + 1 < ((j : ℕ) : ℝ) * (1 + ε) := by nlinarith
        linarith [hvi.2, hvj.1]
      · have hle : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast hgt
        have : ((j : ℕ) : ℝ) * (1 + ε) + 1 < ((i : ℕ) : ℝ) * (1 + ε) := by nlinarith
        linarith [hvj.2, hvi.1]
  · have hm_lt_k : m < k := by omega
    have hu_lt_mt : u < (m : ℝ) + t := by
      by_contra hge
      push Not at hge
      apply hunot
      exact Set.mem_iUnion.mpr ⟨⟨m, hm_lt_k⟩, ⟨hge, hm_lt.le⟩⟩
    by_cases hm0 : m = 0
    · have hut : u < t := by simpa [hm0] using hu_lt_mt
      let ε : ℝ := (t - u) / (k + 1)
      have hε : 0 < ε := div_pos (by linarith) (by positivity)
      refine ⟨fun i ↦ u + ε + (i : ℕ) * (1 + ε), ?_, ?_⟩
      · intro i
        have hi0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
        have hi_le : ((i : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast i.isLt
        have hmul : (((i : ℕ) : ℝ) + 1) * ε ≤ t - u := by
          have : (((i : ℕ) : ℝ) + 1) * ε ≤ ((k : ℝ) + 1) * ε :=
            mul_le_mul_of_nonneg_right (by linarith) hε.le
          rwa [mul_div_cancel₀ _ (by positivity)] at this
        exact ⟨by nlinarith, by linarith, fun hmem ↦ by nlinarith [hmem.1]⟩
      · intro i j hij
        rw [Set.disjoint_left]
        intro v hvi hvj
        apply hij
        apply Fin.ext
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hlt
          have : u + ε + ((i : ℕ) : ℝ) * (1 + ε) + 1 < u + ε + ((j : ℕ) : ℝ) * (1 + ε) := by
            nlinarith
          linarith [hvi.2, hvj.1]
        · have hle : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast hgt
          have : u + ε + ((j : ℕ) : ℝ) * (1 + ε) + 1 < u + ε + ((i : ℕ) : ℝ) * (1 + ε) := by
            nlinarith
          linarith [hvj.2, hvi.1]
    · have hm_pos : 1 ≤ m := by omega
      have hmu : (m : ℝ) < u := by
        refine lt_of_le_of_ne hm_le ?_
        intro heq
        apply hunot
        refine Set.mem_iUnion.mpr ⟨⟨m - 1, by omega⟩, ?_⟩
        have hm1 : ((m - 1 : ℕ) : ℝ) + 1 = m := by
          have : (m - 1 : ℕ) + 1 = m := by omega
          exact_mod_cast this
        exact ⟨by linarith, by linarith⟩
      have hmposR : (0 : ℝ) < m := by exact_mod_cast hm_pos
      let ε₁ : ℝ := (u - m) / m
      have hε₁ : 0 < ε₁ := div_pos (by linarith) hmposR
      let ε₂ : ℝ := ((m : ℝ) + t - u) / ((k - m : ℕ) + 1)
      have hε₂ : 0 < ε₂ := div_pos (by linarith) (by positivity)
      let s : Fin k → ℝ := fun i ↦
        if (i : ℕ) < m then (i : ℕ) * (1 + ε₁)
        else u + ε₂ + (((i : ℕ) - m : ℕ) : ℝ) * (1 + ε₂)
      refine ⟨s, ?_, ?_⟩
      · intro i
        dsimp only [s]
        split_ifs with him
        · have hi0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
          have hi_le : ((i : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast him
          have hright : ((i : ℕ) : ℝ) * (1 + ε₁) + 1 < u := by
            have h1 : ((i : ℕ) : ℝ) * ε₁ < (m : ℝ) * ε₁ :=
              mul_lt_mul_of_pos_right (by linarith) hε₁
            rw [mul_div_cancel₀ _ hmposR.ne'] at h1
            linarith
          exact ⟨mul_nonneg hi0 (by linarith), by linarith, fun hmem ↦ by linarith [hmem.2]⟩
        · have hge : m ≤ (i : ℕ) := by omega
          have hj0 : (0 : ℝ) ≤ ((i : ℕ) - m : ℕ) := Nat.cast_nonneg _
          have hj_le : (((i : ℕ) - m : ℕ) : ℝ) + 1 ≤ ((k - m : ℕ) : ℝ) := by
            have : (i : ℕ) - m + 1 ≤ k - m := by omega
            exact_mod_cast this
          have hkm : ((k - m : ℕ) : ℝ) = (k : ℝ) - m := Nat.cast_sub hm_le_k
          have hmul : ((((i : ℕ) - m : ℕ) : ℝ) + 1) * ε₂ ≤ (m : ℝ) + t - u := by
            have : ((((i : ℕ) - m : ℕ) : ℝ) + 1) * ε₂ ≤ (((k - m : ℕ) : ℝ) + 1) * ε₂ :=
              mul_le_mul_of_nonneg_right (by linarith) hε₂.le
            rwa [mul_div_cancel₀ _ (by positivity)] at this
          exact ⟨by nlinarith, by linarith, fun hmem ↦ by nlinarith [hmem.1]⟩
      · intro i j hij
        rw [Set.disjoint_left]
        intro v hvi hvj
        apply hij
        apply Fin.ext
        by_contra hne
        dsimp only [s] at hvi hvj
        split_ifs at hvi hvj with him hjm hjm
        · rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hle : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hlt
            have : ((i : ℕ) : ℝ) * (1 + ε₁) + 1 < ((j : ℕ) : ℝ) * (1 + ε₁) := by nlinarith
            linarith [hvi.2, hvj.1]
          · have hle : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast hgt
            have : ((j : ℕ) : ℝ) * (1 + ε₁) + 1 < ((i : ℕ) : ℝ) * (1 + ε₁) := by nlinarith
            linarith [hvj.2, hvi.1]
        · have hi_le : ((i : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast him
          have hright : ((i : ℕ) : ℝ) * (1 + ε₁) + 1 < u := by
            have h1 : ((i : ℕ) : ℝ) * ε₁ < (m : ℝ) * ε₁ :=
              mul_lt_mul_of_pos_right (by linarith) hε₁
            rw [mul_div_cancel₀ _ hmposR.ne'] at h1
            linarith
          have hj0 : (0 : ℝ) ≤ ((j : ℕ) - m : ℕ) := Nat.cast_nonneg _
          nlinarith [hvi.2, hvj.1]
        · have hj_le : ((j : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast hjm
          have hright : ((j : ℕ) : ℝ) * (1 + ε₁) + 1 < u := by
            have h1 : ((j : ℕ) : ℝ) * ε₁ < (m : ℝ) * ε₁ :=
              mul_lt_mul_of_pos_right (by linarith) hε₁
            rw [mul_div_cancel₀ _ hmposR.ne'] at h1
            linarith
          have hi0 : (0 : ℝ) ≤ ((i : ℕ) - m : ℕ) := Nat.cast_nonneg _
          nlinarith [hvj.2, hvi.1]
        · rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hle : (((i : ℕ) - m : ℕ) : ℝ) + 1 ≤ ((j : ℕ) - m : ℕ) := by
              have : (i : ℕ) - m + 1 ≤ (j : ℕ) - m := by omega
              exact_mod_cast this
            have : u + ε₂ + (((i : ℕ) - m : ℕ) : ℝ) * (1 + ε₂) + 1 <
                u + ε₂ + (((j : ℕ) - m : ℕ) : ℝ) * (1 + ε₂) := by nlinarith
            linarith [hvi.2, hvj.1]
          · have hle : (((j : ℕ) - m : ℕ) : ℝ) + 1 ≤ ((i : ℕ) - m : ℕ) := by
              have : (j : ℕ) - m + 1 ≤ (i : ℕ) - m := by omega
              exact_mod_cast this
            have : u + ε₂ + (((j : ℕ) - m : ℕ) : ℝ) * (1 + ε₂) + 1 <
                u + ε₂ + (((i : ℕ) - m : ℕ) : ℝ) * (1 + ε₂) := by nlinarith
            linarith [hvj.2, hvi.1]

/-- Number `I_a` of points of `P_r` in the zone `Z_a` (`main.tex:454`). -/
public noncomputable def countZone (Pr : Finset Plane) (a : Plane) (k : ℕ) (x y : ℝ) : ℕ :=
  by classical exact (Pr.filter (fun p ↦ p ∈ zoneAt a k x y)).card

/-- Number `J_a` of points of `P_r` in `R_a \ Z_a` (`main.tex:454`). -/
public noncomputable def countOutside (Pr : Finset Plane) (a : Plane) (k : ℕ) (x y : ℝ) : ℕ :=
  by classical exact
    (Pr.filter (fun p ↦ p ∈ rectAt a ((k : ℝ) + x) ((k : ℝ) + y) \ zoneAt a k x y)).card

/-- Claim 1 (`claim1`, `main.tex:459-461`): for `a ∈ W`, `(k + 1) I_a + k J_a ≥ k (k + 1)`. -/
public theorem claim1 {k : ℕ} (hk : 1 ≤ k) {x y r : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1)
    {P : Set Plane} (hP : IsPiercing {axisRectSet ((k : ℝ) + x) 1, axisRectSet 1 ((k : ℝ) + y)} P)
    (hfin : (P ∩ disk r).Finite) {a : Plane}
    (haW : a ∈ regionW r ((k : ℝ) + x) ((k : ℝ) + y)) :
    (k + 1) * countZone hfin.toFinset a k x y + k * countOutside hfin.toFinset a k x y ≥
      k * (k + 1) := by
  classical
  let w : ℝ := (k : ℝ) + x
  let h : ℝ := (k : ℝ) + y
  let Pr : Finset Plane := hfin.toFinset
  let S_in : Finset Plane := Pr.filter (fun p ↦ p ∈ zoneAt a k x y)
  let S_out : Finset Plane := Pr.filter (fun p ↦ p ∈ rectAt a w h \ zoneAt a k x y)
  let S_all : Finset Plane := Pr.filter (fun p ↦ p ∈ rectAt a w h)
  have hZsub : zoneAt a k x y ⊆ rectAt a w h := by
    intro p hp
    rcases hp with ⟨q, hq, rfl⟩
    exact ⟨q, zoneSet_subset_axisRectSet hx0.le hy0.le hq, rfl⟩
  have hsum_card : countZone Pr a k x y + countOutside Pr a k x y = S_all.card := by
    have hdisj : Disjoint S_in S_out := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact (Finset.mem_filter.mp hp2).2.2 (Finset.mem_filter.mp hp1).2
    have hunion : S_in ∪ S_out = S_all := by
      ext p
      simp only [S_in, S_out, S_all, Finset.mem_union, Finset.mem_filter, Set.mem_sdiff]
      constructor
      · rintro (⟨hp, hpZ⟩ | ⟨hp, hpR, _⟩)
        · exact ⟨hp, hZsub hpZ⟩
        · exact ⟨hp, hpR⟩
      · rintro ⟨hp, hpR⟩
        by_cases hpZ : p ∈ zoneAt a k x y
        · exact Or.inl ⟨hp, hpZ⟩
        · exact Or.inr ⟨hp, hpR, hpZ⟩
    change S_in.card + S_out.card = S_all.card
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hmem_w : axisRectSet w 1 ∈ ({axisRectSet ((k : ℝ) + x) 1, axisRectSet 1 ((k : ℝ) + y)} :
      Set (Set Plane)) := Or.inl rfl
  have hmem_h : axisRectSet 1 h ∈ ({axisRectSet ((k : ℝ) + x) 1, axisRectSet 1 ((k : ℝ) + y)} :
      Set (Set Plane)) := Or.inr rfl
  -- Step 1: `S_all.card ≥ k` always.
  have hall_ge_k : k ≤ S_all.card := by
    obtain ⟨s, hs_in, hs_disj⟩ := exists_k_disjoint_unit_Icc hk hx0
    let pick : Fin k → Plane := fun i ↦
      Classical.choose ((isPiercing_iff.mp hP) (axisRectSet 1 h) hmem_h (a - pt w h + pt (s i) 0))
    have hpick : ∀ i : Fin k, pick i ∈ P ∧
        pick i ∈ (a - pt w h + pt (s i) 0) +ᵥ axisRectSet 1 h := fun i ↦
      Classical.choose_spec ((isPiercing_iff.mp hP) (axisRectSet 1 h) hmem_h
        (a - pt w h + pt (s i) 0))
    have hpick_mem : ∀ i : Fin k, pick i ∈ S_all := fun i ↦ by
      have hpR : pick i ∈ rectAt a w h := by
        rw [mem_rectAt_iff]
        have h1 := mem_vadd_axisRectSet_iff.mp (hpick i).2
        simp only [PiLp.add_apply, PiLp.sub_apply, pt_zero, pt_one, add_zero] at h1
        have hs := hs_in i
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      exact Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr ⟨(hpick i).1, haW hpR⟩, hpR⟩
    have hpick_inj : Function.Injective pick := fun i j hij ↦ by
      by_contra hne
      have hi := (mem_vadd_axisRectSet_iff.mp (hpick i).2).1
      have hj := (mem_vadd_axisRectSet_iff.mp (hpick j).2).1
      rw [hij] at hi
      simp only [PiLp.add_apply, PiLp.sub_apply, pt_zero] at hi hj
      exact Set.disjoint_left.mp (hs_disj hne)
        (show pick j 0 - (a 0 - w) ∈ Set.Icc (s i) (s i + 1) from ⟨by linarith, by linarith⟩)
        (show pick j 0 - (a 0 - w) ∈ Set.Icc (s j) (s j + 1) from ⟨by linarith, by linarith⟩)
    calc
      k = (Finset.univ : Finset (Fin k)).card := by simp
      _ = (Finset.univ.image pick).card := (Finset.card_image_of_injective _ hpick_inj).symm
      _ ≤ S_all.card := Finset.card_le_card (Finset.image_subset_iff.mpr fun i _ ↦ hpick_mem i)
  -- Step 2: case split on `J_a = 0` vs `J_a ≥ 1`.
  by_cases hJ : countOutside Pr a k x y = 0
  · rw [hJ, mul_zero, add_zero]
    have hI : k ≤ countZone Pr a k x y := by omega
    calc
      k * (k + 1) = (k + 1) * k := mul_comm _ _
      _ ≤ (k + 1) * countZone Pr a k x y := Nat.mul_le_mul_left _ hI
  · have hJpos : 0 < S_out.card := Nat.pos_of_ne_zero hJ
    obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp hJpos
    obtain ⟨hp₀Pr, hp₀R, hp₀notZ⟩ := Finset.mem_filter.mp hp₀
    let o : Plane := a - pt w h
    let q₀ : Plane := p₀ - o
    have hq₀R : q₀ ∈ axisRectSet w h := by
      rw [mem_axisRectSet_iff]
      rw [mem_rectAt_iff] at hp₀R
      simp only [q₀, o, PiLp.sub_apply, pt_zero, pt_one]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hq₀notZ : q₀ ∉ zoneSet k x y := by
      intro hmem
      apply hp₀notZ
      refine ⟨q₀, hmem, ?_⟩
      change o + (p₀ - o) = p₀
      abel
    have hor : q₀ 0 ∉ zoneInterval k x ∨ q₀ 1 ∉ zoneInterval k y := by
      by_contra hboth
      push Not at hboth
      exact hq₀notZ hboth
    have hall_ge_k1 : k + 1 ≤ S_all.card := by
      rcases hor with hnotx | hnoty
      · obtain ⟨s, hs_in, hs_disj⟩ := exists_k_disjoint_unit_Icc_avoiding hk hx0 hx1
          (mem_axisRectSet_iff.mp hq₀R).1.1 (mem_axisRectSet_iff.mp hq₀R).1.2 hnotx
        let pick : Fin k → Plane := fun i ↦
          Classical.choose ((isPiercing_iff.mp hP) (axisRectSet 1 h) hmem_h (o + pt (s i) 0))
        have hpick : ∀ i : Fin k, pick i ∈ P ∧
            pick i ∈ (o + pt (s i) 0) +ᵥ axisRectSet 1 h := fun i ↦
          Classical.choose_spec ((isPiercing_iff.mp hP) (axisRectSet 1 h) hmem_h (o + pt (s i) 0))
        have hpick_mem : ∀ i : Fin k, pick i ∈ S_all.erase p₀ := fun i ↦ by
          have hpR : pick i ∈ rectAt a w h := by
            rw [mem_rectAt_iff]
            have h1 := mem_vadd_axisRectSet_iff.mp (hpick i).2
            simp only [o, PiLp.add_apply, PiLp.sub_apply, pt_zero, pt_one, add_zero] at h1
            have hs := hs_in i
            exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
          have hne : pick i ≠ p₀ := by
            intro heq
            have h1 := (mem_vadd_axisRectSet_iff.mp (hpick i).2).1
            rw [heq] at h1
            simp only [PiLp.add_apply, pt_zero] at h1
            exact (hs_in i).2.2 ⟨by simp only [q₀, PiLp.sub_apply]; linarith,
              by simp only [q₀, PiLp.sub_apply]; linarith⟩
          exact Finset.mem_erase.mpr
            ⟨hne, Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr ⟨(hpick i).1, haW hpR⟩, hpR⟩⟩
        have hpick_inj : Function.Injective pick := fun i j hij ↦ by
          by_contra hne
          have hi := (mem_vadd_axisRectSet_iff.mp (hpick i).2).1
          have hj := (mem_vadd_axisRectSet_iff.mp (hpick j).2).1
          rw [hij] at hi
          simp only [PiLp.add_apply, pt_zero] at hi hj
          exact Set.disjoint_left.mp (hs_disj hne)
            (show pick j 0 - o 0 ∈ Set.Icc (s i) (s i + 1) from ⟨by linarith, by linarith⟩)
            (show pick j 0 - o 0 ∈ Set.Icc (s j) (s j + 1) from ⟨by linarith, by linarith⟩)
        have hle : k ≤ (S_all.erase p₀).card := by
          calc
            k = (Finset.univ : Finset (Fin k)).card := by simp
            _ = (Finset.univ.image pick).card := (Finset.card_image_of_injective _ hpick_inj).symm
            _ ≤ (S_all.erase p₀).card :=
                Finset.card_le_card (Finset.image_subset_iff.mpr fun i _ ↦ hpick_mem i)
        have hp₀S : p₀ ∈ S_all := Finset.mem_filter.mpr ⟨hp₀Pr, hp₀R⟩
        have hcard := Finset.card_erase_add_one hp₀S
        omega
      · obtain ⟨s, hs_in, hs_disj⟩ := exists_k_disjoint_unit_Icc_avoiding hk hy0 hy1
          (mem_axisRectSet_iff.mp hq₀R).2.1 (mem_axisRectSet_iff.mp hq₀R).2.2 hnoty
        let pick : Fin k → Plane := fun i ↦
          Classical.choose ((isPiercing_iff.mp hP) (axisRectSet w 1) hmem_w (o + pt 0 (s i)))
        have hpick : ∀ i : Fin k, pick i ∈ P ∧
            pick i ∈ (o + pt 0 (s i)) +ᵥ axisRectSet w 1 := fun i ↦
          Classical.choose_spec ((isPiercing_iff.mp hP) (axisRectSet w 1) hmem_w (o + pt 0 (s i)))
        have hpick_mem : ∀ i : Fin k, pick i ∈ S_all.erase p₀ := fun i ↦ by
          have hpR : pick i ∈ rectAt a w h := by
            rw [mem_rectAt_iff]
            have h1 := mem_vadd_axisRectSet_iff.mp (hpick i).2
            simp only [o, PiLp.add_apply, PiLp.sub_apply, pt_zero, pt_one, add_zero] at h1
            have hs := hs_in i
            exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
          have hne : pick i ≠ p₀ := by
            intro heq
            have h1 := (mem_vadd_axisRectSet_iff.mp (hpick i).2).2
            rw [heq] at h1
            simp only [PiLp.add_apply, pt_one] at h1
            exact (hs_in i).2.2 ⟨by simp only [q₀, PiLp.sub_apply]; linarith,
              by simp only [q₀, PiLp.sub_apply]; linarith⟩
          exact Finset.mem_erase.mpr
            ⟨hne, Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr ⟨(hpick i).1, haW hpR⟩, hpR⟩⟩
        have hpick_inj : Function.Injective pick := fun i j hij ↦ by
          by_contra hne
          have hi := (mem_vadd_axisRectSet_iff.mp (hpick i).2).2
          have hj := (mem_vadd_axisRectSet_iff.mp (hpick j).2).2
          rw [hij] at hi
          simp only [PiLp.add_apply, pt_one] at hi hj
          exact Set.disjoint_left.mp (hs_disj hne)
            (show pick j 1 - o 1 ∈ Set.Icc (s i) (s i + 1) from ⟨by linarith, by linarith⟩)
            (show pick j 1 - o 1 ∈ Set.Icc (s j) (s j + 1) from ⟨by linarith, by linarith⟩)
        have hle : k ≤ (S_all.erase p₀).card := by
          calc
            k = (Finset.univ : Finset (Fin k)).card := by simp
            _ = (Finset.univ.image pick).card := (Finset.card_image_of_injective _ hpick_inj).symm
            _ ≤ (S_all.erase p₀).card :=
                Finset.card_le_card (Finset.image_subset_iff.mpr fun i _ ↦ hpick_mem i)
        have hp₀S : p₀ ∈ S_all := Finset.mem_filter.mpr ⟨hp₀Pr, hp₀R⟩
        have hcard := Finset.card_erase_add_one hp₀S
        omega
    calc
      k * (k + 1) ≤ k * S_all.card := Nat.mul_le_mul_left k hall_ge_k1
      _ = k * (countZone Pr a k x y + countOutside Pr a k x y) := by rw [hsum_card]
      _ = k * countZone Pr a k x y + k * countOutside Pr a k x y := Nat.mul_add _ _ _
      _ ≤ (k + 1) * countZone Pr a k x y + k * countOutside Pr a k x y :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_succ k)) _

private lemma volume_neg_plane' (S : Set Plane) : volume (-S) = volume S := by
  have hsmul : (-1 : ℝ) • S = -S := by ext p; simp
  rw [← hsmul, Measure.addHaar_smul]
  simp

/-- Claim 2 (`claim2`, `main.tex:477-481`): integral identities for `I_a` and `J_a` over `X`. -/
public theorem claim2 {k : ℕ} {x y r : ℝ}
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    {Pr : Finset Plane} (hPr : ∀ p ∈ Pr, p ∈ disk r) :
    (∫⁻ a in regionX r ((k : ℝ) + x) ((k : ℝ) + y),
        (countZone Pr a k x y : ℝ≥0∞) ∂volume =
      (Pr.card : ℝ≥0∞) * volume (zoneSet k x y)) ∧
    (∫⁻ a in regionX r ((k : ℝ) + x) ((k : ℝ) + y),
        (countOutside Pr a k x y : ℝ≥0∞) ∂volume =
      (Pr.card : ℝ≥0∞) * volume (axisRectSet ((k : ℝ) + x) ((k : ℝ) + y) \ zoneSet k x y)) := by
  classical
  let w : ℝ := (k : ℝ) + x
  let h : ℝ := (k : ℝ) + y
  let c : Plane := pt w h
  let Z : Set Plane := zoneSet k x y
  let R : Set Plane := axisRectSet w h
  have hZsub : Z ⊆ R := zoneSet_subset_axisRectSet hx0 hy0
  have hZmeas : MeasurableSet Z := zoneSet_measurableSet k x y
  have hRmeas : MeasurableSet R := axisRectSet_measurableSet w h
  have hmem_shift : ∀ (S : Set Plane) (p a : Plane),
      p ∈ (a - c) +ᵥ S ↔ a ∈ (p + c) +ᵥ (-S) := fun S p a ↦ by
    constructor
    · rintro ⟨s, hs, hEq⟩
      refine ⟨-s, Set.neg_mem_neg.mpr hs, ?_⟩
      have hEq' : (a - c) + s = p := hEq
      change (p + c) + (-s) = a
      rw [← hEq']
      abel
    · rintro ⟨t, ht, hEq⟩
      refine ⟨-t, by simpa using ht, ?_⟩
      have hEq' : (p + c) + t = a := hEq
      change (a - c) + (-t) = p
      rw [← hEq']
      abel
  have hint_general : ∀ (S : Set Plane), S ⊆ R → MeasurableSet S →
      ∫⁻ a in regionX r w h,
          ((Pr.filter (fun p ↦ p ∈ (a - c) +ᵥ S)).card : ℝ≥0∞) ∂volume =
        (Pr.card : ℝ≥0∞) * volume S := by
    intro S hSR hSmeas
    have hfun : ∀ a : Plane,
        ((Pr.filter (fun p ↦ p ∈ (a - c) +ᵥ S)).card : ℝ≥0∞) =
          ∑ p ∈ Pr, ((p + c) +ᵥ (-S)).indicator (1 : Plane → ℝ≥0∞) a := by
      intro a
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hp : p ∈ (a - c) +ᵥ S
      · have ha : a ∈ (p + c) +ᵥ (-S) := (hmem_shift S p a).mp hp
        simp [hp, Set.indicator_of_mem ha]
      · have ha : a ∉ (p + c) +ᵥ (-S) := fun hmem ↦ hp ((hmem_shift S p a).mpr hmem)
        simp [hp, Set.indicator_of_notMem ha]
    simp_rw [hfun]
    rw [lintegral_finsetSum Pr
      (f := fun p a ↦ ((p + c) +ᵥ (-S)).indicator (1 : Plane → ℝ≥0∞) a)
      (fun p _ ↦ measurable_const.indicator ((hSmeas.neg).const_vadd (p + c)))]
    have hsubX : ∀ p ∈ Pr, (p + c) +ᵥ (-S) ⊆ regionX r w h := by
      intro p hpPr a ha
      have hpS : p ∈ (a - c) +ᵥ S := (hmem_shift S p a).mpr ha
      obtain ⟨s, hs, rfl⟩ := hpS
      exact ⟨(a - c) +ᵥ s, ⟨s, hSR hs, rfl⟩, hPr _ hpPr⟩
    have hterm : ∀ p ∈ Pr,
        ∫⁻ a in regionX r w h, ((p + c) +ᵥ (-S)).indicator (1 : Plane → ℝ≥0∞) a ∂volume =
          volume S := by
      intro p hpPr
      rw [lintegral_indicator_one ((hSmeas.neg).const_vadd (p + c)),
        Measure.restrict_apply ((hSmeas.neg).const_vadd (p + c)),
        Set.inter_eq_left.mpr (hsubX p hpPr), measure_vadd, volume_neg_plane']
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  constructor
  · exact hint_general Z hZsub hZmeas
  · have hdiff_eq : ∀ a : Plane, rectAt a w h \ zoneAt a k x y = (a - c) +ᵥ (R \ Z) := by
      intro a
      ext p
      simp only [rectAt, zoneAt, R, Z, c, Set.mem_sdiff, Set.mem_vadd_set]
      constructor
      · rintro ⟨⟨s, hsR, rfl⟩, hnot⟩
        exact ⟨s, ⟨hsR, fun hsZ ↦ hnot ⟨s, hsZ, rfl⟩⟩, rfl⟩
      · rintro ⟨s, ⟨hsR, hsnotZ⟩, rfl⟩
        refine ⟨⟨s, hsR, rfl⟩, ?_⟩
        rintro ⟨t, htZ, htEq⟩
        have hst : t = s := add_left_cancel htEq
        exact hsnotZ (hst ▸ htZ)
    have hEqJ : (fun a : Plane ↦ (countOutside Pr a k x y : ℝ≥0∞)) =
        fun a ↦ ((Pr.filter (fun p ↦ p ∈ (a - c) +ᵥ (R \ Z))).card : ℝ≥0∞) := by
      ext a
      dsimp only [countOutside]
      congr 2
      ext p
      simp only [Finset.mem_filter, ← hdiff_eq a, w, h]
    rw [hEqJ]
    exact hint_general (R \ Z) Set.sdiff_subset (hRmeas.diff hZmeas)

/-- Claim 3 (`claim3`, `main.tex:494-496`): `|P_r| ≥ Area(W) / (k + x y)`. -/
public theorem claim3 {k : ℕ} (hk : 1 ≤ k) {x y r : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1)
    {P : Set Plane} (hP : IsPiercing {axisRectSet ((k : ℝ) + x) 1, axisRectSet 1 ((k : ℝ) + y)} P)
    (hfin : (P ∩ disk r).Finite) :
    volume (regionW r ((k : ℝ) + x) ((k : ℝ) + y)) / ENNReal.ofReal ((k : ℝ) + x * y) ≤
      (hfin.toFinset.card : ℝ≥0∞) := by
  classical
  let w : ℝ := (k : ℝ) + x
  let h : ℝ := (k : ℝ) + y
  let Pr : Finset Plane := hfin.toFinset
  have hw0 : 0 ≤ w := by dsimp only [w]; positivity
  have hh0 : 0 ≤ h := by dsimp only [h]; positivity
  have hWmeas : MeasurableSet (regionW r w h) := regionW_measurableSet r w h
  have hWsubX : regionW r w h ⊆ regionX r w h := regionW_subset_regionX hw0 hh0
  have hPr_disk : ∀ p ∈ Pr, p ∈ disk r := fun p hp ↦ (hfin.mem_toFinset.mp hp).2
  have hc2 := claim2 (k := k) hx0.le hy0.le hPr_disk
  have hmeasI : Measurable (fun a : Plane ↦ (countZone Pr a k x y : ℝ≥0∞)) := by
    have hfun : (fun a : Plane ↦ (countZone Pr a k x y : ℝ≥0∞)) =
        fun a ↦ ∑ p ∈ Pr, ((p + pt w h) +ᵥ (-zoneSet k x y)).indicator (1 : Plane → ℝ≥0∞) a := by
      ext a
      simp only [countZone, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hiff : p ∈ zoneAt a k x y ↔ a ∈ (p + pt w h) +ᵥ (-zoneSet k x y) := by
        constructor
        · rintro ⟨s, hs, hEq⟩
          refine ⟨-s, Set.neg_mem_neg.mpr hs, ?_⟩
          have hEq' : (a - pt w h) + s = p := hEq
          change (p + pt w h) + (-s) = a; rw [← hEq']; abel
        · rintro ⟨t, ht, hEq⟩
          refine ⟨-t, by simpa using ht, ?_⟩
          have hEq' : (p + pt w h) + t = a := hEq
          change (a - pt w h) + (-t) = p; rw [← hEq']; abel
      by_cases hp : p ∈ zoneAt a k x y
      · simp [hp, Set.indicator_of_mem (hiff.mp hp)]
      · simp [hp, Set.indicator_of_notMem (fun ha ↦ hp (hiff.mpr ha))]
    rw [hfun]
    exact Finset.measurable_sum Pr fun p _ ↦
      measurable_const.indicator (((zoneSet_measurableSet k x y).neg).const_vadd (p + pt w h))
  have hmeasJ : Measurable (fun a : Plane ↦ (countOutside Pr a k x y : ℝ≥0∞)) := by
    have hfun : (fun a : Plane ↦ (countOutside Pr a k x y : ℝ≥0∞)) =
        fun a ↦ ∑ p ∈ Pr,
          ((p + pt w h) +ᵥ (-(axisRectSet w h \ zoneSet k x y))).indicator
            (1 : Plane → ℝ≥0∞) a := by
      ext a
      simp only [countOutside, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hiff : p ∈ rectAt a w h \ zoneAt a k x y ↔
          a ∈ (p + pt w h) +ᵥ (-(axisRectSet w h \ zoneSet k x y)) := by
        constructor
        · rintro ⟨⟨s, hsR, hEq⟩, hnotZ⟩
          refine ⟨-s, Set.neg_mem_neg.mpr ⟨hsR, fun hsZ ↦ hnotZ ⟨s, hsZ, hEq⟩⟩, ?_⟩
          have hEq' : (a - pt w h) + s = p := hEq
          change (p + pt w h) + (-s) = a; rw [← hEq']; abel
        · rintro ⟨t, ht, hEq⟩
          have ht' : -t ∈ axisRectSet w h \ zoneSet k x y := by simpa using ht
          have hEq' : (p + pt w h) + t = a := hEq
          have hback : (a - pt w h) + (-t) = p := by rw [← hEq']; abel
          refine ⟨⟨-t, ht'.1, hback⟩, ?_⟩
          rintro ⟨s, hsZ, hsEq⟩
          have hst : s = -t := add_left_cancel (hsEq.trans hback.symm)
          exact ht'.2 (hst ▸ hsZ)
      by_cases hp : p ∈ rectAt a ((k : ℝ) + x) ((k : ℝ) + y) \ zoneAt a k x y
      · simp only [hp, ↓reduceIte, Set.indicator_of_mem (hiff.mp hp), Pi.one_apply, Nat.cast_one]
      · simp only [hp, ↓reduceIte, Set.indicator_of_notMem (fun ha ↦ hp (hiff.mpr ha)),
          Nat.cast_zero]
    rw [hfun]
    exact Finset.measurable_sum Pr fun p _ ↦
      measurable_const.indicator
        ((((axisRectSet_measurableSet w h).diff (zoneSet_measurableSet k x y)).neg).const_vadd
          (p + pt w h))
  -- Step 1: Integrate Claim 1 over `W` and bound by the integral over `X`.
  have hint1 : ((k * (k + 1) : ℕ) : ℝ≥0∞) * volume (regionW r w h) ≤
      ((k + 1 : ℕ) : ℝ≥0∞) * ((Pr.card : ℝ≥0∞) * volume (zoneSet k x y)) +
        (k : ℝ≥0∞) * ((Pr.card : ℝ≥0∞) * volume (axisRectSet w h \ zoneSet k x y)) := by
    calc
      ((k * (k + 1) : ℕ) : ℝ≥0∞) * volume (regionW r w h)
        = ∫⁻ _ in regionW r w h, ((k * (k + 1) : ℕ) : ℝ≥0∞) ∂volume := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ a in regionW r w h,
            (((k + 1 : ℕ) : ℝ≥0∞) * (countZone Pr a k x y : ℝ≥0∞) +
              (k : ℝ≥0∞) * (countOutside Pr a k x y : ℝ≥0∞)) ∂volume := by
          refine setLIntegral_mono' hWmeas fun a ha ↦ ?_
          exact_mod_cast claim1 hk hx0 hx1 hy0 hy1 hP hfin ha
      _ = ((k + 1 : ℕ) : ℝ≥0∞) * (∫⁻ a in regionW r w h, (countZone Pr a k x y : ℝ≥0∞) ∂volume) +
            (k : ℝ≥0∞) * (∫⁻ a in regionW r w h, (countOutside Pr a k x y : ℝ≥0∞) ∂volume) := by
          rw [lintegral_add_left (hmeasI.const_mul _), lintegral_const_mul _ hmeasI,
            lintegral_const_mul _ hmeasJ]
      _ ≤ ((k + 1 : ℕ) : ℝ≥0∞) * (∫⁻ a in regionX r w h, (countZone Pr a k x y : ℝ≥0∞) ∂volume) +
            (k : ℝ≥0∞) * (∫⁻ a in regionX r w h, (countOutside Pr a k x y : ℝ≥0∞) ∂volume) := by
          exact add_le_add
            (mul_le_mul_right (lintegral_mono_set hWsubX) _)
            (mul_le_mul_right (lintegral_mono_set hWsubX) _)
      _ = ((k + 1 : ℕ) : ℝ≥0∞) * ((Pr.card : ℝ≥0∞) * volume (zoneSet k x y)) +
            (k : ℝ≥0∞) * ((Pr.card : ℝ≥0∞) * volume (axisRectSet w h \ zoneSet k x y)) := by
          rw [hc2.1, hc2.2]
  -- Step 2: Algebraic identity `(k + 1) Area(Z) + k Area(R \ Z) = k (k + 1) (k + x y)`.
  have hZsub : zoneSet k x y ⊆ axisRectSet w h :=
    zoneSet_subset_axisRectSet hx0.le hy0.le
  have hZfin : volume (zoneSet k x y) ≠ ⊤ := by
    rw [volume_zoneSet hx0.le hx1.le hy0.le]
    exact ENNReal.ofReal_ne_top
  have hdiff_vol : volume (axisRectSet w h \ zoneSet k x y) + volume (zoneSet k x y) =
      volume (axisRectSet w h) := by
    rw [measure_sdiff hZsub (zoneSet_measurableSet k x y).nullMeasurableSet hZfin,
      tsub_add_cancel_of_le (measure_mono hZsub)]
  have halg_vol : ((k + 1 : ℕ) : ℝ≥0∞) * volume (zoneSet k x y) +
      (k : ℝ≥0∞) * volume (axisRectSet w h \ zoneSet k x y) =
      ((k * (k + 1) : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((k : ℝ) + x * y) := by
    have hsplit : ((k + 1 : ℕ) : ℝ≥0∞) * volume (zoneSet k x y) +
        (k : ℝ≥0∞) * volume (axisRectSet w h \ zoneSet k x y) =
        (k : ℝ≥0∞) * volume (axisRectSet w h) + volume (zoneSet k x y) := by
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_right_comm, ← mul_add,
        add_comm (volume (zoneSet k x y)), hdiff_vol]
    rw [hsplit, volume_axisRectSet hw0, volume_zoneSet hx0.le hx1.le hy0.le,
      ← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_mul (Nat.cast_nonneg k),
      ← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg k) (mul_nonneg hw0 hh0))
        (mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by linarith)),
      ← ENNReal.ofReal_natCast (k * (k + 1)),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg (k * (k + 1)))]
    congr 1
    dsimp only [w, h]
    push_cast
    ring
  have hcomb : ((k * (k + 1) : ℕ) : ℝ≥0∞) * volume (regionW r w h) ≤
      ((k * (k + 1) : ℕ) : ℝ≥0∞) * (ENNReal.ofReal ((k : ℝ) + x * y) * (Pr.card : ℝ≥0∞)) := by
    calc
      ((k * (k + 1) : ℕ) : ℝ≥0∞) * volume (regionW r w h)
        ≤ ((k + 1 : ℕ) : ℝ≥0∞) * ((Pr.card : ℝ≥0∞) * volume (zoneSet k x y)) +
            (k : ℝ≥0∞) * ((Pr.card : ℝ≥0∞) * volume (axisRectSet w h \ zoneSet k x y)) := hint1
      _ = (Pr.card : ℝ≥0∞) *
            (((k + 1 : ℕ) : ℝ≥0∞) * volume (zoneSet k x y) +
              (k : ℝ≥0∞) * volume (axisRectSet w h \ zoneSet k x y)) := by ring
      _ = (Pr.card : ℝ≥0∞) * (((k * (k + 1) : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((k : ℝ) + x * y)) := by
          rw [halg_vol]
      _ = ((k * (k + 1) : ℕ) : ℝ≥0∞) * (ENNReal.ofReal ((k : ℝ) + x * y) * (Pr.card : ℝ≥0∞)) := by
          ring
  have hkk1_ne0 : ((k * (k + 1) : ℕ) : ℝ≥0∞) ≠ 0 := by
    have : 0 < k * (k + 1) := Nat.mul_pos hk (Nat.succ_pos k)
    exact_mod_cast this.ne'
  have hkk1_top : ((k * (k + 1) : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hcancel : volume (regionW r w h) ≤ ENNReal.ofReal ((k : ℝ) + x * y) * (Pr.card : ℝ≥0∞) :=
    (ENNReal.mul_le_mul_iff_right hkk1_ne0 hkk1_top).mp hcomb
  have hkxy_pos : 0 < (k : ℝ) + x * y := by
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  rw [ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hkxy_pos).ne')
    (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact hcancel

/-- Upper bound `A_T(k + x, k + y) ≤ k + x * y` (`main.tex:417-529`). -/
public theorem pairPiercingArea_le_add_mul {k : ℕ} (hk : 1 ≤ k) {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 1) (hy0 : 0 ≤ y) (hy1 : y < 1) :
    pairPiercingArea ((k : ℝ) + x) ((k : ℝ) + y) ≤ ENNReal.ofReal ((k : ℝ) + x * y) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  by_cases hxy0 : x = 0 ∨ y = 0
  · rcases hxy0 with rfl | rfl
    · have hmin : min ((k : ℝ) + 0) ((k : ℝ) + y) = (k : ℝ) + 0 * y := by
        rw [add_zero, zero_mul, add_zero, min_eq_left (by linarith)]
      rw [← hmin]
      exact pairPiercingArea_le_min (by linarith) (by linarith)
    · have hmin : min ((k : ℝ) + x) ((k : ℝ) + 0) = (k : ℝ) + x * 0 := by
        rw [add_zero, mul_zero, add_zero, min_eq_right (by linarith)]
      rw [← hmin]
      exact pairPiercingArea_le_min (by linarith) (by linarith)
  · push Not at hxy0
    have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hxy0.1)
    have hypos : 0 < y := lt_of_le_of_ne hy0 (Ne.symm hxy0.2)
    have hkxy_pos : 0 < (k : ℝ) + x * y := by nlinarith
    have hden_ge : ENNReal.ofReal ((k : ℝ) + x * y)⁻¹ ≤
        pairPiercingDensity ((k : ℝ) + x) ((k : ℝ) + y) := by
      rw [pairPiercingDensity_eq, piercingDensity_eq_iInf]
      refine le_iInf₂ fun P hP ↦ ?_
      by_cases hinf : ∃ r₀ : ℝ, (P ∩ disk r₀).Infinite
      · obtain ⟨r₀, hr₀⟩ := hinf
        have htop : lowerDensity P = ⊤ := by
          refine lowerDensity_eq_of_tendsto ?_
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop (max r₀ 1)] with r hr
          have hinf_r : (P ∩ disk r).Infinite :=
            hr₀.mono (Set.inter_subset_inter_right P (disk_mono (le_trans (le_max_left _ _) hr)))
          rw [density_eq_encard_div, hinf_r.encard_eq, ENat.toENNReal_top,
            ENNReal.top_div_of_ne_top (volume_disk_ne_top r)]
        rw [htop]
        exact le_top
      · push Not at hinf
        let d : ℝ := ((k : ℝ) + x) + ((k : ℝ) + y)
        have hd_pos : 0 < d := by dsimp only [d]; linarith
        have hbound : ∀ r : ℝ, d + 1 ≤ r →
            ENNReal.ofReal ((r - d) ^ 2 / r ^ 2) * ENNReal.ofReal ((k : ℝ) + x * y)⁻¹ ≤
              density P (disk r) := by
          intro r hr
          have hr0 : 0 < r := by linarith
          have hrd : 0 < r - d := by linarith
          have hc3 := claim3 hk hxpos hx1 hypos hy1 hP (hinf r)
          have hW_ge : volume (disk (r - d)) ≤
              volume (regionW r ((k : ℝ) + x) ((k : ℝ) + y)) :=
            measure_mono (disk_sub_subset_regionW (by linarith) (by linarith))
          have hcard : ((hinf r).toFinset.card : ℝ≥0∞) = (P ∩ disk r).encard.toENNReal := by
            rw [(hinf r).encard_eq_coe_toFinset_card, ENat.toENNReal_coe]
          rw [hcard] at hc3
          have hratio : volume (disk (r - d)) / volume (disk r) =
              ENNReal.ofReal ((r - d) ^ 2 / r ^ 2) := by
            rw [volume_disk_of_nonneg hrd.le, volume_disk_of_nonneg hr0.le,
              ← ENNReal.ofReal_div_of_pos (mul_pos Real.pi_pos (sq_pos_of_pos hr0))]
            congr 1
            have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
            field_simp [hpi]
          have hinv_eq : (ENNReal.ofReal ((k : ℝ) + x * y))⁻¹ =
              ENNReal.ofReal ((k : ℝ) + x * y)⁻¹ :=
            (ENNReal.ofReal_inv_of_pos hkxy_pos).symm
          calc
            ENNReal.ofReal ((r - d) ^ 2 / r ^ 2) * ENNReal.ofReal ((k : ℝ) + x * y)⁻¹
              = (volume (disk (r - d)) / volume (disk r)) *
                  (ENNReal.ofReal ((k : ℝ) + x * y))⁻¹ := by rw [hratio, hinv_eq]
            _ = (volume (disk (r - d)) / ENNReal.ofReal ((k : ℝ) + x * y)) / volume (disk r) := by
                rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
            _ ≤ (volume (regionW r ((k : ℝ) + x) ((k : ℝ) + y)) /
                  ENNReal.ofReal ((k : ℝ) + x * y)) / volume (disk r) :=
                ENNReal.div_le_div_right (ENNReal.div_le_div_right hW_ge _) _
            _ ≤ (P ∩ disk r).encard.toENNReal / volume (disk r) :=
                ENNReal.div_le_div_right hc3 _
            _ = density P (disk r) := (density_eq_encard_div P (disk r)).symm
        have hlim : Tendsto (fun r : ℝ ↦
            ENNReal.ofReal ((r - d) ^ 2 / r ^ 2) * ENNReal.ofReal ((k : ℝ) + x * y)⁻¹)
            atTop (𝓝 (1 * ENNReal.ofReal ((k : ℝ) + x * y)⁻¹)) := by
          have h1 : Tendsto (fun r : ℝ ↦ (r - d) ^ 2 / r ^ 2) atTop (𝓝 1) := by
            have h1a : Tendsto (fun r : ℝ ↦ 1 - d / r) atTop (𝓝 (1 - 0)) :=
              tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
            rw [sub_zero] at h1a
            have h1b : Tendsto (fun r : ℝ ↦ (1 - d / r) ^ 2) atTop (𝓝 (1 ^ 2)) := h1a.pow 2
            rw [one_pow] at h1b
            refine h1b.congr' ?_
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
            have hrne : r ≠ 0 := hr.ne'
            field_simp [hrne]
          have h1E : Tendsto (fun r : ℝ ↦ ENNReal.ofReal ((r - d) ^ 2 / r ^ 2)) atTop (𝓝 1) := by
            simpa [Function.comp_def] using
              ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1
          exact ENNReal.Tendsto.mul h1E (Or.inl one_ne_zero) tendsto_const_nhds
            (Or.inr ENNReal.one_ne_top)
        rw [one_mul] at hlim
        calc
          ENNReal.ofReal ((k : ℝ) + x * y)⁻¹
            = Filter.liminf (fun r : ℝ ↦
                ENNReal.ofReal ((r - d) ^ 2 / r ^ 2) * ENNReal.ofReal ((k : ℝ) + x * y)⁻¹) atTop :=
              hlim.liminf_eq.symm
          _ ≤ Filter.liminf (fun r : ℝ ↦ density P (disk r)) atTop :=
              Filter.liminf_le_liminf (eventually_atTop.mpr ⟨d + 1, hbound⟩)
          _ = lowerDensity P := (lowerDensity_eq_liminf P).symm
    calc
      pairPiercingArea ((k : ℝ) + x) ((k : ℝ) + y)
        = (pairPiercingDensity ((k : ℝ) + x) ((k : ℝ) + y))⁻¹ := pairPiercingArea_eq _ _
      _ ≤ (ENNReal.ofReal ((k : ℝ) + x * y)⁻¹)⁻¹ := ENNReal.inv_le_inv.mpr hden_ge
      _ = ENNReal.ofReal ((k : ℝ) + x * y) := by
          rw [← ENNReal.ofReal_inv_of_pos (inv_pos.mpr hkxy_pos), inv_inv]

/-! ### Theorem 1 (`thm:two`, `main.tex:317-328`) -/

/-- Theorem 1(i) (`thm:two`, `main.tex:319`): when `⌊w⌋ ≠ ⌊h⌋` with `w, h ≥ 1`,
`A_T(w, h) = A_L(w, h) = min(w, h)`. -/
public theorem theorem_two_part_i {w h : ℝ} (hw : 1 ≤ w) (hh : 1 ≤ h) (hne : ⌊w⌋ ≠ ⌊h⌋) :
    pairPiercingArea w h = ENNReal.ofReal (min w h) ∧
      pairLatticePiercingArea w h = ENNReal.ofReal (min w h) := by
  have hcase : ∀ a b : ℝ, 1 ≤ a → 1 ≤ b → ⌊b⌋ < ⌊a⌋ →
      pairPiercingArea a b = ENNReal.ofReal (min a b) ∧
        pairLatticePiercingArea a b = ENNReal.ofReal (min a b) := by
    intro a b ha hb hlt
    have hab : (⌊b⌋ : ℝ) + 1 ≤ a := by
      have h1 : ⌊b⌋ + 1 ≤ ⌊a⌋ := Int.add_one_le_iff.mpr hlt
      have h1R : (⌊b⌋ : ℝ) + 1 ≤ ⌊a⌋ := by exact_mod_cast h1
      exact le_trans h1R (Int.floor_le a)
    have hba : b ≤ a := le_trans (Int.lt_floor_add_one b).le hab
    have hlo : ENNReal.ofReal b ≤ pairLatticePiercingArea a b := by
      have hden : pairLatticePiercingDensity a b ≤ ENNReal.ofReal b⁻¹ := by
        rw [pairLatticePiercingDensity_eq]
        calc
          latticePiercingDensity {axisRectSet a 1, axisRectSet 1 b}
            ≤ lowerDensity (lattice1 b hb).toSet :=
              latticePiercingDensity_le_lowerDensity (lattice1 b hb).isLattice
                (lattice1_isPiercing hb hab)
          _ = ENNReal.ofReal b⁻¹ := by rw [lowerDensity_latticeBasis, lattice1_area]
      calc
        ENNReal.ofReal b = (ENNReal.ofReal b⁻¹)⁻¹ := by
          rw [← ENNReal.ofReal_inv_of_pos (inv_pos.mpr (by linarith)), inv_inv]
        _ ≤ (pairLatticePiercingDensity a b)⁻¹ := ENNReal.inv_le_inv.mpr hden
        _ = pairLatticePiercingArea a b := (pairLatticePiercingArea_eq a b).symm
    have hhi : pairPiercingArea a b ≤ ENNReal.ofReal b := by
      have hmin := pairPiercingArea_le_min (w := a) (h := b) (by linarith) (by linarith)
      rwa [min_eq_right hba] at hmin
    have hmid := pairLatticePiercingArea_le_pairPiercingArea a b
    rw [min_eq_right hba]
    exact ⟨le_antisymm hhi (le_trans hlo hmid), le_antisymm (le_trans hmid hhi) hlo⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h := hcase h w hh hw hlt
    rwa [pairPiercingArea_comm, pairLatticePiercingArea_comm, min_comm] at h
  · exact hcase w h hw hh hgt

/-- Theorem 1(ii) (`thm:two`, `main.tex:320-322`): when `⌊w⌋ = ⌊h⌋ = k ≥ 1`, writing
`w = k + x`, `h = k + y` with `x, y ∈ [0, 1)`,
`max(k, k + xy - ((k - 1)/k)(1 - x)(1 - y)) ≤ A_L(w, h) ≤ A_T(w, h) ≤ k + xy`. -/
public theorem theorem_two_part_ii {k : ℕ} (hk : 1 ≤ k) {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 1) (hy0 : 0 ≤ y) (hy1 : y < 1) :
    ENNReal.ofReal
        (max (k : ℝ) ((k : ℝ) + x * y - ((k : ℝ) - 1) / k * (1 - x) * (1 - y))) ≤
        pairLatticePiercingArea ((k : ℝ) + x) ((k : ℝ) + y) ∧
      pairLatticePiercingArea ((k : ℝ) + x) ((k : ℝ) + y) ≤
        pairPiercingArea ((k : ℝ) + x) ((k : ℝ) + y) ∧
      pairPiercingArea ((k : ℝ) + x) ((k : ℝ) + y) ≤ ENNReal.ofReal ((k : ℝ) + x * y) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hw1 : 1 ≤ (k : ℝ) + x := by linarith
  have hh1 : 1 ≤ (k : ℝ) + y := by linarith
  have hL2 : ENNReal.ofReal (k : ℝ) ≤ pairLatticePiercingArea ((k : ℝ) + x) ((k : ℝ) + y) := by
    have hden : pairLatticePiercingDensity ((k : ℝ) + x) ((k : ℝ) + y) ≤
        ENNReal.ofReal (k : ℝ)⁻¹ := by
      rw [pairLatticePiercingDensity_eq]
      calc
        latticePiercingDensity {axisRectSet ((k : ℝ) + x) 1, axisRectSet 1 ((k : ℝ) + y)}
          ≤ lowerDensity (lattice2 k hk).toSet :=
            latticePiercingDensity_le_lowerDensity (lattice2 k hk).isLattice
              (lattice2_isPiercing hk (by linarith) (by linarith))
        _ = ENNReal.ofReal (k : ℝ)⁻¹ := by rw [lowerDensity_latticeBasis, lattice2_area]
    calc
      ENNReal.ofReal (k : ℝ) = (ENNReal.ofReal (k : ℝ)⁻¹)⁻¹ := by
        rw [← ENNReal.ofReal_inv_of_pos (inv_pos.mpr (by linarith)), inv_inv]
      _ ≤ (pairLatticePiercingDensity ((k : ℝ) + x) ((k : ℝ) + y))⁻¹ := ENNReal.inv_le_inv.mpr hden
      _ = pairLatticePiercingArea ((k : ℝ) + x) ((k : ℝ) + y) :=
          (pairLatticePiercingArea_eq _ _).symm
  have hL3 : ENNReal.ofReal ((k : ℝ) + x * y - ((k : ℝ) - 1) / k * (1 - x) * (1 - y)) ≤
      pairLatticePiercingArea ((k : ℝ) + x) ((k : ℝ) + y) := by
    let b3 := lattice3 k hk ((k : ℝ) + x) ((k : ℝ) + y) hw1 hh1
    have hb3_area : b3.area = (k : ℝ) + x * y - ((k : ℝ) - 1) / k * (1 - x) * (1 - y) := by
      dsimp only [b3]
      rw [lattice3_area, lattice3_area_eq hk x y]
    have hb3_pos : 0 < b3.area := b3.area_pos
    have hden : pairLatticePiercingDensity ((k : ℝ) + x) ((k : ℝ) + y) ≤
        ENNReal.ofReal b3.area⁻¹ := by
      rw [pairLatticePiercingDensity_eq]
      calc
        latticePiercingDensity {axisRectSet ((k : ℝ) + x) 1, axisRectSet 1 ((k : ℝ) + y)}
          ≤ lowerDensity b3.toSet :=
            latticePiercingDensity_le_lowerDensity b3.isLattice
              (lattice3_isPiercing hk (by linarith) (by linarith) (by linarith) (by linarith))
        _ = ENNReal.ofReal b3.area⁻¹ := lowerDensity_latticeBasis b3
    rw [← hb3_area]
    calc
      ENNReal.ofReal b3.area = (ENNReal.ofReal b3.area⁻¹)⁻¹ := by
        rw [← ENNReal.ofReal_inv_of_pos (inv_pos.mpr hb3_pos), inv_inv]
      _ ≤ (pairLatticePiercingDensity ((k : ℝ) + x) ((k : ℝ) + y))⁻¹ := ENNReal.inv_le_inv.mpr hden
      _ = pairLatticePiercingArea ((k : ℝ) + x) ((k : ℝ) + y) :=
          (pairLatticePiercingArea_eq _ _).symm
  have hmax : ENNReal.ofReal
      (max (k : ℝ) ((k : ℝ) + x * y - ((k : ℝ) - 1) / k * (1 - x) * (1 - y))) ≤
      pairLatticePiercingArea ((k : ℝ) + x) ((k : ℝ) + y) := by
    rw [ENNReal.ofReal_max]
    exact max_le hL2 hL3
  exact ⟨hmax, pairLatticePiercingArea_le_pairPiercingArea _ _,
    pairPiercingArea_le_add_mul hk hx0 hx1 hy0 hy1⟩

/-- Theorem 1 (`thm:two`, `main.tex:317-324`): combined statement of parts (i) and (ii). -/
public theorem theorem_two {w h : ℝ} (hw : 1 ≤ w) (hh : 1 ≤ h) :
    (⌊w⌋ ≠ ⌊h⌋ →
      pairPiercingArea w h = ENNReal.ofReal (min w h) ∧
        pairLatticePiercingArea w h = ENNReal.ofReal (min w h)) ∧
    (∀ (k : ℕ), 1 ≤ k → ⌊w⌋ = (k : ℤ) → ⌊h⌋ = (k : ℤ) →
      let x := w - (k : ℝ)
      let y := h - (k : ℝ)
      ENNReal.ofReal
          (max (k : ℝ) ((k : ℝ) + x * y - ((k : ℝ) - 1) / k * (1 - x) * (1 - y))) ≤
          pairLatticePiercingArea w h ∧
        pairLatticePiercingArea w h ≤ pairPiercingArea w h ∧
        pairPiercingArea w h ≤ ENNReal.ofReal ((k : ℝ) + x * y)) := by
  refine ⟨theorem_two_part_i hw hh, fun k hk hkw hkh ↦ ?_⟩
  have hx0 : 0 ≤ w - (k : ℝ) := by
    have : (k : ℝ) ≤ w := by rw [← Int.cast_natCast, ← hkw]; exact Int.floor_le w
    linarith
  have hx1 : w - (k : ℝ) < 1 := by
    have : w < (k : ℝ) + 1 := by
      have := Int.lt_floor_add_one w; rw [hkw] at this; exact_mod_cast this
    linarith
  have hy0 : 0 ≤ h - (k : ℝ) := by
    have : (k : ℝ) ≤ h := by rw [← Int.cast_natCast, ← hkh]; exact Int.floor_le h
    linarith
  have hy1 : h - (k : ℝ) < 1 := by
    have : h < (k : ℝ) + 1 := by
      have := Int.lt_floor_add_one h; rw [hkh] at this; exact_mod_cast this
    linarith
  have hw_eq : (k : ℝ) + (w - (k : ℝ)) = w := by ring
  have hh_eq : (k : ℝ) + (h - (k : ℝ)) = h := by ring
  simpa only [hw_eq, hh_eq] using theorem_two_part_ii hk hx0 hx1 hy0 hy1

/-- Equality case `k = 1` of Theorem 1(ii) (`main.tex:327`):
`A_L(1 + x, 1 + y) = A_T(1 + x, 1 + y) = 1 + x y`. -/
public theorem theorem_two_eq_of_k_eq_one {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 1) (hy0 : 0 ≤ y) (hy1 : y < 1) :
    pairLatticePiercingArea (1 + x) (1 + y) = ENNReal.ofReal (1 + x * y) ∧
      pairPiercingArea (1 + x) (1 + y) = ENNReal.ofReal (1 + x * y) := by
  have h := theorem_two_part_ii (k := 1) le_rfl hx0 hx1 hy0 hy1
  simp only [Nat.cast_one, sub_self, zero_div, zero_mul, sub_zero] at h
  have hmax : max (1 : ℝ) (1 + x * y) = 1 + x * y := max_eq_right (by nlinarith)
  rw [hmax] at h
  exact ⟨le_antisymm (le_trans h.2.1 h.2.2) h.1, le_antisymm h.2.2 (le_trans h.1 h.2.1)⟩

/-- Equality case `min(x, y) = 0` of Theorem 1(ii) (`main.tex:327-328`):
`A_L(k + x, k + y) = A_T(k + x, k + y) = k`. -/
public theorem theorem_two_eq_of_min_eq_zero {k : ℕ} (hk : 1 ≤ k) {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 1) (hy0 : 0 ≤ y) (hy1 : y < 1) (hmin : min x y = 0) :
    pairLatticePiercingArea ((k : ℝ) + x) ((k : ℝ) + y) = ENNReal.ofReal (k : ℝ) ∧
      pairPiercingArea ((k : ℝ) + x) ((k : ℝ) + y) = ENNReal.ofReal (k : ℝ) := by
  have h := theorem_two_part_ii hk hx0 hx1 hy0 hy1
  have hxy : x * y = 0 := by
    rcases le_total x y with hle | hle
    · rw [min_eq_left hle] at hmin; rw [hmin, zero_mul]
    · rw [min_eq_right hle] at hmin; rw [hmin, mul_zero]
  have hle_k : ENNReal.ofReal (k : ℝ) ≤
      pairLatticePiercingArea ((k : ℝ) + x) ((k : ℝ) + y) :=
    le_trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)) h.1
  rw [hxy, add_zero] at h
  exact ⟨le_antisymm (le_trans h.2.1 h.2.2) hle_k, le_antisymm h.2.2 (le_trans hle_k h.2.1)⟩

/-- Concrete non-vacuity witness — the `2 × 3` battleship puzzle from Section 1 (`main.tex:157`):
`π_T({R_{2 × 3}, R_{3 × 2}}) = 1 / 5`. -/
public theorem battleship_two_by_three_density :
    piercingDensity {axisRectSet 2 3, axisRectSet 3 2} = ENNReal.ofReal (1 / 5) := by
  have hcomm : ({axisRectSet 2 3, axisRectSet 3 2} : Set (Set Plane)) =
      {axisRectSet 3 2, axisRectSet 2 3} := Set.pair_comm _ _
  rw [hcomm, piercingDensity_scale_pair (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  have harea := (theorem_two_eq_of_k_eq_one (x := 1 / 2) (y := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  have h32 : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
  rw [h32] at harea
  have hden : pairPiercingDensity (3 / 2) (3 / 2) = ENNReal.ofReal (4 / 5) := by
    have hinv := congrArg Inv.inv harea
    rw [pairPiercingArea_eq, inv_inv] at hinv
    rw [hinv, ← ENNReal.ofReal_inv_of_pos (by norm_num)]
    congr 1
    norm_num
  rw [hden, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  norm_num

end Papers.arxiv_2106_07459
