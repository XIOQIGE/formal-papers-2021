module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Machiel van Frankenhuijsen, Clayton Moore
   Williams, "The Fractal Dimension of Product Sets", arXiv:2102.13050 (v2),
   https://arxiv.org/abs/2102.13050. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_13050.NonstandardMinkowski

/-!
# Geometric Invariance Properties of Nonstandard Minkowski Dimension

Formalizes supplementary results retained from `arXiv:2102.13050v1` Section 5 (whose Conclusion
was removed from compiled `arXiv:2102.13050v2` `main.tex`): monotonicity under inclusion,
finite-union stability, Lipschitz monotonicity, bi-Lipschitz invariance, and rigid-motion /
isometry invariance of `nonstdMinkowskiDim`.

## Main declarations

* `nonstdMinkowskiDim_mono`, `nonstdMinkowskiDim_union_eq_max`,
  `nonstdMinkowskiDim_le_of_lipschitzOnWith`,
  `nonstdMinkowskiDim_image_of_biLipschitzOnWith`, `nonstdMinkowskiDim_image_of_isometry`

## Source correspondence

* Supplementary (`arXiv:2102.13050v1` Section 5, removed from compiled `v2` `main.tex`):
  `nonstdMinkowskiDim_mono`, `nonstdMinkowskiDim_union_eq_max`,
  `nonstdMinkowskiDim_le_of_lipschitzOnWith`,
  `nonstdMinkowskiDim_image_of_biLipschitzOnWith`, `nonstdMinkowskiDim_image_of_isometry`
-/

@[expose] public section

namespace Papers.arxiv_2102_13050

open Bornology Filter Set
open scoped NNReal Topology

section Helpers

private lemma log_natCast_nonneg_aux (n : ℕ) : 0 ≤ Real.log (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact Real.log_nonneg (by exact_mod_cast hn)

private lemma log_natCast_mono_aux {m n : ℕ} (h : m ≤ n) :
    Real.log (m : ℝ) ≤ Real.log (n : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using log_natCast_nonneg_aux n
  · exact Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast h)

private lemma log_one_div_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    0 < Real.log (1 / r) := by
  rw [one_div, Real.log_inv]
  exact neg_pos.mpr (Real.log_neg hr0 hr1)

private lemma tendsto_const_div_log_one_div (C : ℝ) :
    Filter.Tendsto (fun r : ℝ ↦ C / Real.log (1 / r)) (𝓝[>] 0) (𝓝 0) := by
  have hneg : Filter.Tendsto (fun r : ℝ ↦ -Real.log r) (𝓝[>] 0) Filter.atTop :=
    Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  simpa only [one_div, Real.log_inv] using tendsto_const_nhds.div_atTop hneg


private lemma eventually_mem_Ioo_half {Q : Ultrafilter ℕ} (hQ : Q.IsFree) {ε : ℕ → ℝ}
    (hε_pos : ∀ n, 0 < ε n) (hε_zero : Filter.Tendsto ε Filter.atTop (𝓝 0)) :
    ∀ᶠ n in (Q : Filter ℕ), ε n ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
  have hlt : ∀ᶠ n in (Q : Filter ℕ), ε n < 1 / 2 :=
    (hε_zero.mono_left hQ.le_atTop).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [hlt] with n hn
  exact ⟨hε_pos n, hn⟩

private lemma eventually_bounded_dyadicLogRatio {Q : Ultrafilter ℕ} (hQ : Q.IsFree) {ε : ℕ → ℝ}
    (hε_pos : ∀ n, 0 < ε n) (hε_zero : Filter.Tendsto ε Filter.atTop (𝓝 0))
    {k : ℕ} {A : Set (EuclideanSpace ℝ (Fin k))} (hA : Bornology.IsBounded A) :
    ∃ M : ℝ, ∀ᶠ n in (Q : Filter ℕ), |dyadicLogRatio A (ε n)| ≤ M := by
  obtain ⟨M, hM⟩ := exists_bound_dyadicLogRatio hA
  refine ⟨M, ?_⟩
  filter_upwards [eventually_mem_Ioo_half hQ hε_pos hε_zero] with n hn
  rw [abs_of_nonneg (hM (ε n) hn).1]
  exact (hM (ε n) hn).2

end Helpers

/-! ### Monotonicity, Finite-Union Stability, and Bi-Lipschitz / Rigid-Motion Invariance -/

section GeometricProperties

/-- Monotonicity of `nonstdMinkowskiDim` under subset inclusion `A ⊆ B` for bounded `B`
along a free ultrafilter `Q` and positive `ε → 0`. -/
theorem nonstdMinkowskiDim_mono {Q : Ultrafilter ℕ} (hQ : Q.IsFree)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_zero : Filter.Tendsto ε Filter.atTop (𝓝 0))
    {k : ℕ} {A B : Set (EuclideanSpace ℝ (Fin k))} (hB : Bornology.IsBounded B) (hAB : A ⊆ B) :
    nonstdMinkowskiDim Q ε A ≤ nonstdMinkowskiDim Q ε B := by
  have hA : Bornology.IsBounded A := hB.subset hAB
  rw [nonstdMinkowskiDim_def, nonstdMinkowskiDim_def, nonstdFunLimit_def,
    nonstdFunLimit_def]
  refine limUnder_le_of_eventually_bounded
    (eventually_bounded_dyadicLogRatio hQ hε_pos hε_zero hA)
    (eventually_bounded_dyadicLogRatio hQ hε_pos hε_zero hB) ?_
  filter_upwards [eventually_mem_Ioo_half hQ hε_pos hε_zero] with n hn
  have hlog_pos : 0 < Real.log (1 / ε n) :=
    log_one_div_pos hn.1 (hn.2.trans (by norm_num))
  rw [dyadicLogRatio_def, dyadicLogRatio_def]
  exact div_le_div_of_nonneg_right (log_natCast_mono_aux (dyadicCoverNumber_mono hB hAB (ε n)))
    hlog_pos.le

/-- Finite-union stability of `nonstdMinkowskiDim` for bounded subsets `A, B ⊆ ℝᵏ` along a
free ultrafilter `Q` and positive `ε → 0`. -/
theorem nonstdMinkowskiDim_union_eq_max {Q : Ultrafilter ℕ} (hQ : Q.IsFree)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_zero : Filter.Tendsto ε Filter.atTop (𝓝 0))
    {k : ℕ} {A B : Set (EuclideanSpace ℝ (Fin k))}
    (hA : Bornology.IsBounded A) (hB : Bornology.IsBounded B) :
    nonstdMinkowskiDim Q ε (A ∪ B) =
      max (nonstdMinkowskiDim Q ε A) (nonstdMinkowskiDim Q ε B) := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · rw [Set.empty_union, nonstdMinkowskiDim_empty]
    exact (max_eq_right (nonstdMinkowskiDim_nonneg hQ hε_pos hε_zero hB)).symm
  rcases B.eq_empty_or_nonempty with rfl | hBne
  · rw [Set.union_empty, nonstdMinkowskiDim_empty]
    exact (max_eq_left (nonstdMinkowskiDim_nonneg hQ hε_pos hε_zero hA)).symm
  have hAB : Bornology.IsBounded (A ∪ B) := hA.union hB
  refine le_antisymm ?_ (max_le
    (nonstdMinkowskiDim_mono hQ hε_pos hε_zero hAB subset_union_left)
    (nonstdMinkowskiDim_mono hQ hε_pos hε_zero hAB subset_union_right))
  have hbA := eventually_bounded_dyadicLogRatio hQ hε_pos hε_zero hA
  have hbB := eventually_bounded_dyadicLogRatio hQ hε_pos hε_zero hB
  have hbAB := eventually_bounded_dyadicLogRatio hQ hε_pos hε_zero hAB
  have hbMax : ∃ M : ℝ, ∀ᶠ n in (Q : Filter ℕ),
      |max (dyadicLogRatio A (ε n)) (dyadicLogRatio B (ε n))| ≤ M := by
    obtain ⟨M₁, hM₁⟩ := hbA
    obtain ⟨M₂, hM₂⟩ := hbB
    refine ⟨max M₁ M₂, ?_⟩
    filter_upwards [hM₁, hM₂] with n hn₁ hn₂
    exact abs_max_le_max_abs_abs.trans (max_le_max hn₁ hn₂)
  let err : ℝ → ℝ := fun r ↦ Real.log 2 / Real.log (1 / r)
  have herr_lim : (Q : Filter ℕ).limUnder (fun n ↦ err (ε n)) = 0 := by
    rw [← nonstdFunLimit_def]
    exact nonstdFunLimit_eq_of_tendsto_nhdsGT hQ hε_pos hε_zero
      (tendsto_const_div_log_one_div (Real.log 2))
  have herr_bdd : ∃ M : ℝ, ∀ᶠ n in (Q : Filter ℕ), |err (ε n)| ≤ M := by
    refine ⟨1, ?_⟩
    filter_upwards [eventually_mem_Ioo_half hQ hε_pos hε_zero] with n hn
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog_le : Real.log 2 ≤ Real.log (1 / ε n) :=
      Real.log_le_log two_pos ((le_one_div two_pos hn.1).mpr hn.2.le)
    have hnonneg : 0 ≤ err (ε n) :=
      div_nonneg hlog2_pos.le (hlog2_pos.trans_le hlog_le).le
    rw [abs_of_nonneg hnonneg]
    exact div_le_one_of_le₀ hlog_le (hlog2_pos.trans_le hlog_le).le
  have hbRhs : ∃ M : ℝ, ∀ᶠ n in (Q : Filter ℕ),
      |err (ε n) + max (dyadicLogRatio A (ε n)) (dyadicLogRatio B (ε n))| ≤ M := by
    obtain ⟨M₁, hM₁⟩ := herr_bdd
    obtain ⟨M₂, hM₂⟩ := hbMax
    refine ⟨M₁ + M₂, ?_⟩
    filter_upwards [hM₁, hM₂] with n hn₁ hn₂
    exact (abs_add_le _ _).trans (add_le_add hn₁ hn₂)
  have hle_ev : ∀ᶠ n in (Q : Filter ℕ), dyadicLogRatio (A ∪ B) (ε n) ≤
      err (ε n) + max (dyadicLogRatio A (ε n)) (dyadicLogRatio B (ε n)) := by
    filter_upwards [eventually_mem_Ioo_half hQ hε_pos hε_zero] with n hn
    have hlog_pos : 0 < Real.log (1 / ε n) :=
      log_one_div_pos hn.1 (hn.2.trans (by norm_num))
    have hposA : 0 < dyadicCoverNumber A (ε n) :=
      dyadicCoverNumber_pos_of_nonempty hA hAne (ε n)
    have hposAB : 0 < dyadicCoverNumber (A ∪ B) (ε n) :=
      dyadicCoverNumber_pos_of_nonempty hAB (hAne.mono subset_union_left) (ε n)
    have hmax_pos : 0 < max (dyadicCoverNumber A (ε n)) (dyadicCoverNumber B (ε n)) :=
      hposA.trans_le (le_max_left _ _)
    have hunion_le : dyadicCoverNumber (A ∪ B) (ε n) ≤
        2 * max (dyadicCoverNumber A (ε n)) (dyadicCoverNumber B (ε n)) := by
      have h1 := dyadicCoverNumber_union_le hA hB (ε n)
      have hA_le := le_max_left (dyadicCoverNumber A (ε n)) (dyadicCoverNumber B (ε n))
      have hB_le := le_max_right (dyadicCoverNumber A (ε n)) (dyadicCoverNumber B (ε n))
      omega
    have hlog_le : Real.log (dyadicCoverNumber (A ∪ B) (ε n) : ℝ) ≤
        Real.log 2 + Real.log ((max (dyadicCoverNumber A (ε n))
          (dyadicCoverNumber B (ε n)) : ℕ) : ℝ) := by
      calc Real.log (dyadicCoverNumber (A ∪ B) (ε n) : ℝ)
        _ ≤ Real.log (2 * ((max (dyadicCoverNumber A (ε n))
            (dyadicCoverNumber B (ε n)) : ℕ) : ℝ)) :=
          Real.log_le_log (by exact_mod_cast hposAB) (by exact_mod_cast hunion_le)
        _ = Real.log 2 + Real.log ((max (dyadicCoverNumber A (ε n))
            (dyadicCoverNumber B (ε n)) : ℕ) : ℝ) :=
          Real.log_mul two_ne_zero (by exact_mod_cast hmax_pos.ne')
    have hmax_log : Real.log ((max (dyadicCoverNumber A (ε n))
          (dyadicCoverNumber B (ε n)) : ℕ) : ℝ) / Real.log (1 / ε n) =
        max (dyadicLogRatio A (ε n)) (dyadicLogRatio B (ε n)) := by
      rcases le_total (dyadicCoverNumber A (ε n)) (dyadicCoverNumber B (ε n)) with hle | hle
      · rw [max_eq_right hle, max_eq_right]
        · rfl
        · rw [dyadicLogRatio_def, dyadicLogRatio_def]
          exact div_le_div_of_nonneg_right (log_natCast_mono_aux hle) hlog_pos.le
      · rw [max_eq_left hle, max_eq_left]
        · rfl
        · rw [dyadicLogRatio_def, dyadicLogRatio_def]
          exact div_le_div_of_nonneg_right (log_natCast_mono_aux hle) hlog_pos.le
    calc dyadicLogRatio (A ∪ B) (ε n)
      _ ≤ (Real.log 2 + Real.log ((max (dyadicCoverNumber A (ε n))
          (dyadicCoverNumber B (ε n)) : ℕ) : ℝ)) / Real.log (1 / ε n) := by
        rw [dyadicLogRatio_def]
        exact div_le_div_of_nonneg_right hlog_le hlog_pos.le
      _ = err (ε n) + max (dyadicLogRatio A (ε n)) (dyadicLogRatio B (ε n)) := by
        rw [add_div, hmax_log]
  rw [nonstdMinkowskiDim_def, nonstdMinkowskiDim_def, nonstdMinkowskiDim_def,
    nonstdFunLimit_def, nonstdFunLimit_def, nonstdFunLimit_def]
  calc (Q : Filter ℕ).limUnder (fun n ↦ dyadicLogRatio (A ∪ B) (ε n))
    _ ≤ (Q : Filter ℕ).limUnder
        (fun n ↦ err (ε n) + max (dyadicLogRatio A (ε n)) (dyadicLogRatio B (ε n))) :=
      limUnder_le_of_eventually_bounded hbAB hbRhs hle_ev
    _ = (Q : Filter ℕ).limUnder (fun n ↦ err (ε n)) +
        (Q : Filter ℕ).limUnder
          (fun n ↦ max (dyadicLogRatio A (ε n)) (dyadicLogRatio B (ε n))) :=
      limUnder_add_of_eventually_bounded herr_bdd hbMax
    _ = max ((Q : Filter ℕ).limUnder (fun n ↦ dyadicLogRatio A (ε n)))
          ((Q : Filter ℕ).limUnder (fun n ↦ dyadicLogRatio B (ε n))) := by
      rw [herr_lim, zero_add, limUnder_max_of_eventually_bounded hbA hbB]

private lemma centeredCube_subdivide_aux {k : ℕ} (c : EuclideanSpace ℝ (Fin k)) {r : ℝ}
    (hr : 0 < r) {m : ℕ} (hm : 0 < m) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin k)),
      S.card ≤ m ^ k ∧ centeredCube c r ⊆ ⋃ c' ∈ S, centeredCube c' (r / m) := by
  classical
  let sub : (Fin k → Fin m) → EuclideanSpace ℝ (Fin k) := fun j ↦
    WithLp.toLp 2 fun i ↦ c i - r / 2 + ((j i : ℝ) + 1 / 2) * (r / m)
  refine ⟨Finset.univ.image sub, Finset.card_image_le.trans_eq (by simp), fun x hx ↦ ?_⟩
  rw [mem_centeredCube_iff] at hx
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hstep_pos : 0 < r / m := div_pos hr hm_pos
  let t : Fin k → ℝ := fun i ↦ (x i - (c i - r / 2)) / (r / m)
  let idx : Fin k → ℕ := fun i ↦ min (Nat.floor (t i)) (m - 1)
  have hidx_lt : ∀ i : Fin k, idx i < m := fun i ↦
    lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hm zero_lt_one)
  let j : Fin k → Fin m := fun i ↦ ⟨idx i, hidx_lt i⟩
  refine mem_iUnion₂.mpr ⟨sub j, Finset.mem_image_of_mem sub (Finset.mem_univ j), ?_⟩
  rw [mem_centeredCube_iff]
  intro i
  obtain ⟨hx_lo, hx_hi⟩ := abs_le.mp (hx i)
  have ht_nonneg : 0 ≤ t i := div_nonneg (by linarith) hstep_pos.le
  have ht_le : t i ≤ (m : ℝ) := by
    rw [div_le_iff₀ hstep_pos]
    calc x i - (c i - r / 2)
      _ ≤ r := by linarith
      _ = (m : ℝ) * (r / m) := by field_simp [hm_pos.ne']
  have hidx_bounds : (idx i : ℝ) ≤ t i ∧ t i ≤ (idx i : ℝ) + 1 := by
    by_cases hfl : Nat.floor (t i) ≤ m - 1
    · have heq : idx i = Nat.floor (t i) := min_eq_left hfl
      rw [heq]
      exact ⟨Nat.floor_le ht_nonneg, (Nat.lt_floor_add_one (t i)).le⟩
    · have hge : m ≤ Nat.floor (t i) := by omega
      have heq : idx i = m - 1 := min_eq_right (by omega)
      have hfl_le : (m : ℝ) ≤ Nat.floor (t i) := by exact_mod_cast hge
      have ht_ge_m : (m : ℝ) ≤ t i := hfl_le.trans (Nat.floor_le ht_nonneg)
      have hm_sub : ((m - 1 : ℕ) : ℝ) + 1 = m := by
        rw [Nat.cast_sub hm, Nat.cast_one]; ring
      rw [heq]
      exact ⟨by linarith [hm_sub], by linarith [hm_sub, ht_le]⟩
  have hsub_eq : sub j i = c i - r / 2 + (((idx i : ℝ) + 1 / 2) * (r / m)) := rfl
  have hx_eq : x i = c i - r / 2 + t i * (r / m) := by
    dsimp [t]; field_simp [hstep_pos.ne']; ring
  rw [hsub_eq, hx_eq, abs_le]
  have h1 : -((r / m) / 2) ≤ (t i - ((idx i : ℝ) + 1 / 2)) * (r / m) := by
    nlinarith [hidx_bounds.1]
  have h2 : (t i - ((idx i : ℝ) + 1 / 2)) * (r / m) ≤ (r / m) / 2 := by
    nlinarith [hidx_bounds.2]
  constructor <;> linarith

private lemma cubeCoverNumber_subdivide_le {k : ℕ} {A : Set (EuclideanSpace ℝ (Fin k))}
    (hA : Bornology.IsBounded A) {r : ℝ} (hr : 0 < r) {m : ℕ} (hm : 0 < m) :
    cubeCoverNumber A (r / m) ≤ m ^ k * cubeCoverNumber A r := by
  classical
  obtain ⟨C, hcard, hcov⟩ := exists_finset_cube_cover_card_eq_cubeCoverNumber hA hr
  choose S hS_card hS_cov using
    fun c : EuclideanSpace ℝ (Fin k) ↦ centeredCube_subdivide_aux c hr hm
  let D : Finset (EuclideanSpace ℝ (Fin k)) := C.biUnion S
  have hD_cov : A ⊆ ⋃ c' ∈ D, centeredCube c' (r / m) := fun x hx ↦ by
    obtain ⟨c, hcC, hxc⟩ := mem_iUnion₂.mp (hcov hx)
    obtain ⟨c', hc'S, hxc'⟩ := mem_iUnion₂.mp (hS_cov c hxc)
    exact mem_iUnion₂.mpr ⟨c', Finset.mem_biUnion.mpr ⟨c, hcC, hc'S⟩, hxc'⟩
  have hD_card : D.card ≤ m ^ k * C.card := calc
    D.card ≤ ∑ c ∈ C, (S c).card := Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ C, m ^ k := Finset.sum_le_sum fun c _ ↦ hS_card c
    _ = C.card * m ^ k := by simp
    _ = m ^ k * C.card := mul_comm _ _
  exact (cubeCoverNumber_le_of_cover hD_cov).trans (hD_card.trans_eq (by rw [hcard]))

private lemma dist_le_sqrt_mul_of_mem_centeredCube {k : ℕ}
    {c x y : EuclideanSpace ℝ (Fin k)} {s : ℝ} (hs : 0 ≤ s)
    (hx : x ∈ centeredCube c s) (hy : y ∈ centeredCube c s) :
    dist x y ≤ Real.sqrt k * s := by
  rw [mem_centeredCube_iff] at hx hy
  rw [EuclideanSpace.dist_eq]
  have hcoord : ∀ i : Fin k, dist (x i) (y i) ^ 2 ≤ s ^ 2 := fun i ↦ by
    obtain ⟨hx1, hx2⟩ := abs_le.mp (hx i)
    obtain ⟨hy1, hy2⟩ := abs_le.mp (hy i)
    rw [Real.dist_eq, sq_abs]
    exact sq_le_sq' (by linarith) (by linarith)
  calc Real.sqrt (∑ i : Fin k, dist (x i) (y i) ^ 2)
    _ ≤ Real.sqrt (∑ _i : Fin k, s ^ 2) := Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ hcoord i)
    _ = Real.sqrt ((k : ℝ) * s ^ 2) := by simp
    _ = Real.sqrt k * s := by rw [Real.sqrt_mul (Nat.cast_nonneg k), Real.sqrt_sq hs]

private lemma isBounded_image_of_lipschitzOnWith {k₁ k₂ : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin k₁))} (hA : Bornology.IsBounded A)
    {K : ℝ≥0} {f : EuclideanSpace ℝ (Fin k₁) → EuclideanSpace ℝ (Fin k₂)}
    (hf : LipschitzOnWith K f A) :
    Bornology.IsBounded (f '' A) := by
  rw [Metric.isBounded_iff] at hA ⊢
  obtain ⟨D, hD⟩ := hA
  refine ⟨(K : ℝ) * max D 0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact (hf.dist_le_mul x hx y hy).trans
    (mul_le_mul_of_nonneg_left ((hD hx hy).trans (le_max_left D 0)) K.coe_nonneg)

private lemma dyadicCoverNumber_image_le_of_lipschitzOnWith {k₁ k₂ : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin k₁))} (hA : Bornology.IsBounded A)
    {K : ℝ≥0} {f : EuclideanSpace ℝ (Fin k₁) → EuclideanSpace ℝ (Fin k₂)}
    (hf : LipschitzOnWith K f A) {r : ℝ} (hr : 0 < r) :
    dyadicCoverNumber (f '' A) r ≤
      (4 ^ k₂ * (Nat.ceil (K : ℝ) * (k₁ + 1) + 1) ^ k₁ * 2 ^ k₁) * dyadicCoverNumber A r := by
  classical
  have hfA : Bornology.IsBounded (f '' A) := isBounded_image_of_lipschitzOnWith hA hf
  let m : ℕ := Nat.ceil (K : ℝ) * (k₁ + 1) + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hm_real_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hrm_pos : 0 < r / m := div_pos hr hm_real_pos
  obtain ⟨C, hC_card, hC_cov⟩ := exists_finset_cube_cover_card_eq_cubeCoverNumber hA hrm_pos
  let C' : Finset (EuclideanSpace ℝ (Fin k₁)) :=
    C.filter fun c ↦ (A ∩ centeredCube c (r / m)).Nonempty
  let pick : EuclideanSpace ℝ (Fin k₁) → EuclideanSpace ℝ (Fin k₂) := fun c ↦
    if h : (A ∩ centeredCube c (r / m)).Nonempty then f h.choose else 0
  let B : Finset (EuclideanSpace ℝ (Fin k₂)) := C'.image pick
  have hK_mul_le : (K : ℝ) * (Real.sqrt k₁ * (r / m)) ≤ r := by
    have hsqrt_le : Real.sqrt k₁ ≤ ((k₁ + 1 : ℕ) : ℝ) := by
      have hsq : (k₁ : ℝ) ≤ ((k₁ + 1 : ℕ) : ℝ) ^ 2 := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k₁]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (Nat.cast_nonneg _))
    have hK_ceil : (K : ℝ) ≤ (Nat.ceil (K : ℝ) : ℝ) := Nat.le_ceil (K : ℝ)
    have hprod_le : (K : ℝ) * Real.sqrt k₁ ≤ (m : ℝ) := by
      have h1 : (K : ℝ) * Real.sqrt k₁ ≤ (Nat.ceil (K : ℝ) : ℝ) * ((k₁ + 1 : ℕ) : ℝ) :=
        mul_le_mul hK_ceil hsqrt_le (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
      have h2 : (Nat.ceil (K : ℝ) : ℝ) * ((k₁ + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
        dsimp [m]; push_cast; linarith
      exact h1.trans h2
    calc (K : ℝ) * (Real.sqrt k₁ * (r / m))
      _ = ((K : ℝ) * Real.sqrt k₁) * (r / m) := (mul_assoc _ _ _).symm
      _ ≤ (m : ℝ) * (r / m) := mul_le_mul_of_nonneg_right hprod_le hrm_pos.le
      _ = r := mul_div_cancel₀ r hm_real_pos.ne'
  have hB_cov : f '' A ⊆ ⋃ y ∈ B, Metric.closedBall y r := by
    rintro _ ⟨x, hxA, rfl⟩
    obtain ⟨c, hcC, hxc⟩ := mem_iUnion₂.mp (hC_cov hxA)
    have hne_c : (A ∩ centeredCube c (r / m)).Nonempty := ⟨x, hxA, hxc⟩
    have hcC' : c ∈ C' := Finset.mem_filter.mpr ⟨hcC, hne_c⟩
    refine mem_iUnion₂.mpr ⟨pick c, Finset.mem_image_of_mem pick hcC', ?_⟩
    have hpick : pick c = f hne_c.choose := by simp [pick, hne_c]
    rw [hpick, Metric.mem_closedBall]
    have hchoose := hne_c.choose_spec
    have hdist_x : dist x hne_c.choose ≤ Real.sqrt k₁ * (r / m) :=
      dist_le_sqrt_mul_of_mem_centeredCube hrm_pos.le hxc hchoose.2
    calc dist (f x) (f hne_c.choose)
      _ ≤ (K : ℝ) * dist x hne_c.choose := hf.dist_le_mul x hxA hne_c.choose hchoose.1
      _ ≤ (K : ℝ) * (Real.sqrt k₁ * (r / m)) :=
        mul_le_mul_of_nonneg_left hdist_x K.coe_nonneg
      _ ≤ r := hK_mul_le
  obtain ⟨_, _, _, hmin⟩ := exists_finset_closedBall_cover_card_eq_ballCoverNumber
    (hasFiniteUpperBoxDim_of_isBounded_euclidean hfA).totallyBounded hr
  have hball_le : ballCoverNumber (f '' A) r ≤ cubeCoverNumber A (r / m) := calc
    ballCoverNumber (f '' A) r ≤ B.card := hmin B hB_cov
    _ ≤ C'.card := Finset.card_image_le
    _ ≤ C.card := Finset.card_filter_le _ _
    _ = cubeCoverNumber A (r / m) := hC_card
  have hdy_fA : dyadicCoverNumber (f '' A) r ≤ 4 ^ k₂ * ballCoverNumber (f '' A) r := calc
    dyadicCoverNumber (f '' A) r ≤ 2 ^ k₂ * cubeCoverNumber (f '' A) r :=
      dyadicCoverNumber_le_two_pow_mul_cubeCoverNumber hfA hr
    _ ≤ 2 ^ k₂ * (2 ^ k₂ * ballCoverNumber (f '' A) r) :=
      Nat.mul_le_mul_left (2 ^ k₂) (cubeCoverNumber_le_two_pow_mul_ballCoverNumber hfA hr)
    _ = 4 ^ k₂ * ballCoverNumber (f '' A) r := by rw [← mul_assoc, ← mul_pow]; norm_num
  calc dyadicCoverNumber (f '' A) r
    _ ≤ 4 ^ k₂ * ballCoverNumber (f '' A) r := hdy_fA
    _ ≤ 4 ^ k₂ * cubeCoverNumber A (r / m) := Nat.mul_le_mul_left _ hball_le
    _ ≤ 4 ^ k₂ * (m ^ k₁ * cubeCoverNumber A r) :=
      Nat.mul_le_mul_left _ (cubeCoverNumber_subdivide_le hA hr hm_pos)
    _ ≤ 4 ^ k₂ * (m ^ k₁ * (2 ^ k₁ * dyadicCoverNumber A r)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (cubeCoverNumber_le_two_pow_mul_dyadicCoverNumber hA hr))
    _ = (4 ^ k₂ * m ^ k₁ * 2 ^ k₁) * dyadicCoverNumber A r := by ring

/-- A map `f : EuclideanSpace ℝ (Fin k₁) → EuclideanSpace ℝ (Fin k₂)` that is `K`-Lipschitz on a
bounded set `A` does not increase `nonstdMinkowskiDim` along any free ultrafilter `Q` and
positive sequence `ε → 0`. -/
theorem nonstdMinkowskiDim_le_of_lipschitzOnWith {Q : Ultrafilter ℕ} (hQ : Q.IsFree)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_zero : Filter.Tendsto ε Filter.atTop (𝓝 0))
    {k₁ k₂ : ℕ} {A : Set (EuclideanSpace ℝ (Fin k₁))} (hA : Bornology.IsBounded A)
    {K : ℝ≥0} {f : EuclideanSpace ℝ (Fin k₁) → EuclideanSpace ℝ (Fin k₂)}
    (hf : LipschitzOnWith K f A) :
    nonstdMinkowskiDim Q ε (f '' A) ≤ nonstdMinkowskiDim Q ε A := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp
  have hfA : Bornology.IsBounded (f '' A) := isBounded_image_of_lipschitzOnWith hA hf
  let C_nat : ℕ := 4 ^ k₂ * (Nat.ceil (K : ℝ) * (k₁ + 1) + 1) ^ k₁ * 2 ^ k₁
  have hC_pos : 0 < C_nat := by dsimp [C_nat]; positivity
  have hC_ge1 : (1 : ℝ) ≤ (C_nat : ℝ) := by exact_mod_cast hC_pos
  let err : ℝ → ℝ := fun r ↦ Real.log (C_nat : ℝ) / Real.log (1 / r)
  have herr_lim : (Q : Filter ℕ).limUnder (fun n ↦ err (ε n)) = 0 := by
    rw [← nonstdFunLimit_def]
    exact nonstdFunLimit_eq_of_tendsto_nhdsGT hQ hε_pos hε_zero
      (tendsto_const_div_log_one_div (Real.log (C_nat : ℝ)))
  have herr_bdd : ∃ M : ℝ, ∀ᶠ n in (Q : Filter ℕ), |err (ε n)| ≤ M := by
    refine ⟨Real.log (C_nat : ℝ) / Real.log 2, ?_⟩
    filter_upwards [eventually_mem_Ioo_half hQ hε_pos hε_zero] with n hn
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog_le : Real.log 2 ≤ Real.log (1 / ε n) :=
      Real.log_le_log two_pos ((le_one_div two_pos hn.1).mpr hn.2.le)
    have hnonneg : 0 ≤ err (ε n) :=
      div_nonneg (Real.log_nonneg hC_ge1) (hlog2_pos.trans_le hlog_le).le
    rw [abs_of_nonneg hnonneg]
    exact div_le_div_of_nonneg_left (Real.log_nonneg hC_ge1) hlog2_pos hlog_le
  have hbA := eventually_bounded_dyadicLogRatio hQ hε_pos hε_zero hA
  have hbfA := eventually_bounded_dyadicLogRatio hQ hε_pos hε_zero hfA
  have hbRhs : ∃ M : ℝ, ∀ᶠ n in (Q : Filter ℕ), |err (ε n) + dyadicLogRatio A (ε n)| ≤ M := by
    obtain ⟨M₁, hM₁⟩ := herr_bdd
    obtain ⟨M₂, hM₂⟩ := hbA
    refine ⟨M₁ + M₂, ?_⟩
    filter_upwards [hM₁, hM₂] with n hn₁ hn₂
    exact (abs_add_le _ _).trans (add_le_add hn₁ hn₂)
  have hle_ev : ∀ᶠ n in (Q : Filter ℕ),
      dyadicLogRatio (f '' A) (ε n) ≤ err (ε n) + dyadicLogRatio A (ε n) := by
    filter_upwards [eventually_mem_Ioo_half hQ hε_pos hε_zero] with n hn
    have hlog_pos : 0 < Real.log (1 / ε n) :=
      log_one_div_pos hn.1 (hn.2.trans (by norm_num))
    have hposA : 0 < dyadicCoverNumber A (ε n) :=
      dyadicCoverNumber_pos_of_nonempty hA hAne (ε n)
    have hposfA : 0 < dyadicCoverNumber (f '' A) (ε n) :=
      dyadicCoverNumber_pos_of_nonempty hfA (hAne.image f) (ε n)
    have hcov_le : dyadicCoverNumber (f '' A) (ε n) ≤ C_nat * dyadicCoverNumber A (ε n) :=
      dyadicCoverNumber_image_le_of_lipschitzOnWith hA hf hn.1
    have hlog_le : Real.log (dyadicCoverNumber (f '' A) (ε n) : ℝ) ≤
        Real.log (C_nat : ℝ) + Real.log (dyadicCoverNumber A (ε n) : ℝ) := by
      calc Real.log (dyadicCoverNumber (f '' A) (ε n) : ℝ)
        _ ≤ Real.log ((C_nat : ℝ) * (dyadicCoverNumber A (ε n) : ℝ)) :=
          Real.log_le_log (by exact_mod_cast hposfA) (by exact_mod_cast hcov_le)
        _ = Real.log (C_nat : ℝ) + Real.log (dyadicCoverNumber A (ε n) : ℝ) :=
          Real.log_mul (by exact_mod_cast hC_pos.ne') (by exact_mod_cast hposA.ne')
    calc dyadicLogRatio (f '' A) (ε n)
      _ ≤ (Real.log (C_nat : ℝ) + Real.log (dyadicCoverNumber A (ε n) : ℝ)) /
          Real.log (1 / ε n) := by
        rw [dyadicLogRatio_def]
        exact div_le_div_of_nonneg_right hlog_le hlog_pos.le
      _ = err (ε n) + dyadicLogRatio A (ε n) := by
        rw [add_div, dyadicLogRatio_def]
  rw [nonstdMinkowskiDim_def, nonstdMinkowskiDim_def, nonstdFunLimit_def,
    nonstdFunLimit_def]
  calc (Q : Filter ℕ).limUnder (fun n ↦ dyadicLogRatio (f '' A) (ε n))
    _ ≤ (Q : Filter ℕ).limUnder (fun n ↦ err (ε n) + dyadicLogRatio A (ε n)) :=
      limUnder_le_of_eventually_bounded hbfA hbRhs hle_ev
    _ = (Q : Filter ℕ).limUnder (fun n ↦ err (ε n)) +
        (Q : Filter ℕ).limUnder (fun n ↦ dyadicLogRatio A (ε n)) :=
      limUnder_add_of_eventually_bounded herr_bdd hbA
    _ = (Q : Filter ℕ).limUnder (fun n ↦ dyadicLogRatio A (ε n)) := by
      rw [herr_lim, zero_add]

/-- Bi-Lipschitz invariance of `nonstdMinkowskiDim` between Euclidean spaces of arbitrary
dimensions along any free ultrafilter `Q` and positive sequence `ε → 0`. -/
theorem nonstdMinkowskiDim_image_of_biLipschitzOnWith {k₁ k₂ : ℕ} {K₁ K₂ : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin k₁) → EuclideanSpace ℝ (Fin k₂)}
    {A : Set (EuclideanSpace ℝ (Fin k₁))} (hf : BiLipschitzOnWith K₁ K₂ f A)
    {Q : Ultrafilter ℕ} (hQ : Q.IsFree)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_zero : Filter.Tendsto ε Filter.atTop (𝓝 0))
    (hA : Bornology.IsBounded A) :
    nonstdMinkowskiDim Q ε (f '' A) = nonstdMinkowskiDim Q ε A := by
  classical
  have hdist := biLipschitzOnWith_iff_dist.mp hf
  have hf_lip : LipschitzOnWith K₂ f A :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ (hdist x hx y hy).2
  have hfA : Bornology.IsBounded (f '' A) := isBounded_image_of_lipschitzOnWith hA hf_lip
  let g : EuclideanSpace ℝ (Fin k₂) → EuclideanSpace ℝ (Fin k₁) := fun y ↦
    if hy : y ∈ f '' A then hy.choose else 0
  have hg_lip : LipschitzOnWith K₁ g (f '' A) := by
    refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
    have hgu : g u = hu.choose := by simp only [g, hu, ↓reduceDIte]
    have hgv : g v = hv.choose := by simp only [g, hv, ↓reduceDIte]
    rw [hgu, hgv]
    have hspec := hdist hu.choose hu.choose_spec.1 hv.choose hv.choose_spec.1
    rw [hu.choose_spec.2, hv.choose_spec.2] at hspec
    exact hspec.1
  have hg_img : g '' (f '' A) = A := by
    ext x
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨x', hx'A, rfl⟩, rfl⟩
      have hfx' : f x' ∈ f '' A := mem_image_of_mem f hx'A
      have hg_eq : g (f x') = hfx'.choose := by simp only [g, hfx', ↓reduceDIte]
      rw [hg_eq]
      exact hfx'.choose_spec.1
    · intro hxA
      have hfx : f x ∈ f '' A := mem_image_of_mem f hxA
      refine ⟨f x, hfx, ?_⟩
      have hg_eq : g (f x) = hfx.choose := by simp only [g, hfx, ↓reduceDIte]
      rw [hg_eq]
      have h0 := (hdist hfx.choose hfx.choose_spec.1 x hxA).1
      rw [hfx.choose_spec.2, dist_self, mul_zero] at h0
      exact dist_le_zero.mp h0
  refine le_antisymm (nonstdMinkowskiDim_le_of_lipschitzOnWith hQ hε_pos hε_zero hA hf_lip) ?_
  have hrev := nonstdMinkowskiDim_le_of_lipschitzOnWith hQ hε_pos hε_zero hfA hg_lip
  rwa [hg_img] at hrev

/-- Rigid-motion and isometric-embedding invariance of `nonstdMinkowskiDim`: any isometry
`f : EuclideanSpace ℝ (Fin k₁) → EuclideanSpace ℝ (Fin k₂)` preserves `nonstdMinkowskiDim` on
bounded sets along any free ultrafilter `Q` and positive `ε → 0`. -/
theorem nonstdMinkowskiDim_image_of_isometry {k₁ k₂ : ℕ}
    {f : EuclideanSpace ℝ (Fin k₁) → EuclideanSpace ℝ (Fin k₂)} (hf : Isometry f)
    {A : Set (EuclideanSpace ℝ (Fin k₁))} {Q : Ultrafilter ℕ} (hQ : Q.IsFree)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_zero : Filter.Tendsto ε Filter.atTop (𝓝 0))
    (hA : Bornology.IsBounded A) :
    nonstdMinkowskiDim Q ε (f '' A) = nonstdMinkowskiDim Q ε A := by
  have hbi : BiLipschitzOnWith 1 1 f A := by
    refine biLipschitzOnWith_iff_dist.mpr fun x _ y _ ↦ ?_
    simp [hf.dist_eq x y]
  exact nonstdMinkowskiDim_image_of_biLipschitzOnWith hbi hQ hε_pos hε_zero hA

end GeometricProperties

end Papers.arxiv_2102_13050

end
