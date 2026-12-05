module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adel Farhat, Anouar Ben Mabrouk, "A mixed
   multifractal analysis for quasi Ahlfors vector-valued measures", arXiv:2103.05466,
   https://arxiv.org/abs/2103.05466. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2103_05466.Measures

import Mathlib.Analysis.MeanInequalities

/-!
# Mixed Multifractal Cutoff Dimensions, Convexity, and Basis-Vector Bounds

Cutoff existence, uniqueness, convexity, monotonicity, and basis-vector evaluations under standard
Lean axioms for the mixed multifractal dimensions associated to Borel probability measures
$\mu = (\mu_1, \dots, \mu_k)$ and a quasi-Ahlfors gauge measure $\nu$ on $\mathbb{R}^d$:

1. **Probability support bounds**: Besicovitch and packing bounds at $t = 1$ for $q \ge 0$,
   finiteness for general $q \in \mathbb{R}^k$ under local polynomial lower bounds on $E$ (and for
   Ahlfors components on `commonSupport`), and universal bounds on $\mathrm{supp}(\nu)$ at $q = 0$.
2. **Cutoff dichotomies and mixed dimensions**: scale decay under quasi-Ahlfors regularity,
   $\infty$/$0$ dichotomies and uniqueness in `EReal` for `mixedHausdorffDim`, `mixedPackingDim`,
   and `mixedPackingPreDim`, hierarchy inequalities, reductions to `nuHausdorffDim`/`nuPackingDim`/
   `nuPackingPreDim` at $q = 0$ and single-measure slices at $a e_i$, and unit dimension on
   $\mathrm{supp}(\nu)$ at $q = 0$.
3. **Structural properties**: set monotonicity, $\sigma$-stability under countable unions, Hölder
   log-convexity of `mixedPackingPreAux`, convexity of `mixedPackingPreDim` and `mixedPackingDim`,
   and coordinatewise antitonicity in $q$.
4. **Basis-vector and sign-regime bounds**: vanishing of all three dimensions at each standard basis
   vector $e_i$ on `jointSupport`, nonpositivity for $q \ge e_i$ (and $q_j \ge 1$ when $k \ge 1$),
   nonnegativity for $q \le e_i$ (and $q \le 0$), and the closed-form formula $1 - \sum_j q_j$ when
   every $\mu_j$ equals $\nu$.

## Main declarations

- `mixedHausdorffMeasure_one_le_multiplicity`, `mixedPackingPre_one_le_one_of_nonneg`,
  `mixedPackingMeasure_one_le_one_of_nonneg`, `nonempty_mixedHausdorffMeasure_lt_top_of_nonneg`,
  `nonempty_mixedHausdorffMeasure_lt_top_of_local_lower_bound`,
  `nonempty_mixedPackingMeasure_lt_top_of_local_lower_bound`,
  `one_le_mixedHausdorffPre_zero_support`, `mixedPackingPre_zero_le_one`
- `mixedHausdorffMeasure_eq_zero_of_lt`, `mixedPackingPre_eq_zero_of_lt`,
  `mixedPackingMeasure_eq_zero_of_lt`, `mixedHausdorffDim`, `mixedPackingDim`,
  `mixedPackingPreDim`, `nuHausdorffDim`, `nuPackingDim`, `nuPackingPreDim`,
  `mixedHausdorffDim_single`, `eq_mixedHausdorffDim_of_cutoff`, `eq_mixedPackingPreDim_of_cutoff`,
  `eq_mixedPackingDim_of_cutoff`, `mixedHausdorffDim_le_mixedPackingDim`,
  `mixedPackingDim_le_mixedPackingPreDim`, `mixedHausdorffDim_zero_support`,
  `mixedPackingDim_zero_support`, `mixedPackingPreDim_zero_support`
- `mixedHausdorffDim_mono_set`, `mixedPackingDim_mono_set`, `mixedPackingPreDim_mono_set`,
  `mixedHausdorffDim_iUnion`, `mixedPackingDim_iUnion`, `mixedPackingPreAux_convex_combo`,
  `mixedPackingPreDim_convex_le`, `mixedPackingDim_convex_le`,
  `convexOn_mixedPackingPreDim_toReal`, `convexOn_mixedPackingDim_toReal`,
  `mixedHausdorffDim_anti_q`, `mixedPackingDim_anti_q`, `mixedPackingPreDim_anti_q`
- `mixedHausdorffDim_basisVec`, `mixedPackingDim_basisVec`, `mixedPackingPreDim_basisVec`,
  `mixedPackingPreDim_le_zero_of_one_le`, `zero_le_mixedHausdorffDim_of_le_single`,
  `zero_le_mixedHausdorffDim_of_nonpos`, `mixedHausdorffDim_const_support`

## Source correspondence

- `main.tex` (`arXiv:2103.05466v1`): `\label{coupures-1}`,
  `\label{coupures-2a}`, `\label{coupures-2b}`, `\label{existencecoupures}`, Section 3 Theorem 3.2,
  `\label{coupures-inequalities}`.

## Formalization notes

- In `arXiv:2103.05466v1`, Section 3, Lemma 3.1 (`\label{coupures-1}`), nonemptiness of
  $\{t \in \mathbb{R} : \mathcal{H}_\xi^{q, t}(E) < +\infty\}$ for negative coordinates of $q$
  requires a local lower bound on $\mu_j$ along $E$: if $E$ meets $S_\nu \setminus S_{\mu_j}$ and
  $q_j < 0$, small balls centered there give $\mu_j(B(x, r))^{q_j} = +\infty$ and
  $\nu(B(x, r))^t > 0$ for all $t$ (`empty_mixedHausdorffMeasure_lt_top_off_support`). We prove the
  unconditional bound for $q \ge 0$ (`nonempty_mixedHausdorffMeasure_lt_top_of_nonneg`) and the
  general-$q$ bound under local polynomial lower bounds on $E$
  (`nonempty_mixedHausdorffMeasure_lt_top_of_local_lower_bound`,
  `nonempty_mixedHausdorffMeasure_lt_top_of_isAhlforsMeasure`).
- In `arXiv:2103.05466v1`, Section 3, Theorem 3.3 (`\label{coupures-inequalities}`), item 1 states
  $0 \le b_\xi(q)$ when $q_j < 1$ for all $j$. Its antitonicity comparison with $e_i$ requires
  $q \le e_i$: for $k = 2$, normalized Lebesgue measure on $\overline{B}(0, 1/2) \subseteq
  \mathbb{R}^1$ with $\mu_1 = \mu_2 = \nu$ and $q = (3/4, 3/4)$ satisfies $q_1, q_2 < 1$ while
  $b_\xi(q) = B_\xi(q) = \Delta_\xi(q) = -1/2 < 0$
  (`mixedHausdorffDim_lt_zero_of_coord_lt_one_fin2`). We prove $\exists i, q \le e_i$
  (`zero_le_mixedHausdorffDim_of_le_single`), $q \le 0$ (`zero_le_mixedHausdorffDim_of_nonpos`),
  and $q_0 \le 1$ for $k = 1$ (`zero_le_mixedHausdorffDim_fin1_of_le_one`).
-/

@[expose] public section

open Filter Function Metric MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2103_05466

/-! ### Private Measure, Power, Hölder, and Cutoff Helpers -/

private lemma measure_ball_pos_of_mem_support {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hx : x ∈ μ.support) (hr : 0 < r) : 0 < μ (Metric.ball x r) :=
  (Measure.mem_support_iff_forall x).mp hx (Metric.ball x r) (Metric.ball_mem_nhds x hr)
private lemma prob_measure_support {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] : μ μ.support = 1 := by
  refine le_antisymm prob_le_one ?_
  calc (1 : ℝ≥0∞) = μ (μ.support ∪ μ.supportᶜ) := by rw [union_compl_self, measure_univ]
    _ ≤ μ μ.support + μ μ.supportᶜ := measure_union_le _ _
    _ = μ μ.support := by rw [Measure.measure_compl_support, add_zero]
private lemma tsum_ball_le_one_of_isCenteredPacking {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {ε : ℝ} {E : Set (EuclideanSpace ℝ (Fin d))} {S : Set ℕ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {r : ℕ → ℝ} (hp : IsCenteredPacking ε E S x r) :
    (∑' i : S, μ (Metric.ball (x i) (r i))) ≤ 1 := by
  have : Countable ↥S := S.to_countable
  have hdisj : Pairwise (Disjoint on fun i : ↥S ↦ Metric.ball (x i.1) (r i.1)) :=
    fun i j hij ↦ hp.2 i.2 j.2 (fun h ↦ hij (Subtype.ext h))
  rw [← measure_iUnion hdisj fun _ ↦ measurableSet_ball]; exact prob_le_one
private lemma rpow_le_one_of_le_one_of_nonneg {u : ℝ≥0∞} {p : ℝ} (hu : u ≤ 1) (hp : 0 ≤ p) :
    u ^ p ≤ 1 := by simpa using ENNReal.rpow_le_rpow hu hp
private lemma rpow_le_rpow_of_nonpos {a b : ℝ≥0∞} {p : ℝ} (hp : p ≤ 0) (hab : a ≤ b) :
    b ^ p ≤ a ^ p := by
  simpa [ENNReal.rpow_neg] using
    ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hab (neg_nonneg.mpr hp))
private lemma rpow_anti_of_le_one {u : ℝ≥0∞} {a b : ℝ} (hu : u ≤ 1) (hab : a ≤ b) :
    u ^ b ≤ u ^ a := by
  rcases eq_or_ne u 0 with rfl | hu0
  · rcases lt_trichotomy a 0 with ha | rfl | ha
    · rw [ENNReal.zero_rpow_of_neg ha]; exact le_top
    · rcases eq_or_lt_of_le hab with rfl | hb
      · exact le_rfl
      · simp [ENNReal.zero_rpow_of_pos hb]
    · simp [ENNReal.zero_rpow_of_pos ha, ENNReal.zero_rpow_of_pos (ha.trans_le hab)]
  · have hutop : u ≠ ⊤ := (hu.trans_lt ENNReal.one_lt_top).ne
    calc u ^ b = u ^ (a + (b - a)) := by rw [add_sub_cancel]
      _ = u ^ a * u ^ (b - a) := ENNReal.rpow_add a (b - a) hu0 hutop
      _ ≤ u ^ a * 1 := mul_le_mul' le_rfl
        (rpow_le_one_of_le_one_of_nonneg hu (sub_nonneg.mpr hab))
      _ = u ^ a := mul_one _
private lemma rpow_convex_combo_of_pos_ne_top {u : ℝ≥0∞} (hu0 : u ≠ 0) (hutop : u ≠ ⊤)
    (a b α : ℝ) : u ^ (α * a + (1 - α) * b) = (u ^ a) ^ α * (u ^ b) ^ (1 - α) := by
  rw [ENNReal.rpow_add _ _ hu0 hutop, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    mul_comm a α, mul_comm b (1 - α)]
private lemma finset_prod_rpow_of_pos_ne_top {ι : Type*} (s : Finset ι) {u : ℝ≥0∞}
    (hu0 : u ≠ 0) (hutop : u ≠ ⊤) (f : ι → ℝ) :
    (∏ i ∈ s, u ^ f i) = u ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ENNReal.rpow_add _ _ hu0 hutop]
private lemma finset_prod_rpow_distrib {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞)
    {α : ℝ} (hα : 0 ≤ α) : (∏ i ∈ s, f i) ^ α = ∏ i ∈ s, (f i) ^ α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ENNReal.mul_rpow_of_nonneg _ _ hα, ih]
private lemma foldr_min_pos : ∀ (l : List ℝ) {a : ℝ}, 0 < a → (∀ x ∈ l, 0 < x) → 0 < l.foldr min a
  | [], _, ha, _ => ha
  | x :: xs, _, ha, hl =>
    lt_min (hl x List.mem_cons_self)
      (foldr_min_pos xs ha fun y hy ↦ hl y (List.mem_cons_of_mem x hy))
private lemma foldr_min_le_init : ∀ (l : List ℝ) (a : ℝ), l.foldr min a ≤ a
  | [], _ => le_rfl
  | x :: xs, a => (min_le_right x _).trans (foldr_min_le_init xs a)
private lemma foldr_min_le_of_mem : ∀ (l : List ℝ) (a : ℝ) {x : ℝ}, x ∈ l → l.foldr min a ≤ x
  | [], _, _, hx => nomatch hx
  | y :: ys, a, _, hx =>
    (List.mem_cons.mp hx).elim (fun h ↦ h ▸ min_le_left _ _) fun h ↦
      (min_le_right y _).trans (foldr_min_le_of_mem ys a h)
private lemma tsum_rpow_mul_rpow_le {ι : Type*} (u v : ι → ℝ≥0∞) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    (∑' i, (u i) ^ α * (v i) ^ (1 - α)) ≤ (∑' i, u i) ^ α * (∑' i, v i) ^ (1 - α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hpq : (α⁻¹).HolderConjugate ((1 - α)⁻¹) := ⟨by simp, inv_pos.mpr hα0, inv_pos.mpr h1α⟩
  rw [tsum_eq_iSup_sum]; refine iSup_le fun s ↦ ?_
  have hfin := ENNReal.inner_le_Lp_mul_Lq s (fun i ↦ (u i) ^ α) (fun i ↦ (v i) ^ (1 - α)) hpq
  have hu_pow : ∀ i, ((u i) ^ α) ^ α⁻¹ = u i := fun i ↦ by
    rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hα0.ne', ENNReal.rpow_one]
  have hv_pow : ∀ i, ((v i) ^ (1 - α)) ^ (1 - α)⁻¹ = v i := fun i ↦ by
    rw [← ENNReal.rpow_mul, mul_inv_cancel₀ h1α.ne', ENNReal.rpow_one]
  have h1div_α : 1 / α⁻¹ = α := by rw [one_div, inv_inv]
  have h1div_1α : 1 / (1 - α)⁻¹ = 1 - α := by rw [one_div, inv_inv]
  simp only [hu_pow, hv_pow, h1div_α, h1div_1α] at hfin
  have hsu : (∑ i ∈ s, u i) ≤ ∑' i, u i := by
    rw [tsum_eq_iSup_sum]; exact le_iSup (fun t : Finset ι ↦ ∑ i ∈ t, u i) s
  have hsv : (∑ i ∈ s, v i) ≤ ∑' i, v i := by
    rw [tsum_eq_iSup_sum]; exact le_iSup (fun t : Finset ι ↦ ∑ i ∈ t, v i) s
  exact hfin.trans (mul_le_mul' (ENNReal.rpow_le_rpow hsu hα0.le) (ENNReal.rpow_le_rpow hsv h1α.le))
private lemma exists_real_btwn_ereal {a b : EReal} (hab : a < b) :
    ∃ t : ℝ, a < (t : EReal) ∧ (t : EReal) < b := by
  induction a using EReal.rec with
  | bot =>
    induction b using EReal.rec with
    | bot => exact (lt_irrefl ⊥ hab).elim
    | coe y => exact ⟨y - 1, EReal.bot_lt_coe _, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    | top => exact ⟨0, EReal.bot_lt_coe 0, EReal.coe_lt_top 0⟩
  | coe x =>
    induction b using EReal.rec with
    | bot => exact (not_lt_bot hab).elim
    | coe y =>
      have hxy : x < y := EReal.coe_lt_coe_iff.mp hab
      exact ⟨(x + y) / 2, EReal.coe_lt_coe_iff.mpr (by linarith),
        EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    | top => exact ⟨x + 1, EReal.coe_lt_coe_iff.mpr (by linarith), EReal.coe_lt_top _⟩
  | top => exact (not_top_lt hab).elim

private lemma cutoff_sInf_eq_bot {f : ℝ → ℝ≥0∞} (hf : ∀ t, f t = 0) :
    sInf (((↑) : ℝ → EReal) '' {u : ℝ | f u = 0}) = ⊥ := by
  rw [eq_bot_iff]; refine le_of_not_gt fun hgt ↦ ?_
  obtain ⟨t, _, ht_lt⟩ := exists_real_btwn_ereal hgt
  exact ht_lt.not_ge (sInf_le ⟨t, hf t, rfl⟩)
private lemma cutoff_apply_eq_zero_of_sInf_lt {f : ℝ → ℝ≥0∞}
    (hcut : ∀ t s : ℝ, f t < ⊤ → t < s → f s = 0) {t : ℝ}
    (ht : sInf (((↑) : ℝ → EReal) '' {u : ℝ | f u = 0}) < (t : EReal)) : f t = 0 := by
  rw [sInf_lt_iff] at ht; obtain ⟨_, ⟨u, hu0, rfl⟩, hut⟩ := ht
  exact hcut u t (hu0 ▸ ENNReal.zero_lt_top) (EReal.coe_lt_coe_iff.mp hut)
private lemma cutoff_apply_eq_top_of_lt_sInf {f : ℝ → ℝ≥0∞}
    (hcut : ∀ t s : ℝ, f t < ⊤ → t < s → f s = 0) {t : ℝ}
    (ht : (t : EReal) < sInf (((↑) : ℝ → EReal) '' {u : ℝ | f u = 0})) : f t = ⊤ := by
  by_contra hne; obtain ⟨s, hts, hs_lt⟩ := exists_real_btwn_ereal ht
  have hs0 : f s = 0 := hcut t s (lt_top_iff_ne_top.mpr hne) (EReal.coe_lt_coe_iff.mp hts)
  exact hs_lt.not_ge (sInf_le ⟨s, hs0, rfl⟩)
private lemma cutoff_sInf_le_of_lt_top {f : ℝ → ℝ≥0∞}
    (hcut : ∀ t s : ℝ, f t < ⊤ → t < s → f s = 0) {t : ℝ} (ht : f t < ⊤) :
    sInf (((↑) : ℝ → EReal) '' {u : ℝ | f u = 0}) ≤ (t : EReal) :=
  le_of_not_gt fun hgt ↦ ht.ne (cutoff_apply_eq_top_of_lt_sInf hcut hgt)
private lemma cutoff_le_sInf_of_ne_zero {f : ℝ → ℝ≥0∞}
    (hcut : ∀ t s : ℝ, f t < ⊤ → t < s → f s = 0) {t : ℝ} (ht : f t ≠ 0) :
    (t : EReal) ≤ sInf (((↑) : ℝ → EReal) '' {u : ℝ | f u = 0}) :=
  le_of_not_gt fun hlt ↦ ht (cutoff_apply_eq_zero_of_sInf_lt hcut hlt)
private lemma eq_cutoff_sInf_of_dichotomy {f : ℝ → ℝ≥0∞} {d : EReal}
    (htop : ∀ t : ℝ, (t : EReal) < d → f t = ⊤)
    (hzero : ∀ t : ℝ, d < (t : EReal) → f t = 0) :
    d = sInf (((↑) : ℝ → EReal) '' {u : ℝ | f u = 0}) := by
  refine le_antisymm (le_of_not_gt fun hgt ↦ ?_) (le_of_not_gt fun hlt ↦ ?_)
  · obtain ⟨t, hlt_t, ht_lt⟩ := exists_real_btwn_ereal hgt
    have h0 : f t = 0 := by
      rw [sInf_lt_iff] at hlt_t; obtain ⟨_, ⟨u, hu0, rfl⟩, hut⟩ := hlt_t
      have htop_u : d ≤ (u : EReal) := le_of_not_gt fun hdu ↦ by simp [htop u hdu] at hu0
      exact hzero t (htop_u.trans_lt hut)
    exact ENNReal.top_ne_zero ((htop t ht_lt).symm.trans h0)
  · obtain ⟨t, hdt, ht_lt⟩ := exists_real_btwn_ereal hlt
    exact ht_lt.not_ge (sInf_le ⟨t, hzero t hdt, rfl⟩)

private lemma convexOn_toReal_of_convex_lt {k : ℕ} {S : Set (EuclideanSpace ℝ (Fin k))}
    {F : EuclideanSpace ℝ (Fin k) → EReal} (hS : Convex ℝ S)
    (hfin : ∀ q ∈ S, F q ≠ ⊤ ∧ F q ≠ ⊥)
    (hconv : ∀ p ∈ S, ∀ q ∈ S, ∀ a : ℝ, 0 < a → a < 1 → ∀ s t : ℝ,
      F p < (s : EReal) → F q < (t : EReal) →
        F (a • p + (1 - a) • q) ≤ ((a * s + (1 - a) * t : ℝ) : EReal)) :
    ConvexOn ℝ S (fun q ↦ (F q).toReal) := by
  refine ⟨hS, fun p hp q hq a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1; simp
  have hb_eq : b = 1 - a := by linarith
  have hz_mem : a • p + b • q ∈ S := hS hp hq ha hb hab
  have hFp_coe : ((F p).toReal : EReal) = F p := EReal.coe_toReal (hfin p hp).1 (hfin p hp).2
  have hFq_coe : ((F q).toReal : EReal) = F q := EReal.coe_toReal (hfin q hq).1 (hfin q hq).2
  have hFz_coe : ((F (a • p + b • q)).toReal : EReal) = F (a • p + b • q) :=
    EReal.coe_toReal (hfin _ hz_mem).1 (hfin _ hz_mem).2
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hp_lt : F p < (((F p).toReal + ε : ℝ) : EReal) := by
    conv_lhs => rw [← hFp_coe]
    exact EReal.coe_lt_coe_iff.mpr (by linarith)
  have hq_lt : F q < (((F q).toReal + ε : ℝ) : EReal) := by
    conv_lhs => rw [← hFq_coe]
    exact EReal.coe_lt_coe_iff.mpr (by linarith)
  have hle := hconv p hp q hq a ha_pos (by linarith)
    ((F p).toReal + ε) ((F q).toReal + ε) hp_lt hq_lt
  rw [← hb_eq, ← hFz_coe, EReal.coe_le_coe_iff] at hle
  calc (F (a • p + b • q)).toReal
      ≤ a * ((F p).toReal + ε) + b * ((F q).toReal + ε) := hle
    _ = a • (F p).toReal + b • (F q).toReal + (a + b) * ε := by simp [smul_eq_mul]; ring
    _ = a • (F p).toReal + b • (F q).toReal + ε := by rw [hab, one_mul]

/-! ### Ball Weight Specializations and Probability Support Bounds -/

section ProbabilitySupportBounds

variable {d k : ℕ} (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
  (ν : Measure (EuclideanSpace ℝ (Fin d)))

/-- At $q = 0$, the mixed ball weight reduces to $\nu(B(x, r))^t$. -/
@[simp, grind =] theorem mixedBallWeight_zero_q (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    mixedBallWeight μ ν 0 t x r = (ν (Metric.ball x r)) ^ t := by simp [mixedBallWeight_def]
/-- Along $q = a e_i$, the mixed ball weight equals $\mu_i(B(x, r))^a \nu(B(x, r))^t$. -/
theorem mixedBallWeight_single (i : Fin k) (a t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    mixedBallWeight μ ν (EuclideanSpace.single i a) t x r =
      (μ i (Metric.ball x r)) ^ a * (ν (Metric.ball x r)) ^ t := by
  rw [mixedBallWeight_def]; congr 1; rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro hi; exact (hi (Finset.mem_univ i)).elim
/-- At $e_i$, the mixed ball weight equals $\mu_i(B(x, r)) \nu(B(x, r))^t$. -/
theorem mixedBallWeight_basisVec (i : Fin k) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    mixedBallWeight μ ν (EuclideanSpace.single i (1 : ℝ)) t x r =
      μ i (Metric.ball x r) * (ν (Metric.ball x r)) ^ t := by
  rw [mixedBallWeight_single, ENNReal.rpow_one]

/-- For $q \ge 0$ and probability measures $\mu_j, \nu$, `mixedPackingPreAux` at $t = 1$ is
at most $1$ at every scale $\varepsilon$. -/
theorem mixedPackingPreAux_one_le_one_of_nonneg [∀ j, IsProbabilityMeasure (μ j)]
    [IsProbabilityMeasure ν] {q : EuclideanSpace ℝ (Fin k)} (hq : ∀ j, 0 ≤ q.ofLp j) (ε : ℝ)
    (E : Set (EuclideanSpace ℝ (Fin d))) : mixedPackingPreAux μ ν q 1 ε E ≤ 1 := by
  refine iSup₂_le fun S x ↦ iSup₂_le fun r hp ↦ (tsum_le_tsum fun i ↦ ?_).trans
    (tsum_ball_le_one_of_isCenteredPacking ν hp)
  rw [mixedBallWeight_def, ENNReal.rpow_one]
  have hprod : (∏ j : Fin k, (μ j (Metric.ball (x i) (r i))) ^ (q.ofLp j)) ≤ 1 :=
    Finset.prod_le_one fun j _ ↦ rpow_le_one_of_le_one_of_nonneg prob_le_one (hq j)
  exact (mul_le_mul' hprod le_rfl).trans_eq (one_mul _)
/-- For $q \ge 0$ and probability measures $\mu_j, \nu$, $\overline{\mathcal{P}}_\xi^{q, 1}(E) \le
1$. -/
theorem mixedPackingPre_one_le_one_of_nonneg [∀ j, IsProbabilityMeasure (μ j)]
    [IsProbabilityMeasure ν] {q : EuclideanSpace ℝ (Fin k)} (hq : ∀ j, 0 ≤ q.ofLp j)
    (E : Set (EuclideanSpace ℝ (Fin d))) : mixedPackingPre μ ν q 1 E ≤ 1 :=
  (mixedPackingPre_le_mixedPackingPreAux μ ν q 1 zero_lt_one E).trans
    (mixedPackingPreAux_one_le_one_of_nonneg μ ν hq 1 E)
/-- For $q \ge 0$ and probability measures $\mu_j, \nu$, $\mathcal{P}_\xi^{q, 1}(E) \le 1$. -/
theorem mixedPackingMeasure_one_le_one_of_nonneg [∀ j, IsProbabilityMeasure (μ j)]
    [IsProbabilityMeasure ν] {q : EuclideanSpace ℝ (Fin k)} (hq : ∀ j, 0 ≤ q.ofLp j)
    (E : Set (EuclideanSpace ℝ (Fin d))) : mixedPackingMeasure μ ν q 1 E ≤ 1 :=
  (mixedPackingMeasure_le_mixedPackingPre μ ν q 1 E).trans
    (mixedPackingPre_one_le_one_of_nonneg μ ν hq E)
/-- Besicovitch bound $\mathcal{H}_\xi^{q, 1}(E) \le \mathcal{N}_B$ for $q \ge 0$. -/
theorem mixedHausdorffMeasure_one_le_multiplicity [∀ j, IsProbabilityMeasure (μ j)]
    [IsProbabilityMeasure ν] {q : EuclideanSpace ℝ (Fin k)} (hq : ∀ j, 0 ≤ q.ofLp j)
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    mixedHausdorffMeasure μ ν q 1 E ≤
      (Besicovitch.multiplicity (EuclideanSpace ℝ (Fin d)) : ℝ≥0∞) :=
  (mixedHausdorffMeasure_le_multiplicity_mul_mixedPackingPre μ ν q 1 E).trans
    ((mul_le_mul' le_rfl (mixedPackingPre_one_le_one_of_nonneg μ ν hq E)).trans_eq (mul_one _))
/-- Nonemptiness of $\{t \in \mathbb{R} : \mathcal{H}_\xi^{q, t}(E) < \infty\}$ for $q \ge 0$. -/
theorem nonempty_mixedHausdorffMeasure_lt_top_of_nonneg [∀ j, IsProbabilityMeasure (μ j)]
    [IsProbabilityMeasure ν] {q : EuclideanSpace ℝ (Fin k)} (hq : ∀ j, 0 ≤ q.ofLp j)
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    {t : ℝ | mixedHausdorffMeasure μ ν q t E < ⊤}.Nonempty :=
  ⟨1, (mixedHausdorffMeasure_one_le_multiplicity μ ν hq E).trans_lt (ENNReal.natCast_lt_top _)⟩
/-- Nonemptiness of $\{t \in \mathbb{R} : \mathcal{P}_\xi^{q, t}(E) < \infty\}$ for $q \ge 0$. -/
theorem nonempty_mixedPackingMeasure_lt_top_of_nonneg [∀ j, IsProbabilityMeasure (μ j)]
    [IsProbabilityMeasure ν] {q : EuclideanSpace ℝ (Fin k)} (hq : ∀ j, 0 ≤ q.ofLp j)
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    {t : ℝ | mixedPackingMeasure μ ν q t E < ⊤}.Nonempty :=
  ⟨1, (mixedPackingMeasure_one_le_one_of_nonneg μ ν hq E).trans_lt ENNReal.one_lt_top⟩

/-- General-$q$ finiteness of `mixedPackingPre` under quasi-Ahlfors regularity of $\nu$ and
uniform local polynomial lower bounds on each component $\mu_j$ along $E$. -/
theorem exists_mixedPackingPre_lt_top_of_local_lower_bound [∀ j, IsProbabilityMeasure (μ j)]
    [IsProbabilityMeasure ν] {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α)
    (q : EuclideanSpace ℝ (Fin k)) {E : Set (EuclideanSpace ℝ (Fin d))}
    (hμ : ∀ j : Fin k, ∃ c : ℝ, 0 < c ∧ ∃ s : ℝ, 0 < s ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ E, ∀ r : ℝ, 0 < r → r < δ → ENNReal.ofReal (c * r ^ s) ≤ μ j (Metric.ball x r)) :
    ∃ t : ℝ, mixedPackingPre μ ν q t E < ⊤ := by
  classical
  obtain ⟨M, hM, δ₀, hδ₀, hball⟩ := hν.exists_bound_ball
  choose c hc s hs δ hδ hlow using hμ
  let negSet : Finset (Fin k) := Finset.univ.filter fun j ↦ q.ofLp j < 0
  let S : ℝ := ∑ j ∈ negSet, s j * (-q.ofLp j)
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun j hj ↦
    mul_nonneg (hs j).le (neg_nonneg.mpr (Finset.mem_filter.mp hj).2.le)
  have hα_pos : 0 < α := hν.alpha_pos
  let u : ℝ := S / α
  have hu_nonneg : 0 ≤ u := div_nonneg hS_nonneg hα_pos.le
  let t : ℝ := 1 + u
  let lδ : List ℝ := List.ofFn fun j : Fin k ↦ 2 * δ j
  let ε₀ : ℝ := lδ.foldr min δ₀
  have hε₀_pos : 0 < ε₀ := foldr_min_pos lδ hδ₀ fun y hy ↦ by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy; linarith [hδ j]
  have hε₀_le_δ₀ : ε₀ ≤ δ₀ := foldr_min_le_init lδ δ₀
  have hε₀_le_δ : ∀ j : Fin k, ε₀ ≤ 2 * δ j := fun j ↦
    foldr_min_le_of_mem lδ δ₀ (List.mem_ofFn.mpr ⟨j, rfl⟩)
  let Cμ : ℝ := ∏ j ∈ negSet, (c j) ^ (q.ofLp j)
  have hCμ_nonneg : 0 ≤ Cμ := Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (hc j).le _
  let Cν : ℝ := (M * (2 : ℝ) ^ α) ^ u
  have haux_le : mixedPackingPreAux μ ν q t ε₀ E ≤ ENNReal.ofReal (Cμ * Cν) := by
    refine iSup₂_le fun T x ↦ iSup₂_le fun r hp ↦ ?_
    have hball_weight : ∀ i : ↥T, mixedBallWeight μ ν q t (x i.1) (r i.1) ≤
        ENNReal.ofReal (Cμ * Cν) * ν (Metric.ball (x i.1) (r i.1)) := fun i ↦ by
      obtain ⟨hxi, hri_pos, h2ri⟩ := hp.1 i.1 i.2
      let B := Metric.ball (x i.1) (r i.1)
      rcases eq_or_ne (ν B) 0 with hν0 | hν_ne
      · have ht_pos : 0 < t := by dsimp [t]; linarith
        simp [mixedBallWeight_def, B, hν0, ENNReal.zero_rpow_of_pos ht_pos]
      · have hprod_le : (∏ j : Fin k, (μ j B) ^ (q.ofLp j)) ≤
            ENNReal.ofReal (Cμ * (r i.1) ^ (-S)) := by
          have hterm : ∀ j : Fin k, (μ j B) ^ (q.ofLp j) ≤
              if j ∈ negSet then ENNReal.ofReal ((c j) ^ (q.ofLp j) *
                (r i.1) ^ (-(s j * (-q.ofLp j)))) else 1 := fun j ↦ by
            by_cases hj : j ∈ negSet
            · rw [ite_eq_left hj]
              have hqj : q.ofLp j < 0 := (Finset.mem_filter.mp hj).2
              have hlow_j := hlow j (x i.1) hxi (r i.1) hri_pos (by linarith [h2ri, hε₀_le_δ j])
              have hcr_pos : 0 < c j * (r i.1) ^ (s j) :=
                mul_pos (hc j) (Real.rpow_pos_of_pos hri_pos _)
              refine (rpow_le_rpow_of_nonpos hqj.le hlow_j).trans_eq ?_
              rw [ENNReal.ofReal_rpow_of_pos hcr_pos, Real.mul_rpow (hc j).le
                (Real.rpow_nonneg hri_pos.le _), ← Real.rpow_mul hri_pos.le,
                show s j * q.ofLp j = -(s j * (-q.ofLp j)) by ring]
            · rw [ite_eq_right hj]
              exact rpow_le_one_of_le_one_of_nonneg prob_le_one (le_of_not_gt fun hlt ↦
                hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩))
          refine (Finset.prod_le_prod fun j _ ↦ hterm j).trans_eq ?_
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one,
            Finset.filter_mem_eq_inter, Finset.univ_inter]
          have hnonneg_fac : ∀ j ∈ negSet,
              0 ≤ (c j) ^ (q.ofLp j) * (r i.1) ^ (-(s j * (-q.ofLp j))) := fun j _ ↦
            mul_nonneg (Real.rpow_nonneg (hc j).le _) (Real.rpow_nonneg hri_pos.le _)
          rw [← ENNReal.ofReal_prod_of_nonneg hnonneg_fac, Finset.prod_mul_distrib]
          congr 1; rw [← Real.rpow_sum_of_pos hri_pos, ← Finset.sum_neg_distrib]
        have hν_top : ν B ≠ ⊤ := (prob_le_one.trans_lt ENNReal.one_lt_top).ne
        have hν_up : (ν B) ^ u ≤ ENNReal.ofReal (Cν * (r i.1) ^ S) := by
          have h2ri_pos : 0 < 2 * r i.1 := by positivity
          have hup := hball (x i.1) (r i.1) hri_pos (h2ri.trans_le hε₀_le_δ₀)
          have hrhs : ENNReal.ofReal M * ENNReal.ofReal (2 * r i.1) ^ α =
              ENNReal.ofReal ((M * (2 : ℝ) ^ α) * (r i.1) ^ α) := by
            rw [ENNReal.ofReal_rpow_of_pos h2ri_pos, Real.mul_rpow zero_le_two hri_pos.le,
              ← ENNReal.ofReal_mul hM.le, mul_assoc]
          rw [hrhs] at hup; refine (ENNReal.rpow_le_rpow hup hu_nonneg).trans_eq ?_
          have hbase_pos : 0 < (M * (2 : ℝ) ^ α) * (r i.1) ^ α :=
            mul_pos (mul_pos hM (Real.rpow_pos_of_pos zero_lt_two _))
              (Real.rpow_pos_of_pos hri_pos _)
          rw [ENNReal.ofReal_rpow_of_pos hbase_pos,
            Real.mul_rpow (by positivity) (Real.rpow_nonneg hri_pos.le _),
            ← Real.rpow_mul hri_pos.le, mul_div_cancel₀ S hα_pos.ne']
        rw [mixedBallWeight_def, show t = 1 + u from rfl, ENNReal.rpow_add 1 u hν_ne hν_top,
          ENNReal.rpow_one]
        have hr_cancel : Cμ * (r i.1) ^ (-S) * (Cν * (r i.1) ^ S) = Cμ * Cν := by
          have h1 : (r i.1) ^ (-S) * (r i.1) ^ S = 1 := by
            rw [← Real.rpow_add hri_pos, neg_add_cancel, Real.rpow_zero]
          calc Cμ * (r i.1) ^ (-S) * (Cν * (r i.1) ^ S)
              = Cμ * Cν * ((r i.1) ^ (-S) * (r i.1) ^ S) := by ring
            _ = Cμ * Cν := by rw [h1, mul_one]
        calc (∏ j : Fin k, (μ j B) ^ (q.ofLp j)) * (ν B * (ν B) ^ u)
            = ((∏ j : Fin k, (μ j B) ^ (q.ofLp j)) * (ν B) ^ u) * ν B := by ring
          _ ≤ (ENNReal.ofReal (Cμ * (r i.1) ^ (-S)) * ENNReal.ofReal (Cν * (r i.1) ^ S)) * ν B :=
              mul_le_mul' (mul_le_mul' hprod_le hν_up) le_rfl
          _ = ENNReal.ofReal (Cμ * Cν) * ν B := by
              rw [← ENNReal.ofReal_mul (mul_nonneg hCμ_nonneg (Real.rpow_nonneg hri_pos.le _)),
                hr_cancel]
    exact (tsum_le_tsum hball_weight).trans
      (ENNReal.tsum_mul_left.trans_le
        ((mul_le_mul' le_rfl (tsum_ball_le_one_of_isCenteredPacking ν hp)).trans_eq (mul_one _)))
  exact ⟨t, ((mixedPackingPre_le_mixedPackingPreAux μ ν q t hε₀_pos E).trans haux_le).trans_lt
    ENNReal.ofReal_lt_top⟩

/-- Nonemptiness of $\{t : \mathcal{H}_\xi^{q, t}(E) < \infty\}$ under local lower bounds on $\mu$.
-/
theorem nonempty_mixedHausdorffMeasure_lt_top_of_local_lower_bound
    [∀ j, IsProbabilityMeasure (μ j)] [IsProbabilityMeasure ν] {α : ℝ}
    (hν : IsQuasiAhlforsMeasure ν α) (q : EuclideanSpace ℝ (Fin k))
    {E : Set (EuclideanSpace ℝ (Fin d))}
    (hμ : ∀ j : Fin k, ∃ c : ℝ, 0 < c ∧ ∃ s : ℝ, 0 < s ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ E, ∀ r : ℝ, 0 < r → r < δ → ENNReal.ofReal (c * r ^ s) ≤ μ j (Metric.ball x r)) :
    {t : ℝ | mixedHausdorffMeasure μ ν q t E < ⊤}.Nonempty :=
  let ⟨t, ht⟩ := exists_mixedPackingPre_lt_top_of_local_lower_bound μ ν hν q hμ
  ⟨t, (mixedHausdorffMeasure_le_multiplicity_mul_mixedPackingPre μ ν q t E).trans_lt
    (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ht)⟩
/-- Nonemptiness of $\{t : \mathcal{P}_\xi^{q, t}(E) < \infty\}$ under local lower bounds on $\mu$.
-/
theorem nonempty_mixedPackingMeasure_lt_top_of_local_lower_bound
    [∀ j, IsProbabilityMeasure (μ j)] [IsProbabilityMeasure ν] {α : ℝ}
    (hν : IsQuasiAhlforsMeasure ν α) (q : EuclideanSpace ℝ (Fin k))
    {E : Set (EuclideanSpace ℝ (Fin d))}
    (hμ : ∀ j : Fin k, ∃ c : ℝ, 0 < c ∧ ∃ s : ℝ, 0 < s ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ E, ∀ r : ℝ, 0 < r → r < δ → ENNReal.ofReal (c * r ^ s) ≤ μ j (Metric.ball x r)) :
    {t : ℝ | mixedPackingMeasure μ ν q t E < ⊤}.Nonempty :=
  let ⟨t, ht⟩ := exists_mixedPackingPre_lt_top_of_local_lower_bound μ ν hν q hμ
  ⟨t, (mixedPackingMeasure_le_mixedPackingPre μ ν q t E).trans_lt ht⟩

/-- Nonemptiness of $\{t : \mathcal{H}_\xi^{q, t}(E) < \infty\}$ for Ahlfors components on
`commonSupport`. -/
theorem nonempty_mixedHausdorffMeasure_lt_top_of_isAhlforsMeasure
    [∀ j, IsProbabilityMeasure (μ j)] [IsProbabilityMeasure ν] {α : ℝ} {β : Fin k → ℝ}
    (hν : IsQuasiAhlforsMeasure ν α) (hμ : ∀ j, IsAhlforsMeasure (μ j) (β j))
    (q : EuclideanSpace ℝ (Fin k)) {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : E ⊆ commonSupport μ ν) : {t : ℝ | mixedHausdorffMeasure μ ν q t E < ⊤}.Nonempty :=
  nonempty_mixedHausdorffMeasure_lt_top_of_local_lower_bound μ ν hν q fun j ↦
    let ⟨hqa, c, hc, δ, hδ, hlow⟩ := hμ j
    ⟨c, hc, β j, hqa.alpha_pos, δ, hδ, fun x hx ↦ hlow x ((mem_commonSupport_iff.mp (hE hx)).1 j)⟩
/-- Nonemptiness of $\{t : \mathcal{P}_\xi^{q, t}(E) < \infty\}$ for Ahlfors components on
`commonSupport`. -/
theorem nonempty_mixedPackingMeasure_lt_top_of_isAhlforsMeasure
    [∀ j, IsProbabilityMeasure (μ j)] [IsProbabilityMeasure ν] {α : ℝ} {β : Fin k → ℝ}
    (hν : IsQuasiAhlforsMeasure ν α) (hμ : ∀ j, IsAhlforsMeasure (μ j) (β j))
    (q : EuclideanSpace ℝ (Fin k)) {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : E ⊆ commonSupport μ ν) : {t : ℝ | mixedPackingMeasure μ ν q t E < ⊤}.Nonempty :=
  nonempty_mixedPackingMeasure_lt_top_of_local_lower_bound μ ν hν q fun j ↦
    let ⟨hqa, c, hc, δ, hδ, hlow⟩ := hμ j
    ⟨c, hc, β j, hqa.alpha_pos, δ, hδ, fun x hx ↦ hlow x ((mem_commonSupport_iff.mp (hE hx)).1 j)⟩

/-- Lower bound $1 \le \overline{\mathcal{H}}_\xi^{0, t}(\mathrm{supp}(\nu))$ for $t \le 1$. -/
theorem one_le_mixedHausdorffPre_zero_support [IsProbabilityMeasure ν] {t : ℝ} (ht : t ≤ 1) :
    1 ≤ mixedHausdorffPre μ ν 0 t ν.support := by
  refine le_trans (le_iInf₂ fun S x ↦ le_iInf₂ fun r hc ↦ ?_)
    (mixedHausdorffPreAux_le_mixedHausdorffPre μ ν 0 t zero_lt_one ν.support)
  have : Countable ↥S := S.to_countable
  have hcov : ν.support ⊆ ⋃ i : ↥S, Metric.ball (x i.1) (r i.1) := fun z hz ↦
    let ⟨i, hi, hzi⟩ := mem_iUnion₂.mp (hc.2 hz); mem_iUnion.mpr ⟨⟨i, hi⟩, hzi⟩
  refine ((prob_measure_support ν).symm.le.trans
    ((measure_mono hcov).trans (measure_iUnion_le _))).trans (tsum_le_tsum fun i ↦ ?_)
  rw [mixedBallWeight_zero_q]
  simpa using rpow_anti_of_le_one (prob_le_one : ν (Metric.ball (x i.1) (r i.1)) ≤ 1) ht
/-- Lower bound $1 \le \mathcal{H}_\xi^{0, t}(\mathrm{supp}(\nu))$ for $t \le 1$. -/
theorem one_le_mixedHausdorffMeasure_zero_support [IsProbabilityMeasure ν] {t : ℝ} (ht : t ≤ 1) :
    1 ≤ mixedHausdorffMeasure μ ν 0 t ν.support :=
  (one_le_mixedHausdorffPre_zero_support μ ν ht).trans
    (mixedHausdorffPre_le_mixedHausdorffMeasure μ ν 0 t ν.support)
/-- Upper bound $\overline{\mathcal{P}}_\xi^{0, t}(E) \le 1$ for $1 \le t$. -/
theorem mixedPackingPre_zero_le_one [IsProbabilityMeasure ν] {t : ℝ} (ht : 1 ≤ t)
    (E : Set (EuclideanSpace ℝ (Fin d))) : mixedPackingPre μ ν 0 t E ≤ 1 := by
  refine (mixedPackingPre_le_mixedPackingPreAux μ ν 0 t zero_lt_one E).trans
    (iSup₂_le fun S x ↦ iSup₂_le fun r hp ↦ (tsum_le_tsum fun i ↦ ?_).trans
      (tsum_ball_le_one_of_isCenteredPacking ν hp))
  rw [mixedBallWeight_zero_q]
  simpa using rpow_anti_of_le_one (prob_le_one : ν (Metric.ball (x i.1) (r i.1)) ≤ 1) ht
/-- Upper bound $\mathcal{P}_\xi^{0, t}(E) \le 1$ for $1 \le t$. -/
theorem mixedPackingMeasure_zero_le_one [IsProbabilityMeasure ν] {t : ℝ} (ht : 1 ≤ t)
    (E : Set (EuclideanSpace ℝ (Fin d))) : mixedPackingMeasure μ ν 0 t E ≤ 1 :=
  (mixedPackingMeasure_le_mixedPackingPre μ ν 0 t E).trans (mixedPackingPre_zero_le_one μ ν ht E)

/-- Divergence $\mathcal{H}_\xi^{-e_i, t}(E) = \infty$ when $x_0 \in (S_\nu \setminus S_{\mu_i})
\cap E$. -/
theorem mixedHausdorffMeasure_neg_single_eq_top_of_notMem_support [IsProbabilityMeasure ν]
    {i : Fin k} {x₀ : EuclideanSpace ℝ (Fin d)} (hxν : x₀ ∈ ν.support)
    (hxμ : x₀ ∉ (μ i).support) {E : Set (EuclideanSpace ℝ (Fin d))} (hxE : x₀ ∈ E) (t : ℝ) :
    mixedHausdorffMeasure μ ν (EuclideanSpace.single i (-1 : ℝ)) t E = ⊤ := by
  obtain ⟨U, hUx, hU0⟩ := Measure.notMem_support_iff_exists.mp hxμ
  obtain ⟨δ, hδ, hball_U⟩ := Metric.mem_nhds_iff.mp hUx
  have hpre_top : mixedHausdorffPre μ ν (EuclideanSpace.single i (-1 : ℝ)) t {x₀} = ⊤ := by
    rw [eq_top_iff]; refine (le_iInf₂ fun S x ↦ le_iInf₂ fun r hc ↦ ?_).trans
      (mixedHausdorffPreAux_le_mixedHausdorffPre μ ν (EuclideanSpace.single i (-1 : ℝ)) t hδ {x₀})
    obtain ⟨m, hmS, _⟩ := mem_iUnion₂.mp (hc.2 (mem_singleton x₀))
    obtain ⟨hxm_eq, hrm_pos, h2rm⟩ := hc.1 m hmS
    have hμ0 : μ i (Metric.ball x₀ (r m)) = 0 :=
      measure_mono_null ((Metric.ball_subset_ball (by linarith)).trans hball_U) hU0
    have hν_pos : 0 < ν (Metric.ball x₀ (r m)) := measure_ball_pos_of_mem_support hxν hrm_pos
    have hν_top : ν (Metric.ball x₀ (r m)) ≠ ⊤ := (prob_le_one.trans_lt ENNReal.one_lt_top).ne
    have hν_rpow_ne : (ν (Metric.ball x₀ (r m))) ^ t ≠ 0 := fun h0 ↦
      (ENNReal.rpow_eq_zero_iff.mp h0).elim (fun h ↦ hν_pos.ne' h.1) (fun h ↦ hν_top h.1)
    have hw_top : mixedBallWeight μ ν (EuclideanSpace.single i (-1 : ℝ)) t (x m) (r m) = ⊤ := by
      rw [mem_singleton_iff.mp hxm_eq, mixedBallWeight_single, hμ0,
        ENNReal.zero_rpow_of_neg (by norm_num), ENNReal.top_mul hν_rpow_ne]
    exact hw_top ▸ le_tsum
      (fun j : ↥S ↦ mixedBallWeight μ ν (EuclideanSpace.single i (-1 : ℝ)) t (x j.1) (r j.1))
      ⟨m, hmS⟩
  rw [eq_top_iff]
  exact hpre_top.symm.le.trans ((mixedHausdorffPre_le_mixedHausdorffMeasure μ ν _ t {x₀}).trans
    (mixedHausdorffMeasure_mono μ ν _ t (singleton_subset_iff.mpr hxE)))
/-- Concrete $d = 1, k = 1$ probability/Ahlfors witness with
$\{t \in \mathbb{R} : \mathcal{H}_\xi^{-e_0, t}(S_\xi) < \infty\} = \emptyset$. -/
theorem empty_mixedHausdorffMeasure_lt_top_off_support :
    ∃ (μ : Fin 1 → Measure (EuclideanSpace ℝ (Fin 1))) (ν : Measure (EuclideanSpace ℝ (Fin 1))),
      (∀ j, IsProbabilityMeasure (μ j)) ∧ IsProbabilityMeasure ν ∧ IsAhlforsMeasure ν 1 ∧
      {t : ℝ | mixedHausdorffMeasure μ ν (EuclideanSpace.single 0 (-1 : ℝ)) t
        (jointSupport μ ν) < ⊤} = ∅ := by
  let ν₀ := volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))
  have hprob_ν : IsProbabilityMeasure ν₀ := isProbabilityMeasure_volume_restrict_closedBall
  obtain ⟨x₀, hx₀⟩ : ν₀.support.Nonempty := nonempty_iff_ne_empty.mpr fun h ↦ by
    have h1 := prob_measure_support ν₀; simp [h] at h1
  let y₀ : EuclideanSpace ℝ (Fin 1) := x₀ + EuclideanSpace.single 0 2
  let μ₀ : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac y₀
  have hx₀_notin : x₀ ∉ μ₀.support := Measure.notMem_support_iff_exists.mpr
    ⟨Metric.ball x₀ 1, Metric.ball_mem_nhds x₀ zero_lt_one, by
      have hy_not : y₀ ∉ Metric.ball x₀ 1 := by
        rw [Metric.mem_ball, dist_eq_norm, show y₀ - x₀ = EuclideanSpace.single 0 2 by simp [y₀],
          EuclideanSpace.norm_eq]; simp
      simp [μ₀, hy_not]⟩
  refine ⟨fun _ ↦ μ₀, ν₀, fun _ ↦ inferInstance, hprob_ν,
    isAhlforsMeasure_volume_restrict_closedBall, eq_empty_iff_forall_notMem.mpr fun t ht ↦ ?_⟩
  exact ht.ne (mixedHausdorffMeasure_neg_single_eq_top_of_notMem_support (fun _ : Fin 1 ↦ μ₀) ν₀
    (i := 0) (E := jointSupport (fun _ : Fin 1 ↦ μ₀) ν₀) hx₀ hx₀_notin (Or.inr hx₀) t)

end ProbabilitySupportBounds

/-! ### Cutoff Dichotomies and Mixed Multifractal Dimensions -/

section CutoffsAndDimensions

variable {d k : ℕ} (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
  (ν : Measure (EuclideanSpace ℝ (Fin d))) (q : EuclideanSpace ℝ (Fin k))

private lemma exists_mixedBallWeight_scale_bound {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α) :
    ∃ M > 0, ∃ δ > 0, ∀ {t s ε : ℝ}, t < s → 0 < ε → ε ≤ δ →
      ∀ x : EuclideanSpace ℝ (Fin d), ∀ r : ℝ, 0 < r → 2 * r < ε →
        mixedBallWeight μ ν q s x r ≤
          ENNReal.ofReal (M ^ (s - t) * ε ^ (α * (s - t))) * mixedBallWeight μ ν q t x r := by
  obtain ⟨M, hM, δ, hδ, hball⟩ := hν.exists_bound_ball
  have hα : 0 < α := hν.alpha_pos
  refine ⟨M, hM, δ, hδ, fun {t s ε} hts hε hεδ x r hr h2r ↦ ?_⟩
  let P : ℝ≥0∞ := ∏ j : Fin k, (μ j (Metric.ball x r)) ^ (q.ofLp j)
  let v : ℝ≥0∞ := ν (Metric.ball x r)
  have hst : 0 < s - t := sub_pos.mpr hts
  have hc_ne : ENNReal.ofReal (M ^ (s - t) * ε ^ (α * (s - t))) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr
      (mul_pos (Real.rpow_pos_of_pos hM _) (Real.rpow_pos_of_pos hε _))).ne'
  rcases eq_or_ne P 0 with hP0 | hP_ne
  · simp [mixedBallWeight_def, P, hP0]
  rcases eq_or_ne v 0 with hv0 | hv_ne
  · rcases lt_or_ge 0 s with hs_pos | hs_nonpos
    · simp [mixedBallWeight_def, v, hv0, ENNReal.zero_rpow_of_pos hs_pos]
    · have hwt_top : mixedBallWeight μ ν q t x r = ⊤ := by
        rw [mixedBallWeight_def]; change P * v ^ t = ⊤
        rw [hv0, ENNReal.zero_rpow_of_neg (hts.trans_le hs_nonpos), ENNReal.mul_top hP_ne]
      rw [hwt_top, ENNReal.mul_top hc_ne]; exact le_top
  · have hv_le : v ≤ ENNReal.ofReal (M * ε ^ α) := by
      calc v ≤ ENNReal.ofReal M * ENNReal.ofReal (2 * r) ^ α := hball x r hr (h2r.trans_le hεδ)
        _ ≤ ENNReal.ofReal M * ENNReal.ofReal ε ^ α :=
            mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h2r.le) hα.le)
        _ = ENNReal.ofReal (M * ε ^ α) := by
            rw [ENNReal.ofReal_rpow_of_pos hε, ← ENNReal.ofReal_mul hM.le]
    have hv_top : v ≠ ⊤ := (hv_le.trans_lt ENNReal.ofReal_lt_top).ne
    have hv_pow : v ^ (s - t) ≤ ENNReal.ofReal (M ^ (s - t) * ε ^ (α * (s - t))) := by
      refine (ENNReal.rpow_le_rpow hv_le hst.le).trans_eq ?_
      rw [ENNReal.ofReal_rpow_of_pos (mul_pos hM (Real.rpow_pos_of_pos hε _)),
        Real.mul_rpow hM.le (Real.rpow_nonneg hε.le _), ← Real.rpow_mul hε.le]
    have hv_s : v ^ s = v ^ t * v ^ (s - t) := by
      conv_lhs => rw [show s = t + (s - t) from (add_sub_cancel t s).symm]
      exact ENNReal.rpow_add t (s - t) hv_ne hv_top
    rw [mixedBallWeight_def, mixedBallWeight_def]
    change P * v ^ s ≤ ENNReal.ofReal (M ^ (s - t) * ε ^ (α * (s - t))) * (P * v ^ t)
    rw [hv_s]
    exact (by ring : P * (v ^ t * v ^ (s - t)) = v ^ (s - t) * (P * v ^ t)).le.trans
      (mul_le_mul' hv_pow le_rfl)

private lemma eq_zero_of_forall_scale_rpow_bound {X A : ℝ≥0∞} (hA : A < ⊤)
    (M β δ : ℝ) (hM : 0 < M) (hβ : 0 < β) (hδ : 0 < δ)
    (hle : ∀ ε : ℝ, 0 < ε → ε ≤ δ → X ≤ ENNReal.ofReal (M * ε ^ β) * A) : X = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_) zero_le; rw [zero_add]
  let K : ℝ := M * (A.toReal + 1)
  have hK_pos : 0 < K := mul_pos hM (by positivity)
  let c : ℝ := ((η : ℝ) / (2 * K)) ^ (1 / β)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (div_pos (NNReal.coe_pos.mpr hη) (by positivity)) _
  let ε : ℝ := min δ (c / 2)
  have hε_pos : 0 < ε := lt_min hδ (half_pos hc_pos)
  have hε_lt_c : ε < c := (min_le_right _ _).trans_lt (half_lt_self hc_pos)
  have hc_pow : c ^ β = (η : ℝ) / (2 * K) := by
    dsimp [c]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ.ne', Real.rpow_one]
  have hε_pow_lt : M * ε ^ β * (A.toReal + 1) < (η : ℝ) := by
    have h1 : ε ^ β < (η : ℝ) / (2 * K) := hc_pow ▸ Real.rpow_lt_rpow hε_pos.le hε_lt_c hβ
    have h2 : K * (ε ^ β) < K * ((η : ℝ) / (2 * K)) := mul_lt_mul_of_pos_left h1 hK_pos
    have h3 : K * ((η : ℝ) / (2 * K)) = (η : ℝ) / 2 := by field_simp [hK_pos.ne']
    have h4 : M * ε ^ β * (A.toReal + 1) = K * ε ^ β := by dsimp [K]; ring
    linarith [NNReal.coe_pos.mpr hη]
  calc X ≤ ENNReal.ofReal (M * ε ^ β) * ENNReal.ofReal A.toReal := by
        simpa [ENNReal.ofReal_toReal hA.ne] using hle ε hε_pos (min_le_left _ _)
    _ ≤ ENNReal.ofReal (M * ε ^ β) * ENNReal.ofReal (A.toReal + 1) :=
        mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (by linarith))
    _ = ENNReal.ofReal (M * ε ^ β * (A.toReal + 1)) := (ENNReal.ofReal_mul (by positivity)).symm
    _ ≤ (η : ℝ≥0∞) := (ENNReal.ofReal_le_ofReal hε_pow_lt.le).trans_eq ENNReal.ofReal_coe_nnreal

/-- Cutoff vanishing for `mixedHausdorffPre` when $\overline{\mathcal{H}}_\xi^{q, t}(E) < \infty$
and $t < s$. -/
theorem mixedHausdorffPre_eq_zero_of_lt {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α)
    {t s : ℝ} {E : Set (EuclideanSpace ℝ (Fin d))}
    (hfin : mixedHausdorffPre μ ν q t E < ⊤) (hts : t < s) :
    mixedHausdorffPre μ ν q s E = 0 := by
  obtain ⟨M, hM, δ, hδ, hscale⟩ := exists_mixedBallWeight_scale_bound μ ν q hν
  have hst : 0 < s - t := sub_pos.mpr hts
  refine le_antisymm (iSup₂_le fun ε₁ hε₁ ↦ ?_) zero_le
  refine (eq_zero_of_forall_scale_rpow_bound hfin (M ^ (s - t)) (α * (s - t)) (min ε₁ δ)
    (Real.rpow_pos_of_pos hM _) (mul_pos hν.alpha_pos hst) (lt_min hε₁ hδ) fun ε hε hε_le ↦ ?_).le
  let c : ℝ := M ^ (s - t) * ε ^ (α * (s - t))
  have hc_pos : 0 < c := mul_pos (Real.rpow_pos_of_pos hM _) (Real.rpow_pos_of_pos hε _)
  have hinv : ENNReal.ofReal c⁻¹ * mixedHausdorffPreAux μ ν q s ε E ≤
      mixedHausdorffPreAux μ ν q t ε E := by
    conv_rhs => rw [mixedHausdorffPreAux_def]
    refine le_iInf₂ fun S x ↦ le_iInf₂ fun r hc_cov ↦ ?_
    have hsum_le : (∑' i : S, mixedBallWeight μ ν q s (x i) (r i)) ≤
        ENNReal.ofReal c * ∑' i : S, mixedBallWeight μ ν q t (x i) (r i) := by
      rw [← ENNReal.tsum_mul_left]
      exact tsum_le_tsum fun i ↦ hscale hts hε (hε_le.trans (min_le_right _ _))
        (x i) (r i) (hc_cov.1 i.1 i.2).2.1 (hc_cov.1 i.1 i.2).2.2
    have h1 : ENNReal.ofReal c⁻¹ * mixedHausdorffPreAux μ ν q s ε E ≤
        ENNReal.ofReal c⁻¹ * (ENNReal.ofReal c * ∑' i : S, mixedBallWeight μ ν q t (x i) (r i)) :=
      mul_le_mul' le_rfl (((iInf₂_le S x).trans (iInf₂_le r hc_cov)).trans hsum_le)
    rwa [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le), inv_mul_cancel₀ hc_pos.ne',
      ENNReal.ofReal_one, one_mul] at h1
  have hmid : mixedHausdorffPreAux μ ν q s ε E ≤
      ENNReal.ofReal c * mixedHausdorffPreAux μ ν q t ε E := by
    calc mixedHausdorffPreAux μ ν q s ε E
        = ENNReal.ofReal (c * c⁻¹) * mixedHausdorffPreAux μ ν q s ε E := by
          rw [mul_inv_cancel₀ hc_pos.ne', ENNReal.ofReal_one, one_mul]
      _ = ENNReal.ofReal c * (ENNReal.ofReal c⁻¹ * mixedHausdorffPreAux μ ν q s ε E) := by
          rw [ENNReal.ofReal_mul hc_pos.le, mul_assoc]
      _ ≤ ENNReal.ofReal c * mixedHausdorffPreAux μ ν q t ε E := mul_le_mul' le_rfl hinv
  exact (mixedHausdorffPreAux_anti_eps μ ν q s (hε_le.trans (min_le_left _ _)) E).trans
    (hmid.trans (mul_le_mul' le_rfl (mixedHausdorffPreAux_le_mixedHausdorffPre μ ν q t hε E)))

/-- Cutoff vanishing for `mixedHausdorffMeasure` when $\mathcal{H}_\xi^{q, t}(E) < \infty$ and
$t < s$. -/
theorem mixedHausdorffMeasure_eq_zero_of_lt {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α)
    {t s : ℝ} {E : Set (EuclideanSpace ℝ (Fin d))}
    (hfin : mixedHausdorffMeasure μ ν q t E < ⊤) (hts : t < s) :
    mixedHausdorffMeasure μ ν q s E = 0 :=
  le_antisymm (iSup₂_le fun F hFE ↦ (mixedHausdorffPre_eq_zero_of_lt μ ν q hν
    (((mixedHausdorffPre_le_mixedHausdorffMeasure μ ν q t F).trans
      (mixedHausdorffMeasure_mono μ ν q t hFE)).trans_lt hfin) hts).le) zero_le
/-- Cutoff divergence for `mixedHausdorffMeasure` when $0 < \mathcal{H}_\xi^{q, t}(E)$ and $s < t$.
-/
theorem mixedHausdorffMeasure_eq_top_of_pos {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α)
    {t s : ℝ} {E : Set (EuclideanSpace ℝ (Fin d))}
    (hpos : 0 < mixedHausdorffMeasure μ ν q t E) (hst : s < t) :
    mixedHausdorffMeasure μ ν q s E = ⊤ :=
  by_contra fun hne ↦
    hpos.ne' (mixedHausdorffMeasure_eq_zero_of_lt μ ν q hν (lt_top_iff_ne_top.mpr hne) hst)

/-- Cutoff vanishing for `mixedPackingPre` when $\overline{\mathcal{P}}_\xi^{q, t}(E) < \infty$ and
$t < s$. -/
theorem mixedPackingPre_eq_zero_of_lt {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α)
    {t s : ℝ} {E : Set (EuclideanSpace ℝ (Fin d))}
    (hfin : mixedPackingPre μ ν q t E < ⊤) (hts : t < s) :
    mixedPackingPre μ ν q s E = 0 := by
  obtain ⟨M, hM, δ, hδ, hscale⟩ := exists_mixedBallWeight_scale_bound μ ν q hν
  have hst : 0 < s - t := sub_pos.mpr hts
  rw [mixedPackingPre_def, iInf_lt_iff] at hfin
  obtain ⟨ε₀, hfin⟩ := hfin; rw [iInf_lt_iff] at hfin; obtain ⟨hε₀, hA_lt⟩ := hfin
  refine eq_zero_of_forall_scale_rpow_bound hA_lt (M ^ (s - t)) (α * (s - t)) (min ε₀ δ)
    (Real.rpow_pos_of_pos hM _) (mul_pos hν.alpha_pos hst) (lt_min hε₀ hδ) fun ε hε hε_le ↦ ?_
  have hmid : mixedPackingPreAux μ ν q s ε E ≤
      ENNReal.ofReal (M ^ (s - t) * ε ^ (α * (s - t))) * mixedPackingPreAux μ ν q t ε E := by
    refine iSup₂_le fun S x ↦ iSup₂_le fun r hp ↦ ?_
    have hsum_le : (∑' i : S, mixedBallWeight μ ν q s (x i) (r i)) ≤
        ENNReal.ofReal (M ^ (s - t) * ε ^ (α * (s - t))) *
          ∑' i : S, mixedBallWeight μ ν q t (x i) (r i) := by
      rw [← ENNReal.tsum_mul_left]
      exact tsum_le_tsum fun i ↦ hscale hts hε (hε_le.trans (min_le_right _ _))
        (x i) (r i) (hp.1 i.1 i.2).2.1 (hp.1 i.1 i.2).2.2
    exact hsum_le.trans (mul_le_mul' le_rfl (le_iSup₂_of_le S x (le_iSup₂_of_le r hp le_rfl)))
  exact (mixedPackingPre_le_mixedPackingPreAux μ ν q s hε E).trans
    (hmid.trans (mul_le_mul' le_rfl
      (mixedPackingPreAux_mono_eps μ ν q t (hε_le.trans (min_le_left _ _)) E)))
/-- Cutoff divergence for `mixedPackingPre` when $0 < \overline{\mathcal{P}}_\xi^{q, t}(E)$ and
$s < t$. -/
theorem mixedPackingPre_eq_top_of_pos {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α)
    {t s : ℝ} {E : Set (EuclideanSpace ℝ (Fin d))}
    (hpos : 0 < mixedPackingPre μ ν q t E) (hst : s < t) :
    mixedPackingPre μ ν q s E = ⊤ :=
  by_contra fun hne ↦
    hpos.ne' (mixedPackingPre_eq_zero_of_lt μ ν q hν (lt_top_iff_ne_top.mpr hne) hst)

/-- Cutoff vanishing for `mixedPackingMeasure` when $\mathcal{P}_\xi^{q, t}(E) < \infty$ and
$t < s$. -/
theorem mixedPackingMeasure_eq_zero_of_lt {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α)
    {t s : ℝ} {E : Set (EuclideanSpace ℝ (Fin d))}
    (hfin : mixedPackingMeasure μ ν q t E < ⊤) (hts : t < s) :
    mixedPackingMeasure μ ν q s E = 0 := by
  rw [mixedPackingMeasure_def, iInf_lt_iff] at hfin
  obtain ⟨u, hfin⟩ := hfin; rw [iInf_lt_iff] at hfin; obtain ⟨hEu, hsum_lt⟩ := hfin
  refine le_antisymm ((mixedPackingMeasure_le_tsum_of_subset_iUnion μ ν q s hEu).trans ?_) zero_le
  have hzero : ∀ n : ℕ, mixedPackingMeasure μ ν q s (u n) = 0 := fun n ↦
    le_antisymm ((mixedPackingMeasure_le_mixedPackingPre μ ν q s (u n)).trans_eq
      (mixedPackingPre_eq_zero_of_lt μ ν q hν
        ((le_tsum (fun m ↦ mixedPackingPre μ ν q t (u m)) n).trans_lt hsum_lt) hts)) zero_le
  simp [hzero]
/-- Cutoff divergence for `mixedPackingMeasure` when $0 < \mathcal{P}_\xi^{q, t}(E)$ and $s < t$. -/
theorem mixedPackingMeasure_eq_top_of_pos {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α)
    {t s : ℝ} {E : Set (EuclideanSpace ℝ (Fin d))}
    (hpos : 0 < mixedPackingMeasure μ ν q t E) (hst : s < t) :
    mixedPackingMeasure μ ν q s E = ⊤ :=
  by_contra fun hne ↦
    hpos.ne' (mixedPackingMeasure_eq_zero_of_lt μ ν q hν (lt_top_iff_ne_top.mpr hne) hst)

/-- Mixed multifractal Hausdorff dimension $b_\xi(E, q)$ in `EReal`. -/
noncomputable def mixedHausdorffDim (E : Set (EuclideanSpace ℝ (Fin d))) : EReal :=
  sInf ((↑) '' {t : ℝ | mixedHausdorffMeasure μ ν q t E = 0})
/-- Definitional unfolding of `mixedHausdorffDim`. -/
theorem mixedHausdorffDim_def (E : Set (EuclideanSpace ℝ (Fin d))) :
    mixedHausdorffDim μ ν q E = sInf ((↑) '' {t : ℝ | mixedHausdorffMeasure μ ν q t E = 0}) := rfl
/-- Mixed multifractal packing dimension $B_\xi(E, q)$ in `EReal`. -/
noncomputable def mixedPackingDim (E : Set (EuclideanSpace ℝ (Fin d))) : EReal :=
  sInf ((↑) '' {t : ℝ | mixedPackingMeasure μ ν q t E = 0})
/-- Definitional unfolding of `mixedPackingDim`. -/
theorem mixedPackingDim_def (E : Set (EuclideanSpace ℝ (Fin d))) :
    mixedPackingDim μ ν q E = sInf ((↑) '' {t : ℝ | mixedPackingMeasure μ ν q t E = 0}) := rfl
/-- Mixed multifractal logarithmic index $\Delta_\xi(E, q)$ in `EReal`. -/
noncomputable def mixedPackingPreDim (E : Set (EuclideanSpace ℝ (Fin d))) : EReal :=
  sInf ((↑) '' {t : ℝ | mixedPackingPre μ ν q t E = 0})
/-- Definitional unfolding of `mixedPackingPreDim`. -/
theorem mixedPackingPreDim_def (E : Set (EuclideanSpace ℝ (Fin d))) :
    mixedPackingPreDim μ ν q E = sInf ((↑) '' {t : ℝ | mixedPackingPre μ ν q t E = 0}) := rfl
/-- The empty set has mixed Hausdorff dimension $-\infty$ (`⊥`). -/
@[simp, grind =] theorem mixedHausdorffDim_empty :
    mixedHausdorffDim μ ν q (∅ : Set (EuclideanSpace ℝ (Fin d))) = ⊥ :=
  cutoff_sInf_eq_bot fun t ↦ mixedHausdorffMeasure_empty μ ν q t
/-- The empty set has mixed packing dimension $-\infty$ (`⊥`). -/
@[simp, grind =] theorem mixedPackingDim_empty :
    mixedPackingDim μ ν q (∅ : Set (EuclideanSpace ℝ (Fin d))) = ⊥ :=
  cutoff_sInf_eq_bot fun t ↦ mixedPackingMeasure_empty μ ν q t
/-- The empty set has mixed packing pre-dimension $-\infty$ (`⊥`). -/
@[simp, grind =] theorem mixedPackingPreDim_empty :
    mixedPackingPreDim μ ν q (∅ : Set (EuclideanSpace ℝ (Fin d))) = ⊥ :=
  cutoff_sInf_eq_bot fun t ↦ mixedPackingPre_empty μ ν q t
/-- The $\nu$-gauge Hausdorff dimension $\dim_\nu(E) := \dim_{(\emptyset, \nu)}^0(E)$. -/
noncomputable def nuHausdorffDim (E : Set (EuclideanSpace ℝ (Fin d))) : EReal :=
  mixedHausdorffDim Fin.elim0 ν 0 E
/-- Definitional unfolding of `nuHausdorffDim`. -/
theorem nuHausdorffDim_def (E : Set (EuclideanSpace ℝ (Fin d))) :
    nuHausdorffDim ν E = mixedHausdorffDim Fin.elim0 ν 0 E := rfl
/-- The $\nu$-gauge packing dimension $\mathrm{Dim}_\nu(E)$. -/
noncomputable def nuPackingDim (E : Set (EuclideanSpace ℝ (Fin d))) : EReal :=
  mixedPackingDim Fin.elim0 ν 0 E
/-- Definitional unfolding of `nuPackingDim`. -/
theorem nuPackingDim_def (E : Set (EuclideanSpace ℝ (Fin d))) :
    nuPackingDim ν E = mixedPackingDim Fin.elim0 ν 0 E := rfl
/-- The $\nu$-gauge packing pre-dimension $\Delta_\nu(E)$. -/
noncomputable def nuPackingPreDim (E : Set (EuclideanSpace ℝ (Fin d))) : EReal :=
  mixedPackingPreDim Fin.elim0 ν 0 E
/-- Definitional unfolding of `nuPackingPreDim`. -/
theorem nuPackingPreDim_def (E : Set (EuclideanSpace ℝ (Fin d))) :
    nuPackingPreDim ν E = mixedPackingPreDim Fin.elim0 ν 0 E := rfl

private lemma mixedDims_congr_weight {k' : ℕ}
    {μ' : Fin k' → Measure (EuclideanSpace ℝ (Fin d))} {q' : EuclideanSpace ℝ (Fin k')}
    (hw : ∀ t x r, mixedBallWeight μ ν q t x r = mixedBallWeight μ' ν q' t x r)
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    mixedHausdorffDim μ ν q E = mixedHausdorffDim μ' ν q' E ∧
    mixedPackingDim μ ν q E = mixedPackingDim μ' ν q' E ∧
    mixedPackingPreDim μ ν q E = mixedPackingPreDim μ' ν q' E := by
  have hHAux : ∀ t ε F, mixedHausdorffPreAux μ ν q t ε F = mixedHausdorffPreAux μ' ν q' t ε F :=
    fun t _ _ ↦ by simp only [mixedHausdorffPreAux_def, hw t]
  have hHPre : ∀ t F, mixedHausdorffPre μ ν q t F = mixedHausdorffPre μ' ν q' t F :=
    fun t _ ↦ by simp only [mixedHausdorffPre_def, hHAux t]
  have hH : ∀ t, mixedHausdorffMeasure μ ν q t E = mixedHausdorffMeasure μ' ν q' t E :=
    fun t ↦ by simp only [mixedHausdorffMeasure_def, hHPre t]
  have hPAux : ∀ t ε F, mixedPackingPreAux μ ν q t ε F = mixedPackingPreAux μ' ν q' t ε F :=
    fun t _ _ ↦ by simp only [mixedPackingPreAux_def, hw t]
  have hPPre : ∀ t F, mixedPackingPre μ ν q t F = mixedPackingPre μ' ν q' t F :=
    fun t _ ↦ by simp only [mixedPackingPre_def, hPAux t]
  have hP : ∀ t, mixedPackingMeasure μ ν q t E = mixedPackingMeasure μ' ν q' t E :=
    fun t ↦ by simp only [mixedPackingMeasure_def, hPPre t]
  exact ⟨by simp only [mixedHausdorffDim_def, hH], by simp only [mixedPackingDim_def, hP],
    by simp only [mixedPackingPreDim_def, hPPre]⟩

/-- At $q = 0$, `mixedHausdorffDim` reduces to `nuHausdorffDim` independently of $\mu$. -/
@[simp, grind =] theorem mixedHausdorffDim_zero_q (E : Set (EuclideanSpace ℝ (Fin d))) :
    mixedHausdorffDim μ ν 0 E = nuHausdorffDim ν E :=
  (mixedDims_congr_weight μ ν 0 (fun _ _ _ ↦ by simp) E).1
/-- At $q = 0$, `mixedPackingDim` reduces to `nuPackingDim` independently of $\mu$. -/
@[simp, grind =] theorem mixedPackingDim_zero_q (E : Set (EuclideanSpace ℝ (Fin d))) :
    mixedPackingDim μ ν 0 E = nuPackingDim ν E :=
  (mixedDims_congr_weight μ ν 0 (fun _ _ _ ↦ by simp) E).2.1
/-- At $q = 0$, `mixedPackingPreDim` reduces to `nuPackingPreDim` independently of $\mu$. -/
@[simp, grind =] theorem mixedPackingPreDim_zero_q (E : Set (EuclideanSpace ℝ (Fin d))) :
    mixedPackingPreDim μ ν 0 E = nuPackingPreDim ν E :=
  (mixedDims_congr_weight μ ν 0 (fun _ _ _ ↦ by simp) E).2.2
/-- Single-measure slice reduction for `mixedHausdorffDim` at $q = a e_i$. -/
theorem mixedHausdorffDim_single (i : Fin k) (a : ℝ) (E : Set (EuclideanSpace ℝ (Fin d))) :
    mixedHausdorffDim μ ν (EuclideanSpace.single i a) E =
      mixedHausdorffDim (fun _ : Fin 1 ↦ μ i) ν (EuclideanSpace.single 0 a) E :=
  (mixedDims_congr_weight μ ν _ (fun _ _ _ ↦ by rw [mixedBallWeight_single, mixedBallWeight_single])
    E).1
/-- Single-measure slice reduction for `mixedPackingDim` at $q = a e_i$. -/
theorem mixedPackingDim_single (i : Fin k) (a : ℝ) (E : Set (EuclideanSpace ℝ (Fin d))) :
    mixedPackingDim μ ν (EuclideanSpace.single i a) E =
      mixedPackingDim (fun _ : Fin 1 ↦ μ i) ν (EuclideanSpace.single 0 a) E :=
  (mixedDims_congr_weight μ ν _ (fun _ _ _ ↦ by rw [mixedBallWeight_single, mixedBallWeight_single])
    E).2.1
/-- Single-measure slice reduction for `mixedPackingPreDim` at $q = a e_i$. -/
theorem mixedPackingPreDim_single (i : Fin k) (a : ℝ) (E : Set (EuclideanSpace ℝ (Fin d))) :
    mixedPackingPreDim μ ν (EuclideanSpace.single i a) E =
      mixedPackingPreDim (fun _ : Fin 1 ↦ μ i) ν (EuclideanSpace.single 0 a) E :=
  (mixedDims_congr_weight μ ν _ (fun _ _ _ ↦ by rw [mixedBallWeight_single, mixedBallWeight_single])
    E).2.2
/-- Below `mixedHausdorffDim`, the mixed Hausdorff measure equals $\infty$. -/
theorem mixedHausdorffMeasure_eq_top_of_lt_mixedHausdorffDim {α : ℝ}
    (hν : IsQuasiAhlforsMeasure ν α) {t : ℝ} {E : Set (EuclideanSpace ℝ (Fin d))}
    (ht : (t : EReal) < mixedHausdorffDim μ ν q E) : mixedHausdorffMeasure μ ν q t E = ⊤ :=
  cutoff_apply_eq_top_of_lt_sInf (fun _ _ ↦ mixedHausdorffMeasure_eq_zero_of_lt μ ν q hν) ht
/-- Above `mixedHausdorffDim`, the mixed Hausdorff measure vanishes. -/
theorem mixedHausdorffMeasure_eq_zero_of_mixedHausdorffDim_lt {α : ℝ}
    (hν : IsQuasiAhlforsMeasure ν α) {t : ℝ} {E : Set (EuclideanSpace ℝ (Fin d))}
    (ht : mixedHausdorffDim μ ν q E < (t : EReal)) : mixedHausdorffMeasure μ ν q t E = 0 :=
  cutoff_apply_eq_zero_of_sInf_lt (fun _ _ ↦ mixedHausdorffMeasure_eq_zero_of_lt μ ν q hν) ht
/-- Finite mixed Hausdorff measure at exponent $t$ bounds `mixedHausdorffDim` above by $t$. -/
theorem mixedHausdorffDim_le_of_mixedHausdorffMeasure_lt_top {α : ℝ}
    (hν : IsQuasiAhlforsMeasure ν α) {t : ℝ} {E : Set (EuclideanSpace ℝ (Fin d))}
    (ht : mixedHausdorffMeasure μ ν q t E < ⊤) : mixedHausdorffDim μ ν q E ≤ (t : EReal) :=
  cutoff_sInf_le_of_lt_top (fun _ _ ↦ mixedHausdorffMeasure_eq_zero_of_lt μ ν q hν) ht
/-- Nonzero mixed Hausdorff measure at exponent $t$ bounds `mixedHausdorffDim` below by $t$. -/
theorem le_mixedHausdorffDim_of_mixedHausdorffMeasure_ne_zero {α : ℝ}
    (hν : IsQuasiAhlforsMeasure ν α) {t : ℝ} {E : Set (EuclideanSpace ℝ (Fin d))}
    (ht : mixedHausdorffMeasure μ ν q t E ≠ 0) : (t : EReal) ≤ mixedHausdorffDim μ ν q E :=
  cutoff_le_sInf_of_ne_zero (fun _ _ ↦ mixedHausdorffMeasure_eq_zero_of_lt μ ν q hν) ht
/-- Uniqueness of the `EReal` cutoff value for `mixedHausdorffMeasure`. -/
theorem eq_mixedHausdorffDim_of_cutoff {E : Set (EuclideanSpace ℝ (Fin d))} {d₀ : EReal}
    (htop : ∀ t : ℝ, (t : EReal) < d₀ → mixedHausdorffMeasure μ ν q t E = ⊤)
    (hzero : ∀ t : ℝ, d₀ < (t : EReal) → mixedHausdorffMeasure μ ν q t E = 0) :
    d₀ = mixedHausdorffDim μ ν q E := eq_cutoff_sInf_of_dichotomy htop hzero
/-- Below `mixedPackingPreDim`, the mixed packing pre-measure equals $\infty$. -/
theorem mixedPackingPre_eq_top_of_lt_mixedPackingPreDim {α : ℝ}
    (hν : IsQuasiAhlforsMeasure ν α) {t : ℝ} {E : Set (EuclideanSpace ℝ (Fin d))}
    (ht : (t : EReal) < mixedPackingPreDim μ ν q E) : mixedPackingPre μ ν q t E = ⊤ :=
  cutoff_apply_eq_top_of_lt_sInf (fun _ _ ↦ mixedPackingPre_eq_zero_of_lt μ ν q hν) ht
/-- Above `mixedPackingPreDim`, the mixed packing pre-measure vanishes. -/
theorem mixedPackingPre_eq_zero_of_mixedPackingPreDim_lt {α : ℝ}
    (hν : IsQuasiAhlforsMeasure ν α) {t : ℝ} {E : Set (EuclideanSpace ℝ (Fin d))}
    (ht : mixedPackingPreDim μ ν q E < (t : EReal)) : mixedPackingPre μ ν q t E = 0 :=
  cutoff_apply_eq_zero_of_sInf_lt (fun _ _ ↦ mixedPackingPre_eq_zero_of_lt μ ν q hν) ht
/-- Finite mixed packing pre-measure at exponent $t$ bounds `mixedPackingPreDim` above by $t$. -/
theorem mixedPackingPreDim_le_of_mixedPackingPre_lt_top {α : ℝ}
    (hν : IsQuasiAhlforsMeasure ν α) {t : ℝ} {E : Set (EuclideanSpace ℝ (Fin d))}
    (ht : mixedPackingPre μ ν q t E < ⊤) : mixedPackingPreDim μ ν q E ≤ (t : EReal) :=
  cutoff_sInf_le_of_lt_top (fun _ _ ↦ mixedPackingPre_eq_zero_of_lt μ ν q hν) ht
/-- Nonzero mixed packing pre-measure at exponent $t$ bounds `mixedPackingPreDim` below by $t$. -/
theorem le_mixedPackingPreDim_of_mixedPackingPre_ne_zero {α : ℝ}
    (hν : IsQuasiAhlforsMeasure ν α) {t : ℝ} {E : Set (EuclideanSpace ℝ (Fin d))}
    (ht : mixedPackingPre μ ν q t E ≠ 0) : (t : EReal) ≤ mixedPackingPreDim μ ν q E :=
  cutoff_le_sInf_of_ne_zero (fun _ _ ↦ mixedPackingPre_eq_zero_of_lt μ ν q hν) ht
/-- Uniqueness of the `EReal` cutoff value for `mixedPackingPre`. -/
theorem eq_mixedPackingPreDim_of_cutoff {E : Set (EuclideanSpace ℝ (Fin d))} {d₀ : EReal}
    (htop : ∀ t : ℝ, (t : EReal) < d₀ → mixedPackingPre μ ν q t E = ⊤)
    (hzero : ∀ t : ℝ, d₀ < (t : EReal) → mixedPackingPre μ ν q t E = 0) :
    d₀ = mixedPackingPreDim μ ν q E := eq_cutoff_sInf_of_dichotomy htop hzero
/-- Below `mixedPackingDim`, the mixed packing measure equals $\infty$. -/
theorem mixedPackingMeasure_eq_top_of_lt_mixedPackingDim {α : ℝ}
    (hν : IsQuasiAhlforsMeasure ν α) {t : ℝ} {E : Set (EuclideanSpace ℝ (Fin d))}
    (ht : (t : EReal) < mixedPackingDim μ ν q E) : mixedPackingMeasure μ ν q t E = ⊤ :=
  cutoff_apply_eq_top_of_lt_sInf (fun _ _ ↦ mixedPackingMeasure_eq_zero_of_lt μ ν q hν) ht
/-- Above `mixedPackingDim`, the mixed packing measure vanishes. -/
theorem mixedPackingMeasure_eq_zero_of_mixedPackingDim_lt {α : ℝ}
    (hν : IsQuasiAhlforsMeasure ν α) {t : ℝ} {E : Set (EuclideanSpace ℝ (Fin d))}
    (ht : mixedPackingDim μ ν q E < (t : EReal)) : mixedPackingMeasure μ ν q t E = 0 :=
  cutoff_apply_eq_zero_of_sInf_lt (fun _ _ ↦ mixedPackingMeasure_eq_zero_of_lt μ ν q hν) ht
/-- Finite mixed packing measure at exponent $t$ bounds `mixedPackingDim` above by $t$. -/
theorem mixedPackingDim_le_of_mixedPackingMeasure_lt_top {α : ℝ}
    (hν : IsQuasiAhlforsMeasure ν α) {t : ℝ} {E : Set (EuclideanSpace ℝ (Fin d))}
    (ht : mixedPackingMeasure μ ν q t E < ⊤) : mixedPackingDim μ ν q E ≤ (t : EReal) :=
  cutoff_sInf_le_of_lt_top (fun _ _ ↦ mixedPackingMeasure_eq_zero_of_lt μ ν q hν) ht
/-- Nonzero mixed packing measure at exponent $t$ bounds `mixedPackingDim` below by $t$. -/
theorem le_mixedPackingDim_of_mixedPackingMeasure_ne_zero {α : ℝ}
    (hν : IsQuasiAhlforsMeasure ν α) {t : ℝ} {E : Set (EuclideanSpace ℝ (Fin d))}
    (ht : mixedPackingMeasure μ ν q t E ≠ 0) : (t : EReal) ≤ mixedPackingDim μ ν q E :=
  cutoff_le_sInf_of_ne_zero (fun _ _ ↦ mixedPackingMeasure_eq_zero_of_lt μ ν q hν) ht
/-- Uniqueness of the `EReal` cutoff value for `mixedPackingMeasure`. -/
theorem eq_mixedPackingDim_of_cutoff {E : Set (EuclideanSpace ℝ (Fin d))} {d₀ : EReal}
    (htop : ∀ t : ℝ, (t : EReal) < d₀ → mixedPackingMeasure μ ν q t E = ⊤)
    (hzero : ∀ t : ℝ, d₀ < (t : EReal) → mixedPackingMeasure μ ν q t E = 0) :
    d₀ = mixedPackingDim μ ν q E := eq_cutoff_sInf_of_dichotomy htop hzero
/-- Besicovitch dimension comparison $b_\xi(E, q) \le B_\xi(E, q)$. -/
theorem mixedHausdorffDim_le_mixedPackingDim (E : Set (EuclideanSpace ℝ (Fin d))) :
    mixedHausdorffDim μ ν q E ≤ mixedPackingDim μ ν q E := by
  refine sInf_le_sInf (image_mono fun t ht ↦ ?_)
  have hle := mixedHausdorffMeasure_le_multiplicity_mul_mixedPackingMeasure μ ν q t E
  rw [ht, mul_zero] at hle; exact nonpos_iff_eq_zero.mp hle
/-- Regularization dimension comparison $B_\xi(E, q) \le \Delta_\xi(E, q)$. -/
theorem mixedPackingDim_le_mixedPackingPreDim (E : Set (EuclideanSpace ℝ (Fin d))) :
    mixedPackingDim μ ν q E ≤ mixedPackingPreDim μ ν q E :=
  sInf_le_sInf (image_mono fun t ht ↦
    nonpos_iff_eq_zero.mp ((mixedPackingMeasure_le_mixedPackingPre μ ν q t E).trans_eq ht))
/-- Combined dimension comparison $b_\xi(E, q) \le \Delta_\xi(E, q)$. -/
theorem mixedHausdorffDim_le_mixedPackingPreDim (E : Set (EuclideanSpace ℝ (Fin d))) :
    mixedHausdorffDim μ ν q E ≤ mixedPackingPreDim μ ν q E :=
  (mixedHausdorffDim_le_mixedPackingDim μ ν q E).trans
    (mixedPackingDim_le_mixedPackingPreDim μ ν q E)
/-- On $\mathrm{supp}(\nu)$, $b_\xi(\mathrm{supp}(\nu), 0) = 1$. -/
theorem mixedHausdorffDim_zero_support [IsProbabilityMeasure ν] {α : ℝ}
    (hν : IsQuasiAhlforsMeasure ν α) : mixedHausdorffDim μ ν 0 ν.support = (1 : EReal) := by
  have hle : mixedPackingPreDim μ ν 0 ν.support ≤ (1 : EReal) :=
    mixedPackingPreDim_le_of_mixedPackingPre_lt_top μ ν 0 hν
      ((mixedPackingPre_zero_le_one μ ν le_rfl ν.support).trans_lt ENNReal.one_lt_top)
  have hge : (1 : EReal) ≤ mixedHausdorffDim μ ν 0 ν.support :=
    le_mixedHausdorffDim_of_mixedHausdorffMeasure_ne_zero μ ν 0 hν
      (zero_lt_one.trans_le (one_le_mixedHausdorffMeasure_zero_support μ ν le_rfl)).ne'
  exact le_antisymm ((mixedHausdorffDim_le_mixedPackingPreDim μ ν 0 ν.support).trans hle) hge
/-- On $\mathrm{supp}(\nu)$, $\Delta_\xi(\mathrm{supp}(\nu), 0) = 1$. -/
theorem mixedPackingPreDim_zero_support [IsProbabilityMeasure ν] {α : ℝ}
    (hν : IsQuasiAhlforsMeasure ν α) : mixedPackingPreDim μ ν 0 ν.support = (1 : EReal) :=
  le_antisymm
    (mixedPackingPreDim_le_of_mixedPackingPre_lt_top μ ν 0 hν
      ((mixedPackingPre_zero_le_one μ ν le_rfl ν.support).trans_lt ENNReal.one_lt_top))
    ((mixedHausdorffDim_zero_support μ ν hν).symm.le.trans
      (mixedHausdorffDim_le_mixedPackingPreDim μ ν 0 ν.support))
/-- On $\mathrm{supp}(\nu)$, $B_\xi(\mathrm{supp}(\nu), 0) = 1$. -/
theorem mixedPackingDim_zero_support [IsProbabilityMeasure ν] {α : ℝ}
    (hν : IsQuasiAhlforsMeasure ν α) : mixedPackingDim μ ν 0 ν.support = (1 : EReal) :=
  le_antisymm
    ((mixedPackingDim_le_mixedPackingPreDim μ ν 0 ν.support).trans_eq
      (mixedPackingPreDim_zero_support μ ν hν))
    ((mixedHausdorffDim_zero_support μ ν hν).symm.le.trans
      (mixedHausdorffDim_le_mixedPackingDim μ ν 0 ν.support))
/-- On $\mathrm{supp}(\nu)$, `nuHausdorffDim` equals $1$. -/
theorem nuHausdorffDim_support [IsProbabilityMeasure ν] {α : ℝ}
    (hν : IsQuasiAhlforsMeasure ν α) : nuHausdorffDim ν ν.support = (1 : EReal) :=
  mixedHausdorffDim_zero_support Fin.elim0 ν hν
/-- On $\mathrm{supp}(\nu)$, `nuPackingDim` equals $1$. -/
theorem nuPackingDim_support [IsProbabilityMeasure ν] {α : ℝ}
    (hν : IsQuasiAhlforsMeasure ν α) : nuPackingDim ν ν.support = (1 : EReal) :=
  mixedPackingDim_zero_support Fin.elim0 ν hν
/-- On $\mathrm{supp}(\nu)$, `nuPackingPreDim` equals $1$. -/
theorem nuPackingPreDim_support [IsProbabilityMeasure ν] {α : ℝ}
    (hν : IsQuasiAhlforsMeasure ν α) : nuPackingPreDim ν ν.support = (1 : EReal) :=
  mixedPackingPreDim_zero_support Fin.elim0 ν hν

end CutoffsAndDimensions

/-! ### Set Monotonicity, $\sigma$-Stability, Convexity, and Coordinate Antitonicity -/

section DimensionProperties

variable {d k : ℕ} (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
  (ν : Measure (EuclideanSpace ℝ (Fin d)))

/-- Inclusion monotonicity of `mixedHausdorffDim`. -/
@[gcongr] theorem mixedHausdorffDim_mono_set (q : EuclideanSpace ℝ (Fin k))
    {E F : Set (EuclideanSpace ℝ (Fin d))} (hEF : E ⊆ F) :
    mixedHausdorffDim μ ν q E ≤ mixedHausdorffDim μ ν q F :=
  sInf_le_sInf (image_mono fun t ht ↦
    nonpos_iff_eq_zero.mp ((mixedHausdorffMeasure_mono μ ν q t hEF).trans_eq ht))
/-- Inclusion monotonicity of `mixedPackingDim`. -/
@[gcongr] theorem mixedPackingDim_mono_set (q : EuclideanSpace ℝ (Fin k))
    {E F : Set (EuclideanSpace ℝ (Fin d))} (hEF : E ⊆ F) :
    mixedPackingDim μ ν q E ≤ mixedPackingDim μ ν q F :=
  sInf_le_sInf (image_mono fun t ht ↦
    nonpos_iff_eq_zero.mp ((mixedPackingMeasure_mono μ ν q t hEF).trans_eq ht))
/-- Inclusion monotonicity of `mixedPackingPreDim`. -/
@[gcongr] theorem mixedPackingPreDim_mono_set (q : EuclideanSpace ℝ (Fin k))
    {E F : Set (EuclideanSpace ℝ (Fin d))} (hEF : E ⊆ F) :
    mixedPackingPreDim μ ν q E ≤ mixedPackingPreDim μ ν q F :=
  sInf_le_sInf (image_mono fun t ht ↦
    nonpos_iff_eq_zero.mp ((mixedPackingPre_mono μ ν q t hEF).trans_eq ht))

/-- Countable union ($\sigma$-stability) identity $b_\xi(\bigcup_n E_n, q) = \sup_n b_\xi(E_n, q)$.
-/
theorem mixedHausdorffDim_iUnion {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α)
    (q : EuclideanSpace ℝ (Fin k)) (E : ℕ → Set (EuclideanSpace ℝ (Fin d))) :
    mixedHausdorffDim μ ν q (⋃ n, E n) = ⨆ n, mixedHausdorffDim μ ν q (E n) := by
  refine le_antisymm (le_of_not_gt fun hgt ↦ ?_)
    (iSup_le fun n ↦ mixedHausdorffDim_mono_set μ ν q (subset_iUnion E n))
  obtain ⟨t, hsup_lt, ht_lt⟩ := exists_real_btwn_ereal hgt
  have h0 : ∀ n, mixedHausdorffMeasure μ ν q t (E n) = 0 := fun n ↦
    mixedHausdorffMeasure_eq_zero_of_mixedHausdorffDim_lt μ ν q hν
      ((le_iSup (fun m ↦ mixedHausdorffDim μ ν q (E m)) n).trans_lt hsup_lt)
  exact ht_lt.not_ge (sInf_le ⟨t, nonpos_iff_eq_zero.mp
    ((mixedHausdorffMeasure_iUnion_le μ ν q t E).trans_eq (by simp [h0])), rfl⟩)
/-- Countable union ($\sigma$-stability) identity $B_\xi(\bigcup_n E_n, q) = \sup_n B_\xi(E_n, q)$.
-/
theorem mixedPackingDim_iUnion {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α)
    (q : EuclideanSpace ℝ (Fin k)) (E : ℕ → Set (EuclideanSpace ℝ (Fin d))) :
    mixedPackingDim μ ν q (⋃ n, E n) = ⨆ n, mixedPackingDim μ ν q (E n) := by
  refine le_antisymm (le_of_not_gt fun hgt ↦ ?_)
    (iSup_le fun n ↦ mixedPackingDim_mono_set μ ν q (subset_iUnion E n))
  obtain ⟨t, hsup_lt, ht_lt⟩ := exists_real_btwn_ereal hgt
  have h0 : ∀ n, mixedPackingMeasure μ ν q t (E n) = 0 := fun n ↦
    mixedPackingMeasure_eq_zero_of_mixedPackingDim_lt μ ν q hν
      ((le_iSup (fun m ↦ mixedPackingDim μ ν q (E m)) n).trans_lt hsup_lt)
  exact ht_lt.not_ge (sInf_le ⟨t, nonpos_iff_eq_zero.mp
    ((mixedPackingMeasure_iUnion_le μ ν q t E).trans_eq (by simp [h0])), rfl⟩)

/-- Hölder log-convexity of `mixedPackingPreAux` on $E \subseteq \mathrm{commonSupport}(\mu, \nu)$.
-/
theorem mixedPackingPreAux_convex_combo [∀ j, IsProbabilityMeasure (μ j)] [IsProbabilityMeasure ν]
    {p q : EuclideanSpace ℝ (Fin k)} {s t α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ε : ℝ)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : E ⊆ commonSupport μ ν) :
    mixedPackingPreAux μ ν (α • p + (1 - α) • q) (α * s + (1 - α) * t) ε E ≤
      (mixedPackingPreAux μ ν p s ε E) ^ α * (mixedPackingPreAux μ ν q t ε E) ^ (1 - α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  refine iSup₂_le fun S x ↦ iSup₂_le fun r hp ↦ ?_
  have hterm : ∀ i : ↥S,
      mixedBallWeight μ ν (α • p + (1 - α) • q) (α * s + (1 - α) * t) (x i.1) (r i.1) =
        (mixedBallWeight μ ν p s (x i.1) (r i.1)) ^ α *
          (mixedBallWeight μ ν q t (x i.1) (r i.1)) ^ (1 - α) := fun i ↦ by
    obtain ⟨hxi, hri, _⟩ := hp.1 i.1 i.2
    obtain ⟨hxμ, hxν⟩ := mem_commonSupport_iff.mp (hE hxi)
    let B := Metric.ball (x i.1) (r i.1)
    have hμ_pos : ∀ j, μ j B ≠ 0 := fun j ↦ (measure_ball_pos_of_mem_support (hxμ j) hri).ne'
    have hμ_top : ∀ j, μ j B ≠ ⊤ := fun _ ↦ (prob_le_one.trans_lt ENNReal.one_lt_top).ne
    have hν_pos : ν B ≠ 0 := (measure_ball_pos_of_mem_support hxν hri).ne'
    have hν_top : ν B ≠ ⊤ := (prob_le_one.trans_lt ENNReal.one_lt_top).ne
    rw [mixedBallWeight_def, mixedBallWeight_def, mixedBallWeight_def,
      ENNReal.mul_rpow_of_nonneg _ _ hα0.le, ENNReal.mul_rpow_of_nonneg _ _ h1α.le,
      finset_prod_rpow_distrib _ _ hα0.le, finset_prod_rpow_distrib _ _ h1α.le]
    have hprod_eq : (∏ j : Fin k, (μ j B) ^ ((α • p + (1 - α) • q).ofLp j)) =
        (∏ j : Fin k, ((μ j B) ^ (p.ofLp j)) ^ α) *
          (∏ j : Fin k, ((μ j B) ^ (q.ofLp j)) ^ (1 - α)) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun j _ ↦ ?_
      change (μ j B) ^ (α * p.ofLp j + (1 - α) * q.ofLp j) = _
      exact rpow_convex_combo_of_pos_ne_top (hμ_pos j) (hμ_top j) (p.ofLp j) (q.ofLp j) α
    rw [hprod_eq, rpow_convex_combo_of_pos_ne_top hν_pos hν_top s t α]; ring
  exact (tsum_congr hterm).le.trans ((tsum_rpow_mul_rpow_le _ _ hα0 hα1).trans (mul_le_mul'
    (ENNReal.rpow_le_rpow (le_iSup₂_of_le S x (le_iSup₂_of_le r hp le_rfl)) hα0.le)
    (ENNReal.rpow_le_rpow (le_iSup₂_of_le S x (le_iSup₂_of_le r hp le_rfl)) h1α.le)))

/-- Log-convexity of `mixedPackingPre` on $E \subseteq \mathrm{commonSupport}(\mu, \nu)$ when both
endpoint pre-measures are finite. -/
theorem mixedPackingPre_convex_combo [∀ j, IsProbabilityMeasure (μ j)] [IsProbabilityMeasure ν]
    {p q : EuclideanSpace ℝ (Fin k)} {s t α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : E ⊆ commonSupport μ ν)
    (hfin : mixedPackingPre μ ν p s E < ⊤ ∧ mixedPackingPre μ ν q t E < ⊤) :
    mixedPackingPre μ ν (α • p + (1 - α) • q) (α * s + (1 - α) * t) E ≤
      (mixedPackingPre μ ν p s E) ^ α * (mixedPackingPre μ ν q t E) ^ (1 - α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have htend_mul : Tendsto (fun ε : ℝ ↦
      (mixedPackingPreAux μ ν p s ε E) ^ α * (mixedPackingPreAux μ ν q t ε E) ^ (1 - α))
      (𝓝[>] 0) (𝓝 ((mixedPackingPre μ ν p s E) ^ α * (mixedPackingPre μ ν q t E) ^ (1 - α))) :=
    ENNReal.Tendsto.mul
      ((ENNReal.continuous_rpow_const.tendsto _).comp (tendsto_mixedPackingPreAux μ ν p s E))
      (Or.inr (ENNReal.rpow_lt_top_of_nonneg h1α.le hfin.2.ne).ne)
      ((ENNReal.continuous_rpow_const.tendsto _).comp (tendsto_mixedPackingPreAux μ ν q t E))
      (Or.inr (ENNReal.rpow_lt_top_of_nonneg hα0.le hfin.1.ne).ne)
  refine ge_of_tendsto htend_mul ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (mixedPackingPre_le_mixedPackingPreAux μ ν _ _ hε E).trans
    (mixedPackingPreAux_convex_combo μ ν hα0 hα1 ε hE)

/-- Strict-upper-bound convexity of `mixedPackingPreDim` on $E \subseteq
\mathrm{commonSupport}(\mu, \nu)$. -/
theorem mixedPackingPreDim_convex_le [∀ j, IsProbabilityMeasure (μ j)] [IsProbabilityMeasure ν]
    {β : ℝ} (hν : IsQuasiAhlforsMeasure ν β) {p q : EuclideanSpace ℝ (Fin k)} {s t α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : E ⊆ commonSupport μ ν)
    (hp : mixedPackingPreDim μ ν p E < (s : EReal))
    (hq : mixedPackingPreDim μ ν q E < (t : EReal)) :
    mixedPackingPreDim μ ν (α • p + (1 - α) • q) E ≤ ((α * s + (1 - α) * t : ℝ) : EReal) := by
  have hp0 := mixedPackingPre_eq_zero_of_mixedPackingPreDim_lt μ ν p hν hp
  have hq0 := mixedPackingPre_eq_zero_of_mixedPackingPreDim_lt μ ν q hν hq
  have hcombo0 : mixedPackingPre μ ν (α • p + (1 - α) • q) (α * s + (1 - α) * t) E = 0 := by
    refine nonpos_iff_eq_zero.mp ((mixedPackingPre_convex_combo μ ν hα0 hα1 hE
      ⟨hp0 ▸ ENNReal.zero_lt_top, hq0 ▸ ENNReal.zero_lt_top⟩).trans_eq ?_)
    simp [hp0, ENNReal.zero_rpow_of_pos hα0]
  exact sInf_le ⟨α * s + (1 - α) * t, hcombo0, rfl⟩

/-- Strict-upper-bound convexity of `mixedPackingDim` on $E \subseteq
\mathrm{commonSupport}(\mu, \nu)$. -/
theorem mixedPackingDim_convex_le [∀ j, IsProbabilityMeasure (μ j)] [IsProbabilityMeasure ν]
    {β : ℝ} (hν : IsQuasiAhlforsMeasure ν β) {p q : EuclideanSpace ℝ (Fin k)} {s t α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : E ⊆ commonSupport μ ν)
    (hp : mixedPackingDim μ ν p E < (s : EReal))
    (hq : mixedPackingDim μ ν q E < (t : EReal)) :
    mixedPackingDim μ ν (α • p + (1 - α) • q) E ≤ ((α * s + (1 - α) * t : ℝ) : EReal) := by
  have hp0 : mixedPackingMeasure μ ν p s E < 1 := by
    rw [mixedPackingMeasure_eq_zero_of_mixedPackingDim_lt μ ν p hν hp]; exact zero_lt_one
  have hq0 : mixedPackingMeasure μ ν q t E < 1 := by
    rw [mixedPackingMeasure_eq_zero_of_mixedPackingDim_lt μ ν q hν hq]; exact zero_lt_one
  rw [mixedPackingMeasure_def, iInf_lt_iff] at hp0 hq0
  obtain ⟨H, hp0⟩ := hp0; rw [iInf_lt_iff] at hp0; obtain ⟨hEH, hH_sum⟩ := hp0
  obtain ⟨K, hq0⟩ := hq0; rw [iInf_lt_iff] at hq0; obtain ⟨hEK, hK_sum⟩ := hq0
  let A : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦ E ∩ H n.unpair.1 ∩ K n.unpair.2
  have hEA : E = ⋃ n, A n := by
    ext x; simp only [A, mem_iUnion, mem_inter_iff]
    refine ⟨fun hx ↦ ?_, fun ⟨_, ⟨hx, _⟩, _⟩ ↦ hx⟩
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hEH hx); obtain ⟨j, hxj⟩ := mem_iUnion.mp (hEK hx)
    exact ⟨Nat.pair i j, ⟨hx, by simpa [Nat.unpair_pair] using hxi⟩,
      by simpa [Nat.unpair_pair] using hxj⟩
  rw [hEA, mixedPackingDim_iUnion μ ν hν]; refine iSup_le fun n ↦ ?_
  have hAn_E : A n ⊆ commonSupport μ ν := (inter_subset_left.trans inter_subset_left).trans hE
  have hAn_p : mixedPackingPre μ ν p s (A n) < ⊤ :=
    ((mixedPackingPre_mono μ ν p s (inter_subset_left.trans inter_subset_right)).trans
      (le_tsum (fun m ↦ mixedPackingPre μ ν p s (H m)) n.unpair.1)).trans_lt
      (hH_sum.trans ENNReal.one_lt_top)
  have hAn_q : mixedPackingPre μ ν q t (A n) < ⊤ :=
    ((mixedPackingPre_mono μ ν q t inter_subset_right).trans
      (le_tsum (fun m ↦ mixedPackingPre μ ν q t (K m)) n.unpair.2)).trans_lt
      (hK_sum.trans ENNReal.one_lt_top)
  have hAn_combo : mixedPackingPre μ ν (α • p + (1 - α) • q) (α * s + (1 - α) * t) (A n) < ⊤ :=
    (mixedPackingPre_convex_combo μ ν hα0 hα1 hAn_E ⟨hAn_p, hAn_q⟩).trans_lt
      (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hα0.le hAn_p.ne)
        (ENNReal.rpow_lt_top_of_nonneg (sub_pos.mpr hα1).le hAn_q.ne))
  exact mixedPackingDim_le_of_mixedPackingMeasure_lt_top μ ν _ hν
    ((mixedPackingMeasure_le_mixedPackingPre μ ν _ _ (A n)).trans_lt hAn_combo)

/-- Convexity of `q ↦ (mixedPackingPreDim μ ν q E).toReal` on convex domains where it is finite. -/
theorem convexOn_mixedPackingPreDim_toReal [∀ j, IsProbabilityMeasure (μ j)]
    [IsProbabilityMeasure ν] {β : ℝ} (hν : IsQuasiAhlforsMeasure ν β)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : E ⊆ commonSupport μ ν)
    {S : Set (EuclideanSpace ℝ (Fin k))} (hS : Convex ℝ S)
    (hfin : ∀ q ∈ S, mixedPackingPreDim μ ν q E ≠ ⊤ ∧ mixedPackingPreDim μ ν q E ≠ ⊥) :
    ConvexOn ℝ S (fun q ↦ (mixedPackingPreDim μ ν q E).toReal) :=
  convexOn_toReal_of_convex_lt hS hfin fun _ _ _ _ _ ha0 ha1 _ _ hp hq ↦
    mixedPackingPreDim_convex_le μ ν hν ha0 ha1 hE hp hq
/-- Convexity of `q ↦ (mixedPackingDim μ ν q E).toReal` on convex domains where it is finite. -/
theorem convexOn_mixedPackingDim_toReal [∀ j, IsProbabilityMeasure (μ j)]
    [IsProbabilityMeasure ν] {β : ℝ} (hν : IsQuasiAhlforsMeasure ν β)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : E ⊆ commonSupport μ ν)
    {S : Set (EuclideanSpace ℝ (Fin k))} (hS : Convex ℝ S)
    (hfin : ∀ q ∈ S, mixedPackingDim μ ν q E ≠ ⊤ ∧ mixedPackingDim μ ν q E ≠ ⊥) :
    ConvexOn ℝ S (fun q ↦ (mixedPackingDim μ ν q E).toReal) :=
  convexOn_toReal_of_convex_lt hS hfin fun _ _ _ _ _ ha0 ha1 _ _ hp hq ↦
    mixedPackingDim_convex_le μ ν hν ha0 ha1 hE hp hq

/-- Coordinatewise antitonicity of `mixedBallWeight` in $q$ for probability measures $\mu_j$. -/
theorem mixedBallWeight_anti_q [∀ j, IsProbabilityMeasure (μ j)]
    {p q : EuclideanSpace ℝ (Fin k)} (hpq : ∀ j, p.ofLp j ≤ q.ofLp j)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    mixedBallWeight μ ν q t x r ≤ mixedBallWeight μ ν p t x r := by
  rw [mixedBallWeight_def, mixedBallWeight_def]
  exact mul_le_mul' (Finset.prod_le_prod fun j _ ↦ rpow_anti_of_le_one prob_le_one (hpq j)) le_rfl
/-- Coordinatewise antitonicity of `mixedHausdorffMeasure` in $q$. -/
theorem mixedHausdorffMeasure_anti_q [∀ j, IsProbabilityMeasure (μ j)]
    {p q : EuclideanSpace ℝ (Fin k)} (hpq : ∀ j, p.ofLp j ≤ q.ofLp j)
    (t : ℝ) (E : Set (EuclideanSpace ℝ (Fin d))) :
    mixedHausdorffMeasure μ ν q t E ≤ mixedHausdorffMeasure μ ν p t E :=
  iSup₂_mono fun _ _ ↦ iSup₂_mono fun _ _ ↦ le_iInf₂ fun S x ↦ le_iInf₂ fun r hc ↦
    ((iInf₂_le S x).trans (iInf₂_le r hc)).trans
      (tsum_le_tsum fun i ↦ mixedBallWeight_anti_q μ ν hpq t (x i) (r i))
/-- Coordinatewise antitonicity of `mixedPackingPre` in $q$. -/
theorem mixedPackingPre_anti_q [∀ j, IsProbabilityMeasure (μ j)]
    {p q : EuclideanSpace ℝ (Fin k)} (hpq : ∀ j, p.ofLp j ≤ q.ofLp j)
    (t : ℝ) (E : Set (EuclideanSpace ℝ (Fin d))) :
    mixedPackingPre μ ν q t E ≤ mixedPackingPre μ ν p t E :=
  iInf₂_mono fun _ _ ↦ iSup₂_mono fun _ x ↦
    iSup₂_mono fun r _ ↦ tsum_le_tsum fun i ↦ mixedBallWeight_anti_q μ ν hpq t (x i) (r i)
/-- Coordinatewise antitonicity of `mixedPackingMeasure` in $q$. -/
theorem mixedPackingMeasure_anti_q [∀ j, IsProbabilityMeasure (μ j)]
    {p q : EuclideanSpace ℝ (Fin k)} (hpq : ∀ j, p.ofLp j ≤ q.ofLp j)
    (t : ℝ) (E : Set (EuclideanSpace ℝ (Fin d))) :
    mixedPackingMeasure μ ν q t E ≤ mixedPackingMeasure μ ν p t E := by
  rw [mixedPackingMeasure_def, mixedPackingMeasure_def]
  exact iInf₂_mono fun u _ ↦ tsum_le_tsum fun n ↦ mixedPackingPre_anti_q μ ν hpq t (u n)
/-- Coordinatewise antitonicity $b_\xi(E, q) \le b_\xi(E, p)$ for $p \le q$. -/
theorem mixedHausdorffDim_anti_q [∀ j, IsProbabilityMeasure (μ j)]
    {p q : EuclideanSpace ℝ (Fin k)} (hpq : ∀ j, p.ofLp j ≤ q.ofLp j)
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    mixedHausdorffDim μ ν q E ≤ mixedHausdorffDim μ ν p E :=
  sInf_le_sInf (image_mono fun t ht ↦
    nonpos_iff_eq_zero.mp ((mixedHausdorffMeasure_anti_q μ ν hpq t E).trans_eq ht))
/-- Coordinatewise antitonicity $B_\xi(E, q) \le B_\xi(E, p)$ for $p \le q$. -/
theorem mixedPackingDim_anti_q [∀ j, IsProbabilityMeasure (μ j)]
    {p q : EuclideanSpace ℝ (Fin k)} (hpq : ∀ j, p.ofLp j ≤ q.ofLp j)
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    mixedPackingDim μ ν q E ≤ mixedPackingDim μ ν p E :=
  sInf_le_sInf (image_mono fun t ht ↦
    nonpos_iff_eq_zero.mp ((mixedPackingMeasure_anti_q μ ν hpq t E).trans_eq ht))
/-- Coordinatewise antitonicity $\Delta_\xi(E, q) \le \Delta_\xi(E, p)$ for $p \le q$. -/
theorem mixedPackingPreDim_anti_q [∀ j, IsProbabilityMeasure (μ j)]
    {p q : EuclideanSpace ℝ (Fin k)} (hpq : ∀ j, p.ofLp j ≤ q.ofLp j)
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    mixedPackingPreDim μ ν q E ≤ mixedPackingPreDim μ ν p E :=
  sInf_le_sInf (image_mono fun t ht ↦
    nonpos_iff_eq_zero.mp ((mixedPackingPre_anti_q μ ν hpq t E).trans_eq ht))

end DimensionProperties

/-! ### Basis-Vector Evaluations, Sign Regimes, and Identical-Component Formula -/

section BasisVectorAndRegimeBounds

variable {d k : ℕ} (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
  (ν : Measure (EuclideanSpace ℝ (Fin d)))

/-- Lower bound $1 \le \overline{\mathcal{H}}_\xi^{e_i, t}(E)$ for $t \le 0$ and $S_{\mu_i}
\subseteq E$. -/
theorem one_le_mixedHausdorffPre_basisVec [∀ j, IsProbabilityMeasure (μ j)]
    [IsProbabilityMeasure ν] (i : Fin k) {t : ℝ} (ht : t ≤ 0)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : (μ i).support ⊆ E) :
    1 ≤ mixedHausdorffPre μ ν (EuclideanSpace.single i (1 : ℝ)) t E := by
  refine le_trans ?_ (mixedHausdorffPreAux_le_mixedHausdorffPre μ ν _ t zero_lt_one E)
  refine le_iInf₂ fun S x ↦ le_iInf₂ fun r hc ↦ ?_
  have : Countable ↥S := S.to_countable
  have hcov : (μ i).support ⊆ ⋃ n : ↥S, Metric.ball (x n.1) (r n.1) := fun z hz ↦ by
    obtain ⟨n, hn, hzn⟩ := mem_iUnion₂.mp (hc.2 (hE hz)); exact mem_iUnion.mpr ⟨⟨n, hn⟩, hzn⟩
  have hterm : ∀ n : ↥S, μ i (Metric.ball (x n.1) (r n.1)) ≤
      mixedBallWeight μ ν (EuclideanSpace.single i (1 : ℝ)) t (x n.1) (r n.1) := fun n ↦ by
    rw [mixedBallWeight_basisVec]
    have h1_le : (1 : ℝ≥0∞) ≤ (ν (Metric.ball (x n.1) (r n.1))) ^ t := by
      simpa using rpow_anti_of_le_one (prob_le_one : ν (Metric.ball (x n.1) (r n.1)) ≤ 1) ht
    exact (mul_one _).symm.le.trans (mul_le_mul' le_rfl h1_le)
  exact ((prob_measure_support (μ i)).symm.le.trans
    ((measure_mono hcov).trans (measure_iUnion_le _))).trans (tsum_le_tsum hterm)
/-- Upper bound $\overline{\mathcal{P}}_\xi^{e_i, t}(E) \le 1$ for $0 \le t$. -/
theorem mixedPackingPre_basisVec_le_one [∀ j, IsProbabilityMeasure (μ j)]
    [IsProbabilityMeasure ν] (i : Fin k) {t : ℝ} (ht : 0 ≤ t)
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    mixedPackingPre μ ν (EuclideanSpace.single i (1 : ℝ)) t E ≤ 1 := by
  refine (mixedPackingPre_le_mixedPackingPreAux μ ν _ t zero_lt_one E).trans
    (iSup₂_le fun S x ↦ iSup₂_le fun r hp ↦ (tsum_le_tsum fun n ↦ ?_).trans
      (tsum_ball_le_one_of_isCenteredPacking (μ i) hp))
  rw [mixedBallWeight_basisVec]
  exact (mul_le_mul' le_rfl
    (rpow_le_one_of_le_one_of_nonneg (prob_le_one : ν (Metric.ball (x n.1) (r n.1)) ≤ 1)
      ht)).trans_eq (mul_one _)

/-- At each standard basis vector $e_i$, $b_\xi(S_\xi, e_i) = 0$. -/
theorem mixedHausdorffDim_basisVec [∀ j, IsProbabilityMeasure (μ j)] [IsProbabilityMeasure ν]
    {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α) (i : Fin k) :
    mixedHausdorffDim μ ν (EuclideanSpace.single i (1 : ℝ)) (jointSupport μ ν) = 0 := by
  have hsub : (μ i).support ⊆ jointSupport μ ν := fun _ hx ↦
    Or.inl (mem_vectorSupport_iff.mpr ⟨i, hx⟩)
  have hle : mixedPackingPreDim μ ν (EuclideanSpace.single i (1 : ℝ)) (jointSupport μ ν) ≤
      ((0 : ℝ) : EReal) :=
    mixedPackingPreDim_le_of_mixedPackingPre_lt_top μ ν _ hν
      ((mixedPackingPre_basisVec_le_one μ ν i le_rfl (jointSupport μ ν)).trans_lt
        ENNReal.one_lt_top)
  have hge : ((0 : ℝ) : EReal) ≤
      mixedHausdorffDim μ ν (EuclideanSpace.single i (1 : ℝ)) (jointSupport μ ν) :=
    le_mixedHausdorffDim_of_mixedHausdorffMeasure_ne_zero μ ν _ hν
      (zero_lt_one.trans_le ((one_le_mixedHausdorffPre_basisVec μ ν i le_rfl hsub).trans
        (mixedHausdorffPre_le_mixedHausdorffMeasure μ ν _ 0 (jointSupport μ ν)))).ne'
  exact le_antisymm ((mixedHausdorffDim_le_mixedPackingPreDim μ ν _ _).trans hle) hge
/-- At each standard basis vector $e_i$, $\Delta_\xi(S_\xi, e_i) = 0$. -/
theorem mixedPackingPreDim_basisVec [∀ j, IsProbabilityMeasure (μ j)] [IsProbabilityMeasure ν]
    {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α) (i : Fin k) :
    mixedPackingPreDim μ ν (EuclideanSpace.single i (1 : ℝ)) (jointSupport μ ν) = 0 :=
  le_antisymm
    (mixedPackingPreDim_le_of_mixedPackingPre_lt_top μ ν _ hν
      ((mixedPackingPre_basisVec_le_one μ ν i le_rfl (jointSupport μ ν)).trans_lt
        ENNReal.one_lt_top))
    ((mixedHausdorffDim_basisVec μ ν hν i).symm.le.trans
      (mixedHausdorffDim_le_mixedPackingPreDim μ ν _ _))
/-- At each standard basis vector $e_i$, $B_\xi(S_\xi, e_i) = 0$. -/
theorem mixedPackingDim_basisVec [∀ j, IsProbabilityMeasure (μ j)] [IsProbabilityMeasure ν]
    {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α) (i : Fin k) :
    mixedPackingDim μ ν (EuclideanSpace.single i (1 : ℝ)) (jointSupport μ ν) = 0 :=
  le_antisymm
    ((mixedPackingDim_le_mixedPackingPreDim μ ν _ (jointSupport μ ν)).trans_eq
      (mixedPackingPreDim_basisVec μ ν hν i))
    ((mixedHausdorffDim_basisVec μ ν hν i).symm.le.trans
      (mixedHausdorffDim_le_mixedPackingDim μ ν _ (jointSupport μ ν)))

/-- Whenever $e_i \le q$ coordinatewise for some $i$, $\Delta_\xi(S_\xi, q) \le 0$. -/
theorem mixedPackingPreDim_le_zero_of_single_le [∀ j, IsProbabilityMeasure (μ j)]
    [IsProbabilityMeasure ν] {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α) {q : EuclideanSpace ℝ (Fin k)}
    (hq : ∃ i : Fin k, ∀ j, (EuclideanSpace.single i (1 : ℝ)).ofLp j ≤ q.ofLp j) :
    mixedPackingPreDim μ ν q (jointSupport μ ν) ≤ 0 :=
  let ⟨i, hi⟩ := hq
  (mixedPackingPreDim_anti_q μ ν hi _).trans_eq (mixedPackingPreDim_basisVec μ ν hν i)
/-- Whenever $k \ge 1$ and $1 \le q_j$ for all $j$, $\Delta_\xi(S_\xi, q) \le 0$. -/
theorem mixedPackingPreDim_le_zero_of_one_le [NeZero k] [∀ j, IsProbabilityMeasure (μ j)]
    [IsProbabilityMeasure ν] {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α)
    {q : EuclideanSpace ℝ (Fin k)} (hq : ∀ j, 1 ≤ q.ofLp j) :
    mixedPackingPreDim μ ν q (jointSupport μ ν) ≤ 0 := by
  refine mixedPackingPreDim_le_zero_of_single_le μ ν hν ⟨0, fun j ↦ ?_⟩
  by_cases hj : j = 0
  · subst hj; simpa using hq 0
  · simp only [PiLp.single_apply, hj, ↓reduceIte]; linarith [hq j]
/-- Whenever $k \ge 1$ and $1 \le q_j$ for all $j$, $B_\xi(S_\xi, q) \le 0$. -/
theorem mixedPackingDim_le_zero_of_one_le [NeZero k] [∀ j, IsProbabilityMeasure (μ j)]
    [IsProbabilityMeasure ν] {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α)
    {q : EuclideanSpace ℝ (Fin k)} (hq : ∀ j, 1 ≤ q.ofLp j) :
    mixedPackingDim μ ν q (jointSupport μ ν) ≤ 0 :=
  (mixedPackingDim_le_mixedPackingPreDim μ ν q _).trans
    (mixedPackingPreDim_le_zero_of_one_le μ ν hν hq)
/-- Whenever $k \ge 1$ and $1 \le q_j$ for all $j$, $b_\xi(S_\xi, q) \le 0$. -/
theorem mixedHausdorffDim_le_zero_of_one_le [NeZero k] [∀ j, IsProbabilityMeasure (μ j)]
    [IsProbabilityMeasure ν] {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α)
    {q : EuclideanSpace ℝ (Fin k)} (hq : ∀ j, 1 ≤ q.ofLp j) :
    mixedHausdorffDim μ ν q (jointSupport μ ν) ≤ 0 :=
  (mixedHausdorffDim_le_mixedPackingPreDim μ ν q _).trans
    (mixedPackingPreDim_le_zero_of_one_le μ ν hν hq)
/-- Whenever $q \le e_i$ coordinatewise for some $i$, $0 \le b_\xi(S_\xi, q)$. -/
theorem zero_le_mixedHausdorffDim_of_le_single [∀ j, IsProbabilityMeasure (μ j)]
    [IsProbabilityMeasure ν] {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α) {q : EuclideanSpace ℝ (Fin k)}
    (hq : ∃ i : Fin k, ∀ j, q.ofLp j ≤ (EuclideanSpace.single i (1 : ℝ)).ofLp j) :
    0 ≤ mixedHausdorffDim μ ν q (jointSupport μ ν) :=
  let ⟨i, hi⟩ := hq
  (mixedHausdorffDim_basisVec μ ν hν i).symm.le.trans (mixedHausdorffDim_anti_q μ ν hi _)
/-- Whenever $q \le e_i$ coordinatewise for some $i$, $0 \le B_\xi(S_\xi, q)$. -/
theorem zero_le_mixedPackingDim_of_le_single [∀ j, IsProbabilityMeasure (μ j)]
    [IsProbabilityMeasure ν] {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α) {q : EuclideanSpace ℝ (Fin k)}
    (hq : ∃ i : Fin k, ∀ j, q.ofLp j ≤ (EuclideanSpace.single i (1 : ℝ)).ofLp j) :
    0 ≤ mixedPackingDim μ ν q (jointSupport μ ν) :=
  (zero_le_mixedHausdorffDim_of_le_single μ ν hν hq).trans
    (mixedHausdorffDim_le_mixedPackingDim μ ν q _)
/-- Whenever $q \le e_i$ coordinatewise for some $i$, $0 \le \Delta_\xi(S_\xi, q)$. -/
theorem zero_le_mixedPackingPreDim_of_le_single [∀ j, IsProbabilityMeasure (μ j)]
    [IsProbabilityMeasure ν] {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α) {q : EuclideanSpace ℝ (Fin k)}
    (hq : ∃ i : Fin k, ∀ j, q.ofLp j ≤ (EuclideanSpace.single i (1 : ℝ)).ofLp j) :
    0 ≤ mixedPackingPreDim μ ν q (jointSupport μ ν) :=
  (zero_le_mixedHausdorffDim_of_le_single μ ν hν hq).trans
    (mixedHausdorffDim_le_mixedPackingPreDim μ ν q _)
/-- Whenever $q \le 0$ coordinatewise, $0 \le b_\xi(S_\xi, q)$ for every $k \in \mathbb{N}$. -/
theorem zero_le_mixedHausdorffDim_of_nonpos [∀ j, IsProbabilityMeasure (μ j)]
    [IsProbabilityMeasure ν] {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α)
    {q : EuclideanSpace ℝ (Fin k)} (hq : ∀ j, q.ofLp j ≤ 0) :
    0 ≤ mixedHausdorffDim μ ν q (jointSupport μ ν) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hq0 : q = 0 := by ext j; exact Fin.elim0 j
    have hsup : jointSupport μ ν = ν.support := by
      ext x; simp [jointSupport_def, vectorSupport_eq_iUnion]
    rw [hq0, hsup, mixedHausdorffDim_zero_support μ ν hν]; exact zero_le_one
  · have : NeZero k := ⟨hk.ne'⟩
    refine zero_le_mixedHausdorffDim_of_le_single μ ν hν ⟨0, fun j ↦ ?_⟩
    by_cases hj : j = 0
    · subst hj; simpa using (hq 0).trans zero_le_one
    · simp only [PiLp.single_apply, hj, ↓reduceIte]; exact hq j
/-- Single-component ($k = 1$) nonnegativity: whenever $q_0 \le 1$, $0 \le b_\xi(S_\xi, q)$. -/
theorem zero_le_mixedHausdorffDim_fin1_of_le_one
    (μ₁ : Fin 1 → Measure (EuclideanSpace ℝ (Fin d))) [∀ j, IsProbabilityMeasure (μ₁ j)]
    [IsProbabilityMeasure ν] {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α)
    {q : EuclideanSpace ℝ (Fin 1)} (hq : q.ofLp 0 ≤ 1) :
    0 ≤ mixedHausdorffDim μ₁ ν q (jointSupport μ₁ ν) :=
  zero_le_mixedHausdorffDim_of_le_single μ₁ ν hν ⟨0, fun j ↦ by fin_cases j; simpa using hq⟩

private lemma mixedBallWeight_const_support [IsProbabilityMeasure ν]
    (q : EuclideanSpace ℝ (Fin k)) (t : ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ ν.support) {r : ℝ} (hr : 0 < r) :
    mixedBallWeight (fun _ : Fin k ↦ ν) ν q t x r =
      mixedBallWeight (fun _ : Fin k ↦ ν) ν 0 ((∑ j : Fin k, q.ofLp j) + t) x r := by
  have hν0 : ν (Metric.ball x r) ≠ 0 := (measure_ball_pos_of_mem_support hx hr).ne'
  have hνtop : ν (Metric.ball x r) ≠ ⊤ := (prob_le_one.trans_lt ENNReal.one_lt_top).ne
  rw [mixedBallWeight_def, mixedBallWeight_zero_q,
    finset_prod_rpow_of_pos_ne_top _ hν0 hνtop, ← ENNReal.rpow_add _ _ hν0 hνtop]

private lemma sInf_cutoff_shift_one_sub {f g : ℝ → ℝ≥0∞} {σ : ℝ} (hfg : ∀ t, f t = g (σ + t))
    (htop : ∀ u : ℝ, (u : EReal) < 1 → g u = ⊤) (hzero : ∀ u : ℝ, (1 : EReal) < u → g u = 0) :
    sInf (((↑) : ℝ → EReal) '' {t : ℝ | f t = 0}) = ((1 - σ : ℝ) : EReal) :=
  (eq_cutoff_sInf_of_dichotomy
    (fun t ht ↦ (hfg t).trans (htop (σ + t) (by
      rw [← EReal.coe_one, EReal.coe_lt_coe_iff]; linarith [EReal.coe_lt_coe_iff.mp ht])))
    (fun t ht ↦ (hfg t).trans (hzero (σ + t) (by
      rw [← EReal.coe_one, EReal.coe_lt_coe_iff]; linarith [EReal.coe_lt_coe_iff.mp ht])))).symm

/-- Closed-form identity $b_{(\nu, \dots, \nu, \nu)}(\mathrm{supp}(\nu), q) = 1 - \sum_j q_j$. -/
theorem mixedHausdorffDim_const_support [IsProbabilityMeasure ν] {α : ℝ}
    (hν : IsQuasiAhlforsMeasure ν α) (q : EuclideanSpace ℝ (Fin k)) :
    mixedHausdorffDim (fun _ : Fin k ↦ ν) ν q ν.support =
      ((1 - ∑ j : Fin k, q.ofLp j : ℝ) : EReal) := by
  refine sInf_cutoff_shift_one_sub (fun t ↦ ?_)
    (fun u hu ↦ mixedHausdorffMeasure_eq_top_of_lt_mixedHausdorffDim (fun _ ↦ ν) ν 0 hν
      (by rwa [mixedHausdorffDim_zero_support (fun _ : Fin k ↦ ν) ν hν]))
    (fun u hu ↦ mixedHausdorffMeasure_eq_zero_of_mixedHausdorffDim_lt (fun _ ↦ ν) ν 0 hν
      (by rwa [mixedHausdorffDim_zero_support (fun _ : Fin k ↦ ν) ν hν]))
  simp only [mixedHausdorffMeasure_def, mixedHausdorffPre_def, mixedHausdorffPreAux_def]
  exact iSup_congr fun F ↦ iSup_congr fun hF ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦
    iInf_congr fun S ↦ iInf_congr fun x ↦ iInf_congr fun r ↦ iInf_congr fun hc ↦
      tsum_congr fun i ↦ mixedBallWeight_const_support ν q t (hF (hc.1 i.1 i.2).1)
        (hc.1 i.1 i.2).2.1
/-- Closed-form identity $\Delta_{(\nu, \dots, \nu, \nu)}(\mathrm{supp}(\nu), q) = 1 - \sum_j q_j$.
-/
theorem mixedPackingPreDim_const_support [IsProbabilityMeasure ν] {α : ℝ}
    (hν : IsQuasiAhlforsMeasure ν α) (q : EuclideanSpace ℝ (Fin k)) :
    mixedPackingPreDim (fun _ : Fin k ↦ ν) ν q ν.support =
      ((1 - ∑ j : Fin k, q.ofLp j : ℝ) : EReal) := by
  refine sInf_cutoff_shift_one_sub (fun t ↦ ?_)
    (fun u hu ↦ mixedPackingPre_eq_top_of_lt_mixedPackingPreDim (fun _ ↦ ν) ν 0 hν
      (by rwa [mixedPackingPreDim_zero_support (fun _ : Fin k ↦ ν) ν hν]))
    (fun u hu ↦ mixedPackingPre_eq_zero_of_mixedPackingPreDim_lt (fun _ ↦ ν) ν 0 hν
      (by rwa [mixedPackingPreDim_zero_support (fun _ : Fin k ↦ ν) ν hν]))
  simp only [mixedPackingPre_def, mixedPackingPreAux_def]
  exact iInf_congr fun _ ↦ iInf_congr fun _ ↦
    iSup_congr fun S ↦ iSup_congr fun x ↦ iSup_congr fun r ↦ iSup_congr fun hp ↦
      tsum_congr fun i ↦ mixedBallWeight_const_support ν q t (hp.1 i.1 i.2).1 (hp.1 i.1 i.2).2.1
/-- Closed-form identity $B_{(\nu, \dots, \nu, \nu)}(\mathrm{supp}(\nu), q) = 1 - \sum_j q_j$. -/
theorem mixedPackingDim_const_support [IsProbabilityMeasure ν] {α : ℝ}
    (hν : IsQuasiAhlforsMeasure ν α) (q : EuclideanSpace ℝ (Fin k)) :
    mixedPackingDim (fun _ : Fin k ↦ ν) ν q ν.support =
      ((1 - ∑ j : Fin k, q.ofLp j : ℝ) : EReal) :=
  le_antisymm
    ((mixedPackingDim_le_mixedPackingPreDim (fun _ ↦ ν) ν q ν.support).trans_eq
      (mixedPackingPreDim_const_support ν hν q))
    ((mixedHausdorffDim_const_support ν hν q).symm.le.trans
      (mixedHausdorffDim_le_mixedPackingDim (fun _ ↦ ν) ν q ν.support))
/-- Global convexity witness on $\mathbb{R}^k$ for normalized Lebesgue measure on
$\overline{B}(0, 1/2) \subseteq \mathbb{R}^1$. -/
theorem convexOn_univ_mixedPackingDim_volume_restrict (k : ℕ) :
    let ν₀ := volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))
    ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin k)))
      (fun q ↦ (mixedPackingDim (fun _ : Fin k ↦ ν₀) ν₀ q ν₀.support).toReal) := by
  let ν₀ := volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))
  have _ : IsProbabilityMeasure ν₀ := isProbabilityMeasure_volume_restrict_closedBall
  have hqa : IsQuasiAhlforsMeasure ν₀ 1 := isQuasiAhlforsMeasure_volume_restrict_closedBall
  have hsub : ν₀.support ⊆ commonSupport (fun _ : Fin k ↦ ν₀) ν₀ :=
    fun _ hx ↦ mem_commonSupport_iff.mpr ⟨fun _ ↦ hx, hx⟩
  refine convexOn_mixedPackingDim_toReal (fun _ ↦ ν₀) ν₀ hqa hsub convex_univ fun q _ ↦ ?_
  rw [mixedPackingDim_const_support ν₀ hqa q]; exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
/-- Concrete $d = 1, k = 2$ Ahlfors probability witness with $q_j < 1$ for all $j$ and
$b_\xi(S_\xi, q) = \Delta_\xi(S_\xi, q) = -1/2 < 0$. -/
theorem mixedHausdorffDim_lt_zero_of_coord_lt_one_fin2 :
    ∃ (μ : Fin 2 → Measure (EuclideanSpace ℝ (Fin 1)))
      (ν : Measure (EuclideanSpace ℝ (Fin 1))) (q : EuclideanSpace ℝ (Fin 2)),
      (∀ j, IsProbabilityMeasure (μ j)) ∧ IsProbabilityMeasure ν ∧
      (∀ j, IsAhlforsMeasure (μ j) 1) ∧ IsAhlforsMeasure ν 1 ∧ (∀ j : Fin 2, q.ofLp j < 1) ∧
      mixedHausdorffDim μ ν q (jointSupport μ ν) < 0 ∧
      mixedPackingPreDim μ ν q (jointSupport μ ν) < 0 := by
  let ν₀ := volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))
  have hprob : IsProbabilityMeasure ν₀ := isProbabilityMeasure_volume_restrict_closedBall
  have hahl : IsAhlforsMeasure ν₀ 1 := isAhlforsMeasure_volume_restrict_closedBall
  let q : EuclideanSpace ℝ (Fin 2) :=
    (3 / 4 : ℝ) • (EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ))
  have hq_lt : ∀ j : Fin 2, q.ofLp j < 1 := fun j ↦ by fin_cases j <;> simp [q] <;> norm_num
  have hsup : jointSupport (fun _ : Fin 2 ↦ ν₀) ν₀ = ν₀.support := by
    ext x; simp [jointSupport_def, vectorSupport_eq_iUnion]
  have hsum : (∑ j : Fin 2, q.ofLp j) = 3 / 2 := by rw [Fin.sum_univ_two]; simp [q]; norm_num
  refine ⟨fun _ ↦ ν₀, ν₀, q, fun _ ↦ hprob, hprob, fun _ ↦ hahl, hahl, hq_lt, ?_, ?_⟩
  · rw [hsup, mixedHausdorffDim_const_support ν₀ hahl.isQuasiAhlforsMeasure q, hsum,
      ← EReal.coe_zero, EReal.coe_lt_coe_iff]; norm_num
  · rw [hsup, mixedPackingPreDim_const_support ν₀ hahl.isQuasiAhlforsMeasure q, hsum,
      ← EReal.coe_zero, EReal.coe_lt_coe_iff]; norm_num

end BasisVectorAndRegimeBounds

end Papers.arxiv_2103_05466
