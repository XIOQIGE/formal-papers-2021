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
public import Papers.arxiv_2103_05466.Dimensions
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Covering.Vitali

/-!
# Doubling Regularity, Mixed Convexity, and Sign-Regime Dimension Bounds

Doubling probability measures, Vitali mixed Hausdorff–packing pseudo-convexity, and sign-regime
dimension inequalities (`arXiv:2103.05466v1`, Section 3.3) under standard Lean axioms:
1. **Doubling**: `IsDoublingOn`, `IsUnifDoublingOn`, `doublingIndex` ($T_a(\mu, E)$),
   `IsDoublingMeasure` ($P_D$), `IsQuasiAhlforsDoubling` ($\mathcal{QAHP}_D$), bridges, witnesses.
2. **Pseudo-convexity**: $b_\xi(E, ap + (1 - a)q) \le a B_\xi(E, p) + (1 - a) b_\xi(E, q)$ on
   `commonSupport μ ν` (and on `ν.support` for nonnegative exponents $p, q \ge 0$).
3. **Sign-regime bounds**: nonpositive and $[0, 1]^k$ bounds on arbitrary subsets of
   $\mathrm{supp}(\nu)$ (hence $S_\mu \cap S_\nu$) and repaired $k = 1$ lower bounds on $S_\xi$ for
   $q_0 \ge 1$.

## Main declarations

`IsDoublingOn`, `IsDoublingOn.of_inter_support`, `IsUnifDoublingOn`, `doublingIndex`,
`IsDoublingMeasure`, `IsDoublingMeasure.isDoublingOn_any`, `IsQuasiAhlforsDoubling`,
`isUnifDoublingOn_iff_of_one_lt`, `doublingIndex_lt_top_iff_isUnifDoublingOn`,
`IsAhlforsMeasure.isDoublingMeasure`, `mixedHausdorffDim_convex_le`,
`mixedHausdorffDim_convex_le_ereal`, `mixedHausdorffDim_convex_le_add`,
`mixedHausdorffDim_convex_le_toReal`, `mixedPackingDim_convex_le_of_nonneg`,
`mixedHausdorffDim_convex_le_of_nonneg`, `mul_nuHausdorffDim_le_mixedHausdorffDim_of_nonpos`,
`mixedHausdorffDim_le_mul_nuHausdorffDim_of_mem_Icc`,
`mul_nuPackingDim_le_mixedPackingDim_of_nonpos`, `mixedPackingDim_le_mul_nuPackingDim_of_mem_Icc`,
`one_sub_mul_nuPackingDim_le_mixedHausdorffDim_fin1`,
`one_sub_mul_nuPackingDim_le_mixedPackingDim_fin1`, `one_sub_mul_dim_le_mixedHausdorffDim_fin1`,
`one_sub_mul_dim_le_mixedPackingDim_fin1`, `counterexample_signRegime_ge_one_fin2`.

## Source correspondence

`main.tex` (`arXiv:2103.05466v1`) lines 530–685
(`\label{pseudo-convexity-coupure-bmunu}`, `\label{corollaire-1-coupures}`,
`\label{corollaire-2-coupures}`).

## Formalization notes

- Prop. 3.2 (`arXiv:2103.05466v1`): doubling of $\mu_j$ (when $(ap + (1 - a)q)_j > 0$) and
  $E \subseteq \mathrm{commonSupport}(\mu, \nu)$ (for mixed-sign $p, q$) made explicit; see
  `README.md` (`## Formalization Notes`) and `ErrataConvexityAndFormalism.lean`.
- Thms. 3.4–3.5: items 1–2 hold on $E \subseteq S_\mu \cap S_\nu$ (with $\mu \in P_D(\mathbb{R}^d)$
  needed only in Thm. 3.4 item 2); item 3 fails for $k \ge 2$
  (`counterexample_signRegime_ge_one_fin2`) and proper subsets for $k = 1$; repaired $k = 1$,
  $E = S_\xi$ lower bounds proved.
-/

@[expose] public section

open Filter Function Metric MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2103_05466

/-! ### Private Measure, Power, Hölder, and Volume Helpers -/

private lemma measure_ball_pos_of_mem_support {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hx : x ∈ μ.support) (hr : 0 < r) : 0 < μ (ball x r) :=
  (Measure.mem_support_iff_forall x).mp hx (ball x r) (Metric.ball_mem_nhds x hr)
private lemma prob_le_one' {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] {s : Set (EuclideanSpace ℝ (Fin d))} : μ s ≤ 1 := prob_le_one
private lemma rpow_le_rpow_of_nonpos {a b : ℝ≥0∞} {p : ℝ} (hp : p ≤ 0) (hab : a ≤ b) :
    b ^ p ≤ a ^ p := by simpa [ENNReal.rpow_neg] using
  ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hab (neg_nonneg.mpr hp))
private lemma rpow_anti_of_le_one {u : ℝ≥0∞} {a b : ℝ} (hu : u ≤ 1) (hab : a ≤ b) :
    u ^ b ≤ u ^ a := by
  rcases eq_or_ne u 0 with rfl | hu0
  · rcases lt_trichotomy a 0 with ha | rfl | ha
    · rw [ENNReal.zero_rpow_of_neg ha]; exact le_top
    · rcases eq_or_lt_of_le hab with rfl | hb; · exact le_rfl
      · simp [ENNReal.zero_rpow_of_pos hb]
    · simp [ENNReal.zero_rpow_of_pos ha, ENNReal.zero_rpow_of_pos (ha.trans_le hab)]
  · calc u ^ b = u ^ (a + (b - a)) := by rw [add_sub_cancel]
      _ = u ^ a * u ^ (b - a) := ENNReal.rpow_add a (b - a) hu0 (hu.trans_lt ENNReal.one_lt_top).ne
      _ ≤ u ^ a * 1 := mul_le_mul' le_rfl
          (by simpa using ENNReal.rpow_le_rpow hu (sub_nonneg.mpr hab))
      _ = u ^ a := mul_one _
private lemma rpow_convex_combo_of_pos_ne_top {u : ℝ≥0∞} (hu0 : u ≠ 0) (hutop : u ≠ ⊤)
    (a b α : ℝ) : u ^ (α * a + (1 - α) * b) = (u ^ a) ^ α * (u ^ b) ^ (1 - α) := by
  rw [ENNReal.rpow_add _ _ hu0 hutop, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    mul_comm a α, mul_comm b (1 - α)]
private lemma finset_prod_rpow_distrib {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞)
    {α : ℝ} (hα : 0 ≤ α) : (∏ i ∈ s, f i) ^ α = ∏ i ∈ s, (f i) ^ α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ENNReal.mul_rpow_of_nonneg _ _ hα, ih]
private lemma rpow_convex_combo_of_nonneg_ne_top {u : ℝ≥0∞} (hutop : u ≠ ⊤)
    {a b α : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hα0 : 0 < α) (hα1 : α < 1) :
    u ^ (α * a + (1 - α) * b) = (u ^ a) ^ α * (u ^ b) ^ (1 - α) := by
  rcases eq_or_ne u 0 with rfl | hu0
  · have h1α : 0 < 1 - α := sub_pos.mpr hα1
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · simp
      · rw [ENNReal.zero_rpow_of_pos (by nlinarith), ENNReal.zero_rpow_of_pos hb_pos,
          ENNReal.zero_rpow_of_pos h1α, mul_zero]
    · rw [ENNReal.zero_rpow_of_pos (by nlinarith), ENNReal.zero_rpow_of_pos ha_pos,
        ENNReal.zero_rpow_of_pos hα0, zero_mul]
  · exact rpow_convex_combo_of_pos_ne_top hu0 hutop a b α
private lemma tsum_rpow_mul_rpow_le {ι : Type*} (u v : ι → ℝ≥0∞) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    (∑' i, (u i) ^ α * (v i) ^ (1 - α)) ≤ (∑' i, u i) ^ α * (∑' i, v i) ^ (1 - α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hpq : (α⁻¹).HolderConjugate ((1 - α)⁻¹) := ⟨by simp, inv_pos.mpr hα0, inv_pos.mpr h1α⟩
  rw [tsum_eq_iSup_sum]; refine iSup_le fun s ↦ ?_
  have hfin := ENNReal.inner_le_Lp_mul_Lq s (fun i ↦ (u i) ^ α) (fun i ↦ (v i) ^ (1 - α)) hpq
  simp only [← ENNReal.rpow_mul, mul_inv_cancel₀ hα0.ne', mul_inv_cancel₀ h1α.ne', ENNReal.rpow_one,
    one_div, inv_inv] at hfin
  have hu : (∑ i ∈ s, u i) ^ α ≤ (∑' i, u i) ^ α := ENNReal.rpow_le_rpow
    (by rw [tsum_eq_iSup_sum]; exact le_iSup (fun t : Finset ι ↦ ∑ i ∈ t, u i) s) hα0.le
  have hv : (∑ i ∈ s, v i) ^ (1 - α) ≤ (∑' i, v i) ^ (1 - α) := ENNReal.rpow_le_rpow
    (by rw [tsum_eq_iSup_sum]; exact le_iSup (fun t : Finset ι ↦ ∑ i ∈ t, v i) s) h1α.le
  exact hfin.trans (mul_le_mul' hu hv)
private lemma tsum_half_pow_succ_ennreal : (∑' i : ℕ, (1 / 2 : ℝ≥0∞) ^ (i + 1)) = 1 := by
  simp_rw [fun i : ℕ ↦ pow_succ' (1 / 2 : ℝ≥0∞) i, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  rw [show (1 : ℝ≥0∞) - 1 / 2 = 1 / 2 by simp, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
private lemma exists_real_btwn_ereal {a b : EReal} (hab : a < b) :
    ∃ t : ℝ, a < (t : EReal) ∧ (t : EReal) < b := by
  induction a using EReal.rec with
  | bot => induction b using EReal.rec with
    | bot => exact (lt_irrefl ⊥ hab).elim
    | coe y => exact ⟨y - 1, EReal.bot_lt_coe _, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    | top => exact ⟨0, EReal.bot_lt_coe 0, EReal.coe_lt_top 0⟩
  | coe x => induction b using EReal.rec with
    | bot => exact (not_lt_bot hab).elim
    | coe y => exact ⟨(x + y) / 2,
        EReal.coe_lt_coe_iff.mpr (by linarith [EReal.coe_lt_coe_iff.mp hab]),
        EReal.coe_lt_coe_iff.mpr (by linarith [EReal.coe_lt_coe_iff.mp hab])⟩
    | top => exact ⟨x + 1, EReal.coe_lt_coe_iff.mpr (by linarith), EReal.coe_lt_top _⟩
  | top => exact (not_top_lt hab).elim
private lemma ereal_toReal_le_of_le_coe {x : EReal} {b : ℝ} (hbot : x ≠ ⊥)
    (hle : x ≤ (b : EReal)) : x.toReal ≤ b := by
  rcases eq_or_ne x ⊤ with rfl | htop; · exact absurd hle (not_le_of_gt (EReal.coe_lt_top b))
  · rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff] at hle; exact hle
private lemma ereal_le_coe_of_forall_lt {x : EReal} {b : ℝ} (h : ∀ t : ℝ, x < (t : EReal) → b ≤ t) :
    (b : EReal) ≤ x := by
  by_contra hlt; push Not at hlt; obtain ⟨t, hxt, htb⟩ := exists_real_btwn_ereal hlt
  exact (EReal.coe_lt_coe_iff.mp htb).not_ge (h t hxt)
private lemma coe_le_ereal_of_forall_add_pos {x : EReal} {a : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → x ≤ ((a + ε : ℝ) : EReal)) : x ≤ (a : EReal) := by
  induction x using EReal.rec with
  | bot => exact bot_le
  | coe y =>
    exact EReal.coe_le_coe_iff.mpr
      (le_of_forall_pos_le_add fun ε hε ↦ EReal.coe_le_coe_iff.mp (h ε hε))
  | top => exact absurd (h 1 zero_lt_one) (not_le_of_gt (EReal.coe_lt_top _))

/-! ### Doubling Probability Measures -/

section DoublingMeasures

/-- Pointwise local ball-doubling on $E \subseteq \mathbb{R}^d$. -/
def IsDoublingOn {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (E : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ x ∈ E, ∃ C ≥ (1 : ℝ), ∃ r₀ > (0 : ℝ), ∀ r : ℝ, 0 < r → r < r₀ →
    μ (ball x (5 * r)) ≤ ENNReal.ofReal C * μ (ball x r)
/-- Definitional unfolding of `IsDoublingOn`. -/
theorem isDoublingOn_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (E : Set (EuclideanSpace ℝ (Fin d))) : IsDoublingOn μ E =
      (∀ x ∈ E, ∃ C ≥ (1 : ℝ), ∃ r₀ > (0 : ℝ), ∀ r : ℝ, 0 < r → r < r₀ →
        μ (ball x (5 * r)) ≤ ENNReal.ofReal C * μ (ball x r)) := rfl
/-- Characterization of `IsDoublingOn`. -/
@[simp, grind =] theorem isDoublingOn_iff {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {E : Set (EuclideanSpace ℝ (Fin d))} : IsDoublingOn μ E ↔
      ∀ x ∈ E, ∃ C ≥ (1 : ℝ), ∃ r₀ > (0 : ℝ), ∀ r : ℝ, 0 < r → r < r₀ →
        μ (ball x (5 * r)) ≤ ENNReal.ofReal C * μ (ball x r) := Iff.rfl
/-- Subset monotonicity of `IsDoublingOn`. -/
theorem IsDoublingOn.mono_set {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {E F : Set (EuclideanSpace ℝ (Fin d))} (h : IsDoublingOn μ F) (hEF : E ⊆ F) :
    IsDoublingOn μ E := fun x hx ↦ h x (hEF hx)
/-- Uniform scale-$a$ ball-doubling on $E \subseteq \mathbb{R}^d$ ($a > 1$). -/
def IsUnifDoublingOn {d : ℕ} (a : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (E : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  1 < a ∧ ∃ C ≥ (1 : ℝ), ∃ r₀ > (0 : ℝ), ∀ x ∈ E, ∀ r : ℝ, 0 < r → r < r₀ →
    μ (ball x (a * r)) ≤ ENNReal.ofReal C * μ (ball x r)
/-- Definitional unfolding of `IsUnifDoublingOn`. -/
theorem isUnifDoublingOn_def {d : ℕ} (a : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (E : Set (EuclideanSpace ℝ (Fin d))) : IsUnifDoublingOn a μ E = (1 < a ∧ ∃ C ≥ (1 : ℝ),
      ∃ r₀ > (0 : ℝ), ∀ x ∈ E, ∀ r : ℝ, 0 < r → r < r₀ →
        μ (ball x (a * r)) ≤ ENNReal.ofReal C * μ (ball x r)) := rfl
/-- Characterization of `IsUnifDoublingOn`. -/
@[simp, grind =] theorem isUnifDoublingOn_iff {d : ℕ} {a : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {E : Set (EuclideanSpace ℝ (Fin d))} :
    IsUnifDoublingOn a μ E ↔ 1 < a ∧ ∃ C ≥ (1 : ℝ), ∃ r₀ > (0 : ℝ), ∀ x ∈ E, ∀ r : ℝ,
      0 < r → r < r₀ → μ (ball x (a * r)) ≤ ENNReal.ofReal C * μ (ball x r) := Iff.rfl
/-- Subset monotonicity of `IsUnifDoublingOn`. -/
theorem IsUnifDoublingOn.mono_set {d : ℕ} {a : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {E F : Set (EuclideanSpace ℝ (Fin d))} (h : IsUnifDoublingOn a μ F) (hEF : E ⊆ F) :
    IsUnifDoublingOn a μ E :=
  ⟨h.1, let ⟨C, hC, r₀, hr₀, hball⟩ := h.2; ⟨C, hC, r₀, hr₀, fun x hx ↦ hball x (hEF hx)⟩⟩
private lemma isUnifDoublingOn_mono_scale {d : ℕ} {a b : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {E : Set (EuclideanSpace ℝ (Fin d))}
    (hb : 1 < b) (h : IsUnifDoublingOn a μ E) : IsUnifDoublingOn b μ E := by
  obtain ⟨ha, C, hC, r₀, hr₀, hball⟩ := h; obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt b ha
  have ha_pos : 0 < a := zero_lt_one.trans ha
  have hiter : ∀ m ≤ n, ∀ x ∈ E, ∀ r, 0 < r → r < r₀ / a ^ n →
      μ (ball x (a ^ m * r)) ≤ ENNReal.ofReal (C ^ m) * μ (ball x r) := by
    intro m hm x hx r hr hrr₀; induction m with
    | zero => simp
    | succ m ih =>
      have ham_lt : a ^ m * r < r₀ := (mul_lt_mul_of_pos_left hrr₀ (pow_pos ha_pos m)).trans_le
        (by rw [show a ^ m * (r₀ / a ^ n) = r₀ * (a ^ m / a ^ n) by ring]
            exact mul_le_of_le_one_right hr₀.le ((div_le_one (pow_pos ha_pos n)).mpr
              (pow_le_pow_right₀ ha.le (Nat.le_of_succ_le hm))))
      calc μ (ball x (a ^ (m + 1) * r)) = μ (ball x (a * (a ^ m * r))) := by ring_nf
        _ ≤ ENNReal.ofReal C * μ (ball x (a ^ m * r)) :=
            hball x hx _ (mul_pos (pow_pos ha_pos m) hr) ham_lt
        _ ≤ ENNReal.ofReal C * (ENNReal.ofReal (C ^ m) * μ (ball x r)) :=
            mul_le_mul' le_rfl (ih (Nat.le_of_succ_le hm))
        _ = ENNReal.ofReal (C ^ (m + 1)) * μ (ball x r) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), pow_succ']
  refine ⟨hb, C ^ n, one_le_pow₀ hC, r₀ / a ^ n, div_pos hr₀ (pow_pos ha_pos n),
    fun x hx r hr hrr₀ ↦ (measure_mono (Metric.ball_subset_ball
      (mul_le_mul_of_nonneg_right hn.le hr.le))).trans (hiter n le_rfl x hx r hr hrr₀)⟩
/-- Independence of the dilation factor $a > 1$ for uniform local ball-doubling on $E$. -/
theorem isUnifDoublingOn_iff_of_one_lt {d : ℕ} {a b : ℝ} (ha : 1 < a) (hb : 1 < b)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (E : Set (EuclideanSpace ℝ (Fin d))) :
    IsUnifDoublingOn a μ E ↔ IsUnifDoublingOn b μ E :=
  ⟨isUnifDoublingOn_mono_scale hb, isUnifDoublingOn_mono_scale ha⟩
/-- Uniform scale-$5$ doubling on $E$ implies `IsDoublingOn` on $E$. -/
theorem IsUnifDoublingOn.isDoublingOn {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {E : Set (EuclideanSpace ℝ (Fin d))} (h : IsUnifDoublingOn 5 μ E) : IsDoublingOn μ E :=
  let ⟨C, hC, r₀, hr₀, hball⟩ := h.2; fun x hx ↦ ⟨C, hC, r₀, hr₀, hball x hx⟩
/-- Doubling ratio limsup $T_a(\mu, E) := \limsup_{r \downarrow 0} \sup_{x \in E}
\frac{\mu(B(x, ar))}{\mu(B(x, r))}$. -/
noncomputable def doublingIndex {d : ℕ} (a : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (E : Set (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  Filter.limsup (fun r : ℝ ↦ ⨆ x ∈ E, μ (ball x (a * r)) / μ (ball x r)) (𝓝[>] 0)
/-- Definitional unfolding of `doublingIndex`. -/
theorem doublingIndex_def {d : ℕ} (a : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (E : Set (EuclideanSpace ℝ (Fin d))) : doublingIndex a μ E = Filter.limsup
      (fun r : ℝ ↦ ⨆ x ∈ E, μ (ball x (a * r)) / μ (ball x r)) (𝓝[>] 0) := rfl
/-- For finite measures and $E \subseteq \mathrm{supp}(\mu)$, $T_a(\mu, E) < \infty$ iff
`IsUnifDoublingOn a μ E`. -/
theorem doublingIndex_lt_top_iff_isUnifDoublingOn {d : ℕ} {a : ℝ} (ha : 1 < a)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : E ⊆ μ.support) :
    doublingIndex a μ E < ⊤ ↔ IsUnifDoublingOn a μ E := by
  constructor
  · intro hlt; let C : ℝ := max 1 ((doublingIndex a μ E).toReal + 1)
    have hlt_C : doublingIndex a μ E < ENNReal.ofReal C := by
      rw [← ENNReal.ofReal_toReal hlt.ne, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
      exact lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    obtain ⟨r₀, hr₀, hIoc⟩ :=
      mem_nhdsGT_iff_exists_Ioc_subset.mp (Filter.eventually_lt_of_limsup_lt hlt_C)
    refine ⟨ha, C, le_max_left _ _, r₀, hr₀, fun x hx r hr hrr₀ ↦ ?_⟩
    have hdiv_le : μ (ball x (a * r)) / μ (ball x r) ≤ ENNReal.ofReal C :=
      (le_iSup₂ (f := fun y _ ↦ μ (ball y (a * r)) / μ (ball y r)) x hx).trans
        (hIoc ⟨hr, hrr₀.le⟩).le
    have hmul : μ (ball x (a * r)) = (μ (ball x (a * r)) / μ (ball x r)) * μ (ball x r) :=
      (ENNReal.div_mul_cancel (measure_ball_pos_of_mem_support (hE hx) hr).ne'
        (measure_lt_top μ _).ne).symm
    exact hmul.le.trans (mul_le_mul' hdiv_le le_rfl)
  · rintro ⟨_, C, _, r₀, hr₀, hball⟩
    refine (Filter.limsup_le_of_le (a := ENNReal.ofReal C) (by isBoundedDefault) ?_).trans_lt
      ENNReal.ofReal_lt_top
    filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr; refine iSup₂_le fun x hx ↦ ?_
    exact (ENNReal.div_le_div_right (hball x hx r hr.1 hr.2) _).trans_eq
      (ENNReal.mul_div_cancel_right (measure_ball_pos_of_mem_support (hE hx) hr.1).ne'
        (measure_lt_top μ _).ne)
/-- Scale independence of finiteness of `doublingIndex` for finite measures on their support. -/
theorem doublingIndex_lt_top_iff_of_one_lt {d : ℕ} {a b : ℝ} (ha : 1 < a) (hb : 1 < b)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : E ⊆ μ.support) :
    doublingIndex a μ E < ⊤ ↔ doublingIndex b μ E < ⊤ :=
  (doublingIndex_lt_top_iff_isUnifDoublingOn ha μ hE).trans <| (isUnifDoublingOn_iff_of_one_lt ha hb
    μ E).trans (doublingIndex_lt_top_iff_isUnifDoublingOn hb μ hE).symm
/-- A Borel measure belongs to $P_D$ if uniformly locally ball-doubling on its support. -/
def IsDoublingMeasure {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsUnifDoublingOn 5 μ μ.support
/-- Definitional unfolding of `IsDoublingMeasure`. -/
theorem isDoublingMeasure_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    IsDoublingMeasure μ = IsUnifDoublingOn 5 μ μ.support := rfl
/-- Characterization of `IsDoublingMeasure`. -/
@[simp, grind =] theorem isDoublingMeasure_iff {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} :
    IsDoublingMeasure μ ↔ IsUnifDoublingOn 5 μ μ.support := Iff.rfl
/-- Characterization of `IsDoublingMeasure` via $T_a(\mu, \mathrm{supp}(\mu)) < \infty$. -/
theorem isDoublingMeasure_iff_exists_doublingIndex_lt_top {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] :
    IsDoublingMeasure μ ↔ ∃ a > 1, doublingIndex a μ μ.support < ⊤ :=
  ⟨fun h ↦ ⟨5, by norm_num, (doublingIndex_lt_top_iff_isUnifDoublingOn (by norm_num) μ
    Subset.rfl).mpr h⟩, fun ⟨a, ha, hidx⟩ ↦ (isUnifDoublingOn_iff_of_one_lt ha (by norm_num)
    μ μ.support).mp ((doublingIndex_lt_top_iff_isUnifDoublingOn ha μ Subset.rfl).mp hidx)⟩
/-- A doubling measure is locally ball-doubling on any subset of its support. -/
theorem IsDoublingMeasure.isDoublingOn {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsDoublingMeasure μ) {E : Set (EuclideanSpace ℝ (Fin d))} (hE : E ⊆ μ.support) :
    IsDoublingOn μ E := (IsUnifDoublingOn.isDoublingOn hμ).mono_set hE
/-- Local ball-doubling on $E \cap \mathrm{supp}(\mu)$ extends to $E$ since small balls outside the
closed support have measure zero. -/
theorem IsDoublingOn.of_inter_support {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {E : Set (EuclideanSpace ℝ (Fin d))} (h : IsDoublingOn μ (E ∩ μ.support)) :
    IsDoublingOn μ E := fun x hx ↦ by
  by_cases hxs : x ∈ μ.support
  · exact h x ⟨hx, hxs⟩
  · obtain ⟨U, hUx, hU0⟩ := Measure.notMem_support_iff_exists.mp hxs
    obtain ⟨δ, hδ, hball_U⟩ := Metric.mem_nhds_iff.mp hUx
    exact ⟨1, le_rfl, δ / 5, by positivity, fun r _ hrδ ↦ by
      rw [measure_mono_null ((Metric.ball_subset_ball (by linarith)).trans hball_U) hU0]
      exact zero_le⟩
/-- Every doubling measure (`IsDoublingMeasure`) satisfies `IsDoublingOn` on any set $E$. -/
theorem IsDoublingMeasure.isDoublingOn_any {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsDoublingMeasure μ) (E : Set (EuclideanSpace ℝ (Fin d))) : IsDoublingOn μ E :=
  IsDoublingOn.of_inter_support (hμ.isDoublingOn inter_subset_right)
/-- A measure belongs to $\mathcal{QAHP}_D(\mathbb{R}^d)$ if quasi-Ahlfors and doubling. -/
def IsQuasiAhlforsDoubling {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d))) (α : ℝ) : Prop :=
  IsQuasiAhlforsMeasure ν α ∧ IsDoublingMeasure ν
/-- Definitional unfolding of `IsQuasiAhlforsDoubling`. -/
theorem isQuasiAhlforsDoubling_def {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d))) (α : ℝ) :
    IsQuasiAhlforsDoubling ν α = (IsQuasiAhlforsMeasure ν α ∧ IsDoublingMeasure ν) := rfl
/-- Characterization of `IsQuasiAhlforsDoubling`. -/
@[simp, grind =] theorem isQuasiAhlforsDoubling_iff {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {α : ℝ} :
    IsQuasiAhlforsDoubling ν α ↔ IsQuasiAhlforsMeasure ν α ∧ IsDoublingMeasure ν := Iff.rfl
/-- Projection from `IsQuasiAhlforsDoubling` to `IsQuasiAhlforsMeasure`. -/
theorem IsQuasiAhlforsDoubling.isQuasiAhlforsMeasure {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {α : ℝ} (hν : IsQuasiAhlforsDoubling ν α) :
    IsQuasiAhlforsMeasure ν α := hν.1
/-- Projection from `IsQuasiAhlforsDoubling` to `IsDoublingMeasure`. -/
theorem IsQuasiAhlforsDoubling.isDoublingMeasure {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {α : ℝ} (hν : IsQuasiAhlforsDoubling ν α) :
    IsDoublingMeasure ν := hν.2
/-- Bridge: `IsUnifLocDoublingMeasure` implies `IsUnifDoublingOn` on `Set.univ`. -/
theorem isUnifDoublingOn_univ_of_isUnifLocDoublingMeasure {d : ℕ} {a : ℝ} (ha : 1 < a)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsUnifLocDoublingMeasure μ] :
    IsUnifDoublingOn a μ Set.univ := by
  let K : ℝ := 2 * a; let C : ℝ := (IsUnifLocDoublingMeasure.scalingConstantOf μ K : ℝ)
  refine ⟨ha, C, by exact_mod_cast IsUnifLocDoublingMeasure.one_le_scalingConstantOf μ K,
    2 * IsUnifLocDoublingMeasure.scalingScaleOf μ K,
    mul_pos two_pos (IsUnifLocDoublingMeasure.scalingScaleOf_pos μ K), fun x _ r hr hrr₀ ↦ ?_⟩
  have hcb := IsUnifLocDoublingMeasure.measure_mul_le_scalingConstantOf_mul (μ := μ) (x := x)
    ⟨by linarith, le_rfl⟩ (by linarith : r / 2 ≤ IsUnifLocDoublingMeasure.scalingScaleOf μ K)
  rw [show K * (r / 2) = a * r by dsimp [K]; ring] at hcb
  exact (measure_mono Metric.ball_subset_closedBall).trans (hcb.trans (by
    dsimp [C]; rw [ENNReal.ofReal_coe_nnreal]
    exact mul_le_mul' le_rfl (measure_mono (Metric.closedBall_subset_ball (by linarith)))))
/-- Bridge: `IsUnifLocDoublingMeasure` implies `IsDoublingOn` on `Set.univ`. -/
theorem isDoublingOn_univ_of_isUnifLocDoublingMeasure {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsUnifLocDoublingMeasure μ] :
    IsDoublingOn μ Set.univ :=
  (isUnifDoublingOn_univ_of_isUnifLocDoublingMeasure (by norm_num) μ).isDoublingOn
/-- Bridge: `IsUnifLocDoublingMeasure` implies `IsDoublingMeasure`. -/
theorem isDoublingMeasure_of_isUnifLocDoublingMeasure {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsUnifLocDoublingMeasure μ] : IsDoublingMeasure μ :=
  (isUnifDoublingOn_univ_of_isUnifLocDoublingMeasure (by norm_num) μ).mono_set (subset_univ _)
/-- Bridge: any Ahlfors measure of index $\alpha > 0$ satisfies `IsDoublingMeasure`. -/
theorem IsAhlforsMeasure.isDoublingMeasure {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {α : ℝ} (hν : IsAhlforsMeasure ν α) :
    IsDoublingMeasure ν := by
  obtain ⟨hqa, c, hc, δ₂, hδ₂, hlow⟩ := hν; obtain ⟨M, hM, δ₁, hδ₁, hball⟩ := hqa.exists_bound_ball
  refine ⟨by norm_num, max 1 (M * (10 : ℝ) ^ α / c), le_max_left _ _, min (δ₁ / 10) δ₂,
    lt_min (by positivity) hδ₂, fun x hx r hr hrr₀ ↦ ?_⟩
  have hup := hball x (5 * r) (by positivity) (by linarith [hrr₀.trans_le (min_le_left _ _)])
  have h_eq1 : ENNReal.ofReal M * ENNReal.ofReal (2 * (5 * r)) ^ α =
      ENNReal.ofReal (M * (10 : ℝ) ^ α / c) * ENNReal.ofReal (c * r ^ α) := by
    rw [ENNReal.ofReal_rpow_of_pos (by positivity), show 2 * (5 * r) = 10 * r by ring, Real.mul_rpow
      (by norm_num) hr.le, ← ENNReal.ofReal_mul hM.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp [hc.ne']
  exact (hup.trans_eq h_eq1).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _))
    (hlow x hx r hr (hrr₀.trans_le (min_le_right _ _))))
/-- Bridge: any Ahlfors measure satisfies `IsDoublingOn` on its support. -/
theorem IsAhlforsMeasure.isDoublingOn {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    (hν : IsAhlforsMeasure ν α) : IsDoublingOn ν ν.support :=
  hν.isDoublingMeasure.isDoublingOn Subset.rfl
/-- Bridge: any Ahlfors measure satisfies `IsQuasiAhlforsDoubling`. -/
theorem IsAhlforsMeasure.isQuasiAhlforsDoubling {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {α : ℝ} (hν : IsAhlforsMeasure ν α) : IsQuasiAhlforsDoubling ν α :=
  ⟨hν.isQuasiAhlforsMeasure, hν.isDoublingMeasure⟩
/-- Positive witness: `volume.restrict (closedBall 0 (1 / 2))` satisfies `IsDoublingMeasure`. -/
theorem isDoublingMeasure_volume_restrict_closedBall : IsDoublingMeasure (volume.restrict
    (closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))) :=
  isAhlforsMeasure_volume_restrict_closedBall.isDoublingMeasure
/-- Positive witness: `volume.restrict (closedBall 0 (1 / 2))` satisfies `IsDoublingOn`. -/
theorem isDoublingOn_volume_restrict_closedBall :
    IsDoublingOn (volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2)))
      (volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))).support :=
  isAhlforsMeasure_volume_restrict_closedBall.isDoublingOn
/-- Positive witness: `volume.restrict (closedBall 0 (1 / 2))` is `IsQuasiAhlforsDoubling 1`. -/
theorem isQuasiAhlforsDoubling_volume_restrict_closedBall : IsQuasiAhlforsDoubling
    (volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))) 1 :=
  isAhlforsMeasure_volume_restrict_closedBall.isQuasiAhlforsDoubling

end DoublingMeasures

/-! ### Mixed Hausdorff–Packing Pseudo-Convexity -/

section PseudoConvexity

variable {d k : ℕ} (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
  (ν : Measure (EuclideanSpace ℝ (Fin d)))

private lemma mixedBallWeight_enlarge_le {q : EuclideanSpace ℝ (Fin k)} {t m : ℝ} (hm1 : 1 ≤ m)
    {x : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hμ_dbl : ∀ j : Fin k, 0 < q.ofLp j →
      μ j (ball x (5 * r)) ≤ ENNReal.ofReal m * μ j (ball x r))
    (hν_dbl : ν (ball x (5 * r)) ≤ ENNReal.ofReal m * ν (ball x r)) :
    mixedBallWeight μ ν q t x (5 * r) ≤ ENNReal.ofReal (m ^ ((∑ j : Fin k, max (q.ofLp j) 0) +
      max t 0)) * mixedBallWeight μ ν q t x r := by
  have hm_pos : 0 < m := zero_lt_one.trans_le hm1
  have hsub : ball x r ⊆ ball x (5 * r) := by
    rcases le_or_gt r 0 with hr | hr; · rw [Metric.ball_eq_empty.mpr hr]; exact empty_subset _
    · exact Metric.ball_subset_ball (by linarith)
  have hpow : ∀ {u v : ℝ≥0∞} {c : ℝ}, u ≤ v → (0 < c → v ≤ ENNReal.ofReal m * u) →
      v ^ c ≤ ENNReal.ofReal (m ^ max c 0) * u ^ c := fun {u v c} huv hv ↦ by
    rcases lt_or_ge 0 c with hc | hc
    · rw [max_eq_left hc.le, ← ENNReal.ofReal_rpow_of_pos hm_pos]
      exact (ENNReal.rpow_le_rpow (hv hc) hc.le).trans_eq (ENNReal.mul_rpow_of_nonneg _ _ hc.le)
    · rw [max_eq_right hc, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
      exact rpow_le_rpow_of_nonpos hc huv
  have hprod : (∏ j : Fin k, (μ j (ball x (5 * r))) ^ (q.ofLp j)) ≤
      ENNReal.ofReal (m ^ (∑ j : Fin k, max (q.ofLp j) 0)) *
        (∏ j : Fin k, (μ j (ball x r)) ^ (q.ofLp j)) :=
    (Finset.prod_le_prod fun j _ ↦ hpow (measure_mono hsub) (hμ_dbl j)).trans_eq (by
      rw [Finset.prod_mul_distrib, ← ENNReal.ofReal_prod_of_nonneg fun j _ ↦
        Real.rpow_nonneg hm_pos.le _, ← Real.rpow_sum_of_pos hm_pos])
  rw [mixedBallWeight_def, mixedBallWeight_def]
  exact (mul_le_mul' hprod (hpow (measure_mono hsub) fun _ ↦ hν_dbl)).trans_eq (by
    rw [mul_mul_mul_comm, ← ENNReal.ofReal_mul (Real.rpow_nonneg hm_pos.le _),
      ← Real.rpow_add hm_pos])

private lemma mixedBallWeight_convex_combo [∀ j, IsProbabilityMeasure (μ j)]
    [IsProbabilityMeasure ν] {p q : EuclideanSpace ℝ (Fin k)} {t s a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {x : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    (hx : x ∈ commonSupport μ ν) :
    mixedBallWeight μ ν (a • p + (1 - a) • q) (a * t + (1 - a) * s) x r =
      (mixedBallWeight μ ν p t x r) ^ a * (mixedBallWeight μ ν q s x r) ^ (1 - a) := by
  obtain ⟨hxμ, hxν⟩ := mem_commonSupport_iff.mp hx; let B := ball x r
  have h1a : 0 ≤ 1 - a := sub_nonneg.mpr ha1
  rw [mixedBallWeight_def, mixedBallWeight_def, mixedBallWeight_def,
    ENNReal.mul_rpow_of_nonneg _ _ ha0, ENNReal.mul_rpow_of_nonneg _ _ h1a,
    finset_prod_rpow_distrib _ _ ha0, finset_prod_rpow_distrib _ _ h1a]
  have hprod : (∏ j : Fin k, (μ j B) ^ ((a • p + (1 - a) • q).ofLp j)) =
      (∏ j : Fin k, ((μ j B) ^ (p.ofLp j)) ^ a) *
        (∏ j : Fin k, ((μ j B) ^ (q.ofLp j)) ^ (1 - a)) := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun j _ ↦ ?_
    exact rpow_convex_combo_of_pos_ne_top (measure_ball_pos_of_mem_support (hxμ j) hr).ne'
      (prob_le_one'.trans_lt ENNReal.one_lt_top).ne _ _ a
  rw [hprod, rpow_convex_combo_of_pos_ne_top (measure_ball_pos_of_mem_support hxν hr).ne'
    (prob_le_one'.trans_lt ENNReal.one_lt_top).ne t s a]; ring

private lemma mixedBallWeight_convex_combo_of_nonneg [∀ j, IsProbabilityMeasure (μ j)]
    [IsProbabilityMeasure ν] {p q : EuclideanSpace ℝ (Fin k)}
    (hp : ∀ j, 0 ≤ p.ofLp j) (hq : ∀ j, 0 ≤ q.ofLp j) {t s a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) {x : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    (hxν : x ∈ ν.support) :
    mixedBallWeight μ ν (a • p + (1 - a) • q) (a * t + (1 - a) * s) x r =
      (mixedBallWeight μ ν p t x r) ^ a * (mixedBallWeight μ ν q s x r) ^ (1 - a) := by
  let B := ball x r; have h1a : 0 ≤ 1 - a := (sub_pos.mpr ha1).le
  rw [mixedBallWeight_def, mixedBallWeight_def, mixedBallWeight_def,
    ENNReal.mul_rpow_of_nonneg _ _ ha0.le, ENNReal.mul_rpow_of_nonneg _ _ h1a,
    finset_prod_rpow_distrib _ _ ha0.le, finset_prod_rpow_distrib _ _ h1a]
  have hprod : (∏ j : Fin k, (μ j B) ^ ((a • p + (1 - a) • q).ofLp j)) =
      (∏ j : Fin k, ((μ j B) ^ (p.ofLp j)) ^ a) *
        (∏ j : Fin k, ((μ j B) ^ (q.ofLp j)) ^ (1 - a)) := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun j _ ↦ ?_
    exact rpow_convex_combo_of_nonneg_ne_top (prob_le_one'.trans_lt ENNReal.one_lt_top).ne
      (hp j) (hq j) ha0 ha1
  rw [hprod, rpow_convex_combo_of_pos_ne_top (measure_ball_pos_of_mem_support hxν hr).ne'
    (prob_le_one'.trans_lt ENNReal.one_lt_top).ne t s a]; ring

private lemma mixedBallWeight_single_convex_combo [∀ j, IsProbabilityMeasure (μ j)]
    [IsProbabilityMeasure ν] (i : Fin k) (c₁ c₂ t s a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {x : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    (hxi : x ∈ (μ i).support) (hxν : x ∈ ν.support) :
    mixedBallWeight μ ν (a • EuclideanSpace.single i c₁ + (1 - a) • EuclideanSpace.single i c₂)
      (a * t + (1 - a) * s) x r =
      (mixedBallWeight μ ν (EuclideanSpace.single i c₁) t x r) ^ a *
        (mixedBallWeight μ ν (EuclideanSpace.single i c₂) s x r) ^ (1 - a) := by
  let B := ball x r; have h1a : 0 ≤ 1 - a := sub_nonneg.mpr ha1
  rw [mixedBallWeight_def, mixedBallWeight_def, mixedBallWeight_def,
    ENNReal.mul_rpow_of_nonneg _ _ ha0, ENNReal.mul_rpow_of_nonneg _ _ h1a,
    finset_prod_rpow_distrib _ _ ha0, finset_prod_rpow_distrib _ _ h1a]
  have hprod : (∏ j : Fin k, (μ j B) ^
        ((a • EuclideanSpace.single i c₁ + (1 - a) • EuclideanSpace.single i c₂).ofLp j)) =
      (∏ j : Fin k, ((μ j B) ^ ((EuclideanSpace.single i c₁ : EuclideanSpace ℝ (Fin k)).ofLp j)) ^
        a) *
      (∏ j : Fin k, ((μ j B) ^ ((EuclideanSpace.single i c₂ : EuclideanSpace ℝ (Fin k)).ofLp j)) ^
        (1 - a)) := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases hji : j = i
    · subst hji; simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
        PiLp.single_apply, ↓reduceIte, smul_eq_mul]
      exact rpow_convex_combo_of_pos_ne_top (measure_ball_pos_of_mem_support hxi hr).ne'
        (prob_le_one'.trans_lt ENNReal.one_lt_top).ne c₁ c₂ a
    · simp [hji]
  rw [hprod, rpow_convex_combo_of_pos_ne_top (measure_ball_pos_of_mem_support hxν hr).ne'
    (prob_le_one'.trans_lt ENNReal.one_lt_top).ne t s a]; ring

private lemma mixedPackingDim_convex_le_of_ballWeight {β : ℝ} (hν : IsQuasiAhlforsMeasure ν β)
    {p q : EuclideanSpace ℝ (Fin k)} {t s a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {E : Set (EuclideanSpace ℝ (Fin d))}
    (hwt : ∀ x ∈ E, ∀ r > 0, mixedBallWeight μ ν (a • p + (1 - a) • q) (a * t + (1 - a) * s) x r =
      (mixedBallWeight μ ν p t x r) ^ a * (mixedBallWeight μ ν q s x r) ^ (1 - a))
    (hp : mixedPackingDim μ ν p E < (t : EReal)) (hq : mixedPackingDim μ ν q E < (s : EReal)) :
    mixedPackingDim μ ν (a • p + (1 - a) • q) E ≤ ((a * t + (1 - a) * s : ℝ) : EReal) := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hpre : ∀ {F : Set (EuclideanSpace ℝ (Fin d))}, F ⊆ E →
      mixedPackingPre μ ν p t F < ⊤ → mixedPackingPre μ ν q s F < ⊤ →
      mixedPackingPre μ ν (a • p + (1 - a) • q) (a * t + (1 - a) * s) F ≤
        (mixedPackingPre μ ν p t F) ^ a * (mixedPackingPre μ ν q s F) ^ (1 - a) :=
    fun {F} hFE hFp hFq ↦ by
      have htend_mul : Tendsto (fun ε : ℝ ↦
          (mixedPackingPreAux μ ν p t ε F) ^ a * (mixedPackingPreAux μ ν q s ε F) ^ (1 - a))
          (𝓝[>] 0) (𝓝 ((mixedPackingPre μ ν p t F) ^ a *
            (mixedPackingPre μ ν q s F) ^ (1 - a))) :=
        ENNReal.Tendsto.mul
          ((ENNReal.continuous_rpow_const.tendsto _).comp (tendsto_mixedPackingPreAux μ ν p t F))
          (Or.inr (ENNReal.rpow_lt_top_of_nonneg h1a.le hFq.ne).ne)
          ((ENNReal.continuous_rpow_const.tendsto _).comp (tendsto_mixedPackingPreAux μ ν q s F))
          (Or.inr (ENNReal.rpow_lt_top_of_nonneg ha0.le hFp.ne).ne)
      refine ge_of_tendsto htend_mul ?_; filter_upwards [self_mem_nhdsWithin] with ε hε
      refine (mixedPackingPre_le_mixedPackingPreAux μ ν _ _ hε F).trans
        (iSup₂_le fun S x ↦ iSup₂_le fun r hpck ↦ ?_)
      have hterm : ∀ i : ↥S, mixedBallWeight μ ν (a • p + (1 - a) • q) (a * t + (1 - a) * s)
          (x i.1) (r i.1) = (mixedBallWeight μ ν p t (x i.1) (r i.1)) ^ a *
            (mixedBallWeight μ ν q s (x i.1) (r i.1)) ^ (1 - a) := fun i ↦
        hwt (x i.1) (hFE (hpck.1 i.1 i.2).1) (r i.1) (hpck.1 i.1 i.2).2.1
      exact (tsum_congr hterm).le.trans ((tsum_rpow_mul_rpow_le _ _ ha0 ha1).trans (mul_le_mul'
        (ENNReal.rpow_le_rpow (le_iSup₂_of_le S x (le_iSup₂_of_le r hpck le_rfl)) ha0.le)
        (ENNReal.rpow_le_rpow (le_iSup₂_of_le S x (le_iSup₂_of_le r hpck le_rfl)) h1a.le)))
  have hp0 : mixedPackingMeasure μ ν p t E < 1 := by
    rw [mixedPackingMeasure_eq_zero_of_mixedPackingDim_lt μ ν p hν hp]; exact zero_lt_one
  have hq0 : mixedPackingMeasure μ ν q s E < 1 := by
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
  have hAn_p : mixedPackingPre μ ν p t (A n) < ⊤ :=
    ((mixedPackingPre_mono μ ν p t (inter_subset_left.trans inter_subset_right)).trans
      (le_tsum (fun m ↦ mixedPackingPre μ ν p t (H m)) n.unpair.1)).trans_lt
      (hH_sum.trans ENNReal.one_lt_top)
  have hAn_q : mixedPackingPre μ ν q s (A n) < ⊤ :=
    ((mixedPackingPre_mono μ ν q s inter_subset_right).trans
      (le_tsum (fun m ↦ mixedPackingPre μ ν q s (K m)) n.unpair.2)).trans_lt
      (hK_sum.trans ENNReal.one_lt_top)
  have hAn_combo : mixedPackingPre μ ν (a • p + (1 - a) • q) (a * t + (1 - a) * s) (A n) < ⊤ :=
    (hpre (inter_subset_left.trans inter_subset_left) hAn_p hAn_q).trans_lt
      (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ha0.le hAn_p.ne)
        (ENNReal.rpow_lt_top_of_nonneg h1a.le hAn_q.ne))
  exact mixedPackingDim_le_of_mixedPackingMeasure_lt_top μ ν _ hν
    ((mixedPackingMeasure_le_mixedPackingPre μ ν _ _ (A n)).trans_lt hAn_combo)

/-- Convexity of `mixedPackingDim` for nonnegative exponent vectors $p, q \ge 0$ on arbitrary
subsets $E \subseteq \mathrm{supp}(\nu)$. -/
theorem mixedPackingDim_convex_le_of_nonneg [∀ j, IsProbabilityMeasure (μ j)]
    [IsProbabilityMeasure ν] {β : ℝ} (hν : IsQuasiAhlforsMeasure ν β)
    {p q : EuclideanSpace ℝ (Fin k)} (hp_nn : ∀ j, 0 ≤ p.ofLp j) (hq_nn : ∀ j, 0 ≤ q.ofLp j)
    {t s a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : E ⊆ ν.support) (hp : mixedPackingDim μ ν p E < (t : EReal))
    (hq : mixedPackingDim μ ν q E < (s : EReal)) :
    mixedPackingDim μ ν (a • p + (1 - a) • q) E ≤ ((a * t + (1 - a) * s : ℝ) : EReal) :=
  mixedPackingDim_convex_le_of_ballWeight μ ν hν ha0 ha1
    (fun _ hx _ hr ↦ mixedBallWeight_convex_combo_of_nonneg μ ν hp_nn hq_nn ha0 ha1 hr (hE hx))
    hp hq

private lemma mixedHausdorffDim_convex_le_of_ballWeight {β : ℝ} (hν : IsQuasiAhlforsMeasure ν β)
    {p q : EuclideanSpace ℝ (Fin k)} {t s a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {E : Set (EuclideanSpace ℝ (Fin d))}
    (hwt : ∀ x ∈ E, ∀ r > 0, mixedBallWeight μ ν (a • p + (1 - a) • q) (a * t + (1 - a) * s) x r =
      (mixedBallWeight μ ν p t x r) ^ a * (mixedBallWeight μ ν q s x r) ^ (1 - a))
    (hμ_dbl : ∀ j, 0 < (a • p + (1 - a) • q).ofLp j → IsDoublingOn (μ j) E)
    (hν_dbl : IsDoublingOn ν E)
    (hp : mixedPackingDim μ ν p E < (t : EReal)) (hq : mixedHausdorffDim μ ν q E < (s : EReal)) :
    mixedHausdorffDim μ ν (a • p + (1 - a) • q) E ≤ ((a * t + (1 - a) * s : ℝ) : EReal) := by
  classical
  let rq := a • p + (1 - a) • q; let u := a * t + (1 - a) * s
  let E_sub : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun m ↦
    {x ∈ E | 1 ≤ m ∧ ∀ r : ℝ, 0 < r → r < 1 / (m : ℝ) →
      (∀ j : Fin k, 0 < rq.ofLp j →
        μ j (ball x (5 * r)) ≤ ENNReal.ofReal (m : ℝ) * μ j (ball x r)) ∧
      ν (ball x (5 * r)) ≤ ENNReal.ofReal (m : ℝ) * ν (ball x r)}
  have hE_eq : E = ⋃ m : ℕ, E_sub m := by
    ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ let ⟨_, hm⟩ := mem_iUnion.mp hx; hm.1⟩
    have hμ_ex : ∀ j : Fin k, ∃ C ≥ (1 : ℝ), ∃ r₀ > (0 : ℝ), ∀ r : ℝ, 0 < r → r < r₀ →
        0 < rq.ofLp j → μ j (ball x (5 * r)) ≤ ENNReal.ofReal C * μ j (ball x r) := fun j ↦ by
      by_cases hj : 0 < rq.ofLp j
      · obtain ⟨C, hC, r₀, hr₀, hb⟩ := hμ_dbl j hj x hx
        exact ⟨C, hC, r₀, hr₀, fun r hr hrr₀ _ ↦ hb r hr hrr₀⟩
      · exact ⟨1, le_rfl, 1, zero_lt_one, fun _ _ _ h ↦ (hj h).elim⟩
    choose Cμ _ rμ hrμ hballμ using hμ_ex
    obtain ⟨Cν, _, rν, hrν, hballν⟩ := hν_dbl x hx
    let nμ : Fin k → ℕ := fun j ↦ max (Nat.ceil (Cμ j)) (Nat.ceil (1 / rμ j))
    let m : ℕ := max 1 (max (max (Nat.ceil Cν) (Nat.ceil (1 / rν))) (Finset.univ.sup nμ))
    have hm_pos : (0 : ℝ) < m := by positivity
    have hle_m : ∀ {a b : ℝ}, 0 < b → Nat.ceil a ≤ m → Nat.ceil (1 / b) ≤ m →
        a ≤ (m : ℝ) ∧ 1 / (m : ℝ) ≤ b := fun {a b} hb ha hb2 ↦
      ⟨(Nat.le_ceil _).trans (by exact_mod_cast ha), (div_le_iff₀ hm_pos).mpr
        (mul_comm b (m : ℝ) ▸ (div_le_iff₀ hb).mp ((Nat.le_ceil _).trans (by exact_mod_cast hb2)))⟩
    refine mem_iUnion.mpr ⟨m, hx, le_max_left _ _, fun r hr hrm ↦ ⟨fun j hj ↦ ?_, ?_⟩⟩
    · obtain ⟨hC, hr2⟩ := hle_m (hrμ j)
        (((le_max_left _ _).trans (Finset.le_sup (Finset.mem_univ j) : nμ j ≤ _)).trans
          ((le_max_right _ _).trans (le_max_right _ _)))
        (((le_max_right _ _).trans (Finset.le_sup (Finset.mem_univ j) : nμ j ≤ _)).trans
          ((le_max_right _ _).trans (le_max_right _ _)))
      exact (hballμ j r hr (hrm.trans_le hr2) hj).trans
        (mul_le_mul' (ENNReal.ofReal_le_ofReal hC) le_rfl)
    · obtain ⟨hC, hr2⟩ := hle_m hrν
        (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
        (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
      exact (hballν r hr (hrm.trans_le hr2)).trans
        (mul_le_mul' (ENNReal.ofReal_le_ofReal hC) le_rfl)
  rw [hE_eq, mixedHausdorffDim_iUnion μ ν hν]; refine iSup_le fun m ↦ ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp [show E_sub 0 = ∅ from eq_empty_iff_forall_notMem.mpr fun x hx ↦ by linarith [hx.2.1]]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
  have hp_meas : mixedPackingMeasure μ ν p t E < 1 := by
    rw [mixedPackingMeasure_eq_zero_of_mixedPackingDim_lt μ ν p hν hp]; exact zero_lt_one
  rw [mixedPackingMeasure_def, iInf_lt_iff] at hp_meas; obtain ⟨G, hEG, hG_sum⟩ := by
    simpa only [iInf_lt_iff] using hp_meas
  let H : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun i ↦ E_sub m ∩ G i
  have hE_cov : E_sub m ⊆ ⋃ i, H i := fun x hx ↦
    let ⟨i, hi⟩ := mem_iUnion.mp (hEG hx.1); mem_iUnion.mpr ⟨i, hx, hi⟩
  have hH_sum : (∑' i, mixedPackingPre μ ν p t (H i)) ≤ 1 :=
    (tsum_le_tsum fun i ↦ mixedPackingPre_mono μ ν p t inter_subset_right).trans hG_sum.le
  have hδ_ex : ∀ i : ℕ, ∃ δi > 0, mixedPackingPreAux μ ν p t δi (H i) <
      mixedPackingPre μ ν p t (H i) + (1 / 2 : ℝ≥0∞) ^ (i + 1) := fun i ↦ by
    have hfin : mixedPackingPre μ ν p t (H i) ≠ ⊤ :=
      ((le_tsum (fun l ↦ mixedPackingPre μ ν p t (H l)) i).trans_lt
        (hH_sum.trans_lt ENNReal.one_lt_top)).ne
    simpa only [mixedPackingPre_def, iInf_lt_iff, exists_prop] using
      ENNReal.lt_add_right hfin (pow_ne_zero (i + 1) (by norm_num : (1 / 2 : ℝ≥0∞) ≠ 0))
  choose δi hδi_pos hδi_lt using hδ_ex
  let K_m : ℝ := (m : ℝ) ^ ((∑ j : Fin k, max (rq.ofLp j) 0) + max u 0)
  have hmeas_lt :
      mixedHausdorffMeasure μ ν rq u (E_sub m) ≤ ENNReal.ofReal K_m * (2 : ℝ≥0∞) ^ a := by
    refine iSup₂_le fun F hFE ↦ iSup₂_le fun δ hδ ↦ ?_
    have hF_eq : F = ⋃ i, F ∩ H i := by
      ext x; exact ⟨fun hx ↦ let ⟨i, hi⟩ := mem_iUnion.mp (hE_cov (hFE hx))
        mem_iUnion.mpr ⟨i, hx, hi⟩, fun hx ↦ let ⟨_, hi⟩ := mem_iUnion.mp hx; hi.1⟩
    have hpiece : ∀ i : ℕ, mixedHausdorffPreAux μ ν rq u δ (F ∩ H i) ≤ ENNReal.ofReal K_m *
        ((mixedPackingPre μ ν p t (H i) + (1 / 2 : ℝ≥0∞) ^ (i + 1)) ^ a *
          ((1 / 2 : ℝ≥0∞) ^ (i + 1)) ^ (1 - a)) := fun i ↦ by
      let η : ℝ := min (δ / 5) (min (1 / (m : ℝ)) (δi i))
      have hη_pos : 0 < η := lt_min (by positivity) (lt_min (by positivity) (hδi_pos i))
      have hH0 : mixedHausdorffPreAux μ ν q s η (F ∩ H i) < (1 / 2 : ℝ≥0∞) ^ (i + 1) := by
        have haux0 : mixedHausdorffPreAux μ ν q s η (F ∩ H i) = 0 := nonpos_iff_eq_zero.mp (
          (mixedHausdorffPreAux_le_mixedHausdorffPre μ ν q s hη_pos _).trans
          ((mixedHausdorffPre_le_mixedHausdorffMeasure μ ν q s _).trans
          ((mixedHausdorffMeasure_mono μ ν q s (fun _ (hx : _ ∈ F ∩ H i) ↦ (hFE hx.1).1)).trans_eq
            (mixedHausdorffMeasure_eq_zero_of_mixedHausdorffDim_lt μ ν q hν hq))))
        rw [haux0]; exact ENNReal.pow_pos (by norm_num) _
      obtain ⟨S, x, r, hcov, hsum_lt⟩ := by
        simpa only [mixedHausdorffPreAux_def, iInf_lt_iff] using hH0
      obtain ⟨J, hJS, hJdisj, hJcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_ball
        S x r (η / 2) (fun l hl ↦ by linarith [(hcov.1 l hl).2.2]) 5 (by norm_num)
      have hJ_cov : IsCenteredCovering δ (F ∩ H i) J x (fun j ↦ 5 * r j) :=
        ⟨fun j hj ↦ ⟨(hcov.1 j (hJS hj)).1, by linarith [(hcov.1 j (hJS hj)).2.1],
          by linarith [(hcov.1 j (hJS hj)).2.2, (min_le_left _ _ : η ≤ δ / 5)]⟩,
         fun y hy ↦ let ⟨l, hlS, hyl⟩ := mem_iUnion₂.mp (hcov.2 hy)
           let ⟨j, hjJ, hlj⟩ := hJcov l hlS; mem_iUnion₂.mpr ⟨j, hjJ, hlj hyl⟩⟩
      have hJ_pack : IsCenteredPacking (δi i) (H i) J x r :=
        ⟨fun j hj ↦ ⟨(hcov.1 j (hJS hj)).1.2, (hcov.1 j (hJS hj)).2.1,
          (hcov.1 j (hJS hj)).2.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩, hJdisj⟩
      have hJ_wt : ∀ j : ↥J, mixedBallWeight μ ν rq u (x j.1) (5 * r j.1) ≤ ENNReal.ofReal K_m *
          ((mixedBallWeight μ ν p t (x j.1) (r j.1)) ^ a *
            (mixedBallWeight μ ν q s (x j.1) (r j.1)) ^ (1 - a)) := fun j ↦ by
        have hxEm := hFE (hcov.1 j.1 (hJS j.2)).1.1
        have hr_pos : 0 < r j.1 := (hcov.1 j.1 (hJS j.2)).2.1
        have hdbl := hxEm.2.2 (r j.1) hr_pos (by linarith [(hcov.1 j.1 (hJS j.2)).2.2,
          ((min_le_right _ _).trans (min_le_left _ _) : η ≤ 1 / (m : ℝ))])
        exact (mixedBallWeight_enlarge_le μ ν hm1 hdbl.1 hdbl.2).trans_eq (by
          rw [hwt (x j.1) hxEm.1 (r j.1) hr_pos])
      have hsum_J_le := (tsum_le_tsum hJ_wt).trans_eq ENNReal.tsum_mul_left |>.trans
        (mul_le_mul' le_rfl (tsum_rpow_mul_rpow_le _ _ ha0 ha1))
      have hp_fac : (∑' j : ↥J, mixedBallWeight μ ν p t (x j.1) (r j.1)) ≤
          mixedPackingPre μ ν p t (H i) + (1 / 2 : ℝ≥0∞) ^ (i + 1) :=
        ((le_iSup₂_of_le J x (le_iSup₂_of_le r hJ_pack le_rfl) :
          _ ≤ mixedPackingPreAux μ ν p t (δi i) (H i))).trans (hδi_lt i).le
      have hq_fac : (∑' j : ↥J, mixedBallWeight μ ν q s (x j.1) (r j.1)) ≤
          (1 / 2 : ℝ≥0∞) ^ (i + 1) :=
        (tsum_comp_le_tsum_of_injective (f := fun j : ↥J ↦ (⟨j.1, hJS j.2⟩ : ↥S))
          (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)) _).trans hsum_lt.le
      exact ((iInf₂_le J x).trans (iInf₂_le (fun j ↦ 5 * r j) hJ_cov)).trans (hsum_J_le.trans
        (mul_le_mul' le_rfl (mul_le_mul' (ENNReal.rpow_le_rpow hp_fac ha0.le)
          (ENNReal.rpow_le_rpow hq_fac (sub_pos.mpr ha1).le))))
    calc mixedHausdorffPreAux μ ν rq u δ F
        = mixedHausdorffPreAux μ ν rq u δ (⋃ i, F ∩ H i) := by rw [← hF_eq]
      _ ≤ ∑' i, mixedHausdorffPreAux μ ν rq u δ (F ∩ H i) :=
          mixedHausdorffPreAux_iUnion_le μ ν rq u δ _
      _ ≤ ENNReal.ofReal K_m * ∑' i, (mixedPackingPre μ ν p t (H i) +
            (1 / 2 : ℝ≥0∞) ^ (i + 1)) ^ a * ((1 / 2 : ℝ≥0∞) ^ (i + 1)) ^ (1 - a) :=
          (tsum_le_tsum hpiece).trans_eq ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal K_m * ((∑' i, (mixedPackingPre μ ν p t (H i) + (1 / 2 : ℝ≥0∞) ^
            (i + 1))) ^ a * (∑' i : ℕ, (1 / 2 : ℝ≥0∞) ^ (i + 1)) ^ (1 - a)) :=
          mul_le_mul' le_rfl (tsum_rpow_mul_rpow_le _ _ ha0 ha1)
      _ ≤ ENNReal.ofReal K_m * (2 : ℝ≥0∞) ^ a := by
          refine mul_le_mul' le_rfl ((mul_le_mul' (ENNReal.rpow_le_rpow ?_ ha0.le)
            (by rw [tsum_half_pow_succ_ennreal, ENNReal.one_rpow])).trans_eq (mul_one _))
          rw [tsum_add, tsum_half_pow_succ_ennreal]
          exact (add_le_add hH_sum le_rfl).trans_eq (by norm_num)
  exact mixedHausdorffDim_le_of_mixedHausdorffMeasure_lt_top μ ν rq hν (hmeas_lt.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg ha0.le (by norm_num))))

/-- Mixed Hausdorff–packing pseudo-convexity (strict upper bound form):
$b_\xi(E, ap + (1 - a)q) \le a B_\xi(E, p) + (1 - a) b_\xi(E, q)$ for $a \in [0, 1]$, requiring
local doubling of $\mu_j$ only for coordinates with $(ap + (1 - a)q)_j > 0$. -/
theorem mixedHausdorffDim_convex_le [∀ j, IsProbabilityMeasure (μ j)] [IsProbabilityMeasure ν]
    {β : ℝ} (hν : IsQuasiAhlforsMeasure ν β) {p q : EuclideanSpace ℝ (Fin k)} {t s a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : E ⊆ commonSupport μ ν)
    (hμ_dbl : ∀ j, 0 < (a • p + (1 - a) • q).ofLp j → IsDoublingOn (μ j) E)
    (hν_dbl : IsDoublingOn ν E)
    (hp : mixedPackingDim μ ν p E < (t : EReal)) (hq : mixedHausdorffDim μ ν q E < (s : EReal)) :
    mixedHausdorffDim μ ν (a • p + (1 - a) • q) E ≤ ((a * t + (1 - a) * s : ℝ) : EReal) := by
  rcases eq_or_lt_of_le ha0 with rfl | ha_pos; · simpa using hq.le
  rcases eq_or_lt_of_le ha1 with rfl | ha_lt1
  · simpa using (mixedHausdorffDim_le_mixedPackingDim μ ν p E).trans hp.le
  exact mixedHausdorffDim_convex_le_of_ballWeight μ ν hν ha_pos ha_lt1
    (fun _ hx _ hr ↦ mixedBallWeight_convex_combo μ ν ha_pos.le ha_lt1.le hr (hE hx))
    hμ_dbl hν_dbl hp hq

/-- Mixed Hausdorff–packing pseudo-convexity for nonnegative exponent vectors $p, q \ge 0$ on
arbitrary subsets $E \subseteq \mathrm{supp}(\nu)$. -/
theorem mixedHausdorffDim_convex_le_of_nonneg [∀ j, IsProbabilityMeasure (μ j)]
    [IsProbabilityMeasure ν] {β : ℝ} (hν : IsQuasiAhlforsMeasure ν β)
    {p q : EuclideanSpace ℝ (Fin k)} (hp_nn : ∀ j, 0 ≤ p.ofLp j) (hq_nn : ∀ j, 0 ≤ q.ofLp j)
    {t s a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : E ⊆ ν.support)
    (hμ_dbl : ∀ j, 0 < (a • p + (1 - a) • q).ofLp j → IsDoublingOn (μ j) E)
    (hν_dbl : IsDoublingOn ν E)
    (hp : mixedPackingDim μ ν p E < (t : EReal)) (hq : mixedHausdorffDim μ ν q E < (s : EReal)) :
    mixedHausdorffDim μ ν (a • p + (1 - a) • q) E ≤ ((a * t + (1 - a) * s : ℝ) : EReal) := by
  rcases eq_or_lt_of_le ha0 with rfl | ha_pos; · simpa using hq.le
  rcases eq_or_lt_of_le ha1 with rfl | ha_lt1
  · simpa using (mixedHausdorffDim_le_mixedPackingDim μ ν p E).trans hp.le
  exact mixedHausdorffDim_convex_le_of_ballWeight μ ν hν ha_pos ha_lt1
    (fun _ hx _ hr ↦ mixedBallWeight_convex_combo_of_nonneg μ ν hp_nn hq_nn ha_pos ha_lt1 hr
      (hE hx)) hμ_dbl hν_dbl hp hq

/-- Mixed Hausdorff–packing pseudo-convexity in `EReal` `.toReal` form when finite. -/
theorem mixedHausdorffDim_convex_le_ereal [∀ j, IsProbabilityMeasure (μ j)]
    [IsProbabilityMeasure ν] {β : ℝ} (hν : IsQuasiAhlforsMeasure ν β)
    {p q : EuclideanSpace ℝ (Fin k)} {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : E ⊆ commonSupport μ ν)
    (hμ_dbl : ∀ j, 0 < (a • p + (1 - a) • q).ofLp j → IsDoublingOn (μ j) E)
    (hν_dbl : IsDoublingOn ν E)
    (hp_top : mixedPackingDim μ ν p E ≠ ⊤) (hp_bot : mixedPackingDim μ ν p E ≠ ⊥)
    (hq_top : mixedHausdorffDim μ ν q E ≠ ⊤) (hq_bot : mixedHausdorffDim μ ν q E ≠ ⊥) :
    mixedHausdorffDim μ ν (a • p + (1 - a) • q) E ≤ ((a * (mixedPackingDim μ ν p E).toReal +
      (1 - a) * (mixedHausdorffDim μ ν q E).toReal : ℝ) : EReal) := by
  refine coe_le_ereal_of_forall_add_pos fun ε hε ↦ ?_
  have ht : mixedPackingDim μ ν p E < (((mixedPackingDim μ ν p E).toReal + ε : ℝ) : EReal) := by
    conv_lhs => rw [← EReal.coe_toReal hp_top hp_bot]
    exact EReal.coe_lt_coe_iff.mpr (by linarith)
  have hs : mixedHausdorffDim μ ν q E < (((mixedHausdorffDim μ ν q E).toReal + ε : ℝ) : EReal) := by
    conv_lhs => rw [← EReal.coe_toReal hq_top hq_bot]
    exact EReal.coe_lt_coe_iff.mpr (by linarith)
  exact (mixedHausdorffDim_convex_le μ ν hν ha0 ha1 hE hμ_dbl hν_dbl ht hs).trans_eq
    (by congr 1; ring)

/-- Mixed Hausdorff–packing pseudo-convexity in direct `EReal` arithmetic form when finite. -/
theorem mixedHausdorffDim_convex_le_add [∀ j, IsProbabilityMeasure (μ j)]
    [IsProbabilityMeasure ν] {β : ℝ} (hν : IsQuasiAhlforsMeasure ν β)
    {p q : EuclideanSpace ℝ (Fin k)} {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : E ⊆ commonSupport μ ν)
    (hμ_dbl : ∀ j, 0 < (a • p + (1 - a) • q).ofLp j → IsDoublingOn (μ j) E)
    (hν_dbl : IsDoublingOn ν E)
    (hp_top : mixedPackingDim μ ν p E ≠ ⊤) (hp_bot : mixedPackingDim μ ν p E ≠ ⊥)
    (hq_top : mixedHausdorffDim μ ν q E ≠ ⊤) (hq_bot : mixedHausdorffDim μ ν q E ≠ ⊥) :
    mixedHausdorffDim μ ν (a • p + (1 - a) • q) E ≤ (a : EReal) * mixedPackingDim μ ν p E +
      ((1 - a : ℝ) : EReal) * mixedHausdorffDim μ ν q E := by
  have h := mixedHausdorffDim_convex_le_ereal μ ν hν ha0 ha1 hE hμ_dbl hν_dbl
    hp_top hp_bot hq_top hq_bot
  rwa [EReal.coe_add, EReal.coe_mul, EReal.coe_mul, EReal.coe_toReal hp_top hp_bot,
    EReal.coe_toReal hq_top hq_bot] at h

/-- Real-valued `.toReal` version of mixed Hausdorff–packing pseudo-convexity. -/
theorem mixedHausdorffDim_convex_le_toReal [∀ j, IsProbabilityMeasure (μ j)]
    [IsProbabilityMeasure ν] {β : ℝ} (hν : IsQuasiAhlforsMeasure ν β)
    {p q : EuclideanSpace ℝ (Fin k)} {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : E ⊆ commonSupport μ ν)
    (hμ_dbl : ∀ j, 0 < (a • p + (1 - a) • q).ofLp j → IsDoublingOn (μ j) E)
    (hν_dbl : IsDoublingOn ν E)
    (hp_top : mixedPackingDim μ ν p E ≠ ⊤) (hp_bot : mixedPackingDim μ ν p E ≠ ⊥)
    (hq_top : mixedHausdorffDim μ ν q E ≠ ⊤) (hq_bot : mixedHausdorffDim μ ν q E ≠ ⊥)
    (h_bot : mixedHausdorffDim μ ν (a • p + (1 - a) • q) E ≠ ⊥) :
    (mixedHausdorffDim μ ν (a • p + (1 - a) • q) E).toReal ≤ a * (mixedPackingDim μ ν p E).toReal +
      (1 - a) * (mixedHausdorffDim μ ν q E).toReal := ereal_toReal_le_of_le_coe h_bot
  (mixedHausdorffDim_convex_le_ereal μ ν hν ha0 ha1 hE hμ_dbl hν_dbl hp_top hp_bot hq_top hq_bot)

end PseudoConvexity

/-! ### Sign-Regime Dimension Inequalities and Repaired $k = 1$ Lower Bounds -/

section SignRegimeBounds

variable {d k : ℕ} (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
  (ν : Measure (EuclideanSpace ℝ (Fin d)))
private lemma neZero_dim_of_isQuasiAhlforsMeasure [IsProbabilityMeasure ν] {α : ℝ}
    (hν : IsQuasiAhlforsMeasure ν α) : NeZero d := ⟨fun hd ↦ by
  subst hd; have h1 : ν Set.univ = 1 := IsProbabilityMeasure.measure_univ
  rw [show (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) = {0} by ext x; simp [Subsingleton.elim x 0],
    hν.measure_singleton_eq_zero 0] at h1; exact zero_ne_one h1⟩
private lemma zero_le_nuHausdorffDim_of_nonempty [IsProbabilityMeasure ν]
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : E.Nonempty) : 0 ≤ nuHausdorffDim ν E := by
  rw [nuHausdorffDim_def, mixedHausdorffDim_def]; refine le_sInf fun y ⟨t, ht0, hyt⟩ ↦ hyt ▸ ?_
  rw [← EReal.coe_zero, EReal.coe_le_coe_iff]; by_contra ht_neg; push Not at ht_neg
  have h1_le : (1 : ℝ≥0∞) ≤ mixedHausdorffMeasure (Fin.elim0 : Fin 0 → _) ν 0 t E := by
    refine le_trans (le_trans (le_iInf₂ fun S x ↦ le_iInf₂ fun r hc ↦ ?_)
      (mixedHausdorffPreAux_le_mixedHausdorffPre _ ν 0 t zero_lt_one E))
      (mixedHausdorffPre_le_mixedHausdorffMeasure _ ν 0 t E)
    obtain ⟨x₀, hx₀⟩ := hE; obtain ⟨i, hiS, _⟩ := mem_iUnion₂.mp (hc.2 hx₀)
    have hw : (1 : ℝ≥0∞) ≤ mixedBallWeight (Fin.elim0 : Fin 0 → _) ν 0 t (x i) (r i) := by
      rw [mixedBallWeight_zero_q]; simpa using rpow_anti_of_le_one (prob_le_one' (μ := ν)) ht_neg.le
    exact hw.trans (le_tsum
      (fun j : ↥S ↦ mixedBallWeight (Fin.elim0 : Fin 0 → _) ν 0 t (x j.1) (r j.1)) ⟨i, hiS⟩)
  rw [ht0] at h1_le; exact not_le_of_gt zero_lt_one h1_le
private lemma zero_le_nuPackingDim_of_nonempty [IsProbabilityMeasure ν]
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : E.Nonempty) : 0 ≤ nuPackingDim ν E :=
  (zero_le_nuHausdorffDim_of_nonempty ν hE).trans
    (mixedHausdorffDim_le_mixedPackingDim Fin.elim0 ν 0 E)
private lemma nuPackingDim_le_one [IsProbabilityMeasure ν] {α : ℝ}
    (hν : IsQuasiAhlforsMeasure ν α) (E : Set (EuclideanSpace ℝ (Fin d))) : nuPackingDim ν E ≤ 1 :=
  (mixedPackingDim_le_mixedPackingPreDim Fin.elim0 ν 0 E).trans
    (mixedPackingPreDim_le_of_mixedPackingPre_lt_top Fin.elim0 ν 0 hν
      ((mixedPackingPre_zero_le_one Fin.elim0 ν le_rfl E).trans_lt ENNReal.one_lt_top))
private lemma nuHausdorffDim_le_one [IsProbabilityMeasure ν] {α : ℝ}
    (hν : IsQuasiAhlforsMeasure ν α) (E : Set (EuclideanSpace ℝ (Fin d))) :
    nuHausdorffDim ν E ≤ 1 :=
  (mixedHausdorffDim_le_mixedPackingDim Fin.elim0 ν 0 E).trans (nuPackingDim_le_one ν hν E)
private lemma nuHausdorffDim_ne_top_ne_bot [IsProbabilityMeasure ν] {α : ℝ}
    (hν : IsQuasiAhlforsMeasure ν α) {E : Set (EuclideanSpace ℝ (Fin d))} (hE : E.Nonempty) :
    nuHausdorffDim ν E ≠ ⊤ ∧ nuHausdorffDim ν E ≠ ⊥ :=
  ⟨((nuHausdorffDim_le_one ν hν E).trans_lt (EReal.coe_lt_top 1)).ne,
    ((EReal.bot_lt_coe 0).trans_le (zero_le_nuHausdorffDim_of_nonempty ν hE)).ne'⟩
private lemma nuPackingDim_ne_top_ne_bot [IsProbabilityMeasure ν] {α : ℝ}
    (hν : IsQuasiAhlforsMeasure ν α) {E : Set (EuclideanSpace ℝ (Fin d))} (hE : E.Nonempty) :
    nuPackingDim ν E ≠ ⊤ ∧ nuPackingDim ν E ≠ ⊥ :=
  ⟨((nuPackingDim_le_one ν hν E).trans_lt (EReal.coe_lt_top 1)).ne,
    ((EReal.bot_lt_coe 0).trans_le (zero_le_nuPackingDim_of_nonempty ν hE)).ne'⟩
private lemma mixedPackingDim_basisVec_le_zero [∀ j, IsProbabilityMeasure (μ j)]
    [IsProbabilityMeasure ν] {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α) (i : Fin k)
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    mixedPackingDim μ ν (EuclideanSpace.single i (1 : ℝ)) E ≤ 0 :=
  (mixedPackingDim_le_mixedPackingPreDim μ ν _ E).trans
    (mixedPackingPreDim_le_of_mixedPackingPre_lt_top μ ν _ hν
      ((mixedPackingPre_basisVec_le_one μ ν i le_rfl E).trans_lt ENNReal.one_lt_top))
private lemma mixedHausdorffDim_le_one_of_nonneg [∀ j, IsProbabilityMeasure (μ j)]
    [IsProbabilityMeasure ν] {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α) {q : EuclideanSpace ℝ (Fin k)}
    (hq : ∀ j, 0 ≤ q.ofLp j) (E : Set (EuclideanSpace ℝ (Fin d))) :
    mixedHausdorffDim μ ν q E ≤ 1 :=
  (mixedHausdorffDim_anti_q μ ν hq E).trans
    ((mixedHausdorffDim_zero_q μ ν E).symm ▸ nuHausdorffDim_le_one ν hν E)
private lemma mixedPackingDim_le_one_of_nonneg [∀ j, IsProbabilityMeasure (μ j)]
    [IsProbabilityMeasure ν] {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α) {q : EuclideanSpace ℝ (Fin k)}
    (hq : ∀ j, 0 ≤ q.ofLp j) (E : Set (EuclideanSpace ℝ (Fin d))) :
    mixedPackingDim μ ν q E ≤ 1 :=
  (mixedPackingDim_anti_q μ ν hq E).trans
    ((mixedPackingDim_zero_q μ ν E).symm ▸ nuPackingDim_le_one ν hν E)
private lemma nuPackingDim_jointSupport_eq_one [IsProbabilityMeasure ν] {α : ℝ}
    (hν : IsQuasiAhlforsMeasure ν α) : nuPackingDim ν (jointSupport μ ν) = 1 :=
  le_antisymm (nuPackingDim_le_one ν hν _) ((nuPackingDim_support ν hν).symm.le.trans
    (mixedPackingDim_mono_set Fin.elim0 ν 0 fun _ hx ↦ Or.inr hx))
private lemma single_zero_combo {k : ℕ} (i : Fin k) {c : ℝ} (hc : 1 - c ≠ 0) :
    ((-c / (1 - c)) • (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin k)) +
      (1 - (-c / (1 - c))) • EuclideanSpace.single i c) = 0 := by
  ext j; by_cases hj : j = i; · subst hj; simp; field_simp [hc]; ring
  · simp [hj]
private lemma single_one_combo {k : ℕ} (i : Fin k) (c : ℝ) :
    c • (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin k)) +
      (1 - c) • (0 : EuclideanSpace ℝ (Fin k)) = EuclideanSpace.single i c := by
  ext j; by_cases hj : j = i <;> simp [hj]
private lemma ereal_mul_sub_div_of_sum [NeZero k] {d0 D : EReal}
    (hd0_top : d0 ≠ ⊤) (hd0_bot : d0 ≠ ⊥) (hD_top : D ≠ ⊤) (hD_bot : D ≠ ⊥)
    (q : EuclideanSpace ℝ (Fin k)) :
    (∑ i : Fin k, (1 - q.ofLp i) * d0.toReal ≤ ∑ _ : Fin k, D.toReal →
      d0 * ((1 - (∑ j, q.ofLp j) / k : ℝ) : EReal) ≤ D) ∧
    (∑ _ : Fin k, D.toReal ≤ ∑ i : Fin k, (1 - q.ofLp i) * d0.toReal →
      D ≤ d0 * ((1 - (∑ j, q.ofLp j) / k : ℝ) : EReal)) := by
  have hk : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  have hL : ∑ i : Fin k, (1 - q.ofLp i) * d0.toReal = ((k : ℝ) - ∑ j, q.ofLp j) * d0.toReal := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib]; simp
  have hR : ∑ _ : Fin k, D.toReal = (k : ℝ) * D.toReal := by simp
  have hA : (1 - (∑ j, q.ofLp j) / k) * d0.toReal = ((k : ℝ) - ∑ j, q.ofLp j) * d0.toReal / k := by
    field_simp [hk.ne']
  have hd0_eq : d0 = (d0.toReal : EReal) := (EReal.coe_toReal hd0_top hd0_bot).symm
  have hD_eq : D = (D.toReal : EReal) := (EReal.coe_toReal hD_top hD_bot).symm
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> [have h1 := hL ▸ hR ▸ h; have h1 := hL ▸ hR ▸ h] <;>
    have h' := div_le_div_of_nonneg_right h1 hk.le <;> rw [mul_div_cancel_left₀ _ hk.ne'] at h' <;>
    [rw [hd0_eq, hD_eq, ← EReal.coe_mul, EReal.coe_le_coe_iff, mul_comm, hA];
     rw [hd0_eq, hD_eq, ← EReal.coe_mul, EReal.coe_le_coe_iff, mul_comm, hA]] <;> exact h'
private lemma dim_nonpos_lower_generic [NeZero k] {D : EuclideanSpace ℝ (Fin k) → EReal}
    {d0 : EReal} (hd0_top : d0 ≠ ⊤) (hd0_bot : d0 ≠ ⊥) (hd0_nn : 0 ≤ d0)
    (hanti : ∀ {p q : EuclideanSpace ℝ (Fin k)}, (∀ j, p.ofLp j ≤ q.ofLp j) → D q ≤ D p)
    (hconv : ∀ (i : Fin k) (c : ℝ), c ≤ 0 → ∀ t : ℝ, D (EuclideanSpace.single i c) < (t : EReal) →
      ∀ ε : ℝ, 0 < ε → d0 ≤ ((((-c) / (1 - c)) * ε + (1 / (1 - c)) * t : ℝ) : EReal))
    {q : EuclideanSpace ℝ (Fin k)} (hq : ∀ j, q.ofLp j ≤ 0) :
    d0 * ((1 - (∑ j, q.ofLp j) / k : ℝ) : EReal) ≤ D q := by
  have hcoord : ∀ i : Fin k, (((1 - q.ofLp i) * d0.toReal : ℝ) : EReal) ≤ D q := fun i ↦ by
    let qi : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single i (q.ofLp i)
    have h1q : 0 < 1 - q.ofLp i := by linarith [hq i]
    refine le_trans (ereal_le_coe_of_forall_lt fun t ht ↦ ?_) (hanti (p := q) (q := qi) fun j ↦ by
      by_cases hj : j = i; · subst hj; simp [qi]
      · simp [qi, hj, hq j])
    have hle_t := fun ε (hε : 0 < ε) ↦
      ereal_toReal_le_of_le_coe hd0_bot (hconv i (q.ofLp i) (hq i) t ht ε hε)
    have hle0 : d0.toReal ≤ (1 / (1 - q.ofLp i)) * t := le_of_forall_pos_le_add fun ε hε ↦ by
      let a := (-q.ofLp i) / (1 - q.ofLp i)
      rcases eq_or_lt_of_le (div_nonneg (neg_nonneg.mpr (hq i)) h1q.le : 0 ≤ a) with ha0 | ha_gt
      · have h1 := hle_t 1 zero_lt_one; dsimp [a] at ha0; rw [← ha0] at h1; linarith
      · have h1 := hle_t (ε / a) (div_pos hε ha_gt)
        dsimp [a] at h1; rw [mul_div_cancel₀ _ ha_gt.ne', add_comm] at h1; exact h1
    rw [one_div, ← div_eq_inv_mul] at hle0; exact (le_div_iff₀' h1q).mp hle0
  rcases eq_or_ne (D q) ⊤ with htop | hne_top; · rw [htop]; exact le_top
  have hne_bot : D q ≠ ⊥ := ((EReal.bot_lt_coe 0).trans_le ((EReal.coe_le_coe_iff.mpr
    (mul_nonneg (by linarith [hq 0]) (EReal.toReal_nonneg hd0_nn))).trans (hcoord 0))).ne'
  exact (ereal_mul_sub_div_of_sum hd0_top hd0_bot hne_top hne_bot q).1 (Finset.sum_le_sum fun i _ ↦
    by have hi := hcoord i; rwa [← EReal.coe_toReal hne_top hne_bot, EReal.coe_le_coe_iff] at hi)
private lemma dim_mem_Icc_upper_generic [NeZero k] {D : EuclideanSpace ℝ (Fin k) → EReal}
    {d0 : EReal} (hd0_top : d0 ≠ ⊤) (hd0_bot : d0 ≠ ⊥)
    (hanti : ∀ {p q : EuclideanSpace ℝ (Fin k)}, (∀ j, p.ofLp j ≤ q.ofLp j) → D q ≤ D p)
    (hD_le1 : ∀ q : EuclideanSpace ℝ (Fin k), (∀ j, 0 ≤ q.ofLp j) → D q ≤ 1)
    (hconv : ∀ (i : Fin k) (c : ℝ), 0 ≤ c → c ≤ 1 → ∀ ε : ℝ, 0 < ε →
      D (EuclideanSpace.single i c) ≤ ((c * ε + (1 - c) * (d0.toReal + ε) : ℝ) : EReal))
    {q : EuclideanSpace ℝ (Fin k)} (hq : ∀ j, 0 ≤ q.ofLp j ∧ q.ofLp j ≤ 1) :
    D q ≤ d0 * ((1 - (∑ j, q.ofLp j) / k : ℝ) : EReal) := by
  rcases eq_or_ne (D q) ⊥ with hbot | hne_bot; · rw [hbot]; exact bot_le
  have hne_top : D q ≠ ⊤ := ((hD_le1 q fun j ↦ (hq j).1).trans_lt (EReal.coe_lt_top 1)).ne
  exact (ereal_mul_sub_div_of_sum hd0_top hd0_bot hne_top hne_bot q).2
    (Finset.sum_le_sum fun i _ ↦ le_of_forall_pos_le_add fun ε hε ↦ by
      let qi : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single i (q.ofLp i)
      have hanti_i : D q ≤ D qi := hanti fun j ↦ by
        by_cases hj : j = i; · subst hj; simp [qi]
        · simp [qi, hj, (hq j).1]
      have hle := hanti_i.trans (hconv i (q.ofLp i) (hq i).1 (hq i).2 ε hε)
      rw [← EReal.coe_toReal hne_top hne_bot, EReal.coe_le_coe_iff] at hle
      exact hle.trans_eq (by ring))
private lemma dim_div_mul_sub_of_le_mul [NeZero k] [IsProbabilityMeasure ν] {α : ℝ}
    (hν : IsQuasiAhlforsMeasure ν α) {d0 : EReal} (hd0_top : d0 ≠ ⊤) (hd0_bot : d0 ≠ ⊥)
    (hd0_le1 : d0 ≤ 1) {q : EuclideanSpace ℝ (Fin k)} {D : EReal}
    (hD : D ≤ d0 * ((1 - (∑ j, q.ofLp j) / k : ℝ) : EReal))
    (hq : ∀ j, 0 ≤ q.ofLp j ∧ q.ofLp j ≤ 1) :
    D ≤ (((d : ℝ) / k * (k - ∑ j, q.ofLp j) : ℝ) : EReal) := by
  have hd_ne : NeZero d := neZero_dim_of_isQuasiAhlforsMeasure ν hν
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos d)
  have hk : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  have hsum_le : (∑ j : Fin k, q.ofLp j) ≤ k := by
    simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ (hq j).2
  have h1_sub : 0 ≤ 1 - (∑ j, q.ofLp j) / k := by rw [sub_nonneg, div_le_one hk]; linarith
  refine hD.trans ?_; rw [← EReal.coe_toReal hd0_top hd0_bot, ← EReal.coe_mul, EReal.coe_le_coe_iff]
  calc d0.toReal * (1 - (∑ j, q.ofLp j) / k)
      ≤ 1 * (1 - (∑ j, q.ofLp j) / k) :=
        mul_le_mul_of_nonneg_right (ereal_toReal_le_of_le_coe hd0_bot hd0_le1) h1_sub
    _ = (1 : ℝ) / k * (k - ∑ j, q.ofLp j) := by field_simp [hk.ne']
    _ ≤ (d : ℝ) / k * (k - ∑ j, q.ofLp j) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hd1 hk.le) (by linarith)
private lemma subset_support_of_mixedHausdorffDim_neg_single_lt [IsProbabilityMeasure ν]
    {i : Fin k} {c t : ℝ} (hc : c < 0) {E : Set (EuclideanSpace ℝ (Fin d))} (hE : E ⊆ ν.support)
    (hlt : mixedHausdorffDim μ ν (EuclideanSpace.single i c) E < (t : EReal)) :
    E ⊆ (μ i).support := fun x₀ hx₀ ↦ by
  by_contra hxμ
  obtain ⟨U, hUx, hU0⟩ := Measure.notMem_support_iff_exists.mp hxμ
  obtain ⟨δ, hδ, hball_U⟩ := Metric.mem_nhds_iff.mp hUx
  have htop_all : ∀ s : ℝ, mixedHausdorffMeasure μ ν (EuclideanSpace.single i c) s E = ⊤ :=
    fun s ↦ by
      have htop_pre : mixedHausdorffPre μ ν (EuclideanSpace.single i c) s {x₀} = ⊤ := by
        refine eq_top_iff.mpr ((le_iInf₂ fun S x ↦ le_iInf₂ fun r hcov ↦ ?_).trans
          (mixedHausdorffPreAux_le_mixedHausdorffPre μ ν _ s hδ {x₀}))
        obtain ⟨m, hmS, _⟩ := mem_iUnion₂.mp (hcov.2 (mem_singleton x₀))
        obtain ⟨hxm_eq, hrm_pos, h2r_lt⟩ := hcov.1 m hmS
        have hν_ne : (ν (ball x₀ (r m))) ^ s ≠ 0 := fun h0 ↦
          (ENNReal.rpow_eq_zero_iff.mp h0).elim
            (fun h ↦ (measure_ball_pos_of_mem_support (hE hx₀) hrm_pos).ne' h.1)
            (fun h ↦ (prob_le_one' (μ := ν)).trans_lt ENNReal.one_lt_top |>.ne h.1)
        have hprod_top : (∏ j : Fin k, (μ j (ball x₀ (r m))) ^
            ((EuclideanSpace.single i c : EuclideanSpace ℝ (Fin k)).ofLp j)) = ⊤ := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          have hi_top : (μ i (ball x₀ (r m))) ^
              ((EuclideanSpace.single i c : EuclideanSpace ℝ (Fin k)).ofLp i) = ⊤ := by
            simp only [PiLp.single_apply, ↓reduceIte]
            rw [measure_mono_null ((Metric.ball_subset_ball (by linarith)).trans hball_U) hU0,
              ENNReal.zero_rpow_of_neg hc]
          have herase : (∏ j ∈ Finset.univ.erase i, (μ j (ball x₀ (r m))) ^
              ((EuclideanSpace.single i c : EuclideanSpace ℝ (Fin k)).ofLp j)) = 1 :=
            Finset.prod_eq_one fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
          rw [hi_top, herase, mul_one]
        have hwt_top : mixedBallWeight μ ν (EuclideanSpace.single i c) s (x m) (r m) = ⊤ := by
          rw [mem_singleton_iff.mp hxm_eq, mixedBallWeight_def, hprod_top, ENNReal.top_mul hν_ne]
        exact hwt_top ▸ le_tsum
          (fun j : ↥S ↦ mixedBallWeight μ ν (EuclideanSpace.single i c) s (x j.1) (r j.1)) ⟨m, hmS⟩
      exact eq_top_iff.mpr (htop_pre.symm.le.trans
        ((mixedHausdorffPre_le_mixedHausdorffMeasure μ ν _ s {x₀}).trans
          (mixedHausdorffMeasure_mono μ ν _ s (singleton_subset_iff.mpr hx₀))))
  rw [mixedHausdorffDim_def] at hlt
  have hempty : {s : ℝ | mixedHausdorffMeasure μ ν (EuclideanSpace.single i c) s E = 0} = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun s hs ↦ ENNReal.top_ne_zero (htop_all s ▸ hs)
  simp [hempty] at hlt

/-- Lower bound for nonpositive exponents $q \le 0$ on arbitrary subsets
$E \subseteq \mathrm{supp}(\nu)$ (including all $E \subseteq S_\mu \cap S_\nu$). -/
theorem mul_nuHausdorffDim_le_mixedHausdorffDim_of_nonpos [NeZero k]
    [∀ j, IsProbabilityMeasure (μ j)] [IsProbabilityMeasure ν] {α : ℝ}
    (hν : IsQuasiAhlforsMeasure ν α) {q : EuclideanSpace ℝ (Fin k)} (hq : ∀ j, q.ofLp j ≤ 0)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : E ⊆ ν.support) (hν_dbl : IsDoublingOn ν E) :
    nuHausdorffDim ν E * ((1 - (∑ j, q.ofLp j) / k : ℝ) : EReal) ≤
      mixedHausdorffDim μ ν q E := by
  rcases eq_empty_or_nonempty E with rfl | hne
  · have hpos : (0 : EReal) < ((1 - (∑ j, q.ofLp j) / k : ℝ) : EReal) :=
      EReal.coe_lt_coe_iff.mpr (by
        have hsum : (∑ j : Fin k, q.ofLp j) ≤ 0 := Finset.sum_nonpos fun j _ ↦ hq j
        have hk : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
        linarith [div_nonpos_of_nonpos_of_nonneg hsum hk.le])
    rw [nuHausdorffDim_def, mixedHausdorffDim_empty, mixedHausdorffDim_empty,
      EReal.bot_mul_of_pos hpos]
  obtain ⟨hν_top, hν_bot⟩ := nuHausdorffDim_ne_top_ne_bot ν hν hne
  refine dim_nonpos_lower_generic hν_top hν_bot (zero_le_nuHausdorffDim_of_nonempty ν hne)
    (fun h ↦ mixedHausdorffDim_anti_q μ ν h E) (fun i c hc t ht ε hε ↦ ?_) hq
  have h1c : 0 < 1 - c := by linarith
  rcases eq_or_lt_of_le hc with rfl | hc_neg
  · rw [show (EuclideanSpace.single i (0 : ℝ) : EuclideanSpace ℝ (Fin k)) = 0 by ext j; simp,
      mixedHausdorffDim_zero_q] at ht
    simpa using ht.le
  · have hEi : E ⊆ (μ i).support :=
      subset_support_of_mixedHausdorffDim_neg_single_lt μ ν hc_neg hE ht
    have ha_pos : 0 < (-c) / (1 - c) := div_pos (neg_pos.mpr hc_neg) h1c
    have ha_lt1 : (-c) / (1 - c) < 1 := (div_lt_one h1c).mpr (by linarith)
    have hconv := mixedHausdorffDim_convex_le_of_ballWeight μ ν hν ha_pos ha_lt1
      (fun _ hx _ hr ↦ mixedBallWeight_single_convex_combo μ ν i 1 c ε t _ ha_pos.le ha_lt1.le hr
        (hEi hx) (hE hx))
      (fun j hj ↦ by rw [single_zero_combo i h1c.ne'] at hj; simp at hj) hν_dbl
      ((mixedPackingDim_basisVec_le_zero μ ν hν i E).trans_lt (EReal.coe_lt_coe_iff.mpr hε)) ht
    rw [single_zero_combo i h1c.ne', mixedHausdorffDim_zero_q] at hconv
    exact hconv.trans_eq (by congr 1; field_simp [h1c.ne']; ring)

/-- Real `.toReal` lower bound for nonpositive exponents $q \le 0$ on arbitrary subsets
$E \subseteq \mathrm{supp}(\nu)$. -/
theorem mul_nuHausdorffDim_toReal_le_mixedHausdorffDim_toReal_of_nonpos [NeZero k]
    [∀ j, IsProbabilityMeasure (μ j)] [IsProbabilityMeasure ν] {α : ℝ}
    (hν : IsQuasiAhlforsMeasure ν α) {q : EuclideanSpace ℝ (Fin k)} (hq : ∀ j, q.ofLp j ≤ 0)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : E ⊆ ν.support) (hν_dbl : IsDoublingOn ν E)
    (htop : mixedHausdorffDim μ ν q E ≠ ⊤) :
    (1 - (∑ j, q.ofLp j) / k) * (nuHausdorffDim ν E).toReal ≤
      (mixedHausdorffDim μ ν q E).toReal := by
  rcases eq_empty_or_nonempty E with rfl | hne
  · simp [nuHausdorffDim_def]
  have h := mul_nuHausdorffDim_le_mixedHausdorffDim_of_nonpos μ ν hν hq hE hν_dbl
  obtain ⟨hν_top, hν_bot⟩ := nuHausdorffDim_ne_top_ne_bot ν hν hne
  have h0_le : 0 ≤ (1 - (∑ j, q.ofLp j) / k) * (nuHausdorffDim ν E).toReal := mul_nonneg
    (sub_nonneg.mpr ((div_nonpos_of_nonpos_of_nonneg (Finset.sum_nonpos fun j _ ↦ hq j)
      (Nat.cast_pos.mpr (NeZero.pos k)).le).trans zero_le_one))
    (EReal.toReal_nonneg (zero_le_nuHausdorffDim_of_nonempty ν hne))
  rw [← EReal.coe_toReal hν_top hν_bot, ← EReal.coe_mul] at h
  have hbot : mixedHausdorffDim μ ν q E ≠ ⊥ := ((EReal.bot_lt_coe 0).trans_le
    ((EReal.coe_le_coe_iff.mpr (by rw [mul_comm]; exact h0_le)).trans h)).ne'
  rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff] at h; linarith

/-- Upper bound for $q \in [0, 1]^k$ on arbitrary subsets $E \subseteq \mathrm{supp}(\nu)$
(including all $E \subseteq S_\mu \cap S_\nu$). -/
theorem mixedHausdorffDim_le_mul_nuHausdorffDim_of_mem_Icc [NeZero k]
    [∀ j, IsProbabilityMeasure (μ j)] [IsProbabilityMeasure ν] {α : ℝ}
    (hν : IsQuasiAhlforsMeasure ν α) {q : EuclideanSpace ℝ (Fin k)}
    (hq : ∀ j, 0 ≤ q.ofLp j ∧ q.ofLp j ≤ 1) {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : E ⊆ ν.support) (hμ_dbl : ∀ j, IsDoublingOn (μ j) E) (hν_dbl : IsDoublingOn ν E) :
    mixedHausdorffDim μ ν q E ≤ nuHausdorffDim ν E * ((1 - (∑ j, q.ofLp j) / k : ℝ) : EReal) := by
  rcases eq_empty_or_nonempty E with rfl | hne
  · rw [mixedHausdorffDim_empty]; exact bot_le
  obtain ⟨hν_top, hν_bot⟩ := nuHausdorffDim_ne_top_ne_bot ν hν hne
  refine dim_mem_Icc_upper_generic hν_top hν_bot (fun h ↦ mixedHausdorffDim_anti_q μ ν h E)
    (fun r hr ↦ mixedHausdorffDim_le_one_of_nonneg μ ν hν hr E) (fun i c hc0 hc1 ε hε ↦ ?_) hq
  have h0_lt : mixedHausdorffDim μ ν 0 E < (((nuHausdorffDim ν E).toReal + ε : ℝ) : EReal) := by
    rw [mixedHausdorffDim_zero_q]; conv_lhs => rw [← EReal.coe_toReal hν_top hν_bot]
    exact EReal.coe_lt_coe_iff.mpr (by linarith)
  have he_nn : ∀ j : Fin k, 0 ≤ (EuclideanSpace.single i (1 : ℝ) :
      EuclideanSpace ℝ (Fin k)).ofLp j := fun j ↦ by by_cases hj : j = i <;> simp [hj]
  have hconv := mixedHausdorffDim_convex_le_of_nonneg μ ν hν he_nn (fun _ ↦ le_rfl) hc0 hc1 hE
    (fun j _ ↦ hμ_dbl j) hν_dbl
    ((mixedPackingDim_basisVec_le_zero μ ν hν i E).trans_lt (EReal.coe_lt_coe_iff.mpr hε)) h0_lt
  rwa [single_one_combo] at hconv

/-- Ambient-dimension upper bound for $q \in [0, 1]^k$ on arbitrary subsets
$E \subseteq \mathrm{supp}(\nu)$. -/
theorem mixedHausdorffDim_le_dim_div_mul_sub_of_mem_Icc [NeZero k]
    [∀ j, IsProbabilityMeasure (μ j)] [IsProbabilityMeasure ν] {α : ℝ}
    (hν : IsQuasiAhlforsMeasure ν α) {q : EuclideanSpace ℝ (Fin k)}
    (hq : ∀ j, 0 ≤ q.ofLp j ∧ q.ofLp j ≤ 1) {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : E ⊆ ν.support) (hμ_dbl : ∀ j, IsDoublingOn (μ j) E) (hν_dbl : IsDoublingOn ν E) :
    mixedHausdorffDim μ ν q E ≤ (((d : ℝ) / k * (k - ∑ j, q.ofLp j) : ℝ) : EReal) := by
  rcases eq_empty_or_nonempty E with rfl | hne
  · rw [mixedHausdorffDim_empty]; exact bot_le
  obtain ⟨hν_top, hν_bot⟩ := nuHausdorffDim_ne_top_ne_bot ν hν hne
  exact dim_div_mul_sub_of_le_mul ν hν hν_top hν_bot (nuHausdorffDim_le_one ν hν E)
    (mixedHausdorffDim_le_mul_nuHausdorffDim_of_mem_Icc μ ν hν hq hE hμ_dbl hν_dbl) hq

/-- Real `.toReal` upper bound for $q \in [0, 1]^k$ on arbitrary subsets
$E \subseteq \mathrm{supp}(\nu)$. -/
theorem mixedHausdorffDim_toReal_le_mul_nuHausdorffDim_toReal_of_mem_Icc [NeZero k]
    [∀ j, IsProbabilityMeasure (μ j)] [IsProbabilityMeasure ν] {α : ℝ}
    (hν : IsQuasiAhlforsMeasure ν α) {q : EuclideanSpace ℝ (Fin k)}
    (hq : ∀ j, 0 ≤ q.ofLp j ∧ q.ofLp j ≤ 1) {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : E ⊆ ν.support) (hμ_dbl : ∀ j, IsDoublingOn (μ j) E) (hν_dbl : IsDoublingOn ν E) :
    (mixedHausdorffDim μ ν q E).toReal ≤
      (1 - (∑ j, q.ofLp j) / k) * (nuHausdorffDim ν E).toReal := by
  rcases eq_empty_or_nonempty E with rfl | hne
  · simp [nuHausdorffDim_def]
  obtain ⟨hν_top, hν_bot⟩ := nuHausdorffDim_ne_top_ne_bot ν hν hne
  rcases eq_or_ne (mixedHausdorffDim μ ν q E) ⊥ with hbot | hne_bot
  · rw [hbot, EReal.toReal_bot]
    exact mul_nonneg (sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr (NeZero.pos k))).mpr
      (by simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ (hq j).2)))
      (EReal.toReal_nonneg (zero_le_nuHausdorffDim_of_nonempty ν hne))
  · have h := mixedHausdorffDim_le_mul_nuHausdorffDim_of_mem_Icc μ ν hν hq hE hμ_dbl hν_dbl
    rw [← EReal.coe_toReal hν_top hν_bot, ← EReal.coe_mul] at h
    exact (ereal_toReal_le_of_le_coe hne_bot h).trans_eq (mul_comm _ _)

/-- Packing lower bound for nonpositive exponents $q \le 0$ on arbitrary subsets
$E \subseteq \mathrm{supp}(\nu)$ (including all $E \subseteq S_\mu \cap S_\nu$, with zero doubling
assumptions). -/
theorem mul_nuPackingDim_le_mixedPackingDim_of_nonpos [NeZero k]
    [∀ j, IsProbabilityMeasure (μ j)] [IsProbabilityMeasure ν] {α : ℝ}
    (hν : IsQuasiAhlforsMeasure ν α) {q : EuclideanSpace ℝ (Fin k)} (hq : ∀ j, q.ofLp j ≤ 0)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : E ⊆ ν.support) :
    nuPackingDim ν E * ((1 - (∑ j, q.ofLp j) / k : ℝ) : EReal) ≤ mixedPackingDim μ ν q E := by
  rcases eq_empty_or_nonempty E with rfl | hne
  · have hpos : (0 : EReal) < ((1 - (∑ j, q.ofLp j) / k : ℝ) : EReal) :=
      EReal.coe_lt_coe_iff.mpr (by
        have hsum : (∑ j : Fin k, q.ofLp j) ≤ 0 := Finset.sum_nonpos fun j _ ↦ hq j
        have hk : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
        linarith [div_nonpos_of_nonpos_of_nonneg hsum hk.le])
    rw [nuPackingDim_def, mixedPackingDim_empty, mixedPackingDim_empty,
      EReal.bot_mul_of_pos hpos]
  obtain ⟨hν_top, hν_bot⟩ := nuPackingDim_ne_top_ne_bot ν hν hne
  refine dim_nonpos_lower_generic hν_top hν_bot (zero_le_nuPackingDim_of_nonempty ν hne)
    (fun h ↦ mixedPackingDim_anti_q μ ν h E) (fun i c hc t ht ε hε ↦ ?_) hq
  have h1c : 0 < 1 - c := by linarith
  rcases eq_or_lt_of_le hc with rfl | hc_neg
  · rw [show (EuclideanSpace.single i (0 : ℝ) : EuclideanSpace ℝ (Fin k)) = 0 by ext j; simp,
      mixedPackingDim_zero_q] at ht
    simpa using ht.le
  · have hEi : E ⊆ (μ i).support := subset_support_of_mixedHausdorffDim_neg_single_lt μ ν hc_neg
      hE ((mixedHausdorffDim_le_mixedPackingDim μ ν _ E).trans_lt ht)
    have ha_pos : 0 < (-c) / (1 - c) := div_pos (neg_pos.mpr hc_neg) h1c
    have ha_lt1 : (-c) / (1 - c) < 1 := (div_lt_one h1c).mpr (by linarith)
    have hconv := mixedPackingDim_convex_le_of_ballWeight μ ν hν ha_pos ha_lt1
      (fun _ hx _ hr ↦ mixedBallWeight_single_convex_combo μ ν i 1 c ε t _ ha_pos.le ha_lt1.le hr
        (hEi hx) (hE hx))
      ((mixedPackingDim_basisVec_le_zero μ ν hν i E).trans_lt (EReal.coe_lt_coe_iff.mpr hε)) ht
    rw [single_zero_combo i h1c.ne', mixedPackingDim_zero_q] at hconv
    exact hconv.trans_eq (by congr 1; field_simp [h1c.ne']; ring)

/-- Packing upper bound for $q \in [0, 1]^k$ on arbitrary subsets $E \subseteq \mathrm{supp}(\nu)$
(including all $E \subseteq S_\mu \cap S_\nu$, with zero doubling assumptions). -/
theorem mixedPackingDim_le_mul_nuPackingDim_of_mem_Icc [NeZero k]
    [∀ j, IsProbabilityMeasure (μ j)] [IsProbabilityMeasure ν] {α : ℝ}
    (hν : IsQuasiAhlforsMeasure ν α) {q : EuclideanSpace ℝ (Fin k)}
    (hq : ∀ j, 0 ≤ q.ofLp j ∧ q.ofLp j ≤ 1) {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : E ⊆ ν.support) :
    mixedPackingDim μ ν q E ≤ nuPackingDim ν E * ((1 - (∑ j, q.ofLp j) / k : ℝ) : EReal) := by
  rcases eq_empty_or_nonempty E with rfl | hne
  · rw [mixedPackingDim_empty]; exact bot_le
  obtain ⟨hν_top, hν_bot⟩ := nuPackingDim_ne_top_ne_bot ν hν hne
  refine dim_mem_Icc_upper_generic hν_top hν_bot (fun h ↦ mixedPackingDim_anti_q μ ν h E)
    (fun r hr ↦ mixedPackingDim_le_one_of_nonneg μ ν hν hr E) (fun i c hc0 hc1 ε hε ↦ ?_) hq
  rcases eq_or_lt_of_le hc0 with rfl | hc_pos
  · rw [show (EuclideanSpace.single i (0 : ℝ) : EuclideanSpace ℝ (Fin k)) = 0 by ext j; simp,
      mixedPackingDim_zero_q]; conv_lhs => rw [← EReal.coe_toReal hν_top hν_bot]
    exact EReal.coe_le_coe_iff.mpr (by linarith)
  rcases eq_or_lt_of_le hc1 with rfl | hc_lt1
  · exact (mixedPackingDim_basisVec_le_zero μ ν hν i E).trans
      (EReal.coe_le_coe_iff.mpr (by linarith))
  have h0_lt : mixedPackingDim μ ν 0 E < (((nuPackingDim ν E).toReal + ε : ℝ) : EReal) := by
    rw [mixedPackingDim_zero_q]; conv_lhs => rw [← EReal.coe_toReal hν_top hν_bot]
    exact EReal.coe_lt_coe_iff.mpr (by linarith)
  have he_nn : ∀ j : Fin k, 0 ≤ (EuclideanSpace.single i (1 : ℝ) :
      EuclideanSpace ℝ (Fin k)).ofLp j := fun j ↦ by by_cases hj : j = i <;> simp [hj]
  have hconv := mixedPackingDim_convex_le_of_nonneg μ ν hν he_nn (fun _ ↦ le_rfl) hc_pos hc_lt1 hE
    ((mixedPackingDim_basisVec_le_zero μ ν hν i E).trans_lt (EReal.coe_lt_coe_iff.mpr hε)) h0_lt
  rwa [single_one_combo] at hconv

/-- Ambient-dimension packing upper bound for $q \in [0, 1]^k$ on arbitrary subsets
$E \subseteq \mathrm{supp}(\nu)$. -/
theorem mixedPackingDim_le_dim_div_mul_sub_of_mem_Icc [NeZero k]
    [∀ j, IsProbabilityMeasure (μ j)] [IsProbabilityMeasure ν] {α : ℝ}
    (hν : IsQuasiAhlforsMeasure ν α) {q : EuclideanSpace ℝ (Fin k)}
    (hq : ∀ j, 0 ≤ q.ofLp j ∧ q.ofLp j ≤ 1) {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : E ⊆ ν.support) :
    mixedPackingDim μ ν q E ≤ (((d : ℝ) / k * (k - ∑ j, q.ofLp j) : ℝ) : EReal) := by
  rcases eq_empty_or_nonempty E with rfl | hne
  · rw [mixedPackingDim_empty]; exact bot_le
  obtain ⟨hν_top, hν_bot⟩ := nuPackingDim_ne_top_ne_bot ν hν hne
  exact dim_div_mul_sub_of_le_mul ν hν hν_top hν_bot (nuPackingDim_le_one ν hν E)
    (mixedPackingDim_le_mul_nuPackingDim_of_mem_Icc μ ν hν hq hE) hq

private lemma mixedHausdorffDim_fin1_nonneg_of_not_subset_support
    (μ₁ : Fin 1 → Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure (μ₁ 0)]
    {q : EuclideanSpace ℝ (Fin 1)} (hnot : ¬ (μ₁ 0).support ⊆ ν.support) :
    0 ≤ mixedHausdorffDim μ₁ ν q (jointSupport μ₁ ν) := by
  obtain ⟨x₀, hxμ, hxν⟩ := Set.not_subset.mp hnot
  obtain ⟨U, hUx, hU0⟩ := Measure.notMem_support_iff_exists.mp hxν
  obtain ⟨δ, hδ, hball_U⟩ := Metric.mem_nhds_iff.mp hUx
  rw [mixedHausdorffDim_def]; refine le_sInf fun y ⟨t, ht0, hyt⟩ ↦ hyt ▸ ?_
  rw [Set.mem_ofPred_eq] at ht0; rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
  by_contra ht_neg; push Not at ht_neg
  have htop_pre : mixedHausdorffPre μ₁ ν q t {x₀} = ⊤ := by
    refine eq_top_iff.mpr ((le_iInf₂ fun S x ↦ le_iInf₂ fun r hc ↦ ?_).trans
      (mixedHausdorffPreAux_le_mixedHausdorffPre μ₁ ν q t hδ {x₀}))
    obtain ⟨m, hmS, _⟩ := mem_iUnion₂.mp (hc.2 (mem_singleton x₀))
    obtain ⟨hxm_eq, hrm_pos, _⟩ := hc.1 m hmS
    have hμ_ne : (μ₁ 0 (ball x₀ (r m))) ^ (q.ofLp 0) ≠ 0 := fun h0 ↦
      (ENNReal.rpow_eq_zero_iff.mp h0).elim
        (fun h ↦ (measure_ball_pos_of_mem_support hxμ hrm_pos).ne' h.1)
        (fun h ↦ (prob_le_one' (μ := μ₁ 0)).trans_lt ENNReal.one_lt_top |>.ne h.1)
    exact (by rw [mem_singleton_iff.mp hxm_eq, mixedBallWeight_def, Fin.prod_univ_one,
      measure_mono_null ((Metric.ball_subset_ball (by linarith)).trans hball_U) hU0,
      ENNReal.zero_rpow_of_neg ht_neg, ENNReal.mul_top hμ_ne] :
        mixedBallWeight μ₁ ν q t (x m) (r m) = ⊤) ▸
      le_tsum (fun j : ↥S ↦ mixedBallWeight μ₁ ν q t (x j.1) (r j.1)) ⟨m, hmS⟩
  have htop_meas : mixedHausdorffMeasure μ₁ ν q t (jointSupport μ₁ ν) = ⊤ := eq_top_iff.mpr
    (htop_pre.symm.le.trans ((mixedHausdorffPre_le_mixedHausdorffMeasure μ₁ ν q t {x₀}).trans
      (mixedHausdorffMeasure_mono μ₁ ν q t (singleton_subset_iff.mpr
        (Or.inl (mem_vectorSupport_iff.mpr ⟨0, hxμ⟩))))))
  rw [htop_meas] at ht0; exact ENNReal.top_ne_zero ht0

/-- Repaired $k = 1$ Hausdorff lower bound on $S_\xi$ for $q_0 \ge 1$. -/
theorem one_sub_mul_nuPackingDim_le_mixedHausdorffDim_fin1
    (μ₁ : Fin 1 → Measure (EuclideanSpace ℝ (Fin d))) [∀ j, IsProbabilityMeasure (μ₁ j)]
    [IsProbabilityMeasure ν] {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α)
    (hμ_dbl : IsDoublingOn (μ₁ 0) (commonSupport μ₁ ν))
    (hν_dbl : IsDoublingOn ν (commonSupport μ₁ ν)) {q : EuclideanSpace ℝ (Fin 1)}
    (hq : 1 ≤ q.ofLp 0) : (((1 - q.ofLp 0) * (nuPackingDim ν (jointSupport μ₁ ν)).toReal : ℝ) :
      EReal) ≤ mixedHausdorffDim μ₁ ν q (jointSupport μ₁ ν) := by
  rw [nuPackingDim_jointSupport_eq_one μ₁ ν hν, EReal.toReal_one, mul_one]
  by_cases hsub : (μ₁ 0).support ⊆ ν.support
  · let E₀ : Set (EuclideanSpace ℝ (Fin d)) := (μ₁ 0).support
    have hE₀ : E₀ ⊆ commonSupport μ₁ ν := fun x hx ↦
      mem_commonSupport_iff.mpr ⟨fun j ↦ by fin_cases j; exact hx, hsub hx⟩
    have he0_nn : 0 ≤ mixedHausdorffDim μ₁ ν (EuclideanSpace.single 0 1) E₀ :=
      le_mixedHausdorffDim_of_mixedHausdorffMeasure_ne_zero μ₁ ν _ hν
        (zero_lt_one.trans_le ((one_le_mixedHausdorffPre_basisVec μ₁ ν 0 le_rfl Subset.rfl).trans
          (mixedHausdorffPre_le_mixedHausdorffMeasure μ₁ ν _ 0 E₀))).ne'
    have hq0_pos : 0 < q.ofLp 0 := zero_lt_one.trans_le hq; let a : ℝ := 1 - 1 / q.ofLp 0
    refine (ereal_le_coe_of_forall_lt fun t ht ↦ ?_).trans
      (mixedHausdorffDim_mono_set μ₁ ν q fun x hx ↦ Or.inl (mem_vectorSupport_iff.mpr ⟨0, hx⟩))
    have h0_le : 0 ≤ a + (1 - a) * t := le_of_forall_pos_le_add fun ε hε ↦ by
      have h0_lt : mixedPackingDim μ₁ ν 0 E₀ < ((1 + ε : ℝ) : EReal) := by
        rw [mixedPackingDim_zero_q]
        exact (nuPackingDim_le_one ν hν E₀).trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))
      have hconv := mixedHausdorffDim_convex_le μ₁ ν hν
        (sub_nonneg.mpr ((div_le_one hq0_pos).mpr hq)) (sub_le_self 1 (by positivity))
        hE₀ (fun j _ ↦ by fin_cases j; exact hμ_dbl.mono_set hE₀) (hν_dbl.mono_set hE₀) h0_lt ht
      rw [show a • (0 : EuclideanSpace ℝ (Fin 1)) + (1 - a) • q = EuclideanSpace.single 0 1 by
        ext j; fin_cases j; dsimp [a]; simp [hq0_pos.ne']] at hconv
      have h1 := EReal.coe_le_coe_iff.mp (he0_nn.trans hconv)
      linarith [mul_le_of_le_one_left hε.le (sub_le_self 1 (by positivity) : a ≤ 1)]
    rw [show 1 - a = 1 / q.ofLp 0 by dsimp [a]; ring] at h0_le
    nlinarith [mul_le_mul_of_nonneg_left h0_le hq0_pos.le, mul_div_cancel₀ (1 : ℝ) hq0_pos.ne']
  · exact (EReal.coe_le_coe_iff.mpr (by linarith)).trans
      (mixedHausdorffDim_fin1_nonneg_of_not_subset_support ν μ₁ hsub)

/-- Repaired $k = 1$ packing lower bound on $S_\xi$ for $q_0 \ge 1$. -/
theorem one_sub_mul_nuPackingDim_le_mixedPackingDim_fin1
    (μ₁ : Fin 1 → Measure (EuclideanSpace ℝ (Fin d))) [∀ j, IsProbabilityMeasure (μ₁ j)]
    [IsProbabilityMeasure ν] {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α)
    {q : EuclideanSpace ℝ (Fin 1)} (hq : 1 ≤ q.ofLp 0) :
    (((1 - q.ofLp 0) * (nuPackingDim ν (jointSupport μ₁ ν)).toReal : ℝ) : EReal) ≤
      mixedPackingDim μ₁ ν q (jointSupport μ₁ ν) := by
  rw [nuPackingDim_jointSupport_eq_one μ₁ ν hν, EReal.toReal_one, mul_one]
  by_cases hsub : (μ₁ 0).support ⊆ ν.support
  · let E₀ : Set (EuclideanSpace ℝ (Fin d)) := (μ₁ 0).support
    have hE₀ : E₀ ⊆ commonSupport μ₁ ν := fun x hx ↦
      mem_commonSupport_iff.mpr ⟨fun j ↦ by fin_cases j; exact hx, hsub hx⟩
    have he0_nn_H : 0 ≤ mixedHausdorffDim μ₁ ν (EuclideanSpace.single 0 1) E₀ :=
      le_mixedHausdorffDim_of_mixedHausdorffMeasure_ne_zero μ₁ ν _ hν
        (zero_lt_one.trans_le ((one_le_mixedHausdorffPre_basisVec μ₁ ν 0 le_rfl Subset.rfl).trans
          (mixedHausdorffPre_le_mixedHausdorffMeasure μ₁ ν _ 0 E₀))).ne'
    have he0_nn : 0 ≤ mixedPackingDim μ₁ ν (EuclideanSpace.single 0 1) E₀ :=
      he0_nn_H.trans (mixedHausdorffDim_le_mixedPackingDim μ₁ ν _ E₀)
    have hq0_pos : 0 < q.ofLp 0 := zero_lt_one.trans_le hq; let a : ℝ := 1 - 1 / q.ofLp 0
    refine (ereal_le_coe_of_forall_lt fun t ht ↦ ?_).trans
      (mixedPackingDim_mono_set μ₁ ν q fun x hx ↦ Or.inl (mem_vectorSupport_iff.mpr ⟨0, hx⟩))
    have h0_le : 0 ≤ a + (1 - a) * t := le_of_forall_pos_le_add fun ε hε ↦ by
      have h0_lt : mixedPackingDim μ₁ ν 0 E₀ < ((1 + ε : ℝ) : EReal) := by
        rw [mixedPackingDim_zero_q]
        exact (nuPackingDim_le_one ν hν E₀).trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))
      rcases eq_or_lt_of_le hq with hq_eq | hq_gt
      · have hq_vec : q = EuclideanSpace.single 0 1 := by ext j; fin_cases j; exact hq_eq.symm
        have ha0 : a = 0 := by dsimp [a]; rw [← hq_eq]; norm_num
        have hconv := EReal.coe_le_coe_iff.mp (he0_nn.trans (hq_vec ▸ ht.le))
        rw [ha0]; linarith
      · have ha_pos : 0 < a := sub_pos.mpr (div_lt_one hq0_pos |>.mpr hq_gt)
        have ha_lt1 : a < 1 := sub_lt_self 1 (by positivity)
        have hconv := mixedPackingDim_convex_le μ₁ ν hν ha_pos ha_lt1 hE₀ h0_lt ht
        rw [show a • (0 : EuclideanSpace ℝ (Fin 1)) + (1 - a) • q = EuclideanSpace.single 0 1 by
          ext j; fin_cases j; dsimp [a]; simp [hq0_pos.ne']] at hconv
        have h1 := EReal.coe_le_coe_iff.mp (he0_nn.trans hconv)
        linarith [mul_le_of_le_one_left hε.le ha_lt1.le]
    rw [show 1 - a = 1 / q.ofLp 0 by dsimp [a]; ring] at h0_le
    nlinarith [mul_le_mul_of_nonneg_left h0_le hq0_pos.le, mul_div_cancel₀ (1 : ℝ) hq0_pos.ne']
  · exact (EReal.coe_le_coe_iff.mpr (by linarith)).trans
      ((mixedHausdorffDim_fin1_nonneg_of_not_subset_support ν μ₁ hsub).trans
        (mixedHausdorffDim_le_mixedPackingDim μ₁ ν q _))

/-- Ambient-dimension $k = 1$ Hausdorff lower bound chain on $S_\xi$ for $q_0 \ge 1$. -/
theorem one_sub_mul_dim_le_mixedHausdorffDim_fin1
    (μ₁ : Fin 1 → Measure (EuclideanSpace ℝ (Fin d))) [∀ j, IsProbabilityMeasure (μ₁ j)]
    [IsProbabilityMeasure ν] {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α)
    (hμ_dbl : IsDoublingOn (μ₁ 0) (commonSupport μ₁ ν))
    (hν_dbl : IsDoublingOn ν (commonSupport μ₁ ν))
    {q : EuclideanSpace ℝ (Fin 1)} (hq : 1 ≤ q.ofLp 0) :
    (((1 - q.ofLp 0) * (d : ℝ) : ℝ) : EReal) ≤
      (((1 - q.ofLp 0) * (nuPackingDim ν (jointSupport μ₁ ν)).toReal : ℝ) : EReal) ∧
      (((1 - q.ofLp 0) * (nuPackingDim ν (jointSupport μ₁ ν)).toReal : ℝ) : EReal) ≤
        mixedHausdorffDim μ₁ ν q (jointSupport μ₁ ν) := by
  refine ⟨?_, one_sub_mul_nuPackingDim_le_mixedHausdorffDim_fin1 ν μ₁ hν hμ_dbl hν_dbl hq⟩
  have hd_ne : NeZero d := neZero_dim_of_isQuasiAhlforsMeasure ν hν
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos d)
  rw [nuPackingDim_jointSupport_eq_one μ₁ ν hν, EReal.toReal_one, EReal.coe_le_coe_iff]
  exact mul_le_mul_of_nonpos_left hd1 (sub_nonpos.mpr hq)

/-- Ambient-dimension $k = 1$ packing lower bound chain on $S_\xi$ for $q_0 \ge 1$. -/
theorem one_sub_mul_dim_le_mixedPackingDim_fin1
    (μ₁ : Fin 1 → Measure (EuclideanSpace ℝ (Fin d))) [∀ j, IsProbabilityMeasure (μ₁ j)]
    [IsProbabilityMeasure ν] {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α)
    {q : EuclideanSpace ℝ (Fin 1)} (hq : 1 ≤ q.ofLp 0) :
    (((1 - q.ofLp 0) * (d : ℝ) : ℝ) : EReal) ≤
      (((1 - q.ofLp 0) * (nuPackingDim ν (jointSupport μ₁ ν)).toReal : ℝ) : EReal) ∧
      (((1 - q.ofLp 0) * (nuPackingDim ν (jointSupport μ₁ ν)).toReal : ℝ) : EReal) ≤
        mixedPackingDim μ₁ ν q (jointSupport μ₁ ν) := by
  refine ⟨?_, one_sub_mul_nuPackingDim_le_mixedPackingDim_fin1 ν μ₁ hν hq⟩
  have hd_ne : NeZero d := neZero_dim_of_isQuasiAhlforsMeasure ν hν
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos d)
  rw [nuPackingDim_jointSupport_eq_one μ₁ ν hν, EReal.toReal_one, EReal.coe_le_coe_iff]
  exact mul_le_mul_of_nonpos_left hd1 (sub_nonpos.mpr hq)

/-- Explicit $k = 2$, $q_j \ge 1$ counterexample on $\overline{B}(0, 1/2) \subseteq \mathbb{R}^1$
showing $b_\xi(q), B_\xi(q) < \frac{\beta}{\beta - 1}\dim_\nu(S)$ at $q = (2, 2)$. -/
theorem counterexample_signRegime_ge_one_fin2 :
    let ν₀ := volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))
    let q : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) •
      (EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ))
    let β : ℝ := max (1 - 1 / q.ofLp 0) (1 - 1 / q.ofLp 1)
    mixedHausdorffDim (fun _ : Fin 2 ↦ ν₀) ν₀ q ν₀.support <
      ((β / (β - 1) : ℝ) : EReal) * nuHausdorffDim ν₀ ν₀.support ∧
    mixedPackingDim (fun _ : Fin 2 ↦ ν₀) ν₀ q ν₀.support <
      ((β / (β - 1) : ℝ) : EReal) * nuPackingDim ν₀ ν₀.support := by
  let ν₀ := volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))
  have hprob : IsProbabilityMeasure ν₀ := isProbabilityMeasure_volume_restrict_closedBall
  have hqa : IsQuasiAhlforsMeasure ν₀ 1 := isQuasiAhlforsMeasure_volume_restrict_closedBall
  let q : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) •
    (EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ))
  have hsum : (∑ j : Fin 2, q.ofLp j) = 4 := by rw [Fin.sum_univ_two]; simp [q]; norm_num
  have hβ : max (1 - 1 / q.ofLp 0) (1 - 1 / q.ofLp 1) = 1 / 2 := by simp [q]; norm_num
  change mixedHausdorffDim (fun _ : Fin 2 ↦ ν₀) ν₀ q ν₀.support < _ ∧
    mixedPackingDim (fun _ : Fin 2 ↦ ν₀) ν₀ q ν₀.support < _
  rw [mixedHausdorffDim_const_support ν₀ hqa q, mixedPackingDim_const_support ν₀ hqa q,
    nuHausdorffDim_support ν₀ hqa, nuPackingDim_support ν₀ hqa, hsum, hβ]
  norm_num [← EReal.coe_one]

end SignRegimeBounds

end Papers.arxiv_2103_05466
