module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuela Girotti, Ioannis Mitliagkas,
   Gauthier Gidel, "Convergence Analysis and Implicit Regularization of Feedback Alignment for
   Deep Linear Networks", arXiv:2110.10815 (v1), https://arxiv.org/abs/2110.10815. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2110_10815.Defs
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Forward Euler Discretization of Feedback Alignment

Convergence analysis of the forward Euler discretization of 2-layer scalar Feedback Alignment from
Section 5.1 and Appendix D.2 (`app_discreteFAconv2.tex`) of `arXiv:2110.10815v1` under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2110_10815.eulerSumSq`, `Papers.arxiv_2110_10815.eulerPoly`,
  `Papers.arxiv_2110_10815.euler_yt_eq`, `Papers.arxiv_2110_10815.euler_xt_step`,
  `Papers.arxiv_2110_10815.euler_St_step`: non-Markovian sum-of-squares reduction.
- `Papers.arxiv_2110_10815.eulerFixedPt`, `Papers.arxiv_2110_10815.eulerAuxSeq`,
  `Papers.arxiv_2110_10815.euler_aux_seq_monotone_conv`: cubic root `ℓ_α` and monotone
  convergence of the auxiliary recurrence.
- `Papers.arxiv_2110_10815.eulerDiagRoot`, `Papers.arxiv_2110_10815.eulerRegion`,
  `Papers.arxiv_2110_10815.isCompact_eulerRegion`,
  `Papers.arxiv_2110_10815.convex_eulerRegion`, `Papers.arxiv_2110_10815.eulerMaxPoly`,
  `Papers.arxiv_2110_10815.euler_seq_mem_region`: diagonal root `S*`, compact convex region `ℛ`,
  and confinement of `(x_t, S_t)` in `ℛ`.
- `Papers.arxiv_2110_10815.eulerFixedPt_limit_le_diagRoot`,
  `Papers.arxiv_2110_10815.euler_lemma_ellt1`, `Papers.arxiv_2110_10815.euler_lemma_ellt2`,
  `Papers.arxiv_2110_10815.euler_lemma_ellt3`,
  `Papers.arxiv_2110_10815.conv_discreteEulerFA_explicit`,
  `Papers.arxiv_2110_10815.conv_discreteEulerFA`,
  `Papers.arxiv_2110_10815.conv_discreteEulerFA_witness`: linear convergence to `λ` and witness.

## Source correspondence

- `discrete.tex` (`arXiv:2110.10815v1`, ``,
  ``, ``): `conv_discreteEulerFA`.
- `app_discreteFAconv2.tex` (`arXiv:2110.10815v1`,
  ``, ``, ``, ``,
  ``, ``, ``,
  ``, ``, ``, ``,
  ``, ``): `eulerSumSq`, `eulerPoly`, `euler_yt_eq`,
  `euler_xt_step`, `euler_St_step`, `eulerFixedPt`, `eulerAuxSeq`, `euler_aux_seq_monotone_conv`,
  `eulerDiagRoot`, `eulerRegion`, `isCompact_eulerRegion`, `convex_eulerRegion`, `eulerMaxPoly`,
  `euler_seq_mem_region`, `eulerSumSqLimit`, `eulerFixedPt_limit_le_diagRoot`, `eulerRateConst`,
  `euler_lemma_ellt1`, `euler_lemma_ellt2`, `euler_lemma_ellt3`, `conv_discreteEulerFA_explicit`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2110_10815

open Filter Set Topology
open scoped BigOperators

/-! ### 1. Non-Markovian Sum-of-Squares Reduction -/

/-- Cumulative sum of squared increments `S_t = ∑_{i < t} (x_{i+1} - x_i)²`. -/
def eulerSumSq (η d lam : ℝ) (t : ℕ) : ℝ :=
  ∑ i ∈ Finset.range t, ((eulerFASeq η d lam 0 0 (i + 1)).1 - (eulerFASeq η d lam 0 0 i).1) ^ 2

@[simp] lemma eulerSumSq_zero (η d lam : ℝ) : eulerSumSq η d lam 0 = 0 := by simp [eulerSumSq]

lemma eulerSumSq_succ (η d lam : ℝ) (t : ℕ) : eulerSumSq η d lam (t + 1) = eulerSumSq η d lam t +
    ((eulerFASeq η d lam 0 0 (t + 1)).1 - (eulerFASeq η d lam 0 0 t).1) ^ 2 := by
  simp [eulerSumSq, Finset.sum_range_succ]

lemma eulerSumSq_nonneg (η d lam : ℝ) (t : ℕ) : 0 ≤ eulerSumSq η d lam t :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma eulerSumSq_monotone (η d lam : ℝ) : Monotone (eulerSumSq η d lam) :=
  monotone_nat_of_le_succ fun t ↦ by
    rw [eulerSumSq_succ]
    linarith [sq_nonneg ((eulerFASeq η d lam 0 0 (t + 1)).1 - (eulerFASeq η d lam 0 0 t).1)]

/-- Cubic drift polynomial `P(x, S) = 2 d λ - x³ + x S`. -/
def eulerPoly (d lam x S : ℝ) : ℝ := 2 * d * lam - x ^ 3 + x * S

/-- Exact representation `y_t = (x_t² - S_t) / (2 d)` under zero initialization. -/
theorem euler_yt_eq {η d lam : ℝ} (hd : 0 < d) (t : ℕ) :
    (eulerFASeq η d lam 0 0 t).2 =
      ((eulerFASeq η d lam 0 0 t).1 ^ 2 - eulerSumSq η d lam t) / (2 * d) := by
  induction t with
  | zero => simp [eulerFASeq_zero]
  | succ t ih =>
    rw [eulerSumSq_succ, eulerFASeq_succ]; dsimp only
    rw [ih]; field_simp [show (2 : ℝ) * d ≠ 0 by linarith]; ring

/-- Reduced non-Markovian recurrence `x_{t+1} = x_t + (η / 2) P(x_t, S_t)`. -/
theorem euler_xt_step {η d lam : ℝ} (hd : 0 < d) (t : ℕ) :
    (eulerFASeq η d lam 0 0 (t + 1)).1 = (eulerFASeq η d lam 0 0 t).1 +
      (η / 2) * eulerPoly d lam (eulerFASeq η d lam 0 0 t).1 (eulerSumSq η d lam t) := by
  rw [eulerFASeq_succ]; dsimp only
  rw [euler_yt_eq hd t]; dsimp [eulerPoly]; field_simp [show (2 : ℝ) * d ≠ 0 by linarith]; ring

/-- Coupled recurrence `S_{t+1} = S_t + (η² / 4) P(x_t, S_t)²`. -/
theorem euler_St_step {η d lam : ℝ} (hd : 0 < d) (t : ℕ) :
    eulerSumSq η d lam (t + 1) = eulerSumSq η d lam t +
      (η ^ 2 / 4) * (eulerPoly d lam (eulerFASeq η d lam 0 0 t).1 (eulerSumSq η d lam t)) ^ 2 := by
  rw [eulerSumSq_succ, euler_xt_step hd t]; ring

private lemma euler_err_eq {η d lam : ℝ} (hd : 0 < d) (t : ℕ) :
    lam - (eulerFASeq η d lam 0 0 t).2 * (eulerFASeq η d lam 0 0 t).1 =
      eulerPoly d lam (eulerFASeq η d lam 0 0 t).1 (eulerSumSq η d lam t) / (2 * d) := by
  rw [euler_yt_eq hd t]; dsimp [eulerPoly]; field_simp [show (2 : ℝ) * d ≠ 0 by linarith]; ring

/-! ### 2. Auxiliary Sequence Fixed-Point Analysis and Monotonicity -/

private lemma rpow_third_pow_three {c : ℝ} (hc : 0 ≤ c) :
    (c ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = c := by rw [← Real.rpow_natCast, ← Real.rpow_mul hc]; norm_num
private lemma rpow_third_sq {c : ℝ} (hc : 0 ≤ c) :
    (c ^ ((1 : ℝ) / 3)) ^ (2 : ℕ) = c ^ ((2 : ℝ) / 3) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hc]; norm_num
private lemma sSup_nonneg_eq_of_iff {f : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hiff : ∀ z, 0 ≤ z → (0 ≤ f z ↔ z ≤ r)) : sSup {x : ℝ | 0 ≤ x ∧ 0 ≤ f x} = r := by
  have hset : {x : ℝ | 0 ≤ x ∧ 0 ≤ f x} = Icc 0 r := Set.ext fun z ↦
    ⟨fun ⟨hz, hf⟩ ↦ ⟨hz, (hiff z hz).mp hf⟩, fun ⟨hz, hzr⟩ ↦ ⟨hz, (hiff z hz).mpr hzr⟩⟩
  rw [hset, csSup_Icc hr]
private lemma eulerPoly_factor_of_root {d lam α ℓ : ℝ} (hℓ : ℓ ≠ 0)
    (hroot : eulerPoly d lam ℓ α = 0) (z : ℝ) :
    eulerPoly d lam z α = (ℓ - z) * (z ^ 2 + ℓ * z + 2 * d * lam / ℓ) := by
  dsimp [eulerPoly] at hroot ⊢; field_simp [hℓ]; linear_combination z * hroot

/-- Unique positive root `ℓ_α` of `P(x, α) = 2 d λ - x³ + x α = 0`. -/
noncomputable def eulerFixedPt (d lam α : ℝ) : ℝ :=
  sSup {x : ℝ | 0 ≤ x ∧ 0 ≤ eulerPoly d lam x α}

private lemma eulerFixedPt_eq_of_pos_root {d lam α ℓ : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hℓ : 0 < ℓ) (hroot : eulerPoly d lam ℓ α = 0) : eulerFixedPt d lam α = ℓ := by
  have hdiv : 0 < 2 * d * lam / ℓ := div_pos (by nlinarith) hℓ
  refine sSup_nonneg_eq_of_iff hℓ.le fun z hz ↦ ?_
  rw [eulerPoly_factor_of_root hℓ.ne' hroot z]
  have hq : 0 < z ^ 2 + ℓ * z + 2 * d * lam / ℓ := by positivity
  exact ⟨fun hP ↦ by linarith [nonneg_of_mul_nonneg_left hP hq],
    fun _ ↦ mul_nonneg (by linarith) hq.le⟩
private lemma eulerFixedPt_spec {d lam α : ℝ} (hd : 0 < d) (hlam : 0 < lam) (hα : 0 ≤ α) :
    0 < eulerFixedPt d lam α ∧ eulerPoly d lam (eulerFixedPt d lam α) α = 0 := by
  set B : ℝ := α + 2 * d * lam + 1
  have hB1 : 1 < B := by linarith [mul_pos hd hlam]
  have hcont : ContinuousOn (fun x ↦ eulerPoly d lam x α) (Icc 0 B) := by
    unfold eulerPoly; fun_prop
  have hf0 : 0 < eulerPoly d lam 0 α := by dsimp [eulerPoly]; norm_num; positivity
  have hfB : eulerPoly d lam B α < 0 := by
    dsimp [eulerPoly]
    have hmul := mul_le_mul hB1.le (show 2 * d * lam + 1 ≤ B ^ 2 - α by nlinarith)
      (by positivity) (by linarith)
    linarith [show B * (B ^ 2 - α) = B ^ 3 - B * α by ring]
  obtain ⟨ℓ, hℓIcc, hℓ0⟩ := intermediate_value_Icc' (by linarith) hcont ⟨hfB.le, hf0.le⟩
  have hℓ : 0 < ℓ := lt_of_le_of_ne hℓIcc.1 (by rintro rfl; linarith)
  rw [eulerFixedPt_eq_of_pos_root hd hlam hℓ hℓ0]; exact ⟨hℓ, hℓ0⟩

lemma eulerFixedPt_pos {d lam α : ℝ} (hd : 0 < d) (hlam : 0 < lam) (hα : 0 ≤ α) :
    0 < eulerFixedPt d lam α := (eulerFixedPt_spec hd hlam hα).1
lemma eulerPoly_eulerFixedPt {d lam α : ℝ} (hd : 0 < d) (hlam : 0 < lam) (hα : 0 ≤ α) :
    eulerPoly d lam (eulerFixedPt d lam α) α = 0 := (eulerFixedPt_spec hd hlam hα).2
lemma eulerFixedPt_unique {d lam α x : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hx : 0 < x) (hroot : eulerPoly d lam x α = 0) : x = eulerFixedPt d lam α :=
  (eulerFixedPt_eq_of_pos_root hd hlam hx hroot).symm

lemma eulerPoly_nonneg_iff_le_eulerFixedPt {d lam α x : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hα : 0 ≤ α) (hx : 0 ≤ x) : 0 ≤ eulerPoly d lam x α ↔ x ≤ eulerFixedPt d lam α := by
  have hℓ := eulerFixedPt_pos hd hlam hα
  rw [eulerPoly_factor_of_root hℓ.ne' (eulerPoly_eulerFixedPt hd hlam hα) x]
  have hq : 0 < x ^ 2 + eulerFixedPt d lam α * x + 2 * d * lam / eulerFixedPt d lam α :=
    add_pos_of_nonneg_of_pos (add_nonneg (sq_nonneg x) (mul_nonneg hℓ.le hx))
      (div_pos (by nlinarith) hℓ)
  exact ⟨fun h ↦ by linarith [nonneg_of_mul_nonneg_left h hq],
    fun _ ↦ mul_nonneg (by linarith) hq.le⟩

lemma eulerFixedPt_mono {d lam α₁ α₂ : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hα₁ : 0 ≤ α₁) (h₁₂ : α₁ ≤ α₂) : eulerFixedPt d lam α₁ ≤ eulerFixedPt d lam α₂ := by
  rw [← eulerPoly_nonneg_iff_le_eulerFixedPt hd hlam (hα₁.trans h₁₂)
    (eulerFixedPt_pos hd hlam hα₁).le]
  have h0 := eulerPoly_eulerFixedPt hd hlam hα₁; have hpos := eulerFixedPt_pos hd hlam hα₁
  dsimp [eulerPoly] at h0 ⊢; nlinarith

lemma eulerFixedPt_zero {d lam : ℝ} (hd : 0 < d) (hlam : 0 < lam) :
    eulerFixedPt d lam 0 = (2 * d * lam) ^ ((1 : ℝ) / 3) := by
  have hc : 0 < 2 * d * lam := by nlinarith
  symm; refine eulerFixedPt_unique hd hlam (Real.rpow_pos_of_pos hc _) ?_
  dsimp [eulerPoly]; rw [rpow_third_pow_three hc.le]; ring

/-- Auxiliary scalar recurrence `x_0 = 0`, `x_{t+1} = x_t + (η / 2) P(x_t, α_t)`. -/
noncomputable def eulerAuxSeq (η d lam : ℝ) (α : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => eulerAuxSeq η d lam α t + (η / 2) * eulerPoly d lam (eulerAuxSeq η d lam α t) (α t)

@[simp] lemma eulerAuxSeq_zero (η d lam : ℝ) (α : ℕ → ℝ) : eulerAuxSeq η d lam α 0 = 0 := rfl
@[simp] lemma eulerAuxSeq_succ (η d lam : ℝ) (α : ℕ → ℝ) (t : ℕ) : eulerAuxSeq η d lam α (t + 1) =
    eulerAuxSeq η d lam α t + (η / 2) * eulerPoly d lam (eulerAuxSeq η d lam α t) (α t) := rfl

private lemma eulerFASeq_fst_eq_eulerAuxSeq {η d lam : ℝ} (hd : 0 < d) (t : ℕ) :
    (eulerFASeq η d lam 0 0 t).1 = eulerAuxSeq η d lam (eulerSumSq η d lam) t := by
  induction t with | zero => simp [eulerFASeq_zero] | succ t ih => rw [euler_xt_step hd t, ih]; rfl
private lemma euler_step_mono {η d lam x y α β ℓ : ℝ} (hη : 0 < η)
    (hη_le : η ≤ 2 / (3 * ℓ ^ 2)) (hx0 : 0 ≤ x) (hxy : x ≤ y) (hyℓ : y ≤ ℓ)
    (hα0 : 0 ≤ α) (hαβ : α ≤ β) :
    x + (η / 2) * eulerPoly d lam x α ≤ y + (η / 2) * eulerPoly d lam y β := by
  have h3η : (η / 2) * (3 * ℓ ^ 2) ≤ 1 := by
    rcases eq_or_lt_of_le (hx0.trans (hxy.trans hyℓ)) with rfl | hℓ_pos
    · simp
    · linarith [(le_div_iff₀ (show 0 < 3 * ℓ ^ 2 by positivity)).mp hη_le]
  have hfac : (y + (η / 2) * eulerPoly d lam y β) - (x + (η / 2) * eulerPoly d lam x α) =
      (η / 2) * y * (β - α) +
        (y - x) * (1 + (η / 2) * α - (η / 2) * (y ^ 2 + y * x + x ^ 2)) := by
    dsimp [eulerPoly]; ring
  have hy0 : 0 ≤ y := hx0.trans hxy
  have hsq : y ^ 2 + y * x + x ^ 2 ≤ 3 * ℓ ^ 2 := by nlinarith
  linarith [show 0 ≤ (η / 2) * y * (β - α) by positivity,
    mul_nonneg (show 0 ≤ y - x by linarith)
      (show 0 ≤ 1 + (η / 2) * α - (η / 2) * (y ^ 2 + y * x + x ^ 2) by nlinarith)]

/-- Monotonicity, boundedness, and convergence to `ℓ_{α_∞}` of `eulerAuxSeq` under
`0 < η ≤ 2 / (3 ℓ_{α_∞}²)`. -/
theorem euler_aux_seq_monotone_conv {d lam η α_inf : ℝ} {α : ℕ → ℝ}
    (hd : 0 < d) (hlam : 0 < lam) (hα0 : 0 ≤ α 0) (hα_mono : Monotone α)
    (hα_lim : Tendsto α atTop (𝓝 α_inf)) (hη_pos : 0 < η)
    (hη_le : η ≤ 2 / (3 * eulerFixedPt d lam α_inf ^ 2)) :
    (∀ t, 0 ≤ eulerAuxSeq η d lam α t ∧
        eulerAuxSeq η d lam α t ≤ eulerAuxSeq η d lam α (t + 1) ∧
        eulerAuxSeq η d lam α (t + 1) ≤ eulerFixedPt d lam α_inf) ∧
      Tendsto (eulerAuxSeq η d lam α) atTop (𝓝 (eulerFixedPt d lam α_inf)) := by
  have hα_nn : ∀ t, 0 ≤ α t := fun t ↦ hα0.trans (hα_mono (Nat.zero_le t))
  have hα_le : ∀ t, α t ≤ α_inf := fun t ↦
    ge_of_tendsto hα_lim (eventually_atTop.mpr ⟨t, fun n hn ↦ hα_mono hn⟩)
  let ℓ := eulerFixedPt d lam α_inf
  have hℓ_pos : 0 < ℓ := eulerFixedPt_pos hd hlam ((hα_nn 0).trans (hα_le 0))
  have hℓ_fix : ℓ + (η / 2) * eulerPoly d lam ℓ α_inf = ℓ := by
    rw [eulerPoly_eulerFixedPt hd hlam ((hα_nn 0).trans (hα_le 0)), mul_zero, add_zero]
  have hstep : ∀ t, 0 ≤ eulerAuxSeq η d lam α t ∧ eulerAuxSeq η d lam α t ≤
      eulerAuxSeq η d lam α (t + 1) ∧ eulerAuxSeq η d lam α (t + 1) ≤ ℓ := fun t ↦ by
    induction t with
    | zero =>
      refine ⟨by simp, ?_, ?_⟩
      · simp only [eulerAuxSeq_zero, eulerAuxSeq_succ]; dsimp [eulerPoly]; norm_num; positivity
      · rw [eulerAuxSeq_succ, eulerAuxSeq_zero, ← hℓ_fix]
        exact euler_step_mono hη_pos hη_le le_rfl hℓ_pos.le le_rfl (hα_nn 0) (hα_le 0)
    | succ t ih =>
      exact ⟨ih.1.trans ih.2.1,
        euler_step_mono hη_pos hη_le ih.1 ih.2.1 ih.2.2 (hα_nn t) (hα_mono (Nat.le_succ t)),
        hℓ_fix ▸ euler_step_mono hη_pos hη_le (ih.1.trans ih.2.1) ih.2.2 le_rfl
          (hα_nn (t + 1)) (hα_le (t + 1))⟩
  refine ⟨hstep, ?_⟩
  let x := eulerAuxSeq η d lam α
  have hx_bdd : BddAbove (range x) := ⟨ℓ, by
    rintro _ ⟨t, rfl⟩; cases t with | zero => exact hℓ_pos.le | succ t => exact (hstep t).2.2⟩
  have hconv := tendsto_atTop_ciSup (monotone_nat_of_le_succ fun t ↦ (hstep t).2.1) hx_bdd
  have hx1_pos : 0 < x 1 := by
    change 0 < eulerAuxSeq η d lam α (0 + 1)
    simp only [zero_add, eulerAuxSeq_succ, eulerAuxSeq_zero]
    dsimp [eulerPoly]; norm_num; positivity
  have hrhs : Tendsto (fun t ↦ x t + (η / 2) * eulerPoly d lam (x t) (α t)) atTop
      (𝓝 ((⨆ t, x t) + (η / 2) * eulerPoly d lam (⨆ t, x t) α_inf)) :=
    hconv.add (tendsto_const_nhds.mul
      ((tendsto_const_nhds.sub (hconv.pow 3)).add (hconv.mul hα_lim)))
  have heq := tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr hconv) hrhs
  have hP0 : eulerPoly d lam (⨆ t, x t) α_inf = 0 := by
    change ⨆ t, x t = (⨆ t, x t) + (η / 2) * eulerPoly d lam (⨆ t, x t) α_inf at heq
    nlinarith
  rwa [← eulerFixedPt_unique hd hlam (lt_of_lt_of_le hx1_pos (le_ciSup hx_bdd 1)) hP0]

/-! ### 3. Compact Convex Trapping Region `ℛ` and Trajectory Confinement -/

/-- Unique positive root `S*` of `P(x, x) = 2 d λ - x³ + x² = 0`. -/
noncomputable def eulerDiagRoot (d lam : ℝ) : ℝ :=
  sSup {x : ℝ | 0 ≤ x ∧ 0 ≤ eulerPoly d lam x x}

private lemma eulerPoly_diag_factor {d lam s : ℝ} (hroot : eulerPoly d lam s s = 0) (z : ℝ) :
    eulerPoly d lam z z = (s - z) * (s * (s - 1) + z * (s - 1) + z ^ 2) := by
  dsimp [eulerPoly] at hroot ⊢; linear_combination hroot
private lemma eulerDiagRoot_eq_of_root {d lam s : ℝ} (hs : 1 < s)
    (hroot : eulerPoly d lam s s = 0) : eulerDiagRoot d lam = s := by
  refine sSup_nonneg_eq_of_iff (by linarith) fun z hz ↦ ?_
  rw [eulerPoly_diag_factor hroot z]
  have hs1 : 0 < s - 1 := by linarith
  have hq : 0 < s * (s - 1) + z * (s - 1) + z ^ 2 := add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (by positivity) (by positivity)) (sq_nonneg z)
  exact ⟨fun hP ↦ by linarith [nonneg_of_mul_nonneg_left hP hq],
    fun _ ↦ mul_nonneg (by linarith) hq.le⟩
private lemma eulerDiagRoot_spec {d lam : ℝ} (hd : 0 < d) (hlam : 0 < lam) :
    1 < eulerDiagRoot d lam ∧ eulerPoly d lam (eulerDiagRoot d lam) (eulerDiagRoot d lam) = 0 := by
  set B : ℝ := 2 * d * lam + 2
  have hB2 : 2 < B := by linarith [mul_pos hd hlam]
  have hcont : ContinuousOn (fun x ↦ eulerPoly d lam x x) (Icc 1 B) := by
    unfold eulerPoly; fun_prop
  have hf1 : 0 < eulerPoly d lam 1 1 := by dsimp [eulerPoly]; nlinarith
  have hfB : eulerPoly d lam B B < 0 := by
    dsimp [eulerPoly]
    have h1 : 4 * (2 * d * lam + 1) ≤ B ^ 2 * (B - 1) :=
      mul_le_mul (by nlinarith) (by linarith) (by positivity) (by positivity)
    linarith [show B ^ 2 * (B - 1) = B ^ 3 - B * B by ring, mul_pos hd hlam]
  obtain ⟨s, hsIcc, hs0⟩ := intermediate_value_Icc' (by linarith) hcont ⟨hfB.le, hf1.le⟩
  have hs : 1 < s := lt_of_le_of_ne hsIcc.1 (by rintro rfl; linarith)
  rw [eulerDiagRoot_eq_of_root hs hs0]; exact ⟨hs, hs0⟩

lemma one_lt_eulerDiagRoot {d lam : ℝ} (hd : 0 < d) (hlam : 0 < lam) :
    1 < eulerDiagRoot d lam := (eulerDiagRoot_spec hd hlam).1
lemma eulerPoly_eulerDiagRoot {d lam : ℝ} (hd : 0 < d) (hlam : 0 < lam) :
    eulerPoly d lam (eulerDiagRoot d lam) (eulerDiagRoot d lam) = 0 :=
  (eulerDiagRoot_spec hd hlam).2
lemma eulerDiagRoot_unique {d lam x : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hroot : eulerPoly d lam x x = 0) : x = eulerDiagRoot d lam := by
  dsimp [eulerPoly] at hroot
  exact (eulerDiagRoot_eq_of_root (by nlinarith [sq_nonneg x])
    (by dsimp [eulerPoly]; linarith)).symm

lemma eulerPoly_diag_nonneg_iff_le {d lam x : ℝ} (hd : 0 < d) (hlam : 0 < lam) (hx : 0 ≤ x) :
    0 ≤ eulerPoly d lam x x ↔ x ≤ eulerDiagRoot d lam := by
  have hs : 0 < eulerDiagRoot d lam - 1 := sub_pos.mpr (one_lt_eulerDiagRoot hd hlam)
  rw [eulerPoly_diag_factor (eulerPoly_eulerDiagRoot hd hlam) x]
  have hq : 0 < eulerDiagRoot d lam * (eulerDiagRoot d lam - 1) +
      x * (eulerDiagRoot d lam - 1) + x ^ 2 :=
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos (by linarith) hs)
      (mul_nonneg hx hs.le)) (sq_nonneg x)
  exact ⟨fun h ↦ by linarith [nonneg_of_mul_nonneg_left h hq],
    fun _ ↦ mul_nonneg (by linarith) hq.le⟩

lemma cbrt_lt_eulerDiagRoot {d lam : ℝ} (hd : 0 < d) (hlam : 0 < lam) :
    (2 * d * lam) ^ ((1 : ℝ) / 3) < eulerDiagRoot d lam := by
  have hs : 1 < eulerDiagRoot d lam := one_lt_eulerDiagRoot hd hlam
  have hroot := eulerPoly_eulerDiagRoot hd hlam; dsimp [eulerPoly] at hroot
  have hc : 0 < 2 * d * lam := by nlinarith
  by_contra! hle
  have hpow := pow_le_pow_left₀ (by linarith) hle 3
  rw [rpow_third_pow_three hc.le] at hpow; nlinarith

private lemma eulerFixedPt_eulerDiagRoot {d lam : ℝ} (hd : 0 < d) (hlam : 0 < lam) :
    eulerFixedPt d lam (eulerDiagRoot d lam) = eulerDiagRoot d lam :=
  (eulerFixedPt_unique hd hlam (lt_trans zero_lt_one (one_lt_eulerDiagRoot hd hlam))
    (eulerPoly_eulerDiagRoot hd hlam)).symm

/-- Trapping region `ℛ = {(x, S) ∈ ℝ²_{≥ 0} | S ≤ x ∧ P(x, S) ≥ 0}`. -/
def eulerRegion (d lam : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ 0 ≤ eulerPoly d lam p.1 p.2}

lemma zero_mem_eulerRegion {d lam : ℝ} (hd : 0 < d) (hlam : 0 < lam) :
    ((0 : ℝ), (0 : ℝ)) ∈ eulerRegion d lam :=
  ⟨le_rfl, le_rfl, le_rfl, by dsimp [eulerPoly]; nlinarith⟩

private lemma mem_eulerRegion_le_diagRoot {d lam : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    {p : ℝ × ℝ} (hp : p ∈ eulerRegion d lam) :
    p.1 ≤ eulerDiagRoot d lam ∧ p.2 ≤ eulerDiagRoot d lam := by
  rcases hp with ⟨hx0, _, hSx, hP⟩
  have hx_le := (eulerPoly_diag_nonneg_iff_le hd hlam hx0).mp
    (by dsimp [eulerPoly] at hP ⊢; nlinarith)
  exact ⟨hx_le, hSx.trans hx_le⟩

/-- Compactness of the trapping region `ℛ`. -/
theorem isCompact_eulerRegion {d lam : ℝ} (hd : 0 < d) (hlam : 0 < lam) :
    IsCompact (eulerRegion d lam) := by
  let s := eulerDiagRoot d lam
  refine (isCompact_Icc (a := (0 : ℝ)) (b := s) |>.prod isCompact_Icc).of_isClosed_subset ?_
    fun p hp ↦ ⟨⟨hp.1, (mem_eulerRegion_le_diagRoot hd hlam hp).1⟩,
      ⟨hp.2.1, (mem_eulerRegion_le_diagRoot hd hlam hp).2⟩⟩
  have hcP : Continuous (fun p : ℝ × ℝ ↦ eulerPoly d lam p.1 p.2) := by unfold eulerPoly; fun_prop
  exact (isClosed_le (continuous_const (y := (0 : ℝ))) continuous_fst).inter
    ((isClosed_le (continuous_const (y := (0 : ℝ))) continuous_snd).inter
      ((isClosed_le continuous_snd continuous_fst).inter
        (isClosed_le (continuous_const (y := (0 : ℝ))) hcP)))

/-- Convexity of the trapping region `ℛ`. -/
theorem convex_eulerRegion {d lam : ℝ} (hd : 0 < d) (hlam : 0 < lam) :
    Convex ℝ (eulerRegion d lam) := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  let c := 2 * d * lam; let r := c ^ ((1 : ℝ) / 3)
  have hc : 0 < c := by dsimp [c]; nlinarith
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hc _
  have hr3 : r ^ 3 = c := rpow_third_pow_three hc.le
  let u := a * p₁.1 + b * p₂.1; let v := a * p₁.2 + b * p₂.2
  have hu0 : 0 ≤ u := add_nonneg (mul_nonneg ha hp₁.1) (mul_nonneg hb hp₂.1)
  refine ⟨hu0, add_nonneg (mul_nonneg ha hp₁.2.1) (mul_nonneg hb hp₂.2.1),
    by dsimp [u, v]; nlinarith [hp₁.2.2.1, hp₂.2.2.1], ?_⟩
  change 0 ≤ eulerPoly d lam u v
  rcases eq_or_lt_of_le hu0 with hu_eq | hu_pos
  · rw [← hu_eq]; dsimp [eulerPoly]; nlinarith
  · let u₁ := max r p₁.1; let u₂ := max r p₂.1; let w := a * u₁ + b * u₂
    have hu₁_ge : r ≤ u₁ := le_max_left _ _; have hu₂_ge : r ≤ u₂ := le_max_left _ _
    have hu₁_pos : 0 < u₁ := lt_of_lt_of_le hr_pos hu₁_ge
    have hu₂_pos : 0 < u₂ := lt_of_lt_of_le hr_pos hu₂_ge
    have hw_pos : 0 < w := lt_of_lt_of_le hr_pos (by dsimp [w]; nlinarith)
    have hcurve : ∀ {p : ℝ × ℝ}, p ∈ eulerRegion d lam →
        (max r p.1) ^ 2 - c / max r p.1 ≤ p.2 := fun {p} hp ↦ by
      rcases le_total p.1 r with hpr | hpr
      · rw [max_eq_left hpr]
        linarith [hp.2.1, show r ^ 2 - c / r = 0 by field_simp [hr_pos.ne']; linarith]
      · rw [max_eq_right hpr]
        have hp_pos : 0 < p.1 := lt_of_lt_of_le hr_pos hpr
        have hP := hp.2.2.2; dsimp [eulerPoly] at hP
        have hmul : p.1 * (p.1 ^ 2 - c / p.1) = p.1 ^ 3 - c := by field_simp [hp_pos.ne']
        exact le_of_mul_le_mul_left (by dsimp [c] at hmul; linarith) hp_pos
    have hw_ge : r ≤ w := by dsimp [w]; nlinarith
    have hprod_ge : c ≤ u₁ * u₂ * w := by
      rw [← hr3, show r ^ 3 = r * r * r by ring]
      exact mul_le_mul (mul_le_mul hu₁_ge hu₂_ge hr_pos.le hu₁_pos.le) hw_ge hr_pos.le
        (mul_nonneg hu₁_pos.le hu₂_pos.le)
    have hid : u₁ * u₂ * w * (a * (u₁ ^ 2 - c / u₁) + b * (u₂ ^ 2 - c / u₂) - (w ^ 2 - c / w)) =
        a * b * (u₁ - u₂) ^ 2 * (u₁ * u₂ * w - c) := by
      field_simp [hu₁_pos.ne', hu₂_pos.ne', hw_pos.ne']
      dsimp [w]; rw [show b = 1 - a by linarith]; ring
    have hnn := mul_nonneg (mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u₁ - u₂)))
      (sub_nonneg.mpr hprod_ge)
    have hdiff := nonneg_of_mul_nonneg_right (hid ▸ hnn) (show 0 < u₁ * u₂ * w by positivity)
    have hu_le_w : u ≤ w := add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
    have hu_le_v : u ^ 2 - c / u ≤ v := by
      have ha1 := mul_le_mul_of_nonneg_left (hcurve hp₁) ha
      have hb2 := mul_le_mul_of_nonneg_left (hcurve hp₂) hb
      dsimp [u₁, u₂] at hdiff; dsimp [v]
      linarith [pow_le_pow_left₀ hu0 hu_le_w 2, div_le_div_of_nonneg_left hc.le hu_pos hu_le_w]
    have hmul := mul_le_mul_of_nonneg_left hu_le_v hu_pos.le
    have hcancel : u * (u ^ 2 - c / u) = u ^ 3 - c := by field_simp [hu_pos.ne']
    dsimp [eulerPoly]; dsimp [c] at hcancel; linarith

/-- Maximum value `max_{(x, S) ∈ ℛ} P(x, S)` on `ℛ`. -/
noncomputable def eulerMaxPoly (d lam : ℝ) : ℝ :=
  sSup ((fun p : ℝ × ℝ ↦ eulerPoly d lam p.1 p.2) '' eulerRegion d lam)

private lemma isCompact_image_eulerPoly {d lam : ℝ} (hd : 0 < d) (hlam : 0 < lam) :
    IsCompact ((fun p : ℝ × ℝ ↦ eulerPoly d lam p.1 p.2) '' eulerRegion d lam) :=
  (isCompact_eulerRegion hd hlam).image (by unfold eulerPoly; fun_prop)

lemma exists_mem_eulerRegion_eq_eulerMaxPoly {d lam : ℝ} (hd : 0 < d) (hlam : 0 < lam) :
    ∃ p ∈ eulerRegion d lam, eulerPoly d lam p.1 p.2 = eulerMaxPoly d lam :=
  (isCompact_image_eulerPoly hd hlam).sSup_mem
    ⟨eulerPoly d lam 0 0, ⟨(0, 0), zero_mem_eulerRegion hd hlam, rfl⟩⟩

private lemma le_eulerMaxPoly {d lam : ℝ} (hd : 0 < d) (hlam : 0 < lam) {p : ℝ × ℝ}
    (hp : p ∈ eulerRegion d lam) : eulerPoly d lam p.1 p.2 ≤ eulerMaxPoly d lam :=
  le_csSup (isCompact_image_eulerPoly hd hlam).bddAbove ⟨p, hp, rfl⟩

lemma two_mul_le_eulerMaxPoly {d lam : ℝ} (hd : 0 < d) (hlam : 0 < lam) :
    2 * d * lam ≤ eulerMaxPoly d lam := by
  have h := le_eulerMaxPoly hd hlam (zero_mem_eulerRegion hd hlam)
  dsimp [eulerPoly] at h; linarith

/-- Confinement of the zero-initialized forward Euler FA trajectory `(x_t, S_t)` inside `ℛ`. -/
theorem euler_seq_mem_region {d lam η : ℝ} (hd : 0 < d) (hlam : 0 < lam) (hη_pos : 0 < η)
    (hη_lt : η < min (2 / (3 * (eulerDiagRoot d lam + 1) ^ 2)) (2 / eulerMaxPoly d lam))
    (t : ℕ) :
    ((eulerFASeq η d lam 0 0 t).1, eulerSumSq η d lam t) ∈ eulerRegion d lam := by
  have hη1 : η < 2 / (3 * (eulerDiagRoot d lam + 1) ^ 2) := lt_of_lt_of_le hη_lt (min_le_left _ _)
  have hη2 : η < 2 / eulerMaxPoly d lam := lt_of_lt_of_le hη_lt (min_le_right _ _)
  have hM_pos : 0 < eulerMaxPoly d lam :=
    lt_of_lt_of_le (by nlinarith) (two_mul_le_eulerMaxPoly hd hlam)
  have hηM : (η / 2) * eulerMaxPoly d lam < 1 := by linarith [(lt_div_iff₀ hM_pos).mp hη2]
  have hs_pos : 0 < eulerDiagRoot d lam + 1 := by linarith [one_lt_eulerDiagRoot hd hlam]
  have h3η : 3 * (η / 2) * (eulerDiagRoot d lam + 1) ^ 2 < 1 := by
    linarith [(lt_div_iff₀ (show 0 < 3 * (eulerDiagRoot d lam + 1) ^ 2 by positivity)).mp hη1]
  induction t with
  | zero => rw [eulerFASeq_zero, eulerSumSq_zero]; exact zero_mem_eulerRegion hd hlam
  | succ t ih =>
    let xt := (eulerFASeq η d lam 0 0 t).1; let St := eulerSumSq η d lam t
    let Pt := eulerPoly d lam xt St; let Δ := (η / 2) * Pt
    have hxt_s : xt ≤ eulerDiagRoot d lam := (mem_eulerRegion_le_diagRoot hd hlam ih).1
    have hPt_M : Pt ≤ eulerMaxPoly d lam := le_eulerMaxPoly hd hlam ih
    simp only [eulerRegion, mem_ofPred] at ih ⊢; rcases ih with ⟨hxt0, hSt0, hSt_le, hPt0⟩
    have hΔ0 : 0 ≤ Δ := mul_nonneg (by linarith) hPt0
    have hΔ1 : Δ ≤ 1 := (mul_le_mul_of_nonneg_left hPt_M (by linarith)).trans hηM.le
    have hS_next : eulerSumSq η d lam (t + 1) = St + Δ ^ 2 := by
      rw [euler_St_step hd t]; dsimp [Δ, Pt, xt, St]; ring
    rw [euler_xt_step hd t, hS_next]
    refine ⟨by change 0 ≤ xt + Δ; linarith, by nlinarith,
      by change St + Δ ^ 2 ≤ xt + Δ; dsimp [xt, St]; nlinarith, ?_⟩
    change 0 ≤ eulerPoly d lam (xt + Δ) (St + Δ ^ 2)
    rw [show eulerPoly d lam (xt + Δ) (St + Δ ^ 2) =
        Pt * (1 + (η / 2) * (St - 3 * xt ^ 2 - 2 * xt * Δ)) by dsimp [Δ, Pt, eulerPoly]; ring]
    have h1 : 3 * xt ^ 2 + 2 * xt * Δ ≤ 3 * (xt + Δ) ^ 2 := by nlinarith
    have h2 : (xt + Δ) ^ 2 ≤ (eulerDiagRoot d lam + 1) ^ 2 := by nlinarith
    exact mul_nonneg hPt0 (by nlinarith)

/-! ### 4. Fixed-Point Sequence Estimates and Linear Convergence -/

/-- Limit `S_∞ = sup_t S_t` of the nondecreasing sum-of-squares sequence `S_t`. -/
noncomputable def eulerSumSqLimit (η d lam : ℝ) : ℝ := sSup (range (eulerSumSq η d lam))

private abbrev eulerStepCond (d lam η : ℝ) : Prop := 0 < d ∧ 0 < lam ∧ 0 < η ∧
  η < min (2 / (3 * (eulerDiagRoot d lam + 1) ^ 2)) (2 / eulerMaxPoly d lam)
private lemma bddAbove_eulerSumSq {d lam η : ℝ} (hv : eulerStepCond d lam η) :
    BddAbove (range (eulerSumSq η d lam)) := ⟨eulerDiagRoot d lam, by
  rintro _ ⟨t, rfl⟩
  exact (mem_eulerRegion_le_diagRoot hv.1 hv.2.1
    (euler_seq_mem_region hv.1 hv.2.1 hv.2.2.1 hv.2.2.2 t)).2⟩
private lemma eulerSumSq_le_limit {d lam η : ℝ} (hv : eulerStepCond d lam η) (t : ℕ) :
    eulerSumSq η d lam t ≤ eulerSumSqLimit η d lam :=
  le_csSup (bddAbove_eulerSumSq hv) ⟨t, rfl⟩
private lemma tendsto_eulerSumSq {d lam η : ℝ} (hv : eulerStepCond d lam η) :
    Tendsto (eulerSumSq η d lam) atTop (𝓝 (eulerSumSqLimit η d lam)) :=
  tendsto_atTop_ciSup (eulerSumSq_monotone η d lam) (bddAbove_eulerSumSq hv)

/-- Upper bound `ℓ_{S_∞} ≤ S*` on the limiting fixed point. -/
theorem eulerFixedPt_limit_le_diagRoot {d lam η : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hη_pos : 0 < η)
    (hη_lt : η < min (2 / (3 * (eulerDiagRoot d lam + 1) ^ 2)) (2 / eulerMaxPoly d lam)) :
    eulerFixedPt d lam (eulerSumSqLimit η d lam) ≤ eulerDiagRoot d lam := by
  have hv : eulerStepCond d lam η := ⟨hd, hlam, hη_pos, hη_lt⟩
  have hS_le : eulerSumSqLimit η d lam ≤ eulerDiagRoot d lam := csSup_le ⟨0, ⟨0, rfl⟩⟩ fun _ ⟨t, ht⟩
    ↦ ht ▸ (mem_eulerRegion_le_diagRoot hd hlam (euler_seq_mem_region hd hlam hη_pos hη_lt t)).2
  exact (eulerFixedPt_mono hd hlam
    ((eulerSumSq_nonneg η d lam 0).trans (eulerSumSq_le_limit hv 0)) hS_le).trans_eq
    (eulerFixedPt_eulerDiagRoot hd hlam)

/-- Rate constant `M = ((S*)² + S* ℓ_{S_∞} + (2 d λ)^{2/3}) / 2`. -/
noncomputable def eulerRateConst (η d lam : ℝ) : ℝ :=
  (eulerDiagRoot d lam ^ 2 +
      eulerDiagRoot d lam * eulerFixedPt d lam (eulerSumSqLimit η d lam) +
      (2 * d * lam) ^ ((2 : ℝ) / 3)) / 2

private lemma eulerRateConst_pos {d lam η : ℝ} (hv : eulerStepCond d lam η) :
    0 < eulerRateConst η d lam := by
  dsimp [eulerRateConst]
  have hs : 0 < eulerDiagRoot d lam := lt_trans zero_lt_one (one_lt_eulerDiagRoot hv.1 hv.2.1)
  have hℓ := eulerFixedPt_pos hv.1 hv.2.1
    ((eulerSumSq_nonneg η d lam 0).trans (eulerSumSq_le_limit hv 0))
  have hr := Real.rpow_pos_of_pos (show 0 < 2 * d * lam by linarith [mul_pos hv.1 hv.2.1])
    ((2 : ℝ) / 3)
  positivity

/-- Two-sided bound `0 < 2 d λ / ℓ_{S_∞} ≤ ℓ_{S_t}² - S_t ≤ 2 d λ / ℓ_{S_0}` on `ℓ_{S_t}² - S_t`. -/
theorem euler_lemma_ellt1 {d lam η : ℝ} (hd : 0 < d) (hlam : 0 < lam) (hη_pos : 0 < η)
    (hη_lt : η < min (2 / (3 * (eulerDiagRoot d lam + 1) ^ 2)) (2 / eulerMaxPoly d lam))
    (t : ℕ) :
    0 < 2 * d * lam / eulerFixedPt d lam (eulerSumSqLimit η d lam) ∧
      2 * d * lam / eulerFixedPt d lam (eulerSumSqLimit η d lam) ≤
        eulerFixedPt d lam (eulerSumSq η d lam t) ^ 2 - eulerSumSq η d lam t ∧
      eulerFixedPt d lam (eulerSumSq η d lam t) ^ 2 - eulerSumSq η d lam t ≤
        2 * d * lam / eulerFixedPt d lam (eulerSumSq η d lam 0) := by
  have hv : eulerStepCond d lam η := ⟨hd, hlam, hη_pos, hη_lt⟩
  have hSt0 := eulerSumSq_nonneg η d lam t
  have hSt_pos := eulerFixedPt_pos hd hlam hSt0
  have hSinf_pos := eulerFixedPt_pos hd hlam
    ((eulerSumSq_nonneg η d lam 0).trans (eulerSumSq_le_limit hv 0))
  have hroot := eulerPoly_eulerFixedPt hd hlam hSt0; dsimp [eulerPoly] at hroot
  have hc : 0 < 2 * d * lam := by nlinarith
  rw [show eulerFixedPt d lam (eulerSumSq η d lam t) ^ 2 - eulerSumSq η d lam t =
      2 * d * lam / eulerFixedPt d lam (eulerSumSq η d lam t) by
    field_simp [hSt_pos.ne']; linarith]
  exact ⟨div_pos hc hSinf_pos,
    div_le_div_of_nonneg_left hc.le hSt_pos
      (eulerFixedPt_mono hd hlam hSt0 (eulerSumSq_le_limit hv t)),
    div_le_div_of_nonneg_left hc.le (eulerFixedPt_pos hd hlam (eulerSumSq_nonneg η d lam 0))
      (eulerFixedPt_mono hd hlam (eulerSumSq_nonneg η d lam 0)
        (eulerSumSq_monotone η d lam (Nat.zero_le t)))⟩

private lemma eulerPoly_le_two_rateConst_mul_gap {d lam η : ℝ}
    (hv : eulerStepCond d lam η) (t : ℕ) :
    eulerPoly d lam (eulerFASeq η d lam 0 0 t).1 (eulerSumSq η d lam t) ≤
      2 * eulerRateConst η d lam *
        (eulerFixedPt d lam (eulerSumSq η d lam t) - (eulerFASeq η d lam 0 0 t).1) := by
  rcases hv with ⟨hd, hlam, hη_pos, hη_lt⟩
  let xt := (eulerFASeq η d lam 0 0 t).1; let St := eulerSumSq η d lam t
  let ℓt := eulerFixedPt d lam St
  have hmem := euler_seq_mem_region hd hlam hη_pos hη_lt t
  have hxt_s : xt ≤ eulerDiagRoot d lam := (mem_eulerRegion_le_diagRoot hd hlam hmem).1
  have hℓt_pos : 0 < ℓt := eulerFixedPt_pos hd hlam hmem.2.1
  have hxt_le_ℓt := (eulerPoly_nonneg_iff_le_eulerFixedPt hd hlam hmem.2.1 hmem.1).mp hmem.2.2.2
  have hℓt_le_inf := eulerFixedPt_mono hd hlam hmem.2.1
    (eulerSumSq_le_limit ⟨hd, hlam, hη_pos, hη_lt⟩ t)
  have hc : 0 < 2 * d * lam := by nlinarith
  have hr_pos : 0 < (2 * d * lam) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hc _
  have hdiv : 2 * d * lam / ℓt ≤ (2 * d * lam) ^ ((2 : ℝ) / 3) := by
    refine (div_le_div_of_nonneg_left hc.le hr_pos
      (eulerFixedPt_zero hd hlam ▸ eulerFixedPt_mono hd hlam le_rfl hmem.2.1)).trans_eq ?_
    rw [← rpow_third_sq hc.le]; nth_rw 1 [← rpow_third_pow_three hc.le]; field_simp [hr_pos.ne']
  have hquad : xt ^ 2 + ℓt * xt + 2 * d * lam / ℓt ≤ 2 * eulerRateConst η d lam := by
    dsimp [eulerRateConst]
    have hs0 : 0 ≤ eulerDiagRoot d lam := by linarith [one_lt_eulerDiagRoot hd hlam]
    nlinarith [hmem.1, show xt ^ 2 ≤ eulerDiagRoot d lam ^ 2 by nlinarith [hmem.1]]
  rw [eulerPoly_factor_of_root hℓt_pos.ne' (eulerPoly_eulerFixedPt hd hlam hmem.2.1) xt]; nlinarith

/-- Increment bound `x_{t+1} - x_t ≤ η M (ℓ_{S_t} - x_t)`. -/
theorem euler_lemma_ellt2 {d lam η : ℝ} (hd : 0 < d) (hlam : 0 < lam) (hη_pos : 0 < η)
    (hη_lt : η < min (2 / (3 * (eulerDiagRoot d lam + 1) ^ 2)) (2 / eulerMaxPoly d lam))
    (t : ℕ) :
    (eulerFASeq η d lam 0 0 (t + 1)).1 - (eulerFASeq η d lam 0 0 t).1 ≤
      η * eulerRateConst η d lam *
        (eulerFixedPt d lam (eulerSumSq η d lam t) - (eulerFASeq η d lam 0 0 t).1) := by
  nlinarith [eulerPoly_le_two_rateConst_mul_gap ⟨hd, hlam, hη_pos, hη_lt⟩ t,
    euler_xt_step (η := η) (lam := lam) hd t]

private lemma eulerFixedPt_lip_bound {d lam S₁ S₂ B : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hS₁ : 0 ≤ S₁) (h₁₂ : S₁ ≤ S₂) (h₂B : S₂ ≤ B) :
    eulerFixedPt d lam S₂ - eulerFixedPt d lam S₁ ≤
      (eulerFixedPt d lam B /
          (2 * (2 * d * lam) ^ ((2 : ℝ) / 3) + 2 * d * lam / eulerFixedPt d lam B)) *
        (S₂ - S₁) := by
  let ℓ₁ := eulerFixedPt d lam S₁; let ℓ₂ := eulerFixedPt d lam S₂; let ℓB := eulerFixedPt d lam B
  have hS₂ : 0 ≤ S₂ := hS₁.trans h₁₂
  have hℓ₂_pos : 0 < ℓ₂ := eulerFixedPt_pos hd hlam hS₂
  have hℓ_le := eulerFixedPt_mono hd hlam hS₁ h₁₂
  have hℓ₁_B := eulerFixedPt_mono hd hlam hS₁ (h₁₂.trans h₂B)
  have hc : 0 < 2 * d * lam := by nlinarith
  have h0_ℓ₁ : (2 * d * lam) ^ ((1 : ℝ) / 3) ≤ ℓ₁ :=
    eulerFixedPt_zero hd hlam ▸ eulerFixedPt_mono hd hlam le_rfl hS₁
  have hsq_ge : 2 * (2 * d * lam) ^ ((2 : ℝ) / 3) ≤ ℓ₂ * ℓ₁ + ℓ₁ ^ 2 := by
    rw [← rpow_third_sq hc.le]; nlinarith [Real.rpow_pos_of_pos hc ((1 : ℝ) / 3)]
  have hroot₁ := eulerPoly_eulerFixedPt hd hlam hS₁
  have hroot₂ := eulerPoly_eulerFixedPt hd hlam hS₂
  dsimp [eulerPoly] at hroot₁ hroot₂
  have hdiv_ge : 2 * d * lam / ℓB ≤ ℓ₂ ^ 2 - S₂ := by
    have hgap₂ : ℓ₂ ^ 2 - S₂ = 2 * d * lam / ℓ₂ := by field_simp [hℓ₂_pos.ne']; linarith
    exact hgap₂ ▸ div_le_div_of_nonneg_left hc.le hℓ₂_pos (eulerFixedPt_mono hd hlam hS₂ h₂B)
  have hden_pos := add_pos (mul_pos zero_lt_two (Real.rpow_pos_of_pos hc ((2 : ℝ) / 3)))
    (div_pos hc (eulerFixedPt_pos hd hlam (hS₂.trans h₂B)))
  rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
  calc (ℓ₂ - ℓ₁) * (2 * (2 * d * lam) ^ ((2 : ℝ) / 3) + 2 * d * lam / ℓB)
      ≤ (ℓ₂ - ℓ₁) * (ℓ₂ ^ 2 + ℓ₂ * ℓ₁ + ℓ₁ ^ 2 - S₂) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    _ = ℓ₁ * (S₂ - S₁) := by linear_combination hroot₁ - hroot₂
    _ ≤ ℓB * (S₂ - S₁) := mul_le_mul_of_nonneg_right hℓ₁_B (by linarith)

/-- Quadratic fixed-point shift bound `ℓ_{S_{t+1}} - ℓ_{S_t} ≤ C_∞ (x_{t+1} - x_t)²`. -/
theorem euler_lemma_ellt3 {d lam η : ℝ} (hd : 0 < d) (hlam : 0 < lam) (hη_pos : 0 < η)
    (hη_lt : η < min (2 / (3 * (eulerDiagRoot d lam + 1) ^ 2)) (2 / eulerMaxPoly d lam)) :
    ∃ C_inf > 0, ∀ t : ℕ,
      eulerFixedPt d lam (eulerSumSq η d lam (t + 1)) -
          eulerFixedPt d lam (eulerSumSq η d lam t) ≤
        C_inf * ((eulerFASeq η d lam 0 0 (t + 1)).1 - (eulerFASeq η d lam 0 0 t).1) ^ 2 := by
  have hv : eulerStepCond d lam η := ⟨hd, hlam, hη_pos, hη_lt⟩
  let ℓinf := eulerFixedPt d lam (eulerSumSqLimit η d lam)
  have hℓinf_pos := eulerFixedPt_pos hd hlam
    ((eulerSumSq_nonneg η d lam 0).trans (eulerSumSq_le_limit hv 0))
  have hc : 0 < 2 * d * lam := by nlinarith
  have hden_pos := add_pos (mul_pos zero_lt_two (Real.rpow_pos_of_pos hc ((2 : ℝ) / 3)))
    (div_pos hc hℓinf_pos)
  refine ⟨ℓinf / (2 * (2 * d * lam) ^ ((2 : ℝ) / 3) + 2 * d * lam / ℓinf),
    div_pos hℓinf_pos hden_pos, fun t ↦ ?_⟩
  have hlip := eulerFixedPt_lip_bound hd hlam (eulerSumSq_nonneg η d lam t)
    (eulerSumSq_monotone η d lam (Nat.le_succ t)) (eulerSumSq_le_limit hv (t + 1))
  nth_rw 2 [eulerSumSq_succ] at hlip; rwa [add_sub_cancel_left] at hlip

private lemma geom_bound_of_quad_rec {δ : ℕ → ℝ} {s ε K : ℝ} (hs : 0 < s) (hε0 : 0 < ε)
    (hε1 : ε < 1) (hK : 0 < K) (hbds : ∀ t, 0 ≤ δ t ∧ δ t ≤ s) (hlim : Tendsto δ atTop (𝓝 0))
    (hstep : ∀ t, δ (t + 1) ≤ (1 - 2 * ε) * δ t + K * δ t ^ 2) :
    ∃ D > 0, ∀ t, δ t ≤ D * (1 - ε) ^ t := by
  let q := 1 - ε
  have hq0 : 0 < q := by dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds (div_pos hε0 hK)))
  have htail : ∀ k, δ (N + k) ≤ s * q ^ k := fun k ↦ by
    induction k with
    | zero => simpa using (hbds N).2
    | succ k ih =>
      have hKδ : K * δ (N + k) ≤ ε := by
        linarith [(lt_div_iff₀ hK).mp (hN (N + k) (Nat.le_add_right N k))]
      have hst := hstep (N + k)
      have h2 := mul_le_mul_of_nonneg_right
        (show 1 - 2 * ε + K * δ (N + k) ≤ q by dsimp [q]; linarith) (hbds (N + k)).1
      have hq_s : δ (N + k + 1) ≤ q * δ (N + k) := by nlinarith
      exact hq_s.trans ((mul_le_mul_of_nonneg_left ih hq0.le).trans_eq (by ring))
  let D := s / q ^ N
  have hD : 0 < D := div_pos hs (pow_pos hq0 N)
  have hqN : q ^ N ≠ 0 := pow_ne_zero N hq0.ne'
  refine ⟨D, hD, fun t ↦ ?_⟩
  rcases le_or_gt t N with ht | ht
  · exact (hbds t).2.trans ((by dsimp [D]; field_simp [hqN] : s = D * q ^ N).trans_le
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0.le hq1.le ht) hD.le))
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht.le
    exact (htail k).trans_eq (by dsimp [D, q]; rw [pow_add]; field_simp [hqN])

/-- Linear convergence of `y_t x_t` to `λ` under the explicit step-size bound
`0 < η < min (2 / (3 (S* + 1)²)) (2 / max_{ℛ} P)`. -/
theorem conv_discreteEulerFA_explicit {d lam η : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hη_pos : 0 < η)
    (hη_lt : η < min (2 / (3 * (eulerDiagRoot d lam + 1) ^ 2)) (2 / eulerMaxPoly d lam)) :
    ∃ C > 0, ∃ q ∈ Ioo (0 : ℝ) 1, ∀ t : ℕ,
      |(eulerFASeq η d lam 0 0 t).2 * (eulerFASeq η d lam 0 0 t).1 - lam| ≤ C * q ^ t := by
  have hv : eulerStepCond d lam η := ⟨hd, hlam, hη_pos, hη_lt⟩
  let s := eulerDiagRoot d lam; let Sinf := eulerSumSqLimit η d lam
  let ℓinf := eulerFixedPt d lam Sinf; let M := eulerRateConst η d lam
  have hs1 : 1 < s := one_lt_eulerDiagRoot hd hlam
  have hℓinf_le_s : ℓinf ≤ s := eulerFixedPt_limit_le_diagRoot hd hlam hη_pos hη_lt
  have hℓinf_pos := eulerFixedPt_pos hd hlam
    ((eulerSumSq_nonneg η d lam 0).trans (eulerSumSq_le_limit hv 0))
  have hη1 : η < 2 / (3 * (s + 1) ^ 2) := lt_of_lt_of_le hη_lt (min_le_left _ _)
  have hη2 : η < 2 / eulerMaxPoly d lam := lt_of_lt_of_le hη_lt (min_le_right _ _)
  have hη_le_ℓ : η ≤ 2 / (3 * ℓinf ^ 2) :=
    hη1.le.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith))
  have hconv_x : Tendsto (fun t ↦ (eulerFASeq η d lam 0 0 t).1) atTop (𝓝 ℓinf) := by
    rw [funext (eulerFASeq_fst_eq_eulerAuxSeq hd)]
    exact (euler_aux_seq_monotone_conv hd hlam (eulerSumSq_nonneg η d lam 0)
      (eulerSumSq_monotone η d lam) (tendsto_eulerSumSq hv) hη_pos hη_le_ℓ).2
  obtain ⟨C_inf, hC_inf_pos, hlem3⟩ := euler_lemma_ellt3 hd hlam hη_pos hη_lt
  have hconv_ℓ : Tendsto (fun t ↦ eulerFixedPt d lam (eulerSumSq η d lam t)) atTop (𝓝 ℓinf) := by
    let K_lip := ℓinf / (2 * (2 * d * lam) ^ ((2 : ℝ) / 3) + 2 * d * lam / ℓinf)
    have hsub := tendsto_const_nhds (x := Sinf).sub (tendsto_eulerSumSq hv); rw [sub_self] at hsub
    have hmul := (tendsto_const_nhds (x := K_lip)).mul hsub; rw [mul_zero] at hmul
    have hgap := squeeze_zero (fun t ↦ sub_nonneg.mpr (eulerFixedPt_mono hd hlam
      (eulerSumSq_nonneg η d lam t) (eulerSumSq_le_limit hv t)))
      (fun t ↦ eulerFixedPt_lip_bound hd hlam (eulerSumSq_nonneg η d lam t)
        (eulerSumSq_le_limit hv t) le_rfl) hmul
    have h := (tendsto_const_nhds (x := ℓinf)).sub hgap
    rw [sub_zero] at h
    exact h.congr fun t ↦ sub_sub_cancel ℓinf _
  let δ : ℕ → ℝ := fun t ↦ eulerFixedPt d lam (eulerSumSq η d lam t) - (eulerFASeq η d lam 0 0 t).1
  have hδ_bds : ∀ t, 0 ≤ δ t ∧ δ t ≤ s := fun t ↦ by
    have hmem := euler_seq_mem_region hd hlam hη_pos hη_lt t
    have hle := (eulerPoly_nonneg_iff_le_eulerFixedPt hd hlam hmem.2.1 hmem.1).mp hmem.2.2.2
    have hℓ_le := eulerFixedPt_mono hd hlam hmem.2.1 (eulerSumSq_le_limit hv t)
    dsimp [δ]; exact ⟨by linarith, by linarith [hmem.1]⟩
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by have h := hconv_ℓ.sub hconv_x; rwa [sub_self] at h
  have hM_pos : 0 < M := eulerRateConst_pos hv
  let ε := η * d * lam / (2 * s); let K := C_inf * η ^ 2 * M ^ 2
  have hδ_step : ∀ t, δ (t + 1) ≤ (1 - 2 * ε) * δ t + K * δ t ^ 2 := fun t ↦ by
    let xt := (eulerFASeq η d lam 0 0 t).1; let St := eulerSumSq η d lam t
    let ℓt := eulerFixedPt d lam St
    have hmem := euler_seq_mem_region hd hlam hη_pos hη_lt t
    have hℓt_pos : 0 < ℓt := eulerFixedPt_pos hd hlam hmem.2.1
    have hℓt_le_s :=
      (eulerFixedPt_mono hd hlam hmem.2.1 (eulerSumSq_le_limit hv t)).trans hℓinf_le_s
    have hdiv_ge : 2 * d * lam / s ≤ xt ^ 2 + ℓt * xt + 2 * d * lam / ℓt := by
      have := div_le_div_of_nonneg_left (show 0 ≤ 2 * d * lam by nlinarith) hℓt_pos hℓt_le_s
      nlinarith [sq_nonneg xt, hmem.1]
    have hP_ge : 2 * ε * δ t ≤ (η / 2) * eulerPoly d lam xt St := by
      rw [eulerPoly_factor_of_root hℓt_pos.ne' (eulerPoly_eulerFixedPt hd hlam hmem.2.1) xt]
      have hnn : 0 ≤ (η / 2) * δ t := mul_nonneg (by linarith) (hδ_bds t).1
      have hmul := mul_le_mul_of_nonneg_left hdiv_ge hnn
      have hs_ne : s ≠ 0 := (lt_trans zero_lt_one hs1).ne'
      have lhs_eq : (η / 2) * δ t * (2 * d * lam / s) = 2 * ε * δ t := by
        dsimp [ε]; field_simp [hs_ne]
      have rhs_eq : (η / 2) * δ t * (xt ^ 2 + ℓt * xt + 2 * d * lam / ℓt) =
          (η / 2) * ((ℓt - xt) * (xt ^ 2 + ℓt * xt + 2 * d * lam / ℓt)) := by
        dsimp [δ, ℓt, xt, St]; ring
      linarith
    have hdx0 : 0 ≤ (eulerFASeq η d lam 0 0 (t + 1)).1 - xt := by
      rw [euler_xt_step hd t]; linarith [mul_nonneg (show 0 ≤ η / 2 by linarith) hmem.2.2.2]
    have hsq_le := pow_le_pow_left₀ hdx0 (euler_lemma_ellt2 hd hlam hη_pos hη_lt t) 2
    have h3 := hlem3 t; have hmul := mul_le_mul_of_nonneg_left hsq_le hC_inf_pos.le
    have hx_step := euler_xt_step (η := η) (lam := lam) hd t
    dsimp [δ, K, xt, ℓt, St] at hx_step hP_ge h3 hmul ⊢; linarith
  have hs_pos : 0 < s := lt_trans zero_lt_one hs1
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 := by
    have h2M := two_mul_le_eulerMaxPoly hd hlam
    have hη_prod : η * (2 * d * lam) < 2 :=
      by nlinarith [(lt_div_iff₀ (lt_of_lt_of_le (by nlinarith) h2M)).mp hη2]
    exact (div_lt_one (by positivity)).mpr (by linarith)
  obtain ⟨D, hD_pos, hδ_geom⟩ :=
    geom_bound_of_quad_rec hs_pos hε0 hε1 (by positivity) hδ_bds hδ_lim hδ_step
  refine ⟨(M / d) * D, by positivity, 1 - ε, ⟨by linarith, by linarith⟩, fun t ↦ ?_⟩
  have hP0 := (euler_seq_mem_region hd hlam hη_pos hη_lt t).2.2.2
  rw [abs_sub_comm, euler_err_eq hd t, abs_of_nonneg (div_nonneg hP0 (by linarith))]
  calc eulerPoly d lam (eulerFASeq η d lam 0 0 t).1 (eulerSumSq η d lam t) / (2 * d)
      ≤ (2 * M * δ t) / (2 * d) := div_le_div_of_nonneg_right
          (eulerPoly_le_two_rateConst_mul_gap hv t) (by linarith)
    _ = (M / d) * δ t := by field_simp [hd.ne']
    _ ≤ (M / d) * (D * (1 - ε) ^ t) := mul_le_mul_of_nonneg_left (hδ_geom t) (by positivity)
    _ = (M / d) * D * (1 - ε) ^ t := by ring

/-- Linear convergence of zero-initialized forward Euler FA for sufficiently small step size `η`. -/
theorem conv_discreteEulerFA {d lam : ℝ} (hd : 0 < d) (hlam : 0 < lam) :
    ∃ η₀ > 0, ∀ η ∈ Ioo 0 η₀, ∃ C > 0, ∃ q ∈ Ioo (0 : ℝ) 1, ∀ t : ℕ,
      |(eulerFASeq η d lam 0 0 t).2 * (eulerFASeq η d lam 0 0 t).1 - lam| ≤ C * q ^ t := by
  have hs_pos : 0 < eulerDiagRoot d lam + 1 := by linarith [one_lt_eulerDiagRoot hd hlam]
  have hM_pos : 0 < eulerMaxPoly d lam :=
    lt_of_lt_of_le (by nlinarith) (two_mul_le_eulerMaxPoly hd hlam)
  exact ⟨min (2 / (3 * (eulerDiagRoot d lam + 1) ^ 2)) (2 / eulerMaxPoly d lam),
    lt_min (by positivity) (by positivity),
    fun η hη ↦ conv_discreteEulerFA_explicit hd hlam hη.1 hη.2⟩

/-- Concrete intended-domain joint non-vacuity witness at `d = 1`, `λ = 1 / 2`, and `η = 1 / 10`. -/
theorem conv_discreteEulerFA_witness :
    (0 : ℝ) < 1 / 10 ∧ (1 / 10 : ℝ) <
        min (2 / (3 * (eulerDiagRoot 1 (1 / 2) + 1) ^ 2)) (2 / eulerMaxPoly 1 (1 / 2)) ∧
      ((eulerFASeq (1 / 10) 1 (1 / 2) 0 0 1).1, eulerSumSq (1 / 10) 1 (1 / 2) 1) ∈
        eulerRegion 1 (1 / 2) ∧
      ∃ C > 0, ∃ q ∈ Ioo (0 : ℝ) 1, ∀ t : ℕ,
        |(eulerFASeq (1 / 10) 1 (1 / 2) 0 0 t).2 *
          (eulerFASeq (1 / 10) 1 (1 / 2) 0 0 t).1 - 1 / 2| ≤ C * q ^ t := by
  have hd : (0 : ℝ) < 1 := by norm_num
  have hlam : (0 : ℝ) < 1 / 2 := by norm_num
  have hs_lt : eulerDiagRoot 1 (1 / 2) < 3 / 2 := by
    by_contra! hge
    have hP := (eulerPoly_diag_nonneg_iff_le hd hlam (by norm_num : (0 : ℝ) ≤ 3 / 2)).mpr hge
    dsimp [eulerPoly] at hP; norm_num at hP
  have hs_pos : 0 < eulerDiagRoot 1 (1 / 2) := lt_trans zero_lt_one (one_lt_eulerDiagRoot hd hlam)
  have hM_le : eulerMaxPoly 1 (1 / 2) ≤ 13 / 4 := by
    refine csSup_le ⟨eulerPoly 1 (1 / 2) 0 0, ⟨(0, 0), zero_mem_eulerRegion hd hlam, rfl⟩⟩ ?_
    rintro _ ⟨p, hp, rfl⟩; dsimp only [eulerPoly]
    have hle := mem_eulerRegion_le_diagRoot hd hlam hp; rcases hp with ⟨hx0, hS0, _, _⟩
    nlinarith [pow_nonneg hx0 3]
  have hM_pos : 0 < eulerMaxPoly 1 (1 / 2) :=
    lt_of_lt_of_le (by norm_num) (two_mul_le_eulerMaxPoly hd hlam)
  have hη1 : (1 / 10 : ℝ) < 2 / (3 * (eulerDiagRoot 1 (1 / 2) + 1) ^ 2) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith [show 3 * (eulerDiagRoot 1 (1 / 2) + 1) ^ 2 < 75 / 4 by nlinarith]
  have hη2 : (1 / 10 : ℝ) < 2 / eulerMaxPoly 1 (1 / 2) := by rw [lt_div_iff₀ hM_pos]; linarith
  have hη_pos : (0 : ℝ) < 1 / 10 := by norm_num
  have hη_lt := lt_min hη1 hη2
  exact ⟨hη_pos, hη_lt, euler_seq_mem_region hd hlam hη_pos hη_lt 1,
    conv_discreteEulerFA_explicit hd hlam hη_pos hη_lt⟩

end Papers.arxiv_2110_10815
