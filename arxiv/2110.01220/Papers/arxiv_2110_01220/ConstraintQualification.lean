module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liping Pang, Menglong Xue, Na Xu, "A New
   Sequential Optimality Condition of Cardinality-Constrained Optimization Problems and
   Application", arXiv:2110.01220, https://arxiv.org/abs/2110.01220. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_01220.Semialgebraic
public import Papers.arxiv_2110_01220.SequentialOptimality

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Positive Approximate Mordukhovich Regularity and Strict Constraint Qualification

Set-valued upper-limit reformulations of CC-PAM-stationarity and CC-M-stationarity, the
CC-PAM-regularity constraint qualification, comparison with CC-AM-regularity, and the weakest strict
constraint qualification characterization for cardinality-constrained optimization problems (CCOP)
on `EuclideanSpace ℝ (Fin n)` from Section 4 of `arXiv:2110.01220v1`:

1. **Positive approximate Mordukhovich cone $\Theta(x, \alpha, \beta)$ and CC-M reformulation**:
   `CardinalityProgram.pamCone`, monotonicity in `α` and `β`, zero membership, and
   `isCCMStationary_iff_neg_gradient_mem_pamCone` (`-∇ f(xStar) ∈ Θ(xStar, 0, 0)`).
2. **Set-valued upper limit and CC-PAM characterization**:
   `CardinalityProgram.pamUpperLimit`, `mem_pamUpperLimit_iff_pos_tendsto`, and
   `isCCPAMStationary_iff_neg_gradient_mem_pamUpperLimit` for $C^1$ objectives.
3. **CC-PAM-regularity, CC-AM-regularity, and strict separation**:
   `IsCCPAMRegular`, `amCone`, `IsCCAMRegular`, `IsCCAMRegular.isCCPAMRegular`, and concrete
   separation on `exam1Program` (`exists_isCCPAMRegular_not_isCCAMRegular`).
4. **Conic Carathéodory perturbation and weakest SCQ theorem**:
   `pamCone_zero_subset_pamUpperLimit`, `IsCCMStationary.isCCPAMStationary`,
   `IsCCPAMStationary.isCCMStationary`, and the weakest SCQ equivalence
   `isCCPAMRegular_iff_forall_isCCPAMStationary_imp_isCCMStationary`.

## Main declarations

- PAM cone & upper limit: `CardinalityProgram.pamCone`,
  `CardinalityProgram.pamCone_antitone_alpha`,
  `CardinalityProgram.pamCone_mono_beta`,
  `CardinalityProgram.zero_mem_pamCone`,
  `CardinalityProgram.isCCMStationary_iff_neg_gradient_mem_pamCone`,
  `CardinalityProgram.pamUpperLimit`,
  `CardinalityProgram.mem_pamUpperLimit_iff_pos_tendsto`,
  `CardinalityProgram.isCCPAMStationary_iff_neg_gradient_mem_pamUpperLimit`.
- Regularity & separation: `CardinalityProgram.IsCCPAMRegular`,
  `CardinalityProgram.amCone`,
  `CardinalityProgram.amCone_self_eq_pamCone_zero`,
  `CardinalityProgram.pamCone_subset_amCone`,
  `CardinalityProgram.pamUpperLimit_subset_seqUpperLimit_amCone`,
  `CardinalityProgram.IsCCAMRegular`,
  `CardinalityProgram.IsCCAMRegular.isCCPAMRegular`,
  `exam1Program_isCCPAMRegular_testPoint`,
  `exam1Program_isCCPAMRegular_optPoint`,
  `not_exam1Program_isCCAMRegular_testPoint`,
  `exists_isCCPAMRegular_not_isCCAMRegular`.
- Inclusion & SCQ equivalence: `CardinalityProgram.pamCone_zero_subset_pamUpperLimit`,
  `CardinalityProgram.IsCCMStationary.isCCPAMStationary`,
  `CardinalityProgram.IsCCPAMStationary.isCCMStationary`,
  `CardinalityProgram.isCCPAMRegular_of_forall_isCCPAMStationary_imp_isCCMStationary`,
  `CardinalityProgram.isCCPAMRegular_iff_forall_isCCPAMStationary_imp_isCCMStationary`.

## Source correspondence

Anchored to `arXiv:2110.01220v1`, Section 4 ("A New Constraint Qualification", lines 314–447):

- Lines 316–326 (set $\Theta(x, \alpha, \beta)$): `CardinalityProgram.pamCone`,
  `CardinalityProgram.pamCone_def`, `CardinalityProgram.mem_pamCone_iff`,
  `CardinalityProgram.pamCone_antitone_alpha`, `CardinalityProgram.pamCone_mono_beta`,
  `CardinalityProgram.zero_mem_pamCone`.
- Lines 327–331 (`\eqref{CC_M_reform}`):
  `CardinalityProgram.isCCMStationary_iff_neg_gradient_mem_pamCone`.
- Lines 334–375 (Lemma 4.1 ``): `CardinalityProgram.pamUpperLimit`,
  `CardinalityProgram.pamUpperLimit_def`, `CardinalityProgram.mem_pamUpperLimit_iff`,
  `CardinalityProgram.mem_pamUpperLimit_iff_pos_tendsto`,
  `CardinalityProgram.isCCPAMStationary_iff_neg_gradient_mem_pamUpperLimit`.
- Lines 378–385 (Definition 4.1 ``): `CardinalityProgram.IsCCPAMRegular`,
  `CardinalityProgram.isCCPAMRegular_def`, `CardinalityProgram.isCCPAMRegular_iff`.
- Lines 386–397 (Remark 4.1, comparison with CC-AM-regularity via $\hat{\Theta}(x)$):
  `CardinalityProgram.amCone`, `CardinalityProgram.amCone_self_eq_pamCone_zero`,
  `CardinalityProgram.pamCone_subset_amCone`,
  `CardinalityProgram.pamUpperLimit_subset_seqUpperLimit_amCone`,
  `CardinalityProgram.IsCCAMRegular`, `CardinalityProgram.IsCCAMRegular.isCCPAMRegular`,
  `exam1Program_isCCPAMRegular_testPoint`, `exam1Program_isCCPAMRegular_optPoint`,
  `not_exam1Program_isCCAMRegular_testPoint`, `exists_isCCPAMRegular_not_isCCAMRegular`.
- Lines 400–446 (Theorem 4.1 `` and weakest SCQ `\eqref{SCQ}`):
  `CardinalityProgram.pamCone_zero_subset_pamUpperLimit`,
  `CardinalityProgram.IsCCMStationary.isCCPAMStationary`,
  `CardinalityProgram.IsCCPAMStationary.isCCMStationary`,
  `CardinalityProgram.isCCPAMRegular_of_forall_isCCPAMStationary_imp_isCCMStationary`,
  `CardinalityProgram.isCCPAMRegular_iff_forall_isCCPAMStationary_imp_isCCMStationary`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

namespace Papers.arxiv_2110_01220

open Optimization

section PrivateHelpers

private lemma continuous_gradient_of_contDiff_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (∇ φ) :=
  (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hφ.continuous_fderiv one_ne_zero)

private lemma continuous_gradCombo_const {n m p : ℕ} {P : CardinalityProgram n m p}
    (hg : ∀ i, ContDiff ℝ 1 (P.ineqCon i)) (hh : ∀ j, ContDiff ℝ 1 (P.eqCon j))
    (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin p)) :
    Continuous (fun x ↦ P.gradCombo x lam mu) := by
  have heq : (fun x ↦ P.gradCombo x lam mu) = fun x ↦
      (∑ i, lam i • ∇ (P.ineqCon i) x) + ∑ j, mu j • ∇ (P.eqCon j) x :=
    funext fun x ↦ P.gradCombo_def x lam mu
  rw [heq]
  exact (continuous_finsetSum Finset.univ fun i _ ↦
      (continuous_gradient_of_contDiff_one (hg i)).const_smul (lam i)).add
    (continuous_finsetSum Finset.univ fun j _ ↦
      (continuous_gradient_of_contDiff_one (hh j)).const_smul (mu j))

private lemma tendsto_one_div_nat_add_one :
    Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
  (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))

private lemma exists_strictMono_joint_antitone {αSeq βSeq : ℕ → ℝ}
    (hα_pos : ∀ k, 0 < αSeq k) (hα_tend : Tendsto αSeq atTop (𝓝 0))
    (hβ_pos : ∀ k, 0 < βSeq k) (hβ_tend : Tendsto βSeq atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Antitone (αSeq ∘ φ) ∧ Antitone (βSeq ∘ φ) := by
  classical
  have hstep : ∀ N : ℕ, ∃ m : ℕ, N < m ∧ αSeq m ≤ αSeq N ∧ βSeq m ≤ βSeq N := fun N ↦ by
    have hev : ∀ᶠ m in atTop, N < m ∧ αSeq m < αSeq N ∧ βSeq m < βSeq N :=
      (eventually_gt_atTop N).and
        (((tendsto_order.1 hα_tend).2 (αSeq N) (hα_pos N)).and
          ((tendsto_order.1 hβ_tend).2 (βSeq N) (hβ_pos N)))
    obtain ⟨m, hm1, hm2, hm3⟩ := hev.exists
    exact ⟨m, hm1, hm2.le, hm3.le⟩
  choose nxt hnxt_gt hnxt_α hnxt_β using hstep
  let φ : ℕ → ℕ := fun k ↦ nxt^[k] 0
  have hφ_succ : ∀ k, φ (k + 1) = nxt (φ k) := fun k ↦ Function.iterate_succ_apply' nxt k 0
  exact ⟨φ,
    strictMono_nat_of_lt_succ fun k ↦ by rw [hφ_succ]; exact hnxt_gt (φ k),
    antitone_nat_of_succ_le fun k ↦ by
      dsimp only [Function.comp_apply]; rw [hφ_succ]; exact hnxt_α _,
    antitone_nat_of_succ_le fun k ↦ by
      dsimp only [Function.comp_apply]; rw [hφ_succ]; exact hnxt_β _⟩

private lemma exists_pos_null_lower_bound {ι : Type*} [Finite ι] (p : ι → Prop)
    (f : ι → ℕ → ℝ) (hf : ∀ i, p i → ∀ k, 0 < f i k) :
    ∃ αSeq : ℕ → ℝ, (∀ k, 0 < αSeq k) ∧ Tendsto αSeq atTop (𝓝 0) ∧
      ∀ k i, p i → αSeq k ≤ f i k := by
  classical
  let _ := Fintype.ofFinite ι
  have hind : ∀ s : Finset ι, (∀ i ∈ s, p i) →
      ∃ αSeq : ℕ → ℝ, (∀ k, 0 < αSeq k) ∧ Tendsto αSeq atTop (𝓝 0) ∧
        ∀ k, ∀ i ∈ s, αSeq k ≤ f i k := fun s hs ↦ by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun k ↦ 1 / ((k : ℝ) + 1), fun _ ↦ by positivity,
        tendsto_one_div_nat_add_one, fun _ _ hi ↦ by simp at hi⟩
    | @insert a s ha ih =>
      obtain ⟨α', hα'_pos, hα'_tend, hα'_le⟩ := ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)
      have ha_pos := hf a (hs a (Finset.mem_insert_self a s))
      have hpos : ∀ k, 0 < min (f a k) (α' k) := fun k ↦ lt_min (ha_pos k) (hα'_pos k)
      refine ⟨fun k ↦ min (f a k) (α' k), hpos,
        squeeze_zero (fun k ↦ (hpos k).le) (fun _ ↦ min_le_right _ _) hα'_tend,
        fun k i hi ↦ ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | his
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hα'_le k i his)
  obtain ⟨αSeq, hpos, htend, hle⟩ :=
    hind (Finset.univ.filter p) (fun _ hi ↦ (Finset.mem_filter.1 hi).2)
  exact ⟨αSeq, hpos, htend, fun k i hi ↦ hle k i (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)⟩

private lemma exists_pos_null_upper_bound {ι : Type*} [Finite ι] (p : ι → Prop)
    (g : ι → ℕ → ℝ) (hg : ∀ i, ¬ p i → Tendsto (g i) atTop (𝓝 0)) :
    ∃ βSeq : ℕ → ℝ, (∀ k, 0 < βSeq k) ∧ Tendsto βSeq atTop (𝓝 0) ∧
      ∀ k i, ¬ p i → g i k ≤ βSeq k := by
  classical
  let _ := Fintype.ofFinite ι
  have hind : ∀ s : Finset ι, (∀ i ∈ s, ¬ p i) →
      ∃ βSeq : ℕ → ℝ, (∀ k, 0 < βSeq k) ∧ Tendsto βSeq atTop (𝓝 0) ∧
        ∀ k, ∀ i ∈ s, g i k ≤ βSeq k := fun s hs ↦ by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun k ↦ 1 / ((k : ℝ) + 1), fun _ ↦ by positivity,
        tendsto_one_div_nat_add_one, fun _ _ hi ↦ by simp at hi⟩
    | @insert a s ha ih =>
      obtain ⟨β', hβ'_pos, hβ'_tend, hβ'_ge⟩ := ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)
      refine ⟨fun k ↦ max (g a k) (β' k),
        fun k ↦ (hβ'_pos k).trans_le (le_max_right _ _),
        by simpa using (hg a (hs a (Finset.mem_insert_self a s))).max hβ'_tend,
        fun k i hi ↦ ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | his
      · exact le_max_left _ _
      · exact (hβ'_ge k i his).trans (le_max_right _ _)
  obtain ⟨βSeq, hpos, htend, hge⟩ :=
    hind (Finset.univ.filter fun i ↦ ¬ p i) (fun _ hi ↦ (Finset.mem_filter.1 hi).2)
  exact ⟨βSeq, hpos, htend, fun k i hi ↦ hge k i (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)⟩

private lemma tendsto_abs_div_pos {a b : ℕ → ℝ} {L : ℝ} (hb : ∀ k, 0 < b k)
    (ht : Tendsto (fun k ↦ a k / b k) atTop (𝓝 L)) :
    Tendsto (fun k ↦ |a k| / b k) atTop (𝓝 |L|) :=
  ((continuous_abs.tendsto L).comp ht).congr fun k ↦ by
    rw [Function.comp_apply, abs_div, abs_of_pos (hb k)]

private lemma hasGradientAt_neg_inner_const {n : ℕ} (w x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ -⟪w, y⟫_ℝ) (-w) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((innerSL ℝ w).hasFDerivAt.neg).congr_fderiv ?_
  ext v; simp

private lemma contDiff_neg_inner_const {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) ↦ -⟪w, y⟫_ℝ) :=
  (innerSL ℝ w).contDiff.neg

private lemma tendsto_div_step_inner_gradient {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {xStar d : EuclideanSpace ℝ (Fin n)}
    (hφ : DifferentiableAt ℝ φ xStar) (hφ0 : φ xStar = 0) :
    Tendsto (fun k : ℕ ↦ φ (xStar + (1 / ((k : ℝ) + 1)) • d) / (1 / ((k : ℝ) + 1)))
      atTop (𝓝 ⟪∇ φ xStar, d⟫_ℝ) := by
  have hderiv : HasDerivAt (fun t : ℝ ↦ φ (xStar + t • d)) ⟪∇ φ xStar, d⟫_ℝ 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ xStar + t • d) d 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add xStar
    have hfderiv : HasFDerivAt φ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (∇ φ xStar)) (xStar + (0 : ℝ) • d) := by
      simpa using hasGradientAt_iff_hasFDerivAt.1 hφ.hasGradientAt
    exact (hfderiv.comp_hasDerivAt 0 hline).congr_deriv (by simp)
  have ht_pos : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1) : ℝ)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_nat_add_one,
      Eventually.of_forall fun k ↦ Set.mem_Ioi.2 (by positivity)⟩
  refine (hderiv.tendsto_slope_zero_right.comp ht_pos).congr fun k ↦ ?_
  rw [Function.comp_apply]
  change (1 / ((k : ℝ) + 1))⁻¹ •
      (φ (xStar + ((0 : ℝ) + 1 / ((k : ℝ) + 1)) • d) - φ (xStar + (0 : ℝ) • d)) =
    φ (xStar + (1 / ((k : ℝ) + 1)) • d) / (1 / ((k : ℝ) + 1))
  rw [zero_add, zero_smul, add_zero, hφ0, sub_zero, smul_eq_mul, mul_comm, ← div_eq_mul_inv]

end PrivateHelpers

/-! ### 1. Positive Approximate Mordukhovich Cone $\Theta(x, \alpha, \beta)$ and Eq. (11) -/

namespace CardinalityProgram

section PAMCone
variable {n m p : ℕ}

/-- Positive approximate Mordukhovich cone $\Theta(x, \alpha, \beta)$ at reference point `xStar`:
vectors `w = ∇ g(x) lam + ∇ h(x) mu + gam` with `lam ≥ 0`, `lam` supported in `P.activeIneq xStar`,
`gam` vanishing on `nonzeroSupport xStar`, and multiplier-constraint products bounded below by `α`
whenever the corresponding multiplier magnitude exceeds `β * multiplierSupNorm lam mu gam`. -/
def pamCone (P : CardinalityProgram n m p) (xStar x : EuclideanSpace ℝ (Fin n))
    (α β : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {w | ∃ (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin p))
      (gam : EuclideanSpace ℝ (Fin n)),
    (∀ i, 0 ≤ lam i) ∧ (∀ i, i ∉ P.activeIneq xStar → lam i = 0) ∧
    (∀ l ∈ nonzeroSupport xStar, gam l = 0) ∧
    (∀ i, β * multiplierSupNorm lam mu gam < lam i → α ≤ lam i * P.ineqCon i x) ∧
    (∀ j, β * multiplierSupNorm lam mu gam < |mu j| → α ≤ mu j * P.eqCon j x) ∧
    (∀ l, β * multiplierSupNorm lam mu gam < |gam l| → α ≤ gam l * x l) ∧
    P.gradCombo x lam mu + gam = w}

theorem pamCone_def (P : CardinalityProgram n m p) (xStar x : EuclideanSpace ℝ (Fin n)) (α β : ℝ) :
    P.pamCone xStar x α β =
      {w | ∃ (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin p))
          (gam : EuclideanSpace ℝ (Fin n)),
        (∀ i, 0 ≤ lam i) ∧ (∀ i, i ∉ P.activeIneq xStar → lam i = 0) ∧
        (∀ l ∈ nonzeroSupport xStar, gam l = 0) ∧
        (∀ i, β * multiplierSupNorm lam mu gam < lam i → α ≤ lam i * P.ineqCon i x) ∧
        (∀ j, β * multiplierSupNorm lam mu gam < |mu j| → α ≤ mu j * P.eqCon j x) ∧
        (∀ l, β * multiplierSupNorm lam mu gam < |gam l| → α ≤ gam l * x l) ∧
        P.gradCombo x lam mu + gam = w} := rfl

@[simp, grind =] theorem mem_pamCone_iff (P : CardinalityProgram n m p)
    {xStar x : EuclideanSpace ℝ (Fin n)} {α β : ℝ} {w : EuclideanSpace ℝ (Fin n)} :
    w ∈ P.pamCone xStar x α β ↔
      ∃ (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin p))
        (gam : EuclideanSpace ℝ (Fin n)),
        (∀ i, 0 ≤ lam i) ∧ (∀ i, i ∉ P.activeIneq xStar → lam i = 0) ∧
        (∀ l ∈ nonzeroSupport xStar, gam l = 0) ∧
        (∀ i, β * multiplierSupNorm lam mu gam < lam i → α ≤ lam i * P.ineqCon i x) ∧
        (∀ j, β * multiplierSupNorm lam mu gam < |mu j| → α ≤ mu j * P.eqCon j x) ∧
        (∀ l, β * multiplierSupNorm lam mu gam < |gam l| → α ≤ gam l * x l) ∧
        P.gradCombo x lam mu + gam = w := Iff.rfl

/-- Antitonicity of `pamCone` in the product lower bound `α`. -/
theorem pamCone_antitone_alpha (P : CardinalityProgram n m p)
    (xStar x : EuclideanSpace ℝ (Fin n)) {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) (β : ℝ) :
    P.pamCone xStar x α₂ β ⊆ P.pamCone xStar x α₁ β :=
  fun _ ⟨lam, mu, gam, hlam, hinact, hgam, hI, hJ, hK, hw⟩ ↦ ⟨lam, mu, gam, hlam, hinact, hgam,
    fun i hi ↦ hα.trans (hI i hi), fun j hj ↦ hα.trans (hJ j hj), fun l hl ↦ hα.trans (hK l hl), hw⟩

/-- Monotonicity of `pamCone` in the normalized multiplier threshold `β`. -/
theorem pamCone_mono_beta (P : CardinalityProgram n m p)
    (xStar x : EuclideanSpace ℝ (Fin n)) (α : ℝ) {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) :
    P.pamCone xStar x α β₁ ⊆ P.pamCone xStar x α β₂ := by
  rintro w ⟨lam, mu, gam, hlam, hinact, hgam, hI, hJ, hK, hw⟩
  have hle := mul_le_mul_of_nonneg_right hβ (multiplierSupNorm_pos lam mu gam).le
  exact ⟨lam, mu, gam, hlam, hinact, hgam, fun i hi ↦ hI i (hle.trans_lt hi),
    fun j hj ↦ hJ j (hle.trans_lt hj), fun l hl ↦ hK l (hle.trans_lt hl), hw⟩

/-- For `0 ≤ β`, the zero vector belongs to `P.pamCone xStar x α β`. -/
theorem zero_mem_pamCone (P : CardinalityProgram n m p)
    (xStar x : EuclideanSpace ℝ (Fin n)) (α : ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ P.pamCone xStar x α β := by
  have h0 : 0 ≤ β * multiplierSupNorm (0 : EuclideanSpace ℝ (Fin m))
      (0 : EuclideanSpace ℝ (Fin p)) (0 : EuclideanSpace ℝ (Fin n)) :=
    mul_nonneg hβ (multiplierSupNorm_pos 0 0 0).le
  exact ⟨0, 0, 0, fun _ ↦ le_rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
    fun _ hi ↦ absurd (h0.trans_lt hi) (by simp), fun _ hj ↦ absurd (h0.trans_lt hj) (by simp),
    fun _ hl ↦ absurd (h0.trans_lt hl) (by simp), by simp⟩

/-- Reformulation of CC-M-stationarity at a feasible point `xStar`: `xStar` is CC-M-stationary for
`P` if and only if `-∇ P.obj xStar ∈ P.pamCone xStar xStar 0 0`. -/
theorem isCCMStationary_iff_neg_gradient_mem_pamCone {P : CardinalityProgram n m p}
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : P.IsFeasible xStar) :
    P.IsCCMStationary xStar ↔ -∇ P.obj xStar ∈ P.pamCone xStar xStar 0 0 := by
  rw [isCCMStationary_iff, mem_pamCone_iff]
  constructor
  · rintro ⟨-, lam, mu, gam, hlam, hstat, hinact, hgam⟩
    refine ⟨lam, mu, gam, hlam, hinact, hgam, fun i hi ↦ ?_, fun j _ ↦ ?_, fun l _ ↦ ?_,
      eq_neg_iff_add_eq_zero.2 (by simpa [add_comm, add_left_comm, add_assoc] using hstat)⟩
    · rw [zero_mul] at hi
      have hact : P.ineqCon i xStar = 0 := by by_contra hnot; exact hi.ne' (hinact i hnot)
      simp [hact]
    · simp [(isFeasible_iff P).1 hxStar |>.2.1 j]
    · by_cases hl : l ∈ nonzeroSupport xStar <;>
        [simp [hgam l hl]; simp [mem_zeroSupport_iff.1 (notMem_nonzeroSupport_iff.1 hl)]]
  · rintro ⟨lam, mu, gam, hlam, hinact, hgam, -, -, -, hw⟩
    exact ⟨hxStar, lam, mu, gam, hlam,
      by simpa [add_comm, add_left_comm, add_assoc] using eq_neg_iff_add_eq_zero.1 hw, hinact, hgam⟩

end PAMCone

/-! ### 2. Set-Valued Upper Limit `pamUpperLimit` and Characterization of CC-PAM-Stationarity -/

section PAMUpperLimit
variable {n m p : ℕ}

/-- Sequential set-valued upper limit $\limsup_{x \to x^*, \alpha \downarrow 0, \beta \downarrow 0}
\Theta(x, \alpha, \beta)$ at `xStar`, consisting of limits `w` of sequences
`wSeq k ∈ P.pamCone xStar (xSeq k) (αSeq k) (βSeq k)` along `xSeq → xStar` and positive antitone
null sequences `αSeq ↓ 0` and `βSeq ↓ 0`. -/
def pamUpperLimit (P : CardinalityProgram n m p) (xStar : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {w | ∃ (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (αSeq βSeq : ℕ → ℝ)
      (wSeq : ℕ → EuclideanSpace ℝ (Fin n)),
    Tendsto xSeq atTop (𝓝 xStar) ∧
    (∀ k, 0 < αSeq k) ∧ Antitone αSeq ∧ Tendsto αSeq atTop (𝓝 0) ∧
    (∀ k, 0 < βSeq k) ∧ Antitone βSeq ∧ Tendsto βSeq atTop (𝓝 0) ∧
    Tendsto wSeq atTop (𝓝 w) ∧ ∀ k, wSeq k ∈ P.pamCone xStar (xSeq k) (αSeq k) (βSeq k)}
theorem pamUpperLimit_def (P : CardinalityProgram n m p) (xStar : EuclideanSpace ℝ (Fin n)) :
    P.pamUpperLimit xStar =
      {w | ∃ (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (αSeq βSeq : ℕ → ℝ)
          (wSeq : ℕ → EuclideanSpace ℝ (Fin n)),
        Tendsto xSeq atTop (𝓝 xStar) ∧
        (∀ k, 0 < αSeq k) ∧ Antitone αSeq ∧ Tendsto αSeq atTop (𝓝 0) ∧
        (∀ k, 0 < βSeq k) ∧ Antitone βSeq ∧ Tendsto βSeq atTop (𝓝 0) ∧
        Tendsto wSeq atTop (𝓝 w) ∧
        ∀ k, wSeq k ∈ P.pamCone xStar (xSeq k) (αSeq k) (βSeq k)} := rfl
@[simp, grind =] theorem mem_pamUpperLimit_iff (P : CardinalityProgram n m p)
    {xStar w : EuclideanSpace ℝ (Fin n)} :
    w ∈ P.pamUpperLimit xStar ↔
      ∃ (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (αSeq βSeq : ℕ → ℝ)
        (wSeq : ℕ → EuclideanSpace ℝ (Fin n)),
        Tendsto xSeq atTop (𝓝 xStar) ∧
        (∀ k, 0 < αSeq k) ∧ Antitone αSeq ∧ Tendsto αSeq atTop (𝓝 0) ∧
        (∀ k, 0 < βSeq k) ∧ Antitone βSeq ∧ Tendsto βSeq atTop (𝓝 0) ∧
        Tendsto wSeq atTop (𝓝 w) ∧
        ∀ k, wSeq k ∈ P.pamCone xStar (xSeq k) (αSeq k) (βSeq k) := Iff.rfl

/-- Membership in `P.pamUpperLimit xStar` is equivalent to the existence of positive null sequences
`αSeq → 0` and `βSeq → 0` (without requiring `Antitone` a priori), since passing to a joint
strictly monotone subsequence makes both sequences antitone. -/
theorem mem_pamUpperLimit_iff_pos_tendsto (P : CardinalityProgram n m p)
    {xStar w : EuclideanSpace ℝ (Fin n)} :
    w ∈ P.pamUpperLimit xStar ↔
      ∃ (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (αSeq βSeq : ℕ → ℝ)
        (wSeq : ℕ → EuclideanSpace ℝ (Fin n)),
        Tendsto xSeq atTop (𝓝 xStar) ∧ (∀ k, 0 < αSeq k) ∧ Tendsto αSeq atTop (𝓝 0) ∧
        (∀ k, 0 < βSeq k) ∧ Tendsto βSeq atTop (𝓝 0) ∧ Tendsto wSeq atTop (𝓝 w) ∧
        ∀ k, wSeq k ∈ P.pamCone xStar (xSeq k) (αSeq k) (βSeq k) := by
  rw [mem_pamUpperLimit_iff]
  refine ⟨fun ⟨xSeq, αSeq, βSeq, wSeq, hx, hα_pos, _, hα_tend, hβ_pos, _, hβ_tend, hw, hmem⟩ ↦
      ⟨xSeq, αSeq, βSeq, wSeq, hx, hα_pos, hα_tend, hβ_pos, hβ_tend, hw, hmem⟩,
    fun ⟨xSeq, αSeq, βSeq, wSeq, hx, hα_pos, hα_tend, hβ_pos, hβ_tend, hw, hmem⟩ ↦ ?_⟩
  obtain ⟨φ, hφ, hα_anti, hβ_anti⟩ :=
    exists_strictMono_joint_antitone hα_pos hα_tend hβ_pos hβ_tend
  exact ⟨xSeq ∘ φ, αSeq ∘ φ, βSeq ∘ φ, wSeq ∘ φ, hx.comp hφ.tendsto_atTop,
    fun k ↦ hα_pos (φ k), hα_anti, hα_tend.comp hφ.tendsto_atTop,
    fun k ↦ hβ_pos (φ k), hβ_anti, hβ_tend.comp hφ.tendsto_atTop,
    hw.comp hφ.tendsto_atTop, fun k ↦ hmem (φ k)⟩

/-- Set-valued upper-limit characterization of CC-PAM-stationarity: when `P.obj` is $C^1$ and
`xStar` is feasible for `P`, `xStar` is CC-PAM-stationary for `P` if and only if
`-∇ P.obj xStar ∈ P.pamUpperLimit xStar`. -/
theorem isCCPAMStationary_iff_neg_gradient_mem_pamUpperLimit {P : CardinalityProgram n m p}
    (hf : ContDiff ℝ 1 P.obj) {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : P.IsFeasible xStar) :
    P.IsCCPAMStationary xStar ↔ -∇ P.obj xStar ∈ P.pamUpperLimit xStar := by
  have hf_cont : Continuous (∇ P.obj) := continuous_gradient_of_contDiff_one hf
  constructor
  · intro hpam
    obtain ⟨_, xSeq, lamSeq, muSeq, gamSeq, lamLim, muLim, gamLim, ham,
      hlam_tend, hmu_tend, hgam_tend, hposI, hposJ, hposK⟩ :=
      (P.isCCPAMStationary_iff_exists_convergent_normed xStar).1 hpam
    rcases (P.isCCAMSequence_iff).1 ham with ⟨hlam_nn, hx_tend, hres_tend, hinact, hgam_supp⟩
    have hpi_pos : ∀ k, 0 < multiplierSupNorm (lamSeq k) (muSeq k) (gamSeq k) :=
      fun k ↦ multiplierSupNorm_pos (lamSeq k) (muSeq k) (gamSeq k)
    let wSeq : ℕ → EuclideanSpace ℝ (Fin n) :=
      fun k ↦ P.gradCombo (xSeq k) (lamSeq k) (muSeq k) + gamSeq k
    have hw_tend : Tendsto wSeq atTop (𝓝 (-∇ P.obj xStar)) := by
      have hsub := hres_tend.sub ((hf_cont.tendsto xStar).comp hx_tend)
      rw [zero_sub] at hsub
      exact hsub.congr fun k ↦ by
        dsimp only [Function.comp_apply, wSeq]; rw [add_assoc, add_sub_cancel_left]
    let pIdx : Fin m ⊕ (Fin p ⊕ Fin n) → Prop := Sum.elim (fun i ↦ 0 < lamLim i)
      (Sum.elim (fun j ↦ 0 < |muLim j|) (fun l ↦ 0 < |gamLim l|))
    let prodIdx : Fin m ⊕ (Fin p ⊕ Fin n) → ℕ → ℝ :=
      Sum.elim (fun i k ↦ lamSeq k i * P.ineqCon i (xSeq k))
        (Sum.elim (fun j k ↦ muSeq k j * P.eqCon j (xSeq k))
          (fun l k ↦ gamSeq k l * xSeq k l))
    let ratioIdx : Fin m ⊕ (Fin p ⊕ Fin n) → ℕ → ℝ :=
      Sum.elim (fun i k ↦ lamSeq k i / multiplierSupNorm (lamSeq k) (muSeq k) (gamSeq k))
        (Sum.elim (fun j k ↦ |muSeq k j| / multiplierSupNorm (lamSeq k) (muSeq k) (gamSeq k))
          (fun l k ↦ |gamSeq k l| / multiplierSupNorm (lamSeq k) (muSeq k) (gamSeq k)))
    obtain ⟨αSeq, hα_pos, hα_tend, hα_le⟩ := exists_pos_null_lower_bound pIdx prodIdx (by
      rintro (i | j | l) hpos k <;> [exact hposI i hpos k; exact hposJ j hpos k;
        exact hposK l hpos k])
    obtain ⟨βSeq, hβ_pos, hβ_tend, hβ_ge⟩ := exists_pos_null_upper_bound pIdx ratioIdx (by
      rintro (i | j | l) hnp <;> dsimp only [pIdx, ratioIdx, Sum.elim_inl, Sum.elim_inr] at hnp ⊢
      · have hge0 : 0 ≤ lamLim i := ge_of_tendsto (hlam_tend i)
          (Eventually.of_forall fun k ↦ div_nonneg (hlam_nn k i) (hpi_pos k).le)
        simpa [le_antisymm (le_of_not_gt hnp) hge0] using hlam_tend i
      · simpa [le_antisymm (le_of_not_gt hnp) (abs_nonneg _)] using
          tendsto_abs_div_pos hpi_pos (hmu_tend j)
      · simpa [le_antisymm (le_of_not_gt hnp) (abs_nonneg _)] using
          tendsto_abs_div_pos hpi_pos (hgam_tend l))
    rw [mem_pamUpperLimit_iff_pos_tendsto]
    refine ⟨xSeq, αSeq, βSeq, wSeq, hx_tend, hα_pos, hα_tend, hβ_pos, hβ_tend, hw_tend, fun k ↦ ?_⟩
    rw [mem_pamCone_iff]
    refine ⟨lamSeq k, muSeq k, gamSeq k, hlam_nn k, hinact k, hgam_supp k,
      fun i hi ↦ hα_le k (Sum.inl i) ?_, fun j hj ↦ hα_le k (Sum.inr (Sum.inl j)) ?_,
      fun l hl ↦ hα_le k (Sum.inr (Sum.inr l)) ?_, rfl⟩
    · by_contra hnp; have h := hβ_ge k (Sum.inl i) hnp
      dsimp only [ratioIdx, Sum.elim_inl] at h; linarith [(div_le_iff₀ (hpi_pos k)).1 h]
    · by_contra hnp; have h := hβ_ge k (Sum.inr (Sum.inl j)) hnp
      dsimp only [ratioIdx, Sum.elim_inr, Sum.elim_inl] at h
      linarith [(div_le_iff₀ (hpi_pos k)).1 h]
    · by_contra hnp; have h := hβ_ge k (Sum.inr (Sum.inr l)) hnp
      dsimp only [ratioIdx, Sum.elim_inr] at h; linarith [(div_le_iff₀ (hpi_pos k)).1 h]
  · intro hmem
    obtain ⟨xSeq, αSeq, βSeq, wSeq, hx_tend, hα_pos, _, _, _, _, hβ_tend, hw_tend, hcone⟩ :=
      (P.mem_pamUpperLimit_iff).1 hmem
    choose lamSeq muSeq gamSeq hlam_nn hinact hgam_supp hI hJ hK hw_eq using
      fun k ↦ (P.mem_pamCone_iff).1 (hcone k)
    have hres_tend : Tendsto
        (fun k ↦ ∇ P.obj (xSeq k) + P.gradCombo (xSeq k) (lamSeq k) (muSeq k) + gamSeq k)
        atTop (𝓝 0) := by
      have hsum := ((hf_cont.tendsto xStar).comp hx_tend).add hw_tend
      rw [add_neg_cancel] at hsum
      exact hsum.congr fun k ↦ by dsimp only [Function.comp_apply]; rw [add_assoc, hw_eq k]
    refine ⟨hxStar, xSeq, lamSeq, muSeq, gamSeq,
      (P.isCCAMSequence_iff).2 ⟨hlam_nn, hx_tend, hres_tend, hinact, hgam_supp⟩, fun ε hε ↦ ?_⟩
    filter_upwards [(tendsto_order.1 hβ_tend).2 ε hε] with k hβ_lt
    have hpi_pos := multiplierSupNorm_pos (lamSeq k) (muSeq k) (gamSeq k)
    have hmul_lt : βSeq k * multiplierSupNorm (lamSeq k) (muSeq k) (gamSeq k) <
        ε * multiplierSupNorm (lamSeq k) (muSeq k) (gamSeq k) :=
      mul_lt_mul_of_pos_right hβ_lt hpi_pos
    exact ⟨fun i hi ↦ (hα_pos k).trans_le (hI k i (hmul_lt.trans ((lt_div_iff₀ hpi_pos).1 hi))),
      fun j hj ↦ (hα_pos k).trans_le (hJ k j (hmul_lt.trans ((lt_div_iff₀ hpi_pos).1 hj))),
      fun l hl ↦ (hα_pos k).trans_le (hK k l (hmul_lt.trans ((lt_div_iff₀ hpi_pos).1 hl)))⟩

end PAMUpperLimit

/-! ### 3. CC-PAM-Regularity, CC-AM-Regularity, and Comparison -/

section Regularity
variable {n m p : ℕ}

/-- CC-PAM-regularity constraint qualification at `xStar`: `xStar` is feasible for `P` and
`P.pamUpperLimit xStar ⊆ P.pamCone xStar xStar 0 0`. -/
def IsCCPAMRegular (P : CardinalityProgram n m p) (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  P.IsFeasible xStar ∧ P.pamUpperLimit xStar ⊆ P.pamCone xStar xStar 0 0
theorem isCCPAMRegular_def (P : CardinalityProgram n m p) (xStar : EuclideanSpace ℝ (Fin n)) :
    P.IsCCPAMRegular xStar =
      (P.IsFeasible xStar ∧ P.pamUpperLimit xStar ⊆ P.pamCone xStar xStar 0 0) := rfl
@[simp, grind =] theorem isCCPAMRegular_iff (P : CardinalityProgram n m p)
    {xStar : EuclideanSpace ℝ (Fin n)} :
    P.IsCCPAMRegular xStar ↔
      P.IsFeasible xStar ∧ P.pamUpperLimit xStar ⊆ P.pamCone xStar xStar 0 0 := Iff.rfl

/-- Approximate Mordukhovich cone $\hat{\Theta}(x)$ at reference point `xStar`: vectors
`w = ∇ g(x) lam + ∇ h(x) mu + gam` with `lam ≥ 0`, `lam` supported in `P.activeIneq xStar`, and
`gam` vanishing on `nonzeroSupport xStar`. -/
def amCone (P : CardinalityProgram n m p) (xStar x : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {w | ∃ (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin p))
      (gam : EuclideanSpace ℝ (Fin n)),
    (∀ i, 0 ≤ lam i) ∧ (∀ i, i ∉ P.activeIneq xStar → lam i = 0) ∧
    (∀ l ∈ nonzeroSupport xStar, gam l = 0) ∧ P.gradCombo x lam mu + gam = w}
theorem amCone_def (P : CardinalityProgram n m p) (xStar x : EuclideanSpace ℝ (Fin n)) :
    P.amCone xStar x =
      {w | ∃ (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin p))
          (gam : EuclideanSpace ℝ (Fin n)),
        (∀ i, 0 ≤ lam i) ∧ (∀ i, i ∉ P.activeIneq xStar → lam i = 0) ∧
        (∀ l ∈ nonzeroSupport xStar, gam l = 0) ∧ P.gradCombo x lam mu + gam = w} := rfl
@[simp, grind =] theorem mem_amCone_iff (P : CardinalityProgram n m p)
    {xStar x w : EuclideanSpace ℝ (Fin n)} :
    w ∈ P.amCone xStar x ↔
      ∃ (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin p))
        (gam : EuclideanSpace ℝ (Fin n)),
        (∀ i, 0 ≤ lam i) ∧ (∀ i, i ∉ P.activeIneq xStar → lam i = 0) ∧
        (∀ l ∈ nonzeroSupport xStar, gam l = 0) ∧ P.gradCombo x lam mu + gam = w := Iff.rfl

/-- Every PAM cone `P.pamCone xStar x α β` is contained in `P.amCone xStar x`. -/
theorem pamCone_subset_amCone (P : CardinalityProgram n m p)
    (xStar x : EuclideanSpace ℝ (Fin n)) (α β : ℝ) :
    P.pamCone xStar x α β ⊆ P.amCone xStar x :=
  fun _ ⟨lam, mu, gam, hlam, hinact, hgam, _, _, _, hw⟩ ↦ ⟨lam, mu, gam, hlam, hinact, hgam, hw⟩

/-- At a feasible point `xStar`, `P.amCone xStar xStar` coincides with `P.pamCone xStar xStar 0 0`.
-/
theorem amCone_self_eq_pamCone_zero {P : CardinalityProgram n m p}
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : P.IsFeasible xStar) :
    P.amCone xStar xStar = P.pamCone xStar xStar 0 0 := by
  refine Subset.antisymm ?_ (P.pamCone_subset_amCone xStar xStar 0 0)
  rintro w ⟨lam, mu, gam, hlam, hinact, hgam, hw⟩
  refine ⟨lam, mu, gam, hlam, hinact, hgam, fun i hi ↦ ?_, fun j _ ↦ ?_, fun l _ ↦ ?_, hw⟩
  · rw [zero_mul] at hi
    have hact : P.ineqCon i xStar = 0 := by by_contra hnot; exact hi.ne' (hinact i hnot)
    simp [hact]
  · simp [(isFeasible_iff P).1 hxStar |>.2.1 j]
  · by_cases hl : l ∈ nonzeroSupport xStar <;>
      [simp [hgam l hl]; simp [mem_zeroSupport_iff.1 (notMem_nonzeroSupport_iff.1 hl)]]

/-- The PAM upper limit `P.pamUpperLimit xStar` is contained in the sequential Painlevé–Kuratowski
upper limit `seqUpperLimit (P.amCone xStar) xStar`. -/
theorem pamUpperLimit_subset_seqUpperLimit_amCone (P : CardinalityProgram n m p)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    P.pamUpperLimit xStar ⊆ seqUpperLimit (P.amCone xStar) xStar :=
  fun _ ⟨xSeq, αSeq, βSeq, wSeq, hx, _, _, _, _, _, _, hw, hmem⟩ ↦ mem_seqUpperLimit_iff.2
    ⟨xSeq, wSeq, hx, hw, fun k ↦ P.pamCone_subset_amCone xStar (xSeq k) (αSeq k) (βSeq k) (hmem k)⟩

/-- CC-AM-regularity constraint qualification at `xStar`: `xStar` is feasible for `P` and
`seqUpperLimit (P.amCone xStar) xStar ⊆ P.amCone xStar xStar`. -/
def IsCCAMRegular (P : CardinalityProgram n m p) (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  P.IsFeasible xStar ∧ seqUpperLimit (P.amCone xStar) xStar ⊆ P.amCone xStar xStar
theorem isCCAMRegular_def (P : CardinalityProgram n m p) (xStar : EuclideanSpace ℝ (Fin n)) :
    P.IsCCAMRegular xStar =
      (P.IsFeasible xStar ∧ seqUpperLimit (P.amCone xStar) xStar ⊆ P.amCone xStar xStar) := rfl
@[simp, grind =] theorem isCCAMRegular_iff (P : CardinalityProgram n m p)
    {xStar : EuclideanSpace ℝ (Fin n)} :
    P.IsCCAMRegular xStar ↔
      P.IsFeasible xStar ∧ seqUpperLimit (P.amCone xStar) xStar ⊆ P.amCone xStar xStar := Iff.rfl

/-- CC-AM-regularity implies CC-PAM-regularity. -/
theorem IsCCAMRegular.isCCPAMRegular {P : CardinalityProgram n m p}
    {xStar : EuclideanSpace ℝ (Fin n)} (h : P.IsCCAMRegular xStar) :
    P.IsCCPAMRegular xStar := by
  rcases (P.isCCAMRegular_iff).1 h with ⟨hxStar, hsub⟩
  exact ⟨hxStar, (P.pamUpperLimit_subset_seqUpperLimit_amCone xStar).trans
    (by rwa [amCone_self_eq_pamCone_zero hxStar] at hsub)⟩

end Regularity

/-! ### 4. Conic Carathéodory Perturbation and Weakest Strict Constraint Qualification -/

section MainTheorem
variable {n m p : ℕ}

/-- For any feasible point `xStar` of a CCOP with $C^1$ inequality and equality constraints,
`P.pamCone xStar xStar 0 0 ⊆ P.pamUpperLimit xStar`. -/
theorem pamCone_zero_subset_pamUpperLimit {P : CardinalityProgram n m p}
    (hg : ∀ i, ContDiff ℝ 1 (P.ineqCon i)) (hh : ∀ j, ContDiff ℝ 1 (P.eqCon j))
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : P.IsFeasible xStar) :
    P.pamCone xStar xStar 0 0 ⊆ P.pamUpperLimit xStar := by
  classical
  rintro w ⟨lam, mu, gam, hlam, hinact, hgam, _, _, _, hw⟩
  obtain ⟨I, J, K, lamHat, muHat, gamHat, hlamHat_nn, ⟨hI_supp, hJ_supp, hK_supp⟩,
    hI_pos, hJ_pos, hK_pos, hcomb_eq, hli⟩ :=
    exists_signed_linearIndependent_subfamily (fun i ↦ ∇ (P.ineqCon i) xStar)
      (fun j ↦ ∇ (P.eqCon j) xStar) lam mu gam hlam
  have hI_act : ∀ i ∈ I, i ∈ P.activeIneq xStar := fun i hiI ↦ by
    by_contra hnot; have h0 := hinact i hnot
    linarith [hI_pos i hiI, show lamHat i * lam i = 0 by rw [h0, mul_zero]]
  have hK_zero : ∀ l ∈ K, xStar l = 0 := fun l hlK ↦ by
    by_contra hne; have h0 := hgam l (mem_nonzeroSupport_iff.2 hne)
    linarith [hK_pos l hlK, show gamHat l * gam l = 0 by rw [h0, mul_zero]]
  have hlamHat_pos : ∀ i ∈ I, 0 < lamHat i := fun i hiI ↦ by
    by_contra hnp; have h0 := le_antisymm (le_of_not_gt hnp) (hlamHat_nn i)
    linarith [hI_pos i hiI, show lamHat i * lam i = 0 by rw [h0, zero_mul]]
  have hmuHat_ne : ∀ j ∈ J, muHat j ≠ 0 := fun j hjJ h0 ↦ by
    linarith [hJ_pos j hjJ, show muHat j * mu j = 0 by rw [h0, zero_mul]]
  have hgamHat_ne : ∀ l ∈ K, gamHat l ≠ 0 := fun l hlK h0 ↦ by
    linarith [hK_pos l hlK, show gamHat l * gam l = 0 by rw [h0, zero_mul]]
  let sI : Fin m → ℝ := fun _ ↦ 1
  let sJ : Fin p → ℝ := fun j ↦ if 0 < muHat j then 1 else -1
  let sK : Fin n → ℝ := fun l ↦ if 0 < gamHat l then 1 else -1
  obtain ⟨d, hdI, hdJ, hdK⟩ := exists_strict_separating_dir_of_linearIndependent
    (fun i ↦ ∇ (P.ineqCon i) xStar) (fun j ↦ ∇ (P.eqCon j) xStar) I J K hli sI sJ sK
  let step : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hstep_pos : ∀ k, 0 < step k := fun _ ↦ by dsimp only [step]; positivity
  let xSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ xStar + step k • d
  have hx_tend : Tendsto xSeq atTop (𝓝 xStar) := by
    simpa only [zero_smul, add_zero] using
      (tendsto_const_nhds (x := xStar)).add (tendsto_one_div_nat_add_one.smul_const d)
  let wSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ P.gradCombo (xSeq k) lamHat muHat + gamHat
  have hw_star : P.gradCombo xStar lamHat muHat + gamHat = w := by
    rw [gradCombo_def, hcomb_eq, ← gradCombo_def, hw]
  have hw_tend : Tendsto wSeq atTop (𝓝 w) := by
    rw [← hw_star]
    exact (((continuous_gradCombo_const hg hh lamHat muHat).tendsto xStar).comp hx_tend).add
      tendsto_const_nhds
  have hevI : ∀ᶠ k in atTop, ∀ i ∈ I, 0 < lamHat i * P.ineqCon i (xSeq k) :=
    eventually_all.2 fun i ↦ if hiI : i ∈ I then by
      have hquot := tendsto_div_step_inner_gradient (d := d)
        ((hg i).differentiable one_ne_zero xStar) (P.mem_activeIneq_iff.1 (hI_act i hiI))
      rw [hdI i hiI] at hquot
      filter_upwards [(tendsto_order.1 hquot).1 (1 / 2) (by norm_num : (1 / 2 : ℝ) < sI i)]
        with k hk _
      exact mul_pos (hlamHat_pos i hiI)
        (by linarith [(lt_div_iff₀ (hstep_pos k)).1 hk, hstep_pos k])
    else Eventually.of_forall fun _ hmem ↦ absurd hmem hiI
  have hevJ : ∀ᶠ k in atTop, ∀ j ∈ J, 0 < muHat j * P.eqCon j (xSeq k) :=
    eventually_all.2 fun j ↦ if hjJ : j ∈ J then by
      have hquot := tendsto_div_step_inner_gradient (d := d)
        ((hh j).differentiable one_ne_zero xStar) (((isFeasible_iff P).1 hxStar).2.1 j)
      rw [hdJ j hjJ] at hquot
      have hprod_lim : Tendsto
          (fun k ↦ muHat j * (P.eqCon j (xSeq k) / step k)) atTop (𝓝 |muHat j|) := by
        have hm := hquot.const_mul (muHat j)
        have heq_lim : muHat j * sJ j = |muHat j| := by
          dsimp only [sJ]; split_ifs with hpos
          · rw [mul_one, abs_of_pos hpos]
          · rw [mul_neg_one, abs_of_neg (lt_of_le_of_ne (le_of_not_gt hpos) (hmuHat_ne j hjJ))]
        rwa [heq_lim] at hm
      have habs_pos : 0 < |muHat j| := abs_pos.2 (hmuHat_ne j hjJ)
      filter_upwards [(tendsto_order.1 hprod_lim).1 (|muHat j| / 2) (half_lt_self habs_pos)]
        with k hk _
      exact (div_pos_iff_of_pos_right (hstep_pos k)).1 (by rw [mul_div_assoc]; linarith)
    else Eventually.of_forall fun _ hmem ↦ absurd hmem hjJ
  have hposK : ∀ k, ∀ l ∈ K, 0 < gamHat l * xSeq k l := fun k l hlK ↦ by
    have hcoord : xSeq k l = step k * sK l := by simp [xSeq, hK_zero l hlK, hdK l hlK]
    rw [hcoord, ← mul_assoc, mul_comm (gamHat l) (step k), mul_assoc]
    refine mul_pos (hstep_pos k) ?_
    dsimp only [sK]; split_ifs with hpos
    · simpa using hpos
    · linarith [lt_of_le_of_ne (le_of_not_gt hpos) (hgamHat_ne l hlK)]
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hevI.and hevJ)
  have hshift : StrictMono (fun k : ℕ ↦ N + k) := fun _ _ hab ↦ Nat.add_lt_add_left hab N
  let pIdx : Fin m ⊕ (Fin p ⊕ Fin n) → Prop :=
    Sum.elim (· ∈ I) (Sum.elim (· ∈ J) (· ∈ K))
  let prodIdx : Fin m ⊕ (Fin p ⊕ Fin n) → ℕ → ℝ :=
    Sum.elim (fun i k ↦ lamHat i * P.ineqCon i (xSeq (N + k)))
      (Sum.elim (fun j k ↦ muHat j * P.eqCon j (xSeq (N + k)))
        (fun l k ↦ gamHat l * xSeq (N + k) l))
  obtain ⟨αSeq, hα_pos, hα_tend, hα_le⟩ := exists_pos_null_lower_bound pIdx prodIdx (by
    rintro (i | j | l) hmem k
    · exact (hN (N + k) (Nat.le_add_right N k)).1 i hmem
    · exact (hN (N + k) (Nat.le_add_right N k)).2 j hmem
    · exact hposK (N + k) l hmem)
  let βSeq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hβ_pos : ∀ k : ℕ, 0 < βSeq k := fun _ ↦ by dsimp only [βSeq]; positivity
  rw [mem_pamUpperLimit_iff_pos_tendsto]
  refine ⟨fun k ↦ xSeq (N + k), αSeq, βSeq, fun k ↦ wSeq (N + k),
    hx_tend.comp hshift.tendsto_atTop, hα_pos, hα_tend, hβ_pos, tendsto_one_div_nat_add_one,
    hw_tend.comp hshift.tendsto_atTop, fun k ↦ ?_⟩
  rw [mem_pamCone_iff]
  have hβpi_pos : 0 < βSeq k * multiplierSupNorm lamHat muHat gamHat :=
    mul_pos (hβ_pos k) (multiplierSupNorm_pos lamHat muHat gamHat)
  refine ⟨lamHat, muHat, gamHat, hlamHat_nn,
    fun i hi ↦ hI_supp i fun hiI ↦ hi (hI_act i hiI),
    fun l hl ↦ hK_supp l fun hlK ↦ (mem_nonzeroSupport_iff.1 hl) (hK_zero l hlK),
    fun i hi ↦ hα_le k (Sum.inl i) (by by_contra hnot; linarith [hβpi_pos, hI_supp i hnot]),
    fun j hj ↦ hα_le k (Sum.inr (Sum.inl j)) (by
      by_contra hnot; have h0 : |muHat j| = 0 := by simp [hJ_supp j hnot]
      linarith [hβpi_pos]),
    fun l hl ↦ hα_le k (Sum.inr (Sum.inr l)) (by
      by_contra hnot; have h0 : |gamHat l| = 0 := by simp [hK_supp l hnot]
      linarith [hβpi_pos]), rfl⟩

/-- Every CC-M-stationary point of a $C^1$ CCOP is CC-PAM-stationary. -/
theorem IsCCMStationary.isCCPAMStationary {P : CardinalityProgram n m p} (hP : P.IsSmooth)
    {xStar : EuclideanSpace ℝ (Fin n)} (h : P.IsCCMStationary xStar) :
    P.IsCCPAMStationary xStar := by
  have hxStar : P.IsFeasible xStar := ((P.isCCMStationary_iff).1 h).1
  rw [isCCPAMStationary_iff_neg_gradient_mem_pamUpperLimit hP.contDiff_obj hxStar]
  exact pamCone_zero_subset_pamUpperLimit hP.contDiff_ineqCon hP.contDiff_eqCon hxStar
    ((isCCMStationary_iff_neg_gradient_mem_pamCone hxStar).1 h)

/-- Under CC-PAM-regularity at `xStar`, every CC-PAM-stationary point of a CCOP with $C^1$ objective
is CC-M-stationary. -/
theorem IsCCPAMStationary.isCCMStationary {P : CardinalityProgram n m p}
    (hf : ContDiff ℝ 1 P.obj) {xStar : EuclideanSpace ℝ (Fin n)}
    (hpam : P.IsCCPAMStationary xStar) (hreg : P.IsCCPAMRegular xStar) :
    P.IsCCMStationary xStar := by
  rcases (P.isCCPAMRegular_iff).1 hreg with ⟨hxStar, hsub⟩
  rw [isCCMStationary_iff_neg_gradient_mem_pamCone hxStar]
  exact hsub ((isCCPAMStationary_iff_neg_gradient_mem_pamUpperLimit hf hxStar).1 hpam)

private lemma pamCone_with_obj_eq (P : CardinalityProgram n m p)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (xStar x : EuclideanSpace ℝ (Fin n)) (α β : ℝ) :
    ({ P with obj := f }).pamCone xStar x α β = P.pamCone xStar x α β := rfl

private lemma pamUpperLimit_with_obj_eq (P : CardinalityProgram n m p)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (xStar : EuclideanSpace ℝ (Fin n)) :
    ({ P with obj := f }).pamUpperLimit xStar = P.pamUpperLimit xStar := rfl

private lemma isFeasible_with_obj_iff (P : CardinalityProgram n m p)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ({ P with obj := f }).IsFeasible x ↔ P.IsFeasible x := Iff.rfl

/-- Weakest strict constraint qualification direction: if `xStar` is feasible for `P` and for every
$C^1$ objective `f : EuclideanSpace ℝ (Fin n) → ℝ`, CC-PAM-stationarity of `xStar` for
`{ P with obj := f }` implies CC-M-stationarity of `xStar` for `{ P with obj := f }`, then `xStar`
satisfies `P.IsCCPAMRegular xStar`. -/
theorem isCCPAMRegular_of_forall_isCCPAMStationary_imp_isCCMStationary
    {P : CardinalityProgram n m p} {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar : P.IsFeasible xStar)
    (himp : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 f →
      ({ P with obj := f }).IsCCPAMStationary xStar →
      ({ P with obj := f }).IsCCMStationary xStar) :
    P.IsCCPAMRegular xStar := by
  refine ⟨hxStar, fun w hw ↦ ?_⟩
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ -⟪w, x⟫_ℝ
  have hf_smooth : ContDiff ℝ 1 f := contDiff_neg_inner_const w
  have hf_grad : ∇ f xStar = -w := (hasGradientAt_neg_inner_const w xStar).gradient
  have hxStar_f : ({ P with obj := f }).IsFeasible xStar :=
    (isFeasible_with_obj_iff P f xStar).2 hxStar
  have hpam_f : ({ P with obj := f }).IsCCPAMStationary xStar := by
    rw [isCCPAMStationary_iff_neg_gradient_mem_pamUpperLimit hf_smooth hxStar_f,
      pamUpperLimit_with_obj_eq, hf_grad, neg_neg]
    exact hw
  have hmem := (isCCMStationary_iff_neg_gradient_mem_pamCone hxStar_f).1
    (himp f hf_smooth hpam_f)
  rwa [pamCone_with_obj_eq, hf_grad, neg_neg] at hmem

/-- Equivalence characterizing `IsCCPAMRegular` as the weakest strict constraint qualification
converting CC-PAM-stationarity into CC-M-stationarity across all $C^1$ objectives. -/
theorem isCCPAMRegular_iff_forall_isCCPAMStationary_imp_isCCMStationary
    {P : CardinalityProgram n m p} {xStar : EuclideanSpace ℝ (Fin n)} :
    P.IsCCPAMRegular xStar ↔
      P.IsFeasible xStar ∧
      ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 f →
        ({ P with obj := f }).IsCCPAMStationary xStar →
        ({ P with obj := f }).IsCCMStationary xStar := by
  constructor
  · intro hreg
    rcases (P.isCCPAMRegular_iff).1 hreg with ⟨hxStar, hsub⟩
    refine ⟨hxStar, fun f hf hpam ↦ hpam.isCCMStationary hf ?_⟩
    exact ⟨(isFeasible_with_obj_iff P f xStar).2 hxStar, by
      rwa [pamUpperLimit_with_obj_eq, pamCone_with_obj_eq]⟩
  · rintro ⟨hxStar, himp⟩
    exact isCCPAMRegular_of_forall_isCCPAMStationary_imp_isCCMStationary hxStar himp

end MainTheorem

end CardinalityProgram

/-! ### 5. Concrete Strict Separation Between CC-PAM-Regularity and CC-AM-Regularity -/

section SeparationBenchmark

private lemma exam1Program_isFeasible_testPoint' (a : ℝ) :
    exam1Program.IsFeasible (exam1TestPoint a) := by
  rw [CardinalityProgram.isFeasible_iff]
  refine ⟨fun _ ↦ by simp, fun j ↦ Fin.elim0 j, ?_⟩
  have hcard : 1 ≤ (zeroSupport (exam1TestPoint a)).card := Finset.card_pos.2 ⟨2, by simp⟩
  have hpart := card_zeroSupport_add_l0Card (exam1TestPoint a)
  simp only [exam1Program_sparsityBound]; omega

private lemma gradient_exam1_ineq' (i : Fin 1) (x : EuclideanSpace ℝ (Fin 3)) :
    ∇ (exam1Program.ineqCon i) x = x 2 • basisVec 0 + x 0 • basisVec 2 := by
  refine (hasGradientAt_iff_hasFDerivAt.2 ?_).gradient
  refine (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := x)).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt (x := x))).congr_fderiv ?_
  ext v; change x 0 * v 2 + x 2 * v 0 = ⟪x 2 • basisVec 0 + x 0 • basisVec 2, v⟫_ℝ
  simp only [inner_add_left, inner_smul_left, inner_basisVec_left, RCLike.conj_to_real]; ring

private lemma exam1_gradCombo_add_apply (x : EuclideanSpace ℝ (Fin 3))
    (lam : EuclideanSpace ℝ (Fin 1)) (mu : EuclideanSpace ℝ (Fin 0))
    (gam : EuclideanSpace ℝ (Fin 3)) :
    exam1Program.gradCombo x lam mu + gam =
      WithLp.toLp 2 ![lam 0 * x 2 + gam 0, gam 1, lam 0 * x 0 + gam 2] := by
  rw [CardinalityProgram.gradCombo_def, Fintype.sum_unique, Fintype.sum_empty, add_zero,
    gradient_exam1_ineq']
  ext l; fin_cases l <;> simp

private lemma tendsto_atTop_of_mul_abs_tendsto_pos {lamSeq ySeq : ℕ → ℝ} {c : ℝ}
    (hprod : Tendsto (fun k ↦ lamSeq k * |ySeq k|) atTop (𝓝 c)) (hc : 0 < c)
    (hy : Tendsto ySeq atTop (𝓝 0)) : Tendsto lamSeq atTop atTop := by
  rw [tendsto_atTop]; intro B
  let M : ℝ := max B 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  have habs_y : Tendsto (fun k ↦ |ySeq k|) atTop (𝓝 0) := by simpa only [abs_zero] using hy.abs
  filter_upwards [(tendsto_order.1 hprod).1 (c / 2) (half_lt_self hc),
    (tendsto_order.1 habs_y).2 (c / (2 * M)) (div_pos hc (by positivity))] with k hp hlt
  have hy_pos : 0 < |ySeq k| := by
    by_contra hnp; have h0 := le_antisymm (le_of_not_gt hnp) (abs_nonneg _)
    linarith [show lamSeq k * |ySeq k| = 0 by rw [h0, mul_zero]]
  have hmul : M * |ySeq k| < c / 2 := by
    simpa [show M * (c / (2 * M)) = c / 2 by field_simp [hM_pos.ne']] using
      mul_lt_mul_of_pos_left hlt hM_pos
  exact (le_max_left B 1).trans (lt_of_mul_lt_mul_right (hmul.trans hp) hy_pos.le).le

private lemma exam1Program_pamUpperLimit_coord_zero {a : ℝ} (ha : 0 < a)
    {w : EuclideanSpace ℝ (Fin 3)} (hw : w ∈ exam1Program.pamUpperLimit (exam1TestPoint a)) :
    w 0 = 0 := by
  by_contra hw0_ne
  obtain ⟨xSeq, αSeq, βSeq, wSeq, hx_tend, hα_pos, _, _, _, _, hβ_tend, hw_tend, hcone⟩ :=
    (exam1Program.mem_pamUpperLimit_iff).1 hw
  choose lamSeq muSeq gamSeq hlam_nn _ hgam_supp hI _ hK hw_eq using
    fun k ↦ (exam1Program.mem_pamCone_iff).1 (hcone k)
  have hgam0 : ∀ k, gamSeq k 0 = 0 := fun k ↦
    hgam_supp k 0 (mem_nonzeroSupport_iff.2 (by simp [ha.ne']))
  have hgam1 : ∀ k, gamSeq k 1 = 0 := fun k ↦
    hgam_supp k 1 (mem_nonzeroSupport_iff.2 (by simp))
  have hx0_tend : Tendsto (fun k ↦ xSeq k 0) atTop (𝓝 a) :=
    ((EuclideanSpace.proj (0 : Fin 3)).continuous.tendsto (exam1TestPoint a)).comp hx_tend
  have hx2_tend : Tendsto (fun k ↦ xSeq k 2) atTop (𝓝 0) :=
    ((EuclideanSpace.proj (2 : Fin 3)).continuous.tendsto (exam1TestPoint a)).comp hx_tend
  have hw0_tend : Tendsto (fun k ↦ wSeq k 0) atTop (𝓝 (w 0)) :=
    ((EuclideanSpace.proj (0 : Fin 3)).continuous.tendsto w).comp hw_tend
  have hw2_tend : Tendsto (fun k ↦ wSeq k 2) atTop (𝓝 (w 2)) :=
    ((EuclideanSpace.proj (2 : Fin 3)).continuous.tendsto w).comp hw_tend
  have hw0_eq : ∀ k, wSeq k 0 = lamSeq k 0 * xSeq k 2 := fun k ↦ by
    have h := congr_arg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0)
      (exam1_gradCombo_add_apply (xSeq k) (lamSeq k) (muSeq k) (gamSeq k))
    rw [hw_eq k] at h; simpa [hgam0 k] using h
  have hw2_eq : ∀ k, wSeq k 2 = lamSeq k 0 * xSeq k 0 + gamSeq k 2 := fun k ↦ by
    have h := congr_arg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2)
      (exam1_gradCombo_add_apply (xSeq k) (lamSeq k) (muSeq k) (gamSeq k))
    rw [hw_eq k] at h; simpa using h
  have habs_prod : Tendsto (fun k ↦ lamSeq k 0 * |xSeq k 2|) atTop (𝓝 |w 0|) :=
    ((continuous_abs.tendsto (w 0)).comp hw0_tend).congr fun k ↦ by
      dsimp only [Function.comp_apply]; rw [hw0_eq k, abs_mul, abs_of_nonneg (hlam_nn k 0)]
  have hlam_atTop := tendsto_atTop_of_mul_abs_tendsto_pos habs_prod (abs_pos.2 hw0_ne) hx2_tend
  have hratio_gam : Tendsto (fun k ↦ gamSeq k 2 / lamSeq k 0) atTop (𝓝 (-a)) := by
    have hlim := ((hw2_tend.mul (tendsto_inv_atTop_zero.comp hlam_atTop)).sub hx0_tend)
    rw [mul_zero, zero_sub] at hlim
    refine hlim.congr' (((tendsto_atTop.1 hlam_atTop) 1).mono fun k hk1 ↦ ?_)
    have hg : gamSeq k 2 = wSeq k 2 - lamSeq k 0 * xSeq k 0 := by linarith [hw2_eq k]
    dsimp only [Function.comp_apply]
    rw [hg, sub_div, mul_div_cancel_left₀ _ (by linarith), div_eq_mul_inv]
  have habs_ratio : Tendsto (fun k ↦ |gamSeq k 2| / lamSeq k 0) atTop (𝓝 a) := by
    have hlim := (continuous_abs.tendsto (-a)).comp hratio_gam
    rw [abs_neg, abs_of_pos ha] at hlim
    refine hlim.congr' (((tendsto_atTop.1 hlam_atTop) 1).mono fun k hk1 ↦ ?_)
    change |gamSeq k 2 / lamSeq k 0| = |gamSeq k 2| / lamSeq k 0
    rw [abs_div, abs_of_pos (by linarith : 0 < lamSeq k 0)]
  let bMax : ℝ := (3 / 2) * max 1 a
  have hbMax_gt : a < bMax := by
    dsimp only [bMax]; linarith [le_max_right (1 : ℝ) a, le_max_left (1 : ℝ) a]
  have hbMax_pos : 0 < bMax := ha.trans hbMax_gt
  let ε0 : ℝ := min (3 * a / 4) 1 / (2 * bMax)
  have hε0_pos : 0 < ε0 := div_pos (lt_min (by positivity) zero_lt_one) (by positivity)
  have hev_false : ∀ᶠ (_ : ℕ) in atTop, False := by
    filter_upwards [(tendsto_order.1 hβ_tend).2 ε0 hε0_pos, (tendsto_atTop.1 hlam_atTop) 1,
      (tendsto_order.1 habs_ratio).1 (3 * a / 4) (by linarith),
      (tendsto_order.1 habs_ratio).2 bMax hbMax_gt,
      (tendsto_order.1 hratio_gam).2 0 (neg_lt_zero.2 ha),
      (tendsto_order.1 hx0_tend).1 (a / 2) (half_lt_self ha)]
      with k hβ_lt hk1 hgt_ratio hlt_ratio hratio_neg hx0_pos
    have hlam_pos : 0 < lamSeq k 0 := by linarith
    have habs_gt : (3 * a / 4) * lamSeq k 0 < |gamSeq k 2| := (lt_div_iff₀ hlam_pos).1 hgt_ratio
    have habs_lt : |gamSeq k 2| < bMax * lamSeq k 0 := (div_lt_iff₀ hlam_pos).1 hlt_ratio
    have hpi_le : multiplierSupNorm (lamSeq k) (muSeq k) (gamSeq k) ≤ bMax * lamSeq k 0 := by
      refine multiplierSupNorm_le_iff.2 ⟨by dsimp only [bMax]; nlinarith [le_max_left (1 : ℝ) a],
        fun i ↦ ?_, fun j ↦ Fin.elim0 j, fun l ↦ ?_⟩
      · rw [Fin.eq_zero i, abs_of_pos hlam_pos]
        dsimp only [bMax]; nlinarith [le_max_left (1 : ℝ) a]
      · fin_cases l
        · change |gamSeq k 0| ≤ _; rw [hgam0 k, abs_zero]; positivity
        · change |gamSeq k 1| ≤ _; rw [hgam1 k, abs_zero]; positivity
        · exact habs_lt.le
    have hβpi_lt : βSeq k * multiplierSupNorm (lamSeq k) (muSeq k) (gamSeq k) <
        min (3 * a / 4) 1 * lamSeq k 0 := by
      have h1 := lt_of_lt_of_le (mul_lt_mul_of_pos_right hβ_lt
        (multiplierSupNorm_pos (lamSeq k) (muSeq k) (gamSeq k)))
        (mul_le_mul_of_nonneg_left hpi_le hε0_pos.le)
      have h2 : ε0 * (bMax * lamSeq k 0) = (min (3 * a / 4) 1 / 2) * lamSeq k 0 := by
        dsimp only [ε0]; have := hbMax_pos.ne'; field_simp
      nlinarith [lt_min (by positivity : 0 < 3 * a / 4) zero_lt_one]
    have hg_prod_pos : 0 < lamSeq k 0 * (xSeq k 0 * xSeq k 2) := by
      simpa using (hα_pos k).trans_le
        (hI k 0 (hβpi_lt.trans_le (mul_le_of_le_one_left hlam_pos.le (min_le_right _ _))))
    have hgam_prod_pos : 0 < gamSeq k 2 * xSeq k 2 := (hα_pos k).trans_le (hK k 2
      ((hβpi_lt.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hlam_pos.le)).trans habs_gt))
    have hx2_pos : 0 < xSeq k 2 := by
      by_contra hx2_np
      linarith [mul_nonpos_of_nonneg_of_nonpos hlam_pos.le
        (mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ xSeq k 0) (le_of_not_gt hx2_np))]
    have hgam2_neg : gamSeq k 2 < 0 := by
      by_contra hgam2_nn; linarith [div_nonneg (le_of_not_gt hgam2_nn) hlam_pos.le]
    linarith [mul_neg_of_neg_of_pos hgam2_neg hx2_pos]
  exact (eventually_atTop.1 hev_false).choose_spec _ le_rfl

/-- For every `a > 0`, `exam1TestPoint a = (a, 1, 0)` satisfies `exam1Program.IsCCPAMRegular`:
any vector in `exam1Program.pamUpperLimit (exam1TestPoint a)` has the form `(0, 0, c)`, which lies
in `exam1Program.pamCone (exam1TestPoint a) (exam1TestPoint a) 0 0` via `lam = 0` and
`gam = (0, 0, c)`. -/
theorem exam1Program_isCCPAMRegular_testPoint {a : ℝ} (ha : 0 < a) :
    exam1Program.IsCCPAMRegular (exam1TestPoint a) := by
  refine ⟨exam1Program_isFeasible_testPoint' a, fun w hw ↦ ?_⟩
  have hw0 : w 0 = 0 := exam1Program_pamUpperLimit_coord_zero ha hw
  obtain ⟨xSeq, _, _, wSeq, _, _, _, _, _, _, _, hw_tend, hcone⟩ :=
    (exam1Program.mem_pamUpperLimit_iff).1 hw
  have hw1_seq : ∀ k, wSeq k 1 = 0 := fun k ↦ by
    obtain ⟨lam, mu, gam, _, _, hgam, _, _, _, hweq⟩ :=
      (exam1Program.mem_pamCone_iff).1 (hcone k)
    have h1 := congr_arg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 1)
      (exam1_gradCombo_add_apply (xSeq k) lam mu gam)
    rw [hweq] at h1
    simpa [hgam 1 (mem_nonzeroSupport_iff.2 (by simp))] using h1
  have hw1 : w 1 = 0 := tendsto_nhds_unique
    (((EuclideanSpace.proj (1 : Fin 3)).continuous.tendsto w).comp hw_tend)
    ((tendsto_const_nhds (x := (0 : ℝ))).congr fun k ↦ (hw1_seq k).symm)
  rw [CardinalityProgram.mem_pamCone_iff]
  refine ⟨0, 0, WithLp.toLp 2 ![0, 0, w 2], fun _ ↦ le_rfl, fun _ _ ↦ rfl,
    fun l hl ↦ ?_, fun _ hi ↦ absurd hi (by simp), fun j ↦ Fin.elim0 j,
    fun l _ ↦ ?_, ?_⟩
  · rw [mem_nonzeroSupport_iff] at hl
    fin_cases l <;> [rfl; rfl; exact absurd (by simp : exam1TestPoint a 2 = 0) hl]
  · fin_cases l <;> simp
  · rw [exam1_gradCombo_add_apply]; ext l; fin_cases l <;> simp [hw0, hw1]

/-- The global minimizer `exam1OptPoint = (1, 1, 0)` of `exam1Program` satisfies
`exam1Program.IsCCPAMRegular`. -/
theorem exam1Program_isCCPAMRegular_optPoint :
    exam1Program.IsCCPAMRegular exam1OptPoint := by
  have heq : exam1OptPoint = exam1TestPoint 1 := by ext l; fin_cases l <;> simp
  rw [heq]
  exact exam1Program_isCCPAMRegular_testPoint zero_lt_one

/-- For every `a ∈ (0, 1)`, `exam1TestPoint a = (a, 1, 0)` fails `exam1Program.IsCCAMRegular`:
`basisVec 0 = (1, 0, 0)` belongs to `seqUpperLimit (exam1Program.amCone (exam1TestPoint a))
(exam1TestPoint a)` via `x^k = (a, 1, 1 / (k + 1))`, `lam^k = k + 1`, and
`gam^k = (0, 0, -(k + 1) * a)`, whereas every vector in
`exam1Program.amCone (exam1TestPoint a) (exam1TestPoint a)` has vanishing `0`-th coordinate. -/
theorem not_exam1Program_isCCAMRegular_testPoint {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    ¬ exam1Program.IsCCAMRegular (exam1TestPoint a) := by
  rcases ha with ⟨ha0, _⟩
  rw [CardinalityProgram.isCCAMRegular_iff]
  rintro ⟨_, hsub⟩
  let xSeq : ℕ → EuclideanSpace ℝ (Fin 3) :=
    fun k ↦ WithLp.toLp 2 ![a, 1, 1 / ((k : ℝ) + 1)]
  have hx_tend : Tendsto xSeq atTop (𝓝 (exam1TestPoint a)) :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).tendsto _).comp
      (tendsto_pi_nhds.2 fun l ↦ by
        fin_cases l <;> [exact tendsto_const_nhds; exact tendsto_const_nhds;
          exact tendsto_one_div_nat_add_one])
  have hmem_lim : basisVec (0 : Fin 3) ∈
      seqUpperLimit (exam1Program.amCone (exam1TestPoint a)) (exam1TestPoint a) := by
    refine mem_seqUpperLimit_iff.2
      ⟨xSeq, fun _ ↦ basisVec 0, hx_tend, tendsto_const_nhds, fun k ↦ ?_⟩
    rw [CardinalityProgram.mem_amCone_iff]
    refine ⟨WithLp.toLp 2 fun _ ↦ (k : ℝ) + 1, 0,
      WithLp.toLp 2 ![0, 0, -(((k : ℝ) + 1) * a)], fun _ ↦ by positivity,
      fun i hi ↦ by
        fin_cases i
        exact absurd (by simp : (0 : Fin 1) ∈ exam1Program.activeIneq (exam1TestPoint a)) hi,
      fun l hl ↦ by
        rw [mem_nonzeroSupport_iff] at hl
        fin_cases l <;> [rfl; rfl; exact absurd (by simp : exam1TestPoint a 2 = 0) hl], ?_⟩
    rw [exam1_gradCombo_add_apply]
    have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
    ext l; fin_cases l
    · change ((k : ℝ) + 1) * (1 / ((k : ℝ) + 1)) + 0 = 1; rw [add_zero, mul_one_div_cancel hk_ne]
    · simp
    · change ((k : ℝ) + 1) * a + -(((k : ℝ) + 1) * a) = 0; ring
  obtain ⟨lam, mu, gam, _, _, hgam, hweq⟩ :=
    (exam1Program.mem_amCone_iff).1 (hsub hmem_lim)
  have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0)
    (exam1_gradCombo_add_apply (exam1TestPoint a) lam mu gam)
  rw [hweq] at h0
  have hg0 : gam 0 = 0 := hgam 0 (mem_nonzeroSupport_iff.2 (by simp [ha0.ne']))
  simp [hg0] at h0

/-- Existence of a $C^1$ cardinality-constrained optimization problem and a feasible point that
satisfies `IsCCPAMRegular` but NOT `IsCCAMRegular`. -/
theorem exists_isCCPAMRegular_not_isCCAMRegular :
    ∃ (P : CardinalityProgram 3 1 0) (xStar : EuclideanSpace ℝ (Fin 3)),
      P.IsSmooth ∧ P.IsCCPAMRegular xStar ∧ ¬ P.IsCCAMRegular xStar :=
  ⟨exam1Program, exam1TestPoint (1 / 2), exam1Program_isSmooth,
    exam1Program_isCCPAMRegular_testPoint (by norm_num),
    not_exam1Program_isCCAMRegular_testPoint (by norm_num)⟩

end SeparationBenchmark

end Papers.arxiv_2110_01220
