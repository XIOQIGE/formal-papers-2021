module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Projesh Nath Choudhury, "Characterizing
   total positivity: single vector tests via Linear Complementarity, sign non-reversal, and
   variation diminution", arXiv:2103.05624, https://arxiv.org/abs/2103.05624 (published in
   Bull. London Math. Soc., 2022, DOI: https://doi.org/10.1112/blms.12601). Original paper
   copyright (c) 2021-2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SignRegularity.SignVariations
public import PaperLib.Analysis.TotalPositivity.KarlinKernel
public import PaperLib.Analysis.TotalPositivity.SignNonReversal
public import PaperLib.Analysis.TotalPositivity.OrderVariationDiminishing
public import PaperLib.Optimization.Complementarity.Basic

/-!
# Test Vectors From Non-Alternating Open Orthants Do Not Characterize Total Positivity

Formalization of Section 5 of Choudhury, "Characterizing total positivity: single vector tests via
Linear Complementarity, sign non-reversal, and variation diminution" (`arXiv:2103.05624`), proved
under standard Lean axioms.

Every `r × r` matrix that is `TP_{r-1}` (respectively `TN_{r-1}`) already satisfies strict
variation diminution and strict sign non-reversal (respectively weak variation diminution and
non-strict sign non-reversal) at every vector in any open orthant outside the strictly alternating
open bi-orthant `Matrix.altSignOrthant r`. Together with Karlin–Khare `TP_{r-1}` matrices of
negative determinant, this shows that non-alternating open orthants cannot characterize total
positivity or total nonnegativity via variation diminution, sign non-reversal, or the LCP.

## Main declarations

* Non-alternating open orthants and sign-change bound:
  `Papers.arxiv_2103_05624.otherOpenOrthants` (`_def`, `mem_otherOpenOrthants_iff`,
  `otherOpenOrthants_nonempty`),
  `Papers.arxiv_2103_05624.not_mem_altSignOrthant_iff_exists_consecutive_same_sign`,
  `Papers.arxiv_2103_05624.mem_otherOpenOrthants_iff_exists_consecutive_same_sign`,
  `Papers.arxiv_2103_05624.weakSignChanges_lt_sub_one_of_consecutive_mul_pos`.
* Order-bounded sign non-reversal:
  `Papers.arxiv_2103_05624.exists_mul_mulVec_pos_of_isTotallyPositiveOfOrder_weakSignChanges_lt`,
  `Papers.arxiv_2103_05624.exists_mul_mulVec_nonneg_of_isTotallyNonnegOfOrder_weakSignChanges_lt`.
* `TP_{r-1}` on non-alternating open orthants:
  `Papers.arxiv_2103_05624.isTotallyPositiveOfOrder_pred_vd_and_snr_of_not_altSign`,
  `Papers.arxiv_2103_05624.isTotallyPositiveOfOrder_pred_vd_and_snr_of_consecutive_same_sign`,
  `Papers.arxiv_2103_05624.hasSignNonReversalOn_otherOpenOrthants_of_tp_pred`.
* Karlin–Khare `TP_{n-1}` non-`TN_n` family:
  `Papers.arxiv_2103_05624.karlinExample_isTotallyPositiveOfOrder_pred_and_det_neg`,
  `Papers.arxiv_2103_05624.karlinExample_khare_threshold`.
* `TN_{r-1}` on non-alternating open orthants and non-characterization:
  `Papers.arxiv_2103_05624.isTotallyNonnegOfOrder_pred_vd_and_snr_of_not_altSign`,
  `Papers.arxiv_2103_05624.hasNonStrictSignNonReversalOn_otherOpenOrthants_of_tn_pred`,
  `Papers.arxiv_2103_05624.otherOrthants_cannot_characterize_tp_or_tn`.
* Linear complementarity exclusion for `TP_{r-1}` and non-characterization:
  `Papers.arxiv_2103_05624.not_exists_lcp_disjoint_consecutive_pos_of_isTotallyPositiveOfOrder`,
  `Papers.arxiv_2103_05624.otherOrthants_cannot_characterize_tp_via_lcp`.
* Sharpness witnesses: `Papers.arxiv_2103_05624.altSignOrthant_sharpness_finTwo`,
  `Papers.arxiv_2103_05624.lcp_disjoint_consecutive_pos_sharpness_finThree`.

## Source correspondence

* Choudhury (`arXiv:2103.05624`, Section 5):
  - Theorem 5.1 (``) ->
    `Papers.arxiv_2103_05624.isTotallyPositiveOfOrder_pred_vd_and_snr_of_not_altSign`,
    `Papers.arxiv_2103_05624.isTotallyPositiveOfOrder_pred_vd_and_snr_of_consecutive_same_sign`,
    `Papers.arxiv_2103_05624.hasSignNonReversalOn_otherOpenOrthants_of_tp_pred`.
  - Example 5.2 (``, eq. ``) -> `Real.karlinOmega`,
    `Matrix.karlinOmegaMatrix`,
    `Papers.arxiv_2103_05624.karlinExample_isTotallyPositiveOfOrder_pred_and_det_neg`,
    `Papers.arxiv_2103_05624.karlinExample_khare_threshold`.
  - Theorem 5.3 (``) ->
    `Papers.arxiv_2103_05624.isTotallyNonnegOfOrder_pred_vd_and_snr_of_not_altSign`,
    `Papers.arxiv_2103_05624.hasNonStrictSignNonReversalOn_otherOpenOrthants_of_tn_pred`.
  - Theorem 5.4 (``, Whitney density) -> proved in
    `PaperLib.Analysis.TotalPositivity.OrderVariationDiminishing`
    (`Matrix.dense_isTotallyPositiveOfOrder`, `Matrix.exists_tendsto_isTotallyPositiveOfOrder`).
  - Lemma 5.5 (``, Pinkus duality & semicontinuity) -> proved in
    `PaperLib.Analysis.TotalPositivity.OrderVariationDiminishing`
    (`Matrix.strongSignChanges_add_weakSignChanges_altSign`) and
    `PaperLib.Analysis.SignRegularity.SignVariations`
    (`Matrix.weakSignChanges_le_liminf`, `Matrix.limsup_strongSignChanges_le`).
  - Proposition 5.6 (and TP non-characterization remark) ->
    `Papers.arxiv_2103_05624.otherOrthants_cannot_characterize_tp_or_tn`.
  - Proposition 5.7 & LCP non-characterization corollary ->
    `Papers.arxiv_2103_05624.not_exists_lcp_disjoint_consecutive_pos_of_isTotallyPositiveOfOrder`
    (established for arbitrary `q : Fin r → ℝ`, hence in particular for all `q < 0`),
    `Papers.arxiv_2103_05624.otherOrthants_cannot_characterize_tp_via_lcp`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_05624

open Matrix
open scoped Matrix BigOperators Topology

/-! ### 1. Non-alternating open orthants, sign-change bound, and order-bounded sign non-reversal -/

section OtherOrthantsCore

/-- The union of all open orthants in `Fin r → ℝ` apart from `Matrix.altSignOrthant r`. -/
def otherOpenOrthants (r : ℕ) : Set (Fin r → ℝ) :=
  {x | (∀ i, x i ≠ 0) ∧ x ∉ altSignOrthant r}

theorem otherOpenOrthants_def (r : ℕ) :
    otherOpenOrthants r = {x : Fin r → ℝ | (∀ i, x i ≠ 0) ∧ x ∉ altSignOrthant r} := rfl

@[simp, grind =]
theorem mem_otherOpenOrthants_iff {r : ℕ} {x : Fin r → ℝ} :
    x ∈ otherOpenOrthants r ↔ (∀ i, x i ≠ 0) ∧ x ∉ altSignOrthant r := Iff.rfl

/-- A vector with all nonzero coordinates lies outside `Matrix.altSignOrthant r` if and only if
some two consecutive coordinates have the same sign. -/
theorem not_mem_altSignOrthant_iff_exists_consecutive_same_sign {r : ℕ} {x : Fin r → ℝ}
    (hx : ∀ i, x i ≠ 0) :
    x ∉ altSignOrthant r ↔ ∃ i j : Fin r, i.1 + 1 = j.1 ∧ 0 < x i * x j := by
  rw [mem_altSignOrthant_iff]; push Not
  refine ⟨fun h ↦ ?_, fun ⟨i, j, hij, hpos⟩ _ ↦ ⟨i, j, hij, hpos.le⟩⟩
  obtain ⟨i, j, hij, hge⟩ := h hx
  exact ⟨i, j, hij, lt_of_le_of_ne hge (mul_ne_zero (hx i) (hx j)).symm⟩

/-- Membership in `Papers.arxiv_2103_05624.otherOpenOrthants r` is equivalent to having all
coordinates nonzero and some two consecutive coordinates of the same sign. -/
theorem mem_otherOpenOrthants_iff_exists_consecutive_same_sign {r : ℕ} {x : Fin r → ℝ} :
    x ∈ otherOpenOrthants r ↔
      (∀ i, x i ≠ 0) ∧ ∃ i j : Fin r, i.1 + 1 = j.1 ∧ 0 < x i * x j :=
  ⟨fun ⟨hx, hnot⟩ ↦ ⟨hx, (not_mem_altSignOrthant_iff_exists_consecutive_same_sign hx).mp hnot⟩,
    fun ⟨hx, hcons⟩ ↦ ⟨hx, (not_mem_altSignOrthant_iff_exists_consecutive_same_sign hx).mpr hcons⟩⟩

/-- For `r ≥ 2`, `Papers.arxiv_2103_05624.otherOpenOrthants r` is nonempty (witnessed by the
all-ones vector). -/
theorem otherOpenOrthants_nonempty {r : ℕ} (hr : 2 ≤ r) : (otherOpenOrthants r).Nonempty :=
  ⟨fun _ ↦ (1 : ℝ), mem_otherOpenOrthants_iff_exists_consecutive_same_sign.mpr
    ⟨fun _ ↦ one_ne_zero, ⟨⟨0, by omega⟩, ⟨1, by omega⟩, rfl, by norm_num⟩⟩⟩

private lemma neg_one_pow_mul_self_eq_one (n : ℕ) : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

private lemma ne_zero_of_consecutive_mul_pos {r : ℕ} {x : Fin r → ℝ}
    (hcons : ∃ i j : Fin r, i.1 + 1 = j.1 ∧ 0 < x i * x j) : x ≠ 0 := by
  rcases hcons with ⟨i, _, _, hpos⟩
  exact fun h0 ↦ by rw [h0] at hpos; simp at hpos

private lemma strictMono_fin_self_eq_id {r : ℕ} {f : Fin r → Fin r} (hf : StrictMono f) :
    f = id := by
  have hle : ∀ (g : Fin r → Fin r), StrictMono g → ∀ k (hk : k < r), k ≤ (g ⟨k, hk⟩).1 := by
    intro g hg k; induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk; have h1 := ih (Nat.lt_of_succ_lt hk)
      have h2 : (g ⟨k, Nat.lt_of_succ_lt hk⟩).1 < (g ⟨k + 1, hk⟩).1 := hg (Nat.lt_succ_self k)
      omega
  have hg : StrictMono (fun u : Fin r ↦ Fin.rev (f (Fin.rev u))) :=
    fun _ _ h ↦ Fin.rev_lt_rev.mpr (hf (Fin.rev_lt_rev.mpr h))
  ext t
  have h1 : t.1 ≤ (f t).1 := hle f hf t.1 t.2
  have h2 : (Fin.rev t).1 ≤ (Fin.rev (f (Fin.rev (Fin.rev t)))).1 :=
    hle _ hg (Fin.rev t).1 (Fin.rev t).2
  rw [Fin.rev_rev, Fin.val_rev, Fin.val_rev] at h2
  have ht := t.2; have hft := (f t).2; dsimp only [id_eq]; omega

/-- If `x : Fin r → ℝ` has two consecutive coordinates of the same strict sign (regardless of
whether other coordinates vanish), then `weakSignChanges x < r - 1`. -/
theorem weakSignChanges_lt_sub_one_of_consecutive_mul_pos {r : ℕ} {x : Fin r → ℝ}
    (hcons : ∃ i j : Fin r, i.1 + 1 = j.1 ∧ 0 < x i * x j) :
    weakSignChanges x < r - 1 := by
  have hx_ne := ne_zero_of_consecutive_mul_pos hcons
  obtain ⟨i, j, hij, hpos⟩ := hcons
  have hr2 : 2 ≤ r := by have := j.2; omega
  by_contra hge; push Not at hge
  obtain ⟨idx, θ, hidx, halt⟩ := (le_weakSignChanges_iff_exists_strictMono hx_ne (r - 1)).mp hge
  have hlen : r - 1 + 1 = r := by omega
  have hidx_eq : ∀ t : Fin r, idx (Fin.cast hlen.symm t) = t := fun t ↦
    congrFun (strictMono_fin_self_eq_id (f := fun u ↦ idx (Fin.cast hlen.symm u))
      fun _ _ hab ↦ hidx (by exact hab)) t
  have hi := halt (Fin.cast hlen.symm i); have hj := halt (Fin.cast hlen.symm j)
  rw [Fin.val_cast, hidx_eq i] at hi; rw [Fin.val_cast, hidx_eq j] at hj
  have hprod := mul_pos hi hj
  have hθ_sq : (θ : ℝ) * (θ : ℝ) = 1 := by
    rcases Int.units_eq_one_or θ with rfl | rfl <;> norm_num
  have hpow : (-1 : ℝ) ^ i.1 * (-1 : ℝ) ^ j.1 = -1 := by
    rw [← hij, pow_add, pow_one, ← mul_assoc, neg_one_pow_mul_self_eq_one, one_mul]
  have hre : ((θ : ℝ) * (-1 : ℝ) ^ i.1 * x i) * ((θ : ℝ) * (-1 : ℝ) ^ j.1 * x j) =
      ((θ : ℝ) * (θ : ℝ)) * ((-1 : ℝ) ^ i.1 * (-1 : ℝ) ^ j.1) * (x i * x j) := by ring
  rw [hre, hθ_sq, hpow] at hprod; linarith

/-- **Order-bounded strict sign non-reversal**: if `A : Matrix (Fin r) (Fin r) ℝ` is totally
positive of order `k`, `x ≠ 0`, and `weakSignChanges x < k`, then `A` does not reverse the sign
of `x` (`∃ i, 0 < x i * (A *ᵥ x) i`). -/
theorem exists_mul_mulVec_pos_of_isTotallyPositiveOfOrder_weakSignChanges_lt {r k : ℕ}
    {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.IsTotallyPositiveOfOrder k) {x : Fin r → ℝ}
    (hx : x ≠ 0) (hlt : weakSignChanges x < k) :
    ∃ i : Fin r, 0 < x i * (A *ᵥ x) i := by
  obtain ⟨B, hB, hAx⟩ := exists_mulVec_eq_isTotallyPositive_altVec hx
    (hA.mono (Nat.succ_le_of_lt hlt))
  obtain ⟨idx, θ, hidx, halt⟩ :=
    (le_weakSignChanges_iff_exists_strictMono hx (weakSignChanges x)).mp le_rfl
  have hθ_sign : SignType.sign (θ : ℤ) = firstNonzeroSign x :=
    sign_eq_firstNonzeroSign_of_weakSignChanges_eq rfl hidx halt
  have hθ_eq : (θ : ℝ) = (firstNonzeroSign x : ℝ) := by
    rw [← hθ_sign]; rcases Int.units_eq_one_or θ with rfl | rfl <;> simp
  let M : Matrix (Fin (weakSignChanges x + 1)) (Fin (weakSignChanges x + 1)) ℝ :=
    B.submatrix idx id
  have hM_snr : M.HasSignNonReversalOn Set.univ :=
    (isPMatrix_iff_hasSignNonReversalOn_univ M).mp (hB.submatrix hidx strictMono_id).isPMatrix
  let v : Fin (weakSignChanges x + 1) → ℝ := (θ : ℝ) • altVec (weakSignChanges x + 1)
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have h := congrFun h0 0
    simp only [v, Pi.smul_apply, smul_eq_mul, altVec_apply, Fin.val_zero, pow_zero, mul_one,
      Pi.zero_apply] at h
    rcases Int.units_eq_one_or θ with rfl | rfl <;> norm_num at h
  obtain ⟨t, ht⟩ := hM_snr v (Set.mem_univ v) hv_ne
  have hMv : (M *ᵥ v) t = (A *ᵥ x) (idx t) := by
    rw [hAx, ← hθ_eq]; simp only [v, mulVec_smul, Pi.smul_apply, smul_eq_mul]; rfl
  rw [hMv] at ht
  have hprod := mul_pos (halt t) ht
  have hθ_sq : (θ : ℝ) * (θ : ℝ) = 1 := by
    rcases Int.units_eq_one_or θ with rfl | rfl <;> norm_num
  have hre : ((θ : ℝ) * (-1 : ℝ) ^ t.1 * x (idx t)) * (v t * (A *ᵥ x) (idx t)) =
      ((θ : ℝ) * (θ : ℝ)) * ((-1 : ℝ) ^ t.1 * (-1 : ℝ) ^ t.1) *
        (x (idx t) * (A *ᵥ x) (idx t)) := by
    simp only [v, Pi.smul_apply, smul_eq_mul, altVec_apply]; ring
  rw [hre, hθ_sq, neg_one_pow_mul_self_eq_one, one_mul, one_mul] at hprod
  exact ⟨idx t, hprod⟩

/-- **Order-bounded non-strict sign non-reversal**: if `A : Matrix (Fin r) (Fin r) ℝ` is totally
nonnegative of order `k`, `x ≠ 0`, and `weakSignChanges x < k`, then some coordinate `i` satisfies
`x i ≠ 0` and `0 ≤ x i * (A *ᵥ x) i`. -/
theorem exists_mul_mulVec_nonneg_of_isTotallyNonnegOfOrder_weakSignChanges_lt {r k : ℕ}
    {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.IsTotallyNonnegOfOrder k) {x : Fin r → ℝ}
    (hx : x ≠ 0) (hlt : weakSignChanges x < k) :
    ∃ i : Fin r, x i ≠ 0 ∧ 0 ≤ x i * (A *ᵥ x) i := by
  obtain ⟨B, hB_tp, hB_tend⟩ := exists_tendsto_isTotallyPositiveOfOrder hA
  have hfreq : ∃ i₀ : Fin r, ∃ᶠ l in Filter.atTop, 0 < x i₀ * (B l *ᵥ x) i₀ := by
    by_contra h; push Not at h
    obtain ⟨l, hl⟩ := (Filter.eventually_all.mpr h).exists
    obtain ⟨i, hi⟩ :=
      exists_mul_mulVec_pos_of_isTotallyPositiveOfOrder_weakSignChanges_lt (hB_tp l) hx hlt
    exact not_lt_of_ge (hl i) hi
  obtain ⟨i₀, hi₀⟩ := hfreq
  have hxi₀ : x i₀ ≠ 0 := by
    obtain ⟨l, hl⟩ := hi₀.exists
    intro h0; rw [h0, zero_mul] at hl; exact lt_irrefl 0 hl
  refine ⟨i₀, hxi₀, ?_⟩
  have hcont : Continuous fun M : Matrix (Fin r) (Fin r) ℝ ↦ x i₀ * (M *ᵥ x) i₀ := by
    let X : Matrix (Fin r) (Fin 1) ℝ := Matrix.of fun j _ ↦ x j
    rw [show (fun M : Matrix (Fin r) (Fin r) ℝ ↦ x i₀ * (M *ᵥ x) i₀) =
        fun M ↦ x i₀ * (M * X) i₀ 0 from funext fun M ↦ by
      simp [X, Matrix.mul_apply, mulVec, dotProduct]]
    exact continuous_const.mul ((continuous_apply_apply i₀ 0).comp
      (continuous_id.matrix_mul continuous_const))
  have htend := hcont.continuousAt.tendsto.comp hB_tend
  by_contra hlt_neg; push Not at hlt_neg
  obtain ⟨l, hpos_l, hneg_l⟩ :=
    (hi₀.and_eventually (htend.eventually (eventually_lt_nhds hlt_neg))).exists
  exact not_lt_of_gt hpos_l hneg_l

private lemma firstNonzeroSign_eq_sign_zero_of_forall_ne_zero {r : ℕ} {x : Fin r → ℝ}
    (hx : ∀ i, x i ≠ 0) (h0 : 0 < r) : firstNonzeroSign x = SignType.sign (x ⟨0, h0⟩) :=
  firstNonzeroSign_eq_sign_zero_of_ne_zero h0 (hx ⟨0, h0⟩)

private lemma lastNonzeroSign_eq_sign_last_of_forall_ne_zero {r : ℕ} {x : Fin r → ℝ}
    (hx : ∀ i, x i ≠ 0) (h0 : 0 < r) :
    lastNonzeroSign x = SignType.sign (x ⟨r - 1, Nat.sub_lt h0 Nat.zero_lt_one⟩) :=
  lastNonzeroSign_eq_sign_last_of_ne_zero h0 (hx ⟨r - 1, Nat.sub_lt h0 Nat.zero_lt_one⟩)

private lemma not_isTotallyNonneg_of_det_neg {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ}
    (hdet : A.det < 0) : ¬ A.IsTotallyNonneg := fun hTN ↦ by
  have hge : 0 ≤ A.det := by
    simpa [submatrix_id_id] using hTN (rows := id) (cols := id) strictMono_id strictMono_id
  linarith

private lemma not_isTotallyPositive_of_det_neg {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ}
    (hdet : A.det < 0) : ¬ A.IsTotallyPositive := fun hTP ↦ not_lt_of_gt hTP.det_pos hdet

end OtherOrthantsCore

/-! ### 2. `TP_{r-1}` matrices on non-alternating open orthants -/

section TotallyPositiveOtherOrthants

/-- Every `r × r` matrix `A` totally positive of order `r - 1` satisfies strict variation diminution
(with automatic `A *ᵥ x ≠ 0` at equality) and strict sign non-reversal at every vector `x` with all
nonzero coordinates lying outside `Matrix.altSignOrthant r`. -/
theorem isTotallyPositiveOfOrder_pred_vd_and_snr_of_not_altSign {r : ℕ}
    {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.IsTotallyPositiveOfOrder (r - 1))
    {x : Fin r → ℝ} (hx_nz : ∀ i, x i ≠ 0) (hx_not_alt : x ∉ altSignOrthant r) :
    A.HasStrictVariationDiminishingAt x ∧
      (strongSignChanges (A *ᵥ x) = weakSignChanges x →
        A *ᵥ x ≠ 0 ∧
          firstStrongSign (A *ᵥ x) = firstNonzeroSign x ∧
          lastStrongSign (A *ᵥ x) = lastNonzeroSign x) ∧
      (∃ i : Fin r, 0 < x i * (A *ᵥ x) i) := by
  have hcons := (not_mem_altSignOrthant_iff_exists_consecutive_same_sign hx_nz).mp hx_not_alt
  have hx_ne := ne_zero_of_consecutive_mul_pos hcons
  have hlt := weakSignChanges_lt_sub_one_of_consecutive_mul_pos hcons
  have hvd := hA.hasStrictVariationDiminishingAt_of_weakSignChanges_lt hx_ne hlt
  refine ⟨hvd, fun heq ↦ ?_,
    exists_mul_mulVec_pos_of_isTotallyPositiveOfOrder_weakSignChanges_lt hA hx_ne hlt⟩
  have hAx_ne : A *ᵥ x ≠ 0 := fun h0 ↦ by rw [h0, strongSignChanges_zero] at heq; omega
  exact ⟨hAx_ne, (hasStrictVariationDiminishingAt_iff.mp hvd).2 heq hAx_ne⟩

/-- Consecutive-same-sign formulation for `TP_{r-1}` matrices: if `x : Fin r → ℝ` has all nonzero
coordinates and at least two successive coordinates of the same sign, then `A` satisfies strict
variation diminution (matching the signs of the first and last components of `x` at equality) and
strict sign non-reversal at `x`. -/
theorem isTotallyPositiveOfOrder_pred_vd_and_snr_of_consecutive_same_sign {r : ℕ}
    {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.IsTotallyPositiveOfOrder (r - 1))
    {x : Fin r → ℝ} (hx_nz : ∀ i, x i ≠ 0)
    (hcons : ∃ i j : Fin r, i.1 + 1 = j.1 ∧ 0 < x i * x j) :
    A.HasStrictVariationDiminishingAt x ∧
      (strongSignChanges (A *ᵥ x) = weakSignChanges x →
        A *ᵥ x ≠ 0 ∧ ∀ h0 : 0 < r,
          firstStrongSign (A *ᵥ x) = SignType.sign (x ⟨0, h0⟩) ∧
          lastStrongSign (A *ᵥ x) = SignType.sign (x ⟨r - 1, Nat.sub_lt h0 Nat.zero_lt_one⟩)) ∧
      (∃ i : Fin r, 0 < x i * (A *ᵥ x) i) := by
  have hx_not_alt := (not_mem_altSignOrthant_iff_exists_consecutive_same_sign hx_nz).mpr hcons
  obtain ⟨hvd, heq_fn, hsnr⟩ :=
    isTotallyPositiveOfOrder_pred_vd_and_snr_of_not_altSign hA hx_nz hx_not_alt
  refine ⟨hvd, fun heq ↦ ?_, hsnr⟩
  obtain ⟨hAx_ne, hfirst, hlast⟩ := heq_fn heq
  exact ⟨hAx_ne, fun h0 ↦
    ⟨by rwa [firstNonzeroSign_eq_sign_zero_of_forall_ne_zero hx_nz h0] at hfirst,
      by rwa [lastNonzeroSign_eq_sign_last_of_forall_ne_zero hx_nz h0] at hlast⟩⟩

/-- Every `r × r` matrix totally positive of order `r - 1` has strict sign non-reversal on all open
orthants outside `Matrix.altSignOrthant r`. -/
theorem hasSignNonReversalOn_otherOpenOrthants_of_tp_pred {r : ℕ}
    {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.IsTotallyPositiveOfOrder (r - 1)) :
    A.HasSignNonReversalOn (otherOpenOrthants r) := fun _ hx _ ↦
  (isTotallyPositiveOfOrder_pred_vd_and_snr_of_not_altSign hA hx.1 hx.2).2.2

end TotallyPositiveOtherOrthants

/-! ### 3. Karlin–Khare `TP_{n-1}` non-`TN_n` family -/

section KarlinKhareExample

/-- For `n ≥ 3`, exponent `α ∈ (n - 3, n - 2)`, and separated strictly increasing nodes
`y 0 < ... < y (n - 1) < x 0 < ... < x (n - 1)`, the Karlin kernel matrix `karlinOmegaMatrix α x y`
is totally positive of order `n - 1`, has strictly negative determinant, and is therefore neither
totally nonnegative nor totally positive. -/
theorem karlinExample_isTotallyPositiveOfOrder_pred_and_det_neg {n : ℕ} (hn : 3 ≤ n)
    {α : ℝ} {x y : Fin n → ℝ} (hx : StrictMono x) (hy : StrictMono y)
    (hsep : ∀ i j, y j < x i) (hlo : (n : ℝ) - 3 < α) (hhi : α < (n : ℝ) - 2) :
    (karlinOmegaMatrix α x y).IsTotallyPositiveOfOrder (n - 1) ∧
      (karlinOmegaMatrix α x y).det < 0 ∧
      ¬ (karlinOmegaMatrix α x y).IsTotallyNonneg ∧
      ¬ (karlinOmegaMatrix α x y).IsTotallyPositive := by
  obtain ⟨hTP, hdet⟩ := karlinOmegaMatrix_isTotallyPositiveOfOrder_pred_and_det_neg hn hx hy hsep
    hlo hhi
  exact ⟨hTP, hdet, not_isTotallyNonneg_of_det_neg hdet, not_isTotallyPositive_of_det_neg hdet⟩

/-- Khare's total positivity threshold for the `k × k` Karlin kernel matrix (`k ≥ 3`) with separated
strictly increasing nodes: it is totally positive for `α > k - 2`, and not totally nonnegative of
order `k` for every non-integer `α ∈ (0, k - 2)`. -/
theorem karlinExample_khare_threshold {k : ℕ} (hk : 3 ≤ k) {α : ℝ} {x y : Fin k → ℝ}
    (hx : StrictMono x) (hy : StrictMono y) (hsep : ∀ i j, y j < x i) :
    ((k : ℝ) - 2 < α → (karlinOmegaMatrix α x y).IsTotallyPositive) ∧
      (0 < α → α < (k : ℝ) - 2 → (∀ m : ℤ, α ≠ (m : ℝ)) →
        ¬ (karlinOmegaMatrix α x y).IsTotallyNonnegOfOrder k) :=
  ⟨fun hgt ↦ isTotallyPositive_karlinOmegaMatrix_of_gt hx hy hsep (Or.inr (Or.inr hgt)),
    fun h0 hlt hint ↦ not_isTotallyNonnegOfOrder_karlinOmegaMatrix hk hx hy hsep h0 hlt hint⟩

end KarlinKhareExample

/-! ### 4. `TN_{r-1}` matrices on non-alternating open orthants and non-characterization -/

section TotallyNonnegOtherOrthants

/-- Every `r × r` matrix `A` totally nonnegative of order `r - 1` satisfies weak variation
diminution (matching the signs of the first and last components of `x` when equality holds and
`A *ᵥ x ≠ 0`) and non-strict sign non-reversal at every vector `x` with all nonzero coordinates
lying outside `Matrix.altSignOrthant r`. -/
theorem isTotallyNonnegOfOrder_pred_vd_and_snr_of_not_altSign {r : ℕ}
    {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.IsTotallyNonnegOfOrder (r - 1))
    {x : Fin r → ℝ} (hx_nz : ∀ i, x i ≠ 0) (hx_not_alt : x ∉ altSignOrthant r) :
    A.HasWeakVariationDiminishingAt x ∧
      (weakSignChanges (A *ᵥ x) = weakSignChanges x → A *ᵥ x ≠ 0 →
        ∀ h0 : 0 < r,
          firstNonzeroSign (A *ᵥ x) = SignType.sign (x ⟨0, h0⟩) ∧
          lastNonzeroSign (A *ᵥ x) = SignType.sign (x ⟨r - 1, Nat.sub_lt h0 Nat.zero_lt_one⟩)) ∧
      (∃ i : Fin r, 0 ≤ x i * (A *ᵥ x) i) := by
  have hcons := (not_mem_altSignOrthant_iff_exists_consecutive_same_sign hx_nz).mp hx_not_alt
  have hx_ne := ne_zero_of_consecutive_mul_pos hcons
  have hlt := weakSignChanges_lt_sub_one_of_consecutive_mul_pos hcons
  have hvd := hA.hasWeakVariationDiminishingAt_of_weakSignChanges_lt hlt
  obtain ⟨j, _, hj_nn⟩ :=
    exists_mul_mulVec_nonneg_of_isTotallyNonnegOfOrder_weakSignChanges_lt hA hx_ne hlt
  refine ⟨hvd, fun heq hAx_ne h0 ↦ ?_, ⟨j, hj_nn⟩⟩
  obtain ⟨hfirst, hlast⟩ := (hasWeakVariationDiminishingAt_iff.mp hvd).2 heq hAx_ne
  exact ⟨by rwa [firstNonzeroSign_eq_sign_zero_of_forall_ne_zero hx_nz h0] at hfirst,
    by rwa [lastNonzeroSign_eq_sign_last_of_forall_ne_zero hx_nz h0] at hlast⟩

/-- Every `r × r` matrix totally nonnegative of order `r - 1` has non-strict sign non-reversal on
all open orthants outside `Matrix.altSignOrthant r`. -/
theorem hasNonStrictSignNonReversalOn_otherOpenOrthants_of_tn_pred {r : ℕ}
    {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.IsTotallyNonnegOfOrder (r - 1)) :
    A.HasNonStrictSignNonReversalOn (otherOpenOrthants r) := fun _ hx _ ↦
  let ⟨i, hi⟩ := (isTotallyNonnegOfOrder_pred_vd_and_snr_of_not_altSign hA hx.1 hx.2).2.2
  ⟨i, hx.1 i, hi⟩

/-- **Non-characterization from non-alternating open orthants**: for every `r ≥ 2`, there exists an
`r × r` real matrix `A` that is `TP_{r-1}` with `det A < 0` (hence neither `TN` nor `TP`), yet
satisfies strict and weak variation diminution as well as strict and non-strict sign non-reversal
at every vector in `Papers.arxiv_2103_05624.otherOpenOrthants r`. -/
theorem otherOrthants_cannot_characterize_tp_or_tn {r : ℕ} (hr : 2 ≤ r) :
    ∃ A : Matrix (Fin r) (Fin r) ℝ,
      A.IsTotallyPositiveOfOrder (r - 1) ∧
      A.det < 0 ∧ ¬ A.IsTotallyNonneg ∧ ¬ A.IsTotallyPositive ∧
      ∀ x ∈ otherOpenOrthants r,
        A.HasStrictVariationDiminishingAt x ∧
        A.HasWeakVariationDiminishingAt x ∧
        (∃ i : Fin r, 0 < x i * (A *ᵥ x) i) ∧
        (∃ i : Fin r, 0 ≤ x i * (A *ᵥ x) i) := by
  obtain ⟨A, hA_tp, hA_det⟩ := exists_isTotallyPositiveOfOrder_pred_and_det_neg_of_two_le r hr
  refine ⟨A, hA_tp, hA_det, not_isTotallyNonneg_of_det_neg hA_det,
    not_isTotallyPositive_of_det_neg hA_det, fun x hx ↦ ?_⟩
  obtain ⟨hvd_s, _, ⟨i, hi_pos⟩⟩ :=
    isTotallyPositiveOfOrder_pred_vd_and_snr_of_not_altSign hA_tp hx.1 hx.2
  exact ⟨hvd_s, hvd_s.hasWeakVariationDiminishingAt, ⟨i, hi_pos⟩, ⟨i, hi_pos.le⟩⟩

end TotallyNonnegOtherOrthants

/-! ### 5. Linear complementarity exclusion for `TP_{r-1}` and non-characterization -/

section LcpOtherOrthants

/-- If `A : Matrix (Fin r) (Fin r) ℝ` is totally positive of order `r - 1`, then for any right-hand
side `q : Fin r → ℝ` (in particular any `q < 0`), the solution set of `LCP(A, q)` cannot
simultaneously contain two vectors with disjoint supports where at least one has two consecutive
positive coordinates. -/
theorem not_exists_lcp_disjoint_consecutive_pos_of_isTotallyPositiveOfOrder {r : ℕ}
    {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.IsTotallyPositiveOfOrder (r - 1)) (q : Fin r → ℝ) :
    ¬ ∃ z₁ z₂ : Fin r → ℝ,
        Complementarity.IsLCPSolution A q z₁ ∧
        Complementarity.IsLCPSolution A q z₂ ∧
        (∀ i, z₁ i = 0 ∨ z₂ i = 0) ∧
        ((∃ i j : Fin r, i.1 + 1 = j.1 ∧ 0 < z₁ i ∧ 0 < z₁ j) ∨
          (∃ i j : Fin r, i.1 + 1 = j.1 ∧ 0 < z₂ i ∧ 0 < z₂ j)) := by
  rintro ⟨z₁, z₂, hz₁, hz₂, hdisj, hpos⟩
  let x : Fin r → ℝ := z₁ - z₂
  have hcons : ∃ i j : Fin r, i.1 + 1 = j.1 ∧ 0 < x i * x j := by
    rcases hpos with ⟨i, j, hij, hi, hj⟩ | ⟨i, j, hij, hi, hj⟩
    · refine ⟨i, j, hij, ?_⟩
      simp only [x, Pi.sub_apply, (hdisj i).resolve_left hi.ne', (hdisj j).resolve_left hj.ne',
        sub_zero]; exact mul_pos hi hj
    · refine ⟨i, j, hij, ?_⟩
      simp only [x, Pi.sub_apply, (hdisj i).resolve_right hi.ne', (hdisj j).resolve_right hj.ne',
        zero_sub, neg_mul_neg]; exact mul_pos hi hj
  obtain ⟨i, hi_pos⟩ := exists_mul_mulVec_pos_of_isTotallyPositiveOfOrder_weakSignChanges_lt hA
    (ne_zero_of_consecutive_mul_pos hcons) (weakSignChanges_lt_sub_one_of_consecutive_mul_pos hcons)
  have hle : x i * (A *ᵥ x) i ≤ 0 := by
    rw [show (A *ᵥ x) i = (A *ᵥ z₁ + q) i - (A *ᵥ z₂ + q) i by
        simp only [x, mulVec_sub, Pi.sub_apply, Pi.add_apply]; ring,
      show x i * ((A *ᵥ z₁ + q) i - (A *ᵥ z₂ + q) i) =
        z₁ i * (A *ᵥ z₁ + q) i - z₁ i * (A *ᵥ z₂ + q) i -
          z₂ i * (A *ᵥ z₁ + q) i + z₂ i * (A *ᵥ z₂ + q) i by simp only [x, Pi.sub_apply]; ring,
      hz₁.mul_eq_zero i, hz₂.mul_eq_zero i]
    linarith [mul_nonneg (hz₁.nonneg i) (hz₂.map_nonneg i),
      mul_nonneg (hz₂.nonneg i) (hz₁.map_nonneg i)]
  linarith

/-- **LCP non-characterization from non-alternating patterns**: for every `r ≥ 2`, there exists an
`r × r` matrix `A` that is `TP_{r-1}` with `det A < 0` (hence not `TP`) such that for every
`q : Fin r → ℝ` (in particular every `q < 0`), `LCP(A, q)` never simultaneously admits two
solutions with disjoint supports where at least one has two consecutive positive coordinates. -/
theorem otherOrthants_cannot_characterize_tp_via_lcp {r : ℕ} (hr : 2 ≤ r) :
    ∃ A : Matrix (Fin r) (Fin r) ℝ,
      A.IsTotallyPositiveOfOrder (r - 1) ∧ A.det < 0 ∧ ¬ A.IsTotallyPositive ∧
      ∀ q : Fin r → ℝ,
        ¬ ∃ z₁ z₂ : Fin r → ℝ,
            Complementarity.IsLCPSolution A q z₁ ∧
            Complementarity.IsLCPSolution A q z₂ ∧
            (∀ i, z₁ i = 0 ∨ z₂ i = 0) ∧
            ((∃ i j : Fin r, i.1 + 1 = j.1 ∧ 0 < z₁ i ∧ 0 < z₁ j) ∨
              (∃ i j : Fin r, i.1 + 1 = j.1 ∧ 0 < z₂ i ∧ 0 < z₂ j)) := by
  obtain ⟨A, hA_tp, hA_det⟩ := exists_isTotallyPositiveOfOrder_pred_and_det_neg_of_two_le r hr
  exact ⟨A, hA_tp, hA_det, not_isTotallyPositive_of_det_neg hA_det,
    fun q ↦ not_exists_lcp_disjoint_consecutive_pos_of_isTotallyPositiveOfOrder hA_tp q⟩

end LcpOtherOrthants

/-! ### 6. Sharpness witnesses -/

section SharpnessWitnesses

private lemma isTotallyPositiveOfOrder_one_of_entry_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ i j, 0 < A i j) : A.IsTotallyPositiveOfOrder 1 := fun k hk rows cols _ _ ↦ by
  interval_cases k
  · simp [det_isEmpty]
  · rw [det_fin_one, submatrix_apply]; exact h _ _

/-- Sharpness of excluding `Matrix.altSignOrthant r`: for `r = 2`, there exist a `TP_1` matrix `A`
and `x ∈ Matrix.altSignOrthant 2` failing both variation diminution and sign non-reversal. -/
theorem altSignOrthant_sharpness_finTwo :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ),
      A.IsTotallyPositiveOfOrder 1 ∧ x ∈ altSignOrthant 2 ∧
      ¬ A.HasStrictVariationDiminishingAt x ∧ ¬ A.HasWeakVariationDiminishingAt x ∧
      ∀ i : Fin 2, x i * (A *ᵥ x) i < 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 2
  let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
  have hA1 : A.IsTotallyPositiveOfOrder 1 :=
    isTotallyPositiveOfOrder_one_of_entry_pos fun i j ↦ by dsimp [A]; split_ifs <;> norm_num
  have hx_alt : x ∈ altSignOrthant 2 :=
    ⟨fun i ↦ by fin_cases i <;> norm_num [x], fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp at hij; norm_num [x]⟩
  have hAx : A *ᵥ x = -x := by
    ext i; fin_cases i <;> norm_num [A, x, mulVec, dotProduct, Fin.sum_univ_two]
  have hAx_ne : A *ᵥ x ≠ 0 := fun h0 ↦ by
    have := congrFun h0 0; rw [hAx] at this; norm_num [x] at this
  have hnot_wvd : ¬ A.HasWeakVariationDiminishingAt x := fun hwvd ↦ by
    have hfirst := ((hasWeakVariationDiminishingAt_iff.mp hwvd).2
      (by rw [hAx, weakSignChanges_neg]) hAx_ne).1
    rw [hAx, firstNonzeroSign_neg] at hfirst
    exact (firstNonzeroSign_ne_zero_iff x).mpr (mem_altSignOrthant_ne_zero hx_alt)
      (SignType.neg_eq_self_iff.mp hfirst)
  refine ⟨A, x, hA1, hx_alt, fun hsv ↦ hnot_wvd hsv.hasWeakVariationDiminishingAt, hnot_wvd,
    fun i ↦ by rw [hAx]; fin_cases i <;> norm_num [x]⟩

/-- Sharpness of the `TP_{r-1}` order hypothesis in the LCP exclusion: for `r = 3`, there exists a
`TP_1` (not `TP_2`) matrix `A` and strictly negative `q` such that `LCP(A, q)` admits two solutions
with disjoint supports where the first has two consecutive positive coordinates. -/
theorem lcp_disjoint_consecutive_pos_sharpness_finThree :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (q z₁ z₂ : Fin 3 → ℝ),
      A.IsTotallyPositiveOfOrder 1 ∧ ¬ A.IsTotallyPositiveOfOrder 2 ∧ (∀ i, q i < 0) ∧
      Complementarity.IsLCPSolution A q z₁ ∧ Complementarity.IsLCPSolution A q z₂ ∧
      (∀ i, z₁ i = 0 ∨ z₂ i = 0) ∧
      (∃ i j : Fin 3, i.1 + 1 = j.1 ∧ 0 < z₁ i ∧ 0 < z₁ j) := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    if i.1 < 2 then (if j.1 < 2 then 1 else 2) else (if j.1 < 2 then 2 else 1)
  let q : Fin 3 → ℝ := fun i ↦ if i.1 < 2 then -2 else -1
  let z₁ : Fin 3 → ℝ := fun i ↦ if i.1 < 2 then 1 else 0
  let z₂ : Fin 3 → ℝ := fun i ↦ if i.1 < 2 then 0 else 1
  have hA1 : A.IsTotallyPositiveOfOrder 1 :=
    isTotallyPositiveOfOrder_one_of_entry_pos fun i j ↦ by dsimp [A]; split_ifs <;> norm_num
  have hnotA2 : ¬ A.IsTotallyPositiveOfOrder 2 := fun hA2 ↦ by
    have h0 := hA2 (k := 2) le_rfl (rows := Fin.castLE (by omega)) (cols := Fin.castLE (by omega))
      (fun _ _ h ↦ h) (fun _ _ h ↦ h)
    rw [det_fin_two] at h0
    simp only [submatrix_apply, Fin.castLE, A, Matrix.of_apply] at h0; norm_num at h0
  have hsol₁ : Complementarity.IsLCPSolution A q z₁ := by
    rw [Complementarity.isLCPSolution_iff]
    exact ⟨fun i ↦ by fin_cases i <;> norm_num [z₁],
      fun i ↦ by fin_cases i <;> norm_num [A, q, z₁, mulVec, dotProduct, Fin.sum_univ_three],
      fun i ↦ by fin_cases i <;> norm_num [A, q, z₁, mulVec, dotProduct, Fin.sum_univ_three]⟩
  have hsol₂ : Complementarity.IsLCPSolution A q z₂ := by
    rw [Complementarity.isLCPSolution_iff]
    exact ⟨fun i ↦ by fin_cases i <;> norm_num [z₂],
      fun i ↦ by fin_cases i <;> norm_num [A, q, z₂, mulVec, dotProduct, Fin.sum_univ_three],
      fun i ↦ by fin_cases i <;> norm_num [A, q, z₂, mulVec, dotProduct, Fin.sum_univ_three]⟩
  exact ⟨A, q, z₁, z₂, hA1, hnotA2, fun i ↦ by fin_cases i <;> norm_num [q], hsol₁, hsol₂,
    fun i ↦ by fin_cases i <;> simp [z₁, z₂], ⟨0, 1, rfl, by norm_num [z₁], by norm_num [z₁]⟩⟩

end SharpnessWitnesses

end Papers.arxiv_2103_05624
