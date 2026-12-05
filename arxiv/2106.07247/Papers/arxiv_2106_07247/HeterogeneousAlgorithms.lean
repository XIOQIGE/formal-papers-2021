module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Javani, Marwen Zorgui, Zhiying
   Wang, "Age of Information for Multiple-Source Multiple-Server Networks", arXiv:2106.07247
   (v1), https://arxiv.org/abs/2106.07247. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import «Papers».arxiv_2106_07247.HeterogeneousColumnReduction
import Mathlib.Tactic
/-!
# Recursive Heterogeneous Solver, Constructive Block-Elimination Algorithm, and Average AoI

Formalizes `HeteroSolver` (Algorithm 3), Lemma 5,
Lemma 6, Algorithm 2, two `n = 2`
counterexamples to literal Lines 4/6 of Algorithm 2, and Theorem 4
(`arXiv:2106.07247v1`).

## Main declarations

* `Papers.arxiv_2106_07247.heteroBackwardStep`, `Papers.arxiv_2106_07247.heteroBackwardLoop`,
  `Papers.arxiv_2106_07247.heteroSolver`,
  `Papers.arxiv_2106_07247.mulVec_heteroMatrixT0_heteroSolver`,
  `Papers.arxiv_2106_07247.sum_heteroSolver`, `Papers.arxiv_2106_07247.heteroSolver_nonneg`,
  `Papers.arxiv_2106_07247.heteroSolver_pos`: recursive `T_0` solver, correctness, positivity.
* `Papers.arxiv_2106_07247.heteroAlg2Level`, `Papers.arxiv_2106_07247.heteroAlg2Solution`,
  `Papers.arxiv_2106_07247.heteroAlg2AoI`,
  `Papers.arxiv_2106_07247.isHeteroGeneralEqSolution_heteroAlg2Solution`: constructive solver for
  `T \mathbf{v} = \boldsymbol{\pi}`.
* `Papers.arxiv_2106_07247.heteroAlg2LiteralSameLevelAoI_n2`,
  `Papers.arxiv_2106_07247.heteroAlg2LiteralPlusSignAoI_n2`: unit-rate `n = 2` counterexamples.
* `Papers.arxiv_2106_07247.heteroGeneral_existsUnique_solution`,
  `Papers.arxiv_2106_07247.heteroSHS_average_aoi_eq`,
  `Papers.arxiv_2106_07247.heteroSHS_trajectory_average_aoi_eq`: uniqueness, AoI formula, and
  forward moment-trajectory AoI convergence on `heteroSHS`.

## Source correspondence

* Section IV-C, Algorithm 3, Lemma 5, Lemma 6, and Appendix A, Claim C2 (line 2788):
  `heteroBackwardStep`, `heteroBackwardLoop`, `heteroSolver`, `mulVec_heteroMatrixT0_heteroSolver`,
  `eq_heteroSolver_iff_mulVec_heteroMatrixT0`, `sum_heteroSolver`,
  `sum_heteroSolver_eq_stageVec_div`, `heteroSolver_nonneg`, `heteroSolver_pos`.
* Section IV-C, Lemma 4 and Algorithm 2:
  `heteroGeneralEq_level_extendPrefix_eq_heteroSolver`,
  `heteroGeneralEq_level_zero_eq_heteroSolver`, `heteroAlg2Level`, `heteroAlg2Solution`,
  `heteroAlg2AoI`, `isHeteroGeneralEqSolution_heteroAlg2Solution`.
* Section IV-C, Theorem 4:
  `heteroGeneral_solution_pos`, `heteroGeneral_existsUnique_solution`, `heteroGeneral_aoi_eq`,
  `heteroSHS_yatesBalance_pos`, `heteroSHS_existsUnique_yatesSolution`, `heteroSHS_average_aoi_eq`,
  `heteroSHS_trajectory_average_aoi_eq`.

## Formalization Notes

* Section IV-C, Algorithm 2 (`\label{alg:heter_overall}`, Lines 4 and 6, `arXiv:2106.07247v1`
  lines 1384-1386): Line 4 restricts `\overline{N}` to the same second index `i`, and Line 6 adds
  `+ T(\overline{N}, N)\mathbf{v}(N)` instead of `- T(\overline{N}, N)\mathbf{v}(N)`. On `n = 2`
  with `\lambda = \mu = (1, 1)`, true `AoI = 5 / 4` (`heteroAlg2AoI_n2_unit_rates`), whereas
  literal Line 4 gives `1 / 2` (`heteroAlg2LiteralSameLevelAoI_n2`) and literal Line 6 gives
  `1 / 4` (`heteroAlg2LiteralPlusSignAoI_n2`). `heteroAlg2Solution` formalizes the repaired update.
-/
public section
open scoped BigOperators
open Filter Topology
namespace Papers.arxiv_2106_07247
/-! ### Unified Coset Reduction of `T_j''` and Recursive `T_0` Solver -/
private theorem isJIncreasing_extendPrefix_iff {m j k : ℕ} (hjm : j + 1 ≤ m) (hk : k ≤ j + 1)
    (p₀ : PermState m) (τ : PermState (m - 1 - j)) :
    IsJIncreasing m k (extendPrefix ⟨m - 1 - j, by omega⟩ τ p₀) ↔ IsJIncreasing m k p₀ := by
  let a : Fin m := ⟨m - 1 - j, by omega⟩; simp only [isJIncreasing_def]
  refine forall_congr' fun x ↦ forall_congr' fun y ↦
    imp_congr_right fun hx ↦ imp_congr_right fun hxy ↦ ?_
  have hax : a ≤ x := by change m - 1 - j ≤ x.val; omega
  rw [extendPrefix_apply_of_le a τ p₀ hax,
    extendPrefix_apply_of_le a τ p₀ (le_trans hax (le_of_lt hxy))]
private theorem heteroMatrixTjDoublePrime_eq_zero_of_suffix_ne {m j : ℕ} (hj1 : 1 ≤ j)
    (hjm : j + 1 ≤ m) (lam mu : Fin m → ℝ) {q r : PermState m} (hqn : ¬ IsJIncreasing m (j + 1) q)
    (hrj : IsJIncreasing m j r) (hrn : ¬ IsJIncreasing m (j + 1) r)
    (hsuf : ∃ x : Fin m, m - 1 - j ≤ x.val ∧ q x ≠ r x) :
    heteroMatrixTjDoublePrime m j lam mu q r = 0 := by
  by_cases hjm2 : j + 2 ≤ m
  · rw [heteroMatrixTjDoublePrime_eq_heteroMatrixRj hj1 hjm2 lam mu hqn hrj hrn]
    exact heteroMatrixRj_eq_zero_of_suffix_ne m j lam mu hsuf
  · have hj_eq : j = m - 1 := by omega
    have hm_eq : j + 1 = m := by omega
    obtain ⟨x, _, hxr⟩ := hsuf; have hne : q ≠ r := fun h ↦ hxr (congrArg (· x) h)
    rw [hj_eq, heteroMatrixTjDoublePrime_pred_eq_diag (by omega) lam mu (hm_eq ▸ hqn)
      (hj_eq ▸ hrj) (hm_eq ▸ hrn), ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
private theorem heteroMatrixTjDoublePrime_extendPrefix {m j : ℕ} (hj1 : 1 ≤ j) (hjm : j + 1 ≤ m)
    (lam mu : Fin m → ℝ) {p₀ : PermState m} (hpj : IsJIncreasing m j p₀)
    (hpn : ¬ IsJIncreasing m (j + 1) p₀) (σ τ : PermState (m - 1 - j)) :
    let a : Fin m := ⟨m - 1 - j, by omega⟩
    heteroMatrixTjDoublePrime m j lam mu (extendPrefix a σ p₀) (extendPrefix a τ p₀) =
      heteroMatrixT0 (m - 1 - j) (fun r : Fin (m - 1 - j) ↦ lam (p₀ ⟨r.val, by omega⟩))
        ((∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ a ≤ l), lam (p₀ l)) + ∑ l, mu l) σ τ := by
  intro a; have hσn := mt (isJIncreasing_extendPrefix_iff hjm le_rfl p₀ σ).mp hpn
  have hτj := (isJIncreasing_extendPrefix_iff hjm (Nat.le_succ j) p₀ τ).mpr hpj
  have hτn := mt (isJIncreasing_extendPrefix_iff hjm le_rfl p₀ τ).mp hpn
  by_cases hjm2 : j + 2 ≤ m
  · rw [heteroMatrixTjDoublePrime_eq_heteroMatrixRj hj1 hjm2 lam mu hσn hτj hτn]
    exact heteroMatrixRj_extendPrefix hjm2 lam mu p₀ σ τ
  · have hj_eq : j = m - 1 := by omega
    have hm_eq : j + 1 = m := by omega
    have hext : ∀ ρ : PermState (m - 1 - j), extendPrefix a ρ p₀ = p₀ := fun ρ ↦
      Equiv.ext fun x ↦ extendPrefix_apply_of_le a ρ p₀ (by change m - 1 - j ≤ x.val; omega)
    have huniv : Finset.univ.filter (fun l : Fin m ↦ a ≤ l) = Finset.univ := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      change m - 1 - j ≤ l.val; omega
    have hlhs : heteroMatrixTjDoublePrime m j lam mu p₀ p₀ = (∑ i, lam i) + ∑ i, mu i := by
      rw [hj_eq, heteroMatrixTjDoublePrime_pred_eq_diag (by omega) lam mu (hm_eq ▸ hpn)
        (hj_eq ▸ hpj) (hm_eq ▸ hpn), ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    rw [hext σ, hext τ, hlhs, heteroMatrixT0_of_le_one (by omega), huniv, Equiv.sum_comp p₀ lam]
private theorem sum_heteroMatrixTjDoublePrime_extendPrefix {m j : ℕ} (hj1 : 1 ≤ j)
    (hjm : j + 1 ≤ m) (lam mu : Fin m → ℝ) (w : PermState m → ℝ) {p₀ : PermState m}
    (hpj : IsJIncreasing m j p₀) (hpn : ¬ IsJIncreasing m (j + 1) p₀)
    (σ : PermState (m - 1 - j)) : let a : Fin m := ⟨m - 1 - j, by omega⟩
    (∑ r ∈ Finset.univ.filter (fun r ↦ IsJIncreasing m j r ∧ ¬ IsJIncreasing m (j + 1) r),
      heteroMatrixTjDoublePrime m j lam mu (extendPrefix a σ p₀) r * w r) =
      Matrix.mulVec (heteroMatrixT0 (m - 1 - j)
        (fun r : Fin (m - 1 - j) ↦ lam (p₀ ⟨r.val, by omega⟩))
        ((∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ a ≤ l), lam (p₀ l)) + ∑ l, mu l))
        (fun τ ↦ w (extendPrefix a τ p₀)) σ := by
  intro a; simp only [Matrix.mulVec, dotProduct]
  have hσn := mt (isJIncreasing_extendPrefix_iff hjm le_rfl p₀ σ).mp hpn
  rw [← Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun r ↦ IsJIncreasing m j r ∧ ¬ IsJIncreasing m (j + 1) r))
    (fun r : PermState m ↦ ∀ x : Fin m, a ≤ x → r x = p₀ x)]
  have hz : (∑ r ∈ (Finset.univ.filter (fun r ↦ IsJIncreasing m j r ∧ ¬ IsJIncreasing m (j + 1) r)
      ).filter (fun r : PermState m ↦ ¬ ∀ x : Fin m, a ≤ x → r x = p₀ x),
        heteroMatrixTjDoublePrime m j lam mu (extendPrefix a σ p₀) r * w r) = 0 :=
    Finset.sum_eq_zero fun r hr ↦ by
      obtain ⟨hr_mem, hnot⟩ := Finset.mem_filter.mp hr
      obtain ⟨hrj, hrn⟩ := (Finset.mem_filter.mp hr_mem).2; push Not at hnot
      obtain ⟨x, hax, hrx⟩ := hnot
      rw [heteroMatrixTjDoublePrime_eq_zero_of_suffix_ne hj1 hjm lam mu hσn hrj hrn
        ⟨x, hax, by rw [extendPrefix_apply_of_le a σ p₀ hax]; exact Ne.symm hrx⟩, zero_mul]
  rw [hz, add_zero]
  refine (Finset.sum_nbij (fun τ : PermState (m - 1 - j) ↦ extendPrefix a τ p₀)
    (fun τ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (isJIncreasing_extendPrefix_iff hjm (Nat.le_succ j) p₀ τ).mpr hpj,
      mt (isJIncreasing_extendPrefix_iff hjm le_rfl p₀ τ).mp hpn⟩,
      fun x hx ↦ extendPrefix_apply_of_le a τ p₀ hx⟩)
    (fun _ _ _ _ h ↦ extendPrefix_injective a p₀ h)
    (fun r hr ↦ ⟨((existsUnique_extendPrefix_iff a p₀ r).mp (Finset.mem_filter.mp hr).2).choose,
      Finset.mem_univ _,
      ((existsUnique_extendPrefix_iff a p₀ r).mp (Finset.mem_filter.mp hr).2).choose_spec.1⟩)
    (fun τ _ ↦ congrArg (· * w (extendPrefix a τ p₀))
      (heteroMatrixTjDoublePrime_extendPrefix hj1 hjm lam mu hpj hpn σ τ).symm)).symm
/-- Single backward-elimination stage of the recursive `T_0` solver at stage `j` (`1 \le j < m`). -/
noncomputable def heteroBackwardStep (m : ℕ) (lam : Fin m → ℝ) (muSum : ℝ)
    (subSolver : (m' : ℕ) → m' < m → (Fin m' → ℝ) → ℝ → (PermState m' → ℝ) → PermState m' → ℝ)
    (j : ℕ) (hjm : j + 1 ≤ m) (cPrev vCurr : PermState m → ℝ) : PermState m → ℝ :=
  let muVec : Fin m → ℝ := fun i ↦ if i.val = 0 then muSum else 0
  let a : Fin m := ⟨m - 1 - j, by omega⟩
  let rhsBar : PermState m → ℝ := fun p ↦ cPrev p - ∑ r ∈ Finset.univ.filter
    (IsJIncreasing m (j + 1)), heteroMatrixTjDoublePrime m j lam muVec p r * vCurr r
  let vBar : PermState m → ℝ := fun q ↦ subSolver (m - 1 - j) (by omega)
    (fun r ↦ lam (q ⟨r.val, by omega⟩))
    ((∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ a ≤ l), lam (q l)) + muSum)
    (fun τ ↦ rhsBar (extendPrefix a τ q)) (Equiv.refl (Fin (m - 1 - j)))
  fun p ↦ if IsJIncreasing m (j + 1) p then
    vCurr p - ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ m - 1 - j < k.val), vBar (permG m j k p)
  else vBar p
/-- Descending backward loop from stage `j` down to `0` in the recursive `T_0` solver. -/
noncomputable def heteroBackwardLoop (m : ℕ) (lam : Fin m → ℝ) (muSum : ℝ) (c0 : PermState m → ℝ)
    (subSolver : (m' : ℕ) → m' < m → (Fin m' → ℝ) → ℝ → (PermState m' → ℝ) → PermState m' → ℝ) :
    (j : ℕ) → j + 1 ≤ m → (PermState m → ℝ) → PermState m → ℝ
  | 0, _, vCurr => vCurr
  | j + 1, hjm, vCurr => heteroBackwardLoop m lam muSum c0 subSolver j (by omega)
      (heteroBackwardStep m lam muSum subSolver (j + 1) hjm (heteroStageVec m c0 j) vCurr)
/-- Recursive row-and-column-reduction solver for `T_0(m) \mathbf{v}^{(0)} = \mathbf{c}^{(0)}`. -/
noncomputable def heteroSolver (m : ℕ) (lam : Fin m → ℝ) (muSum : ℝ)
    (c0 : PermState m → ℝ) : PermState m → ℝ :=
  if hm : m ≤ 1 then fun q ↦ c0 q / muSum
  else heteroBackwardLoop m lam muSum c0 (fun m' hm' ↦ have : m' < m := hm'; heteroSolver m')
    (m - 1) (by omega) (fun _ ↦ heteroStageVec m c0 (m - 1) (Equiv.refl (Fin m)) / muSum)
termination_by m
/-! ### Correctness, Total-Sum Identity, and Positivity of `heteroSolver` -/
private theorem sum_muVec_eq {m : ℕ} (hm : 1 ≤ m) (muSum : ℝ) :
    (∑ i : Fin m, (if i.val = 0 then muSum else 0)) = muSum := by
  have : NeZero m := ⟨by omega⟩
  simp_rw [show ∀ i : Fin m, (if i.val = 0 then muSum else 0) = if i = 0 then muSum else 0 from
    fun i ↦ if_congr ⟨fun h ↦ Fin.ext (h.trans (Fin.val_zero m).symm),
      fun h ↦ by subst h; exact Fin.val_zero m⟩ rfl rfl]; simp
private theorem heteroBackwardStep_spec {m j : ℕ} (hj1 : 1 ≤ j) (hjm : j + 1 ≤ m)
    {lam : Fin m → ℝ} {muSum : ℝ} (hlam : ∀ i : Fin m, 0 < lam i) (hmu : 0 < muSum)
    {subSolver : (m' : ℕ) → m' < m → (Fin m' → ℝ) → ℝ → (PermState m' → ℝ) → PermState m' → ℝ}
    (hSub : ∀ (m' : ℕ) (hm' : m' < m) (lam' : Fin m' → ℝ) (mu' : ℝ), (∀ i, 0 < lam' i) →
      0 < mu' → ∀ c, Matrix.mulVec (heteroMatrixT0 m' lam' mu') (subSolver m' hm' lam' mu' c) = c)
    (cPrev vCurr : PermState m → ℝ) (hCurr : ∀ q, IsJIncreasing m (j + 1) q →
      (∑ p ∈ Finset.univ.filter (IsJIncreasing m (j + 1)),
        heteroMatrixTj m j lam (fun i ↦ if i.val = 0 then muSum else 0) q p * vCurr p) =
      heteroForwardStep m j cPrev q) :
    ∀ q, IsJIncreasing m j q → (∑ r ∈ Finset.univ.filter (IsJIncreasing m j),
      heteroMatrixTj m (j - 1) lam (fun i ↦ if i.val = 0 then muSum else 0) q r *
        heteroBackwardStep m lam muSum subSolver j hjm cPrev vCurr r) = cPrev q := by
  let muVec : Fin m → ℝ := fun i ↦ if i.val = 0 then muSum else 0
  let a : Fin m := ⟨m - 1 - j, by omega⟩
  let rhsBar : PermState m → ℝ := fun p ↦ cPrev p - ∑ r ∈ Finset.univ.filter
    (IsJIncreasing m (j + 1)), heteroMatrixTjDoublePrime m j lam muVec p r * vCurr r
  let vBar : PermState m → ℝ := fun q ↦ subSolver (m - 1 - j) (by omega)
    (fun r ↦ lam (q ⟨r.val, by omega⟩))
    ((∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ a ≤ l), lam (q l)) + muSum)
    (fun τ ↦ rhsBar (extendPrefix a τ q)) (Equiv.refl (Fin (m - 1 - j)))
  let vPrev := heteroBackwardStep m lam muSum subSolver j hjm cPrev vCurr
  have hfstep : ∀ p, IsJIncreasing m (j + 1) p → heteroForwardStep m j vPrev p = vCurr p := by
    intro p hp; rw [heteroForwardStep_eq_add_sum_gt hjm vPrev p]
    have hp_eq : vPrev p = vCurr p -
        ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ m - 1 - j < k.val), vBar (permG m j k p) := by
      dsimp [vPrev, heteroBackwardStep, muVec, a, rhsBar, vBar]
      exact ite_eq_left_iff.mpr fun h ↦ (h hp).elim
    have hsum_eq : (∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ m - 1 - j < k.val),
        vPrev (permG m j k p)) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ m - 1 - j < k.val), vBar (permG m j k p) :=
      Finset.sum_congr rfl fun k hk ↦ by
        have hk_gt := (Finset.mem_filter.mp hk).2
        have hnot : ¬ IsJIncreasing m (j + 1) (permG m j k p) := by
          rw [isJIncreasing_succ_permG_iff hj1 hjm hp (le_of_lt hk_gt)]; omega
        dsimp [vPrev, heteroBackwardStep, muVec, a, rhsBar, vBar]
        exact ite_eq_right_iff.mpr fun h ↦ (hnot h).elim
    linarith
  rw [heteroColumnReduction_tjDoublePrime_iff hj1 hjm lam muVec vPrev cPrev]
  refine ⟨fun q hq ↦ ?_, fun q hqj hqn ↦ ?_⟩
  · rw [Finset.sum_congr rfl fun p hp ↦ congrArg (heteroMatrixTj m j lam muVec q p * ·)
      (hfstep p (Finset.mem_filter.mp hp).2)]; exact hCurr q hq
  · have hlhs : (∑ r ∈ Finset.univ.filter
        (fun r ↦ IsJIncreasing m j r ∧ ¬ IsJIncreasing m (j + 1) r),
          heteroMatrixTjDoublePrime m j lam muVec q r * vPrev r) =
        ∑ r ∈ Finset.univ.filter (fun r ↦ IsJIncreasing m j r ∧ ¬ IsJIncreasing m (j + 1) r),
          heteroMatrixTjDoublePrime m j lam muVec q r * vBar r :=
      Finset.sum_congr rfl fun r hr ↦ congrArg (heteroMatrixTjDoublePrime m j lam muVec q r * ·) <|
        by dsimp [vPrev, heteroBackwardStep, muVec, a, rhsBar, vBar]
           exact ite_eq_right_iff.mpr fun h ↦ ((Finset.mem_filter.mp hr).2.2 h).elim
    have hrhs : cPrev q - (∑ p ∈ Finset.univ.filter (IsJIncreasing m (j + 1)),
        heteroMatrixTjDoublePrime m j lam muVec q p * heteroForwardStep m j vPrev p) = rhsBar q :=
      congrArg (cPrev q - ·) (Finset.sum_congr rfl fun p hp ↦
        congrArg (heteroMatrixTjDoublePrime m j lam muVec q p * ·)
          (hfstep p (Finset.mem_filter.mp hp).2))
    rw [hlhs, hrhs]; conv_lhs => rw [← extendPrefix_refl a q]
    rw [sum_heteroMatrixTjDoublePrime_extendPrefix hj1 hjm lam muVec vBar hqj hqn (Equiv.refl _),
      sum_muVec_eq (by omega) muSum]
    let lam_q : Fin (m - 1 - j) → ℝ := fun r ↦ lam (q ⟨r.val, by omega⟩)
    let mu_q : ℝ := (∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ a ≤ l), lam (q l)) + muSum
    have hlam_q : ∀ r, 0 < lam_q r := fun _ ↦ hlam _
    have hmu_q : 0 < mu_q :=
      add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun l _ ↦ le_of_lt (hlam (q l))) hmu
    have hvBar_coset : (fun τ : PermState (m - 1 - j) ↦ vBar (extendPrefix a τ q)) =
        subSolver (m - 1 - j) (by omega) lam_q mu_q (fun ρ ↦ rhsBar (extendPrefix a ρ q)) := by
      funext τ; have hlam_comp : (fun r : Fin (m - 1 - j) ↦
          lam (extendPrefix a τ q ⟨r.val, by omega⟩)) = lam_q ∘ τ := funext fun r ↦
        congrArg lam (extendPrefix_apply_of_lt a τ q (m := ⟨r.val, by omega⟩) r.isLt)
      have hmu_comp : (∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ a ≤ l),
          lam (extendPrefix a τ q l)) + muSum = mu_q := congrArg (· + muSum)
        (Finset.sum_congr rfl fun l hl ↦
          congrArg lam (extendPrefix_apply_of_le a τ q (Finset.mem_filter.mp hl).2))
      have hrhs_comp : (fun ρ : PermState (m - 1 - j) ↦
          rhsBar (extendPrefix a ρ (extendPrefix a τ q))) =
          fun ρ ↦ rhsBar (extendPrefix a (ρ.trans τ) q) :=
        funext fun ρ ↦ congrArg rhsBar (extendPrefix_extendPrefix a ρ τ q)
      let sol_q := subSolver (m - 1 - j) (by omega) lam_q mu_q (fun ρ ↦ rhsBar (extendPrefix a ρ q))
      have heq_sol : subSolver (m - 1 - j) (by omega) (lam_q ∘ τ) mu_q
          (fun ρ ↦ rhsBar (extendPrefix a (ρ.trans τ) q)) = fun ρ ↦ sol_q (ρ.trans τ) :=
        mulVec_heteroMatrixT0_injective (fun r ↦ hlam_q (τ r)) hmu_q <|
          (hSub (m - 1 - j) (by omega) (lam_q ∘ τ) mu_q (fun r ↦ hlam_q (τ r)) hmu_q _).trans <|
            funext fun ρ ↦ ((hSub (m - 1 - j) (by omega) lam_q mu_q hlam_q hmu_q _) ▸
              mulVec_heteroMatrixT0_comp_perm (m - 1 - j) lam_q mu_q τ sol_q ρ).symm
      dsimp [vBar]; rw [hlam_comp, hmu_comp, hrhs_comp, heq_sol]; simp [sol_q]
    rw [hvBar_coset, hSub (m - 1 - j) (by omega) lam_q mu_q hlam_q hmu_q _, extendPrefix_refl]
private theorem heteroBackwardLoop_spec {m : ℕ} {lam : Fin m → ℝ} {muSum : ℝ}
    (hlam : ∀ i : Fin m, 0 < lam i) (hmu : 0 < muSum) (c0 : PermState m → ℝ)
    {subSolver : (m' : ℕ) → m' < m → (Fin m' → ℝ) → ℝ → (PermState m' → ℝ) → PermState m' → ℝ}
    (hSub : ∀ (m' : ℕ) (hm' : m' < m) (lam' : Fin m' → ℝ) (mu' : ℝ), (∀ i, 0 < lam' i) →
      0 < mu' → ∀ c, Matrix.mulVec (heteroMatrixT0 m' lam' mu') (subSolver m' hm' lam' mu' c) = c) :
    ∀ (j : ℕ) (hjm : j + 1 ≤ m) (vCurr : PermState m → ℝ),
      (∀ q, IsJIncreasing m (j + 1) q → (∑ p ∈ Finset.univ.filter (IsJIncreasing m (j + 1)),
        heteroMatrixTj m j lam (fun i ↦ if i.val = 0 then muSum else 0) q p * vCurr p) =
        heteroStageVec m c0 j q) → Matrix.mulVec (heteroMatrixT0 m lam muSum)
          (heteroBackwardLoop m lam muSum c0 subSolver j hjm vCurr) = c0
  | 0, hjm, vCurr, hCurr => funext fun q ↦ by
    have h0 := hCurr q (isJIncreasing_one m q)
    have huniv : Finset.univ.filter (IsJIncreasing m 1) = Finset.univ := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact isJIncreasing_one m p
    rw [Nat.zero_add, huniv, heteroMatrixTj_zero_eq_heteroMatrixT0, sum_muVec_eq (by omega) muSum,
      heteroStageVec_zero] at h0; exact h0
  | j + 1, hjm, vCurr, hCurr => heteroBackwardLoop_spec hlam hmu c0 hSub j (by omega) _ <|
      heteroBackwardStep_spec (by omega : 1 ≤ j + 1) hjm hlam hmu hSub
        (heteroStageVec m c0 j) vCurr (fun q hq ↦ by rw [← heteroStageVec_succ]; exact hCurr q hq)
/-- Correctness of the recursive solver: `heteroSolver m lam muSum c0` solves
`T_0 \mathbf{v}^{(0)} = \mathbf{c}^{(0)}` for all `m \ge 0` when `\lambda_i > 0` and
`\mu_{\mathrm{sum}} > 0`. -/
@[simp] theorem mulVec_heteroMatrixT0_heteroSolver {m : ℕ} {lam : Fin m → ℝ} {muSum : ℝ}
    (hlam : ∀ i : Fin m, 0 < lam i) (hmu : 0 < muSum) (c0 : PermState m → ℝ) :
    Matrix.mulVec (heteroMatrixT0 m lam muSum) (heteroSolver m lam muSum c0) = c0 := by
  induction m using Nat.strong_induction_on generalizing muSum with | ind m ih =>
    rw [heteroSolver]; split_ifs with hm
    · ext q; simp only [Matrix.mulVec, dotProduct]
      have huniv : (Finset.univ : Finset (PermState m)) = {q} := by
        ext p; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Equiv.ext fun x ↦ Fin.ext (by have := (p x).isLt; have := (q x).isLt; omega)
      rw [huniv, Finset.sum_singleton, heteroMatrixT0_of_le_one hm,
        mul_div_cancel₀ _ (ne_of_gt hmu)]
    · refine heteroBackwardLoop_spec hlam hmu c0
        (fun m' hm' _ _ hlam' hmu' c ↦ ih m' hm' hlam' hmu' c) (m - 1) (by omega) _ fun q hq ↦ ?_
      have hsub : m - 1 + 1 = m := by omega
      have hq_n : IsJIncreasing m m q := by rwa [hsub] at hq
      obtain rfl : q = Equiv.refl (Fin m) := eq_refl_of_isJIncreasing_self hq_n
      have hfilt : Finset.univ.filter (IsJIncreasing m (m - 1 + 1)) = {Equiv.refl (Fin m)} := by
        rw [hsub]; ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        exact ⟨eq_refl_of_isJIncreasing_self, fun h ↦ h ▸ isJIncreasing_refl m m⟩
      rw [hfilt, Finset.sum_singleton, heteroMatrixTj_pred_apply_refl (by omega),
        sum_muVec_eq (by omega) muSum, mul_div_cancel₀ _ (ne_of_gt hmu)]
/-- Characterization of `heteroSolver` as the unique solution of `T_0 \mathbf{v}^{(0)} = c_0`. -/
theorem eq_heteroSolver_iff_mulVec_heteroMatrixT0 {m : ℕ} {lam : Fin m → ℝ} {muSum : ℝ}
    (hlam : ∀ i : Fin m, 0 < lam i) (hmu : 0 < muSum) (v0 c0 : PermState m → ℝ) :
    v0 = heteroSolver m lam muSum c0 ↔ Matrix.mulVec (heteroMatrixT0 m lam muSum) v0 = c0 :=
  ⟨fun h ↦ h ▸ mulVec_heteroMatrixT0_heteroSolver hlam hmu c0, fun h ↦
    mulVec_heteroMatrixT0_injective hlam hmu
      (h.trans (mulVec_heteroMatrixT0_heteroSolver hlam hmu c0).symm)⟩
/-- Right-translation equivariance of `heteroSolver` under permutation relabelling of rates. -/
theorem heteroSolver_comp_perm {m : ℕ} {lam : Fin m → ℝ} {muSum : ℝ}
    (hlam : ∀ i : Fin m, 0 < lam i) (hmu : 0 < muSum) (σ : PermState m)
    (c0 : PermState m → ℝ) (q : PermState m) :
    heteroSolver m (lam ∘ σ) muSum (fun p ↦ c0 (p.trans σ)) q =
      heteroSolver m lam muSum c0 (q.trans σ) :=
  congrFun (((eq_heteroSolver_iff_mulVec_heteroMatrixT0 (fun i ↦ hlam (σ i)) hmu _ _).mpr <|
    funext fun p ↦ (mulVec_heteroMatrixT0_comp_perm m lam muSum σ (heteroSolver m lam muSum c0)
      p).trans (congrFun (mulVec_heteroMatrixT0_heteroSolver hlam hmu c0) (p.trans σ))).symm) q
/-- Total-sum identity `\sum_q v^{(0)}_q = (\sum_q c^{(0)}_q) / \mu_{\mathrm{sum}}`. -/
theorem sum_heteroSolver {m : ℕ} {lam : Fin m → ℝ} {muSum : ℝ}
    (hlam : ∀ i : Fin m, 0 < lam i) (hmu : 0 < muSum) (c0 : PermState m → ℝ) :
    ∑ q : PermState m, heteroSolver m lam muSum c0 q = (∑ q : PermState m, c0 q) / muSum :=
  sum_vec_of_mulVec_heteroMatrixT0 (mulVec_heteroMatrixT0_heteroSolver hlam hmu c0) (ne_of_gt hmu)
/-- Agreement between `\sum_q v^{(0)}_q` and `c^{(m-1)}_{(1,\dots,m)} / \mu_{\mathrm{sum}}`. -/
theorem sum_heteroSolver_eq_stageVec_div {m : ℕ} (hm : 1 ≤ m) {lam : Fin m → ℝ} {muSum : ℝ}
    (hlam : ∀ i : Fin m, 0 < lam i) (hmu : 0 < muSum) (c0 : PermState m → ℝ) :
    ∑ q : PermState m, heteroSolver m lam muSum c0 q =
      heteroStageVec m c0 (m - 1) (Equiv.refl (Fin m)) / muSum := by
  rw [sum_heteroSolver hlam hmu c0, heteroStageVec_pred_refl hm c0]
/-- Non-negativity of `heteroSolver` on non-negative right-hand side vectors. -/
theorem heteroSolver_nonneg {m : ℕ} {lam : Fin m → ℝ} {muSum : ℝ} (hlam : ∀ i : Fin m, 0 < lam i)
    (hmu : 0 < muSum) {c0 : PermState m → ℝ} (hc0 : ∀ q, 0 ≤ c0 q) (q : PermState m) :
    0 ≤ heteroSolver m lam muSum c0 q :=
  heteroMatrixT0_nonneg_of_mulVec_nonneg hlam hmu
    (fun p ↦ (congrFun (mulVec_heteroMatrixT0_heteroSolver hlam hmu c0) p).symm ▸ hc0 p) q
/-- Strict positivity of `heteroSolver` on strictly positive right-hand side vectors. -/
theorem heteroSolver_pos {m : ℕ} {lam : Fin m → ℝ} {muSum : ℝ} (hlam : ∀ i : Fin m, 0 < lam i)
    (hmu : 0 < muSum) {c0 : PermState m → ℝ} (hc0 : ∀ q, 0 < c0 q) (q : PermState m) :
    0 < heteroSolver m lam muSum c0 q :=
  heteroMatrixT0_pos_of_mulVec_pos hlam hmu
    (fun p ↦ (congrFun (mulVec_heteroMatrixT0_heteroSolver hlam hmu c0) p).symm ▸ hc0 p) q
/-! ### Constructive Block-Elimination Algorithm and Literal-Pseudocode Counterexamples -/
/-- On each fixed-suffix coset at level `a \ge 1`, any solution of `IsHeteroGeneralEqSolution`
coincides with the recursive `heteroSolver` output on that `(a!)`-variable subproblem. -/
theorem heteroGeneralEq_level_extendPrefix_eq_heteroSolver {n : ℕ} {lam mu : Fin n → ℝ}
    (hlam : ∀ i : Fin n, 0 < lam i) (hmu : ∀ i : Fin n, 0 < mu i)
    {v : PermState n → Fin (n + 1) → ℝ} (hv : IsHeteroGeneralEqSolution n lam mu v)
    (a : Fin n) (ha : 1 ≤ a.val) (p₀ : PermState n) :
    (fun τ : PermState a.val ↦ v (extendPrefix a τ p₀) a.succ) =
      heteroSolver a.val (fun r : Fin a.val ↦ lam (p₀ ⟨r.val, lt_trans r.isLt a.isLt⟩))
        ((∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ a ≤ l), lam (p₀ l)) +
          ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l < a), mu (p₀ l))
        (fun σ : PermState a.val ↦ heteroStationaryDist lam (extendPrefix a σ p₀) +
          (∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ b < a),
            mu (extendPrefix a σ p₀ b) * v (extendPrefix a σ p₀) b.succ) +
          heteroFirstRate lam (extendPrefix a σ p₀) *
            ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ a ≤ j),
              v (permHInv j (extendPrefix a σ p₀)) (Fin.succ ⟨a.val - 1, by omega⟩)) :=
  (eq_heteroSolver_iff_mulVec_heteroMatrixT0 (fun _ ↦ hlam _) (levelCosetMuSum_pos hlam hmu a p₀)
    _ _).mpr <| funext fun σ ↦
      (mulVec_heteroLevelMatrix_extendPrefix n lam mu a p₀ (fun p ↦ v p a.succ) σ).symm.trans
        (heteroGeneralEq_level_succ hv a ha (extendPrefix a σ p₀))
/-- At monitor level `0`, any solution of `IsHeteroGeneralEqSolution` coincides with `heteroSolver`
on size `n`. -/
theorem heteroGeneralEq_level_zero_eq_heteroSolver {n : ℕ} [NeZero n] {lam mu : Fin n → ℝ}
    (hlam : ∀ i : Fin n, 0 < lam i) (hmu : ∀ i : Fin n, 0 < mu i)
    {v : PermState n → Fin (n + 1) → ℝ} (hv : IsHeteroGeneralEqSolution n lam mu v) :
    (fun q : PermState n ↦ v q 0) = heteroSolver n lam (∑ l : Fin n, mu l)
      (fun q ↦ heteroStationaryDist lam q + ∑ b : Fin n, mu (q b) * v q b.succ) :=
  (eq_heteroSolver_iff_mulVec_heteroMatrixT0 hlam
    (Finset.sum_pos (fun l _ ↦ hmu l) ⟨0, Finset.mem_univ 0⟩) _ _).mpr
    (funext (heteroGeneralEq_level_zero hv))
/-- Constructive server-level solver (`k = 0, \dots, n - 1`) solving each fixed-suffix coset of size
`k!` via `heteroSolver` with repaired constant update `- T(\overline{N}, N)\mathbf{v}(N)`. -/
noncomputable def heteroAlg2Level (n : ℕ) (lam mu : Fin n → ℝ) (k : ℕ) (hk : k < n) :
    PermState n → ℝ :=
  if _ : k = 0 then fun q ↦ heteroStationaryDist lam q / ∑ l : Fin n, lam (q l)
  else let a : Fin n := ⟨k, hk⟩
    let rhs : PermState n → ℝ := fun p ↦ heteroStationaryDist lam p +
      (∑ b : Fin k, mu (p ⟨b.val, lt_trans b.isLt hk⟩) *
        (have : b.val < k := b.isLt; heteroAlg2Level n lam mu b.val (lt_trans b.isLt hk) p)) +
      heteroFirstRate lam p * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ a ≤ j),
        heteroAlg2Level n lam mu (k - 1) (by omega) (permHInv j p)
    fun q ↦ heteroSolver a.val (fun r : Fin a.val ↦ lam (q ⟨r.val, lt_trans r.isLt a.isLt⟩))
      ((∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ a ≤ l), lam (q l)) +
        ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l < a), mu (q l))
      (fun τ : PermState a.val ↦ rhs (extendPrefix a τ q)) (Equiv.refl (Fin a.val))
termination_by k
/-- Constructive `(n + 1)!`-variable correlation solution assembling `heteroAlg2Level` and level-`0`
`heteroSolver`. -/
noncomputable def heteroAlg2Solution (n : ℕ) (lam mu : Fin n → ℝ) (q : PermState n)
    (i : Fin (n + 1)) : ℝ := Fin.cases (heteroSolver n lam (∑ l : Fin n, mu l)
    (fun p ↦ heteroStationaryDist lam p +
      ∑ b : Fin n, mu (p b) * heteroAlg2Level n lam mu b.val b.isLt p) q)
    (fun a ↦ heteroAlg2Level n lam mu a.val a.isLt q) i
/-- Constructive heterogeneous network average Age of Information `\sum_q v_{q, 0}`. -/
noncomputable def heteroAlg2AoI (n : ℕ) (lam mu : Fin n → ℝ) : ℝ :=
  shsAverageAoI (heteroAlg2Solution n lam mu)
private theorem heteroSolver_coset_eval {n : ℕ} {lam mu : Fin n → ℝ}
    (hlam : ∀ i : Fin n, 0 < lam i) (hmu : ∀ i : Fin n, 0 < mu i)
    (a : Fin n) (rhs : PermState n → ℝ) (p₀ : PermState n) (σ : PermState a.val) :
    heteroSolver a.val
      (fun r : Fin a.val ↦ lam (extendPrefix a σ p₀ ⟨r.val, lt_trans r.isLt a.isLt⟩))
      ((∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ a ≤ l), lam (extendPrefix a σ p₀ l)) +
        ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l < a), mu (extendPrefix a σ p₀ l))
      (fun τ : PermState a.val ↦ rhs (extendPrefix a τ (extendPrefix a σ p₀)))
      (Equiv.refl (Fin a.val)) =
    heteroSolver a.val (fun r : Fin a.val ↦ lam (p₀ ⟨r.val, lt_trans r.isLt a.isLt⟩))
      ((∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ a ≤ l), lam (p₀ l)) +
        ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l < a), mu (p₀ l))
      (fun τ : PermState a.val ↦ rhs (extendPrefix a τ p₀)) σ := by
  let lam₀ : Fin a.val → ℝ := fun r ↦ lam (p₀ ⟨r.val, lt_trans r.isLt a.isLt⟩)
  have hlam_comp : (fun r : Fin a.val ↦
      lam (extendPrefix a σ p₀ ⟨r.val, lt_trans r.isLt a.isLt⟩)) = lam₀ ∘ σ := funext fun r ↦
    congrArg lam (extendPrefix_apply_of_lt a σ p₀ (m := ⟨r.val, lt_trans r.isLt a.isLt⟩) r.isLt)
  have hmu_comp : ((∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ a ≤ l),
        lam (extendPrefix a σ p₀ l)) +
      ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l < a), mu (extendPrefix a σ p₀ l)) =
      (∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ a ≤ l), lam (p₀ l)) +
        ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l < a), mu (p₀ l) := by
    congr 1
    · exact Finset.sum_congr rfl fun l hl ↦
        congrArg lam (extendPrefix_apply_of_le a σ p₀ (Finset.mem_filter.mp hl).2)
    · rw [sum_filter_lt_eq_sum_fin a (fun l ↦ mu (extendPrefix a σ p₀ l)),
        sum_filter_lt_eq_sum_fin a (fun l ↦ mu (p₀ l)), Finset.sum_congr rfl fun r _ ↦ congrArg mu
          (extendPrefix_apply_of_lt a σ p₀ (m := ⟨r.val, lt_trans r.isLt a.isLt⟩) r.isLt)]
      exact Equiv.sum_comp σ (fun r : Fin a.val ↦ mu (p₀ ⟨r.val, lt_trans r.isLt a.isLt⟩))
  have hrhs_comp : (fun τ : PermState a.val ↦ rhs (extendPrefix a τ (extendPrefix a σ p₀))) =
      fun τ : PermState a.val ↦ rhs (extendPrefix a (τ.trans σ) p₀) :=
    funext fun τ ↦ congrArg rhs (extendPrefix_extendPrefix a τ σ p₀)
  rw [hlam_comp, hmu_comp, hrhs_comp, heteroSolver_comp_perm (fun _ ↦ hlam _)
    (levelCosetMuSum_pos hlam hmu a p₀) σ (fun τ ↦ rhs (extendPrefix a τ p₀)) (Equiv.refl _)]; rfl
/-- Correctness of the constructive block-elimination solution: `heteroAlg2Solution n lam mu`
solves `IsHeteroGeneralEqSolution n lam mu` (`T \mathbf{v} = \boldsymbol{\pi}`). -/
theorem isHeteroGeneralEqSolution_heteroAlg2Solution {n : ℕ} [NeZero n] {lam mu : Fin n → ℝ}
    (hlam : ∀ i : Fin n, 0 < lam i) (hmu : ∀ i : Fin n, 0 < mu i) :
    IsHeteroGeneralEqSolution n lam mu (heteroAlg2Solution n lam mu) := by
  rw [isHeteroGeneralEqSolution_iff_level_eqs]
  refine ⟨fun a ha0 q ↦ ?_, fun a ha1 q ↦ ?_, fun q ↦ ?_⟩
  · dsimp [heteroAlg2Solution]; rw [heteroAlg2Level, dite_eq_left_iff.mpr fun h ↦ (h ha0).elim,
      mul_div_cancel₀ _ (ne_of_gt (Finset.sum_pos (fun l _ ↦ hlam (q l)) ⟨0, Finset.mem_univ 0⟩))]
  · dsimp [heteroAlg2Solution]; let rhs : PermState n → ℝ := fun p ↦ heteroStationaryDist lam p +
      (∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ b < a),
        mu (p b) * heteroAlg2Level n lam mu b.val b.isLt p) +
      heteroFirstRate lam p * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ a ≤ j),
        heteroAlg2Level n lam mu (a.val - 1) (by omega) (permHInv j p)
    have hcoset : (fun σ : PermState a.val ↦
        heteroAlg2Level n lam mu a.val a.isLt (extendPrefix a σ q)) =
        heteroSolver a.val (fun r : Fin a.val ↦ lam (q ⟨r.val, lt_trans r.isLt a.isLt⟩))
          ((∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ a ≤ l), lam (q l)) +
            ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l < a), mu (q l))
          (fun τ : PermState a.val ↦ rhs (extendPrefix a τ q)) := by
      funext σ; conv_lhs => rw [heteroAlg2Level]
      rw [dite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]; dsimp only
      have hrhs_eq : ∀ p : PermState n, (heteroStationaryDist lam p +
          (∑ b : Fin a.val, mu (p ⟨b.val, lt_trans b.isLt a.isLt⟩) *
            heteroAlg2Level n lam mu b.val (lt_trans b.isLt a.isLt) p) +
          heteroFirstRate lam p * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ a ≤ j),
            heteroAlg2Level n lam mu (a.val - 1) (by omega) (permHInv j p)) = rhs p := fun p ↦ by
        dsimp [rhs]; rw [sum_filter_lt_eq_sum_fin a]
      simp_rw [hrhs_eq]; exact heteroSolver_coset_eval hlam hmu a rhs q σ
    have hmv := mulVec_heteroLevelMatrix_extendPrefix n lam mu a q
      (fun p ↦ heteroAlg2Level n lam mu a.val a.isLt p) (Equiv.refl (Fin a.val))
    rw [extendPrefix_refl, hcoset] at hmv
    exact hmv.trans ((congrFun (mulVec_heteroMatrixT0_heteroSolver (fun _ ↦ hlam _)
      (levelCosetMuSum_pos hlam hmu a q) _) (Equiv.refl _)).trans (by simp [rhs]))
  · dsimp [heteroAlg2Solution]; exact congrFun (mulVec_heteroMatrixT0_heteroSolver hlam
      (Finset.sum_pos (fun l _ ↦ hmu l) ⟨0, Finset.mem_univ 0⟩) _) q
/-- Vanishing of the same-level off-coset coupling `T((q, a + 1), (p, a + 1))` between distinct
fixed-suffix cosets. -/
theorem sum_heteroMatrixT_sameLevel_offCoset_eq_zero (n : ℕ) (lam mu : Fin n → ℝ) (a : Fin n)
    (p₀ q : PermState n) (w : PermState n → ℝ) (hsuf : ∃ m : Fin n, a ≤ m ∧ q m ≠ p₀ m) :
    (∑ p ∈ Finset.univ.filter (fun p : PermState n ↦ ∀ m : Fin n, a ≤ m → p m = p₀ m),
      heteroMatrixT n lam mu (q, a.succ) (p, a.succ) * w p) = 0 :=
  Finset.sum_eq_zero fun p hp ↦ by obtain ⟨m, ham, hqm⟩ := hsuf; rw [← heteroLevelMatrix_def,
    heteroLevelMatrix_eq_zero_of_suffix_ne n lam mu a
      ⟨m, ham, by rwa [(Finset.mem_filter.mp hp).2 m ham]⟩, zero_mul]
/-- Same-level-`\overline{N}` variant vector leaving `\mathbf{c} = \boldsymbol{\pi}` on every coset
and on monitor coordinate `0`. -/
noncomputable def heteroAlg2LiteralSameLevelV (n : ℕ) (lam mu : Fin n → ℝ) (q : PermState n)
    (i : Fin (n + 1)) : ℝ :=
  Fin.cases (heteroSolver n lam (∑ l : Fin n, mu l) (heteroStationaryDist lam) q)
    (fun a ↦ heteroSolver a.val (fun r : Fin a.val ↦ lam (q ⟨r.val, lt_trans r.isLt a.isLt⟩))
      ((∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ a ≤ l), lam (q l)) +
        ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l < a), mu (q l))
      (fun τ : PermState a.val ↦ heteroStationaryDist lam (extendPrefix a τ q))
      (Equiv.refl (Fin a.val))) i
/-- Average AoI output of the same-level-`\overline{N}` variant. -/
noncomputable def heteroAlg2LiteralSameLevelAoI (n : ℕ) (lam mu : Fin n → ℝ) : ℝ :=
  shsAverageAoI (heteroAlg2LiteralSameLevelV n lam mu)
/-- Plus-sign server-level solver updating `\mathbf{c}(\overline{N})` via
`+ T(\overline{N}, N)\mathbf{v}(N)` across previously solved levels. -/
noncomputable def heteroAlg2LiteralPlusLevel (n : ℕ) (lam mu : Fin n → ℝ) (k : ℕ) (hk : k < n) :
    PermState n → ℝ :=
  if _ : k = 0 then fun q ↦ heteroStationaryDist lam q / ∑ l : Fin n, lam (q l)
  else let a : Fin n := ⟨k, hk⟩
    let rhsPlus : PermState n → ℝ := fun p ↦ heteroPiVec n lam (p, a.succ) +
      ∑ p' : PermState n, ∑ b : Fin k,
        heteroMatrixT n lam mu (p, a.succ) (p', (⟨b.val, lt_trans b.isLt hk⟩ : Fin n).succ) *
          (have : b.val < k := b.isLt
           heteroAlg2LiteralPlusLevel n lam mu b.val (lt_trans b.isLt hk) p')
    fun q ↦ heteroSolver a.val (fun r : Fin a.val ↦ lam (q ⟨r.val, lt_trans r.isLt a.isLt⟩))
      ((∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ a ≤ l), lam (q l)) +
        ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l < a), mu (q l))
      (fun τ : PermState a.val ↦ rhsPlus (extendPrefix a τ q)) (Equiv.refl (Fin a.val))
termination_by k
/-- Plus-sign `(n + 1)!`-variable vector updating `\mathbf{c}((p, 0))` via
`\pi_p + \sum_{p', b} T((p, 0), (p', b + 1)) v_{p', b + 1}`. -/
noncomputable def heteroAlg2LiteralPlusSignV (n : ℕ) (lam mu : Fin n → ℝ) (q : PermState n)
    (i : Fin (n + 1)) : ℝ := Fin.cases (heteroSolver n lam (∑ l : Fin n, mu l)
    (fun p ↦ heteroPiVec n lam (p, 0) + ∑ p' : PermState n, ∑ b : Fin n,
      heteroMatrixT n lam mu (p, 0) (p', b.succ) *
        heteroAlg2LiteralPlusLevel n lam mu b.val b.isLt p') q)
    (fun a ↦ heteroAlg2LiteralPlusLevel n lam mu a.val a.isLt q) i
/-- Average AoI output of the `+ T(\overline{N}, N)\mathbf{v}(N)` variant. -/
noncomputable def heteroAlg2LiteralPlusSignAoI (n : ℕ) (lam mu : Fin n → ℝ) : ℝ :=
  shsAverageAoI (heteroAlg2LiteralPlusSignV n lam mu)
/-! ### Main Heterogeneous Network AoI Characterization and Trajectory Convergence -/
/-- Strict positivity of every coordinate of any solution to `IsHeteroGeneralEqSolution` when
`n \ge 1` and all arrival and service rates are strictly positive. -/
theorem heteroGeneral_solution_pos {n : ℕ} [NeZero n] {lam mu : Fin n → ℝ}
    (hlam : ∀ i : Fin n, 0 < lam i) (hmu : ∀ i : Fin n, 0 < mu i)
    {v : PermState n → Fin (n + 1) → ℝ} (hv : IsHeteroGeneralEqSolution n lam mu v) :
    ∀ (q : PermState n) (i : Fin (n + 1)), 0 < v q i := by
  have hsucc : ∀ (m : ℕ) (hm : m < n) (q : PermState n), 0 < v q (Fin.succ ⟨m, hm⟩) := by
    intro m; induction m using Nat.strong_induction_on with | ind m ih =>
      intro hm q; by_cases hm0 : m = 0
      · have hrow := heteroGeneralEq_level_one hv ⟨m, hm⟩ hm0 q
        exact (pos_iff_pos_of_mul_pos (hrow.symm ▸ heteroStationaryDist_pos hlam q)).mp
          (Finset.sum_pos (fun l _ ↦ hlam (q l)) ⟨0, Finset.mem_univ 0⟩)
      · let a : Fin n := ⟨m, hm⟩; have ha_val : a.val = m := rfl
        have hsol := heteroGeneralEq_level_extendPrefix_eq_heteroSolver hlam hmu hv a
          (Nat.pos_of_ne_zero hm0) q
        have hrhs : ∀ σ : PermState a.val, 0 < heteroStationaryDist lam (extendPrefix a σ q) +
            (∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ b < a),
              mu (extendPrefix a σ q b) * v (extendPrefix a σ q) b.succ) +
            heteroFirstRate lam (extendPrefix a σ q) *
              ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ a ≤ j),
                v (permHInv j (extendPrefix a σ q)) (Fin.succ ⟨a.val - 1, by omega⟩) := fun σ ↦
          add_pos (add_pos_of_pos_of_nonneg (heteroStationaryDist_pos hlam _)
            (Finset.sum_nonneg fun b hb ↦ mul_nonneg (le_of_lt (hmu _))
              (le_of_lt (ih b.val (Finset.mem_filter.mp hb).2 b.isLt _))))
            (by rw [heteroFirstRate_eq]; exact mul_pos (hlam _) (Finset.sum_pos
              (fun j _ ↦ ih (a.val - 1) (by omega) (by omega) _)
              ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, le_rfl⟩⟩))
        have hpos := heteroSolver_pos
          (lam := fun r : Fin a.val ↦ lam (q ⟨r.val, lt_trans r.isLt a.isLt⟩))
          (fun _ ↦ hlam _) (levelCosetMuSum_pos hlam hmu a q) hrhs (Equiv.refl (Fin a.val))
        rwa [← congrFun hsol (Equiv.refl (Fin a.val)), extendPrefix_refl] at hpos
  intro q i; induction i using Fin.cases with
  | zero => rw [congrFun (heteroGeneralEq_level_zero_eq_heteroSolver hlam hmu hv) q]
            exact heteroSolver_pos hlam (Finset.sum_pos (fun l _ ↦ hmu l) ⟨0, Finset.mem_univ 0⟩)
              (fun p ↦ add_pos (heteroStationaryDist_pos hlam p) (Finset.sum_pos (fun b _ ↦
                mul_pos (hmu (p b)) (hsucc b.val b.isLt p)) ⟨0, Finset.mem_univ 0⟩)) q
  | succ a => exact hsucc a.val a.isLt q
/-- Strict positivity of every entry of the constructive `heteroAlg2Solution`. -/
theorem heteroAlg2Solution_pos {n : ℕ} [NeZero n] {lam mu : Fin n → ℝ}
    (hlam : ∀ i : Fin n, 0 < lam i) (hmu : ∀ i : Fin n, 0 < mu i)
    (q : PermState n) (i : Fin (n + 1)) : 0 < heteroAlg2Solution n lam mu q i :=
  heteroGeneral_solution_pos hlam hmu (isHeteroGeneralEqSolution_heteroAlg2Solution hlam hmu) q i
/-- Existence and uniqueness of the solution to `IsHeteroGeneralEqSolution n lam mu`, explicitly
witnessed by `heteroAlg2Solution n lam mu`. -/
theorem heteroGeneral_existsUnique_solution {n : ℕ} [NeZero n] {lam mu : Fin n → ℝ}
    (hlam : ∀ i : Fin n, 0 < lam i) (hmu : ∀ i : Fin n, 0 < mu i) :
    ∃! v : PermState n → Fin (n + 1) → ℝ, IsHeteroGeneralEqSolution n lam mu v := by
  refine ⟨heteroAlg2Solution n lam mu, isHeteroGeneralEqSolution_heteroAlg2Solution hlam hmu,
    fun v hv ↦ ?_⟩
  have hinj := mulVec_heteroMatrixT_injective hlam hmu <|
    ((isHeteroGeneralEqSolution_iff_mulVec_heteroMatrixT n lam mu v).mp hv).trans
      ((isHeteroGeneralEqSolution_iff_mulVec_heteroMatrixT n lam mu
        (heteroAlg2Solution n lam mu)).mp
          (isHeteroGeneralEqSolution_heteroAlg2Solution hlam hmu)).symm
  ext q i; exact congrFun hinj (q, i)
/-- Average Age of Information identity for any solution `v` of `IsHeteroGeneralEqSolution`. -/
theorem heteroGeneral_aoi_eq {n : ℕ} [NeZero n] {lam mu : Fin n → ℝ}
    (hlam : ∀ i : Fin n, 0 < lam i) (hmu : ∀ i : Fin n, 0 < mu i)
    {v : PermState n → Fin (n + 1) → ℝ} (hv : IsHeteroGeneralEqSolution n lam mu v) :
    shsAverageAoI v = heteroAlg2AoI n lam mu ∧ shsAverageAoI v =
      (1 + ∑ q : PermState n, ∑ b : Fin n, mu (q b) * v q b.succ) / ∑ l : Fin n, mu l := by
  obtain ⟨_, _, huniq⟩ := heteroGeneral_existsUnique_solution (mu := mu) hlam hmu
  have hv_eq : v = heteroAlg2Solution n lam mu :=
    (huniq v hv).trans (huniq _ (isHeteroGeneralEqSolution_heteroAlg2Solution hlam hmu)).symm
  refine ⟨by rw [hv_eq]; rfl, ?_⟩; rw [shsAverageAoI_def, Finset.sum_congr rfl fun q _ ↦
      congrFun (heteroGeneralEq_level_zero_eq_heteroSolver hlam hmu hv) q,
    sum_heteroSolver hlam (Finset.sum_pos (fun l _ ↦ hmu l) ⟨0, Finset.mem_univ 0⟩),
    Finset.sum_add_distrib, sum_heteroStationaryDist hlam]
/-- Strict positivity of every solution to Yates's SHS balance equations on `heteroSHS n lam mu`. -/
theorem heteroSHS_yatesBalance_pos {n : ℕ} [NeZero n] {lam mu : Fin n → ℝ}
    (hlam : ∀ i : Fin n, 0 < lam i) (hmu : ∀ i : Fin n, 0 < mu i)
    {v : PermState n → Fin (n + 1) → ℝ}
    (hv : (heteroSHS n lam mu).IsYatesBalance (heteroStationaryDist lam) v)
    (q : PermState n) (i : Fin (n + 1)) : 0 < v q i := by
  have hpos := heteroGeneral_solution_pos hlam hmu
    ((isYatesBalance_heteroSHS_iff_isHeteroGeneralEqSolution n lam mu v).mp hv)
  rw [← heteroUnreorder_heteroReorder v]; cases i using Fin.cases with
  | zero => simpa using hpos q 0 | succ s => simpa using hpos q (Fin.succ (q.symm s))
/-- Existence and uniqueness of the non-negative Yates SHS solution on `heteroSHS n lam mu`,
witnessed by `heteroUnreorder (heteroAlg2Solution n lam mu)`. -/
theorem heteroSHS_existsUnique_yatesSolution {n : ℕ} [NeZero n] {lam mu : Fin n → ℝ}
    (hlam : ∀ i : Fin n, 0 < lam i) (hmu : ∀ i : Fin n, 0 < mu i) :
    ∃! v : PermState n → Fin (n + 1) → ℝ,
      (heteroSHS n lam mu).IsYatesSolution (heteroStationaryDist lam) v := by
  let v_shs := heteroUnreorder (heteroAlg2Solution n lam mu)
  have hv_sol : (heteroSHS n lam mu).IsYatesSolution (heteroStationaryDist lam) v_shs := by
    rw [isYatesSolution_heteroSHS_iff, heteroReorder_heteroUnreorder]
    exact ⟨fun q i ↦ le_of_lt (heteroAlg2Solution_pos hlam hmu q i),
      isHeteroGeneralEqSolution_heteroAlg2Solution hlam hmu⟩
  refine ⟨v_shs, hv_sol, fun v hv ↦ ?_⟩
  obtain ⟨_, _, huniq⟩ := heteroGeneral_existsUnique_solution (mu := mu) hlam hmu
  rw [← heteroUnreorder_heteroReorder v,
    (huniq (heteroReorder v) ((isYatesSolution_heteroSHS_iff n lam mu v).mp hv).2).trans
      (huniq _ (isHeteroGeneralEqSolution_heteroAlg2Solution hlam hmu)).symm]
/-- Steady-state characterization and average Age of Information formula for the single-source
`n`-server heterogeneous LCFS-with-preemption network. -/
theorem heteroSHS_average_aoi_eq {n : ℕ} [NeZero n] {lam mu : Fin n → ℝ}
    (hlam : ∀ i : Fin n, 0 < lam i) (hmu : ∀ i : Fin n, 0 < mu i) :
    let v_alg := heteroAlg2Solution n lam mu; let v_shs := heteroUnreorder v_alg
    (heteroSHS n lam mu).IsStationaryDist (heteroStationaryDist lam) ∧
    (heteroSHS n lam mu).IsYatesSolution (heteroStationaryDist lam) v_shs ∧
    Matrix.mulVec (heteroMatrixT n lam mu) (fun idx ↦ v_alg idx.1 idx.2) = heteroPiVec n lam ∧
    (∀ v : PermState n → Fin (n + 1) → ℝ,
      (heteroSHS n lam mu).IsYatesBalance (heteroStationaryDist lam) v → v = v_shs) ∧
    shsAverageAoI v_shs = heteroAlg2AoI n lam mu ∧ heteroAlg2AoI n lam mu =
      (1 + ∑ q : PermState n, ∑ k : Fin n, mu (q k) * v_shs q (Fin.succ (q k))) /
        ∑ i : Fin n, mu i := by
  dsimp only; have halg := isHeteroGeneralEqSolution_heteroAlg2Solution hlam hmu
  obtain ⟨_, _, huniq⟩ := heteroSHS_existsUnique_yatesSolution (mu := mu) hlam hmu
  have hv_shs : (heteroSHS n lam mu).IsYatesSolution (heteroStationaryDist lam)
      (heteroUnreorder (heteroAlg2Solution n lam mu)) := by
    rw [isYatesSolution_heteroSHS_iff, heteroReorder_heteroUnreorder]
    exact ⟨fun q i ↦ le_of_lt (heteroAlg2Solution_pos hlam hmu q i), halg⟩
  refine ⟨isStationaryDist_heteroSHS hlam, hv_shs,
    (isHeteroGeneralEqSolution_iff_mulVec_heteroMatrixT n lam mu _).mp halg, fun v hv ↦
      (huniq v ((SHS.isYatesSolution_def _ _ _).mpr
        ⟨fun q i ↦ le_of_lt (heteroSHS_yatesBalance_pos hlam hmu hv q i), hv⟩)).trans
        (huniq _ hv_shs).symm, shsAverageAoI_heteroUnreorder _, ?_⟩
  simpa [heteroAlg2AoI, heteroUnreorder_succ, Equiv.symm_apply_apply] using
    (heteroGeneral_aoi_eq hlam hmu halg).2
/-- Forward moment-trajectory convergence and average Age of Information for the `n`-server
heterogeneous network on `heteroSHS n lam mu`. -/
theorem heteroSHS_trajectory_average_aoi_eq {n : ℕ} [NeZero n] {lam mu : Fin n → ℝ}
    {π : ℝ → PermState n → ℝ} {v_traj : ℝ → PermState n → Fin (n + 1) → ℝ}
    (hlam : ∀ i : Fin n, 0 < lam i) (hmu : ∀ i : Fin n, 0 < mu i)
    (hODE : (heteroSHS n lam mu).IsSHSMomentODE π v_traj)
    (hπ_lim : ∀ q, Tendsto (fun t ↦ π t q) atTop (nhds (heteroStationaryDist lam q))) :
    (∀ q i, Tendsto (fun t ↦ v_traj t q i) atTop
      (nhds (heteroUnreorder (heteroAlg2Solution n lam mu) q i))) ∧
    HasEnsembleAverageAoI (fun t ↦ ∑ q : PermState n, v_traj t q 0) (heteroAlg2AoI n lam mu) ∧
    HasTimeAverageAoI (fun t ↦ ∑ q : PermState n, v_traj t q 0) (heteroAlg2AoI n lam mu) := by
  obtain ⟨hπ_stat, hv_sol, _, _, hshs_aoi, _⟩ := heteroSHS_average_aoi_eq (mu := mu) hlam hmu
  obtain ⟨_, _, hv_lim, hens, htime⟩ := (heteroSHS n lam mu).yates_shs_average_aoi
    (heteroSHS_rate_nonneg (fun i ↦ (hlam i).le) (fun i ↦ (hmu i).le))
    (heteroSHS_A_nonneg n lam mu)
    (fun q i ↦ by rw [heteroSHS_b_apply, one_mul]; exact heteroStationaryDist_pos hlam q)
    hπ_stat hv_sol hODE hπ_lim
  rw [hshs_aoi] at hens htime; exact ⟨hv_lim, hens, htime⟩
/-! ### Unit-Rate `n = 2` Evaluation and Counterexamples to Literal Pseudocode Variants -/
private theorem card_permState_two : Fintype.card (PermState 2) = 2 := by
  rw [Fintype.card_perm, Fintype.card_fin]; rfl
private theorem unitRate2_apply (x : Fin 2) : (![1, 1] : Fin 2 → ℝ) x = 1 := by fin_cases x <;> rfl
private theorem unitRate2_pos (i : Fin 2) : 0 < (![1, 1] : Fin 2 → ℝ) i := by
  rw [unitRate2_apply]; norm_num
private theorem heteroStationaryDist_n2_unit (q : PermState 2) :
    heteroStationaryDist ![1, 1] q = 1 / 2 := by
  have hneq10 : permHInv (1 : Fin 2) q ≠ permHInv 0 q := by
    rw [permHInv_zero]; exact fun h ↦ permH_ne_self_of_pos (by decide : 1 ≤ (1 : Fin 2).val) q
      ((eq_permH_iff_eq_permHInv 1 q q).mpr h.symm).symm
  have hinj : Function.Injective (fun i : Fin 2 ↦ permHInv i q) := by
    intro i j hij; fin_cases i <;> fin_cases j <;>
      first | rfl | exact (hneq10 hij.symm).elim | exact (hneq10 hij).elim
  have hbij : Function.Bijective (fun i : Fin 2 ↦ permHInv i q) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hinj, by rw [Fintype.card_fin, card_permState_two]⟩
  have hsum : (∑ i : Fin 2, heteroStationaryDist ![1, 1] (permHInv i q)) = 1 :=
    (Fintype.sum_bijective _ hbij _ _ fun _ ↦ rfl).trans (sum_heteroStationaryDist unitRate2_pos)
  have hbal := heteroStationaryDist_balance unitRate2_pos q
  simp only [unitRate2_apply, Fin.sum_univ_two, hsum, mul_one] at hbal; linarith
/-- Explicit evaluation on `n = 2` with unit arrival and service rates: the constructive repaired
solution `heteroAlg2AoI 2 ![1, 1] ![1, 1]` yields `AoI = 5 / 4`. -/
theorem heteroAlg2AoI_n2_unit_rates : heteroAlg2AoI 2 ![1, 1] ![1, 1] = 5 / 4 := by
  have hl0 : ∀ q : PermState 2, heteroAlg2Level 2 ![1, 1] ![1, 1] 0 (by decide) q = 1 / 4 := by
    intro q; rw [heteroAlg2Level, dite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
      heteroStationaryDist_n2_unit]; simp only [unitRate2_apply, Fin.sum_univ_two]; norm_num
  have hl1 : ∀ q : PermState 2, heteroAlg2Level 2 ![1, 1] ![1, 1] 1 (by decide) q = 1 / 2 := by
    intro q; rw [heteroAlg2Level, dite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]; dsimp only
    rw [heteroSolver, dite_eq_left_iff.mpr fun h ↦ (h (by decide)).elim]
    have h1eq : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
    have hf_lt : Finset.univ.filter (fun b : Fin 2 ↦ b < (1 : Fin 2)) = {0} := by decide
    have hf_ge : Finset.univ.filter (fun j : Fin 2 ↦ (1 : Fin 2) ≤ j) = {1} := by decide
    rw [extendPrefix_refl, heteroStationaryDist_n2_unit, h1eq, hf_lt, hf_ge, Fin.sum_univ_one]
    simp only [Finset.sum_singleton, heteroFirstRate_eq, unitRate2_apply, Fin.val_zero]
    rw [hl0, hl0]; norm_num
  rw [heteroAlg2AoI, shsAverageAoI_def]
  change (∑ q : PermState 2, heteroSolver 2 ![1, 1] (∑ l : Fin 2, (![1, 1] : Fin 2 → ℝ) l) _ q) = _
  rw [sum_heteroSolver unitRate2_pos (by simp [unitRate2_apply])]
  have hconst : ∀ p : PermState 2,
      heteroStationaryDist ![1, 1] p + (∑ b : Fin 2, (![1, 1] : Fin 2 → ℝ) (p b) *
        heteroAlg2Level 2 ![1, 1] ![1, 1] b.val b.isLt p) = 5 / 4 := fun p ↦ by
    rw [heteroStationaryDist_n2_unit, Fin.sum_univ_two]; simp only [unitRate2_apply, one_mul]
    dsimp only [Fin.val_zero, Fin.val_one]; rw [hl0 p, hl1 p]; norm_num
  rw [Finset.sum_congr rfl fun p _ ↦ hconst p, Finset.sum_const, Finset.card_univ,
    card_permState_two, Fin.sum_univ_two]; simp only [unitRate2_apply]; norm_num
/-- Unit-rate `n = 2` evaluation showing that restricting `\overline{N}` to the same second index
yields `AoI = 1 / 2 \ne 5 / 4` and fails `IsHeteroGeneralEqSolution`. -/
theorem heteroAlg2LiteralSameLevelAoI_n2 :
    heteroAlg2LiteralSameLevelAoI 2 ![1, 1] ![1, 1] = 1 / 2 ∧
    heteroAlg2LiteralSameLevelAoI 2 ![1, 1] ![1, 1] ≠ heteroAlg2AoI 2 ![1, 1] ![1, 1] ∧
    ¬ IsHeteroGeneralEqSolution 2 ![1, 1] ![1, 1]
        (heteroAlg2LiteralSameLevelV 2 ![1, 1] ![1, 1]) := by
  have hval : heteroAlg2LiteralSameLevelAoI 2 ![1, 1] ![1, 1] = 1 / 2 := by
    rw [heteroAlg2LiteralSameLevelAoI, shsAverageAoI_def]
    change (∑ q : PermState 2, heteroSolver 2 ![1, 1] (∑ l : Fin 2, (![1, 1] : Fin 2 → ℝ) l)
      (heteroStationaryDist ![1, 1]) q) = 1 / 2
    rw [sum_heteroSolver unitRate2_pos (by simp [unitRate2_apply]),
      sum_heteroStationaryDist unitRate2_pos]
    simp only [unitRate2_apply, Fin.sum_univ_two]; norm_num
  have hne : heteroAlg2LiteralSameLevelAoI 2 ![1, 1] ![1, 1] ≠
      heteroAlg2AoI 2 ![1, 1] ![1, 1] := by rw [hval, heteroAlg2AoI_n2_unit_rates]; norm_num
  exact ⟨hval, hne, fun hsol ↦ hne (heteroGeneral_aoi_eq unitRate2_pos unitRate2_pos hsol).1⟩
/-- Unit-rate `n = 2` evaluation showing that adding `+ T(\overline{N}, N)\mathbf{v}(N)` across
solved levels yields `AoI = 1 / 4 \ne 5 / 4` and fails `IsHeteroGeneralEqSolution`. -/
theorem heteroAlg2LiteralPlusSignAoI_n2 :
    heteroAlg2LiteralPlusSignAoI 2 ![1, 1] ![1, 1] = 1 / 4 ∧
    heteroAlg2LiteralPlusSignAoI 2 ![1, 1] ![1, 1] ≠ heteroAlg2AoI 2 ![1, 1] ![1, 1] ∧
    ¬ IsHeteroGeneralEqSolution 2 ![1, 1] ![1, 1]
        (heteroAlg2LiteralPlusSignV 2 ![1, 1] ![1, 1]) := by
  let w : PermState 2 → Fin 3 → ℝ := fun _ k ↦ if k = 1 then 1 / 4 else 0
  have hl0 : ∀ q : PermState 2,
      heteroAlg2LiteralPlusLevel 2 ![1, 1] ![1, 1] 0 (by decide) q = 1 / 4 := fun q ↦ by
    rw [heteroAlg2LiteralPlusLevel, dite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
      heteroStationaryDist_n2_unit]; simp only [unitRate2_apply, Fin.sum_univ_two]; norm_num
  have hl1 : ∀ q : PermState 2,
      heteroAlg2LiteralPlusLevel 2 ![1, 1] ![1, 1] 1 (by decide) q = 0 := fun q ↦ by
    rw [heteroAlg2LiteralPlusLevel, dite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]; dsimp only
    rw [heteroSolver, dite_eq_left_iff.mpr fun h ↦ (h (by decide)).elim]
    have h1eq : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
    have hsum1 : (∑ p' : PermState 2, ∑ b : Fin 1, heteroMatrixT 2 ![1, 1] ![1, 1] (q, 2)
          (p', (⟨b.val, lt_trans b.isLt (by decide)⟩ : Fin 2).succ) *
          heteroAlg2LiteralPlusLevel 2 ![1, 1] ![1, 1] b.val (lt_trans b.isLt (by decide)) p') =
        Matrix.mulVec (heteroMatrixT 2 ![1, 1] ![1, 1]) (fun idx ↦ w idx.1 idx.2) (q, 2) := by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p' _ ↦ ?_; rw [Fin.sum_univ_three, Fin.sum_univ_one]
      dsimp only [Fin.val_zero, Fin.zero_eta, Fin.succ_zero_eq_one, w]; rw [hl0 p']; norm_num
    have hmv1 := mulVec_heteroMatrixT_succ_pos 2 ![1, 1] ![1, 1] w q 1 (by decide)
    have hf1 : Finset.univ.filter (fun j : Fin 2 ↦ 1 ≤ j.val) = {1} := by decide
    have hf0 : Finset.univ.filter (fun l : Fin 2 ↦ l < (1 : Fin 2)) = {0} := by decide
    have hsh : (heteroShiftIndex (1 : Fin 2) 1).succ = 1 := by ext; simp
    rw [extendPrefix_refl, h1eq, heteroPiVec_apply, heteroStationaryDist_n2_unit,
      show (1 : Fin 2).succ = 2 from rfl, hsum1, show (2 : Fin 3) = (1 : Fin 2).succ from rfl,
      hmv1, hf0, hf1]
    simp only [Finset.sum_singleton, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, heteroFirstRate_eq,
      hsh, unitRate2_apply, w]; norm_num
  have hval : heteroAlg2LiteralPlusSignAoI 2 ![1, 1] ![1, 1] = 1 / 4 := by
    rw [heteroAlg2LiteralPlusSignAoI, shsAverageAoI_def]
    change (∑ q : PermState 2, heteroSolver 2 ![1, 1] (∑ l : Fin 2, (![1, 1] : Fin 2 → ℝ) l) _ q) =
      1 / 4; rw [sum_heteroSolver unitRate2_pos (by simp [unitRate2_apply])]
    have hconst : ∀ p : PermState 2, heteroPiVec 2 ![1, 1] (p, 0) +
        (∑ p' : PermState 2, ∑ b : Fin 2, heteroMatrixT 2 ![1, 1] ![1, 1] (p, 0) (p', b.succ) *
          heteroAlg2LiteralPlusLevel 2 ![1, 1] ![1, 1] b.val b.isLt p') = 1 / 4 := fun p ↦ by
      have hsum0 : (∑ p' : PermState 2, ∑ b : Fin 2,
          heteroMatrixT 2 ![1, 1] ![1, 1] (p, 0) (p', b.succ) *
            heteroAlg2LiteralPlusLevel 2 ![1, 1] ![1, 1] b.val b.isLt p') =
          Matrix.mulVec (heteroMatrixT 2 ![1, 1] ![1, 1]) (fun idx ↦ w idx.1 idx.2) (p, 0) := by
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun p' _ ↦ ?_; rw [Fin.sum_univ_three, Fin.sum_univ_two]
        dsimp only [Fin.val_zero, Fin.val_one, w]; rw [hl0 p', hl1 p']; norm_num
      rw [heteroPiVec_apply, heteroStationaryDist_n2_unit, hsum0,
        mulVec_heteroMatrixT_zero 2 ![1, 1] ![1, 1] w p, Fin.sum_univ_two]
      simp only [unitRate2_apply, w]; norm_num
    rw [Finset.sum_congr rfl fun p _ ↦ hconst p, Finset.sum_const, Finset.card_univ,
      card_permState_two, Fin.sum_univ_two]; simp only [unitRate2_apply]; norm_num
  have hne : heteroAlg2LiteralPlusSignAoI 2 ![1, 1] ![1, 1] ≠
      heteroAlg2AoI 2 ![1, 1] ![1, 1] := by rw [hval, heteroAlg2AoI_n2_unit_rates]; norm_num
  exact ⟨hval, hne, fun hsol ↦ hne (heteroGeneral_aoi_eq unitRate2_pos unitRate2_pos hsol).1⟩
end Papers.arxiv_2106_07247
end
