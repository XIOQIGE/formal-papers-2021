module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Amouch, Otmane Benchiheb, "On
   super-recurrent operators", arXiv:2102.12170v1, https://arxiv.org/abs/2102.12170v1. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.Banach
public import Papers.arxiv_2102_12170.AdjointSpectrum
public import Papers.arxiv_2102_12170.NonSeparableDriftBounds
public import Papers.arxiv_2102_12170.NonSeparableShifts

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Countable
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.Topology.Bases

/-!
# Non-Separable Complex Banach-Space Counterexample to Theorem 4.4

This module proves that Theorem 4.4 (`main.tex` L671–710) fails in
general on non-separable complex Banach spaces when the adjoint eigenspace has multiplicity at
least $2$ (cf. `HyperplaneRecurrence.lean`, which establishes Theorem 4.4 on finite-dimensional,
multiplicity-one, and separable complex Banach spaces).

On the non-separable complex Banach space
`NonSepCounterexampleSpace := ℂ × ℂ × (K0Space × K0Space × Z1Space)` (actually a non-separable
complex Hilbert space with `1 < Module.rank ℂ NonSepCounterexampleSpace`), we define the bounded
linear operator
$$T(c, t, h_1, h_2, w) = (c,\ t,\ A_0 h_1 + c(v + y_{0,1}),\ A_0 h_2 + c y_{0,2} + t v,\ B w)$$
and prove:
1. `nonSepModelOp_isRecurrentOperator` and `nonSepModelOp_isSuperRecurrent`: $T$ is recurrent
   (hence super-recurrent);
2. `nonSepModelOp_adjointPointSpectrum_eq`: $\sigma_p(T^*) = \{1\}$, and every nonzero adjoint
   eigenvector has the form $\varphi(c, t, h_1, h_2, w) = a c + b t$ with $(a, b) \ne (0, 0)$;
3. `nonSepModelOp_every_invariant_hyperplane_not_isRecurrentOperator`: for **every** $\mu \in
   \mathbb{C}$ and **every** nonzero adjoint eigenvector $x^* \in X^*$ ($x^* \circ T = \mu x^*$),
   the restriction $(\mu^{-1} T)|_{\ker x^*}$ to the closed $T$-invariant hyperplane $\ker x^*$ is
   **not** recurrent;
4. `exists_nonSeparable_superRecurrent_adjointEigenvector_no_hyperplane_recurrent`: packaged
   existential refutation of the non-separable extension of Theorem 4.4.
-/

public section

open Filter Set Topology
open scoped ENNReal Topology

namespace Papers.arxiv_2102_12170

section SpaceProperties

/-- Non-separable complex Banach space $\mathbb{C} \times \mathbb{C} \times K_0 \times K_0
\times Z_1$ hosting the counterexample to Theorem 4.4. -/
noncomputable abbrev NonSepCounterexampleSpace : Type :=
  ℂ × ℂ × (K0Space × K0Space × Z1Space)

/-- `NonSepCounterexampleSpace` is non-separable because the uncountable family of orthogonal
vectors $(0, 0, 0, 0, e_{(\gamma, 0)})$ ($\gamma \in \mathbb{C}$) stays pairwise separated by
at least $1$. -/
theorem not_separableSpace_nonSepCounterexampleSpace :
    ¬ TopologicalSpace.SeparableSpace NonSepCounterexampleSpace := by
  intro hsep
  obtain ⟨D, hD_cnt, hD_dense⟩ :=
    TopologicalSpace.exists_countable_dense NonSepCounterexampleSpace
  let e : ℂ → NonSepCounterexampleSpace := fun γ ↦
    (0, 0, 0, 0, lp.single (E := fun _ : ℂ × ℕ ↦ ℂ) 2 (γ, 0) 1)
  have hmem : ∀ γ : ℂ, ∃ x : NonSepCounterexampleSpace,
      x ∈ Metric.ball (e γ) (1 / 2) ∧ x ∈ D := fun γ ↦ by
    obtain ⟨x, hx⟩ := hD_dense.inter_open_nonempty (Metric.ball (e γ) (1 / 2))
      Metric.isOpen_ball (Metric.nonempty_ball.mpr (by norm_num))
    exact ⟨x, hx.1, hx.2⟩
  choose f hf_ball hf_D using hmem
  let φ : ℂ → D := fun γ ↦ ⟨f γ, hf_D γ⟩
  have hφ_inj : Function.Injective φ := by
    intro γ₁ γ₂ hφ_eq
    by_contra hne
    have hf_eq : f γ₁ = f γ₂ := congrArg Subtype.val hφ_eq
    have hdist_lt : dist (e γ₁) (e γ₂) < 1 := by
      have h1 : dist (e γ₁) (f γ₁) < 1 / 2 := by
        rw [dist_comm]
        exact Metric.mem_ball.mp (hf_ball γ₁)
      have h2 : dist (f γ₂) (e γ₂) < 1 / 2 := Metric.mem_ball.mp (hf_ball γ₂)
      rw [← hf_eq] at h2
      linarith [dist_triangle (e γ₁) (f γ₁) (e γ₂)]
    have hge_one : (1 : ℝ) ≤ dist (e γ₁) (e γ₂) := by
      rw [dist_eq_norm]
      have hproj : ‖(e γ₁ - e γ₂).2.2.2.2‖ ≤ ‖e γ₁ - e γ₂‖ :=
        ((norm_snd_le (e γ₁ - e γ₂).2.2.2).trans (norm_snd_le (e γ₁ - e γ₂).2.2)).trans
          ((norm_snd_le (e γ₁ - e γ₂).2).trans (norm_snd_le (e γ₁ - e γ₂)))
      have hcoord : (e γ₁ - e γ₂).2.2.2.2 (γ₁, 0) = (1 : ℂ) := by
        have hne' : (γ₁, (0 : ℕ)) ≠ (γ₂, (0 : ℕ)) := fun h ↦ hne (congrArg Prod.fst h)
        dsimp [e]
        simp [hne'.symm]
      have h1 : (1 : ℝ) ≤ ‖(e γ₁ - e γ₂).2.2.2.2‖ := by
        calc (1 : ℝ) = ‖(e γ₁ - e γ₂).2.2.2.2 (γ₁, 0)‖ := by rw [hcoord, norm_one]
          _ ≤ ‖(e γ₁ - e γ₂).2.2.2.2‖ :=
              lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) _ _
      exact h1.trans hproj
    linarith
  have : Countable D := hD_cnt.to_subtype
  have hcc : Countable ℂ := hφ_inj.countable
  have hcr : Countable ℝ := Complex.ofReal_injective.countable
  exact Cardinal.not_countable_real (Set.countable_univ_iff.mpr hcr)

/-- `NonSepCounterexampleSpace` has complex rank strictly greater than $1$. -/
theorem one_lt_rank_nonSepCounterexampleSpace :
    (1 : Cardinal) < Module.rank ℂ NonSepCounterexampleSpace := by
  let v : Fin 2 → NonSepCounterexampleSpace :=
    ![((1 : ℂ), 0, 0, 0, 0), (0, (1 : ℂ), 0, 0, 0)]
  have hv : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    rw [Fin.sum_univ_two] at hc
    have h0 : c 0 = 0 := by
      have hfst := congrArg Prod.fst hc
      simpa [v] using hfst
    have h1 : c 1 = 0 := by
      have hsnd := congrArg (fun x : NonSepCounterexampleSpace ↦ x.2.1) hc
      simpa [v] using hsnd
    fin_cases i
    · exact h0
    · exact h1
  have hrk : (2 : Cardinal) ≤ Module.rank ℂ NonSepCounterexampleSpace := by
    simpa using hv.cardinal_le_rank
  exact lt_of_lt_of_le (by norm_num) hrk

end SpaceProperties

section ModelOperator

private noncomputable def projC : NonSepCounterexampleSpace →L[ℂ] ℂ :=
  ContinuousLinearMap.fst ℂ ℂ _

private noncomputable def projT : NonSepCounterexampleSpace →L[ℂ] ℂ :=
  (ContinuousLinearMap.fst ℂ ℂ _).comp (ContinuousLinearMap.snd ℂ ℂ _)

private noncomputable def projH₁ : NonSepCounterexampleSpace →L[ℂ] K0Space :=
  (ContinuousLinearMap.fst ℂ K0Space _).comp
    ((ContinuousLinearMap.snd ℂ ℂ _).comp (ContinuousLinearMap.snd ℂ ℂ _))

private noncomputable def projH₂ : NonSepCounterexampleSpace →L[ℂ] K0Space :=
  (ContinuousLinearMap.fst ℂ K0Space Z1Space).comp
    ((ContinuousLinearMap.snd ℂ K0Space _).comp
      ((ContinuousLinearMap.snd ℂ ℂ _).comp (ContinuousLinearMap.snd ℂ ℂ _)))

private noncomputable def projW : NonSepCounterexampleSpace →L[ℂ] Z1Space :=
  (ContinuousLinearMap.snd ℂ K0Space Z1Space).comp
    ((ContinuousLinearMap.snd ℂ K0Space _).comp
      ((ContinuousLinearMap.snd ℂ ℂ _).comp (ContinuousLinearMap.snd ℂ ℂ _)))

/-- Model operator $T(c, t, h_1, h_2, w) = (c, t, A_0 h_1 + c(v + y_{0,1}), A_0 h_2 + c y_{0,2} +
t v, B w)$ on `NonSepCounterexampleSpace`. -/
noncomputable def nonSepModelOp :
    NonSepCounterexampleSpace →L[ℂ] NonSepCounterexampleSpace :=
  projC.prod (projT.prod
    ((rigidUnitaryOp.comp projH₁ + projC.smulRight (vVec + y01Vec)).prod
      ((rigidUnitaryOp.comp projH₂ + projC.smulRight y02Vec + projT.smulRight vVec).prod
        (nonSepShiftOp.comp projW))))

lemma nonSepModelOp_apply (c t : ℂ) (h₁ h₂ : K0Space) (w : Z1Space) :
    nonSepModelOp (c, t, h₁, h₂, w) =
      (c, t, rigidUnitaryOp h₁ + c • (vVec + y01Vec),
        rigidUnitaryOp h₂ + c • y02Vec + t • vVec, nonSepShiftOp w) := by
  dsimp [nonSepModelOp, projC, projT, projH₁, projH₂, projW]
  rfl

lemma nonSepModelOp_pow_apply (n : ℕ) (c t : ℂ) (h₁ h₂ : K0Space) (w : Z1Space) :
    (nonSepModelOp ^ n) (c, t, h₁, h₂, w) =
      (c, t,
        (rigidUnitaryOp ^ n) h₁ + c • ∑ j ∈ Finset.range n, (rigidUnitaryOp ^ j) (vVec + y01Vec),
        (rigidUnitaryOp ^ n) h₂ +
          ∑ j ∈ Finset.range n, (rigidUnitaryOp ^ j) (c • y02Vec + t • vVec),
        (nonSepShiftOp ^ n) w) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, nonSepModelOp_apply]
    simp only [Prod.mk.injEq, true_and]
    refine ⟨?_, ?_, ?_⟩
    · rw [pow_succ', mul_apply_eq_comp, map_add, map_smul, map_sum, Finset.sum_range_succ']
      have hcongr :
          (∑ j ∈ Finset.range k, rigidUnitaryOp ((rigidUnitaryOp ^ j) (vVec + y01Vec))) =
            ∑ j ∈ Finset.range k, (rigidUnitaryOp ^ (1 + j)) (vVec + y01Vec) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [add_comm 1 j, pow_succ', mul_apply_eq_comp]
      rw [hcongr, pow_zero, one_apply_eq_self]
      simp only [smul_add]
      abel_nf
    · rw [pow_succ', mul_apply_eq_comp, map_add, map_sum, Finset.sum_range_succ']
      have hcongr :
          (∑ j ∈ Finset.range k,
            rigidUnitaryOp ((rigidUnitaryOp ^ j) (c • y02Vec + t • vVec))) =
            ∑ j ∈ Finset.range k, (rigidUnitaryOp ^ (j + 1)) (c • y02Vec + t • vVec) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ', mul_apply_eq_comp]
      rw [hcongr, pow_zero, one_apply_eq_self]
      abel
    · rw [pow_succ', mul_apply_eq_comp]

private lemma exists_finset_z1_approx (w₀ : Z1Space) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset (ℂ × ℕ)) (w₁ : Z1Space),
      ‖w₁ - w₀‖ < ε ∧
      w₁ = ∑ p ∈ S, w₁ p • lp.single (E := fun _ : ℂ × ℕ ↦ ℂ) 2 p 1 := by
  have hp_ne : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  obtain ⟨S, hS⟩ := Metric.tendsto_atTop.mp (lp.hasSum_single hp_ne w₀) ε hε
  let w₁ : Z1Space := ∑ p ∈ S, w₀ p • lp.single (E := fun _ : ℂ × ℕ ↦ ℂ) 2 p 1
  have hw₁_eq_single : w₁ = ∑ p ∈ S, lp.single (E := fun _ : ℂ × ℕ ↦ ℂ) 2 p (w₀ p) := by
    dsimp [w₁]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ext q
    simp [lp.single_apply, Pi.single_apply]
  have hw₁_eval : ∀ q ∈ S, w₁ q = w₀ q := fun q hq ↦ by
    rw [hw₁_eq_single]
    rw [lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single q
      (fun p _ hpq ↦ by simp [hpq.symm])
      (fun hnot ↦ False.elim (hnot hq))]
    simp
  refine ⟨S, w₁, ?_, ?_⟩
  · rw [← dist_eq_norm, hw₁_eq_single]
    exact hS S le_rfl
  · dsimp [w₁]
    exact Finset.sum_congr rfl fun p hp ↦ by rw [hw₁_eval p hp]

/-- `nonSepModelOp` is recurrent on `NonSepCounterexampleSpace`. -/
theorem nonSepModelOp_isRecurrentOperator : IsRecurrentOperator nonSepModelOp := by
  intro U hU ⟨⟨c₀, t₀, h₁, h₂, w₀⟩, hp₀U⟩
  obtain ⟨r, hr, hr_ball⟩ := Metric.isOpen_iff.mp hU (c₀, t₀, h₁, h₂, w₀) hp₀U
  let c : ℂ := if c₀ = 0 then (((r / 4 : ℝ) : ℂ)) else c₀
  have hc_ne : c ≠ 0 := by
    by_cases hc₀ : c₀ = 0 <;> simp [c, hc₀, hr.ne']
  have hc_dist : ‖c - c₀‖ < r / 2 := by
    by_cases hc₀ : c₀ = 0
    · dsimp only [c]
      rw [hc₀]
      simp only [↓reduceIte, sub_zero, Complex.norm_real]
      rw [Real.norm_of_nonneg (by positivity)]
      linarith
    · have hc_eq : c = c₀ := ite_eq_right_iff.mpr fun h ↦ False.elim (hc₀ h)
      rw [hc_eq, sub_self, norm_zero]
      exact half_pos hr
  obtain ⟨S, w₁, hw₁_dist, hw₁_eq⟩ := exists_finset_z1_approx w₀ (by positivity : 0 < r / 4)
  let F : Finset ℂ := S.image Prod.fst
  obtain ⟨r₀, hq_dist, hq_notF, hq_const⟩ :=
    denseRatComplexSeq_avoid_finset (t₀ / c) (div_pos (half_pos hr) (norm_pos_iff.mpr hc_ne)) F
  let q : ℂ := denseRatComplexSeq (Nat.pair r₀ 0)
  have hqF : ∀ p ∈ S, p.1 ≠ q := fun p hp hpeq ↦
    hq_notF (Finset.mem_image.mpr ⟨p, hp, hpeq⟩)
  let t : ℂ := c * q
  have ht_dist : ‖t - t₀‖ < r / 2 := by
    calc ‖c * q - t₀‖ = ‖c * (q - t₀ / c)‖ := by field_simp [hc_ne]
      _ = ‖c‖ * ‖q - t₀ / c‖ := norm_mul _ _
      _ < ‖c‖ * ((r / 2) / ‖c‖) := mul_lt_mul_of_pos_left hq_dist (norm_pos_iff.mpr hc_ne)
      _ = r / 2 := mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hc_ne)
  obtain ⟨K₀, hK₀⟩ :=
    exists_k_nsExp_preimage_shift S r₀ hqF hq_const w₁ hw₁_eq (by positivity : 0 < r / 4)
  let M_scale : ℝ := ‖h₁‖ + ‖h₂‖ + ‖c‖ + 1
  have hM_pos : 0 < M_scale := by positivity
  obtain ⟨K₁, hK₁⟩ :=
    exists_pow_lt_of_lt_one (div_pos (half_pos hr) hM_pos) (by norm_num : (1 / 2 : ℝ) < 1)
  let K : ℕ := max K₀ K₁
  obtain ⟨u, hu_norm, hu_pre⟩ := hK₀ K (le_max_left K₀ K₁)
  let k : ℕ := Nat.pair r₀ K
  have hK₁_le : K₁ ≤ k := (le_max_right K₀ K₁).trans (Nat.right_le_pair r₀ K)
  have hpow_k : (1 / 2 : ℝ) ^ k * M_scale < r / 2 := by
    have hpow_le : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ K₁ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hK₁_le
    calc (1 / 2 : ℝ) ^ k * M_scale
        ≤ (1 / 2 : ℝ) ^ K₁ * M_scale := mul_le_mul_of_nonneg_right hpow_le hM_pos.le
      _ < (r / 2 / M_scale) * M_scale := mul_lt_mul_of_pos_right hK₁ hM_pos
      _ = r / 2 := div_mul_cancel₀ _ hM_pos.ne'
  have hpow_s_le : (1 / 2 : ℝ) ^ (nsS k + 9) ≤ (1 / 2 : ℝ) ^ k := by
    apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
    have := nsN_ge_succ k
    have := nsN_lt_nsS k
    omega
  let n : ℕ := nsExp k
  have hn1 : 1 ≤ n := nsExp_pos k
  let x : NonSepCounterexampleSpace := (c, t, h₁, h₂, w₁ + u)
  have hx_mem : x ∈ U := by
    refine hr_ball (Metric.mem_ball.mpr ?_)
    rw [dist_eq_norm, Prod.norm_def, Prod.norm_def, Prod.norm_def, Prod.norm_def]
    simp only [x, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero, max_lt_iff]
    refine ⟨hc_dist.trans (half_lt_self hr), ht_dist.trans (half_lt_self hr), hr, hr, ?_⟩
    calc ‖w₁ + u - w₀‖ = ‖(w₁ - w₀) + u‖ := by abel_nf
      _ ≤ ‖w₁ - w₀‖ + ‖u‖ := norm_add_le _ _
      _ < r / 4 + r / 4 := add_lt_add hw₁_dist hu_norm
      _ < r := by linarith
  have hTx_mem : (nonSepModelOp ^ n) x ∈ U := by
    refine hr_ball (Metric.mem_ball.mpr ?_)
    rw [dist_eq_norm, nonSepModelOp_pow_apply, Prod.norm_def, Prod.norm_def,
      Prod.norm_def, Prod.norm_def]
    simp only [Prod.fst_sub, Prod.snd_sub, max_lt_iff]
    have hh₁_err : ‖((rigidUnitaryOp ^ n) h₁ +
          c • ∑ j ∈ Finset.range n, (rigidUnitaryOp ^ j) (vVec + y01Vec)) - h₁‖ < r := by
      have h1 := norm_rigidUnitaryOp_pow_cantorDenom_sub_self_le h₁ (nsS k)
      rw [← nsExp_eq] at h1
      have h2 := norm_driftY01_nsExp_le k
      calc ‖((rigidUnitaryOp ^ n) h₁ +
              c • ∑ j ∈ Finset.range n, (rigidUnitaryOp ^ j) (vVec + y01Vec)) - h₁‖
          = ‖((rigidUnitaryOp ^ n) h₁ - h₁) +
              c • ∑ j ∈ Finset.range n, (rigidUnitaryOp ^ j) (vVec + y01Vec)‖ := by
            congr 1; abel
        _ ≤ ‖(rigidUnitaryOp ^ n) h₁ - h₁‖ +
              ‖c • ∑ j ∈ Finset.range n, (rigidUnitaryOp ^ j) (vVec + y01Vec)‖ := norm_add_le _ _
        _ ≤ (1 / 2 : ℝ) ^ (nsS k + 9) * ‖h₁‖ + ‖c‖ * (1 / 2 : ℝ) ^ k := by
            rw [norm_smul]
            exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 (norm_nonneg c))
        _ ≤ (1 / 2 : ℝ) ^ k * ‖h₁‖ + ‖c‖ * (1 / 2 : ℝ) ^ k :=
            add_le_add (mul_le_mul_of_nonneg_right hpow_s_le (norm_nonneg h₁)) le_rfl
        _ ≤ (1 / 2 : ℝ) ^ k * M_scale := by
            have hk_nn : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
            have hnorm2 : 0 ≤ ‖h₂‖ := norm_nonneg _
            dsimp [M_scale]; nlinarith
        _ < r / 2 := hpow_k
        _ < r := half_lt_self hr
    have hh₂_err : ‖((rigidUnitaryOp ^ n) h₂ +
          ∑ j ∈ Finset.range n, (rigidUnitaryOp ^ j) (c • y02Vec + t • vVec)) - h₂‖ < r := by
      have h1 := norm_rigidUnitaryOp_pow_cantorDenom_sub_self_le h₂ (nsS k)
      rw [← nsExp_eq] at h1
      have h2 := norm_driftY02_nsExp_le k
      rw [hq_const K] at h2
      have hsum_eq :
          (∑ j ∈ Finset.range n, (rigidUnitaryOp ^ j) (c • y02Vec + t • vVec)) =
            c • ∑ j ∈ Finset.range n, (rigidUnitaryOp ^ j) (y02Vec + q • vVec) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← map_smul]
        congr 1
        simp only [t, smul_add, smul_smul]
      calc ‖((rigidUnitaryOp ^ n) h₂ +
              ∑ j ∈ Finset.range n, (rigidUnitaryOp ^ j) (c • y02Vec + t • vVec)) - h₂‖
          = ‖((rigidUnitaryOp ^ n) h₂ - h₂) +
              c • ∑ j ∈ Finset.range n, (rigidUnitaryOp ^ j) (y02Vec + q • vVec)‖ := by
            rw [hsum_eq]; congr 1; abel
        _ ≤ ‖(rigidUnitaryOp ^ n) h₂ - h₂‖ +
              ‖c • ∑ j ∈ Finset.range n, (rigidUnitaryOp ^ j) (y02Vec + q • vVec)‖ :=
            norm_add_le _ _
        _ ≤ (1 / 2 : ℝ) ^ (nsS k + 9) * ‖h₂‖ + ‖c‖ * (1 / 2 : ℝ) ^ k := by
            rw [norm_smul]
            exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 (norm_nonneg c))
        _ ≤ (1 / 2 : ℝ) ^ k * ‖h₂‖ + ‖c‖ * (1 / 2 : ℝ) ^ k :=
            add_le_add (mul_le_mul_of_nonneg_right hpow_s_le (norm_nonneg h₂)) le_rfl
        _ ≤ (1 / 2 : ℝ) ^ k * M_scale := by
            have hk_nn : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
            have hnorm1 : 0 ≤ ‖h₁‖ := norm_nonneg _
            dsimp [M_scale]; nlinarith
        _ < r / 2 := hpow_k
        _ < r := half_lt_self hr
    have hw_err : ‖(nonSepShiftOp ^ n) (w₁ + u) - w₀‖ < r := by
      rw [hu_pre]
      exact hw₁_dist.trans (by linarith)
    exact ⟨hc_dist.trans (half_lt_self hr), ht_dist.trans (half_lt_self hr),
      hh₁_err, hh₂_err, hw_err⟩
  exact ⟨n, hn1, (nonSepModelOp ^ n) x, ⟨x, hx_mem, rfl⟩, hTx_mem⟩

/-- `nonSepModelOp` is super-recurrent on `NonSepCounterexampleSpace`. -/
theorem nonSepModelOp_isSuperRecurrent : IsSuperRecurrent nonSepModelOp :=
  nonSepModelOp_isRecurrentOperator.isSuperRecurrent

end ModelOperator

section AdjointSpectrumAndNoRecurrentHyperplane

private noncomputable def injH₁ : K0Space →L[ℂ] NonSepCounterexampleSpace :=
  (0 : K0Space →L[ℂ] ℂ).prod ((0 : K0Space →L[ℂ] ℂ).prod
    ((ContinuousLinearMap.id ℂ K0Space).prod
      ((0 : K0Space →L[ℂ] K0Space).prod (0 : K0Space →L[ℂ] Z1Space))))

private noncomputable def injH₂ : K0Space →L[ℂ] NonSepCounterexampleSpace :=
  (0 : K0Space →L[ℂ] ℂ).prod ((0 : K0Space →L[ℂ] ℂ).prod
    ((0 : K0Space →L[ℂ] K0Space).prod
      ((ContinuousLinearMap.id ℂ K0Space).prod (0 : K0Space →L[ℂ] Z1Space))))

private noncomputable def injW : Z1Space →L[ℂ] NonSepCounterexampleSpace :=
  (0 : Z1Space →L[ℂ] ℂ).prod ((0 : Z1Space →L[ℂ] ℂ).prod
    ((0 : Z1Space →L[ℂ] K0Space).prod
      ((0 : Z1Space →L[ℂ] K0Space).prod (ContinuousLinearMap.id ℂ Z1Space))))

private lemma nonSepModelOp_injH₁ (h : K0Space) :
    nonSepModelOp (injH₁ h) = injH₁ (rigidUnitaryOp h) := by
  change nonSepModelOp (0, 0, h, 0, 0) = (0, 0, rigidUnitaryOp h, 0, 0)
  rw [nonSepModelOp_apply]
  simp

private lemma nonSepModelOp_injH₂ (h : K0Space) :
    nonSepModelOp (injH₂ h) = injH₂ (rigidUnitaryOp h) := by
  change nonSepModelOp (0, 0, 0, h, 0) = (0, 0, 0, rigidUnitaryOp h, 0)
  rw [nonSepModelOp_apply]
  simp

private lemma nonSepModelOp_injW (w : Z1Space) :
    nonSepModelOp (injW w) = injW (nonSepShiftOp w) := by
  change nonSepModelOp (0, 0, 0, 0, w) = (0, 0, 0, 0, nonSepShiftOp w)
  rw [nonSepModelOp_apply]
  simp

/-- Any nonzero adjoint eigenvector of `nonSepModelOp` has eigenvalue $1$ and depends only on the
first two coordinates $(c, t)$. -/
lemma nonSepModelOp_adjointEigenvector_eq {μ : ℂ}
    {xStar : StrongDual ℂ NonSepCounterexampleSpace} (hxStar : xStar ≠ 0)
    (heig : xStar.comp nonSepModelOp = μ • xStar) :
    μ = 1 ∧ ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧
      ∀ (c t : ℂ) (h₁ h₂ : K0Space) (w : Z1Space),
        xStar (c, t, h₁, h₂, w) = a * c + b * t := by
  have h1_zero : xStar.comp injH₁ = 0 := by
    by_contra hne
    have h1_eig : (xStar.comp injH₁).comp rigidUnitaryOp = μ • (xStar.comp injH₁) := by
      ext h
      have hc := DFunLike.congr_fun heig (injH₁ h)
      simpa [ContinuousLinearMap.comp_apply, nonSepModelOp_injH₁] using hc
    have hmem : μ ∈ adjointPointSpectrum rigidUnitaryOp :=
      mem_adjointPointSpectrum_iff.mpr ⟨xStar.comp injH₁, hne, h1_eig⟩
    rw [rigidUnitaryOp_adjointPointSpectrum_empty] at hmem
    exact hmem
  have h2_zero : xStar.comp injH₂ = 0 := by
    by_contra hne
    have h2_eig : (xStar.comp injH₂).comp rigidUnitaryOp = μ • (xStar.comp injH₂) := by
      ext h
      have hc := DFunLike.congr_fun heig (injH₂ h)
      simpa [ContinuousLinearMap.comp_apply, nonSepModelOp_injH₂] using hc
    have hmem : μ ∈ adjointPointSpectrum rigidUnitaryOp :=
      mem_adjointPointSpectrum_iff.mpr ⟨xStar.comp injH₂, hne, h2_eig⟩
    rw [rigidUnitaryOp_adjointPointSpectrum_empty] at hmem
    exact hmem
  have hw_zero : xStar.comp injW = 0 := by
    by_contra hne
    have hw_eig : (xStar.comp injW).comp nonSepShiftOp = μ • (xStar.comp injW) := by
      ext w
      have hc := DFunLike.congr_fun heig (injW w)
      simpa [ContinuousLinearMap.comp_apply, nonSepModelOp_injW] using hc
    have hmem : μ ∈ adjointPointSpectrum nonSepShiftOp :=
      mem_adjointPointSpectrum_iff.mpr ⟨xStar.comp injW, hne, hw_eig⟩
    rw [nonSepShiftOp_adjointPointSpectrum_empty] at hmem
    exact hmem
  let a : ℂ := xStar (1, 0, 0, 0, 0)
  let b : ℂ := xStar (0, 1, 0, 0, 0)
  have hformula : ∀ (c t : ℂ) (h₁ h₂ : K0Space) (w : Z1Space),
      xStar (c, t, h₁, h₂, w) = a * c + b * t := fun c t h₁ h₂ w ↦ by
    have hdecomp : (c, t, h₁, h₂, w) =
        c • ((1 : ℂ), 0, 0, 0, 0) + t • (0, (1 : ℂ), 0, 0, 0) +
          injH₁ h₁ + injH₂ h₂ + injW w := by
      ext <;> simp [injH₁, injH₂, injW]
    have h1 : xStar (injH₁ h₁) = 0 := by
      simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun h1_zero h₁
    have h2 : xStar (injH₂ h₂) = 0 := by
      simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun h2_zero h₂
    have h3 : xStar (injW w) = 0 := by
      simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun hw_zero w
    rw [hdecomp, map_add, map_add, map_add, map_add, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul, h1, h2, h3, add_zero, add_zero, add_zero]
    dsimp [a, b]
    ring
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra hboth
    push Not at hboth
    apply hxStar
    refine ContinuousLinearMap.ext fun ⟨c, t, h₁, h₂, w⟩ ↦ ?_
    rw [hformula, hboth.1, hboth.2, zero_mul, zero_mul, add_zero, zero_apply]
  have ha_eig : a = μ * a := by
    have hc := DFunLike.congr_fun heig (1, 0, 0, 0, 0)
    simp only [ContinuousLinearMap.comp_apply, nonSepModelOp_apply, smul_apply, smul_eq_mul] at hc
    rw [hformula, hformula] at hc
    simpa [a] using hc
  have hb_eig : b = μ * b := by
    have hc := DFunLike.congr_fun heig (0, 1, 0, 0, 0)
    simp only [ContinuousLinearMap.comp_apply, nonSepModelOp_apply, smul_apply, smul_eq_mul] at hc
    rw [hformula, hformula] at hc
    simpa [b] using hc
  have hμ : μ = 1 := by
    rcases hab with ha | hb
    · exact mul_right_cancel₀ ha (by linear_combination -ha_eig)
    · exact mul_right_cancel₀ hb (by linear_combination -hb_eig)
  exact ⟨hμ, a, b, hab, hformula⟩

/-- The adjoint point spectrum of `nonSepModelOp` is `{1}`. -/
theorem nonSepModelOp_adjointPointSpectrum_eq :
    adjointPointSpectrum nonSepModelOp = {1} := by
  ext μ
  rw [mem_adjointPointSpectrum_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨φ, hφ, heig⟩
    exact (nonSepModelOp_adjointEigenvector_eq hφ heig).1
  · rintro rfl
    refine ⟨projC, fun h0 ↦ ?_, ContinuousLinearMap.ext fun ⟨c, t, h₁, h₂, w⟩ ↦ by
      rw [ContinuousLinearMap.comp_apply, nonSepModelOp_apply]; simp [projC]⟩
    have h1 := DFunLike.congr_fun h0 (1, 0, 0, 0, 0)
    simp [projC] at h1

private lemma restrict_pow_coe {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) {S : Submodule ℂ E} (hS : ∀ x ∈ S, T x ∈ S) (n : ℕ) (z : S) :
    (((T.restrict hS ^ n) z : S) : E) = (T ^ n) (z : E) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change T (((T.restrict hS ^ k) z : S) : E) = (T ^ (k + 1)) (z : E)
    rw [ih, pow_succ', mul_apply_eq_comp]

private lemma nsM0_add_one_le_ns {n : ℕ} (hn : 1 ≤ n) : nsM0 n + 1 ≤ n := by
  rcases Nat.eq_zero_or_pos (nsM0 n) with hm0 | hmpos
  · omega
  · have hlt := cantorDenom_pred_lt_of_nsM0_pos hmpos
    have hpow_le : 12 * (nsM0 n + 1) ≤ cantorDenom (nsM0 n - 1) := by
      have h1 : nsM0 n + 1 < 2 ^ (nsM0 n + 1) := Nat.lt_two_pow_self
      have h2 : 12 * (nsM0 n + 1) ≤ 2 ^ (12 * nsM0 n) := by
        have h12 : 12 ≤ 2 ^ 4 := by norm_num
        have h4 : nsM0 n + 5 ≤ 12 * nsM0 n := by omega
        calc 12 * (nsM0 n + 1) ≤ 2 ^ 4 * 2 ^ (nsM0 n + 1) := Nat.mul_le_mul h12 h1.le
          _ = 2 ^ (nsM0 n + 5) := by rw [← pow_add]; ring_nf
          _ ≤ 2 ^ (12 * nsM0 n) := Nat.pow_le_pow_right (by norm_num) h4
      have h3 : (2 : ℝ) ^ (12 * nsM0 n) ≤ (cantorDenom (nsM0 n - 1) : ℝ) := by
        have hge := cantorDenom_ge_pow_sq (nsM0 n - 1)
        have hexp :
            12 * nsM0 n ≤ (nsM0 n - 1) * (nsM0 n - 1 + 1) / 2 + 12 * (nsM0 n - 1 + 1) := by
          omega
        exact (pow_le_pow_right₀ (by norm_num) hexp).trans hge
      exact h2.trans (by exact_mod_cast h3)
    omega

/-- No closed invariant hyperplane $\ker x^*$ for any adjoint eigenvector $x^*$ of
`nonSepModelOp` supports a recurrent restriction. -/
theorem nonSepModelOp_every_invariant_hyperplane_not_isRecurrentOperator
    (μ : ℂ) (xStar : StrongDual ℂ NonSepCounterexampleSpace)
    (heig : xStar.comp nonSepModelOp = μ • xStar) (hxStar : xStar ≠ 0) :
    ¬ IsRecurrentOperator ((μ⁻¹ • nonSepModelOp).restrict (ker_restrict_invariant heig)) := by
  intro hrec
  obtain ⟨rfl, a, b, hab, hformula⟩ := nonSepModelOp_adjointEigenvector_eq hxStar heig
  have hinv_eq : ((1 : ℂ)⁻¹ • nonSepModelOp) = nonSepModelOp := by rw [inv_one, one_smul]
  let X₀ : Submodule ℂ NonSepCounterexampleSpace := LinearMap.ker xStar.toLinearMap
  let T₀ : X₀ →L[ℂ] X₀ :=
    ((1 : ℂ)⁻¹ • nonSepModelOp).restrict (ker_restrict_invariant heig)
  by_cases hb : b = 0
  · have ha : a ≠ 0 := hab.resolve_right (by simp [hb])
    let x₀ : X₀ := ⟨(0, 1, 0, 0, 0), by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hformula, hb]
      ring⟩
    obtain ⟨n, hn, _, ⟨z, hz, rfl⟩, hTz⟩ :=
      hrec (Metric.ball x₀ (1 / 8)) Metric.isOpen_ball
        ⟨x₀, Metric.mem_ball_self (by norm_num)⟩
    rcases hz_eq : (z : NonSepCounterexampleSpace) with ⟨c, t, h₁, h₂, w⟩
    have hc0 : c = 0 := by
      have hker := z.2
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hz_eq, hformula, hb,
        zero_mul, add_zero] at hker
      exact (mul_eq_zero.mp hker).resolve_left ha
    subst hc0
    have hz_dist : ‖(z : NonSepCounterexampleSpace) - (x₀ : NonSepCounterexampleSpace)‖ < 1 / 8 :=
      (dist_eq_norm z x₀) ▸ Metric.mem_ball.mp hz
    have ht_lt : ‖t - 1‖ < 1 / 8 := by
      have h1 := (norm_snd_le ((z : NonSepCounterexampleSpace) -
        (x₀ : NonSepCounterexampleSpace))).trans_lt hz_dist
      have h2 := (norm_fst_le ((z : NonSepCounterexampleSpace) -
        (x₀ : NonSepCounterexampleSpace)).2).trans_lt h1
      simpa [hz_eq, x₀] using h2
    have ht_gt : (7 / 8 : ℝ) < ‖t‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) t
      rw [norm_one, norm_sub_rev] at htri
      linarith
    have hh₂_lt : ‖h₂‖ < 1 / 8 := by
      have h1 := (norm_snd_le ((z : NonSepCounterexampleSpace) -
        (x₀ : NonSepCounterexampleSpace))).trans_lt hz_dist
      have h2 := (norm_snd_le ((z : NonSepCounterexampleSpace) -
        (x₀ : NonSepCounterexampleSpace)).2).trans_lt h1
      have h3 := (norm_snd_le ((z : NonSepCounterexampleSpace) -
        (x₀ : NonSepCounterexampleSpace)).2.2).trans_lt h2
      have h4 := (norm_fst_le ((z : NonSepCounterexampleSpace) -
        (x₀ : NonSepCounterexampleSpace)).2.2.2).trans_lt h3
      simpa [hz_eq, x₀] using h4
    have hTz_dist :
        ‖((T₀ ^ n) z : NonSepCounterexampleSpace) - (x₀ : NonSepCounterexampleSpace)‖ < 1 / 8 :=
      (dist_eq_norm ((T₀ ^ n) z) x₀) ▸ Metric.mem_ball.mp hTz
    have hTz_coe :
        (((T₀ ^ n) z : X₀) : NonSepCounterexampleSpace) =
          (nonSepModelOp ^ n) (0, t, h₁, h₂, w) := by
      rw [show (((T₀ ^ n) z : X₀) : NonSepCounterexampleSpace) =
            (((1 : ℂ)⁻¹ • nonSepModelOp) ^ n) (z : NonSepCounterexampleSpace) from
          restrict_pow_coe ((1 : ℂ)⁻¹ • nonSepModelOp) (ker_restrict_invariant heig) n z]
      rw [hinv_eq, hz_eq]
    have hret_lt :
        ‖(rigidUnitaryOp ^ n) h₂ +
          ∑ j ∈ Finset.range n, (rigidUnitaryOp ^ j) (0 • y02Vec + t • vVec)‖ < 1 / 8 := by
      have h1 := (norm_snd_le (((T₀ ^ n) z : NonSepCounterexampleSpace) -
        (x₀ : NonSepCounterexampleSpace))).trans_lt hTz_dist
      have h2 := (norm_snd_le (((T₀ ^ n) z : NonSepCounterexampleSpace) -
        (x₀ : NonSepCounterexampleSpace)).2).trans_lt h1
      have h3 := (norm_snd_le (((T₀ ^ n) z : NonSepCounterexampleSpace) -
        (x₀ : NonSepCounterexampleSpace)).2.2).trans_lt h2
      have h4 := (norm_fst_le (((T₀ ^ n) z : NonSepCounterexampleSpace) -
        (x₀ : NonSepCounterexampleSpace)).2.2.2).trans_lt h3
      rw [hTz_coe, nonSepModelOp_pow_apply] at h4
      simpa [x₀] using h4
    have hsum_eq :
        (∑ j ∈ Finset.range n, (rigidUnitaryOp ^ j) (0 • y02Vec + t • vVec)) =
          t • ∑ j ∈ Finset.range n, (rigidUnitaryOp ^ j) vVec := by
      rw [zero_smul, zero_add, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [map_smul]
    have hdrift_ge :
        (7 / 16 : ℝ) < ‖t • ∑ j ∈ Finset.range n, (rigidUnitaryOp ^ j) vVec‖ := by
      rw [norm_smul]
      have hv := norm_driftV_ge hn
      nlinarith
    have htri : ‖t • ∑ j ∈ Finset.range n, (rigidUnitaryOp ^ j) vVec‖ - ‖(rigidUnitaryOp ^ n) h₂‖ ≤
        ‖(rigidUnitaryOp ^ n) h₂ + t • ∑ j ∈ Finset.range n, (rigidUnitaryOp ^ j) vVec‖ := by
      have h1 := norm_sub_norm_le (t • ∑ j ∈ Finset.range n, (rigidUnitaryOp ^ j) vVec)
        (-((rigidUnitaryOp ^ n) h₂))
      rw [norm_neg, sub_neg_eq_add, add_comm] at h1
      exact h1
    rw [hsum_eq] at hret_lt
    rw [norm_rigidUnitaryOp_pow] at htri
    linarith
  · let γ : ℂ := -a / b
    let x₀ : X₀ := ⟨(1, γ, 0, 0, lp.single (E := fun _ : ℂ × ℕ ↦ ℂ) 2 (γ, 0) 1), by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hformula]
      dsimp [γ]
      field_simp [hb]
      ring⟩
    obtain ⟨n, hn, _, ⟨z, hz, rfl⟩, hTz⟩ :=
      hrec (Metric.ball x₀ (1 / 8)) Metric.isOpen_ball
        ⟨x₀, Metric.mem_ball_self (by norm_num)⟩
    rcases hz_eq : (z : NonSepCounterexampleSpace) with ⟨c, t, h₁, h₂, w⟩
    have ht_eq : t = γ * c := by
      have hker := z.2
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hz_eq, hformula] at hker
      dsimp [γ]
      calc t = b⁻¹ * (b * t) := by rw [← mul_assoc, inv_mul_cancel₀ hb, one_mul]
        _ = b⁻¹ * (-(a * c)) := by rw [eq_neg_of_add_eq_zero_right hker]
        _ = (-a / b) * c := by ring
    have hz_dist : ‖(z : NonSepCounterexampleSpace) - (x₀ : NonSepCounterexampleSpace)‖ < 1 / 8 :=
      (dist_eq_norm z x₀) ▸ Metric.mem_ball.mp hz
    have hc_lt : ‖c - 1‖ < 1 / 8 := by
      have h1 := (norm_fst_le ((z : NonSepCounterexampleSpace) -
        (x₀ : NonSepCounterexampleSpace))).trans_lt hz_dist
      simpa [hz_eq, x₀] using h1
    have hc_gt : (7 / 8 : ℝ) < ‖c‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) c
      rw [norm_one, norm_sub_rev] at htri
      linarith
    have hh₁_lt : ‖h₁‖ < 1 / 8 := by
      have h1 := (norm_snd_le ((z : NonSepCounterexampleSpace) -
        (x₀ : NonSepCounterexampleSpace))).trans_lt hz_dist
      have h2 := (norm_snd_le ((z : NonSepCounterexampleSpace) -
        (x₀ : NonSepCounterexampleSpace)).2).trans_lt h1
      have h3 := (norm_fst_le ((z : NonSepCounterexampleSpace) -
        (x₀ : NonSepCounterexampleSpace)).2.2).trans_lt h2
      simpa [hz_eq, x₀] using h3
    have hh₂_lt : ‖h₂‖ < 1 / 8 := by
      have h1 := (norm_snd_le ((z : NonSepCounterexampleSpace) -
        (x₀ : NonSepCounterexampleSpace))).trans_lt hz_dist
      have h2 := (norm_snd_le ((z : NonSepCounterexampleSpace) -
        (x₀ : NonSepCounterexampleSpace)).2).trans_lt h1
      have h3 := (norm_snd_le ((z : NonSepCounterexampleSpace) -
        (x₀ : NonSepCounterexampleSpace)).2.2).trans_lt h2
      have h4 := (norm_fst_le ((z : NonSepCounterexampleSpace) -
        (x₀ : NonSepCounterexampleSpace)).2.2.2).trans_lt h3
      simpa [hz_eq, x₀] using h4
    have hw_lt : ‖w - lp.single (E := fun _ : ℂ × ℕ ↦ ℂ) 2 (γ, 0) 1‖ < 1 / 4 := by
      have h1 := (norm_snd_le ((z : NonSepCounterexampleSpace) -
        (x₀ : NonSepCounterexampleSpace))).trans_lt hz_dist
      have h2 := (norm_snd_le ((z : NonSepCounterexampleSpace) -
        (x₀ : NonSepCounterexampleSpace)).2).trans_lt h1
      have h3 := (norm_snd_le ((z : NonSepCounterexampleSpace) -
        (x₀ : NonSepCounterexampleSpace)).2.2).trans_lt h2
      have h4 := (norm_snd_le ((z : NonSepCounterexampleSpace) -
        (x₀ : NonSepCounterexampleSpace)).2.2.2).trans_lt h3
      have h4' : ‖w - lp.single (E := fun _ : ℂ × ℕ ↦ ℂ) 2 (γ, 0) 1‖ < 1 / 8 := by
        simpa [hz_eq, x₀] using h4
      linarith
    have hTz_dist :
        ‖((T₀ ^ n) z : NonSepCounterexampleSpace) - (x₀ : NonSepCounterexampleSpace)‖ < 1 / 8 :=
      (dist_eq_norm ((T₀ ^ n) z) x₀) ▸ Metric.mem_ball.mp hTz
    have hTz_coe :
        (((T₀ ^ n) z : X₀) : NonSepCounterexampleSpace) =
          (nonSepModelOp ^ n) (c, t, h₁, h₂, w) := by
      rw [show (((T₀ ^ n) z : X₀) : NonSepCounterexampleSpace) =
            (((1 : ℂ)⁻¹ • nonSepModelOp) ^ n) (z : NonSepCounterexampleSpace) from
          restrict_pow_coe ((1 : ℂ)⁻¹ • nonSepModelOp) (ker_restrict_invariant heig) n z]
      rw [hinv_eq, hz_eq]
    have hy01_small :
        ‖∑ j ∈ Finset.range n, (rigidUnitaryOp ^ j) (vVec + y01Vec)‖ < 1 / 2 := by
      have h1 := (norm_snd_le (((T₀ ^ n) z : NonSepCounterexampleSpace) -
        (x₀ : NonSepCounterexampleSpace))).trans_lt hTz_dist
      have h2 := (norm_snd_le (((T₀ ^ n) z : NonSepCounterexampleSpace) -
        (x₀ : NonSepCounterexampleSpace)).2).trans_lt h1
      have h3 := (norm_fst_le (((T₀ ^ n) z : NonSepCounterexampleSpace) -
        (x₀ : NonSepCounterexampleSpace)).2.2).trans_lt h2
      rw [hTz_coe, nonSepModelOp_pow_apply] at h3
      have hret : ‖(rigidUnitaryOp ^ n) h₁ +
          c • ∑ j ∈ Finset.range n, (rigidUnitaryOp ^ j) (vVec + y01Vec)‖ < 1 / 8 := by
        simpa [x₀] using h3
      rw [add_comm ((rigidUnitaryOp ^ n) h₁)] at hret
      have htri := norm_sub_norm_le
        (c • ∑ j ∈ Finset.range n, (rigidUnitaryOp ^ j) (vVec + y01Vec))
        (-((rigidUnitaryOp ^ n) h₁))
      rw [norm_neg, sub_neg_eq_add, norm_smul, norm_rigidUnitaryOp_pow] at htri
      have hmul : ‖c‖ * ‖∑ j ∈ Finset.range n, (rigidUnitaryOp ^ j) (vVec + y01Vec)‖ < 1 / 4 := by
        linarith
      nlinarith [norm_nonneg (∑ j ∈ Finset.range n, (rigidUnitaryOp ^ j) (vVec + y01Vec))]
    obtain ⟨k, hblk⟩ : ∃ k : ℕ, nsN k ≤ nsM0 n ∧ nsM0 n < nsB k := by
      by_contra hnot
      exact absurd (norm_driftY01_ge hn fun k hk ↦ hnot ⟨k, hk⟩) hy01_small.not_ge
    have hk_range : k ∈ Finset.range (n + 1) := by
      have h1 := nsN_ge_succ k
      have h2 := nsM0_add_one_le_ns hn
      exact Finset.mem_range.mpr (by omega)
    have hγ_close : ‖γ - denseRatComplexSeq k‖ ≤ (1 / 2 : ℝ) ^ nsN k := by
      have h1 := (norm_snd_le (((T₀ ^ n) z : NonSepCounterexampleSpace) -
        (x₀ : NonSepCounterexampleSpace))).trans_lt hTz_dist
      have h2 := (norm_snd_le (((T₀ ^ n) z : NonSepCounterexampleSpace) -
        (x₀ : NonSepCounterexampleSpace)).2).trans_lt h1
      have h3 := (norm_snd_le (((T₀ ^ n) z : NonSepCounterexampleSpace) -
        (x₀ : NonSepCounterexampleSpace)).2.2).trans_lt h2
      have h4 := (norm_fst_le (((T₀ ^ n) z : NonSepCounterexampleSpace) -
        (x₀ : NonSepCounterexampleSpace)).2.2.2).trans_lt h3
      rw [hTz_coe, nonSepModelOp_pow_apply] at h4
      have hsum_eq :
          (∑ j ∈ Finset.range n, (rigidUnitaryOp ^ j) (c • y02Vec + t • vVec)) =
            c • ∑ j ∈ Finset.range n, (rigidUnitaryOp ^ j) (y02Vec + γ • vVec) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← map_smul]
        congr 1
        simp only [ht_eq, smul_add, smul_smul, mul_comm γ c]
      have hret : ‖(rigidUnitaryOp ^ n) h₂ +
          c • ∑ j ∈ Finset.range n, (rigidUnitaryOp ^ j) (y02Vec + γ • vVec)‖ < 1 / 8 := by
        rw [← hsum_eq]
        simpa [x₀] using h4
      rw [add_comm ((rigidUnitaryOp ^ n) h₂)] at hret
      have htri := norm_sub_norm_le
        (c • ∑ j ∈ Finset.range n, (rigidUnitaryOp ^ j) (y02Vec + γ • vVec))
        (-((rigidUnitaryOp ^ n) h₂))
      rw [norm_neg, sub_neg_eq_add, norm_smul, norm_rigidUnitaryOp_pow] at htri
      have hmul :
          ‖c‖ * ‖∑ j ∈ Finset.range n, (rigidUnitaryOp ^ j) (y02Vec + γ • vVec)‖ < 1 / 4 := by
        linarith
      have hy02_small :
          ‖∑ j ∈ Finset.range n, (rigidUnitaryOp ^ j) (y02Vec + γ • vVec)‖ < 1 := by
        nlinarith [norm_nonneg (∑ j ∈ Finset.range n, (rigidUnitaryOp ^ j) (y02Vec + γ • vVec))]
      by_contra hnot
      rw [not_le] at hnot
      linarith [norm_driftY02_ge hn hblk hnot]
    have hbad : nsBad γ n := nsBad_def γ n |>.mpr ⟨k, hk_range, hblk.1, hblk.2, hγ_close⟩
    have hw_ret_lt :
        ‖(nonSepShiftOp ^ n) w - lp.single (E := fun _ : ℂ × ℕ ↦ ℂ) 2 (γ, 0) 1‖ < 3 / 4 := by
      have h1 := (norm_snd_le (((T₀ ^ n) z : NonSepCounterexampleSpace) -
        (x₀ : NonSepCounterexampleSpace))).trans_lt hTz_dist
      have h2 := (norm_snd_le (((T₀ ^ n) z : NonSepCounterexampleSpace) -
        (x₀ : NonSepCounterexampleSpace)).2).trans_lt h1
      have h3 := (norm_snd_le (((T₀ ^ n) z : NonSepCounterexampleSpace) -
        (x₀ : NonSepCounterexampleSpace)).2.2).trans_lt h2
      have h4 := (norm_snd_le (((T₀ ^ n) z : NonSepCounterexampleSpace) -
        (x₀ : NonSepCounterexampleSpace)).2.2.2).trans_lt h3
      rw [hTz_coe, nonSepModelOp_pow_apply] at h4
      have h4' : ‖(nonSepShiftOp ^ n) w - lp.single (E := fun _ : ℂ × ℕ ↦ ℂ) 2 (γ, 0) 1‖ < 1 / 8 :=
        by simpa [x₀] using h4
      linarith
    linarith [not_near_single_of_nsBad hn hbad hw_lt]

/-- Non-separable refutation of Theorem 4.4 (`main.tex` L671–710): there exists a non-separable
complex Banach space $X$ with $\dim_{\mathbb{C}} X > 1$ and a recurrent (hence super-recurrent)
operator $T \in \mathcal{B}(X)$ with $\sigma_p(T^*) \ne \emptyset$ such that **no** closed
$T$-invariant hyperplane $\ker x^*$ ($x^* \ne 0$, $x^* \circ T = \mu x^*$) admits a recurrent
restriction $\mu^{-1} T|_{\ker x^*}$. -/
theorem exists_nonSeparable_superRecurrent_adjointEigenvector_no_hyperplane_recurrent :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℂ X) (_ : CompleteSpace X)
      (T : X →L[ℂ] X),
      ¬ TopologicalSpace.SeparableSpace X ∧
      (1 : Cardinal) < Module.rank ℂ X ∧
      IsRecurrentOperator T ∧
      IsSuperRecurrent T ∧
      (adjointPointSpectrum T).Nonempty ∧
      ∀ (μ : ℂ) (xStar : StrongDual ℂ X) (heig : xStar.comp T = μ • xStar), xStar ≠ 0 →
        ¬ IsRecurrentOperator ((μ⁻¹ • T).restrict (ker_restrict_invariant heig)) := by
  refine ⟨NonSepCounterexampleSpace, inferInstance, inferInstance, inferInstance, nonSepModelOp,
    not_separableSpace_nonSepCounterexampleSpace, one_lt_rank_nonSepCounterexampleSpace,
    nonSepModelOp_isRecurrentOperator, nonSepModelOp_isSuperRecurrent, ?_, ?_⟩
  · rw [nonSepModelOp_adjointPointSpectrum_eq]
    exact Set.singleton_nonempty 1
  · intro μ xStar heig hxStar
    exact nonSepModelOp_every_invariant_hyperplane_not_isRecurrentOperator μ xStar heig hxStar

end AdjointSpectrumAndNoRecurrentHyperplane

end Papers.arxiv_2102_12170
