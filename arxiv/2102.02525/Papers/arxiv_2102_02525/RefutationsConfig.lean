module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Liang, Youlong Wu, "Improved
   Communication Efficiency for Distributed Mean Estimation with Side Information",
   arXiv:2102.02525 (v1), https://arxiv.org/abs/2102.02525. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02525.ChainProtocol

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Two-Cluster Counterexample Configuration and Exact MSE for $Q_{\mathrm{Pro}}$

This module constructs rigorous, standard-Lean-axioms formal disproofs for the proposed
shared-randomness chain estimator $Q_{\mathrm{Pro}}$ in Liang and Wu (`arXiv:2102.02525v1`,
Sections IV and V):

1. **Exact closed-form MSE under Algorithm 2 (`chainSMPProtocolProShared_algoTwo_mse_rescaled` and
   `chainSMPProtocolProShared_algoTwo_mse_unscaled`)**: On the two-cluster configuration
   $x_i = 0$ ($i \in [n]$), $y_0 = 0$, $y_i = \Delta e_0$ ($i \ne 0$) with bounds
   $\Delta_0 = \delta$, $\Delta_i = \Delta$ ($i \ne 0$), $\Delta_{ij} = \delta$, the shared
   randomness $(R, S)$ causes every client $i \ne 0$ to emit the identical subsampled error
   vector, yielding exact MSE $((n - 1)/n)^2 \frac{1 - \mu}{\mu} \Delta^2$ for rescaled
   $c = \mu^{-1}$ and $((n - 1)/n)^2 (1 - \mu) \Delta^2$ for unscaled $c = 1$.
The disproof of Equation (14) Step 1 (`eq14_step1_lemma2_refutation`) is provided in
`Papers.arxiv_2102_02525.RefutationsProtocol`, and concrete/asymptotic refutations of
Theorem 2 (`\label{final}`, `\eqref{OurBound}`), Remark 1, and Remark 3 are provided in
`RefutationsMain`.
-/

public section

namespace Papers.arxiv_2102_02525

open MeasureTheory ProbabilityTheory Real Finset
open scoped BigOperators ENNReal

/-! ### Canonical Two-Cluster Counterexample Configuration -/

/-- Zero client vector profile $x_i = 0$ for all $i \in [n]$. -/
noncomputable def refutationX (n d : ℕ) : Fin n → EuclideanSpace ℝ (Fin d) := 0

/-- Unfolding lemma for `refutationX`. -/
theorem refutationX_def (n d : ℕ) :
    refutationX n d = (0 : Fin n → EuclideanSpace ℝ (Fin d)) := by rfl

/-- Two-cluster server side-information profile $y_0 = 0$ and $y_i = \Delta e_0$ for $i \ne 0$. -/
noncomputable def refutationY {n d : ℕ} (hd : 1 ≤ d) (Δ : ℝ) : Fin n → EuclideanSpace ℝ (Fin d) :=
  fun i ↦ if i.val = 0 then 0 else Δ • EuclideanSpace.single ⟨0, hd⟩ 1

/-- Unfolding lemma for `refutationY`. -/
theorem refutationY_def {n d : ℕ} (hd : 1 ≤ d) (Δ : ℝ) (i : Fin n) :
    refutationY hd Δ i = if i.val = 0 then 0 else Δ • EuclideanSpace.single ⟨0, hd⟩ 1 := by rfl

/-- Side-information distance bounds $\Delta_0 = \delta$ and $\Delta_i = \Delta$ for $i \ne 0$. -/
def refutationSideBounds (n : ℕ) (δ Δ : ℝ) : Fin n → ℝ := fun i ↦ if i.val = 0 then δ else Δ

/-- Unfolding lemma for `refutationSideBounds`. -/
theorem refutationSideBounds_def (n : ℕ) (δ Δ : ℝ) (i : Fin n) :
    refutationSideBounds n δ Δ i = if i.val = 0 then δ else Δ := by rfl

/-- Constant pairwise client distance bounds $\Delta_{ij} = \delta$. -/
def refutationPairBounds (n : ℕ) (δ : ℝ) : Fin n → Fin n → ℝ := fun _ _ ↦ δ

/-- Unfolding lemma for `refutationPairBounds`. -/
theorem refutationPairBounds_def (n : ℕ) (δ : ℝ) (i j : Fin n) :
    refutationPairBounds n δ i j = δ := by rfl

/-- Feasibility of `(refutationX, refutationY)` under `ValidDistances` for `0 ≤ δ, Δ`. -/
theorem refutation_validDistances {n d : ℕ} (hd : 1 ≤ d) {δ Δ : ℝ} (hδ : 0 ≤ δ) (hΔ : 0 ≤ Δ) :
    ValidDistances (refutationX n d) (refutationY hd Δ)
      (refutationSideBounds n δ Δ) (refutationPairBounds n δ) := by
  rw [validDistances_iff]
  refine ⟨fun i ↦ ?_, fun _ _ ↦ hδ, fun _ _ ↦ rfl, fun i ↦ ?_, fun _ _ ↦ ?_⟩
  · dsimp [refutationSideBounds]; split_ifs <;> assumption
  · dsimp [refutationX, refutationY, refutationSideBounds]; split_ifs
    · simp [hδ]
    · rw [zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg hΔ, PiLp.norm_single, norm_one,
      mul_one]
  · simp [refutationX, refutationPairBounds, hδ]

/-- Strict positivity of `refutationSideBounds` when `0 < δ` and `0 < Δ`. -/
theorem refutationSideBounds_pos (n : ℕ) {δ Δ : ℝ} (hδ : 0 < δ) (hΔ : 0 < Δ) (i : Fin n) :
    0 < refutationSideBounds n δ Δ i := by dsimp [refutationSideBounds]; split_ifs <;> assumption

/-- Monotonicity of `refutationSideBounds` whenever `δ ≤ Δ`. -/
theorem refutationSideBounds_monotone (n : ℕ) {δ Δ : ℝ} (hδΔ : δ ≤ Δ) :
    Monotone (refutationSideBounds n δ Δ) := by
  intro i j hij; dsimp [refutationSideBounds]; split_ifs with hi hj hj
  · exact le_rfl
  · exact hδΔ
  · exfalso; exact hi (Nat.eq_zero_of_le_zero (hj ▸ hij))
  · exact le_rfl

/-- For every `n ≥ 2`, `(1, 1, 4 * n + 60)` lies in `pairRegionTwo n`. -/
theorem pairRegionTwo_one_one {n : ℕ} (hn : 2 ≤ n) : pairRegionTwo n 1 1 (4 * (n : ℝ) + 60) := by
  rw [pairRegionTwo_def, chainCoeffC_def]
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hexp1 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp23 : (1 : ℝ) ≤ Real.exp ((2 : ℝ) / 3) := Real.one_le_exp (by positivity)
  have hc1 : 576 * (2 : ℝ) ^ 2 / Real.exp 1 ≤ 1152 := by rw [div_le_iff₀ (Real.exp_pos 1)]; linarith
  have hc2 : 3 * (n : ℝ) + 36 / Real.exp ((2 : ℝ) / 3) ≤ 3 * (n : ℝ) + 36 := by
    have : 36 / Real.exp ((2 : ℝ) / 3) ≤ 36 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have hmax_c : max (576 * (2 : ℝ) ^ 2 / Real.exp 1) (3 * (n : ℝ) + 36 / Real.exp ((2 : ℝ) / 3)) ≤
      3 * (n : ℝ) + 1152 := max_le (by linarith) (by linarith)
  apply max_lt <;> nlinarith

/-- For every `n ≥ 2`, `(refutationSideBounds n 1 (4 * n + 60), refutationPairBounds n 1)`
places every `(0, i)` (`i ≠ 0`) in `pairRegionTwo n` and `algoTwoChains` in `improvedRegion`. -/
theorem refutation_improvedRegion {n : ℕ} (hn : 2 ≤ n) :
    let Δs := refutationSideBounds n 1 (4 * (n : ℝ) + 60)
    let Δc := refutationPairBounds n 1
    (∀ i : Fin n, i ≠ ⟨0, by omega⟩ →
      pairRegionTwo n (Δs ⟨0, by omega⟩) (Δc ⟨0, by omega⟩ i) (Δs i)) ∧
    improvedRegion (algoTwoChains n Δs Δc) Δs Δc := by
  intro Δs Δc
  have hpair : ∀ i : Fin n, i ≠ ⟨0, by omega⟩ →
      pairRegionTwo n (Δs ⟨0, by omega⟩) (Δc ⟨0, by omega⟩ i) (Δs i) := by
    intro i hi; have hi0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
    dsimp [Δs, Δc, refutationSideBounds, refutationPairBounds]
    simp only [↓reduceIte, hi0]; exact pairRegionTwo_one_one hn
  refine ⟨hpair, algoTwoChains_improvedRegion n Δs Δc ?_⟩
  refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_, hpair ⟨1, by omega⟩ (by simp [Fin.ext_iff])⟩; simp

/-! ### Exact Closed-Form MSE of Shared-Randomness $Q_{\mathrm{Pro}}$ under Algorithm 2 -/

/-- Inverse Hadamard rotation sends the zero vector to zero. -/
theorem hadamardInvRotate_zero_vec {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ)
    (rSign : Fin d → ℝ) : hadamardInvRotate W rSign 0 = 0 := by
      ext k; simp [hadamardInvRotate_apply]

/-- Sum of an indicator skipping index `0` over `Fin n`. -/
theorem sum_ite_val_zero_eq {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hn : 1 ≤ n) (v : E) :
    (∑ i : Fin n, if i.val = 0 then (0 : E) else v) = ((n : ℝ) - 1) • v := by
  have hadd : (∑ i : Fin n, if i.val = 0 then (0 : E) else v) +
      (∑ i : Fin n, if i.val = 0 then v else 0) = (n : ℝ) • v := by
    rw [← Finset.sum_add_distrib]
    simp_rw [show ∀ i : Fin n, (if i.val = 0 then (0 : E) else v) +
      (if i.val = 0 then v else 0) = v from fun i ↦ by split_ifs <;> simp]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
  have hsingle : (∑ i : Fin n, if i.val = 0 then v else (0 : E)) = v := by
    rw [Finset.sum_eq_single ⟨0, hn⟩]
    · simp
    · intro i _ hi; have : i.val ≠ 0 := fun h ↦ hi (Fin.ext h); simp [this]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  rw [hsingle] at hadd
  have hsub : (∑ i : Fin n, if i.val = 0 then (0 : E) else v) =
      (n : ℝ) • v - (1 : ℝ) • v := by rw [one_smul]; exact eq_sub_of_add_eq hadd
  rwa [← sub_smul] at hsub

private theorem moduloQuantize_zero_zero (k : ℕ) [NeZero k] (ε u : ℝ) (hu : 0 ≤ u) :
    moduloQuantize k ε 0 0 u = 0 := by
  by_cases hε : ε ≤ 0
  · exact moduloQuantize_of_nonpos hε 0 0 u
  · have hε_pos : 0 < ε := not_le.mp hε
    rw [moduloQuantize_of_pos hε_pos, moduloEncodeFin_val_cast,
      moduloEncodeInt_def, moduloGridInt_def, moduloFrac_def]
    simp only [zero_div, Int.floor_zero, Int.cast_zero, sub_zero, not_lt.mpr hu,
      ↓reduceIte, Int.zero_emod, moduloDecode_of_pos hε_pos, moduloDecodeZ_def]; norm_num

private theorem abs_hadamardRotate_single_zero {d : ℕ} {W : Matrix (Fin d) (Fin d) ℝ}
    {rSign : Fin d → ℝ} (hW : W.IsHadamard) (hs : ∀ k, rSign k = 1 ∨ rSign k = -1)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (hd0 : 0 < d) (j : Fin d) :
    |hadamardRotate W rSign (Δ • EuclideanSpace.single ⟨0, hd0⟩ 1) j| = Δ / Real.sqrt d := by
  rw [hadamardRotate_apply, Finset.sum_eq_single ⟨0, hd0⟩]
  · simp only [PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul, mul_one]
    have hWj_sq : W j ⟨0, hd0⟩ ^ 2 = 1 := by
      simpa [star_trivial, sq] using (Unitary.mem_iff.mp (hW.apply_mem j ⟨0, hd0⟩)).1
    have hWj : |W j ⟨0, hd0⟩| = 1 := by
      rcases sq_eq_one_iff.mp hWj_sq with h | h <;> simp [h]
    have hs0 : |rSign ⟨0, hd0⟩| = 1 := by rcases hs ⟨0, hd0⟩ with h | h <;> simp [h]
    rw [abs_mul, abs_mul, abs_mul, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _),
      hWj, hs0, abs_of_nonneg hΔ, one_mul, one_mul, div_eq_inv_mul]
  · intro k _ hk; simp [hk]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

private theorem div_sqrt_le_chainSideParam {n d : ℕ} (hn : 2 ≤ n) (hd0 : 0 < d)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) : Δ / Real.sqrt d ≤ chainSideParam n d Δ := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd0
  have hlog2 : 0.6931471803 < Real.log (n : ℝ) :=
    Real.log_two_gt_d9.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hlog_ge : (1 : ℝ) ≤ 6 * Real.log (Real.sqrt n) := by
    rw [show 6 * Real.log (Real.sqrt n) = 3 * Real.log n by
      rw [Real.log_sqrt (by positivity)]; ring]; linarith
  have hsq_le : (Δ / Real.sqrt d) ^ 2 ≤ 6 * (Δ ^ 2 / (d : ℝ)) * Real.log (Real.sqrt n) := by
    rw [div_pow, Real.sq_sqrt hd_pos.le]; nlinarith [div_nonneg (sq_nonneg Δ) hd_pos.le]
  rw [chainSideParam_def, ← Real.sqrt_sq (div_nonneg hΔ (Real.sqrt_nonneg _))]
  exact Real.sqrt_le_sqrt hsq_le

private theorem chainProRev_singleton_zero_eq {n d : ℕ} (hn : 1 ≤ n) (k : ℕ) [NeZero k]
    (W : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (Δs' : Fin n → ℝ) (Δc' : Fin n → Fin n → ℝ)
    (hd0 : 0 < d) (Δ : ℝ) (ω : ClientRand d) (hu : 0 ≤ ω.2.1) :
    chainProRev k W c Δs' Δc' (refutationX n d) (refutationY hd0 Δ) (fun _ ↦ ω)
      [⟨0, hn⟩] = 0 := by
  rw [chainProRev_singleton]
  have h0 : ∀ j : Fin d, moduloQuantize k (chainEpsParam k (Δs' ⟨0, hn⟩))
      (hadamardRotate W ω.1 (refutationY hd0 Δ ⟨0, hn⟩) j)
      (hadamardRotate W ω.1 (refutationX n d ⟨0, hn⟩) j) ω.2.1 = 0 := fun j ↦ by
    simp only [refutationX, refutationY, ↓reduceIte, Pi.zero_apply, hadamardRotate_zero,
      PiLp.zero_apply]; exact moduloQuantize_zero_zero k _ _ hu
  simp_rw [h0]; rw [subsampleRotatedVec_def]; ext j
  simp [refutationY, hadamardRotate_zero, hadamardInvRotate_apply]

private theorem chainProRev_pair_zero_eq {n d : ℕ} (hn : 1 ≤ n) (k : ℕ) [NeZero k]
    (W : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (Δs' : Fin n → ℝ) (Δc' : Fin n → Fin n → ℝ)
    (hd0 : 0 < d) (Δ : ℝ) (ω : ClientRand d) (hu : 0 ≤ ω.2.1) (i : Fin n) :
    chainProRev k W c Δs' Δc' (refutationX n d) (refutationY hd0 Δ) (fun _ ↦ ω)
      [i, ⟨0, hn⟩] = subsampleRotatedVec W ω.1 c ω.2.2 0 (refutationY hd0 Δ i) := by
  rw [chainProRev_cons_cons, chainProRev_singleton_zero_eq hn k W c Δs' Δc' hd0 Δ ω hu]
  have h0 : ∀ j : Fin d, moduloQuantize k
      (chainEpsParam k (revChainWeight Δs' Δc' [i, ⟨0, hn⟩]))
      (hadamardRotate W ω.1 0 j) (hadamardRotate W ω.1 (refutationX n d i) j) ω.2.1 = 0 :=
    fun j ↦ by
      simp only [refutationX, Pi.zero_apply, hadamardRotate_zero, PiLp.zero_apply]
      exact moduloQuantize_zero_zero k _ _ hu
  simp_rw [h0]; rfl

private theorem chainProRev_singleton_nonzero_eq {n d : ℕ} (hn : 2 ≤ n) (hd0 : 0 < d)
    {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.IsHadamard) (c δ Δ : ℝ) (hΔ : 0 < Δ)
    (ω : ClientRand d) (hs : ∀ k, ω.1 k = 1 ∨ ω.1 k = -1)
    (hu : ω.2.1 ∈ Set.Ico (0 : ℝ) 1) {i : Fin n} (hi0 : i.val ≠ 0) :
    let k := wynerZivK n
    let Δs' : Fin n → ℝ := fun a ↦ chainSideParam n d (refutationSideBounds n δ Δ a)
    let Δc' : Fin n → Fin n → ℝ := fun a b ↦ chainEdgeParam n d (refutationPairBounds n δ a b)
    chainProRev k W c Δs' Δc' (refutationX n d) (refutationY hd0 Δ) (fun _ ↦ ω) [i] =
      subsampleRotatedVec W ω.1 c ω.2.2 0 (refutationY hd0 Δ i) := by
  intro k Δs' Δc'
  rw [chainProRev_singleton]
  have hk8 : 8 ≤ k := eight_le_wynerZivK hn
  have hΔ' : Δs' i = chainSideParam n d Δ := by dsimp [Δs', refutationSideBounds]; simp [hi0]
  have hε_pos : 0 < chainEpsParam k (Δs' i) := by
    have hΔ'_pos : 0 < Δs' i :=
      lt_of_lt_of_le (div_pos hΔ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd0)))
        (hΔ' ▸ div_sqrt_le_chainSideParam hn hd0 hΔ.le)
    rw [chainEpsParam_def]; have : (8 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk8
    exact div_pos (by positivity) (by linarith)
  have hcond : 2 * (chainEpsParam k (Δs' i) + Δs' i) ≤ (k : ℝ) * chainEpsParam k (Δs' i) :=
    (two_mul_add_chainEpsParam_eq (by omega) (Δs' i)).le
  have hyi : refutationY hd0 Δ i = Δ • EuclideanSpace.single ⟨0, hd0⟩ 1 := by
    dsimp [refutationY]; simp [hi0]
  have h0 : ∀ j : Fin d, moduloQuantize k (chainEpsParam k (Δs' i))
      (hadamardRotate W ω.1 (refutationY hd0 Δ i) j)
      (hadamardRotate W ω.1 (refutationX n d i) j) ω.2.1 = 0 := fun j ↦ by
    have hxh : |hadamardRotate W ω.1 (refutationX n d i) j -
        hadamardRotate W ω.1 (refutationY hd0 Δ i) j| ≤ Δs' i := by
      simp only [refutationX, Pi.zero_apply, hadamardRotate_zero, PiLp.zero_apply,
        zero_sub, abs_neg, hyi]
      exact (abs_hadamardRotate_single_zero hW hs hΔ.le hd0 j).le.trans
        (hΔ' ▸ div_sqrt_le_chainSideParam hn hd0 hΔ.le)
    rw [moduloQuantize_eq_grid hε_pos hcond hxh hu, moduloGridInt_def, moduloFrac_def]
    simp only [refutationX, Pi.zero_apply, hadamardRotate_zero, PiLp.zero_apply,
      zero_div, Int.floor_zero, Int.cast_zero, sub_zero, not_lt.mpr hu.1, ↓reduceIte, zero_mul]
  simp_rw [h0]; rfl

private theorem algoTwoChains_refutation_cases {n : ℕ} (hn : 2 ≤ n) (δ Δ : ℝ) :
    let Δs := refutationSideBounds n δ Δ
    let Δc := refutationPairBounds n δ
    algoTwoChains n Δs Δc ⟨0, by omega⟩ = ClientChain.singleton ⟨0, by omega⟩ ∧
    ∀ i : Fin n, i.val ≠ 0 →
      algoTwoChains n Δs Δc i = ClientChain.singleton i ∨
        ∃ (hti : ⟨0, by omega⟩ < i),
          algoTwoChains n Δs Δc i = ClientChain.pair (ne_of_lt hti) := by
  intro Δs Δc
  refine ⟨?_, fun i hi0 ↦ ?_⟩
  · rw [algoTwoChains_def]; exact algoTwoChainsWith_zero (by omega) _ Δs Δc
  · rw [algoTwoChains_def]
    rcases algoTwoChainsWith_eq_singleton_or_pair n (pairRegionTwo n) Δs Δc i with
      h | ⟨t, hti, htR, hpair⟩
    · exact Or.inl h
    · obtain ⟨tval, htlt⟩ := t
      have ht0 : tval = 0 := by
        by_contra htne
        have h5 := pairRegionTwo_implies_five_sq_lt htR
        dsimp [Δs, refutationSideBounds] at h5; simp only [htne, hi0, ↓reduceIte] at h5
        nlinarith [sq_nonneg Δ]
      subst ht0; exact Or.inr ⟨hti, hpair⟩

private theorem ae_card_uniformSubsetMeasure {d s : ℕ} :
    ∀ᵐ S ∂uniformSubsetMeasure d s, S.card = s := by
  rw [ae_iff, uniformSubsetMeasure_def, Measure.uniformOfFinset_apply]
  simp only [Set.mem_ofPred_eq]
  rw [show Finset.filter (fun S : Finset (Fin d) ↦ ¬ S.card = s) (subsetCardFinset d s) = ∅ by
    ext S; simp [mem_subsetCardFinset]]; simp

private theorem integral_subsampleRotatedVec_unscaled_zero {d s : ℕ}
    {W : Matrix (Fin d) (Fin d) ℝ} {rSign : Fin d → ℝ}
    (hsd : s ≤ d) (hW : W.IsHadamard) (hs : ∀ k, rSign k = 1 ∨ rSign k = -1)
    (y : EuclideanSpace ℝ (Fin d)) :
    ∫ S, ‖subsampleRotatedVec W rSign 1 S 0 y - 0‖ ^ 2 ∂uniformSubsetMeasure d s =
      (1 - (s : ℝ) / (d : ℝ)) * ‖y‖ ^ 2 := by
  have hcard_pos : (0 : ℝ) < (subsetCardFinset d s).card :=
    Nat.cast_pos.mpr (subsetCardFinset_nonempty hsd).card_pos
  have hnorm_pt : ∀ S : Finset (Fin d),
      ‖subsampleRotatedVec W rSign 1 S 0 y - 0‖ ^ 2 =
        ∑ j : Fin d, (hadamardRotate W rSign y j) ^ 2 *
          (1 - if j ∈ S then (1 : ℝ) else 0) := fun S ↦ by
    rw [sub_zero, ← norm_hadamardRotate hW hs, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hadamardRotate_subsampleRotatedVec hW hs]; by_cases hj : j ∈ S <;> simp [hj]
  rw [integral_uniformSubsetMeasure]; simp only [smul_eq_mul, hnorm_pt]
  rw [Finset.sum_comm, Finset.mul_sum]
  have hcoord : ∀ j : Fin d, ((subsetCardFinset d s).card : ℝ)⁻¹ *
      ∑ S ∈ subsetCardFinset d s, (hadamardRotate W rSign y j) ^ 2 *
        (1 - if j ∈ S then (1 : ℝ) else 0) =
      (1 - (s : ℝ) / (d : ℝ)) * (hadamardRotate W rSign y j) ^ 2 := fun j ↦ by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      mul_left_comm ((subsetCardFinset d s).card : ℝ)⁻¹, mul_sub, inv_mul_cancel₀ hcard_pos.ne']
    have hprob := uniformSubsetMeasure_mem_prob hsd j
    rw [measureReal_def, uniformSubsetMeasure_def, Measure.uniformOfFinset_apply,
      ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at hprob
    simp only [Set.mem_ofPred_eq, Finset.card_filter, Nat.cast_sum,
      Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at hprob
    rw [div_eq_inv_mul] at hprob; rw [hprob, mul_comm]
  simp_rw [hcoord, ← Finset.mul_sum]
  have hnorm_y : ∑ j : Fin d, (hadamardRotate W rSign y j) ^ 2 = ‖y‖ ^ 2 := by
    rw [← norm_hadamardRotate hW hs, EuclideanSpace.real_norm_sq_eq]
  rw [hnorm_y]

/-- Measurability of a coordinate of `hadamardRotate` composed with measurable maps. -/
theorem measurable_hadamardRotate_coord_comp {α : Type*} [MeasurableSpace α] {d : ℕ}
    (W : Matrix (Fin d) (Fin d) ℝ) {rSign : α → Fin d → ℝ}
    {v : α → EuclideanSpace ℝ (Fin d)} (hr : Measurable rSign) (hv : Measurable v) (j : Fin d) :
    Measurable (fun a ↦ hadamardRotate W (rSign a) (v a) j) := by
  rw [show (fun a ↦ hadamardRotate W (rSign a) (v a) j) =
      fun a ↦ (Real.sqrt d)⁻¹ * ∑ k : Fin d, W j k * (rSign a k * (v a).ofLp k) from
    funext fun a ↦ hadamardRotate_apply W (rSign a) (v a) j]
  exact measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
    measurable_const.mul (((measurable_pi_apply k).comp hr).mul
      (((measurable_pi_apply k).comp (WithLp.measurable_ofLp 2 (Fin d → ℝ))).comp hv)))

/-- Measurability of a coordinate of `hadamardRotate` as a function of the sign vector. -/
theorem measurable_hadamardRotate_coord_local {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    Measurable (fun rSign : Fin d → ℝ ↦ hadamardRotate W rSign v j) :=
  measurable_hadamardRotate_coord_comp W measurable_id measurable_const j

private theorem measurable_hadamardInvRotate_local {α : Type*} [MeasurableSpace α] {d : ℕ}
    (W : Matrix (Fin d) (Fin d) ℝ) {rSign : α → Fin d → ℝ} {v : α → Fin d → ℝ}
    (hr : Measurable rSign) (hv : ∀ j, Measurable fun a ↦ v a j) :
    Measurable (fun a ↦ hadamardInvRotate W (rSign a) (WithLp.toLp 2 (v a))) := by
  refine (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp (measurable_pi_iff.mpr fun k ↦ ?_)
  rw [show (fun a ↦ (hadamardInvRotate W (rSign a) (WithLp.toLp 2 (v a))).ofLp k) =
      fun a ↦ (Real.sqrt d)⁻¹ * rSign a k * ∑ j : Fin d, W j k * v a j from
    funext fun a ↦ hadamardInvRotate_apply W (rSign a) (WithLp.toLp 2 (v a)) k]
  exact (measurable_const.mul ((measurable_pi_apply k).comp hr)).mul
    (Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (hv j))

/-- Measurability of `subsampleRotatedVec` on `ClientRand d`. -/
theorem measurable_subsampleRotatedVec_local {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ)
    (c : ℝ) {zHat : ClientRand d → Fin d → ℝ} (hz : ∀ j, Measurable fun ω ↦ zHat ω j)
    (y : EuclideanSpace ℝ (Fin d)) :
    Measurable fun ω : ClientRand d ↦
      subsampleRotatedVec W ω.1 c ω.2.2 (WithLp.toLp 2 (zHat ω)) y := by
  rw [show (fun ω : ClientRand d ↦
        subsampleRotatedVec W ω.1 c ω.2.2 (WithLp.toLp 2 (zHat ω)) y) =
      fun ω ↦ hadamardInvRotate W ω.1 (WithLp.toLp 2 fun j ↦
        (hadamardRotate W ω.1 y) j + if j ∈ ω.2.2 then
          c * (zHat ω j - (hadamardRotate W ω.1 y) j) else 0) from
    funext fun ω ↦ subsampleRotatedVec_def W ω.1 c ω.2.2 (WithLp.toLp 2 (zHat ω)) y]
  have h1 : Measurable (fun ω : ClientRand d ↦ ω.1) := measurable_fst
  refine measurable_hadamardInvRotate_local W h1 fun j ↦ ?_
  have hRy := (measurable_hadamardRotate_coord_local W y j).comp h1
  exact hRy.add (Measurable.ite
    ((measurableSet_mem_finset j).preimage (measurable_snd.comp measurable_snd))
    (measurable_const.mul ((hz j).sub hRy)) measurable_const)

private theorem measurable_subsampleRotatedVec_zero {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ)
    (c : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    Measurable fun ω : ClientRand d ↦ subsampleRotatedVec W ω.1 c ω.2.2 0 y := by
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) = WithLp.toLp 2 (fun _ : Fin d ↦ (0 : ℝ)) := by
    ext j; rfl
  rw [h0]
  exact measurable_subsampleRotatedVec_local W c (fun _ ↦ measurable_const) y

private theorem integrable_subsampleRotatedVec_norm_sq {d s : ℕ} (hsd : s ≤ d)
    {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.IsHadamard) (c : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω : ClientRand d ↦ ‖subsampleRotatedVec W ω.1 c ω.2.2 0 y - 0‖ ^ 2)
      (clientRandMeasure d s) := by
  have : IsProbabilityMeasure (clientRandMeasure d s) :=
    isProbabilityMeasure_clientRandMeasure hsd
  have hmeas_vec : Measurable fun ω : ClientRand d ↦ subsampleRotatedVec W ω.1 c ω.2.2 0 y :=
    measurable_subsampleRotatedVec_zero W c y
  have hae_signs : ∀ᵐ ω ∂clientRandMeasure d s, ∀ k : Fin d, ω.1 k = 1 ∨ ω.1 k = -1 := by
    rw [clientRandMeasure_def]
    exact Measure.quasiMeasurePreserving_fst.ae (ae_sign_rademacherSignMeasure d)
  refine Integrable.of_bound
    ((hmeas_vec.sub measurable_const).norm.pow_const 2).aestronglyMeasurable
    ((1 + |c|) ^ 2 * ‖y‖ ^ 2) ?_
  filter_upwards [hae_signs] with ω hs
  rw [Real.norm_of_nonneg (sq_nonneg _), sub_zero, ← norm_hadamardRotate hW hs,
    EuclideanSpace.real_norm_sq_eq]
  have hcoord : ∀ j : Fin d,
      (hadamardRotate W ω.1 (subsampleRotatedVec W ω.1 c ω.2.2 0 y)).ofLp j ^ 2 ≤
        (1 + |c|) ^ 2 * (hadamardRotate W ω.1 y).ofLp j ^ 2 := fun j ↦ by
    rw [hadamardRotate_subsampleRotatedVec hW hs]
    have habs : |(hadamardRotate W ω.1 y) j +
        if j ∈ ω.2.2 then c * ((0 : EuclideanSpace ℝ (Fin d)) j - (hadamardRotate W ω.1 y) j)
        else 0| ≤ (1 + |c|) * |(hadamardRotate W ω.1 y) j| := by
      split_ifs with hj
      · simp only [PiLp.zero_apply, zero_sub, mul_neg, ← sub_eq_add_neg]
        calc |(hadamardRotate W ω.1 y) j - c * (hadamardRotate W ω.1 y) j|
            ≤ |(hadamardRotate W ω.1 y) j| + |c * (hadamardRotate W ω.1 y) j| := abs_sub _ _
          _ = (1 + |c|) * |(hadamardRotate W ω.1 y) j| := by rw [abs_mul]; ring
      · simp only [add_zero]; nlinarith [abs_nonneg c, abs_nonneg ((hadamardRotate W ω.1 y) j)]
    simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  calc ∑ j : Fin d, (hadamardRotate W ω.1 (subsampleRotatedVec W ω.1 c ω.2.2 0 y)).ofLp j ^ 2
      ≤ ∑ j : Fin d, (1 + |c|) ^ 2 * (hadamardRotate W ω.1 y).ofLp j ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ hcoord j
    _ = (1 + |c|) ^ 2 * ‖y‖ ^ 2 := by
        rw [← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq, norm_hadamardRotate hW hs]

/-- Exact closed-form MSE of shared-randomness $Q_{\mathrm{Pro}}$ on the two-cluster
configuration for star-or-Algorithm-2 chain families. -/
theorem chainSMPProtocolProShared_starOrAlgo_mse {n d s r : ℕ}
    (hn : 2 ≤ n) (hs_pos : 1 ≤ s) (hsd : s ≤ d) (hsr : s * wynerZivBits n ≤ r)
    {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.IsHadamard) {c δ Δ V : ℝ} (hΔ : 0 < Δ)
    {L : ∀ i : Fin n, ClientChain n i} (hL : IsPrefixClosedChains L)
    (hL0 : L ⟨0, by omega⟩ = ClientChain.singleton ⟨0, by omega⟩)
    (hLi : ∀ i : Fin n, i.val ≠ 0 →
      L i = ClientChain.singleton i ∨
        ∃ (hti : ⟨0, by omega⟩ < i), L i = ClientChain.pair (ne_of_lt hti))
    (hinner : ∀ rSign : Fin d → ℝ, (∀ k, rSign k = 1 ∨ rSign k = -1) →
      ∫ S, ‖subsampleRotatedVec W rSign c S 0
          (Δ • EuclideanSpace.single ⟨0, lt_of_lt_of_le hs_pos hsd⟩ 1) - 0‖ ^ 2
        ∂uniformSubsetMeasure d s = V) :
    protocolMSE (clientRandMeasure d s)
        (chainSMPProtocolProShared n d d r s (le_refl d) hsr c
          (refutationSideBounds n δ Δ) (refutationPairBounds n δ) W L)
        (refutationX n d) (refutationY (lt_of_lt_of_le hs_pos hsd) Δ) =
      ENNReal.ofReal ((((n : ℝ) - 1) / (n : ℝ)) ^ 2 * V) := by
  have hd0 : 0 < d := lt_of_lt_of_le hs_pos hsd
  let Δs := refutationSideBounds n δ Δ; let Δc := refutationPairBounds n δ
  have : IsProbabilityMeasure (uniformSubsetMeasure d s) :=
    isProbabilityMeasure_uniformSubsetMeasure hsd
  have : IsProbabilityMeasure (clientRandMeasure d s) :=
    isProbabilityMeasure_clientRandMeasure hsd
  have unpad_refl : ∀ v : EuclideanSpace ℝ (Fin d), unpadVec (d := d) v = v := fun v ↦ by
    ext j; simp [unpadVec_apply, j.isLt]
  have zeroPad_refl : ∀ v : EuclideanSpace ℝ (Fin d), zeroPadVec (le_refl d) v = v := fun v ↦ by
    ext j; simp [zeroPadVec_apply, j.isLt]
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd0⟩ 1
  have hest_vec_ae : ∀ (rSign : Fin d → ℝ), (∀ k, rSign k = 1 ∨ rSign k = -1) →
      ∀ (u : ℝ), u ∈ Set.Ico (0 : ℝ) 1 → ∀ (S : Finset (Fin d)), S.card = s →
        (chainSMPProtocolProShared n d d r s (le_refl d) hsr c Δs Δc W L).estimate
            (refutationX n d) (refutationY hd0 Δ) (rSign, u, S) =
          (((n : ℝ) - 1) / (n : ℝ)) • subsampleRotatedVec W rSign c S 0 (Δ • e0) := by
    intro rSign hs u hu S hS
    rw [chainSMPProtocolProShared_estimate_eq_on (le_refl d) hsr c Δs Δc W hL _ _
      (rSign, u, S) hS]
    have hterm : ∀ i : Fin n,
        (chainProSharedEstimator n d d (wynerZivK n) (le_refl d) c Δs Δc W L).estimate
          i (refutationX n d) (refutationY hd0 Δ) (rSign, u, S) =
          if i.val = 0 then 0 else subsampleRotatedVec W rSign c S 0 (Δ • e0) := fun i ↦ by
      rw [chainProSharedEstimator_apply, unpad_refl, chainProVec_def]; simp_rw [zeroPad_refl]
      by_cases hi0 : i.val = 0
      · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
        simp only [hi0, ↓reduceIte]
        rw [hi_eq, hL0, ClientChain.singleton_nodes, List.reverse_singleton]
        exact chainProRev_singleton_zero_eq (by omega) _ W c _ _ hd0 Δ (rSign, u, S) hu.1
      · simp only [hi0, ↓reduceIte]
        have hyi : refutationY hd0 Δ i = Δ • e0 := by dsimp [refutationY, e0]; simp [hi0]
        rcases hLi i hi0 with hsing | ⟨hti, hpair⟩
        · rw [hsing, ClientChain.singleton_nodes, List.reverse_singleton, ← hyi]
          exact chainProRev_singleton_nonzero_eq hn hd0 hW c δ Δ hΔ (rSign, u, S) hs hu hi0
        · rw [hpair, ClientChain.pair_nodes, List.reverse_cons, List.reverse_singleton,
            List.singleton_append, ← hyi]
          exact chainProRev_pair_zero_eq (by omega) _ W c _ _ hd0 Δ (rSign, u, S) hu.1 i
    simp_rw [hterm]
    change (n : ℝ)⁻¹ • ∑ i : Fin n,
        (if i.val = 0 then (0 : EuclideanSpace ℝ (Fin d)) else _) = _
    rw [sum_ite_val_zero_eq (by omega), smul_smul,
      show (n : ℝ)⁻¹ * ((n : ℝ) - 1) = ((n : ℝ) - 1) / (n : ℝ) by ring]
  have hvec_ae : (chainSMPProtocolProShared n d d r s (le_refl d) hsr c Δs Δc W L).estimate
        (refutationX n d) (refutationY hd0 Δ) =ᵐ[clientRandMeasure d s]
      fun ω ↦ (((n : ℝ) - 1) / (n : ℝ)) • subsampleRotatedVec W ω.1 c ω.2.2 0 (Δ • e0) := by
    rw [clientRandMeasure_def]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_sign_rademacherSignMeasure d),
      Measure.quasiMeasurePreserving_snd.ae
        (Measure.quasiMeasurePreserving_fst.ae ae_unitIntervalMeasure_mem),
      Measure.quasiMeasurePreserving_snd.ae
        (Measure.quasiMeasurePreserving_snd.ae ae_card_uniformSubsetMeasure)]
      with ω hs hu hS
    exact hest_vec_ae ω.1 hs ω.2.1 hu ω.2.2 hS
  have hm_est : AEStronglyMeasurable
      ((chainSMPProtocolProShared n d d r s (le_refl d) hsr c Δs Δc W L).estimate
        (refutationX n d) (refutationY hd0 Δ)) (clientRandMeasure d s) :=
    ((measurable_subsampleRotatedVec_zero W c (Δ • e0)).const_smul
      (((n : ℝ) - 1) / (n : ℝ))).aestronglyMeasurable.congr hvec_ae.symm
  let g : ClientRand d → ℝ := fun ω ↦
    (((n : ℝ) - 1) / (n : ℝ)) ^ 2 * ‖subsampleRotatedVec W ω.1 c ω.2.2 0 (Δ • e0) - 0‖ ^ 2
  have hae_g : (fun ω ↦
      ‖(chainSMPProtocolProShared n d d r s (le_refl d) hsr c Δs Δc W L).estimate
          (refutationX n d) (refutationY hd0 Δ) ω -
        empiricalMean (refutationX n d)‖ ^ 2) =ᵐ[clientRandMeasure d s] g := by
    have hn_nn : 0 ≤ ((n : ℝ) - 1) / (n : ℝ) := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      exact div_nonneg (by linarith) (by linarith)
    filter_upwards [hvec_ae] with ω hω
    rw [hω, show empiricalMean (refutationX n d) =
      0 from by rw [refutationX_def, empiricalMean_zero],
      sub_zero, norm_smul, Real.norm_of_nonneg hn_nn, mul_pow]
    simp [g]
  have hg_int_cr : Integrable g (clientRandMeasure d s) :=
    (integrable_subsampleRotatedVec_norm_sq hsd hW c (Δ • e0)).const_mul _
  have hint_sq : Integrable (fun ω ↦
      ‖(chainSMPProtocolProShared n d d r s (le_refl d) hsr c Δs Δc W L).estimate
          (refutationX n d) (refutationY hd0 Δ) ω -
        empiricalMean (refutationX n d)‖ ^ 2) (clientRandMeasure d s) :=
    hg_int_cr.congr hae_g.symm
  have hg_int : Integrable g ((rademacherSignMeasure d).prod
      (unitIntervalMeasure.prod (uniformSubsetMeasure d s))) := by
    rwa [← clientRandMeasure_def d s]
  rw [protocolMSE_eq_ofReal hm_est hint_sq]
  congr 1
  rw [integral_congr_ae hae_g, clientRandMeasure_def, integral_prod _ hg_int]
  have hae_r : ∀ᵐ rSign ∂rademacherSignMeasure d,
      (∫ p : ℝ × Finset (Fin d), g (rSign, p)
        ∂unitIntervalMeasure.prod (uniformSubsetMeasure d s)) =
        (((n : ℝ) - 1) / (n : ℝ)) ^ 2 * V := by
    filter_upwards [ae_sign_rademacherSignMeasure d] with rSign hs
    change ∫ p : ℝ × Finset (Fin d), (((n : ℝ) - 1) / (n : ℝ)) ^ 2 *
      ‖subsampleRotatedVec W rSign c p.2 0 (Δ • e0) - 0‖ ^ 2
      ∂unitIntervalMeasure.prod (uniformSubsetMeasure d s) = _
    rw [integral_fun_snd (fun S ↦ (((n : ℝ) - 1) / (n : ℝ)) ^ 2 *
        ‖subsampleRotatedVec W rSign c S 0 (Δ • e0) - 0‖ ^ 2),
      probReal_univ, one_smul, integral_const_mul, hinner rSign hs]
  rw [integral_congr_ae hae_r, integral_const, probReal_univ, one_smul]

/-- **Exact closed-form MSE of rescaled ($c = \mu^{-1}$) shared-randomness $Q_{\mathrm{Pro}}$
under Algorithm 2**. -/
theorem chainSMPProtocolProShared_algoTwo_mse_rescaled {n d s r : ℕ}
    (hn : 2 ≤ n) (hs_pos : 1 ≤ s) (hsd : s ≤ d) (hsr : s * wynerZivBits n ≤ r)
    {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.IsHadamard) {δ Δ : ℝ} (hΔ : 0 < Δ) :
    let hd0 : 0 < d := lt_of_lt_of_le hs_pos hsd
    let μ : ℝ := (s : ℝ) / (d : ℝ)
    let x := refutationX n d
    let y := refutationY hd0 Δ
    let Δs := refutationSideBounds n δ Δ
    let Δc := refutationPairBounds n δ
    protocolMSE (clientRandMeasure d s)
        (chainSMPProtocolProShared n d d r s (le_refl d) hsr μ⁻¹ Δs Δc W
          (algoTwoChains n Δs Δc)) x y =
      ENNReal.ofReal ((((n : ℝ) - 1) / (n : ℝ)) ^ 2 * ((1 - μ) / μ) * Δ ^ 2) := by
  intro hd0 μ x y Δs Δc
  rcases algoTwoChains_refutation_cases hn δ Δ with ⟨hL0, hLi⟩
  have hinner : ∀ rSign : Fin d → ℝ, (∀ k, rSign k = 1 ∨ rSign k = -1) →
      ∫ S, ‖subsampleRotatedVec W rSign μ⁻¹ S 0
          (Δ • EuclideanSpace.single ⟨0, hd0⟩ 1) - 0‖ ^ 2
        ∂uniformSubsetMeasure d s = ((1 - μ) / μ) * Δ ^ 2 := fun rSign hs ↦ by
    have h := integral_subsampleRotatedVec_mse_exact hs_pos hsd hW hs 0
      (Δ • EuclideanSpace.single ⟨0, hd0⟩ 1) 0
    dsimp only at h
    rw [h, hadamardInvRotate_zero_vec, sub_self, norm_zero, zero_sub, norm_neg,
      norm_smul, Real.norm_of_nonneg hΔ.le, PiLp.norm_single, norm_one, mul_one, inner_zero_left]
    ring
  rw [chainSMPProtocolProShared_starOrAlgo_mse hn hs_pos hsd hsr hW hΔ
    (isPrefixClosedChains_algoTwoChains n Δs Δc) hL0 hLi hinner, mul_assoc]

/-- **Exact closed-form MSE of unscaled ($c = 1$) shared-randomness $Q_{\mathrm{Pro}}$
under Algorithm 2**. -/
theorem chainSMPProtocolProShared_algoTwo_mse_unscaled {n d s r : ℕ}
    (hn : 2 ≤ n) (hs_pos : 1 ≤ s) (hsd : s ≤ d) (hsr : s * wynerZivBits n ≤ r)
    {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.IsHadamard) {δ Δ : ℝ} (hΔ : 0 < Δ) :
    let hd0 : 0 < d := lt_of_lt_of_le hs_pos hsd
    let μ : ℝ := (s : ℝ) / (d : ℝ)
    let x := refutationX n d
    let y := refutationY hd0 Δ
    let Δs := refutationSideBounds n δ Δ
    let Δc := refutationPairBounds n δ
    protocolMSE (clientRandMeasure d s)
        (chainSMPProtocolProShared n d d r s (le_refl d) hsr 1 Δs Δc W
          (algoTwoChains n Δs Δc)) x y =
      ENNReal.ofReal ((((n : ℝ) - 1) / (n : ℝ)) ^ 2 * (1 - μ) * Δ ^ 2) := by
  intro hd0 μ x y Δs Δc
  rcases algoTwoChains_refutation_cases hn δ Δ with ⟨hL0, hLi⟩
  have hinner : ∀ rSign : Fin d → ℝ, (∀ k, rSign k = 1 ∨ rSign k = -1) →
      ∫ S, ‖subsampleRotatedVec W rSign 1 S 0
          (Δ • EuclideanSpace.single ⟨0, hd0⟩ 1) - 0‖ ^ 2
        ∂uniformSubsetMeasure d s = (1 - μ) * Δ ^ 2 := fun rSign hs ↦ by
    rw [integral_subsampleRotatedVec_unscaled_zero hsd hW hs,
      norm_smul, Real.norm_of_nonneg hΔ.le, PiLp.norm_single, norm_one]
    dsimp [μ]; ring
  rw [chainSMPProtocolProShared_starOrAlgo_mse hn hs_pos hsd hsr hW hΔ
    (isPrefixClosedChains_algoTwoChains n Δs Δc) hL0 hLi hinner, mul_assoc]

end Papers.arxiv_2102_02525
