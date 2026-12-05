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

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Banach
public import Papers.arxiv_2102_12170.NonSeparableDriftVectors

import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Uncountable Weighted Backward Shift Component for the Non-Separable Counterexample

This module constructs the weighted backward shift $B$ on the non-separable Hilbert space
$Z_1 = \ell^2(\mathbb{C} \times \mathbb{N}, \mathbb{C})$ with weights bounded in $[1/2, 2]$,
empty adjoint point spectrum, block-bad suppression (`not_near_single_of_nsBad`), and
simultaneous small preimages along `nsExp k` outside finite supports (`main.tex` L671–710; see
`NonSeparableCounterexample.lean`).
-/

public section

open Filter Set Topology
open scoped ENNReal Topology

namespace Papers.arxiv_2102_12170

section DistanceWeightsAndShift

/-- Complex Hilbert space $\ell^2(\mathbb{C} \times \mathbb{N}, \mathbb{C})$ supporting uncountably
many mutually orthogonal backward shift blocks. -/
noncomputable abbrev Z1Space : Type := lp (fun _ : ℂ × ℕ ↦ ℂ) 2

/-- Time index `n` is $\gamma$-bad when `nsM0 n` falls in some block `[nsN k, nsB k)` whose
center `denseRatComplexSeq k` lies within $2^{-\mathrm{nsN}(k)}$ of $\gamma$. -/
def nsBad (γ : ℂ) (n : ℕ) : Prop :=
  ∃ k ∈ Finset.range (n + 1), nsN k ≤ nsM0 n ∧ nsM0 n < nsB k ∧
    ‖γ - denseRatComplexSeq k‖ ≤ (1 / 2 : ℝ) ^ nsN k

lemma nsBad_def (γ : ℂ) (n : ℕ) :
    nsBad γ n ↔ ∃ k ∈ Finset.range (n + 1), nsN k ≤ nsM0 n ∧ nsM0 n < nsB k ∧
      ‖γ - denseRatComplexSeq k‖ ≤ (1 / 2 : ℝ) ^ nsN k := by
  dsimp [nsBad]
  rfl

private lemma nsM0_zero : nsM0 0 = 0 := by
  by_contra h0
  have hlt := cantorDenom_pred_lt_of_nsM0_pos (Nat.pos_of_ne_zero h0)
  omega

private lemma exists_nsDist_witness (γ : ℂ) (n : ℕ) :
    ∃ d : ℕ, (n - d = 0 ∨ nsBad γ (n - d)) ∨ nsBad γ (n + d) :=
  ⟨n, Or.inl (Or.inl (Nat.sub_self n))⟩

/-- Distance `nsDist γ n` from `n` to $\{0\} \cup \{m : \mathrm{nsBad}\ \gamma\ m\}$. -/
noncomputable def nsDist (γ : ℂ) (n : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_nsDist_witness γ n)

private lemma nsDist_spec (γ : ℂ) (n : ℕ) :
    (n - nsDist γ n = 0 ∨ nsBad γ (n - nsDist γ n)) ∨ nsBad γ (n + nsDist γ n) := by
  classical
  exact Nat.find_spec (exists_nsDist_witness γ n)

private lemma nsDist_min' {γ : ℂ} {n d : ℕ}
    (hd : (n - d = 0 ∨ nsBad γ (n - d)) ∨ nsBad γ (n + d)) : nsDist γ n ≤ d := by
  classical
  exact Nat.find_min' (exists_nsDist_witness γ n) hd

lemma nsDist_zero (γ : ℂ) : nsDist γ 0 = 0 := by
  exact Nat.eq_zero_of_le_zero (nsDist_min' (Or.inl (Or.inl rfl)))

lemma nsDist_eq_zero_of_nsBad {γ : ℂ} {n : ℕ} (h : nsBad γ n) : nsDist γ n = 0 := by
  exact Nat.eq_zero_of_le_zero (nsDist_min' (Or.inr (by simpa using h)))

lemma nsDist_le_self (γ : ℂ) (n : ℕ) : nsDist γ n ≤ n :=
  nsDist_min' (Or.inl (Or.inl (Nat.sub_self n)))

lemma nsDist_step_le (γ : ℂ) (n : ℕ) :
    nsDist γ (n + 1) ≤ nsDist γ n + 1 ∧ nsDist γ n ≤ nsDist γ (n + 1) + 1 := by
  constructor
  · rcases nsDist_spec γ n with (h0 | hbad_sub) | hbad_add
    · exact nsDist_min' (Or.inl (Or.inl (by omega)))
    · have heq : (n + 1) - (nsDist γ n + 1) = n - nsDist γ n := by omega
      exact nsDist_min' (Or.inl (Or.inr (heq ▸ hbad_sub)))
    · rcases eq_or_ne (nsDist γ n) 0 with hd0 | hdne
      · have heq : (n + 1) - (nsDist γ n + 1) = n + nsDist γ n := by omega
        exact nsDist_min' (Or.inl (Or.inr (heq ▸ hbad_add)))
      · have heq : (n + 1) + (nsDist γ n - 1) = n + nsDist γ n := by omega
        exact (nsDist_min' (Or.inr (heq ▸ hbad_add))).trans (by omega)
  · rcases nsDist_spec γ (n + 1) with (h0 | hbad_sub) | hbad_add
    · exact nsDist_min' (Or.inl (Or.inl (by omega)))
    · rcases eq_or_ne (nsDist γ (n + 1)) 0 with hd0 | hdne
      · have heq : n + (nsDist γ (n + 1) + 1) = (n + 1) - nsDist γ (n + 1) := by omega
        exact nsDist_min' (Or.inr (heq ▸ hbad_sub))
      · have heq : n - (nsDist γ (n + 1) - 1) = (n + 1) - nsDist γ (n + 1) := by omega
        exact (nsDist_min' (Or.inl (Or.inr (heq ▸ hbad_sub)))).trans (by omega)
    · have heq : n + (nsDist γ (n + 1) + 1) = (n + 1) + nsDist γ (n + 1) := by omega
      exact nsDist_min' (Or.inr (heq ▸ hbad_add))

/-- Exponential weight profile $\beta_\gamma(n) = 2^{\mathrm{nsDist}\ \gamma\ n}$. -/
noncomputable def nsBeta (γ : ℂ) (n : ℕ) : ℝ := (2 : ℝ) ^ nsDist γ n

lemma nsBeta_pos (γ : ℂ) (n : ℕ) : 0 < nsBeta γ n := by
  dsimp [nsBeta]; positivity

lemma nsBeta_zero (γ : ℂ) : nsBeta γ 0 = 1 := by
  dsimp [nsBeta]; rw [nsDist_zero, pow_zero]

lemma nsBeta_eq_one_of_nsBad {γ : ℂ} {n : ℕ} (h : nsBad γ n) : nsBeta γ n = 1 := by
  dsimp [nsBeta]; rw [nsDist_eq_zero_of_nsBad h, pow_zero]

lemma nsBeta_le_two_pow (γ : ℂ) (n : ℕ) : nsBeta γ n ≤ (2 : ℝ) ^ n := by
  dsimp [nsBeta]
  exact pow_le_pow_right₀ (by norm_num) (nsDist_le_self γ n)

/-- Single-step shift weight $w_\gamma(n) = \beta_\gamma(n + 1) / \beta_\gamma(n) \in [1/2, 2]$. -/
noncomputable def nsWeight (γ : ℂ) (n : ℕ) : ℝ := nsBeta γ (n + 1) / nsBeta γ n

lemma nsWeight_bounds (γ : ℂ) (n : ℕ) : (1 / 2 : ℝ) ≤ nsWeight γ n ∧ nsWeight γ n ≤ 2 := by
  have hstep := nsDist_step_le γ n
  have hpos0 := nsBeta_pos γ n
  have hpos1 := nsBeta_pos γ (n + 1)
  dsimp [nsWeight, nsBeta]
  constructor
  · rw [div_le_div_iff₀ (by norm_num) (by positivity), one_mul]
    calc (2 : ℝ) ^ nsDist γ n ≤ (2 : ℝ) ^ (nsDist γ (n + 1) + 1) :=
          pow_le_pow_right₀ (by norm_num) hstep.2
      _ = (2 : ℝ) ^ nsDist γ (n + 1) * 2 := by rw [pow_succ]
  · rw [div_le_iff₀ (by positivity)]
    calc (2 : ℝ) ^ nsDist γ (n + 1) ≤ (2 : ℝ) ^ (nsDist γ n + 1) :=
          pow_le_pow_right₀ (by norm_num) hstep.1
      _ = 2 * (2 : ℝ) ^ nsDist γ n := by rw [pow_succ']

/-- Weighted backward shift $B$ on $Z_1 = \ell^2(\mathbb{C} \times \mathbb{N}, \mathbb{C})$. -/
noncomputable def nonSepShiftOp : Z1Space →L[ℂ] Z1Space :=
  have hp_pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hp_eq : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hinj : Function.Injective (fun p : ℂ × ℕ ↦ (p.1, p.2 + 1)) := fun p q h ↦ by
    rcases p with ⟨α, m⟩; rcases q with ⟨α', m'⟩
    simp only [Prod.mk.injEq, Nat.add_right_cancel_iff] at h
    exact Prod.ext h.1 h.2
  have hmem : ∀ w : Z1Space,
      Memℓp (fun p : ℂ × ℕ ↦ (nsWeight p.1 p.2 : ℂ) * w (p.1, p.2 + 1)) 2 := fun w ↦ by
    rw [memℓp_gen_iff hp_pos, hp_eq]
    have hs_shift : Summable fun p : ℂ × ℕ ↦ ‖w (p.1, p.2 + 1)‖ ^ (2 : ℝ) :=
      ((by simpa [hp_eq] using w.2.summable hp_pos :
        Summable fun p : ℂ × ℕ ↦ ‖w p‖ ^ (2 : ℝ))).comp_injective hinj
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun p ↦ ?_) (hs_shift.mul_left 4)
    have hw_le : ‖(nsWeight p.1 p.2 : ℂ)‖ ≤ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [(nsWeight_bounds p.1 p.2).1])]
      exact (nsWeight_bounds p.1 p.2).2
    rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), Real.rpow_two, Real.rpow_two]
    exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (norm_nonneg _) hw_le 2).trans_eq (by norm_num)) (sq_nonneg _)
  LinearMap.mkContinuous
    { toFun := fun w ↦ ⟨fun p ↦ (nsWeight p.1 p.2 : ℂ) * w (p.1, p.2 + 1), hmem w⟩
      map_add' := fun u v ↦ by ext p; exact mul_add _ _ _
      map_smul' := fun c u ↦ by ext p; exact mul_left_comm _ c _ }
    2 fun w ↦ by
      let y : Z1Space := ⟨fun p ↦ (nsWeight p.1 p.2 : ℂ) * w (p.1, p.2 + 1), hmem w⟩
      have hs_w : Summable fun p : ℂ × ℕ ↦ ‖w p‖ ^ (2 : ℝ) := by
        simpa [hp_eq] using w.2.summable hp_pos
      have hs_shift : Summable fun p : ℂ × ℕ ↦ ‖w (p.1, p.2 + 1)‖ ^ (2 : ℝ) :=
        hs_w.comp_injective hinj
      have hnorm_sq : ‖y‖ ^ (2 : ℝ) ≤ (2 * ‖w‖) ^ (2 : ℝ) := by
        have hy1 := lp.norm_rpow_eq_tsum hp_pos y
        have hw1 := lp.norm_rpow_eq_tsum hp_pos w
        rw [hp_eq] at hy1 hw1
        rw [hy1, Real.mul_rpow (by norm_num) (norm_nonneg _), hw1, ← tsum_mul_left]
        have hts1 : (∑' p : ℂ × ℕ, ‖y p‖ ^ (2 : ℝ)) ≤
            ∑' p : ℂ × ℕ, (2 : ℝ) ^ (2 : ℝ) * ‖w (p.1, p.2 + 1)‖ ^ (2 : ℝ) := by
          refine (by simpa [hp_eq] using y.2.summable hp_pos :
            Summable fun p : ℂ × ℕ ↦ ‖y p‖ ^ (2 : ℝ)).tsum_le_tsum (fun p ↦ ?_)
            (hs_shift.mul_left _)
          change ‖(nsWeight p.1 p.2 : ℂ) * w (p.1, p.2 + 1)‖ ^ (2 : ℝ) ≤
            (2 : ℝ) ^ (2 : ℝ) * ‖w (p.1, p.2 + 1)‖ ^ (2 : ℝ)
          have hw_le : ‖(nsWeight p.1 p.2 : ℂ)‖ ≤ 2 := by
            rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [(nsWeight_bounds p.1 p.2).1])]
            exact (nsWeight_bounds p.1 p.2).2
          rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), Real.rpow_two,
            Real.rpow_two, Real.rpow_two]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hw_le 2) (sq_nonneg _)
        have hts2 : (∑' p : ℂ × ℕ, (2 : ℝ) ^ (2 : ℝ) * ‖w (p.1, p.2 + 1)‖ ^ (2 : ℝ)) ≤
            ∑' p : ℂ × ℕ, (2 : ℝ) ^ (2 : ℝ) * ‖w p‖ ^ (2 : ℝ) := by
          rw [tsum_mul_left, tsum_mul_left]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact tsum_comp_le_tsum_of_inj hs_w (fun _ ↦ by positivity) hinj
        exact hts1.trans hts2
      exact (Real.rpow_le_rpow_iff (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))
        hp_pos).mp hnorm_sq

lemma nonSepShiftOp_apply (w : Z1Space) (p : ℂ × ℕ) :
    nonSepShiftOp w p = (nsWeight p.1 p.2 : ℂ) * w (p.1, p.2 + 1) := by
  dsimp [nonSepShiftOp]

lemma nonSepShiftOp_pow_apply (n : ℕ) (w : Z1Space) (γ : ℂ) (m : ℕ) :
    (nonSepShiftOp ^ n) w (γ, m) =
      ((nsBeta γ (m + n) / nsBeta γ m : ℝ) : ℂ) * w (γ, m + n) := by
  induction n generalizing m with
  | zero =>
    have hpos := nsBeta_pos γ m
    simp [div_self hpos.ne']
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, nonSepShiftOp_apply, ih]
    have hpos1 := nsBeta_pos γ (m + 1)
    have hmul : (nsWeight γ m : ℂ) * ((nsBeta γ (m + 1 + n) / nsBeta γ (m + 1) : ℝ) : ℂ) =
        ((nsBeta γ (m + (n + 1)) / nsBeta γ m : ℝ) : ℂ) := by
      dsimp [nsWeight]
      push_cast
      rw [show m + 1 + n = m + (n + 1) by omega]
      field_simp [hpos1.ne']
    rw [← mul_assoc, hmul, show m + 1 + n = m + (n + 1) by omega]

private lemma nonSepShiftOp_single_zero (γ : ℂ) :
    nonSepShiftOp (lp.single (2 : ℝ≥0∞) (γ, (0 : ℕ)) (1 : ℂ)) = 0 := by
  ext ⟨α, m⟩
  rw [nonSepShiftOp_apply, lp.coeFn_zero, Pi.zero_apply,
    lp.single_apply_ne (hij := by simp)]
  simp

private lemma nonSepShiftOp_single_succ (γ : ℂ) (m : ℕ) :
    nonSepShiftOp (lp.single (2 : ℝ≥0∞) (γ, m + 1) (1 : ℂ)) =
      (nsWeight γ m : ℂ) • lp.single (2 : ℝ≥0∞) (γ, m) (1 : ℂ) := by
  ext ⟨α, r⟩
  rw [nonSepShiftOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases h : (α, r) = (γ, m)
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    rw [lp.single_apply_self, lp.single_apply_self]
  · have h' : (α, r + 1) ≠ (γ, m + 1) := by
      intro heq; apply h
      rcases Prod.mk.inj heq with ⟨rfl, hm⟩
      exact Prod.ext rfl (Nat.add_right_cancel hm)
    rw [lp.single_apply_ne (hij := h'), lp.single_apply_ne (hij := h), mul_zero, mul_zero]

/-- `nonSepShiftOp` has empty Banach-adjoint point spectrum (`σ_p(B^*) = ∅`). -/
theorem nonSepShiftOp_adjointPointSpectrum_empty :
    adjointPointSpectrum nonSepShiftOp = ∅ := by
  ext μ
  simp only [mem_adjointPointSpectrum_iff, Set.mem_empty_iff_false, iff_false, not_exists,
    not_and]
  intro φ hφ heig
  have hsingle0 : ∀ (γ : ℂ) (m : ℕ), φ (lp.single (2 : ℝ≥0∞) (γ, m) (1 : ℂ)) = 0 := by
    intro γ m
    by_cases hμ : μ = 0
    · have h0 := DFunLike.congr_fun heig (lp.single (2 : ℝ≥0∞) (γ, m + 1) (1 : ℂ))
      simp only [ContinuousLinearMap.comp_apply, nonSepShiftOp_single_succ, map_smul, smul_apply,
        smul_eq_mul, hμ, zero_mul] at h0
      have hw : (nsWeight γ m : ℂ) ≠ 0 := by
        exact_mod_cast (by linarith [(nsWeight_bounds γ m).1] : nsWeight γ m ≠ 0)
      exact (mul_eq_zero.mp h0).resolve_left hw
    · induction m with
      | zero =>
        have h0 := DFunLike.congr_fun heig (lp.single (2 : ℝ≥0∞) (γ, (0 : ℕ)) (1 : ℂ))
        simp only [ContinuousLinearMap.comp_apply, nonSepShiftOp_single_zero, map_zero,
          smul_apply, smul_eq_mul] at h0
        exact (mul_eq_zero.mp h0.symm).resolve_left hμ
      | succ m ih =>
        have h0 := DFunLike.congr_fun heig (lp.single (2 : ℝ≥0∞) (γ, m + 1) (1 : ℂ))
        simp only [ContinuousLinearMap.comp_apply, nonSepShiftOp_single_succ, map_smul, smul_apply,
          smul_eq_mul, ih, mul_zero] at h0
        exact (mul_eq_zero.mp h0.symm).resolve_left hμ
  apply hφ
  ext w
  rw [zero_apply]
  have hp_ne : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hw := (φ.hasSum (lp.hasSum_single hp_ne w))
  have hzero : (fun p : ℂ × ℕ ↦ φ (lp.single (2 : ℝ≥0∞) p (w p))) = 0 := by
    ext p
    have hsm : lp.single (E := fun _ : ℂ × ℕ ↦ ℂ) 2 p (w p) =
        w p • lp.single (E := fun _ : ℂ × ℕ ↦ ℂ) 2 p 1 := by
      ext q; simp [lp.single_apply, Pi.single_apply]
    rw [hsm, map_smul, smul_eq_mul, hsingle0 p.1 p.2, mul_zero, Pi.zero_apply]
  rw [hzero] at hw
  exact hw.unique hasSum_zero

/-- Block-bad separation: if `1 ≤ n` and `nsBad γ n`, then any vector within `1 / 4` of
$e_{(\gamma, 0)}$ is mapped at distance at least `3 / 4` from $e_{(\gamma, 0)}$ by $B^n$. -/
theorem not_near_single_of_nsBad {γ : ℂ} {n : ℕ} (hn : 1 ≤ n) (hbad : nsBad γ n)
    {w : Z1Space} (hw : ‖w - lp.single (E := fun _ : ℂ × ℕ ↦ ℂ) 2 (γ, 0) 1‖ < 1 / 4) :
    (3 / 4 : ℝ) ≤ ‖(nonSepShiftOp ^ n) w - lp.single (E := fun _ : ℂ × ℕ ↦ ℂ) 2 (γ, 0) 1‖ := by
  have hne_coord : (γ, n) ≠ (γ, (0 : ℕ)) := by
    intro h; exact absurd (congrArg Prod.snd h) (by omega)
  have hwn_lt : ‖w (γ, n)‖ < 1 / 4 := by
    have hcoord : ‖w (γ, n)‖ =
        ‖(w - lp.single (E := fun _ : ℂ × ℕ ↦ ℂ) 2 (γ, 0) 1) (γ, n)‖ := by
      rw [lp.coeFn_sub, Pi.sub_apply, lp.single_apply_ne (hij := hne_coord), sub_zero]
    rw [hcoord]
    exact (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) _ _).trans_lt hw
  have hshift0 : (nonSepShiftOp ^ n) w (γ, 0) = w (γ, n) := by
    rw [nonSepShiftOp_pow_apply, zero_add, nsBeta_eq_one_of_nsBad hbad, nsBeta_zero, div_one]
    simp
  have hge_coord : (3 / 4 : ℝ) ≤
      ‖((nonSepShiftOp ^ n) w - lp.single (E := fun _ : ℂ × ℕ ↦ ℂ) 2 (γ, 0) 1) (γ, 0)‖ := by
    rw [lp.coeFn_sub, Pi.sub_apply, hshift0, lp.single_apply_self]
    have htri : (1 : ℝ) - ‖w (γ, n)‖ ≤ ‖w (γ, n) - 1‖ := by
      have h1 := norm_sub_norm_le (1 : ℂ) (w (γ, n))
      rw [norm_one, norm_sub_rev] at h1
      exact h1
    linarith
  exact hge_coord.trans (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) _ _)

private lemma nsM0_eq_succ_or_self_of_half_le {k n : ℕ}
    (hlo : nsExp k / 2 ≤ n) (hhi : n ≤ 2 * nsExp k) :
    nsM0 n = nsS k ∨ nsM0 n = nsS k + 1 := by
  by_cases hge : nsExp k ≤ n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hge
    have hm : m ≤ nsExp k := by omega
    exact Or.inr (nsM0_nsExp_add hm)
  · have hlt : n < nsExp k := Nat.lt_of_not_ge hge
    have hs_ge10 : 10 ≤ nsS k := (nsN_ge_ten k).trans (nsN_lt_nsS k).le
    have hlo_lt : cantorDenom (nsS k - 1) < 12 * n := by
      have hsucc := cantorDenom_succ (nsS k - 1)
      rw [Nat.sub_add_cancel (by omega)] at hsucc
      have h2pow : 2 ≤ 2 ^ (nsS k - 1 + 13) := by
        have : 2 ^ 1 ≤ 2 ^ (nsS k - 1 + 13) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have heven : 2 * (nsExp k / 2) = nsExp k := by
        rw [nsExp_eq, hsucc, show nsS k - 1 + 13 = 1 + (nsS k - 1 + 12) by omega,
          pow_add, pow_one, mul_assoc]
        omega
      have hden_pos : 0 < cantorDenom (nsS k - 1) := cantorDenom_pos _
      have hdiv : cantorDenom (nsS k - 1) ≤ nsExp k / 2 := by
        have hmul : 2 * cantorDenom (nsS k - 1) ≤ nsExp k := by
          rw [nsExp_eq, hsucc]
          exact Nat.mul_le_mul_right _ h2pow
        omega
      omega
    have hhi_le : 12 * n ≤ cantorDenom (nsS k + 1) := by
      rw [cantorDenom_succ]
      have h2pow : 12 ≤ 2 ^ (nsS k + 13) := by
        have : 2 ^ 4 ≤ 2 ^ (nsS k + 13) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      rw [← nsExp_eq]
      nlinarith
    have hge_s : nsS k ≤ nsM0 n := by
      by_contra hlt_s
      have hle_pred : nsM0 n ≤ nsS k - 1 := by omega
      have h12 := twelve_mul_le_cantorDenom_nsM0 n
      have hd := Nat.le_of_dvd (cantorDenom_pos (nsS k - 1)) (cantorDenom_dvd hle_pred)
      omega
    have hle_succ : nsM0 n ≤ nsS k + 1 := by
      by_contra hlt_s
      have hle_pred : nsS k + 1 ≤ nsM0 n - 1 := by omega
      have hpos_m : 0 < nsM0 n := by omega
      have hd := Nat.le_of_dvd (cantorDenom_pos _) (cantorDenom_dvd hle_pred)
      have hlt_p := cantorDenom_pred_lt_of_nsM0_pos hpos_m
      omega
    omega

private lemma nsDist_nsExp_add_ge {α : ℂ} {r₀ K m : ℕ}
    (hsep : (1 / 2 : ℝ) ^ nsN (Nat.pair r₀ K) < ‖α - denseRatComplexSeq (Nat.pair r₀ 0)‖)
    (hqk : denseRatComplexSeq (Nat.pair r₀ K) = denseRatComplexSeq (Nat.pair r₀ 0))
    (hm : m ≤ nsExp (Nat.pair r₀ K) / 2) :
    nsExp (Nat.pair r₀ K) / 2 ≤ nsDist α (nsExp (Nat.pair r₀ K) + m) := by
  let k := Nat.pair r₀ K
  change nsExp k / 2 ≤ nsDist α (nsExp k + m)
  have hnot_bad_range : ∀ n' : ℕ, nsExp k / 2 ≤ n' → n' ≤ 2 * nsExp k → ¬ nsBad α n' := by
    intro n' hn_lo hn_hi hbad
    obtain ⟨j, _, hjN, hjB, hjdist⟩ := hbad
    have hm0 := nsM0_eq_succ_or_self_of_half_le hn_lo hn_hi
    have hN_lt_S := nsN_lt_nsS k
    have hS_lt_B := nsS_add_one_lt_nsB k
    have hjk : j = k := by
      rcases hm0 with hm0_eq | hm0_eq <;> rw [hm0_eq] at hjN hjB
      · exact ns_block_disjoint ⟨hjN, hjB⟩ ⟨hN_lt_S.le, by omega⟩
      · exact ns_block_disjoint ⟨hjN, hjB⟩ ⟨by omega, hS_lt_B⟩
    subst hjk
    rw [show denseRatComplexSeq k = denseRatComplexSeq (Nat.pair r₀ 0) from hqk] at hjdist
    have hsep' : (1 / 2 : ℝ) ^ nsN k < ‖α - denseRatComplexSeq (Nat.pair r₀ 0)‖ := hsep
    linarith
  have he_ge4096 : 4096 ≤ nsExp k := by
    rw [nsExp_eq]
    have := cantorDenom_ge_two_pow_twelve (nsS k)
    omega
  have hm' : m ≤ nsExp k / 2 := hm
  by_contra hlt
  have hd_lt : nsDist α (nsExp k + m) < nsExp k / 2 := Nat.lt_of_not_ge hlt
  rcases nsDist_spec α (nsExp k + m) with (h0 | hbad_sub) | hbad_add
  · omega
  · exact hnot_bad_range ((nsExp k + m) - nsDist α (nsExp k + m)) (by omega) (by omega) hbad_sub
  · exact hnot_bad_range ((nsExp k + m) + nsDist α (nsExp k + m)) (by omega) (by omega) hbad_add

private lemma norm_lp_single_one (p : ℂ × ℕ) :
    ‖lp.single (E := fun _ : ℂ × ℕ ↦ ℂ) 2 p 1‖ = 1 := by
  have hp_pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hp_eq : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hsq : ‖lp.single (E := fun _ : ℂ × ℕ ↦ ℂ) 2 p 1‖ ^ 2 = (1 : ℝ) ^ 2 := by
    have h := lp.norm_rpow_eq_tsum hp_pos (lp.single (E := fun _ : ℂ × ℕ ↦ ℂ) 2 p 1)
    rw [hp_eq, Real.rpow_two] at h
    rw [h, tsum_eq_single p]
    · simp
    · intro q hqp; simp [Pi.single_eq_of_ne hqp]
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq

private lemma nonSepShiftOp_pow_single_eq_zero {n : ℕ} {α : ℂ} {m : ℕ} (hm : m < n) :
    (nonSepShiftOp ^ n) (lp.single (E := fun _ : ℂ × ℕ ↦ ℂ) 2 (α, m) 1) = 0 := by
  ext ⟨α', r⟩
  rw [nonSepShiftOp_pow_apply, lp.coeFn_zero, Pi.zero_apply,
    lp.single_apply_ne (hij := by intro h; exact absurd (congrArg Prod.snd h) (by omega)),
    mul_zero]

private lemma nonSepShiftOp_pow_single_add {n : ℕ} {α : ℂ} {m : ℕ} :
    (nonSepShiftOp ^ n) (lp.single (E := fun _ : ℂ × ℕ ↦ ℂ) 2 (α, m + n) 1) =
      ((nsBeta α (m + n) / nsBeta α m : ℝ) : ℂ) •
        lp.single (E := fun _ : ℂ × ℕ ↦ ℂ) 2 (α, m) 1 := by
  ext ⟨α', r⟩
  rw [nonSepShiftOp_pow_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases h : (α', r) = (α, m)
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    rw [lp.single_apply_self, lp.single_apply_self]
  · have h' : (α', r + n) ≠ (α, m + n) := by
      intro heq; apply h
      rcases Prod.mk.inj heq with ⟨rfl, hm⟩
      exact Prod.ext rfl (Nat.add_right_cancel hm)
    rw [lp.single_apply_ne (hij := h'), lp.single_apply_ne (hij := h), mul_zero, mul_zero]

/-- Simultaneous preimage construction along `nsExp (Nat.pair r₀ K)`: for any finite-support
element `w₁` whose first coordinates avoid `denseRatComplexSeq (Nat.pair r₀ 0)`, large `K` yields
arbitrarily small `u : Z1Space` with `(nonSepShiftOp ^ nsExp (Nat.pair r₀ K)) (w₁ + u) = w₁`. -/
lemma exists_k_nsExp_preimage_shift (S : Finset (ℂ × ℕ)) (r₀ : ℕ)
    (hqF : ∀ p ∈ S, p.1 ≠ denseRatComplexSeq (Nat.pair r₀ 0))
    (hqk : ∀ K : ℕ, denseRatComplexSeq (Nat.pair r₀ K) = denseRatComplexSeq (Nat.pair r₀ 0))
    (w₁ : Z1Space)
    (hw₁ : w₁ = ∑ p ∈ S, w₁ p • lp.single (E := fun _ : ℂ × ℕ ↦ ℂ) 2 p 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀,
      ∃ u : Z1Space, ‖u‖ < ε ∧
        (nonSepShiftOp ^ nsExp (Nat.pair r₀ K)) (w₁ + u) = w₁ := by
  let q : ℂ := denseRatComplexSeq (Nat.pair r₀ 0)
  let M : ℕ := S.sup Prod.snd
  let δ : ℝ := if hS : S.Nonempty then S.inf' hS (fun p ↦ ‖p.1 - q‖) else 1
  have hδ_pos : 0 < δ := by
    by_cases hS : S.Nonempty
    · simp only [δ, dite_eq_left_of_eq_true (eq_true hS), Finset.lt_inf'_iff]
      intro p hp
      exact norm_pos_iff.mpr (sub_ne_zero.mpr (hqF p hp))
    · simp [δ, hS]
  obtain ⟨K₁, hK₁⟩ := exists_pow_lt_of_lt_one hδ_pos (by norm_num : (1 / 2 : ℝ) < 1)
  let C : ℝ := ∑ p ∈ S, (2 : ℝ) ^ M * ‖w₁ p‖
  have hC_pos : 0 < C + 1 := by
    have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith
  obtain ⟨R₃, hR₃⟩ := exists_pow_lt_of_lt_one (div_pos hε hC_pos) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨max K₁ (max (2 * M + 2) (2 * R₃)), fun K hK ↦ ?_⟩
  let k := Nat.pair r₀ K
  have hk_ge_K : K ≤ k := Nat.right_le_pair r₀ K
  have he_ge_K : K ≤ nsExp k := by
    rw [nsExp_eq]
    have hk_S : k ≤ nsS k := by
      have := nsN_ge_succ k; have := nsN_lt_nsS k; omega
    have hden_ge : nsS k ≤ cantorDenom (nsS k) := by
      have h1 : nsS k < 2 ^ nsS k := Nat.lt_two_pow_self
      have h2 : (2 : ℝ) ^ nsS k ≤ (cantorDenom (nsS k) : ℝ) := by
        have hge := cantorDenom_ge_pow_sq (nsS k)
        have hp : (2 : ℝ) ^ nsS k ≤ (2 : ℝ) ^ (nsS k * (nsS k + 1) / 2 + 12 * (nsS k + 1)) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        exact hp.trans hge
      have h2nat : 2 ^ nsS k ≤ cantorDenom (nsS k) := by exact_mod_cast h2
      omega
    omega
  have hK₁_le : K₁ ≤ K := le_trans (le_max_left _ _) hK
  have hM_le : 2 * M + 2 ≤ K := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hK)
  have hR₃_le : 2 * R₃ ≤ K := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hK)
  let u : Z1Space := ∑ p ∈ S,
    (((nsBeta p.1 p.2 / nsBeta p.1 (p.2 + nsExp k) : ℝ) : ℂ) * w₁ p) •
      lp.single (E := fun _ : ℂ × ℕ ↦ ℂ) 2 (p.1, p.2 + nsExp k) 1
  refine ⟨u, ?_, ?_⟩
  · have hnorm_u : ‖u‖ ≤ ∑ p ∈ S, (nsBeta p.1 p.2 / nsBeta p.1 (p.2 + nsExp k)) * ‖w₁ p‖ := by
      calc ‖u‖
          ≤ ∑ p ∈ S, ‖(((nsBeta p.1 p.2 / nsBeta p.1 (p.2 + nsExp k) : ℝ) : ℂ) * w₁ p) •
              lp.single (E := fun _ : ℂ × ℕ ↦ ℂ) 2 (p.1, p.2 + nsExp k) 1‖ :=
            norm_sum_le S _
        _ = ∑ p ∈ S, (nsBeta p.1 p.2 / nsBeta p.1 (p.2 + nsExp k)) * ‖w₁ p‖ := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [norm_smul, norm_lp_single_one, mul_one, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (div_nonneg (nsBeta_pos _ _).le (nsBeta_pos _ _).le)]
    have hterm : ∀ p ∈ S,
        (nsBeta p.1 p.2 / nsBeta p.1 (p.2 + nsExp k)) * ‖w₁ p‖ ≤
          ((2 : ℝ) ^ M * ‖w₁ p‖) * (1 / 2 : ℝ) ^ (nsExp k / 2) := fun p hp ↦ by
      have hp_snd : p.2 ≤ M := Finset.le_sup hp
      have hnum : nsBeta p.1 p.2 ≤ (2 : ℝ) ^ M :=
        (nsBeta_le_two_pow p.1 p.2).trans (pow_le_pow_right₀ (by norm_num) hp_snd)
      have hsep : (1 / 2 : ℝ) ^ nsN k < ‖p.1 - q‖ := by
        have hS_ne : S.Nonempty := ⟨p, hp⟩
        have hδ_eq : δ ≤ ‖p.1 - q‖ := by
          simp only [δ, dite_eq_left_of_eq_true (eq_true hS_ne)]
          exact Finset.inf'_le _ hp
        have hpow_le : (1 / 2 : ℝ) ^ nsN k ≤ (1 / 2 : ℝ) ^ K₁ := by
          apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
          have := nsN_ge_succ k
          omega
        exact (hpow_le.trans_lt hK₁).trans_le hδ_eq
      have hdist_ge := nsDist_nsExp_add_ge hsep (hqk K) (by omega : p.2 ≤ nsExp k / 2)
      have hden : (2 : ℝ) ^ (nsExp k / 2) ≤ nsBeta p.1 (p.2 + nsExp k) := by
        dsimp [nsBeta]
        rw [add_comm]
        exact pow_le_pow_right₀ (by norm_num) hdist_ge
      have hdiv : nsBeta p.1 p.2 / nsBeta p.1 (p.2 + nsExp k) ≤
          (2 : ℝ) ^ M * (1 / 2 : ℝ) ^ (nsExp k / 2) := by
        rw [one_div, inv_pow, ← div_eq_mul_inv]
        exact div_le_div₀ (by positivity) hnum (by positivity) hden
      calc (nsBeta p.1 p.2 / nsBeta p.1 (p.2 + nsExp k)) * ‖w₁ p‖
          ≤ ((2 : ℝ) ^ M * (1 / 2 : ℝ) ^ (nsExp k / 2)) * ‖w₁ p‖ :=
            mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)
        _ = ((2 : ℝ) ^ M * ‖w₁ p‖) * (1 / 2 : ℝ) ^ (nsExp k / 2) := by ring
    have hsum_le : ‖u‖ ≤ C * (1 / 2 : ℝ) ^ (nsExp k / 2) :=
      hnorm_u.trans ((Finset.sum_le_sum hterm).trans_eq (Finset.sum_mul _ _ _).symm)
    have hpow_le : (1 / 2 : ℝ) ^ (nsExp k / 2) ≤ (1 / 2 : ℝ) ^ R₃ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    calc ‖u‖ ≤ C * (1 / 2 : ℝ) ^ (nsExp k / 2) := hsum_le
      _ ≤ (C + 1) * (1 / 2 : ℝ) ^ R₃ :=
          mul_le_mul (by linarith) hpow_le (by positivity) hC_pos.le
      _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hR₃ hC_pos
      _ = ε := mul_div_cancel₀ ε hC_pos.ne'
  · rw [map_add]
    have hw₁_zero : (nonSepShiftOp ^ nsExp k) w₁ = 0 := by
      conv_lhs => rw [hw₁]
      rw [map_sum]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hp_snd : p.2 ≤ M := Finset.le_sup hp
      rw [map_smul, nonSepShiftOp_pow_single_eq_zero (by omega), smul_zero]
    have hu_eq : (nonSepShiftOp ^ nsExp k) u = w₁ := by
      dsimp [u]
      rw [map_sum]
      conv_rhs => rw [hw₁]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [map_smul, nonSepShiftOp_pow_single_add, smul_smul]
      have hpos1 := nsBeta_pos p.1 p.2
      have hpos2 := nsBeta_pos p.1 (p.2 + nsExp k)
      have hcanc :
          ((nsBeta p.1 p.2 / nsBeta p.1 (p.2 + nsExp k) : ℝ) : ℂ) * w₁ p *
            ((nsBeta p.1 (p.2 + nsExp k) / nsBeta p.1 p.2 : ℝ) : ℂ) = w₁ p := by
        push_cast
        field_simp [hpos1.ne', hpos2.ne']
      rw [hcanc]
    rw [hw₁_zero, zero_add, hu_eq]

end DistanceWeightsAndShift

end Papers.arxiv_2102_12170
