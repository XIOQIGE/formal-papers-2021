module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengbin Wang, Zhimin Wang, Guolong Cui,
   Shangshang Shi, Ruimin Shang, Lixin Fan, Wendong Li, Zhiqiang Wei, Yongjian Gu, "Fast
   Black-Box Quantum State Preparation Based on Linear Combination of Unitaries",
   arXiv:2105.06230, https://arxiv.org/abs/2105.06230, DOI:
   https://doi.org/10.1007/s11128-021-03203-z. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_06230.Defs
public import Papers.arxiv_2105_06230.LCU

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Standard LCU-Based Black-Box Quantum State Preparation (Section 2 & Appendix A)

This module formalizes the Standard-LCU black-box quantum state preparation algorithm of
Wang et al., *"Fast Black-Box Quantum State Preparation Based on Linear Combination of Unitaries"*
(`arXiv:2105.06230`, Section 2, Fig. 1, Eq. (4), and Appendix A, Eqs. (A1)–(A3)):

- **Product-state `R_y` layer**: `ryLayerCircuit m θ` prepares the unentangled state
  `⊗_{r=0}^{m-1} (cos θ_r |0⟩ + sin θ_r |1⟩)` on `Cslib.Quantum.Qubits m`
  (`run_ryLayerCircuit_apply`).
- **Appendix A factorization (Eqs. (A1)–(A3))**: for rotation angles
  `stdAngle m r = arccos √(2^{2^{m-1-r}} / (2^{2^{m-1-r}} + 1)) ∈ (0, π / 4)`, the Fermat
  product identity `∏_r (2^{2^{m-1-r}} + 1) = 2^{2^m} - 1` (`fermat_prod_two`) proves that
  `stdPrepareCircuit m` prepares `|ψ_A⟩ = (1 / √a) ∑_{i=0}^{2^m - 1} 2^{-(i+1)/2} |i⟩`
  (`run_stdPrepareCircuit`).
- **Standard-LCU transduction circuit (Fig. 1 & Eq. (4))**: constructed on `n + m + 1` qubits
  (`n` Data, `m` Control, `1` Flag) for general `n ≤ 2 ^ m` (including `n = 2 ^ m` and
  `m = ⌈log₂ n⌉`), proving the exact state evolution Eq. (4) (`stdLCU_state_evolution`), success
  probability `(‖x‖₂ / (a √d))²` (`stdLCU_success_prob`), probability boost over `a < 1`
  (`stdLCU_success_prob_boost`), Data-register uncomputation to `|target⟩ ⊗ |0^n⟩`
  (`stdLCU_postMeasure_uncompute`), and `O(a √d / ‖x‖₂)` amplitude amplification
  (`stdLCU_ampAmp`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2105_06230

open Cslib.Quantum Matrix Finset Real
open scoped Kronecker

/-! ### Parallel `R_y` layer on `m` qubits -/

/-- A layer of `m` single-qubit `R_y(2 θ_r)` rotations, one on each qubit `r : Fin m`. -/
noncomputable def ryLayerCircuit (m : ℕ) (θ : Fin m → ℝ) : Circuit m :=
  (List.finRange m).map fun r => ryPlaced (2 * θ r) r

/-- The product-state amplitude `∏_r (if b r then sin θ_r else cos θ_r)` of basis string `b`. -/
noncomputable def prodAmplitude (m : ℕ) (θ : Fin m → ℝ) (b : Fin m → Bool) : ℝ :=
  ∏ r : Fin m, if b r then Real.sin (θ r) else Real.cos (θ r)

/-- Explicit product formula for `prodAmplitude`. -/
theorem prodAmplitude_eq (m : ℕ) (θ : Fin m → ℝ) (b : Fin m → Bool) :
    prodAmplitude m θ b = ∏ r : Fin m, if b r then Real.sin (θ r) else Real.cos (θ r) := by
  rfl

private theorem eval_ryLayer_list {m : ℕ} (θ : Fin m → ℝ) (l : List (Fin m)) (hl : l.Nodup) :
    Circuit.eval (l.map fun r => ryPlaced (2 * θ r) r) (ket (fun _ : Fin m => false)) =
      WithLp.toLp 2 fun b =>
        if ∀ r : Fin m, r ∉ l → b r = false then
          ((∏ r ∈ l.toFinset, if b r then Real.sin (θ r) else Real.cos (θ r) : ℝ) : ℂ)
        else 0 := by
  induction l with
  | nil =>
    ext b
    simp only [List.map_nil, Circuit.eval_nil, ket_apply, List.not_mem_nil, not_false_eq_true,
      forall_const, List.toFinset_nil, Finset.prod_empty, Complex.ofReal_one]
    have hiff : (b = fun _ => false) ↔ ∀ r : Fin m, b r = false := funext_iff
    rw [if_congr hiff rfl rfl]
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rcases hl with ⟨ha, ht⟩
    have iht := ih ht
    have hcomm : Circuit.eval ((a :: t).map fun r => ryPlaced (2 * θ r) r)
        (ket (fun _ => false)) =
        (ryPlaced (2 * θ a) a).eval
          (Circuit.eval (t.map fun r => ryPlaced (2 * θ r) r) (ket (fun _ => false))) := by
      have hmap : ((a :: t).map fun r => ryPlaced (2 * θ r) r) =
          ryPlaced (2 * θ a) a :: (t.map fun r => ryPlaced (2 * θ r) r) := rfl
      rw [hmap, Circuit.eval_cons]
      have hcomm_list : ∀ (s : List (Fin m)), a ∉ s →
          ∀ ψ : Qubits m,
            Circuit.eval (s.map fun r => ryPlaced (2 * θ r) r) ((ryPlaced (2 * θ a) a).eval ψ) =
              (ryPlaced (2 * θ a) a).eval
                (Circuit.eval (s.map fun r => ryPlaced (2 * θ r) r) ψ) := by
        intro s hs
        induction s with
        | nil => intro ψ; simp
        | cons u rest ihs =>
          have hau : a ≠ u := fun h => hs (h ▸ List.mem_cons_self)
          have harest : a ∉ rest := fun h => hs (List.mem_cons_of_mem u h)
          intro ψ
          simp only [List.map_cons, Circuit.eval_cons]
          have hpair : ∀ φ : Qubits m,
              (ryPlaced (2 * θ u) u).eval ((ryPlaced (2 * θ a) a).eval φ) =
                (ryPlaced (2 * θ a) a).eval ((ryPlaced (2 * θ u) u).eval φ) := by
            intro φ
            rw [← sum_smul_ket φ, map_sum, map_sum, map_sum, map_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            simp only [map_smul, eval_ryPlaced_ket, map_add, Function.update_of_ne hau,
              Function.update_of_ne hau.symm]
            congr 1
            have hswap : ∀ b₁ b₂ : Bool,
                Function.update (Function.update x a b₁) u b₂ =
                  Function.update (Function.update x u b₂) a b₁ := fun b₁ b₂ =>
              Function.update_comm hau b₁ b₂ x
            rw [hswap false false, hswap false true, hswap true false, hswap true true]
            ext z
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            ring
          rw [hpair, ihs harest]
      exact hcomm_list t ha (ket (fun _ => false))
    rw [hcomm, iht]
    set ψt : Qubits m := WithLp.toLp 2 fun b =>
      if ∀ r : Fin m, r ∉ t → b r = false then
        ((∏ r ∈ t.toFinset, if b r then Real.sin (θ r) else Real.cos (θ r) : ℝ) : ℂ)
      else 0
    have hψt_eval : (ryPlaced (2 * θ a) a).eval ψt =
        ∑ x : Fin m → Bool, ψt.ofLp x • (ryPlaced (2 * θ a) a).eval (ket x) := by
      conv_lhs => rw [← sum_smul_ket ψt]
      rw [map_sum]
      refine Finset.sum_congr rfl fun x _ => map_smul _ _ _
    rw [hψt_eval]
    ext b
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    have h2 : 2 * θ a / 2 = θ a := by ring
    let b0 : Fin m → Bool := Function.update b a false
    rw [Finset.sum_eq_single b0]
    · have hb0a : b0 a = false := Function.update_self a false b
      rw [eval_ryPlaced_ket]
      simp only [hb0a, Bool.false_eq_true, ↓reduceIte, h2, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, ket_apply, b0, Function.update_idem]
      have hbf : (b = Function.update b a false) ↔ b a = false := by
        constructor
        · intro h; rw [h]; simp
        · intro h; exact (Function.update_eq_self_iff.mpr h.symm).symm
      have hbt : (b = Function.update b a true) ↔ b a = true := by
        constructor
        · intro h; rw [h]; simp
        · intro h; exact (Function.update_eq_self_iff.mpr h.symm).symm
      rw [if_congr hbf rfl rfl, if_congr hbt rfl rfl]
      have hcond_iff : (∀ r : Fin m, r ∉ t → Function.update b a false r = false) ↔
          (∀ r : Fin m, r ∉ a :: t → b r = false) := by
        constructor
        · intro h r hr
          have hra : r ≠ a := fun heq => hr (heq ▸ List.mem_cons_self)
          have hrt : r ∉ t := fun hm => hr (List.mem_cons_of_mem a hm)
          simpa [Function.update_of_ne hra] using h r hrt
        · intro h r hrt
          by_cases hra : r = a
          · subst hra; simp
          · rw [Function.update_of_ne hra]
            exact h r (by simp [hra, hrt])
      change (if ∀ r, r ∉ t → Function.update b a false r = false then _ else 0) * _ = _
      rw [if_congr hcond_iff rfl rfl]
      by_cases hcond : ∀ r : Fin m, r ∉ a :: t → b r = false
      · simp only [eq_true hcond, ↓reduceIte]
        have hprod_t : (∏ r ∈ t.toFinset,
            if Function.update b a false r then Real.sin (θ r) else Real.cos (θ r)) =
            ∏ r ∈ t.toFinset, if b r then Real.sin (θ r) else Real.cos (θ r) := by
          refine Finset.prod_congr rfl fun r hr => ?_
          have hra : r ≠ a := fun heq => ha (heq ▸ List.mem_toFinset.mp hr)
          rw [Function.update_of_ne hra]
        rw [hprod_t, List.toFinset_cons, Finset.prod_insert (by simp [ha]), Complex.ofReal_mul]
        cases hba : b a <;> simp [mul_comm]
      · simp only [eq_false hcond, ↓reduceIte, zero_mul]
    · intro x _ hxb0
      by_cases hxa : x a = false
      · rw [eval_ryPlaced_ket]
        simp only [hxa, Bool.false_eq_true, ↓reduceIte, h2, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, ket_apply]
        have hne1 : b ≠ Function.update x a false := by
          intro h
          apply hxb0
          funext j
          by_cases hja : j = a
          · subst hja; simp [b0, hxa]
          · have hj := congrFun h j
            simp only [Function.update_of_ne hja] at hj
            simp [b0, Function.update_of_ne hja, hj]
        have hne2 : b ≠ Function.update x a true := by
          intro h
          apply hxb0
          funext j
          by_cases hja : j = a
          · subst hja; simp [b0, hxa]
          · have hj := congrFun h j
            simp only [Function.update_of_ne hja] at hj
            simp [b0, Function.update_of_ne hja, hj]
        simp [hne1, hne2]
      · have hψ0 : ψt.ofLp x = 0 := by
          change (if ∀ r, r ∉ t → x r = false then _ else 0) = 0
          have hnot : ¬∀ r, r ∉ t → x r = false := fun h => hxa (h a ha)
          simp [hnot]
        rw [hψ0, zero_mul]
    · simp

/-- Running `ryLayerCircuit m θ` on `|0^m⟩` produces the tensor-product state with amplitude
`prodAmplitude m θ b = ∏_r (if b r then sin θ_r else cos θ_r)` at every basis string `b`. -/
theorem run_ryLayerCircuit_apply (m : ℕ) (θ : Fin m → ℝ) (b : Fin m → Bool) :
    (Circuit.run (ryLayerCircuit m θ) (fun _ => false)).ofLp b = (prodAmplitude m θ b : ℂ) := by
  unfold Circuit.run ryLayerCircuit prodAmplitude
  rw [eval_ryLayer_list θ (List.finRange m) (List.nodup_finRange m)]
  have hfin : (List.finRange m).toFinset = Finset.univ := by
    ext r; simp
  simp [hfin]

/-! ### Standard-LCU angles and Appendix A factorization (Eqs. A1–A3) -/

/-- The `r`-th `R_y` half-angle `θ_r = arccos √(2^{2^{m-1-r}} / (2^{2^{m-1-r}} + 1))`
from Section 2 and Appendix A of `arXiv:2105.06230`. -/
noncomputable def stdAngle (m : ℕ) (r : Fin m) : ℝ :=
  Real.arccos (Real.sqrt
    ((2 : ℝ) ^ (2 ^ (m - 1 - r.val)) / ((2 : ℝ) ^ (2 ^ (m - 1 - r.val)) + 1)))

/-- Cosine formula `cos θ_r = √(2^{2^{m-1-r}} / (2^{2^{m-1-r}} + 1))` (Section 2, Eq. A3). -/
theorem cos_stdAngle (m : ℕ) (r : Fin m) :
    Real.cos (stdAngle m r) =
      Real.sqrt ((2 : ℝ) ^ (2 ^ (m - 1 - r.val)) / ((2 : ℝ) ^ (2 ^ (m - 1 - r.val)) + 1)) := by
  unfold stdAngle
  set q : ℝ := (2 : ℝ) ^ (2 ^ (m - 1 - r.val)) / ((2 : ℝ) ^ (2 ^ (m - 1 - r.val)) + 1)
  have hq_le : q ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  refine Real.cos_arccos (by linarith [Real.sqrt_nonneg q]) ?_
  calc Real.sqrt q ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hq_le
    _ = 1 := Real.sqrt_one

/-- Sine formula `sin θ_r = √(1 / (2^{2^{m-1-r}} + 1))` (Section 2, Eq. A3). -/
theorem sin_stdAngle (m : ℕ) (r : Fin m) :
    Real.sin (stdAngle m r) =
      Real.sqrt (1 / ((2 : ℝ) ^ (2 ^ (m - 1 - r.val)) + 1)) := by
  unfold stdAngle
  rw [Real.sin_arccos]
  set p : ℝ := (2 : ℝ) ^ (2 ^ (m - 1 - r.val))
  have hp_pos : 0 < p := by positivity
  have hsq : Real.sqrt (p / (p + 1)) ^ 2 = p / (p + 1) := Real.sq_sqrt (by positivity)
  rw [hsq]
  congr 1
  field_simp [show p + 1 ≠ 0 by positivity]
  ring

/-- Every standard-LCU rotation half-angle satisfies `θ_r ∈ (0, π / 4)` (Section 2, Eq. A3). -/
theorem stdAngle_mem_Ioo (m : ℕ) (r : Fin m) :
    0 < stdAngle m r ∧ stdAngle m r < π / 4 := by
  set p : ℝ := (2 : ℝ) ^ (2 ^ (m - 1 - r.val))
  have hp_ge2 : (2 : ℝ) ≤ p := by
    have h1 : 1 ≤ 2 ^ (m - 1 - r.val) := Nat.one_le_pow _ 2 (by norm_num)
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ (2 ^ (m - 1 - r.val)) := pow_le_pow_right₀ (by norm_num) h1
  have hrad_lt1 : p / (p + 1) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hrad_gt_half : (1 / 2 : ℝ) < p / (p + 1) := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
  have hsqrt_lt1 : Real.sqrt (p / (p + 1)) < 1 := by
    calc Real.sqrt (p / (p + 1)) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by positivity) hrad_lt1
      _ = 1 := Real.sqrt_one
  have hsqrt_gt : Real.cos (π / 4) < Real.sqrt (p / (p + 1)) := by
    rw [Real.cos_pi_div_four]
    have hsq_eq : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hsqrt_eq : Real.sqrt (1 / 2) = Real.sqrt 2 / 2 := by
      rw [← hsq_eq, Real.sqrt_sq (by positivity)]
    rw [← hsqrt_eq]
    exact Real.sqrt_lt_sqrt (by norm_num) hrad_gt_half
  constructor
  · unfold stdAngle
    rw [← Real.arccos_one]
    exact Real.arccos_lt_arccos (by linarith [Real.sqrt_nonneg (p / (p + 1))]) hsqrt_lt1 (le_refl 1)
  · unfold stdAngle
    have hpi4 : π / 4 = Real.arccos (Real.cos (π / 4)) :=
      (Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])).symm
    rw [hpi4]
    exact Real.arccos_lt_arccos (Real.neg_one_le_cos (π / 4)) hsqrt_gt (le_of_lt hsqrt_lt1)

/-- Concrete last-qubit angle check from Section 2: `cos θ_{m-1} = √(2 / 3)` and
`sin θ_{m-1} = √(1 / 3)`. -/
theorem cos_sin_stdAngle_last {m : ℕ} (hm : 1 ≤ m) :
    Real.cos (stdAngle m ⟨m - 1, by omega⟩) = Real.sqrt (2 / 3) ∧
    Real.sin (stdAngle m ⟨m - 1, by omega⟩) = Real.sqrt (1 / 3) := by
  rw [cos_stdAngle, sin_stdAngle]
  simp
  norm_num

/-- **Appendix A Eq. (A2)** Fermat product identity:
`∏_{r=0}^{m-1} (2^{2^{m-1-r}} + 1) = 2^{2^m} - 1`. -/
theorem fermat_prod_two (m : ℕ) :
    (∏ r : Fin m, ((2 : ℝ) ^ (2 ^ (m - 1 - r.val)) + 1)) = (2 : ℝ) ^ (2 ^ m) - 1 := by
  induction m with
  | zero =>
    norm_num
  | succ k ih =>
    rw [Fin.prod_univ_succ]
    simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, Fin.val_succ]
    have htail : (∏ i : Fin k, ((2 : ℝ) ^ (2 ^ (k - (i.val + 1))) + 1)) =
        (2 : ℝ) ^ (2 ^ k) - 1 := by
      have heq : ∀ i : Fin k, k - (i.val + 1) = k - 1 - i.val := fun i => by omega
      simp_rw [heq]
      exact ih
    rw [htail]
    have hpow : (2 : ℝ) ^ (2 ^ (k + 1)) = ((2 : ℝ) ^ (2 ^ k)) ^ 2 := by
      rw [← pow_mul, pow_succ]
    rw [hpow]
    ring

/-- **Appendix A Eq. (A2)** normalization-factor identity:
`√(2^{2^m} / (2^{2^m} - 1)) = ∏_{r=0}^{m-1} √(2^{2^{m-1-r}} / (2^{2^{m-1-r}} + 1)) * √2`. -/
theorem sqrt_lcuNormConst_inv_factorization (m : ℕ) :
    (Real.sqrt (lcuNormConst (2 ^ m)))⁻¹ =
      (∏ r : Fin m,
        Real.sqrt ((2 : ℝ) ^ (2 ^ (m - 1 - r.val)) / ((2 : ℝ) ^ (2 ^ (m - 1 - r.val)) + 1))) *
      Real.sqrt 2 := by
  have h2m_pos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
  have ha_pos : 0 < lcuNormConst (2 ^ m) := lcuNormConst_pos h2m_pos
  have hden_pos : 0 < (2 : ℝ) ^ (2 ^ m) - 1 := by
    have : (1 : ℝ) < (2 : ℝ) ^ (2 ^ m) := by
      calc (1 : ℝ) < (2 : ℝ) ^ 1 := by norm_num
        _ ≤ (2 : ℝ) ^ (2 ^ m) := pow_le_pow_right₀ (by norm_num) h2m_pos
    linarith
  have hlhs_nn : 0 ≤ (Real.sqrt (lcuNormConst (2 ^ m)))⁻¹ := by positivity
  have hrhs_nn : 0 ≤ (∏ r : Fin m,
      Real.sqrt ((2 : ℝ) ^ (2 ^ (m - 1 - r.val)) / ((2 : ℝ) ^ (2 ^ (m - 1 - r.val)) + 1))) *
      Real.sqrt 2 :=
    mul_nonneg (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  apply (sq_eq_sq₀ hlhs_nn hrhs_nn).mp
  rw [inv_pow, Real.sq_sqrt (le_of_lt ha_pos), mul_pow, ← Finset.prod_pow,
    Real.sq_sqrt (by norm_num)]
  have hsq : ∀ r : Fin m,
      Real.sqrt ((2 : ℝ) ^ (2 ^ (m - 1 - r.val)) / ((2 : ℝ) ^ (2 ^ (m - 1 - r.val)) + 1)) ^ 2 =
        (2 : ℝ) ^ (2 ^ (m - 1 - r.val)) / ((2 : ℝ) ^ (2 ^ (m - 1 - r.val)) + 1) := fun r =>
    Real.sq_sqrt (by positivity)
  simp_rw [hsq, Finset.prod_div_distrib, fermat_prod_two]
  have hnum : (∏ r : Fin m, (2 : ℝ) ^ (2 ^ (m - 1 - r.val))) * 2 = (2 : ℝ) ^ (2 ^ m) := by
    rw [Finset.prod_pow_eq_pow_sum]
    have hsum : (∑ r : Fin m, 2 ^ (m - 1 - r.val)) = 2 ^ m - 1 := by
      have hrev : (∑ r : Fin m, 2 ^ (m - 1 - r.val)) = ∑ j : Fin m, 2 ^ j.val := by
        refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
        have hi : i.val < m := i.isLt
        have hval : (Fin.rev i).val = m - (i.val + 1) := Fin.val_rev i
        have hsub : m - 1 - i.val = (Fin.rev i).val := by omega
        simp [hsub]
      rw [hrev, Fin.sum_univ_eq_sum_range (fun j => 2 ^ j) m]
      have hpow_sum : ∀ k : ℕ, ∑ i ∈ Finset.range k, 2 ^ i = 2 ^ k - 1 := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [Finset.sum_range_succ, ihk, pow_succ]
          have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
          omega
      exact hpow_sum m
    rw [hsum, ← pow_succ, Nat.sub_add_cancel h2m_pos]
  rw [div_mul_eq_mul_div, hnum, lcuNormConst_eq, inv_div]

/-- **Appendix A Eqs. (A1)–(A3)** coordinate identity:
the product amplitude `∏_r (if b r then sin θ_r else cos θ_r)` equals
`(1 / √a) * 2^{-(val(b) + 1) / 2}`. -/
theorem prodAmplitude_stdAngle (m : ℕ) (b : Fin m → Bool) :
    prodAmplitude m (stdAngle m) b =
      (Real.sqrt (lcuNormConst (2 ^ m)))⁻¹ * Real.sqrt (bitWeight (bigEndianEquiv m b).val) := by
  have h2m_pos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
  have ha_pos : 0 < lcuNormConst (2 ^ m) := lcuNormConst_pos h2m_pos
  have hlhs_nn : 0 ≤ prodAmplitude m (stdAngle m) b := by
    unfold prodAmplitude
    refine Finset.prod_nonneg fun r _ => ?_
    split_ifs
    · rw [sin_stdAngle]; exact Real.sqrt_nonneg _
    · rw [cos_stdAngle]; exact Real.sqrt_nonneg _
  have hrhs_nn : 0 ≤ (Real.sqrt (lcuNormConst (2 ^ m)))⁻¹ *
      Real.sqrt (bitWeight (bigEndianEquiv m b).val) := by positivity
  apply (sq_eq_sq₀ hlhs_nn hrhs_nn).mp
  unfold prodAmplitude
  rw [← Finset.prod_pow, mul_pow, inv_pow, Real.sq_sqrt (le_of_lt ha_pos),
    Real.sq_sqrt (le_of_lt (bitWeight_pos _))]
  have hterm : ∀ r : Fin m,
      (if b r then Real.sin (stdAngle m r) else Real.cos (stdAngle m r)) ^ 2 =
        (if b r then (1 : ℝ) else (2 : ℝ) ^ (2 ^ (m - 1 - r.val))) /
          ((2 : ℝ) ^ (2 ^ (m - 1 - r.val)) + 1) := by
    intro r
    cases hbr : b r
    · simp only [Bool.false_eq_true, ↓reduceIte, cos_stdAngle]
      exact Real.sq_sqrt (by positivity)
    · simp only [↓reduceIte, sin_stdAngle]
      exact Real.sq_sqrt (by positivity)
  simp_rw [hterm, Finset.prod_div_distrib, fermat_prod_two]
  have hnum : (∏ r : Fin m, if b r then (1 : ℝ) else (2 : ℝ) ^ (2 ^ (m - 1 - r.val))) =
      (2 : ℝ) ^ (2 ^ m - 1 - (bigEndianEquiv m b).val) := by
    have hpow_ite : ∀ r : Fin m,
        (if b r then (1 : ℝ) else (2 : ℝ) ^ (2 ^ (m - 1 - r.val))) =
          (2 : ℝ) ^ ((!(b r)).toNat * 2 ^ (m - 1 - r.val)) := by
      intro r
      cases b r <;> simp
    simp_rw [hpow_ite]
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    have hcompl : (∑ r : Fin m, (!(b r)).toNat * 2 ^ (m - 1 - r.val)) +
        (bigEndianEquiv m b).val = 2 ^ m - 1 := by
      rw [val_bigEndianEquiv, ← Finset.sum_add_distrib]
      have h1 : ∀ r : Fin m,
          (!(b r)).toNat * 2 ^ (m - 1 - r.val) + (b r).toNat * 2 ^ (m - 1 - r.val) =
            2 ^ (m - 1 - r.val) := by
        intro r; cases b r <;> simp
      simp_rw [h1]
      have htrue := val_bigEndianEquiv_true m
      rw [val_bigEndianEquiv] at htrue
      simpa using htrue
    omega
  rw [hnum, lcuNormConst_eq, inv_div, bitWeight_eq, inv_pow]
  have hlt : (bigEndianEquiv m b).val < 2 ^ m := (bigEndianEquiv m b).isLt
  have hexp : (2 ^ m - 1 - (bigEndianEquiv m b).val) + ((bigEndianEquiv m b).val + 1) = 2 ^ m := by
    omega
  have hmul : (2 : ℝ) ^ (2 ^ m - 1 - (bigEndianEquiv m b).val) *
      (2 : ℝ) ^ ((bigEndianEquiv m b).val + 1) = (2 : ℝ) ^ (2 ^ m) := by
    rw [← pow_add, hexp]
  have hden_ne : (2 : ℝ) ^ (2 ^ m) - 1 ≠ 0 := by
    have : (1 : ℝ) < (2 : ℝ) ^ (2 ^ m) := by
      calc (1 : ℝ) < (2 : ℝ) ^ 1 := by norm_num
        _ ≤ (2 : ℝ) ^ (2 ^ m) := pow_le_pow_right₀ (by norm_num) h2m_pos
    linarith
  have hpow_ne : (2 : ℝ) ^ ((bigEndianEquiv m b).val + 1) ≠ 0 := by positivity
  field_simp [hden_ne, hpow_ne]
  linarith [hmul]

/-- The Standard-LCU `A` circuit (Section 2, Fig. 1): `m` parallel single-qubit `R_y` gates. -/
noncomputable def stdPrepareCircuit (m : ℕ) : Circuit m :=
  ryLayerCircuit m (stdAngle m)

/-- The ideal Control state `|ψ_A⟩ = (1 / √a) ∑_{i=0}^{2^m-1} 2^{-(i+1)/2} |i⟩` (Eq. A1). -/
noncomputable def stdPrepareState (m : ℕ) : Qubits m :=
  WithLp.toLp 2 fun b =>
    (((Real.sqrt (lcuNormConst (2 ^ m)))⁻¹ * Real.sqrt (bitWeight (bigEndianEquiv m b).val) : ℝ) :
      ℂ)

/-- **Appendix A Theorem (Eqs. A1–A3)**: the `m`-gate `R_y` circuit `stdPrepareCircuit m`
prepares the exact normalized Control state `stdPrepareState m` from `|0^m⟩`. -/
theorem run_stdPrepareCircuit (m : ℕ) :
    Circuit.run (stdPrepareCircuit m) (fun _ => false) = stdPrepareState m := by
  ext b
  unfold stdPrepareCircuit stdPrepareState
  rw [run_ryLayerCircuit_apply, prodAmplitude_stdAngle]

/-- The Control state `stdPrepareState m` is normalized (`‖|ψ_A⟩‖ = 1`). -/
theorem norm_stdPrepareState (m : ℕ) : ‖stdPrepareState m‖ = 1 := by
  rw [← run_stdPrepareCircuit]
  exact Circuit.norm_run _ _

/-- `stdPrepareCircuit m` uses `0` Toffoli gates (it consists solely of `R_y` rotations). -/
@[simp]
theorem toffoliCount_stdPrepareCircuit (m : ℕ) : toffoliCount (stdPrepareCircuit m) = 0 := by
  unfold stdPrepareCircuit ryLayerCircuit
  have h : ∀ l : List (Fin m), toffoliCount (l.map fun r => ryPlaced (2 * stdAngle m r) r) = 0 := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      have hcons : ryPlaced (2 * stdAngle m a) a :: (t.map fun r => ryPlaced (2 * stdAngle m r) r) =
          [ryPlaced (2 * stdAngle m a) a] ++ t.map fun r => ryPlaced (2 * stdAngle m r) r := rfl
      rw [List.map_cons, hcons, toffoliCount_append, toffoliCount_ryPlaced, ih]
  exact h (List.finRange m)

/-- `stdPrepareCircuit m` uses `0` CNOT gates (it consists solely of `R_y` rotations). -/
@[simp]
theorem cnotCount_stdPrepareCircuit (m : ℕ) : cnotCount (stdPrepareCircuit m) = 0 := by
  unfold stdPrepareCircuit ryLayerCircuit
  have h : ∀ l : List (Fin m), cnotCount (l.map fun r => ryPlaced (2 * stdAngle m r) r) = 0 := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      have hcons : ryPlaced (2 * stdAngle m a) a :: (t.map fun r => ryPlaced (2 * stdAngle m r) r) =
          [ryPlaced (2 * stdAngle m a) a] ++ t.map fun r => ryPlaced (2 * stdAngle m r) r := rfl
      rw [List.map_cons, hcons, cnotCount_append, cnotCount_ryPlaced, ih]
  exact h (List.finRange m)

/-! ### Standard-LCU Transduction Circuit (Fig. 1 & Eq. 4) -/

/-- Embedding of the `n`-qubit Data register into the `(n + m + 1)`-qubit transduction register
`[Data (n) | Control (m) | Flag (1)]`. -/
def stdDataEmb (n m : ℕ) : Fin n ↪ Fin (n + m + 1) :=
  ⟨fun i => ⟨i.val, by omega⟩, fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩

@[simp] theorem val_stdDataEmb (n m : ℕ) (i : Fin n) : (stdDataEmb n m i).val = i.val := by rfl

/-- Embedding of the `m`-qubit Control register into the `(n + m + 1)`-qubit transduction
register `[Data (n) | Control (m) | Flag (1)]`. -/
def stdCtrlEmb (n m : ℕ) : Fin m ↪ Fin (n + m + 1) :=
  ⟨fun r => ⟨n + r.val, by omega⟩, fun i j h => Fin.ext (by
    have h' : n + i.val = n + j.val := by simpa using congrArg Fin.val h
    omega)⟩

@[simp] theorem val_stdCtrlEmb (n m : ℕ) (r : Fin m) :
    (stdCtrlEmb n m r).val = n + r.val := by rfl

/-- The Flag qubit index `n + m` in the `(n + m + 1)`-qubit transduction register. -/
def stdFlagWire (n m : ℕ) : Fin (n + m + 1) :=
  ⟨n + m, by omega⟩

@[simp] theorem val_stdFlagWire (n m : ℕ) : (stdFlagWire n m).val = n + m := by rfl

/-- Equivalence decomposing a bitstring on `n + m + 1` qubits into `(Data, Control, Flag)`. -/
def stdRegEquiv (n m : ℕ) :
    (Fin (n + m + 1) → Bool) ≃ (Fin n → Bool) × (Fin m → Bool) × Bool where
  toFun z := (fun i => z (stdDataEmb n m i), fun r => z (stdCtrlEmb n m r), z (stdFlagWire n m))
  invFun t q :=
    if h1 : q.val < n then t.1 ⟨q.val, h1⟩
    else if h2 : q.val < n + m then t.2.1 ⟨q.val - n, by omega⟩
    else t.2.2
  left_inv z := by
    funext q
    dsimp only
    split_ifs with h1 h2
    · rfl
    · congr 1; apply Fin.ext; simp; omega
    · congr 1; apply Fin.ext; simp; omega
  right_inv t := by
    rcases t with ⟨d, c, f⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext i
      simp only [val_stdDataEmb, i.isLt, ↓reduceDIte, Fin.eta]
    · funext r
      have h1 : ¬ (n + r.val < n) := by omega
      have h2 : n + r.val < n + m := by omega
      simp only [val_stdCtrlEmb, h1, h2, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp; omega
    · have h1 : ¬ (n + m < n) := by omega
      have h2 : ¬ (n + m < n + m) := by omega
      simp only [val_stdFlagWire, h1, h2, ↓reduceDIte]

private def stdSelectWires (n m : ℕ) (i : Fin n) : Fin (m + 1 + 1) ↪ Fin (n + m + 1) :=
  ⟨fun k =>
      if h : k.val < m then stdCtrlEmb n m ⟨k.val, h⟩
      else if k.val = m then stdDataEmb n m i
      else stdFlagWire n m, by
    intro a b hab
    apply Fin.ext
    have hval := congrArg Fin.val hab
    dsimp only at hval
    split_ifs at hval <;> simp only [val_stdCtrlEmb, val_stdDataEmb, val_stdFlagWire] at hval <;>
      omega⟩

private theorem stdSelectWires_apply (n m : ℕ) (i : Fin n) (k : Fin (m + 1 + 1)) :
    stdSelectWires n m i k =
      if h : k.val < m then stdCtrlEmb n m ⟨k.val, h⟩
      else if k.val = m then stdDataEmb n m i
      else stdFlagWire n m := by rfl

private def stdSelectPat {n m : ℕ} (hn : n ≤ 2 ^ m) (i : Fin n) : Fin (m + 1) → Bool :=
  fun k =>
    if h : k.val < m then
      (bigEndianEquiv m).symm ⟨i.val, lt_of_lt_of_le i.isLt hn⟩ ⟨k.val, h⟩
    else true

/-- The `i`-th `(m + 1)`-controlled NOT gate of Fig. 1: flips `Flag` iff `Control = |i⟩` and
`Data_i = 1`. -/
noncomputable def stdSelectGate (n m : ℕ) (hn : n ≤ 2 ^ m) (i : Fin n) :
    PlacedGate (n + m + 1) :=
  ⟨m + 1 + 1, mcnotGate (m + 1) (stdSelectPat hn i), stdSelectWires n m i⟩

/-- The `n` multi-controlled NOT gates of the Standard-LCU circuit (Fig. 1). -/
noncomputable def stdSelectCircuit (n m : ℕ) (hn : n ≤ 2 ^ m) : Circuit (n + m + 1) :=
  (List.finRange n).map fun i => stdSelectGate n m hn i

/-- Action of a single `stdSelectGate n m hn i` on a basis state `|z⟩`. -/
theorem eval_stdSelectGate_ket (n m : ℕ) (hn : n ≤ 2 ^ m) (i : Fin n)
    (z : Fin (n + m + 1) → Bool) :
    (stdSelectGate n m hn i).eval (ket z) =
      ket (Function.update z (stdFlagWire n m)
        (xor (z (stdFlagWire n m))
          (decide ((bigEndianEquiv m (fun r => z (stdCtrlEmb n m r))).val = i.val ∧
            z (stdDataEmb n m i) = true)))) := by
  unfold stdSelectGate
  rw [eval_mcnotGate_ket]
  have hlast : stdSelectWires n m i (Fin.last (m + 1)) = stdFlagWire n m := by
    rw [stdSelectWires_apply]
    have h1 : ¬ (m + 1 < m) := by omega
    simp [h1]
  rw [hlast]
  congr 1
  congr 1
  congr 1
  rw [decide_eq_decide]
  constructor
  · intro hall
    constructor
    · have hc : (fun r : Fin m => z (stdCtrlEmb n m r)) =
          (bigEndianEquiv m).symm ⟨i.val, lt_of_lt_of_le i.isLt hn⟩ := by
        funext r
        have hr := hall ⟨r.val, by omega⟩
        rw [stdSelectWires_apply] at hr
        simpa [stdSelectPat, r.isLt] using hr
      rw [hc, Equiv.apply_symm_apply]
    · have hd := hall ⟨m, by omega⟩
      rw [stdSelectWires_apply] at hd
      simpa [stdSelectPat] using hd
  · rintro ⟨hc, hd⟩ k
    rw [stdSelectWires_apply]
    by_cases hk : k.val < m
    · have hceq : (fun r : Fin m => z (stdCtrlEmb n m r)) =
          (bigEndianEquiv m).symm ⟨i.val, lt_of_lt_of_le i.isLt hn⟩ := by
        apply (bigEndianEquiv m).injective
        rw [Equiv.apply_symm_apply]
        exact Fin.ext hc
      have hkr := congrFun hceq ⟨k.val, hk⟩
      simpa [stdSelectPat, hk] using hkr
    · have hkm : k.val = m := by omega
      simpa [stdSelectPat, hk, hkm] using hd

private theorem eval_stdSelect_list (n m : ℕ) (hn : n ≤ 2 ^ m) (l : List (Fin n)) (hl : l.Nodup)
    (z : Fin (n + m + 1) → Bool) :
    Circuit.eval (l.map fun i => stdSelectGate n m hn i) (ket z) =
      ket (Function.update z (stdFlagWire n m)
        (xor (z (stdFlagWire n m))
          (decide (∃ i ∈ l, (bigEndianEquiv m (fun r => z (stdCtrlEmb n m r))).val = i.val ∧
            z (stdDataEmb n m i) = true)))) := by
  induction l generalizing z with
  | nil =>
    simp [Function.update_eq_self]
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rcases hl with ⟨ha, ht⟩
    simp only [List.map_cons, Circuit.eval_cons]
    rw [eval_stdSelectGate_ket, ih ht]
    congr 1
    simp only [Function.update_idem, Function.update_self]
    congr 1
    have hctrl : ∀ v : Bool, (fun r : Fin m =>
        Function.update z (stdFlagWire n m) v (stdCtrlEmb n m r)) =
        fun r : Fin m => z (stdCtrlEmb n m r) := by
      intro v; funext r
      have hne : stdCtrlEmb n m r ≠ stdFlagWire n m := by
        intro h; have hv := congrArg Fin.val h; simp at hv; omega
      exact Function.update_of_ne hne v z
    have hdata : ∀ (v : Bool) (i : Fin n),
        Function.update z (stdFlagWire n m) v (stdDataEmb n m i) = z (stdDataEmb n m i) := by
      intro v i
      have hne : stdDataEmb n m i ≠ stdFlagWire n m := by
        intro h; have hv := congrArg Fin.val h; simp at hv; omega
      exact Function.update_of_ne hne v z
    simp_rw [hctrl, hdata]
    set cval := (bigEndianEquiv m (fun r => z (stdCtrlEmb n m r))).val
    by_cases hca : cval = a.val
    · have hnot : ¬∃ i ∈ t, cval = i.val ∧ z (stdDataEmb n m i) = true := by
        rintro ⟨i, hit, hci, _⟩
        have hia : i = a := Fin.ext (by omega)
        exact ha (hia ▸ hit)
      have hiff : (∃ i ∈ a :: t, cval = i.val ∧ z (stdDataEmb n m i) = true) ↔
          (cval = a.val ∧ z (stdDataEmb n m a) = true) := by
        constructor
        · rintro ⟨i, hi, hci, hdi⟩
          rcases List.mem_cons.mp hi with rfl | hit
          · exact ⟨hci, hdi⟩
          · exact (hnot ⟨i, hit, hci, hdi⟩).elim
        · intro h; exact ⟨a, List.mem_cons_self, h⟩
      rw [Bool.xor_assoc]
      congr 1
      simp only [hnot, decide_false, Bool.xor_false, decide_eq_decide]
      exact hiff.symm
    · have hiff : (∃ i ∈ a :: t, cval = i.val ∧ z (stdDataEmb n m i) = true) ↔
          (∃ i ∈ t, cval = i.val ∧ z (stdDataEmb n m i) = true) := by
        constructor
        · rintro ⟨i, hi, hci, hdi⟩
          rcases List.mem_cons.mp hi with rfl | hit
          · exact (hca hci).elim
          · exact ⟨i, hit, hci, hdi⟩
        · rintro ⟨i, hit, hci, hdi⟩
          exact ⟨i, List.mem_cons_of_mem a hit, hci, hdi⟩
      rw [Bool.xor_assoc]
      congr 1
      simp only [hca, false_and, decide_false, Bool.false_xor, decide_eq_decide]
      exact hiff.symm

/-- Action of `stdSelectCircuit n m hn` on any computational basis state `|d, c, f⟩`:
flips `Flag` iff `val(c) < n` and `d[val(c)] = true`. -/
theorem eval_stdSelectCircuit_ket (n m : ℕ) (hn : n ≤ 2 ^ m) (z : Fin (n + m + 1) → Bool) :
    Circuit.eval (stdSelectCircuit n m hn) (ket z) =
      ket (Function.update z (stdFlagWire n m)
        (xor (z (stdFlagWire n m))
          (if h : (bigEndianEquiv m (fun r => z (stdCtrlEmb n m r))).val < n then
            z (stdDataEmb n m ⟨_, h⟩)
          else false))) := by
  unfold stdSelectCircuit
  rw [eval_stdSelect_list n m hn (List.finRange n) (List.nodup_finRange n) z]
  congr 1
  congr 1
  congr 1
  set cval := (bigEndianEquiv m (fun r => z (stdCtrlEmb n m r))).val
  by_cases hlt : cval < n
  · simp only [hlt, ↓reduceDIte]
    have hiff : (∃ i ∈ List.finRange n, cval = i.val ∧ z (stdDataEmb n m i) = true) ↔
        z (stdDataEmb n m ⟨cval, hlt⟩) = true := by
      constructor
      · rintro ⟨i, _, hci, hdi⟩
        have hi : i = ⟨cval, hlt⟩ := Fin.ext hci.symm
        exact hi ▸ hdi
      · intro hd
        exact ⟨⟨cval, hlt⟩, List.mem_finRange _, rfl, hd⟩
    cases hbit : z (stdDataEmb n m ⟨cval, hlt⟩)
    · rw [decide_eq_false_iff_not, hiff, hbit]
      simp
    · rw [decide_eq_true_iff, hiff, hbit]
  · simp only [hlt, ↓reduceDIte, decide_eq_false_iff_not]
    rintro ⟨i, _, hci, _⟩
    exact hlt (hci ▸ i.isLt)

/-- Parameterized Standard-LCU transduction circuit `A† · Select · A` on `n + m + 1` qubits,
using arbitrary `R_y` half-angles `θ : Fin m → ℝ` (used both for exact angles in Section 2
and truncated angles in Appendix B). -/
noncomputable def stdTransduceCircuitWith (n m : ℕ) (hn : n ≤ 2 ^ m) (θ : Fin m → ℝ) :
    Circuit (n + m + 1) :=
  Circuit.mapWires (stdCtrlEmb n m) (ryLayerCircuit m θ) ++
    stdSelectCircuit n m hn ++
    circuitAdj (Circuit.mapWires (stdCtrlEmb n m) (ryLayerCircuit m θ))

/-- The exact Standard-LCU transduction circuit (Fig. 1) on `n + m + 1` qubits. -/
noncomputable def stdTransduceCircuit (n m : ℕ) (hn : n ≤ 2 ^ m) : Circuit (n + m + 1) :=
  stdTransduceCircuitWith n m hn (stdAngle m)

/-- **Master amplitude identity for Standard-LCU with arbitrary `R_y` angles `θ`**:
for any `n ≤ 2 ^ m`, data bitstring `d : Fin n → Bool`, and angles `θ : Fin m → ℝ`,
the amplitude of `|d', 0^m, 1⟩` after running `stdTransduceCircuitWith n m hn θ` on
`|d, 0^m, 0⟩` is `∑_{i : Fin n} (if d i then (prodAmplitude m θ |i⟩)² else 0)` when `d' = d`,
and `0` otherwise. -/
theorem eval_stdTransduceCircuitWith_flag_apply (n m : ℕ) (hn : n ≤ 2 ^ m) (θ : Fin m → ℝ)
    (d d' : Fin n → Bool) :
    (Circuit.eval (stdTransduceCircuitWith n m hn θ)
      (ket ((stdRegEquiv n m).symm (d, fun _ => false, false)))).ofLp
      ((stdRegEquiv n m).symm (d', fun _ => false, true)) =
      if d' = d then
        ((∑ i : Fin n,
          if d i then
            prodAmplitude m θ ((bigEndianEquiv m).symm ⟨i.val, lt_of_lt_of_le i.isLt hn⟩) ^ 2
          else 0 : ℝ) : ℂ)
      else 0 := by
  let A := Circuit.mapWires (stdCtrlEmb n m) (ryLayerCircuit m θ)
  let x₀ := (stdRegEquiv n m).symm (d, fun _ => false, false)
  let y₁ := (stdRegEquiv n m).symm (d', fun _ => false, true)
  have hA_run : ∀ (data : Fin n → Bool) (flag : Bool),
      Circuit.eval A (ket ((stdRegEquiv n m).symm (data, fun _ => false, flag))) =
        ∑ c : Fin m → Bool,
          (prodAmplitude m θ c : ℂ) • ket ((stdRegEquiv n m).symm (data, c, flag)) := by
    intro data flag
    ext z
    rw [Circuit.eval_ket_apply, Circuit.matrix_mapWires]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, ket_apply]
    have hcomp_in : (stdRegEquiv n m).symm (data, fun _ => false, flag) ∘ stdCtrlEmb n m =
        fun _ => false := by
      funext r
      have hr := congrArg (fun t => t.2.1 r)
        ((stdRegEquiv n m).apply_symm_apply (data, fun _ => false, flag))
      exact hr
    have hagree : AgreeOff (stdCtrlEmb n m) z
        ((stdRegEquiv n m).symm (data, fun _ => false, flag)) ↔
        (stdRegEquiv n m z).1 = data ∧ (stdRegEquiv n m z).2.2 = flag := by
      constructor
      · intro hag
        constructor
        · funext i
          have hni : ∀ r : Fin m, stdCtrlEmb n m r ≠ stdDataEmb n m i := by
            intro r hr
            have hv := congrArg Fin.val hr
            simp at hv; omega
          have h1 := hag (stdDataEmb n m i) hni
          have h2 := congrArg (fun t => t.1 i)
            ((stdRegEquiv n m).apply_symm_apply (data, fun _ => false, flag))
          exact h1.trans h2
        · have hnf : ∀ r : Fin m, stdCtrlEmb n m r ≠ stdFlagWire n m := by
            intro r hr
            have hv := congrArg Fin.val hr
            simp at hv; omega
          have h1 := hag (stdFlagWire n m) hnf
          have h2 := congrArg (fun t => t.2.2)
            ((stdRegEquiv n m).apply_symm_apply (data, fun _ => false, flag))
          exact h1.trans h2
      · rintro ⟨hd, hf⟩ q hq
        have hq' := congrFun ((stdRegEquiv n m).symm_apply_apply z).symm q
        rw [hq']
        have hreg : stdRegEquiv n m z = (data, (stdRegEquiv n m z).2.1, flag) :=
          Prod.ext hd (Prod.ext rfl hf)
        rw [hreg]
        simp only [stdRegEquiv, Equiv.coe_fn_symm_mk]
        split_ifs with h1 h2
        · rfl
        · exfalso
          exact hq ⟨q.val - n, by omega⟩ (by apply Fin.ext; simp; omega)
        · rfl
    rw [if_congr hagree rfl rfl]
    by_cases hcond : (stdRegEquiv n m z).1 = data ∧ (stdRegEquiv n m z).2.2 = flag
    · simp only [hcond, and_self, ↓reduceIte]
      have hmat : (Circuit.matrix (ryLayerCircuit m θ) :
            Matrix (Fin m → Bool) (Fin m → Bool) ℂ)
          (z ∘ stdCtrlEmb n m) (fun _ => false) = (prodAmplitude m θ (z ∘ stdCtrlEmb n m) : ℂ) := by
        rw [← Circuit.eval_ket_apply]
        exact run_ryLayerCircuit_apply m θ (z ∘ stdCtrlEmb n m)
      rw [hcomp_in, hmat]
      rw [Finset.sum_eq_single (z ∘ stdCtrlEmb n m)]
      · have hz_eq : z = (stdRegEquiv n m).symm (data, z ∘ stdCtrlEmb n m, flag) := by
          rw [Equiv.eq_symm_apply]
          exact Prod.ext hcond.1 (Prod.ext rfl hcond.2)
        rw [← hz_eq]
        simp
      · intro c _ hc
        have hne : z ≠ (stdRegEquiv n m).symm (data, c, flag) := by
          intro heq
          apply hc
          have h2 := congrArg (fun t => t.2.1) ((stdRegEquiv n m).apply_symm_apply (data, c, flag))
          have h1 : (stdRegEquiv n m z).2.1 = c := by rw [heq]; exact h2
          exact h1.symm
        simp [hne]
      · simp
    · simp only [hcond, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun c _ => ?_
      have hne : z ≠ (stdRegEquiv n m).symm (data, c, flag) := by
        intro heq
        apply hcond
        have h2 := (stdRegEquiv n m).apply_symm_apply (data, c, flag)
        rw [← heq] at h2
        exact ⟨congrArg Prod.fst h2, congrArg (fun t => t.2.2) h2⟩
      simp [hne]
  have hinner : (Circuit.eval (stdTransduceCircuitWith n m hn θ) (ket x₀)).ofLp y₁ =
      inner ℂ (Circuit.eval A (ket y₁))
        (Circuit.eval (stdSelectCircuit n m hn) (Circuit.eval A (ket x₀))) := by
    unfold stdTransduceCircuitWith
    rw [Circuit.eval_append, Circuit.eval_append]
    set v := Circuit.eval (stdSelectCircuit n m hn) (Circuit.eval A (ket x₀))
    have h1 : (Circuit.eval (circuitAdj A) v).ofLp y₁ =
        inner ℂ (ket y₁) (Circuit.eval (circuitAdj A) v) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      rw [Finset.sum_eq_single y₁]
      · simp [ket_apply]
      · intro z _ hz; simp [ket_apply, hz]
      · simp
    rw [h1]
    have h2 : Circuit.eval (circuitAdj A) v = (Circuit.eval A).symm v := by
      apply (Circuit.eval A).injective
      rw [LinearIsometryEquiv.apply_symm_apply]
      change unitaryEquiv (Circuit.matrix A) (unitaryEquiv (Circuit.matrix (circuitAdj A)) v) = v
      rw [← unitaryEquiv_mul, matrix_circuitAdj]
      have hmul1 : Circuit.matrix A * star (Circuit.matrix A) = 1 :=
        Subtype.ext (Matrix.mem_unitaryGroup_iff.mp (Circuit.matrix A).2)
      rw [hmul1]
      exact unitaryEquiv_one v
    rw [h2, ← (Circuit.eval A).inner_map_map (ket y₁) ((Circuit.eval A).symm v),
      LinearIsometryEquiv.apply_symm_apply]
  rw [hinner, hA_run d false, hA_run d' true, map_sum]
  have hsel : (∑ c : Fin m → Bool,
      Circuit.eval (stdSelectCircuit n m hn)
        ((prodAmplitude m θ c : ℂ) • ket ((stdRegEquiv n m).symm (d, c, false)))) =
      ∑ c : Fin m → Bool,
        (prodAmplitude m θ c : ℂ) •
          ket ((stdRegEquiv n m).symm (d, c,
            if h : (bigEndianEquiv m c).val < n then d ⟨_, h⟩ else false)) := by
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul, eval_stdSelectCircuit_ket]
    congr 2
    have hreg := (stdRegEquiv n m).apply_symm_apply (d, c, false)
    have hrc : (fun r : Fin m => (stdRegEquiv n m).symm (d, c, false) (stdCtrlEmb n m r)) = c :=
      congrArg (fun t => t.2.1) hreg
    have hrd : ∀ i : Fin n, (stdRegEquiv n m).symm (d, c, false) (stdDataEmb n m i) = d i :=
      fun i => congrFun (congrArg Prod.fst hreg) i
    have hrf : (stdRegEquiv n m).symm (d, c, false) (stdFlagWire n m) = false :=
      congrArg (fun t => t.2.2) hreg
    simp_rw [hrc, hrd, hrf, Bool.false_xor]
    apply (stdRegEquiv n m).injective
    rw [Equiv.apply_symm_apply]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext i
      have hne : stdDataEmb n m i ≠ stdFlagWire n m := by
        intro h; have hv := congrArg Fin.val h; simp at hv; omega
      change Function.update ((stdRegEquiv n m).symm (d, c, false)) (stdFlagWire n m) _
          (stdDataEmb n m i) = d i
      rw [Function.update_of_ne hne, hrd i]
    · funext r
      have hne : stdCtrlEmb n m r ≠ stdFlagWire n m := by
        intro h; have hv := congrArg Fin.val h; simp at hv; omega
      change Function.update ((stdRegEquiv n m).symm (d, c, false)) (stdFlagWire n m) _
          (stdCtrlEmb n m r) = c r
      rw [Function.update_of_ne hne, congrFun hrc r]
    · simp [stdRegEquiv]
  rw [hsel, inner_sum]
  simp_rw [sum_inner]
  have hterm : ∀ c : Fin m → Bool,
      (∑ c' : Fin m → Bool,
        inner ℂ ((prodAmplitude m θ c' : ℂ) • ket ((stdRegEquiv n m).symm (d', c', true)))
          ((prodAmplitude m θ c : ℂ) • ket ((stdRegEquiv n m).symm (d, c,
            if h : (bigEndianEquiv m c).val < n then d ⟨_, h⟩ else false)))) =
      if d' = d ∧ (if h : (bigEndianEquiv m c).val < n then d ⟨_, h⟩ else false) = true then
        ((prodAmplitude m θ c ^ 2 : ℝ) : ℂ)
      else 0 := by
    intro c
    rw [Finset.sum_eq_single c]
    · rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      have hket_in : ∀ p q : Fin (n + m + 1) → Bool,
          inner ℂ (ket p) (ket q) = if p = q then (1 : ℂ) else 0 := by
        intro p q
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        rw [Finset.sum_eq_single p]
        · simp [ket_apply]
        · intro z _ hz; simp [ket_apply, hz]
        · simp
      rw [hket_in]
      have hiff : ((stdRegEquiv n m).symm (d', c, true) =
          (stdRegEquiv n m).symm (d, c,
            if h : (bigEndianEquiv m c).val < n then d ⟨_, h⟩ else false)) ↔
          (d' = d ∧ (if h : (bigEndianEquiv m c).val < n then d ⟨_, h⟩ else false) = true) := by
        rw [(stdRegEquiv n m).symm.injective.eq_iff]
        constructor
        · intro h
          exact ⟨(Prod.mk.inj h).1, (Prod.mk.inj (Prod.mk.inj h).2).2.symm⟩
        · rintro ⟨h1, h2⟩
          exact Prod.ext h1 (Prod.ext rfl h2.symm)
      rw [if_congr hiff rfl rfl]
      by_cases hc : d' = d ∧
          (if h : (bigEndianEquiv m c).val < n then d ⟨_, h⟩ else false) = true
      · simp only [eq_true hc, ↓reduceIte, mul_one, ← Complex.ofReal_mul, sq]
      · simp only [eq_false hc, ↓reduceIte, mul_zero]
    · intro c' _ hc'
      rw [inner_smul_left, inner_smul_right]
      have hne : (stdRegEquiv n m).symm (d', c', true) ≠
          (stdRegEquiv n m).symm (d, c,
            if h : (bigEndianEquiv m c).val < n then d ⟨_, h⟩ else false) := by
        intro h
        have h' := (stdRegEquiv n m).symm.injective h
        exact hc' (congrArg (fun t => t.2.1) h')
      have h0 : inner ℂ (ket ((stdRegEquiv n m).symm (d', c', true)))
          (ket ((stdRegEquiv n m).symm (d, c,
            if h : (bigEndianEquiv m c).val < n then d ⟨_, h⟩ else false))) = 0 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        refine Finset.sum_eq_zero fun z _ => ?_
        by_cases hz : z = (stdRegEquiv n m).symm (d', c', true)
        · subst hz; simp [ket_apply, hne]
        · simp [ket_apply, hz]
      simp [h0]
    · simp
  simp_rw [hterm]
  by_cases hdd : d' = d
  · simp only [hdd, true_and, ↓reduceIte]
    rw [Complex.ofReal_sum]
    have hbij : (∑ c : Fin m → Bool,
        if (if h : (bigEndianEquiv m c).val < n then d ⟨_, h⟩ else false) = true then
          ((prodAmplitude m θ c ^ 2 : ℝ) : ℂ)
        else 0) =
        ∑ k : Fin (2 ^ m),
          if (if h : k.val < n then d ⟨k.val, h⟩ else false) = true then
            ((prodAmplitude m θ ((bigEndianEquiv m).symm k) ^ 2 : ℝ) : ℂ)
          else 0 := by
      refine Fintype.sum_equiv (bigEndianEquiv m) _ _ fun c => ?_
      simp
    rw [hbij]
    have hsub : (∑ k : Fin (2 ^ m),
        if (if h : k.val < n then d ⟨k.val, h⟩ else false) = true then
          ((prodAmplitude m θ ((bigEndianEquiv m).symm k) ^ 2 : ℝ) : ℂ)
        else 0) =
        ∑ k ∈ Finset.univ.map (Fin.castLEEmb hn),
          if (if h : k.val < n then d ⟨k.val, h⟩ else false) = true then
            ((prodAmplitude m θ ((bigEndianEquiv m).symm k) ^ 2 : ℝ) : ℂ)
          else 0 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
      have hk_ge : ¬ k.val < n := by
        intro hlt
        apply hk
        rw [Finset.mem_map]
        exact ⟨⟨k.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      simp [hk_ge]
    rw [hsub, Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.castLEEmb_apply, Fin.val_castLE, i.isLt, ↓reduceDIte]
    split_ifs <;> rfl
  · simp [hdd]

/-- Exact `(Control = 0^m, Flag = 1)` amplitude of `stdTransduceCircuit n m hn` on `|d, 0^m, 0⟩`:
equals `binaryValue d / lcuNormConst (2 ^ m)` when `d' = d` and `0` otherwise. -/
theorem eval_stdTransduceCircuit_flag_apply (n m : ℕ) (hn : n ≤ 2 ^ m)
    (d d' : Fin n → Bool) :
    (Circuit.eval (stdTransduceCircuit n m hn)
      (ket ((stdRegEquiv n m).symm (d, fun _ => false, false)))).ofLp
      ((stdRegEquiv n m).symm (d', fun _ => false, true)) =
      if d' = d then ((binaryValue d / lcuNormConst (2 ^ m) : ℝ) : ℂ) else 0 := by
  unfold stdTransduceCircuit
  rw [eval_stdTransduceCircuitWith_flag_apply]
  split_ifs with hdd
  · congr 1
    have h2m_pos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
    have ha_pos : 0 < lcuNormConst (2 ^ m) := lcuNormConst_pos h2m_pos
    have hterm : ∀ i : Fin n,
        (if d i then
          prodAmplitude m (stdAngle m)
            ((bigEndianEquiv m).symm ⟨i.val, lt_of_lt_of_le i.isLt hn⟩) ^ 2
        else 0) =
        (if d i then bitWeight i.val else 0) / lcuNormConst (2 ^ m) := by
      intro i
      split_ifs
      · rw [prodAmplitude_stdAngle, Equiv.apply_symm_apply, mul_pow, inv_pow,
          Real.sq_sqrt (le_of_lt ha_pos), Real.sq_sqrt (le_of_lt (bitWeight_pos _)),
          inv_mul_eq_div]
      · simp
    simp_rw [hterm, ← Finset.sum_div, ← binaryValue_eq_sum]
  · rfl

/-! ### Full Standard-LCU State Evolution (Section 2, Eq. 4) -/

/-- The Standard-LCU full unitary on `Fin d × (Fin (n + m + 1) → Bool)`: acts as the identity on
the index register `|j⟩` and applies `stdTransduceCircuit n m hn` on Data, Control, and Flag. -/
noncomputable def stdFullUnitary (d n m : ℕ) (hn : n ≤ 2 ^ m) :
    unitaryGroup (Fin d × (Fin (n + m + 1) → Bool)) ℂ :=
  ⟨(1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (Circuit.matrix (stdTransduceCircuit n m hn) : Matrix _ _ ℂ),
    kronecker_mem_unitary (one_mem _) (Circuit.matrix (stdTransduceCircuit n m hn)).2⟩

/-- Input state to the Standard-LCU circuit in Eq. (4):
`(1 / √d) ∑_{j=0}^{d-1} |j⟩ |x_j⟩ |0^m⟩ |0⟩`. -/
noncomputable def stdInputState {d n : ℕ} (m : ℕ) (x : Fin d → Fin n → Bool) :
    EuclideanSpace ℂ (Fin d × (Fin (n + m + 1) → Bool)) :=
  (((Real.sqrt d)⁻¹ : ℝ) : ℂ) •
    ∑ j : Fin d, ket (j, (stdRegEquiv n m).symm (x j, fun _ => false, false))

/-- The ideal good-branch component of Eq. (4):
`(1 / √d) ∑_{j=0}^{d-1} (x_j / a) |j⟩ |x_j⟩ |0^m⟩ |1⟩`
`= (‖x‖₂ / (a √d)) ∑_{j=0}^{d-1} (x_j / ‖x‖₂) |j⟩ |x_j⟩ |0^m⟩ |1⟩`. -/
noncomputable def stdGoodComponent {d n : ℕ} (m : ℕ) (x : Fin d → Fin n → Bool) :
    EuclideanSpace ℂ (Fin d × (Fin (n + m + 1) → Bool)) :=
  (((ampNorm x / (lcuNormConst (2 ^ m) * Real.sqrt d) : ℝ) : ℂ)) •
    ∑ j : Fin d,
      ((binaryValue (x j) / ampNorm x : ℝ) : ℂ) •
        ket (j, (stdRegEquiv n m).symm (x j, fun _ => false, true))

/-- The success-outcome basis set `{ (j, z) | Control(z) = 0^m ∧ Flag(z) = 1 }` for Eq. (4). -/
def stdGoodSet (d n m : ℕ) : Finset (Fin d × (Fin (n + m + 1) → Bool)) :=
  Finset.univ.filter fun p =>
    (stdRegEquiv n m p.2).2.1 = (fun _ => false) ∧ (stdRegEquiv n m p.2).2.2 = true

/-- Normalization of `stdInputState m x` when `0 < d`. -/
theorem norm_stdInputState {d n : ℕ} (m : ℕ) (hd : 0 < d) (x : Fin d → Fin n → Bool) :
    ‖stdInputState m x‖ = 1 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsq : ‖stdInputState m x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [stdInputState, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul,
      ket_apply]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ j : Fin d, ∑ z : Fin (n + m + 1) → Bool,
        ‖(((Real.sqrt d)⁻¹ : ℝ) : ℂ) *
          ∑ j' : Fin d,
            if (j, z) = (j', (stdRegEquiv n m).symm (x j', fun _ => false, false))
            then (1 : ℂ) else 0‖ ^ 2 = (d : ℝ)⁻¹ := by
      intro j
      rw [Finset.sum_eq_single ((stdRegEquiv n m).symm (x j, fun _ => false, false))]
      · have h1 : (∑ j' : Fin d,
            if (j, (stdRegEquiv n m).symm (x j, fun _ => false, false)) =
                (j', (stdRegEquiv n m).symm (x j', fun _ => false, false))
            then (1 : ℂ) else 0) = 1 := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro j' _ hj'; simp [Ne.symm hj']
          · simp
        rw [h1, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
          Real.sq_sqrt (le_of_lt hd_pos)]
      · intro z _ hz
        have h0 : (∑ j' : Fin d,
            if (j, z) = (j', (stdRegEquiv n m).symm (x j', fun _ => false, false))
            then (1 : ℂ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun j' _ => ?_
          by_cases hjj : j = j'
          · subst hjj; simp [hz]
          · simp [hjj]
        rw [h0, mul_zero, norm_zero, zero_pow (by norm_num)]
      · simp
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (ne_of_gt hd_pos)
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)

/-- **Coordinate projection of the Standard-LCU output onto `Control = 0^m, Flag = 1`**:
for every `(j, d')`, the amplitude of `|j, d', 0^m, 1⟩` is `x_j / (a √d)` when `d' = x_j`
and `0` otherwise. -/
theorem stdFullUnitary_apply_good {d n m : ℕ} (hn : n ≤ 2 ^ m) (x : Fin d → Fin n → Bool)
    (j : Fin d) (d' : Fin n → Bool) :
    (unitaryEquiv (stdFullUnitary d n m hn) (stdInputState m x)).ofLp
      (j, (stdRegEquiv n m).symm (d', fun _ => false, true)) =
      if d' = x j then
        ((binaryValue (x j) / (lcuNormConst (2 ^ m) * Real.sqrt d) : ℝ) : ℂ)
      else 0 := by
  unfold stdInputState
  rw [map_smul, map_sum]
  simp only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
  have hact : ∀ j' : Fin d,
      (unitaryEquiv (stdFullUnitary d n m hn)
        (ket (j', (stdRegEquiv n m).symm (x j', fun _ => false, false)))).ofLp
        (j, (stdRegEquiv n m).symm (d', fun _ => false, true)) =
      if j = j' then
        (Circuit.eval (stdTransduceCircuit n m hn)
          (ket ((stdRegEquiv n m).symm (x j', fun _ => false, false)))).ofLp
          ((stdRegEquiv n m).symm (d', fun _ => false, true))
      else 0 := by
    intro j'
    rw [unitaryEquiv_apply, mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single j']
    · rw [Finset.sum_eq_single ((stdRegEquiv n m).symm (x j', fun _ => false, false))]
      · simp only [stdFullUnitary, kroneckerMap_apply, Matrix.one_apply, ket_apply, ↓reduceIte,
          mul_one, Circuit.eval_ket_apply]
        split_ifs <;> simp
      · intro z _ hz; simp [ket_apply, hz]
      · simp
    · intro k _ hk
      refine Finset.sum_eq_zero fun z _ => ?_
      simp [ket_apply, hk]
    · simp
  simp_rw [hact]
  rw [Finset.sum_eq_single j]
  · simp only [↓reduceIte, eval_stdTransduceCircuit_flag_apply]
    split_ifs
    · rw [← Complex.ofReal_mul]
      congr 1
      ring
    · simp
  · intro j' _ hj'; simp [Ne.symm hj']
  · simp

/-- **Eq. (4) of `arXiv:2105.06230`** (Standard-LCU state evolution):
for any `n ≤ 2 ^ m` and nonzero amplitude vector `x`, the Standard-LCU circuit transforms
`stdInputState m x` into `stdGoodComponent m x + ω_perp`, where `ω_perp` vanishes identically
on `Control = 0^m, Flag = 1` (hence is orthogonal to every state in `stdGoodSet d n m`). -/
theorem stdLCU_state_evolution {d n m : ℕ} (hn : n ≤ 2 ^ m)
    (x : Fin d → Fin n → Bool) (hx : ampNorm x ≠ 0) :
    ∃ ω_perp : EuclideanSpace ℂ (Fin d × (Fin (n + m + 1) → Bool)),
      goodProj (stdGoodSet d n m) ω_perp = 0 ∧
      (∀ ψ : EuclideanSpace ℂ (Fin d × (Fin (n + m + 1) → Bool)),
        inner ℂ (goodProj (stdGoodSet d n m) ψ) ω_perp = 0) ∧
      unitaryEquiv (stdFullUnitary d n m hn) (stdInputState m x) =
        stdGoodComponent m x + ω_perp := by
  let out := unitaryEquiv (stdFullUnitary d n m hn) (stdInputState m x)
  have hproj : goodProj (stdGoodSet d n m) out = stdGoodComponent m x := by
    ext ⟨j, z⟩
    by_cases hmem : (j, z) ∈ stdGoodSet d n m
    · rw [goodProj_ofLp_mem hmem]
      have hmem' : (stdRegEquiv n m z).2.1 = (fun _ => false) ∧
          (stdRegEquiv n m z).2.2 = true := by
        simpa [stdGoodSet] using hmem
      have hz : z = (stdRegEquiv n m).symm ((stdRegEquiv n m z).1, fun _ => false, true) := by
        rw [Equiv.eq_symm_apply]
        exact Prod.ext rfl (Prod.ext hmem'.1 hmem'.2)
      rw [hz]
      change (unitaryEquiv (stdFullUnitary d n m hn) (stdInputState m x)).ofLp
        (j, (stdRegEquiv n m).symm ((stdRegEquiv n m z).1, fun _ => false, true)) = _
      rw [stdFullUnitary_apply_good]
      unfold stdGoodComponent
      simp only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, ket_apply]
      rw [Finset.sum_eq_single j]
      · simp only [Prod.mk.injEq, true_and, (stdRegEquiv n m).symm.injective.eq_iff,
          and_true]
        split_ifs
        · simp only [mul_one, ← Complex.ofReal_mul]
          congr 1
          field_simp [hx]
        · simp
      · intro j' _ hj'; simp [Ne.symm hj']
      · simp
    · rw [goodProj_ofLp_not_mem hmem]
      symm
      unfold stdGoodComponent
      simp only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, ket_apply]
      have h0 : (∑ j' : Fin d,
          ((binaryValue (x j') / ampNorm x : ℝ) : ℂ) *
            if (j, z) = (j', (stdRegEquiv n m).symm (x j', fun _ => false, true))
            then (1 : ℂ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun j' _ => ?_
        have hne : (j, z) ≠ (j', (stdRegEquiv n m).symm (x j', fun _ => false, true)) := by
          intro h
          apply hmem
          rw [h]
          simp [stdGoodSet]
        simp [hne]
      rw [h0, mul_zero]
  refine ⟨out - stdGoodComponent m x, ?_, ?_, (add_sub_cancel _ _).symm⟩
  · have hgg : goodProj (stdGoodSet d n m) (stdGoodComponent m x) = stdGoodComponent m x := by
      rw [← hproj, goodProj_idem]
    rw [map_sub, hproj, hgg, sub_self]
  · intro ψ
    have heq : out - stdGoodComponent m x = badProj (stdGoodSet d n m) out := by
      rw [← hproj]
      have hadd := goodProj_add_badProj (stdGoodSet d n m) out
      exact eq_sub_iff_add_eq'.mpr hadd |>.symm
    rw [heq]
    exact inner_goodProj_badProj (stdGoodSet d n m) ψ out

/-- **Success probability of Standard-LCU (Section 2, Eq. 4)**:
measuring `(Control, Flag) = (0^m, 1)` succeeds with probability
`(‖x‖₂ / (a_m √d))²`, where `a_m = (2^{2^m} - 1) / 2^{2^m}` (equal to `a = (2^n - 1) / 2^n`
when `n = 2 ^ m`). -/
theorem stdLCU_success_prob {d n m : ℕ} (hn : n ≤ 2 ^ m) (x : Fin d → Fin n → Bool) :
    measureProb (unitaryEquiv (stdFullUnitary d n m hn) (stdInputState m x))
      (stdGoodSet d n m) =
      (ampNorm x / (lcuNormConst (2 ^ m) * Real.sqrt d)) ^ 2 := by
  have h2m_pos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
  have ha_pos : 0 < lcuNormConst (2 ^ m) := lcuNormConst_pos h2m_pos
  unfold measureProb
  have hsum : (∑ p ∈ stdGoodSet d n m,
      ‖(unitaryEquiv (stdFullUnitary d n m hn) (stdInputState m x)).ofLp p‖ ^ 2) =
      ∑ j : Fin d, ∑ d' : Fin n → Bool,
        ‖(unitaryEquiv (stdFullUnitary d n m hn) (stdInputState m x)).ofLp
          (j, (stdRegEquiv n m).symm (d', fun _ => false, true))‖ ^ 2 := by
    let e : (Fin d × (Fin n → Bool)) ↪ Fin d × (Fin (n + m + 1) → Bool) :=
      ⟨fun p => (p.1, (stdRegEquiv n m).symm (p.2, fun _ => false, true)), by
        intro a b hab
        dsimp only at hab
        have h1 : a.1 = b.1 := (Prod.mk.inj hab).1
        have h2 := (stdRegEquiv n m).symm.injective (Prod.mk.inj hab).2
        exact Prod.ext h1 (congrArg Prod.fst h2)⟩
    have hmap : Finset.univ.map e = stdGoodSet d n m := by
      ext ⟨j, z⟩
      simp only [Finset.mem_map, Finset.mem_univ, true_and, stdGoodSet, Finset.mem_filter, e]
      constructor
      · rintro ⟨⟨j', d'⟩, h⟩
        have hz : z = (stdRegEquiv n m).symm (d', fun _ => false, true) :=
          (congrArg Prod.snd h).symm
        rw [hz]
        simp
      · rintro ⟨hc, hf⟩
        refine ⟨(j, (stdRegEquiv n m z).1), Prod.ext rfl ?_⟩
        change (stdRegEquiv n m).symm ((stdRegEquiv n m z).1, fun _ => false, true) = z
        rw [Equiv.symm_apply_eq]
        exact Prod.ext rfl (Prod.ext hc.symm hf.symm)
    rw [← hmap, Finset.sum_map, Fintype.sum_prod_type]
    rfl
  rw [hsum]
  simp_rw [stdFullUnitary_apply_good]
  have hinner : ∀ j : Fin d,
      (∑ d' : Fin n → Bool,
        ‖if d' = x j then
          ((binaryValue (x j) / (lcuNormConst (2 ^ m) * Real.sqrt d) : ℝ) : ℂ)
        else 0‖ ^ 2) =
      (binaryValue (x j) / (lcuNormConst (2 ^ m) * Real.sqrt d)) ^ 2 := by
    intro j
    rw [Finset.sum_eq_single (x j)]
    · simp only [↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · intro d' _ hd'; simp [hd']
    · simp
  simp_rw [hinner, div_pow, ← Finset.sum_div, ← ampNorm_sq]

/-- **Success-probability boost from `a < 1` (Section 2)**:
because `0 < lcuNormConst (2 ^ m) < 1`, Standard-LCU strictly increases the single-shot
success probability above `(‖x‖₂ / √d)²` whenever `0 < d` and `ampNorm x ≠ 0`. -/
theorem stdLCU_success_prob_boost {d n m : ℕ} (hn : n ≤ 2 ^ m) (hd : 0 < d)
    (x : Fin d → Fin n → Bool) (hx : ampNorm x ≠ 0) :
    (ampNorm x / Real.sqrt d) ^ 2 <
      measureProb (unitaryEquiv (stdFullUnitary d n m hn) (stdInputState m x))
        (stdGoodSet d n m) := by
  rw [stdLCU_success_prob]
  have h2m_pos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
  have ha_pos : 0 < lcuNormConst (2 ^ m) := lcuNormConst_pos h2m_pos
  have ha_lt1 : lcuNormConst (2 ^ m) < 1 := lcuNormConst_lt_one (2 ^ m)
  have hx_pos : 0 < ampNorm x := lt_of_le_of_ne (ampNorm_nonneg x) (Ne.symm hx)
  have hd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have hlt : ampNorm x / Real.sqrt d < ampNorm x / (lcuNormConst (2 ^ m) * Real.sqrt d) := by
    have hmul : lcuNormConst (2 ^ m) * Real.sqrt d < Real.sqrt d := by nlinarith
    exact div_lt_div_of_pos_left hx_pos (by positivity) hmul
  exact pow_lt_pow_left₀ hlt (by positivity) (by norm_num)

/-- **Post-measurement Data reset (Section 2)**: after projecting onto `(Control = 0^m, Flag = 1)`,
normalizing, and re-applying the oracle `dataOracle x` to reset the Data register, the
`(Index, Data)` register is in the exact product state `|target⟩ ⊗ |0^n⟩`. -/
theorem stdLCU_postMeasure_uncompute {d n m : ℕ} (hn : n ≤ 2 ^ m) (hd : 0 < d)
    (x : Fin d → Fin n → Bool) (hx : ampNorm x ≠ 0) :
    let out := unitaryEquiv (stdFullUnitary d n m hn) (stdInputState m x)
    let cond : EuclideanSpace ℂ (Fin d × (Fin n → Bool)) :=
      WithLp.toLp 2 fun p =>
        out.ofLp (p.1, (stdRegEquiv n m).symm (p.2, fun _ => false, true))
    unitaryEquiv (dataOracle x) (((‖cond‖⁻¹ : ℝ) : ℂ) • cond) =
      prodState (targetState x) (ket (fun _ : Fin n => false)) := by
  intro out cond
  have h2m_pos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
  have ha_pos : 0 < lcuNormConst (2 ^ m) := lcuNormConst_pos h2m_pos
  have hd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have hx_pos : 0 < ampNorm x := lt_of_le_of_ne (ampNorm_nonneg x) (Ne.symm hx)
  have hcond_eq : cond =
      ∑ j : Fin d,
        ((binaryValue (x j) / (lcuNormConst (2 ^ m) * Real.sqrt d) : ℝ) : ℂ) • ket (j, x j) := by
    ext ⟨j, y⟩
    simp only [cond, out, stdFullUnitary_apply_good, WithLp.ofLp_sum, Finset.sum_apply,
      PiLp.smul_apply, smul_eq_mul, ket_apply]
    rw [Finset.sum_eq_single j]
    · simp only [Prod.mk.injEq, true_and]
      split_ifs <;> simp
    · intro j' _ hj'; simp [Ne.symm hj']
    · simp
  have hnorm : ‖cond‖ = ampNorm x / (lcuNormConst (2 ^ m) * Real.sqrt d) := by
    have hsq : ‖cond‖ ^ 2 = (ampNorm x / (lcuNormConst (2 ^ m) * Real.sqrt d)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      simp_rw [show ∀ j y, (cond.ofLp (j, y)) =
          if y = x j then ((binaryValue (x j) / (lcuNormConst (2 ^ m) * Real.sqrt d) : ℝ) : ℂ)
          else 0 from fun j y => stdFullUnitary_apply_good hn x j y]
      have hinner : ∀ j : Fin d, (∑ y : Fin n → Bool,
          ‖if y = x j then ((binaryValue (x j) / (lcuNormConst (2 ^ m) * Real.sqrt d) : ℝ) : ℂ)
            else 0‖ ^ 2) = (binaryValue (x j) / (lcuNormConst (2 ^ m) * Real.sqrt d)) ^ 2 := by
        intro j
        rw [Finset.sum_eq_single (x j)]
        · simp only [↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        · intro y _ hy; simp [hy]
        · simp
      simp_rw [hinner, div_pow, ← Finset.sum_div, ← ampNorm_sq]
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  rw [map_smul, hnorm, hcond_eq, dataOracle_uncompute_sum, ← prodState_smul_left]
  congr 1
  ext j
  simp only [PiLp.smul_apply, smul_eq_mul, targetState_apply, ← Complex.ofReal_mul]
  congr 1
  have hden : lcuNormConst (2 ^ m) * Real.sqrt d ≠ 0 := by positivity
  field_simp [hx, hden]

/-- **Amplitude amplification for Standard-LCU (Section 2)**:
with `r = ⌊π / (4 * arcsin(‖x‖₂ / (a_m √d)))⌋₊` rounds, `r ≤ π a_m √d / (4 ‖x‖₂)`
(`O(a √d / ‖x‖₂)` rounds) and the amplified success probability is at least
`1 - (‖x‖₂ / (a_m √d))²`. -/
theorem stdLCU_ampAmp {d n m : ℕ} (hn : n ≤ 2 ^ m) (hd : 0 < d)
    (x : Fin d → Fin n → Bool) (hx : ampNorm x ≠ 0) :
    let 𝒜 := unitaryEquiv (stdFullUnitary d n m hn)
    let ψ₀ := stdInputState m x
    let S := stdGoodSet d n m
    let p := (ampNorm x / (lcuNormConst (2 ^ m) * Real.sqrt d)) ^ 2
    let r := ⌊π / (4 * ampAmpAngle p)⌋₊
    (r : ℝ) ≤ π * (lcuNormConst (2 ^ m) * Real.sqrt d) / (4 * ampNorm x) ∧
    1 - p ≤ measureProb (((ampAmpIter 𝒜 ψ₀ (norm_stdInputState m hd x) S) ^ r) (𝒜 ψ₀)) S := by
  intro 𝒜 ψ₀ S p r
  have h2m_pos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
  have ha_pos : 0 < lcuNormConst (2 ^ m) := lcuNormConst_pos h2m_pos
  have hd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have hx_pos : 0 < ampNorm x := lt_of_le_of_ne (ampNorm_nonneg x) (Ne.symm hx)
  have hp_eq : measureProb (𝒜 ψ₀) S = p := stdLCU_success_prob hn x
  have hp_pos : 0 < measureProb (𝒜 ψ₀) S := by
    rw [hp_eq]
    positivity
  have hopt := ampAmp_optimal_rounds 𝒜 ψ₀ (norm_stdInputState m hd x) S hp_pos
  rw [hp_eq] at hopt
  refine ⟨?_, hopt.2⟩
  have hsqrt : Real.sqrt p = ampNorm x / (lcuNormConst (2 ^ m) * Real.sqrt d) :=
    Real.sqrt_sq (by positivity)
  have hr := hopt.1
  rw [hsqrt] at hr
  calc (r : ℝ) ≤ π / (4 * (ampNorm x / (lcuNormConst (2 ^ m) * Real.sqrt d))) := hr
    _ = π * (lcuNormConst (2 ^ m) * Real.sqrt d) / (4 * ampNorm x) := by
      have hden : lcuNormConst (2 ^ m) * Real.sqrt d ≠ 0 := by positivity
      field_simp [hx, hden]

end Papers.arxiv_2105_06230
