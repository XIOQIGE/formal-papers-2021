module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Andrews, Michael A. Forbes, "Ideals,
   Determinants, and Straightening: Proving and Using Lower Bounds for Polynomial Ideals",
   arXiv:2112.00792, https://arxiv.org/abs/2112.00792, DOI:
   https://doi.org/10.1145/3519935.3520025. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_00792.LowDepthDetLB
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recursive Hitting Set Generators for Low-Depth Border Circuits

This module formalizes **Theorem `thm:small depth hsg`** (Andrews–Forbes §6.2):
* `iterSeedLen`, `iterMatrixGen`, `iterMatrixGenSPCircuit`: the explicit `k`-step recursive matrix
  generator and its multi-output `ΣΠ` circuit realization.
* `iterMatrixGen_isHomogeneous`, `iterSeedLen_le`, `size_iterMatrixGenSPCircuit_le`,
  `exists_iterMatrixGen_arithCircuit`: degree, seed-length, `ΣΠ` circuit complexity, and fast
  rectangular matrix-multiplication arithmetic circuit complexity bounds.
* `small_depth_hsg` (**Theorem `thm:small depth hsg`**): over any characteristic-zero field, for
  fixed `k ≥ 1` and `Δ(n) = o(log log log n)`, `iterMatrixGen` yields an explicit hitting set
  generator for `borderSPCircuitClass F n s (Δ n)` satisfying all four claimed properties.
-/

public section

namespace Papers.arxiv_2112_00792

open MvPolynomial Cslib.Circuits Cslib.Circuits.Arithmetic
open scoped LaurentSeries

section RecursiveHSG

/-- Explicit `k`-step recursive matrix generator seed length for rank tuple `rs : Fin k → ℕ`
(with `rs 0` at the outermost layer and `rs (k - 1)` at the innermost layer). -/
@[expose] def iterSeedLen (n : ℕ) : ∀ {k : ℕ}, (Fin k → ℕ) → ℕ
  | 0, _ => n
  | _ + 1, rs =>
    let m := iterSeedLen n (fun j => rs j.castSucc)
    2 * ceilSqrt m * rs (Fin.last _)

/-- Polynomial map of the `k`-step recursive matrix generator. -/
@[expose] noncomputable def iterMatrixGen (F : Type*) [CommRing F] (n : ℕ) :
    ∀ {k : ℕ} (rs : Fin k → ℕ), Fin n → MvPolynomial (Fin (iterSeedLen n rs)) F
  | 0, _ => X
  | _ + 1, rs =>
    let m := iterSeedLen n (fun j => rs j.castSucc)
    let gPrev := iterMatrixGen F n (fun j => rs j.castSucc)
    let step := rectMatMulGen F (ceilSqrt m) (rs (Fin.last _)) m (le_ceilSqrt_sq m)
    fun o => aeval step (gPrev o)

/-- Multi-output `ΣΠ` circuit computing `iterMatrixGen F n rs`. -/
def iterMatrixGenSPCircuit (F : Type*) [CommRing F] (n : ℕ) :
    ∀ {k : ℕ} (rs : Fin k → ℕ), Circuit (sigmaPiSignature F) (iterSeedLen n rs) n
  | 0, _ => Circuit.wiring (sigmaPiSignature F) id
  | _ + 1, rs =>
    let m := iterSeedLen n (fun j => rs j.castSucc)
    let cPrev := iterMatrixGenSPCircuit F n (fun j => rs j.castSucc)
    let cStep := matrixGenSPCircuit F (ceilSqrt m) (rs (Fin.last _)) m (le_ceilSqrt_sq m)
    cPrev.comp cStep

theorem eval_iterMatrixGenSPCircuit (F : Type*) [CommRing F] (n : ℕ) :
    ∀ {k : ℕ} (rs : Fin k → ℕ) (o : Fin n),
      (iterMatrixGenSPCircuit F n rs).eval (sigmaPiInterpretationWith F MvPolynomial.C) X o =
        iterMatrixGen F n rs o
  | 0, _, o => rfl
  | k + 1, rs, o => by
    set m := iterSeedLen n (fun j => rs j.castSucc)
    set cPrev := iterMatrixGenSPCircuit F n (fun j => rs j.castSucc)
    set cStep := matrixGenSPCircuit F (ceilSqrt m) (rs (Fin.last k)) m (le_ceilSqrt_sq m)
    set step := rectMatMulGen F (ceilSqrt m) (rs (Fin.last k)) m (le_ceilSqrt_sq m)
    change (cPrev.comp cStep).eval (sigmaPiInterpretationWith F MvPolynomial.C) X o =
      aeval step (iterMatrixGen F n (fun j => rs j.castSucc) o)
    rw [Circuit.eval_comp]
    have hstep : cStep.eval (sigmaPiInterpretationWith F MvPolynomial.C) X = step :=
      funext fun u =>
        eval_matrixGenSPCircuit F (ceilSqrt m) (rs (Fin.last k)) m (le_ceilSqrt_sq m) u
    rw [hstep]
    have hpres : ∀ (op : SigmaPiOp F) (args : Fin op.arity → MvPolynomial (Fin m) F),
        aeval step (sigmaPiInterpretationWith F MvPolynomial.C op args) =
          sigmaPiInterpretationWith F MvPolynomial.C op (fun a => aeval step (args a)) := by
      intro op args
      cases op with
      | add _ d => simp [sigmaPiInterpretationWith, map_sum, map_mul, MvPolynomial.algebraMap_eq]
      | mul _ => simp [sigmaPiInterpretationWith, map_prod]
      | const a => simp [sigmaPiInterpretationWith, MvPolynomial.algebraMap_eq]
    have hmap := congrFun (cPrev.map_eval ⟨aeval step, hpres⟩ X) o
    have hX : (aeval step ∘ (X : Fin m → MvPolynomial (Fin m) F)) = step := by
      funext u; simp
    rw [hX] at hmap
    rw [← hmap]
    exact congrArg (aeval step) (eval_iterMatrixGenSPCircuit F n (fun j => rs j.castSucc) o)

theorem depthWith_iterMatrixGenSPCircuit_le (F : Type*) [CommRing F] (n : ℕ) :
    ∀ {k : ℕ} (rs : Fin k → ℕ),
      (iterMatrixGenSPCircuit F n rs).depthWith SigmaPiOp.mulCost ≤ k
  | 0, _ => by
    refine (Circuit.depthWith_le_iff _ _).2 fun _ => le_rfl
  | k + 1, rs => by
    set m := iterSeedLen n (fun j => rs j.castSucc)
    set cPrev := iterMatrixGenSPCircuit F n (fun j => rs j.castSucc)
    set cStep := matrixGenSPCircuit F (ceilSqrt m) (rs (Fin.last k)) m (le_ceilSqrt_sq m)
    change (cPrev.comp cStep).depthWith SigmaPiOp.mulCost ≤ k + 1
    exact (Circuit.depthWith_comp_le SigmaPiOp.mulCost cPrev cStep).trans
      (Nat.add_le_add (depthWith_iterMatrixGenSPCircuit_le F n _)
        (depthWith_matrixGenSPCircuit_le F (ceilSqrt m) (rs (Fin.last k)) m (le_ceilSqrt_sq m)))

theorem isSimpleMulti_iterMatrixGenSPCircuit (F : Type*) [CommRing F] (n : ℕ) :
    ∀ {k : ℕ} (rs : Fin k → ℕ),
      IsSimpleMulti (iterMatrixGenSPCircuit F n rs) ∧
        HasFanInTwoMul (iterMatrixGenSPCircuit F n rs) ∧
        Function.Injective (iterMatrixGenSPCircuit F n rs).outputs
  | 0, _ =>
    ⟨fun k => Fin.elim0 k, fun k => Fin.elim0 k, fun _ _ h => Wire.input.inj h⟩
  | k + 1, rs => by
    obtain ⟨hs, hf, ho⟩ := isSimpleMulti_iterMatrixGenSPCircuit F n (fun j => rs j.castSucc)
    refine ⟨isSimpleMulti_comp hs (isSimpleMulti_matrixGenSPCircuit F _ _ _ _)
        (outputs_injective_matrixGenSPCircuit F _ _ _ _),
      hasFanInTwoMul_comp hf (hasFanInTwoMul_matrixGenSPCircuit F _ _ _ _),
      outputs_injective_comp ho (outputs_injective_matrixGenSPCircuit F _ _ _ _)⟩

theorem size_iterMatrixGenSPCircuit_succ (F : Type*) [CommRing F] (n : ℕ) {k : ℕ}
    (rs : Fin (k + 1) → ℕ) :
    (iterMatrixGenSPCircuit F n rs).size =
      iterSeedLen n (fun j => rs j.castSucc) * (rs (Fin.last k) + 1) +
        (iterMatrixGenSPCircuit F n (fun j => rs j.castSucc)).size := by
  set m := iterSeedLen n (fun j => rs j.castSucc)
  set cPrev := iterMatrixGenSPCircuit F n (fun j => rs j.castSucc)
  set cStep := matrixGenSPCircuit F (ceilSqrt m) (rs (Fin.last k)) m (le_ceilSqrt_sq m)
  change (cPrev.comp cStep).size = m * (rs (Fin.last k) + 1) + cPrev.size
  rw [Circuit.size_comp, size_matrixGenSPCircuit]

/-- Every coordinate of `iterMatrixGen F n rs` is homogeneous of degree `2 ^ k`. -/
theorem iterMatrixGen_isHomogeneous (F : Type*) [CommRing F] (n : ℕ) :
    ∀ {k : ℕ} (rs : Fin k → ℕ) (o : Fin n),
      (iterMatrixGen F n rs o).IsHomogeneous (2 ^ k)
  | 0, _, o => by
    change (X o : MvPolynomial (Fin n) F).IsHomogeneous 1
    exact MvPolynomial.isHomogeneous_X F o
  | k + 1, rs, o => by
    have hhom := iterMatrixGen_isHomogeneous F n (fun j => rs j.castSucc) o
    set m := iterSeedLen n (fun j => rs j.castSucc)
    set M := ceilSqrt m
    set r := rs (Fin.last k)
    set step := rectMatMulGen F M r m (le_ceilSqrt_sq m)
    change (aeval step (iterMatrixGen F n (fun j => rs j.castSucc) o)).IsHomogeneous (2 ^ (k + 1))
    rw [(iterMatrixGen F n (fun j => rs j.castSucc) o).as_sum, map_sum]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun e he => ?_
    rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
    have hdeg_e : e.sum (fun _ d => d) = 2 ^ k := by
      simpa [Finsupp.weight_apply, Finsupp.sum] using hhom (MvPolynomial.mem_support_iff.1 he)
    have hprod : (∏ u ∈ e.support, step u ^ e u).IsHomogeneous (2 ^ (k + 1)) := by
      have hsum_deg : ∑ u ∈ e.support, 2 * e u = 2 ^ (k + 1) := by
        rw [← Finset.mul_sum, show ∑ u ∈ e.support, e u = e.sum (fun _ d => d) from rfl,
          hdeg_e, pow_succ']
      rw [← hsum_deg]
      refine MvPolynomial.IsHomogeneous.prod _ _ _ fun u _ => ?_
      simpa [mul_comm] using (rectMatMulGen_isHomogeneous F M r m (le_ceilSqrt_sq m) u).pow (e u)
    have hC : (C ((iterMatrixGen F n (fun j => rs j.castSucc) o).coeff e) :
        MvPolynomial (Fin (2 * M * r)) F).IsHomogeneous 0 := MvPolynomial.isHomogeneous_C _ _
    simpa only [zero_add] using hC.mul hprod

/-- Positivity of `iterSeedLen` when `1 ≤ n` and every rank is `≥ 1`. -/
theorem one_le_iterSeedLen {n : ℕ} (hn : 1 ≤ n) :
    ∀ {k : ℕ} {rs : Fin k → ℕ}, (∀ j, 1 ≤ rs j) → 1 ≤ iterSeedLen n rs
  | 0, _, _ => hn
  | k + 1, rs, hrs => by
    have hm := one_le_iterSeedLen hn (fun j => hrs j.castSucc)
    have hM : 1 ≤ ceilSqrt (iterSeedLen n (fun j => rs j.castSucc)) := by
      simp only [ceilSqrt_def]
      split_ifs with h0
      · omega
      · omega
    have hr := hrs (Fin.last k)
    change 1 ≤ 2 * ceilSqrt _ * rs (Fin.last k)
    nlinarith

/-- Uniform seed-length bound: if `1 ≤ n` and `1 ≤ rs j ≤ R` for all `j`, then
`iterSeedLen n rs ≤ (4 * R) ^ 2 * n ^ (1 / 2^k)`. -/
theorem iterSeedLen_le {n R : ℕ} (hn : 1 ≤ n) (hR : 1 ≤ R) :
    ∀ {k : ℕ} {rs : Fin k → ℕ}, (∀ j, 1 ≤ rs j) → (∀ j, rs j ≤ R) →
      (iterSeedLen n rs : ℝ) ≤ ((4 * R : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ (1 / (2 : ℝ) ^ k)
  | 0, _, _, _ => by
    simp only [iterSeedLen, pow_zero, div_one, Real.rpow_one]
    have h1 : (1 : ℝ) ≤ ((4 * R : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (4 * R : ℕ) := by exact_mod_cast (by omega : 1 ≤ 4 * R)
      nlinarith
    have hn0 : (0 : ℝ) ≤ n := by positivity
    nlinarith
  | k + 1, rs, hrs1, hrsR => by
    set m := iterSeedLen n (fun j => rs j.castSucc)
    have hm1 : 1 ≤ m := one_le_iterSeedLen hn (fun j => hrs1 j.castSucc)
    have ih := iterSeedLen_le hn hR (fun j => hrs1 j.castSucc) (fun j => hrsR j.castSucc)
    have hceil_le : (ceilSqrt m : ℝ) ≤ 2 * (m : ℝ) ^ ((1 : ℝ) / 2) := by
      have h1 : (ceilSqrt m : ℝ) ≤ (Nat.sqrt m : ℝ) + 1 := by
        exact_mod_cast ceilSqrt_le_sqrt_add_one m
      have hsq : (Nat.sqrt m : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 2) := by
        have hnat : ((Nat.sqrt m : ℕ) : ℝ) ^ 2 ≤ (m : ℝ) := by
          exact_mod_cast (show Nat.sqrt m ^ 2 ≤ m by rw [sq]; exact Nat.sqrt_le m)
        have hpow := Real.rpow_le_rpow (by positivity) hnat (by positivity : (0 : ℝ) ≤ 1 / 2)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hpow
        simpa using hpow
      have hone : (1 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 2) := by
        have hm1R : (1 : ℝ) ≤ m := by exact_mod_cast hm1
        exact Real.one_le_rpow hm1R (by positivity)
      linarith
    have hsqrt_ih : (m : ℝ) ^ ((1 : ℝ) / 2) ≤
        ((4 * R : ℕ) : ℝ) * (n : ℝ) ^ (1 / (2 : ℝ) ^ (k + 1)) := by
      have h1 := Real.rpow_le_rpow (by positivity) ih (by positivity : (0 : ℝ) ≤ 1 / 2)
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)] at h1
      have hsimp1 : ((2 : ℕ) : ℝ) * (1 / 2) = 1 := by norm_num
      have hsimp2 : 1 / (2 : ℝ) ^ k * (1 / 2) = 1 / (2 : ℝ) ^ (k + 1) := by
        rw [pow_succ]; ring
      rw [hsimp1, Real.rpow_one, hsimp2] at h1
      exact h1
    have hr_le : (rs (Fin.last k) : ℝ) ≤ R := by exact_mod_cast hrsR (Fin.last k)
    change ((2 * ceilSqrt m * rs (Fin.last k) : ℕ) : ℝ) ≤ _
    calc ((2 * ceilSqrt m * rs (Fin.last k) : ℕ) : ℝ)
        = 2 * (ceilSqrt m : ℝ) * (rs (Fin.last k) : ℝ) := by push_cast; ring
      _ ≤ 2 * (2 * (m : ℝ) ^ ((1 : ℝ) / 2)) * (R : ℝ) := by gcongr
      _ = ((4 * R : ℕ) : ℝ) * (m : ℝ) ^ ((1 : ℝ) / 2) := by push_cast; ring
      _ ≤ ((4 * R : ℕ) : ℝ) * (((4 * R : ℕ) : ℝ) * (n : ℝ) ^ (1 / (2 : ℝ) ^ (k + 1))) := by gcongr
      _ = ((4 * R : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ (1 / (2 : ℝ) ^ (k + 1)) := by ring

/-- Upper bound on the `ΣΠ` circuit size of `iterMatrixGenSPCircuit`. -/
theorem size_iterMatrixGenSPCircuit_le (F : Type*) [CommRing F] {n R : ℕ}
    (hn : 1 ≤ n) (hR : 1 ≤ R) :
    ∀ {k : ℕ} {rs : Fin k → ℕ}, (∀ j, 1 ≤ rs j) → (∀ j, rs j ≤ R) →
      ((iterMatrixGenSPCircuit F n rs).size : ℝ) ≤
        (k : ℝ) * ((4 * R : ℕ) : ℝ) ^ 2 * (n : ℝ) * ((R + 1 : ℕ) : ℝ)
  | 0, _, _, _ => by simp [iterMatrixGenSPCircuit, Circuit.wiring]
  | k + 1, rs, hrs1, hrsR => by
    rw [size_iterMatrixGenSPCircuit_succ]
    have ih := size_iterMatrixGenSPCircuit_le F hn hR (fun j => hrs1 j.castSucc)
      (fun j => hrsR j.castSucc)
    have hm := iterSeedLen_le hn hR (fun j => hrs1 j.castSucc) (fun j => hrsR j.castSucc)
    have hn_pow : (n : ℝ) ^ (1 / (2 : ℝ) ^ k) ≤ (n : ℝ) := by
      have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hexp : 1 / (2 : ℝ) ^ k ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact one_le_pow₀ (by norm_num)
      simpa using Real.rpow_le_rpow_of_exponent_le hn1R hexp
    have hm_le : (iterSeedLen n (fun j => rs j.castSucc) : ℝ) ≤
        ((4 * R : ℕ) : ℝ) ^ 2 * (n : ℝ) :=
      hm.trans (mul_le_mul_of_nonneg_left hn_pow (by positivity))
    have hstep : (iterSeedLen n (fun j => rs j.castSucc) : ℝ) * ((rs (Fin.last k) : ℝ) + 1) ≤
        ((4 * R : ℕ) : ℝ) ^ 2 * (n : ℝ) * ((R : ℝ) + 1) := by
      have hr' : (rs (Fin.last k) : ℝ) + 1 ≤ (R : ℝ) + 1 := by
        have : (rs (Fin.last k) : ℝ) ≤ R := by exact_mod_cast hrsR (Fin.last k)
        linarith
      exact mul_le_mul hm_le hr' (by positivity) (by positivity)
    push_cast at hstep ih ⊢
    linarith

/-- Binary arithmetic circuit computing `iterMatrixGen F n rs` (for `k ≥ 1`), using fast
rectangular matrix multiplication (`exists_fast_rectMatMul_arithCircuit`) at the outermost layer
and naïve matrix multiplication (`exists_naive_rectMatMul_arithCircuit`) at inner layers. -/
theorem exists_iterMatrixGen_arithCircuit (F : Type*) [CommRing F] {n R : ℕ}
    (hn : 1 ≤ n) (hR : 1 ≤ R) :
    ∀ {k : ℕ} (hk : 1 ≤ k) {rs : Fin k → ℕ},
      (∀ j, 1 ≤ rs j) → (∀ j, rs j ≤ R) →
      (4 * rs ⟨0, hk⟩) ^ 9 ≤ ceilSqrt n →
      ∃ ca : Circuit (arithSignature F) (iterSeedLen n rs) n,
        (∀ (x : Fin (iterSeedLen n rs) → MvPolynomial (Fin (iterSeedLen n rs)) F) (o : Fin n),
          ca.eval (arithInterpretationWith F MvPolynomial.C) x o =
            aeval x (iterMatrixGen F n rs o)) ∧
        (ca.size : ℝ) ≤
          (2 + 4640 * (10 * (Nat.log 2 R + 1) + 1) ^ 2 * (ceilSqrt n) ^ 2 : ℕ) +
            ((k - 1 : ℕ) : ℝ) * (1 + ((4 * R : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ ((1 : ℝ) / 2) * (2 * R))
  | 0, hk, _, _, _, _ => by omega
  | 1, _, rs, hrs1, hrsR, hfast => by
    obtain ⟨c, hc_eval, hc_size⟩ :=
      exists_fast_rectMatMul_arithCircuit F (hrs1 0) hfast (le_ceilSqrt_sq n)
    refine ⟨c, ?_, ?_⟩
    · change ∀ (x : Fin (2 * ceilSqrt n * rs 0) → MvPolynomial (Fin (2 * ceilSqrt n * rs 0)) F)
        (o : Fin n),
        c.eval (arithInterpretationWith F MvPolynomial.C) x o =
          aeval x (aeval (rectMatMulGen F (ceilSqrt n) (rs 0) n (le_ceilSqrt_sq n)) (X o))
      intro x o
      rw [aeval_X]
      exact hc_eval x o
    · simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
      have hlog : Nat.log 2 (rs 0) ≤ Nat.log 2 R := Nat.log_mono_right (hrsR 0)
      have hnat : c.size ≤ 2 + 4640 * (10 * (Nat.log 2 R + 1) + 1) ^ 2 * (ceilSqrt n) ^ 2 :=
        hc_size.trans (by gcongr)
      exact_mod_cast hnat
  | k + 2, _, rs, hrs1, hrsR, hfast => by
    have hk1 : 1 ≤ k + 1 := by omega
    have hfast' : (4 * (fun j : Fin (k + 1) => rs j.castSucc) ⟨0, hk1⟩) ^ 9 ≤ ceilSqrt n := hfast
    set m := iterSeedLen n (fun j => rs j.castSucc)
    set r := rs (Fin.last (k + 1))
    obtain ⟨cPrev, hcPrev_eval, hcPrev_size⟩ :=
      exists_iterMatrixGen_arithCircuit F hn hR hk1 (fun j => hrs1 j.castSucc)
        (fun j => hrsR j.castSucc) hfast'
    obtain ⟨cStep, hcStep_eval, hcStep_size⟩ :=
      exists_naive_rectMatMul_arithCircuit F (ceilSqrt m) r m (le_ceilSqrt_sq m)
    refine ⟨cPrev.comp cStep, ?_, ?_⟩
    · change ∀ (x : Fin (2 * ceilSqrt m * r) → MvPolynomial (Fin (2 * ceilSqrt m * r)) F)
        (o : Fin n),
        (cPrev.comp cStep).eval (arithInterpretationWith F MvPolynomial.C) x o =
          aeval x (aeval (rectMatMulGen F (ceilSqrt m) r m (le_ceilSqrt_sq m))
            (iterMatrixGen F n (fun j => rs j.castSucc) o))
      intro x o
      rw [Circuit.eval_comp]
      have hstep : cStep.eval (arithInterpretationWith F MvPolynomial.C) x =
          fun u : Fin m => aeval x (rectMatMulGen F (ceilSqrt m) r m (le_ceilSqrt_sq m) u) :=
        funext fun u => hcStep_eval x u
      rw [hstep]
      have hpres : ∀ (op : ArithOp F) (args : Fin op.arity → MvPolynomial (Fin m) F),
          aeval (fun u => aeval x (rectMatMulGen F (ceilSqrt m) r m (le_ceilSqrt_sq m) u))
            (arithInterpretationWith F MvPolynomial.C op args) =
          arithInterpretationWith F MvPolynomial.C op
            (fun a => aeval (fun u => aeval x
              (rectMatMulGen F (ceilSqrt m) r m (le_ceilSqrt_sq m) u)) (args a)) := by
        intro op args
        cases op with
        | add => simp [arithInterpretationWith]
        | mul => simp [arithInterpretationWith]
        | const a => simp [arithInterpretationWith, MvPolynomial.algebraMap_eq]
      have hmap := congrFun (cPrev.map_eval ⟨aeval (fun u =>
        aeval x (rectMatMulGen F (ceilSqrt m) r m (le_ceilSqrt_sq m) u)), hpres⟩ X) o
      have hX : (aeval (fun u =>
          aeval x (rectMatMulGen F (ceilSqrt m) r m (le_ceilSqrt_sq m) u)) ∘
          (X : Fin m → MvPolynomial (Fin m) F)) =
          fun u => aeval x (rectMatMulGen F (ceilSqrt m) r m (le_ceilSqrt_sq m) u) := by
        funext u; simp
      rw [hX] at hmap
      rw [← hmap]
      change aeval (fun u => aeval x (rectMatMulGen F (ceilSqrt m) r m (le_ceilSqrt_sq m) u))
          (cPrev.eval (arithInterpretationWith F MvPolynomial.C) X o) = _
      rw [hcPrev_eval X o]
      have hXid : aeval (X : Fin m → MvPolynomial (Fin m) F)
          (iterMatrixGen F n (fun j => rs j.castSucc) o) =
          iterMatrixGen F n (fun j => rs j.castSucc) o := by simp
      rw [hXid]
      change aeval _ (iterMatrixGen F n (fun j => rs j.castSucc) o) =
        ((aeval x).comp (aeval (rectMatMulGen F (ceilSqrt m) r m (le_ceilSqrt_sq m))))
          (iterMatrixGen F n (fun j => rs j.castSucc) o)
      congr 1; apply MvPolynomial.algHom_ext; intro u; simp
    · change ((cPrev.comp cStep).size : ℝ) ≤ _
      rw [Circuit.size_comp, Nat.cast_add]
      have hm_le : (m : ℝ) ≤ ((4 * R : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
        have h1 := iterSeedLen_le hn hR (fun j => hrs1 j.castSucc) (fun j => hrsR j.castSucc)
        have hpow : (n : ℝ) ^ (1 / (2 : ℝ) ^ (k + 1)) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
          have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn
          refine Real.rpow_le_rpow_of_exponent_le hn1R ?_
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have h2k : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
            simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk1)
          linarith
        exact h1.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
      have hcStepR : (cStep.size : ℝ) ≤
          1 + ((4 * R : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ ((1 : ℝ) / 2) * (2 * R) := by
        have h1 : (cStep.size : ℝ) ≤ 1 + (m : ℝ) * (2 * (r : ℝ)) := by exact_mod_cast hcStep_size
        have hrR : (r : ℝ) ≤ R := by exact_mod_cast hrsR (Fin.last (k + 1))
        calc (cStep.size : ℝ) ≤ 1 + (m : ℝ) * (2 * (r : ℝ)) := h1
          _ ≤ 1 + (((4 * R : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ ((1 : ℝ) / 2)) * (2 * (R : ℝ)) := by gcongr
      have hk_cast : ((k + 2 - 1 : ℕ) : ℝ) = ((k + 1 - 1 : ℕ) : ℝ) + 1 := by
        have : k + 2 - 1 = (k + 1 - 1) + 1 := by omega
        exact_mod_cast this
      rw [hk_cast]
      linarith

private theorem orderGe_one_zero_pit {F : Type*} [Field F] {σ : Type*} :
    OrderGe 0 (1 : MvPolynomial σ F⸨X⸩) := by
  simpa using orderGe_map_C (R := F) (1 : MvPolynomial σ F)

private theorem orderGe_pow_zero_pit {F : Type*} [Field F] {σ : Type*}
    {p : MvPolynomial σ F⸨X⸩} (hp : OrderGe 0 p) : ∀ k : ℕ, OrderGe 0 (p ^ k)
  | 0 => by simpa using orderGe_one_zero_pit (F := F) (σ := σ)
  | k + 1 => by
    rw [pow_succ]
    simpa using orderGe_mul (orderGe_pow_zero_pit hp k) hp

private theorem orderGe_prod_zero_pit {F : Type*} [Field F] {σ ι : Type*}
    {s : Finset ι} {g : ι → MvPolynomial σ F⸨X⸩} (hg : ∀ i ∈ s, OrderGe 0 (g i)) :
    OrderGe 0 (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using orderGe_one_zero_pit (F := F) (σ := σ)
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    simpa using orderGe_mul (hg a (Finset.mem_insert_self a t))
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

/-- Hitting-set induction for `iterMatrixGen` using uniform rank `R - 1` where
`R = matrixGenRank (s ^ 2) (Δ + k)`. -/
private theorem iterMatrixGen_hits_borderSPCircuit {F : Type*} [Field F] [CharZero F]
    {n s Δ k : ℕ} (hn : 1 ≤ n) (hΔ : 1 ≤ Δ)
    (hsize_ok : ∀ j ≤ k,
      s + (iterMatrixGenSPCircuit F n (fun _ : Fin j => matrixGenRank (s ^ 2) (Δ + k) - 1)).size ≤
        s ^ 2 ∧
      iterSeedLen n (fun _ : Fin j => matrixGenRank (s ^ 2) (Δ + k) - 1) ≤ s ^ 2)
    (hr_large : 32 * (Δ + k) * 4 ^ (Δ + k) ≤
      Nat.log 2 (Nat.log 2 (matrixGenRank (s ^ 2) (Δ + k))))
    (hs_large : (4 : ℝ) ≤
      ((Nat.log 2 (s ^ 2) + 1 : ℕ) : ℝ) ^ (Real.exp (-5 * ((Δ + k : ℕ) : ℝ)) / 2)) :
    ∀ j ≤ k,
      IsHittingSetGenerator
        (borderSPCircuitClass F n s Δ)
        (iterMatrixGen F n (fun _ : Fin j => matrixGenRank (s ^ 2) (Δ + k) - 1)) := by
  set R := matrixGenRank (s ^ 2) (Δ + k)
  have hR_ge_2 : 2 ≤ R := by
    have hlog_pos : 1 ≤ Nat.log 2 (Nat.log 2 R) := by
      have h4 : 4 ≤ 4 ^ (Δ + k) := by
        simpa using (Nat.pow_le_pow_right (by omega : 0 < 4) (by omega : 1 ≤ Δ + k))
      nlinarith
    have hlogR : 1 ≤ Nat.log 2 R := by
      by_contra h0; push Not at h0
      have : Nat.log 2 R = 0 := by omega
      simp [this] at hlog_pos
    have hR0 : R ≠ 0 := (Nat.pos_of_ne_zero (by
      have := one_le_matrixGenRank (s ^ 2) (Δ + k); omega)).ne'
    exact (by norm_num : 2 ≤ 2 ^ 1).trans
      ((Nat.pow_le_pow_right (by omega) hlogR).trans (Nat.pow_log_le_self 2 hR0))
  intro j
  induction j with
  | zero =>
    intro _ f _ hf_ne hvan
    have : aeval (X : Fin n → MvPolynomial (Fin n) F) f = f := by simp
    exact hf_ne (this ▸ hvan)
  | succ j ih =>
    intro hj f hf_mem hf_ne hvan
    have hf_prev_ne : aeval (iterMatrixGen F n (fun _ : Fin j => R - 1)) f ≠ 0 := by
      intro h0
      exact ih (by omega) f hf_mem hf_ne h0
    rcases hf_mem with ⟨C, hC_simple, hC_size, hC_depth, hC_approx⟩
    set m := iterSeedLen n (fun _ : Fin j => R - 1)
    set Gprev := iterMatrixGenSPCircuit F n (fun _ : Fin j => R - 1)
    set GprevL := spCircuitMapConst (HahnSeries.C : F →+* F⸨X⸩) Gprev
    let Ccomp : SPCircuit F⸨X⸩ m := C.comp GprevL
    have ⟨hGp_simple, _, hGp_out⟩ :=
      isSimpleMulti_iterMatrixGenSPCircuit F n (fun _ : Fin j => R - 1)
    have hCcomp_simple : Ccomp.IsSimple :=
      isSimpleMulti_comp hC_simple (isSimpleMulti_spCircuitMapConst _ hGp_simple)
        (outputs_injective_spCircuitMapConst _ hGp_out)
    have hCcomp_size : Ccomp.size ≤ s ^ 2 := by
      have h1 : Ccomp.size = Gprev.size + C.size := by
        simp [Ccomp, GprevL, Circuit.size_comp, size_spCircuitMapConst]
      have h2 : s + Gprev.size ≤ s ^ 2 := (hsize_ok j (by omega)).1
      omega
    have hCcomp_depth : Ccomp.productDepth ≤ Δ + k := by
      change (C.comp GprevL).depthWith SigmaPiOp.mulCost ≤ Δ + k
      have hC_depth' : C.depthWith SigmaPiOp.mulCost ≤ Δ := hC_depth
      have h1 := Circuit.depthWith_comp_le SigmaPiOp.mulCost C GprevL
      have h2 : GprevL.depthWith SigmaPiOp.mulCost ≤ j := by
        rw [depthWith_spCircuitMapConst]
        exact depthWith_iterMatrixGenSPCircuit_le F n _
      omega
    have hCcomp_poly : Ccomp.polynomial =
        aeval (fun o => MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩)
          (iterMatrixGen F n (fun _ : Fin j => R - 1) o)) C.polynomial := by
      change (C.comp GprevL).eval (sigmaPiInterpretationWith F⸨X⸩ MvPolynomial.C) X 0 = _
      rw [Circuit.eval_comp]
      have hGev : GprevL.eval (sigmaPiInterpretationWith F⸨X⸩ MvPolynomial.C) X =
          fun o => MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩)
            (iterMatrixGen F n (fun _ : Fin j => R - 1) o) := by
        funext o
        rw [eval_spCircuitMapConst, eval_iterMatrixGenSPCircuit]
      rw [hGev]
      have hpres : ∀ (op : SigmaPiOp F⸨X⸩) (args : Fin op.arity → MvPolynomial (Fin n) F⸨X⸩),
          aeval (fun o => MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩)
            (iterMatrixGen F n (fun _ : Fin j => R - 1) o))
            (sigmaPiInterpretationWith F⸨X⸩ MvPolynomial.C op args) =
          sigmaPiInterpretationWith F⸨X⸩ MvPolynomial.C op
            (fun a => aeval (fun o => MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩)
              (iterMatrixGen F n (fun _ : Fin j => R - 1) o)) (args a)) := by
        intro op args
        cases op with
        | add _ d =>
          simp [sigmaPiInterpretationWith, map_sum, map_mul, MvPolynomial.algebraMap_eq]
        | mul _ => simp [sigmaPiInterpretationWith, map_prod]
        | const a => simp [sigmaPiInterpretationWith, MvPolynomial.algebraMap_eq]
      have hmap := congrFun (C.map_eval ⟨aeval (fun o =>
        MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩)
          (iterMatrixGen F n (fun _ : Fin j => R - 1) o)), hpres⟩ X) 0
      have hX : (aeval (fun o => MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩)
          (iterMatrixGen F n (fun _ : Fin j => R - 1) o)) ∘
          (X : Fin n → MvPolynomial (Fin n) F⸨X⸩)) =
          fun o => MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩)
            (iterMatrixGen F n (fun _ : Fin j => R - 1) o) := by
        funext u; simp
      rw [hX] at hmap
      exact hmap.symm
    have hCcomp_approx : Approximates Ccomp.polynomial
        (aeval (iterMatrixGen F n (fun _ : Fin j => R - 1)) f) := by
      rw [hCcomp_poly]
      apply approximates_of_orderGe_sub
      have hsub : aeval (fun o => MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩)
            (iterMatrixGen F n (fun _ : Fin j => R - 1) o)) C.polynomial -
          MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩)
            (aeval (iterMatrixGen F n (fun _ : Fin j => R - 1)) f) =
          aeval (fun o => MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩)
            (iterMatrixGen F n (fun _ : Fin j => R - 1) o))
            (C.polynomial - MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩) f) := by
        rw [map_sub]
        congr 1
        change ((MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩)).comp
          (aeval (iterMatrixGen F n (fun _ : Fin j => R - 1))).toRingHom) f =
          ((aeval (fun o => MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩)
            (iterMatrixGen F n (fun _ : Fin j => R - 1) o))).toRingHom.comp
            (MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩))) f
        congr 1
        apply MvPolynomial.ringHom_ext
        · intro a; simp [MvPolynomial.algebraMap_eq]
        · intro i; simp
      rw [hsub]
      have hord : OrderGe 1 (C.polynomial - MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩) f) :=
        orderGe_sub_of_approximates hC_approx
      set P := C.polynomial - MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩) f
      rw [P.as_sum, map_sum]
      refine orderGe_sum fun e _ => ?_
      rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
      have hc1 : OrderGe 1 (MvPolynomial.C (P.coeff e) : MvPolynomial (Fin m) F⸨X⸩) := by
        intro d t ht
        rw [MvPolynomial.coeff_C]
        split_ifs
        · exact hord e t ht
        · simp
      have hprod0 : OrderGe 0 (∏ i ∈ e.support,
          (MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩)
            (iterMatrixGen F n (fun _ : Fin j => R - 1) i)) ^ e i) := by
        refine orderGe_prod_zero_pit fun i _ => ?_
        exact orderGe_pow_zero_pit (orderGe_map_C _) _
      have hmul := orderGe_mul hc1 hprod0
      rwa [add_zero] at hmul
    have hm1 : 1 ≤ m := one_le_iterSeedLen hn (fun _ => by omega)
    have hms2 : m ≤ s ^ 2 := (hsize_ok j (by omega)).2
    have hhit := small_depth_matrix_generator (F := F) (n := m) (s := s ^ 2) (Δ := Δ + k)
      (by omega) hm1 hms2 (Or.inl ringChar.eq_zero) hr_large hs_large
    have hmem_comp : aeval (iterMatrixGen F n (fun _ : Fin j => R - 1)) f ∈
        borderSPCircuitClass F m (s ^ 2) (Δ + k) :=
      ⟨Ccomp, hCcomp_simple, hCcomp_size, hCcomp_depth, hCcomp_approx⟩
    have hvan' : aeval (rectMatMulGen F (ceilSqrt m) (R - 1) m (le_ceilSqrt_sq m))
        (aeval (iterMatrixGen F n (fun _ : Fin j => R - 1)) f) = 0 := by
      have hcomp :
          aeval (rectMatMulGen F (ceilSqrt m) (R - 1) m (le_ceilSqrt_sq m))
            (aeval (iterMatrixGen F n (fun _ : Fin j => R - 1)) f) =
          aeval (iterMatrixGen F n (fun _ : Fin (j + 1) => R - 1)) f := by
        change ((aeval (rectMatMulGen F (ceilSqrt m) (R - 1) m (le_ceilSqrt_sq m))).comp
          (aeval (iterMatrixGen F n (fun _ : Fin j => R - 1)))) f =
          aeval (fun o => aeval (rectMatMulGen F (ceilSqrt m) (R - 1) m (le_ceilSqrt_sq m))
            (iterMatrixGen F n (fun _ : Fin j => R - 1) o)) f
        congr 1
        apply MvPolynomial.algHom_ext
        intro u
        simp
      rw [hcomp]
      exact hvan
    exact hhit _ hmem_comp hf_prev_ne hvan'

/-- Asymptotic bridge: if `Δ(n) = o(log log log n)`, then for any fixed `k ≥ 1` and `δ > 0`,
for all sufficiently large `n` and all `s ≥ n`, the uniform rank `R = matrixGenRank (s^2) (Δ n + k)`
satisfies `4 * R ≤ s ^ δ` as well as the `small_depth_matrix_generator` thresholds `hr_large` and
`hs_large`. -/
private theorem o_log_log_log_asymptotics (k : ℕ) (hk : 1 ≤ k) (Δ : ℕ → ℕ)
    (_hΔ_pos : ∀ n, 1 ≤ Δ n)
    (hΔ_small : ∀ c : ℝ, 0 < c → ∃ N₀ : ℕ, ∀ n ≥ N₀,
      (Δ n : ℝ) ≤ c * Real.log (Real.log (Real.log (n : ℝ))))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ s ≥ n,
      let R := matrixGenRank (s ^ 2) (Δ n + k)
      (4 * R : ℝ) ≤ (s : ℝ) ^ δ ∧
      32 * (Δ n + k) * 4 ^ (Δ n + k) ≤ Nat.log 2 (Nat.log 2 R) ∧
      (4 : ℝ) ≤ ((Nat.log 2 (s ^ 2) + 1 : ℕ) : ℝ) ^ (Real.exp (-5 * ((Δ n + k : ℕ) : ℝ)) / 2) := by
  obtain ⟨N_c, hN_c⟩ := hΔ_small (1 / 40) (by norm_num)
  set T : ℝ := max (max (Real.exp (40 * (k : ℝ))) (16 / δ))
    (max (Real.exp 20) (1024 * Real.exp (3 * (k : ℝ))))
  have hT_exp40k : Real.exp (40 * (k : ℝ)) ≤ T := le_trans (le_max_left _ _) (le_max_left _ _)
  have hT_16δ : 16 / δ ≤ T := le_trans (le_max_right _ _) (le_max_left _ _)
  have hT_exp20 : Real.exp 20 ≤ T := le_trans (le_max_left _ _) (le_max_right _ _)
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos 20) hT_exp20
  have hT_ge20 : (20 : ℝ) ≤ T :=
    (by linarith only [Real.add_one_le_exp (20 : ℝ)] : (20 : ℝ) ≤ Real.exp 20).trans hT_exp20
  have hT_ge1 : (1 : ℝ) ≤ T := by linarith only [hT_ge20]
  clear_value T
  set N₀ : ℕ := max (max N_c 16) (Nat.ceil (Real.exp (Real.exp (Real.exp (T ^ 4)))) + 1)
  refine ⟨N₀, fun n hn s hns => ?_⟩
  have hn_Nc : N_c ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn_16 : 16 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn_big : Real.exp (Real.exp (Real.exp (T ^ 4))) < (n : ℝ) := by
    have h1 : Nat.ceil (Real.exp (Real.exp (Real.exp (T ^ 4)))) < n := by
      have : Nat.ceil (Real.exp (Real.exp (Real.exp (T ^ 4)))) + 1 ≤ n :=
        le_trans (le_max_right _ _) hn
      omega
    exact lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast h1)
  clear_value N₀
  have hlog_n : Real.exp (Real.exp (T ^ 4)) < Real.log (n : ℝ) := by
    rw [← Real.log_exp (Real.exp (Real.exp (T ^ 4)))]
    exact Real.log_lt_log (Real.exp_pos _) hn_big
  have hlog2_n : Real.exp (T ^ 4) < Real.log (Real.log (n : ℝ)) := by
    rw [← Real.log_exp (Real.exp (T ^ 4))]
    exact Real.log_lt_log (Real.exp_pos _) hlog_n
  have hlog3_n : T ^ 4 < Real.log (Real.log (Real.log (n : ℝ))) := by
    rw [← Real.log_exp (T ^ 4)]
    exact Real.log_lt_log (Real.exp_pos _) hlog2_n
  have hΔ_bound : (Δ n : ℝ) ≤ (1 / 40) * Real.log (Real.log (Real.log (n : ℝ))) := hN_c n hn_Nc
  have hk_le_log3 : (k : ℝ) ≤ (1 / 40) * Real.log (Real.log (Real.log (n : ℝ))) := by
    have h2 : 40 * (k : ℝ) ≤ T := by
      have hle := Real.add_one_le_exp (40 * (k : ℝ))
      linarith only [hle, hT_exp40k]
    have h3 : T ≤ T ^ 4 := by
      calc T = T ^ 1 := (pow_one T).symm
        _ ≤ T ^ 4 := pow_le_pow_right₀ hT_ge1 (by norm_num)
    linarith only [h2, h3, hlog3_n]
  have hDk_bound : ((Δ n + k : ℕ) : ℝ) ≤ (1 / 20) * Real.log (Real.log (Real.log (n : ℝ))) := by
    push_cast; linarith only [hΔ_bound, hk_le_log3]
  set M := Real.log (Real.log (n : ℝ))
  have hM_gt : Real.exp (T ^ 4) < M := hlog2_n
  have hM_pos : 0 < M := lt_trans (Real.exp_pos _) hM_gt
  have hexp10 : Real.exp (10 * ((Δ n + k : ℕ) : ℝ)) ≤ M ^ ((1 : ℝ) / 2) := by
    rw [Real.rpow_def_of_pos hM_pos]
    exact Real.exp_le_exp.mpr (by linarith only [hDk_bound])
  have hexp_neg10 : M ^ (-(1 : ℝ) / 2) ≤ Real.exp (-10 * ((Δ n + k : ℕ) : ℝ)) := by
    rw [show -10 * ((Δ n + k : ℕ) : ℝ) = -(10 * ((Δ n + k : ℕ) : ℝ)) by ring, Real.exp_neg,
      show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hM_pos.le]
    exact inv_anti₀ (Real.exp_pos _) hexp10
  set B : ℝ := ((Nat.log 2 (s ^ 2) + 1 : ℕ) : ℝ)
  have hs_ge_16 : 16 ≤ s := hn_16.trans hns
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog2_le_1 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog2_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub] at h
    linarith only [h]
  have hB_ge_log_n : Real.log (n : ℝ) ≤ B := by
    have h1 : (s ^ 2 : ℕ) < 2 ^ (Nat.log 2 (s ^ 2) + 1) :=
      Nat.lt_pow_succ_log_self (by omega : 1 < 2) (s ^ 2)
    have h2 : (n : ℝ) ≤ ((2 ^ (Nat.log 2 (s ^ 2) + 1) : ℕ) : ℝ) := by
      have hns2 : n ≤ s ^ 2 := by
        calc n ≤ s := hns
          _ ≤ s * s := Nat.le_mul_self s
          _ = s ^ 2 := (sq s).symm
      exact_mod_cast hns2.trans h1.le
    have h3 : Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 (s ^ 2) + 1)) :=
      Real.log_le_log hn_pos (by simpa using h2)
    rw [Real.log_pow] at h3
    have hB0 : 0 ≤ B := by positivity
    calc Real.log (n : ℝ) ≤ B * Real.log 2 := h3
      _ ≤ B * 1 := mul_le_mul_of_nonneg_left hlog2_le_1 hB0
      _ = B := mul_one B
  have hB_le_5log_s : B ≤ 5 * Real.log (s : ℝ) := by
    have hs2_ne : s ^ 2 ≠ 0 := by positivity
    have h1 : 2 ^ Nat.log 2 (s ^ 2) ≤ s ^ 2 := Nat.pow_log_le_self 2 hs2_ne
    have h2 : Real.log ((2 : ℝ) ^ Nat.log 2 (s ^ 2)) ≤ Real.log ((s : ℝ) ^ 2) :=
      Real.log_le_log (by positivity) (by exact_mod_cast h1)
    rw [Real.log_pow, Real.log_pow] at h2
    have hlogs_ge1 : (1 : ℝ) ≤ Real.log (s : ℝ) := by
      have h4s : (4 : ℝ) ≤ s := by
        have hsR : (16 : ℝ) ≤ s := by exact_mod_cast hs_ge_16
        linarith only [hsR]
      have hlog4 : Real.log 4 ≤ Real.log (s : ℝ) := Real.log_le_log (by norm_num) h4s
      have h2sq : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      linarith only [hlog4, h2sq, hlog2_ge_half]
    have hnatlog : (Nat.log 2 (s ^ 2) : ℝ) ≤ 4 * Real.log (s : ℝ) := by
      push_cast at h2
      have hnn : (0 : ℝ) ≤ (Nat.log 2 (s ^ 2) : ℝ) := Nat.cast_nonneg _
      nlinarith only [h2, hlog2_ge_half, hnn]
    have hBdef : B = (Nat.log 2 (s ^ 2) : ℝ) + 1 := by simp [B]
    linarith only [hBdef, hnatlog, hlogs_ge1]
  have hlogB_ge_M : M ≤ Real.log B :=
    Real.log_le_log (lt_trans (Real.exp_pos _) hlog_n) hB_ge_log_n
  have hB_pos : 0 < B := lt_of_lt_of_le (lt_trans (Real.exp_pos _) hlog_n) hB_ge_log_n
  have hB_pow_ge : Real.exp (M ^ ((1 : ℝ) / 2)) ≤ B ^ Real.exp (-10 * ((Δ n + k : ℕ) : ℝ)) := by
    rw [Real.rpow_def_of_pos hB_pos]
    refine Real.exp_le_exp.mpr ?_
    calc M ^ ((1 : ℝ) / 2) = M * M ^ (-(1 : ℝ) / 2) := by
          rw [mul_comm, ← Real.rpow_add_one hM_pos.ne']
          congr 1; ring
      _ ≤ Real.log B * Real.exp (-10 * ((Δ n + k : ℕ) : ℝ)) :=
          mul_le_mul hlogB_ge_M hexp_neg10 (by positivity)
            (le_trans hM_pos.le hlogB_ge_M)
  have hM_half_ge : T ^ 2 ≤ M ^ ((1 : ℝ) / 2) := by
    have h1 := Real.rpow_le_rpow (by positivity) hM_gt.le (by positivity : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.exp_mul] at h1
    have h2 : T ^ 4 * ((1 : ℝ) / 2) ≥ T ^ 2 := by
      have hT2 : (2 : ℝ) ≤ T ^ 2 := by nlinarith only [hT_ge20]
      nlinarith only [hT2]
    have h3 : T ^ 2 ≤ Real.exp (T ^ 4 * (1 / 2)) := by
      have hle := Real.add_one_le_exp (T ^ 4 * (1 / 2))
      linarith only [hle, h2]
    exact h3.trans h1
  have hB_exp10_ge_T : T ≤ B ^ Real.exp (-10 * ((Δ n + k : ℕ) : ℝ)) := by
    have h1 : T ≤ Real.exp (M ^ ((1 : ℝ) / 2)) := by
      have hle := Real.add_one_le_exp (M ^ ((1 : ℝ) / 2))
      have hTsq : T ≤ T ^ 2 := by nlinarith only [hT_ge1]
      linarith only [hle, hTsq, hM_half_ge]
    exact h1.trans hB_pow_ge
  set R := matrixGenRank (s ^ 2) (Δ n + k)
  refine ⟨?_, ?_, ?_⟩
  · have hceil_le : (Nat.ceil (B ^ (1 - Real.exp (-10 * ((Δ n + k : ℕ) : ℝ)))) : ℝ) ≤
        B ^ (1 - Real.exp (-10 * ((Δ n + k : ℕ) : ℝ))) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hratio : B ^ (1 - Real.exp (-10 * ((Δ n + k : ℕ) : ℝ))) ≤ B / T := by
      rw [Real.rpow_sub hB_pos, Real.rpow_one]
      exact div_le_div_of_nonneg_left hB_pos.le hT_pos hB_exp10_ge_T
    have hBT_le : B / T ≤ (δ / 2) * Real.log (s : ℝ) := by
      have h1 : B / T ≤ (5 * Real.log (s : ℝ)) / (16 / δ) :=
        div_le_div₀ (by positivity) hB_le_5log_s (by positivity) hT_16δ
      have h2 : (5 * Real.log (s : ℝ)) / (16 / δ) = (5 * δ / 16) * Real.log (s : ℝ) := by
        field_simp
      have hlogs_pos : 0 ≤ Real.log (s : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ s))
      nlinarith only [h1, h2, hlogs_pos, hδ]
    have h3_le : (3 : ℝ) ≤ (δ / 2) * Real.log (s : ℝ) := by
      have hlogs_ge : Real.exp (Real.exp (T ^ 4)) ≤ Real.log (s : ℝ) :=
        hlog_n.le.trans (Real.log_le_log hn_pos (by exact_mod_cast hns))
      have hT_le_exp : T ≤ Real.exp (Real.exp (T ^ 4)) := by
        have h1 : T ≤ T ^ 4 := by
          calc T = T ^ 1 := (pow_one T).symm
            _ ≤ T ^ 4 := pow_le_pow_right₀ hT_ge1 (by norm_num)
        have h2 : T ^ 4 ≤ Real.exp (T ^ 4) := by linarith only [Real.add_one_le_exp (T ^ 4)]
        have h3 : Real.exp (T ^ 4) ≤ Real.exp (Real.exp (T ^ 4)) := by
          linarith only [Real.add_one_le_exp (Real.exp (T ^ 4))]
        linarith only [h1, h2, h3]
      have hδT : 16 ≤ δ * T := by rw [mul_comm]; exact (div_le_iff₀ hδ).1 hT_16δ
      have hδlogs : 16 ≤ δ * Real.log (s : ℝ) :=
        hδT.trans (mul_le_mul_of_nonneg_left (hT_le_exp.trans hlogs_ge) hδ.le)
      linarith only [hδlogs]
    have hR_le : (4 * R : ℝ) ≤ Real.exp (δ * Real.log (s : ℝ)) := by
      have hRdef : R = 2 ^ Nat.ceil (B ^ (1 - Real.exp (-10 * ((Δ n + k : ℕ) : ℝ)))) := rfl
      have hnat_R : (4 * R : ℝ) =
          (2 : ℝ) ^
            ((Nat.ceil (B ^ (1 - Real.exp (-10 * ((Δ n + k : ℕ) : ℝ)))) + 2 : ℕ) : ℝ) := by
        rw [hRdef, Real.rpow_natCast]
        push_cast
        rw [pow_add]
        ring
      rw [hnat_R, Real.rpow_def_of_pos two_pos]
      refine Real.exp_le_exp.mpr ?_
      have hce : ((Nat.ceil (B ^ (1 - Real.exp (-10 * ((Δ n + k : ℕ) : ℝ)))) + 2 : ℕ) : ℝ) ≤
          δ * Real.log (s : ℝ) := by
        rw [Nat.cast_add, Nat.cast_ofNat]
        linarith only [hceil_le, hratio, hBT_le, h3_le]
      calc Real.log 2 *
            ((Nat.ceil (B ^ (1 - Real.exp (-10 * ((Δ n + k : ℕ) : ℝ)))) + 2 : ℕ) : ℝ)
          ≤ 1 * (δ * Real.log (s : ℝ)) :=
            mul_le_mul hlog2_le_1 hce (Nat.cast_nonneg _) (by norm_num)
        _ = δ * Real.log (s : ℝ) := one_mul _
    calc (4 * R : ℝ) ≤ Real.exp (δ * Real.log (s : ℝ)) := hR_le
      _ = (s : ℝ) ^ δ := by rw [Real.rpow_def_of_pos hs_pos, mul_comm]
  · have hlogR_ge : B ^ ((1 : ℝ) / 2) ≤ (Nat.log 2 R : ℝ) := by
      have hlogR : Nat.log 2 R = Nat.ceil (B ^ (1 - Real.exp (-10 * ((Δ n + k : ℕ) : ℝ)))) :=
        log_matrixGenRank (s ^ 2) (Δ n + k)
      rw [hlogR]
      refine le_trans ?_ (Nat.le_ceil _)
      have hB1 : (1 : ℝ) ≤ B := by
        dsimp only [B]
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le (Nat.log 2 (s ^ 2)))
      refine Real.rpow_le_rpow_of_exponent_le hB1 ?_
      have h10 : Real.exp (-10 * ((Δ n + k : ℕ) : ℝ)) ≤ 1 / 2 := by
        have hle := exp_neg_ten_mul_bound (Δ n + k) (by omega)
        have h5 := exp_neg_five_mul_le (Δ n + k) (by omega)
        have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ (Δ n + k) := one_le_pow₀ (by norm_num)
        have hdiv : (1 : ℝ) / (8 * (4 : ℝ) ^ (Δ n + k)) ≤ 1 / 8 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith only [h4])
        linarith only [hle, h5, hdiv]
      linarith only [h10]
    have hlog2R_ge : M / 4 ≤ (Nat.log 2 (Nat.log 2 R) : ℝ) := by
      have hlt : (Nat.log 2 R : ℝ) < (2 : ℝ) ^ (Nat.log 2 (Nat.log 2 R) + 1) := by
        exact_mod_cast Nat.lt_pow_succ_log_self (by omega : 1 < 2) (Nat.log 2 R)
      have h1 : B ^ ((1 : ℝ) / 2) < (2 : ℝ) ^ (Nat.log 2 (Nat.log 2 R) + 1) :=
        lt_of_le_of_lt hlogR_ge hlt
      have h2 := Real.log_lt_log (by positivity) h1
      rw [Real.log_rpow hB_pos, Real.log_pow] at h2
      have h3 : M / 2 < ((Nat.log 2 (Nat.log 2 R) : ℝ) + 1) * Real.log 2 := by
        have hhalf : M * (1 / 2) ≤ Real.log B * (1 / 2) := by linarith only [hlogB_ge_M]
        have hcast : ((Nat.log 2 (Nat.log 2 R) + 1 : ℕ) : ℝ) =
            (Nat.log 2 (Nat.log 2 R) : ℝ) + 1 := by
          push_cast; rfl
        rw [hcast] at h2
        linarith only [hhalf, h2]
      have h4 : M / 2 < (Nat.log 2 (Nat.log 2 R) : ℝ) + 1 := by
        have hnn : 0 ≤ (Nat.log 2 (Nat.log 2 R) : ℝ) + 1 := by positivity
        nlinarith only [h3, hlog2_le_1, hnn]
      have hM4 : (4 : ℝ) ≤ M := by
        have h4e2 : (4 : ℝ) ≤ Real.exp 2 := by
          have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have := pow_le_pow_left₀ (by norm_num) h2e 2
          rw [← Real.exp_nat_mul] at this; norm_num at this; exact this
        have hT2 : (2 : ℝ) ≤ T ^ 4 := by
          calc (2 : ℝ) ≤ 20 ^ 4 := by norm_num
            _ ≤ T ^ 4 := pow_le_pow_left₀ (by norm_num) hT_ge20 4
        exact (h4e2.trans (Real.exp_le_exp.mpr hT2)).trans hM_gt.le
      linarith only [h4, hM4]
    have hlhs : ((32 * (Δ n + k) * 4 ^ (Δ n + k) : ℕ) : ℝ) ≤ M / 4 := by
      have h4pow : (4 : ℝ) ^ (Δ n + k) ≤ Real.exp (2 * ((Δ n + k : ℕ) : ℝ)) := by
        rw [show (2 * ((Δ n + k : ℕ) : ℝ)) = ((Δ n + k : ℕ) : ℝ) * 2 by ring,
          Real.exp_nat_mul]
        have h4e : (4 : ℝ) ≤ Real.exp 2 := by
          have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have := pow_le_pow_left₀ (by norm_num) h2e 2
          rw [← Real.exp_nat_mul] at this; norm_num at this; exact this
        exact pow_le_pow_left₀ (by norm_num) h4e _
      have hDk_e : ((Δ n + k : ℕ) : ℝ) ≤ Real.exp ((Δ n + k : ℕ) : ℝ) := by
        linarith only [Real.add_one_le_exp ((Δ n + k : ℕ) : ℝ)]
      have hprod : ((32 * (Δ n + k) * 4 ^ (Δ n + k) : ℕ) : ℝ) ≤
          32 * Real.exp (3 * ((Δ n + k : ℕ) : ℝ)) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]
        have hmul := mul_le_mul hDk_e h4pow (by positivity) (Real.exp_pos _).le
        rw [← Real.exp_add] at hmul
        have h3eq : ((Δ n + k : ℕ) : ℝ) + 2 * ((Δ n + k : ℕ) : ℝ) =
            3 * ((Δ n + k : ℕ) : ℝ) := by ring
        rw [h3eq] at hmul
        linarith only [hmul]
      have h3e : Real.exp (3 * ((Δ n + k : ℕ) : ℝ)) ≤ M ^ ((1 : ℝ) / 2) := by
        refine (Real.exp_le_exp.mpr ?_).trans hexp10
        have hnn : (0 : ℝ) ≤ ((Δ n + k : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith only [hnn]
      have hM_half : 128 * M ^ ((1 : ℝ) / 2) ≤ M := by
        have h128 : (128 : ℝ) ≤ M ^ ((1 : ℝ) / 2) := by
          have h128T : (128 : ℝ) ≤ T ^ 2 := by nlinarith only [hT_ge20]
          exact h128T.trans hM_half_ge
        calc 128 * M ^ ((1 : ℝ) / 2) ≤ M ^ ((1 : ℝ) / 2) * M ^ ((1 : ℝ) / 2) := by gcongr
          _ = M := by rw [← Real.rpow_add hM_pos]; norm_num
      linarith only [hprod, h3e, hM_half]
    exact_mod_cast hlhs.trans hlog2R_ge
  · have hexp5 : Real.exp (-10 * ((Δ n + k : ℕ) : ℝ)) ≤
        Real.exp (-5 * ((Δ n + k : ℕ) : ℝ)) / 2 := by
      have h := exp_neg_ten_mul_bound (Δ n + k) (by omega)
      have hpos : 0 ≤ Real.exp (-10 * ((Δ n + k : ℕ) : ℝ)) := (Real.exp_pos _).le
      linarith only [h, hpos]
    have hB1 : (1 : ℝ) ≤ B := by
      dsimp only [B]
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le (Nat.log 2 (s ^ 2)))
    have h4T : (4 : ℝ) ≤ T := by linarith only [hT_ge20]
    exact (h4T.trans hB_exp10_ge_T).trans (Real.rpow_le_rpow_of_exponent_le hB1 hexp5)

/-- **Theorem `thm:small depth hsg`** (Andrews–Forbes §6.2):
over any field `F` of characteristic zero, for every fixed `k ≥ 1`, any product-depth function
`Δ(n) = o(log log log n)`, any `ε > 0`, and any polynomial size exponent `C`, for all sufficiently
large `n` and all `s ≥ n`, the explicit `k`-step recursive matrix generator `G_k` is a hitting set
generator for `borderSPCircuitClass F n s (Δ n)` satisfying all four properties:
1. seed length `m ≤ n^(1 / 2^k) * s^ε`;
2. exact coordinatewise degree `2 ^ k`;
3. computable by a multi-output `ΣΠ` circuit of product-depth `≤ k`, fan-in-2 multiplication gates,
   and size `≤ n * s^ε`;
4. whenever `s ≤ n ^ C`, computable by a binary arithmetic circuit `Circuit (arithSignature F)` of
   size `≤ K * n * (Nat.log 2 n + 1) ^ 2`. -/
theorem small_depth_hsg {F : Type*} [Field F] [CharZero F]
    (k : ℕ) (hk : 1 ≤ k) (Δ : ℕ → ℕ) (hΔ_pos : ∀ n, 1 ≤ Δ n)
    (hΔ_small : ∀ c : ℝ, 0 < c → ∃ N₀ : ℕ, ∀ n ≥ N₀,
      (Δ n : ℝ) ≤ c * Real.log (Real.log (Real.log (n : ℝ))))
    (ε : ℝ) (hε : 0 < ε) (C : ℕ) :
    ∃ (N₀ K : ℕ), ∀ n ≥ N₀, ∀ s ≥ n,
      ∃ (m : ℕ) (G : Fin n → MvPolynomial (Fin m) F),
        IsHittingSetGenerator (borderSPCircuitClass F n s (Δ n)) G ∧
        (m : ℝ) ≤ (n : ℝ) ^ (1 / (2 : ℝ) ^ k) * (s : ℝ) ^ ε ∧
        (∀ o : Fin n, (G o).totalDegree = 2 ^ k) ∧
        (∃ c : Circuit (sigmaPiSignature F) m n,
          (∀ o, c.eval (sigmaPiInterpretationWith F MvPolynomial.C) X o = G o) ∧
          c.depthWith SigmaPiOp.mulCost ≤ k ∧
          HasFanInTwoMul c ∧
          (c.size : ℝ) ≤ (n : ℝ) * (s : ℝ) ^ ε) ∧
        (s ≤ n ^ C →
          ∃ ca : Circuit (arithSignature F) m n,
            (∀ (x : Fin m → MvPolynomial (Fin m) F) (o : Fin n),
              ca.eval (arithInterpretationWith F MvPolynomial.C) x o = aeval x (G o)) ∧
            ca.size ≤ K * n * (Nat.log 2 n + 1) ^ 2) := by
  let δ : ℝ := min (min (ε / 4) (1 / 4)) (1 / (40 * ((C + 1 : ℕ) : ℝ)))
  have hδ : 0 < δ := by positivity
  have hδ_eps : 4 * δ ≤ ε := by
    have : δ ≤ ε / 4 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hδ_C : 40 * ((C + 1 : ℕ) : ℝ) * δ ≤ 1 := by
    have : δ ≤ 1 / (40 * ((C + 1 : ℕ) : ℝ)) := min_le_right _ _
    have hpos : (0 : ℝ) < 40 * ((C + 1 : ℕ) : ℝ) := by positivity
    have h1 := (le_div_iff₀' hpos).1 this
    linarith
  obtain ⟨N_a, hN_a⟩ := o_log_log_log_asymptotics k hk Δ hΔ_pos hΔ_small δ hδ
  let N_k : ℕ := Nat.ceil (((k + 2 : ℕ) : ℝ) ^ (1 / δ)) + 16
  let N₀ : ℕ := max N_a N_k
  let K : ℕ := 2 + 4 * 4640 * (10 * (C + 2) + 1) ^ 2 + k * 2
  refine ⟨N₀, K, fun n hn s hns => ?_⟩
  have hn_a : N_a ≤ n := le_trans (le_max_left _ _) hn
  have hn_k : N_k ≤ n := le_trans (le_max_right _ _) hn
  have hn16 : 16 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hs16 : 16 ≤ s := hn16.trans hns
  have hs1 : 1 ≤ s := by omega
  obtain ⟨h4R_le, hr_large, hs_large⟩ := hN_a n hn_a s hns
  set R := matrixGenRank (s ^ 2) (Δ n + k)
  have hR1 : 1 ≤ R := one_le_matrixGenRank (s ^ 2) (Δ n + k)
  have hR_ge2 : 2 ≤ R := by
    have hlog_pos : 1 ≤ Nat.log 2 (Nat.log 2 R) := by
      have h4 : 4 ≤ 4 ^ (Δ n + k) := by
        simpa using (Nat.pow_le_pow_right (by omega : 0 < 4) (by omega : 1 ≤ Δ n + k))
      nlinarith [hΔ_pos n]
    have hlogR : 1 ≤ Nat.log 2 R := by
      by_contra h0; push Not at h0
      have : Nat.log 2 R = 0 := by omega
      simp [this] at hlog_pos
    exact (by norm_num : 2 ≤ 2 ^ 1).trans
      ((Nat.pow_le_pow_right (by omega) hlogR).trans (Nat.pow_log_le_self 2 (by omega)))
  have hRsub1 : 1 ≤ R - 1 := by omega
  have hk2_le_sδ : ((k + 2 : ℕ) : ℝ) ≤ (s : ℝ) ^ δ := by
    have h1 : (((k + 2 : ℕ) : ℝ) ^ (1 / δ)) ≤ (n : ℝ) := by
      have : Nat.ceil (((k + 2 : ℕ) : ℝ) ^ (1 / δ)) ≤ n := by omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast this)
    have h2 : (((k + 2 : ℕ) : ℝ) ^ (1 / δ)) ≤ (s : ℝ) := h1.trans (by exact_mod_cast hns)
    have h3 := Real.rpow_le_rpow (by positivity) h2 hδ.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ.ne', Real.rpow_one] at h3
    exact h3
  set rs : Fin k → ℕ := fun _ => R - 1
  set m := iterSeedLen n rs
  set G := iterMatrixGen F n rs
  have hsize_ok : ∀ j ≤ k,
      s + (iterMatrixGenSPCircuit F n (fun _ : Fin j => R - 1)).size ≤ s ^ 2 ∧
      iterSeedLen n (fun _ : Fin j => R - 1) ≤ s ^ 2 := by
    intro j hj
    have hsp := size_iterMatrixGenSPCircuit_le F hn1 hR1 (k := j) (rs := fun _ => R - 1)
      (fun _ => hRsub1) (fun _ => Nat.sub_le R 1)
    have hseed := iterSeedLen_le hn1 hR1 (k := j) (rs := fun _ => R - 1)
      (fun _ => hRsub1) (fun _ => Nat.sub_le R 1)
    have hsp_le : ((iterMatrixGenSPCircuit F n (fun _ : Fin j => R - 1)).size : ℝ) ≤
        (s : ℝ) * (s : ℝ) ^ (4 * δ) := by
      have hj_le : (j : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : j ≤ k + 2)
      have hR1_le : ((R + 1 : ℕ) : ℝ) ≤ (4 * R : ℝ) := by
        exact_mod_cast (by omega : R + 1 ≤ 4 * R)
      have hn_le_s : (n : ℝ) ≤ s := by exact_mod_cast hns
      calc ((iterMatrixGenSPCircuit F n (fun _ : Fin j => R - 1)).size : ℝ)
          ≤ (j : ℝ) * ((4 * R : ℕ) : ℝ) ^ 2 * (n : ℝ) * ((R + 1 : ℕ) : ℝ) := hsp
        _ ≤ ((k + 2 : ℕ) : ℝ) * ((s : ℝ) ^ δ) ^ 2 * (s : ℝ) * ((s : ℝ) ^ δ) := by
            have h4R' : ((4 * R : ℕ) : ℝ) ≤ (s : ℝ) ^ δ := by simpa using h4R_le
            have hR1' : ((R + 1 : ℕ) : ℝ) ≤ (s : ℝ) ^ δ :=
              hR1_le.trans (by simpa using h4R_le)
            gcongr
        _ ≤ ((s : ℝ) ^ δ) * ((s : ℝ) ^ δ) ^ 2 * (s : ℝ) * ((s : ℝ) ^ δ) := by gcongr
        _ = (s : ℝ) * ((s : ℝ) ^ δ * ((s : ℝ) ^ δ * (s : ℝ) ^ δ) * (s : ℝ) ^ δ) := by ring
        _ = (s : ℝ) * (s : ℝ) ^ (4 * δ) := by
            have hpos : (0 : ℝ) < s := by positivity
            rw [← Real.rpow_add hpos, ← Real.rpow_add hpos, ← Real.rpow_add hpos]
            congr 2; ring
    have h4δ_half : 4 * δ ≤ 1 / 2 := by
      have hC1 : (1 : ℝ) ≤ ((C + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos C)
      have h1 : 40 * (1 : ℝ) * δ ≤ 40 * ((C + 1 : ℕ) : ℝ) * δ := by gcongr
      linarith
    have hs4δ_half : (s : ℝ) ^ (4 * δ) ≤ (s : ℝ) / 2 := by
      have hs1R : (1 : ℝ) ≤ s := by exact_mod_cast hs1
      have h1 : (s : ℝ) ^ (4 * δ) ≤ (s : ℝ) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le hs1R h4δ_half
      have h2 : (s : ℝ) ^ ((1 : ℝ) / 2) ≤ (s : ℝ) / 2 := by
        have hsq : ((s : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 ≤ ((s : ℝ) / 2) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
          have hs16R : (16 : ℝ) ≤ s := by exact_mod_cast hs16
          nlinarith
        nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ s) (1 / 2)]
      exact h1.trans h2
    have hsp_nat : s + (iterMatrixGenSPCircuit F n (fun _ : Fin j => R - 1)).size ≤ s ^ 2 := by
      have hR : ((s + (iterMatrixGenSPCircuit F n (fun _ : Fin j => R - 1)).size : ℕ) : ℝ) ≤
          ((s ^ 2 : ℕ) : ℝ) := by
        push_cast
        have hs16R : (16 : ℝ) ≤ s := by exact_mod_cast hs16
        have h1 : (s : ℝ) * (s : ℝ) ^ (4 * δ) ≤ (s : ℝ) * ((s : ℝ) / 2) := by gcongr
        nlinarith
      exact_mod_cast hR
    have hseed_nat : iterSeedLen n (fun _ : Fin j => R - 1) ≤ s ^ 2 := by
      have hn_pow : (n : ℝ) ^ (1 / (2 : ℝ) ^ j) ≤ s := by
        have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        have hexp : 1 / (2 : ℝ) ^ j ≤ 1 := by
          rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
        exact (Real.rpow_le_rpow_of_exponent_le hn1R hexp).trans (by
          rw [Real.rpow_one]; exact_mod_cast hns)
      have hR : (iterSeedLen n (fun _ : Fin j => R - 1) : ℝ) ≤ ((s ^ 2 : ℕ) : ℝ) := by
        have h4R' : ((4 * R : ℕ) : ℝ) ≤ (s : ℝ) ^ δ := by simpa using h4R_le
        have h2δ : ((s : ℝ) ^ δ) ^ 2 ≤ (s : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          have hs1R : (1 : ℝ) ≤ s := by exact_mod_cast hs1
          simpa using Real.rpow_le_rpow_of_exponent_le hs1R (by linarith : δ * 2 ≤ 1)
        calc (iterSeedLen n (fun _ : Fin j => R - 1) : ℝ)
            ≤ ((4 * R : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ (1 / (2 : ℝ) ^ j) := hseed
          _ ≤ ((s : ℝ) ^ δ) ^ 2 * (s : ℝ) := by gcongr
          _ ≤ (s : ℝ) * (s : ℝ) := by gcongr
          _ = ((s ^ 2 : ℕ) : ℝ) := by push_cast; ring
      exact_mod_cast hR
    exact ⟨hsp_nat, hseed_nat⟩
  have hhit : IsHittingSetGenerator (borderSPCircuitClass F n s (Δ n)) G :=
    iterMatrixGen_hits_borderSPCircuit hn1 (hΔ_pos n) hsize_ok hr_large hs_large k le_rfl
  refine ⟨m, G, hhit, ?_, ?_, ?_, ?_⟩
  · have h1 := iterSeedLen_le hn1 hR1 (k := k) (rs := rs)
      (fun _ => hRsub1) (fun _ => Nat.sub_le R 1)
    have h4R' : ((4 * R : ℕ) : ℝ) ≤ (s : ℝ) ^ δ := by simpa using h4R_le
    have h2δ : ((s : ℝ) ^ δ) ^ 2 ≤ (s : ℝ) ^ ε := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      have hs1R : (1 : ℝ) ≤ s := by exact_mod_cast hs1
      exact Real.rpow_le_rpow_of_exponent_le hs1R (by linarith : δ * 2 ≤ ε)
    calc (m : ℝ) ≤ ((4 * R : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ (1 / (2 : ℝ) ^ k) := h1
      _ ≤ ((s : ℝ) ^ δ) ^ 2 * (n : ℝ) ^ (1 / (2 : ℝ) ^ k) := by gcongr
      _ ≤ (s : ℝ) ^ ε * (n : ℝ) ^ (1 / (2 : ℝ) ^ k) := by gcongr
      _ = (n : ℝ) ^ (1 / (2 : ℝ) ^ k) * (s : ℝ) ^ ε := mul_comm _ _
  · intro o
    have hhom := iterMatrixGen_isHomogeneous F n rs o
    have hGo_ne : G o ≠ 0 := by
      have hXo_mem : (X o : MvPolynomial (Fin n) F) ∈ borderSPCircuitClass F n s (Δ n) := by
        refine ⟨Circuit.wiring (sigmaPiSignature F⸨X⸩) (fun _ => o), fun g => Fin.elim0 g,
          by simp [Circuit.wiring], ?_, ?_⟩
        · exact (Circuit.depthWith_le_iff _ _).2 fun _ => Nat.zero_le _
        · have hpoly : SPCircuit.polynomial
              (Circuit.wiring (sigmaPiSignature F⸨X⸩) (fun _ : Fin 1 => o)) = X o := rfl
          rw [hpoly]
          exact approximates_of_orderGe_sub (by simp [orderGe_zero])
      have hXo_ne : (X o : MvPolynomial (Fin n) F) ≠ 0 := MvPolynomial.X_ne_zero o
      intro h0
      exact hhit (X o) hXo_mem hXo_ne (by simpa using h0)
    exact hhom.totalDegree hGo_ne
  · refine ⟨iterMatrixGenSPCircuit F n rs,
      fun o => eval_iterMatrixGenSPCircuit F n rs o,
      depthWith_iterMatrixGenSPCircuit_le F n rs,
      (isSimpleMulti_iterMatrixGenSPCircuit F n rs).2.1, ?_⟩
    have hsp := size_iterMatrixGenSPCircuit_le F hn1 hR1 (k := k) (rs := rs)
      (fun _ => hRsub1) (fun _ => Nat.sub_le R 1)
    have h4R' : ((4 * R : ℕ) : ℝ) ≤ (s : ℝ) ^ δ := by simpa using h4R_le
    have hR1' : ((R + 1 : ℕ) : ℝ) ≤ (s : ℝ) ^ δ :=
      (by exact_mod_cast (by omega : R + 1 ≤ 4 * R) :
        ((R + 1 : ℕ) : ℝ) ≤ ((4 * R : ℕ) : ℝ)).trans h4R'
    have hk_le : (k : ℝ) ≤ (s : ℝ) ^ δ :=
      (by exact_mod_cast (by omega : k ≤ k + 2) : (k : ℝ) ≤ ((k + 2 : ℕ) : ℝ)).trans hk2_le_sδ
    have hs4δ_eps : (s : ℝ) ^ (4 * δ) ≤ (s : ℝ) ^ ε :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hs1) hδ_eps
    calc ((iterMatrixGenSPCircuit F n rs).size : ℝ)
        ≤ (k : ℝ) * ((4 * R : ℕ) : ℝ) ^ 2 * (n : ℝ) * ((R + 1 : ℕ) : ℝ) := hsp
      _ ≤ (s : ℝ) ^ δ * ((s : ℝ) ^ δ) ^ 2 * (n : ℝ) * (s : ℝ) ^ δ := by gcongr
      _ = (n : ℝ) * ((s : ℝ) ^ δ * ((s : ℝ) ^ δ * (s : ℝ) ^ δ) * (s : ℝ) ^ δ) := by ring
      _ = (n : ℝ) * (s : ℝ) ^ (4 * δ) := by
          have hpos : (0 : ℝ) < s := by positivity
          rw [← Real.rpow_add hpos, ← Real.rpow_add hpos, ← Real.rpow_add hpos]
          congr 2; ring
      _ ≤ (n : ℝ) * (s : ℝ) ^ ε := by gcongr
  · intro hsC
    have h4R_n : (4 * R : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 40) := by
      have hsC_R : (s : ℝ) ≤ (n : ℝ) ^ (C : ℝ) := by
        simpa [Real.rpow_natCast] using (by exact_mod_cast hsC : (s : ℝ) ≤ ((n ^ C : ℕ) : ℝ))
      have h1 : (s : ℝ) ^ δ ≤ ((n : ℝ) ^ (C : ℝ)) ^ δ :=
        Real.rpow_le_rpow (by positivity) hsC_R hδ.le
      rw [← Real.rpow_mul (by positivity)] at h1
      have hCδ : (C : ℝ) * δ ≤ 1 / 40 := by
        have : (C : ℝ) ≤ ((C + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ C
        have h1 : (C : ℝ) * δ ≤ ((C + 1 : ℕ) : ℝ) * δ := by gcongr
        linarith
      exact (h4R_le.trans h1).trans
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) hCδ)
    have hfast : (4 * rs ⟨0, hk⟩) ^ 9 ≤ ceilSqrt n := by
      have h1 : ((4 * (R - 1) : ℕ) : ℝ) ^ 9 ≤ (ceilSqrt n : ℝ) := by
        have h4sub : ((4 * (R - 1) : ℕ) : ℝ) ≤ (4 * R : ℝ) := by
          exact_mod_cast Nat.mul_le_mul_left 4 (Nat.sub_le R 1)
        have hpow9 : ((4 * (R - 1) : ℕ) : ℝ) ^ 9 ≤ (n : ℝ) ^ ((9 : ℝ) / 40) := by
          calc ((4 * (R - 1) : ℕ) : ℝ) ^ 9 ≤ ((n : ℝ) ^ ((1 : ℝ) / 40)) ^ 9 :=
                pow_le_pow_left₀ (by positivity) (h4sub.trans h4R_n) 9
            _ = (n : ℝ) ^ ((9 : ℝ) / 40) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        have hceil_ge : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (ceilSqrt n : ℝ) := by
          have hsq : (n : ℝ) ≤ (ceilSqrt n : ℝ) ^ 2 := by
            have := le_ceilSqrt_sq n
            rw [sq]; exact_mod_cast this
          have h2 := Real.rpow_le_rpow (by positivity) hsq (by positivity : (0 : ℝ) ≤ 1 / 2)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2
          simpa using h2
        have h9_le : (n : ℝ) ^ ((9 : ℝ) / 40) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by norm_num)
        exact (hpow9.trans h9_le).trans hceil_ge
      exact_mod_cast h1
    obtain ⟨ca, hca_eval, hca_size⟩ :=
      exists_iterMatrixGen_arithCircuit F hn1 hR1 hk (rs := rs)
        (fun _ => hRsub1) (fun _ => Nat.sub_le R 1) hfast
    refine ⟨ca, hca_eval, ?_⟩
    have hR_le_n : R ≤ n := by
      have h1 : (R : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 40) :=
        (by linarith : (R : ℝ) ≤ 4 * R).trans h4R_n
      have h2 : (n : ℝ) ^ ((1 : ℝ) / 40) ≤ (n : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1)
          (by norm_num : (1 : ℝ) / 40 ≤ 1)
      exact_mod_cast h1.trans h2
    have hlogR_le : Nat.log 2 R + 1 ≤ (C + 2) * (Nat.log 2 n + 1) := by
      have h1 : Nat.log 2 R + 1 ≤ Nat.log 2 n + 1 :=
        Nat.add_le_add_right (Nat.log_mono_right hR_le_n) 1
      exact h1.trans (Nat.le_mul_of_pos_left _ (by omega : 0 < C + 2))
    have hceil_sq : (ceilSqrt n) ^ 2 ≤ 4 * n := by
      have h1 : ceilSqrt n ≤ Nat.sqrt n + 1 := ceilSqrt_le_sqrt_add_one n
      have h2 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
      have h3 : Nat.sqrt n ≤ n := Nat.sqrt_le_self n
      calc (ceilSqrt n) ^ 2 ≤ (Nat.sqrt n + 1) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = Nat.sqrt n * Nat.sqrt n + 2 * Nat.sqrt n + 1 := by ring
        _ ≤ n + 2 * n + n := by omega
        _ = 4 * n := by ring
    have hinner_le : 1 + ((4 * R : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ ((1 : ℝ) / 2) * (2 * (R : ℝ)) ≤
        2 * (n : ℝ) := by
      have h4R' : ((4 * R : ℕ) : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 40) := by simpa using h4R_n
      have h2R' : 2 * (R : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 40) :=
        (by linarith : 2 * (R : ℝ) ≤ 4 * (R : ℝ)).trans h4R_n
      have hprod : ((4 * R : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ ((1 : ℝ) / 2) * (2 * (R : ℝ)) ≤ (n : ℝ) := by
        calc ((4 * R : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ ((1 : ℝ) / 2) * (2 * (R : ℝ))
            ≤ ((n : ℝ) ^ ((1 : ℝ) / 40)) ^ 2 * (n : ℝ) ^ ((1 : ℝ) / 2) *
                (n : ℝ) ^ ((1 : ℝ) / 40) := by gcongr
          _ = (n : ℝ) ^ ((23 : ℝ) / 40) := by
              have hpos : (0 : ℝ) < n := by positivity
              rw [sq, ← Real.rpow_add hpos, ← Real.rpow_add hpos, ← Real.rpow_add hpos]
              congr 1; norm_num
          _ ≤ (n : ℝ) := by
              simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1)
                (by norm_num : (23 : ℝ) / 40 ≤ 1)
      have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      linarith
    have hlog1 : 1 ≤ (Nat.log 2 n + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hmain_nat : 2 + 4640 * (10 * (Nat.log 2 R + 1) + 1) ^ 2 * (ceilSqrt n) ^ 2 ≤
        (2 + 4 * 4640 * (10 * (C + 2) + 1) ^ 2) * n * (Nat.log 2 n + 1) ^ 2 := by
      have h10 : 10 * (Nat.log 2 R + 1) + 1 ≤ (10 * (C + 2) + 1) * (Nat.log 2 n + 1) := by
        calc 10 * (Nat.log 2 R + 1) + 1
            ≤ 10 * ((C + 2) * (Nat.log 2 n + 1)) + (Nat.log 2 n + 1) := by omega
          _ = (10 * (C + 2) + 1) * (Nat.log 2 n + 1) := by ring
      have hsq10 : (10 * (Nat.log 2 R + 1) + 1) ^ 2 ≤
          (10 * (C + 2) + 1) ^ 2 * (Nat.log 2 n + 1) ^ 2 := by
        rw [← mul_pow]; exact Nat.pow_le_pow_left h10 2
      have h2n : 2 ≤ 2 * n * (Nat.log 2 n + 1) ^ 2 := by
        have h1 : 2 ≤ 2 * n := Nat.le_mul_of_pos_right 2 (by omega)
        exact h1.trans (Nat.le_mul_of_pos_right _ (by omega : 0 < (Nat.log 2 n + 1) ^ 2))
      calc 2 + 4640 * (10 * (Nat.log 2 R + 1) + 1) ^ 2 * (ceilSqrt n) ^ 2
          ≤ 2 * n * (Nat.log 2 n + 1) ^ 2 +
              4640 * ((10 * (C + 2) + 1) ^ 2 * (Nat.log 2 n + 1) ^ 2) * (4 * n) := by
            gcongr
        _ = (2 + 4 * 4640 * (10 * (C + 2) + 1) ^ 2) * n * (Nat.log 2 n + 1) ^ 2 := by ring
    have hfinalR : (ca.size : ℝ) ≤ ((K * n * (Nat.log 2 n + 1) ^ 2 : ℕ) : ℝ) := by
      have hk_sub : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
      have hlog1R : (1 : ℝ) ≤ ((Nat.log 2 n + 1) ^ 2 : ℕ) := by exact_mod_cast hlog1
      calc (ca.size : ℝ)
          ≤ ((2 + 4640 * (10 * (Nat.log 2 R + 1) + 1) ^ 2 * (ceilSqrt n) ^ 2 : ℕ) : ℝ) +
              ((k - 1 : ℕ) : ℝ) *
                (1 + ((4 * R : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ ((1 : ℝ) / 2) * (2 * (R : ℝ))) :=
            hca_size
        _ ≤ (((2 + 4 * 4640 * (10 * (C + 2) + 1) ^ 2) * n * (Nat.log 2 n + 1) ^ 2 : ℕ) : ℝ) +
              (k : ℝ) * (2 * (n : ℝ)) := by
            gcongr
        _ ≤ (((2 + 4 * 4640 * (10 * (C + 2) + 1) ^ 2) * n * (Nat.log 2 n + 1) ^ 2 : ℕ) : ℝ) +
              (k : ℝ) * (2 * (n : ℝ)) * (((Nat.log 2 n + 1) ^ 2 : ℕ) : ℝ) := by
            have : (k : ℝ) * (2 * (n : ℝ)) ≤
                (k : ℝ) * (2 * (n : ℝ)) * (((Nat.log 2 n + 1) ^ 2 : ℕ) : ℝ) :=
              le_mul_of_one_le_right (by positivity) hlog1R
            linarith
        _ = ((K * n * (Nat.log 2 n + 1) ^ 2 : ℕ) : ℝ) := by
            dsimp only [K]; push_cast; ring
    exact_mod_cast hfinalR

end RecursiveHSG

end Papers.arxiv_2112_00792
