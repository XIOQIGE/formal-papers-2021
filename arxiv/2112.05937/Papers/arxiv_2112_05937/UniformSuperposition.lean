module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengbin Wang, Zhimin Wang, Runhong He,
   Guolong Cui, Shangshang Shi, Ruimin Shang, Jiayun Li, Yanan Li, Wendong Li, Zhiqiang Wei,
   Yongjian Gu, "Black-Box Quantum State Preparation with Inverse Coefficients",
   arXiv:2112.05937, https://arxiv.org/abs/2112.05937, DOI:
   https://doi.org/10.1088/1367-2630/ac93a8. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.Measurement
public import Papers.arxiv_2112_05937.InverseCircuit

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix: Uniform Superposition Preparation and Rotation-Angle Error Analysis

Formalization of the Appendix (Fig. 3, Eqs. (11)–(15) — note duplicate equation labels
`(11), (10), (11), (12)` in the source PDF/TeX) of Wang et al., *Black-Box Quantum State
Preparation with Inverse Coefficients* (`arXiv:2112.05937`).

## Main definitions

* `UnifReg`: four-register computational basis `(I, D, anc1, anc2)` for Fig. 3.
* `unifPrepUnitary`, `unifPsiI`, `unifPsiComp`, `unifPsiRy`: step-by-step unitary circuit
  preparing the pre-amplification state `|ψ_{R_y}⟩` for any rotation angle `θ`.
* `idealAngle`: `θ = 2 arccos √(2^{l-2} / d)` for `2^{l-1} < d < 2^l`.
* `unifGoodState`: normalized target state `|ψ_unif⟩ |d⟩_D |0⟩_anc1 |0⟩_anc2`.
* `perturbedGoodAmp`: pre-amplification good-state amplitude `√(d / 2^l) cos(θ' / 2)`.

## Main results

* `uniformSuperpos_pow_two`: when `d = 2^l`, `H^{\otimes l} |0⟩ = |ψ_unif⟩`.
* `unifPsiI_eq`, `unifPsiComp_eq`, `unifPsiRy_eq`, `unifPsiRy_ideal_decomp`: exact step-by-step
  state evolution through Eq. (12) with initial good probability `1/4`.
* `uniformPrep_one_round_exact`: one round of standard amplitude amplification boosts the
  target state `|ψ_unif⟩` to probability `1` without measurement.
* `uniformPrep_one_round_perturbed_prob`: exact perturbed post-AA amplitude `3a - 4a³` and
  probability `(3a - 4a³)²` for any rotation angle `θ'`, preserving exact normalization of
  `|ψ_unif⟩` conditioned on `|0⟩_anc1 |0⟩_anc2`.
* `eq13_literal_sign_counterexample`, `eq13_upper_derivative_counterexample`: compiling
  counterexamples documenting the printed sign typo `θ - ε₀` and upper derivative interval
  boundary in Appendix Eqs. (13)–(14) (see `README.md` `## Formalization Notes`).
* `eq13_repaired_full`, `eq14_repaired`, `amplified_angle_interval`, `eq15_error_chain`:
  sharp repaired intermediate inequalities for Eqs. (13)–(15).
* `uniformPrep_perturbed_amplitude_and_prob`: unconditional amplitude lower bound
  `> 1 - 2³ ε₀²` (in fact `> 1 - 2 ε₀²`) and success probability lower bound `> 1 - 2⁴ ε₀²`
  for every `ε₀ > 0` and every `|θ' - θ| ≤ ε₀`.
-/

public section

namespace Papers.arxiv_2112_05937

open Cslib.Quantum Finset

/-! ### Power-of-2 Case -/

/-- When `d = 2^l`, `l` parallel Hadamard gates produce `|ψ_unif⟩ = 2^{-l/2} ∑_{i=0}^{2^l-1} |i⟩`
directly (Appendix, p. 5). -/
theorem uniformSuperpos_pow_two (l : ℕ) :
    hadamardUnitary l (ket (0 : Fin (2 ^ l))) = uniformIndexState (2 ^ l) := by
  rw [hadamardUnitary_ket_zero]
  ext i
  rw [uniformIndexState_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
  simp [ket_apply]

/-! ### Non-Power-of-2 Circuit (Fig. 3, Eqs. (11)–(12)) -/

/-- Four-register computational basis `(I, D, anc1, anc2)` for the Appendix circuit Fig. 3. -/
abbrev UnifReg (l : ℕ) : Type :=
  Fin (2 ^ l) × Fin (2 ^ l) × Bool × Bool

/-- Predicate identifying the marked target subspace `|0⟩_anc1 |0⟩_anc2`. -/
def unifGoodPred {l : ℕ} (p : UnifReg l) : Prop :=
  p.2.2 = (false, false)

instance {l : ℕ} : DecidablePred (@unifGoodPred l) :=
  fun p => inferInstanceAs (Decidable (p.2.2 = (false, false)))

/-- Coordinate equivalence isolating Reg. I (`Fin (2^l)`) inside `UnifReg l`. -/
def focusUnifI (l : ℕ) :
    UnifReg l ≃ (Fin (2 ^ l) × Bool × Bool) × Fin (2 ^ l) where
  toFun := fun ⟨i, y, a1, a2⟩ => ((y, a1, a2), i)
  invFun := fun ⟨⟨y, a1, a2⟩, i⟩ => (i, y, a1, a2)
  left_inv := fun ⟨_, _, _, _⟩ => rfl
  right_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl

/-- Coordinate equivalence isolating qubit `anc2` inside `UnifReg l`. -/
def focusUnifAnc2 (l : ℕ) :
    UnifReg l ≃ (Fin (2 ^ l) × Fin (2 ^ l) × Bool) × Bool where
  toFun := fun ⟨i, y, a1, a2⟩ => ((i, y, a1), a2)
  invFun := fun ⟨⟨i, y, a1⟩, a2⟩ => (i, y, a1, a2)
  left_inv := fun ⟨_, _, _, _⟩ => rfl
  right_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl

/-- Parallel Hadamard unitary `H^{\otimes l}` acting on Reg. I inside `UnifReg l`. -/
noncomputable def unifHadamardI (l : ℕ) :
    EuclideanSpace ℂ (UnifReg l) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (UnifReg l) :=
  (equivUnitary (focusUnifI l)).trans
    ((tensorRight (hadamardUnitary l)).trans (equivUnitary (focusUnifI l)).symm)

/-- Unitary preparing `|d⟩` on Reg. D (`y ↦ y + d mod 2^l`). -/
noncomputable def unifLoadD (l d : ℕ) (hd : d < 2 ^ l) :
    EuclideanSpace ℂ (UnifReg l) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (UnifReg l) :=
  permUnitary
    { toFun := fun ⟨i, y, a1, a2⟩ => (i, y + ⟨d, hd⟩, a1, a2)
      invFun := fun ⟨i, y, a1, a2⟩ => (i, y - ⟨d, hd⟩, a1, a2)
      left_inv := fun ⟨_, _, _, _⟩ => by simp
      right_inv := fun ⟨_, _, _, _⟩ => by simp }

/-- Comparator unitary marking `anc1` to `|0⟩` (`false`) if `i < y` and `|1⟩` (`true`) if
`y ≤ i` (starting from `|0⟩_anc1`). -/
noncomputable def unifCompUnitary (l : ℕ) :
    EuclideanSpace ℂ (UnifReg l) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (UnifReg l) :=
  permUnitary
    { toFun := fun ⟨i, y, a1, a2⟩ => (i, y, xor a1 (decide (y.val ≤ i.val)), a2)
      invFun := fun ⟨i, y, a1, a2⟩ => (i, y, xor a1 (decide (y.val ≤ i.val)), a2)
      left_inv := fun ⟨i, y, a1, _⟩ => by
        dsimp only
        cases a1 <;> cases decide (y.val ≤ i.val) <;> rfl
      right_inv := fun ⟨i, y, a1, _⟩ => by
        dsimp only
        cases a1 <;> cases decide (y.val ≤ i.val) <;> rfl }

/-- Single-qubit `R_y(θ)` rotation acting on `anc2` inside `UnifReg l`. -/
noncomputable def unifRyUnitary (l : ℕ) (θ : ℝ) :
    EuclideanSpace ℂ (UnifReg l) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (UnifReg l) :=
  (equivUnitary (focusUnifAnc2 l)).trans
    ((tensorRight (ryUnitary θ)).trans (equivUnitary (focusUnifAnc2 l)).symm)

/-- Full pre-amplification state-preparation unitary `A(θ)` of Fig. 3 (Steps (1)–(3)). -/
noncomputable def unifPrepUnitary (l d : ℕ) (hd : d < 2 ^ l) (θ : ℝ) :
    EuclideanSpace ℂ (UnifReg l) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (UnifReg l) :=
  (unifHadamardI l).trans ((unifLoadD l d hd).trans ((unifCompUnitary l).trans (unifRyUnitary l θ)))

/-- Initial all-zero state `|0⟩_I |0⟩_D |0⟩_anc1 |0⟩_anc2`. -/
noncomputable def unifStart (l : ℕ) : EuclideanSpace ℂ (UnifReg l) :=
  ket ((0 : Fin (2 ^ l)), (0 : Fin (2 ^ l)), false, false)

/-- Step (1) state `|ψ_I⟩` (Appendix Eq. (11), p. 5). -/
noncomputable def unifPsiI (l d : ℕ) (hd : d < 2 ^ l) : EuclideanSpace ℂ (UnifReg l) :=
  unifLoadD l d hd (unifHadamardI l (unifStart l))

/-- Step (2) state `|ψ_comp⟩` (Appendix Eq. (10), p. 5). -/
noncomputable def unifPsiComp (l d : ℕ) (hd : d < 2 ^ l) : EuclideanSpace ℂ (UnifReg l) :=
  unifCompUnitary l (unifPsiI l d hd)

/-- Step (3) state `|ψ_{R_y}⟩ = A(θ) |0⟩` (Appendix Eq. (11), p. 5). -/
noncomputable def unifPsiRy (l d : ℕ) (hd : d < 2 ^ l) (θ : ℝ) : EuclideanSpace ℂ (UnifReg l) :=
  unifPrepUnitary l d hd θ (unifStart l)

theorem norm_unifPsiRy (l d : ℕ) (hd : d < 2 ^ l) (θ : ℝ) :
    ‖unifPsiRy l d hd θ‖ = 1 := by
  rw [unifPsiRy, LinearIsometryEquiv.norm_map, unifStart, norm_ket]

/-- Step (1) expansion: `|ψ_I⟩ = 2^{-l/2} ∑_{i=0}^{2^l-1} |i, d, 0, 0⟩`. -/
theorem unifPsiI_eq (l d : ℕ) (hd : d < 2 ^ l) :
    unifPsiI l d hd =
      (((Real.sqrt ((2 ^ l : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ i : Fin (2 ^ l), ket (i, ⟨d, hd⟩, false, false) := by
  have hH : unifHadamardI l (unifStart l) =
      (((Real.sqrt ((2 ^ l : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ i : Fin (2 ^ l), ket (i, (0 : Fin (2 ^ l)), false, false) := by
    rw [unifHadamardI, unifStart, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
      equivUnitary_ket]
    have hk : ket (focusUnifI l ((0 : Fin (2 ^ l)), (0 : Fin (2 ^ l)), false, false)) =
        prodState (ket ((0 : Fin (2 ^ l)), false, false)) (ket (0 : Fin (2 ^ l))) := by
      rw [prodState_ket]
      rfl
    rw [hk, tensorRight_prodState, hadamardUnitary_ket_zero]
    have hprod : prodState (ket ((0 : Fin (2 ^ l)), false, false))
        ((((Real.sqrt ((2 ^ l : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) • ∑ i : Fin (2 ^ l), ket i) =
        (((Real.sqrt ((2 ^ l : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
          ∑ i : Fin (2 ^ l), ket (((0 : Fin (2 ^ l)), false, false), i) := by
      ext ⟨r, i⟩
      simp only [prodState_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, ket_apply,
        smul_eq_mul]
      by_cases hr : r = ((0 : Fin (2 ^ l)), false, false)
      · subst hr
        simp
      · simp [hr]
    rw [hprod, map_smul, map_sum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [equivUnitary_symm, equivUnitary_ket]
    rfl
  rw [unifPsiI, hH, map_smul, map_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [unifLoadD, permUnitary_ket]
  simp

/-- Step (2) expansion: `|ψ_comp⟩ = 2^{-l/2} (∑_{i < d} |i, d, 0, 0⟩ + ∑_{i ≥ d} |i, d, 1, 0⟩)`. -/
theorem unifPsiComp_eq (l d : ℕ) (hd : d < 2 ^ l) :
    unifPsiComp l d hd =
      (((Real.sqrt ((2 ^ l : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
        ((∑ i ∈ univ.filter (fun i : Fin (2 ^ l) => i.val < d),
            ket (i, ⟨d, hd⟩, false, false)) +
         (∑ i ∈ univ.filter (fun i : Fin (2 ^ l) => ¬(i.val < d)),
            ket (i, ⟨d, hd⟩, true, false))) := by
  rw [unifPsiComp, unifPsiI_eq, map_smul, map_sum,
    ← sum_filter_add_sum_filter_not univ (fun i : Fin (2 ^ l) => i.val < d)]
  congr 1
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    have hlt : i.val < d := (mem_filter.mp hi).2
    rw [unifCompUnitary, permUnitary_ket]
    simp only [Equiv.coe_fn_mk, Bool.false_xor]
    rw [decide_eq_false (not_le.mpr hlt)]
  · refine sum_congr rfl fun i hi => ?_
    have hge : d ≤ i.val := not_lt.mp (mem_filter.mp hi).2
    rw [unifCompUnitary, permUnitary_ket]
    simp only [Equiv.coe_fn_mk, Bool.false_xor]
    rw [decide_eq_true hge]

private theorem unifRyUnitary_ket_false (l : ℕ) (θ : ℝ)
    (i y : Fin (2 ^ l)) (a1 : Bool) :
    unifRyUnitary l θ (ket (i, y, a1, false)) =
      (Real.cos (θ / 2) : ℂ) • ket (i, y, a1, false) +
      (Real.sin (θ / 2) : ℂ) • ket (i, y, a1, true) := by
  rw [unifRyUnitary, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    equivUnitary_ket]
  have hk : ket (focusUnifAnc2 l (i, y, a1, false)) =
      prodState (ket (i, y, a1)) (ket false) := by
    rw [prodState_ket]
    rfl
  rw [hk, tensorRight_prodState, ryUnitary_ket_false]
  have hprod : prodState (ket (i, y, a1))
      ((Real.cos (θ / 2) : ℂ) • ket false + (Real.sin (θ / 2) : ℂ) • ket true) =
      (Real.cos (θ / 2) : ℂ) • ket ((i, y, a1), false) +
      (Real.sin (θ / 2) : ℂ) • ket ((i, y, a1), true) := by
    ext ⟨r, b⟩
    simp only [prodState_apply, PiLp.add_apply, PiLp.smul_apply, ket_apply, smul_eq_mul]
    by_cases hr : r = (i, y, a1)
    · subst hr
      cases b <;> simp
    · simp [hr]
  rw [hprod, map_add, map_smul, map_smul, equivUnitary_symm, equivUnitary_ket, equivUnitary_ket]
  rfl

/-- Step (3) expansion for any rotation angle `θ`: closed form of `|ψ_{R_y}⟩`. -/
theorem unifPsiRy_eq (l d : ℕ) (hd : d < 2 ^ l) (θ : ℝ) :
    unifPsiRy l d hd θ =
      (((Real.sqrt ((2 ^ l : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
        ((∑ i ∈ univ.filter (fun i : Fin (2 ^ l) => i.val < d),
            ((Real.cos (θ / 2) : ℂ) • ket (i, ⟨d, hd⟩, false, false) +
             (Real.sin (θ / 2) : ℂ) • ket (i, ⟨d, hd⟩, false, true))) +
         (∑ i ∈ univ.filter (fun i : Fin (2 ^ l) => ¬(i.val < d)),
            ((Real.cos (θ / 2) : ℂ) • ket (i, ⟨d, hd⟩, true, false) +
             (Real.sin (θ / 2) : ℂ) • ket (i, ⟨d, hd⟩, true, true)))) := by
  have hstep : unifPsiRy l d hd θ = unifRyUnitary l θ (unifPsiComp l d hd) := rfl
  rw [hstep, unifPsiComp_eq, map_smul, map_add, map_sum, map_sum]
  congr 1
  congr 1
  · refine sum_congr rfl fun i _ => unifRyUnitary_ket_false l θ i ⟨d, hd⟩ false
  · refine sum_congr rfl fun i _ => unifRyUnitary_ket_false l θ i ⟨d, hd⟩ true

/-- Normalized target state `|ψ_unif⟩ |d⟩_D |0⟩_anc1 |0⟩_anc2` embedded in `UnifReg l`. -/
noncomputable def unifGoodState (l d : ℕ) (hd : d < 2 ^ l) : EuclideanSpace ℂ (UnifReg l) :=
  (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) •
    ∑ i ∈ univ.filter (fun i : Fin (2 ^ l) => i.val < d), ket (i, ⟨d, hd⟩, false, false)

theorem unifGoodState_apply (l d : ℕ) (hd : d < 2 ^ l) (p : UnifReg l) :
    (unifGoodState l d hd).ofLp p =
      if p.1.val < d ∧ p.2 = (⟨d, hd⟩, false, false) then
        (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ)
      else 0 := by
  obtain ⟨i, y, a1, a2⟩ := p
  simp only [unifGoodState, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
  by_cases hcond : i.val < d ∧ (y, a1, a2) = (⟨d, hd⟩, false, false)
  · obtain ⟨hlt, rfl, rfl, rfl⟩ : i.val < d ∧ y = ⟨d, hd⟩ ∧ a1 = false ∧ a2 = false := by
      simpa using hcond
    rw [ite_eq_left ⟨hlt, rfl⟩, sum_eq_single i]
    · simp [ket_apply]
    · intro i' _ hi'
      rw [ket_apply, ite_eq_right]
      intro h
      exact hi' (congrArg Prod.fst h).symm
    · intro hnot
      exact absurd (mem_filter.mpr ⟨mem_univ i, hlt⟩) hnot
  · rw [ite_eq_right hcond]
    have hzero : ∑ i' ∈ univ.filter (fun i' : Fin (2 ^ l) => i'.val < d),
        (ket (i', ⟨d, hd⟩, false, false)).ofLp (i, y, a1, a2) = 0 := by
      refine sum_eq_zero fun i' hi' => ?_
      rw [ket_apply, ite_eq_right]
      intro h
      have h1 : i = i' := congrArg Prod.fst h
      have h2 : (y, a1, a2) = (⟨d, hd⟩, false, false) := congrArg Prod.snd h
      subst h1
      exact hcond ⟨(mem_filter.mp hi').2, h2⟩
    rw [hzero, mul_zero]

private theorem card_filter_lt_fin {N d : ℕ} (hd : d ≤ N) :
    (univ.filter (fun i : Fin N => i.val < d)).card = d := by
  have hcard : (univ.filter (fun i : Fin N => i.val < d)).card = (range d).card := by
    refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
    · intro i hi
      exact mem_range.mpr (mem_filter.mp hi).2
    · intro a _ b _ h
      exact Fin.ext h
    · intro k hk
      have hk' : k < d := mem_range.mp hk
      exact ⟨⟨k, lt_of_lt_of_le hk' hd⟩, mem_filter.mpr ⟨mem_univ _, hk'⟩, rfl⟩
  rw [hcard, card_range]

theorem norm_unifGoodState {l d : ℕ} (hd0 : 0 < d) (hd : d < 2 ^ l) :
    ‖unifGoodState l d hd‖ = 1 := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd0
  let S := univ.filter (fun i : Fin (2 ^ l) => i.val < d)
  let emb : Fin (2 ^ l) → UnifReg l := fun i => (i, ⟨d, hd⟩, false, false)
  have hsq : ‖unifGoodState l d hd‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, ← sum_subset (subset_univ (S.image emb))]
    · rw [sum_image (fun a _ b _ h => congrArg Prod.fst h)]
      have hval : ∀ i ∈ S, ‖(unifGoodState l d hd).ofLp (emb i)‖ ^ 2 = (d : ℝ)⁻¹ := by
        intro i hi
        rw [unifGoodState_apply, ite_eq_left ⟨(mem_filter.mp hi).2, rfl⟩,
          Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (le_of_lt hd')]
      rw [sum_congr rfl hval, sum_const, nsmul_eq_mul, card_filter_lt_fin (le_of_lt hd)]
      exact mul_inv_cancel₀ (ne_of_gt hd')
    · intro p _ hnot
      rw [unifGoodState_apply, ite_eq_right]
      · simp
      · rintro ⟨hlt, hp2⟩
        obtain ⟨i, y, a1, a2⟩ := p
        obtain ⟨rfl, rfl, rfl⟩ : y = ⟨d, hd⟩ ∧ a1 = false ∧ a2 = false := by simpa using hp2
        exact hnot (Finset.mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, hlt⟩, rfl⟩)
  nlinarith [norm_nonneg (unifGoodState l d hd)]

/-- Pre-amplification good-state amplitude `a(θ) = √(d / 2^l) cos(θ / 2)`. -/
noncomputable def perturbedGoodAmp (l d : ℕ) (θ : ℝ) : ℝ :=
  Real.sqrt ((d : ℝ) / ((2 ^ l : ℕ) : ℝ)) * Real.cos (θ / 2)

/-- Exact amplitude of `|ψ_{R_y}(θ)⟩` on the marked subspace `|0⟩_anc1 |0⟩_anc2`: for every
basis state `p` with `unifGoodPred p`, `ψ_{R_y}(p) = a(θ) * |ψ_good⟩(p)`. -/
theorem unifPsiRy_apply_of_good {l d : ℕ} (hd0 : 0 < d) (hd : d < 2 ^ l) (θ : ℝ)
    {p : UnifReg l} (hp : unifGoodPred p) :
    (unifPsiRy l d hd θ).ofLp p =
      (perturbedGoodAmp l d θ : ℂ) * (unifGoodState l d hd).ofLp p := by
  obtain ⟨i, y, a1, a2⟩ := p
  obtain ⟨rfl, rfl⟩ : a1 = false ∧ a2 = false := by simpa [unifGoodPred] using hp
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd0
  rw [unifPsiRy_eq, unifGoodState_apply]
  simp only [PiLp.smul_apply, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
  have hge0 : ∑ i' ∈ univ.filter (fun i' : Fin (2 ^ l) => ¬(i'.val < d)),
      ((Real.cos (θ / 2) : ℂ) * (ket (i', ⟨d, hd⟩, true, false)).ofLp (i, y, false, false) +
       (Real.sin (θ / 2) : ℂ) * (ket (i', ⟨d, hd⟩, true, true)).ofLp (i, y, false, false)) = 0 := by
    refine sum_eq_zero fun i' _ => ?_
    have h1 : (ket (i', ⟨d, hd⟩, true, false)).ofLp (i, y, false, false) = 0 := by
      rw [ket_apply, ite_eq_right]
      intro h
      exact Bool.false_ne_true (congrArg (fun q : UnifReg l => q.2.2.1) h)
    have h2 : (ket (i', ⟨d, hd⟩, true, true)).ofLp (i, y, false, false) = 0 := by
      rw [ket_apply, ite_eq_right]
      intro h
      exact Bool.false_ne_true (congrArg (fun q : UnifReg l => q.2.2.1) h)
    rw [h1, h2, mul_zero, mul_zero, add_zero]
  rw [hge0, add_zero]
  by_cases hcond : i.val < d ∧ (y, false, false) = (⟨d, hd⟩, false, false)
  · obtain ⟨hlt, rfl⟩ : i.val < d ∧ y = ⟨d, hd⟩ := by simpa using hcond
    rw [ite_eq_left ⟨hlt, rfl⟩, sum_eq_single i]
    · have h2 : (ket (i, (⟨d, hd⟩ : Fin (2 ^ l)), false, true)).ofLp
          (i, (⟨d, hd⟩ : Fin (2 ^ l)), false, false) = 0 := by
        rw [ket_apply, ite_eq_right]
        intro h
        exact Bool.false_ne_true (congrArg (fun q : UnifReg l => q.2.2.2) h)
      rw [ket_apply, ite_eq_left rfl, h2, mul_one, mul_zero, add_zero]
      rw [perturbedGoodAmp]
      norm_cast
      rw [Real.sqrt_div (le_of_lt hd')]
      have hsd : Real.sqrt (d : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd')
      field_simp
    · intro i' _ hi'
      have h1 : (ket (i', (⟨d, hd⟩ : Fin (2 ^ l)), false, false)).ofLp
          (i, (⟨d, hd⟩ : Fin (2 ^ l)), false, false) = 0 := by
        rw [ket_apply, ite_eq_right]
        intro h
        exact hi' (congrArg Prod.fst h).symm
      have h2 : (ket (i', (⟨d, hd⟩ : Fin (2 ^ l)), false, true)).ofLp
          (i, (⟨d, hd⟩ : Fin (2 ^ l)), false, false) = 0 := by
        rw [ket_apply, ite_eq_right]
        intro h
        exact hi' (congrArg Prod.fst h).symm
      rw [h1, h2, mul_zero, mul_zero, add_zero]
    · intro hnot
      exact absurd (mem_filter.mpr ⟨mem_univ i, hlt⟩) hnot
  · rw [ite_eq_right hcond, mul_zero]
    have hzero : ∑ i' ∈ univ.filter (fun i' : Fin (2 ^ l) => i'.val < d),
        ((Real.cos (θ / 2) : ℂ) * (ket (i', ⟨d, hd⟩, false, false)).ofLp (i, y, false, false) +
         (Real.sin (θ / 2) : ℂ) * (ket (i', ⟨d, hd⟩, false, true)).ofLp (i, y, false, false)) =
        0 := by
      refine sum_eq_zero fun i' hi' => ?_
      have h1 : (ket (i', ⟨d, hd⟩, false, false)).ofLp (i, y, false, false) = 0 := by
        rw [ket_apply, ite_eq_right]
        intro h
        have hi_eq : i = i' := congrArg Prod.fst h
        have hy_eq : y = ⟨d, hd⟩ := congrArg (fun q : UnifReg l => q.2.1) h
        subst hi_eq hy_eq
        exact hcond ⟨(mem_filter.mp hi').2, rfl⟩
      have h2 : (ket (i', ⟨d, hd⟩, false, true)).ofLp (i, y, false, false) = 0 := by
        rw [ket_apply, ite_eq_right]
        intro h
        exact Bool.false_ne_true (congrArg (fun q : UnifReg l => q.2.2.2) h)
      rw [h1, h2, mul_zero, mul_zero, add_zero]
    rw [hzero, mul_zero]

/-- Exact pre-amplification decomposition for any angle `θ`:
`|ψ_{R_y}(θ)⟩ = a(θ) |ψ_good⟩ + b |ψ_bad⟩` with `|ψ_bad⟩` unit and orthogonal to
`|0⟩_anc1 |0⟩_anc2`, and `a(θ)² + b² = 1`. -/
theorem unifPsiRy_decomp {l d : ℕ} (hd0 : 0 < d) (hd : d < 2 ^ l) (θ : ℝ) :
    let a := perturbedGoodAmp l d θ
    let b := Real.sqrt (1 - a ^ 2)
    ∃ ψBad : EuclideanSpace ℂ (UnifReg l),
      ‖ψBad‖ = 1 ∧
      (∀ p, unifGoodPred p → ψBad.ofLp p = 0) ∧
      a ^ 2 + b ^ 2 = 1 ∧
      unifPsiRy l d hd θ = (a : ℂ) • unifGoodState l d hd + (b : ℂ) • ψBad := by
  intro a b
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd0
  have hpow : (0 : ℝ) < ((2 ^ l : ℕ) : ℝ) := by positivity
  have ha_sq_le : a ^ 2 < 1 := by
    have hd_lt : (d : ℝ) / ((2 ^ l : ℕ) : ℝ) < 1 := (div_lt_one hpow).mpr (by exact_mod_cast hd)
    have hcos_le : Real.cos (θ / 2) ^ 2 ≤ 1 := Real.cos_sq_le_one _
    have hsq : a ^ 2 = ((d : ℝ) / ((2 ^ l : ℕ) : ℝ)) * Real.cos (θ / 2) ^ 2 := by
      simp only [a, perturbedGoodAmp, mul_pow,
        Real.sq_sqrt (div_nonneg (le_of_lt hd') (le_of_lt hpow))]
    nlinarith [div_pos hd' hpow]
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have hab : a ^ 2 + b ^ 2 = 1 := by
    simp only [b, Real.sq_sqrt (by linarith : 0 ≤ 1 - a ^ 2)]
    ring
  let vBad : EuclideanSpace ℂ (UnifReg l) :=
    unifPsiRy l d hd θ - (a : ℂ) • unifGoodState l d hd
  have hvBad_supp : ∀ p, unifGoodPred p → vBad.ofLp p = 0 := by
    intro p hp
    rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, unifPsiRy_apply_of_good hd0 hd θ hp, sub_self]
  have hG_supp : ∀ p, ¬unifGoodPred p → (unifGoodState l d hd).ofLp p = 0 := by
    intro p hp
    obtain ⟨i, y, a1, a2⟩ := p
    rw [unifGoodState_apply, ite_eq_right]
    rintro ⟨_, h2⟩
    have : (a1, a2) = (false, false) := congrArg Prod.snd h2
    exact hp this
  have hprob_good : measureProb (unifPsiRy l d hd θ) (univ.filter unifGoodPred) = a ^ 2 := by
    rw [measureProb]
    have hterm : ∀ p ∈ univ.filter (@unifGoodPred l),
        ‖(unifPsiRy l d hd θ).ofLp p‖ ^ 2 = a ^ 2 * ‖(unifGoodState l d hd).ofLp p‖ ^ 2 := by
      intro p hp
      rw [unifPsiRy_apply_of_good hd0 hd θ (mem_filter.mp hp).2, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, mul_pow, sq_abs]
    rw [sum_congr rfl hterm, ← mul_sum]
    have hsumG : ∑ p ∈ univ.filter (@unifGoodPred l), ‖(unifGoodState l d hd).ofLp p‖ ^ 2 = 1 := by
      have := (EuclideanSpace.norm_sq_eq (unifGoodState l d hd)).symm
      rw [norm_unifGoodState hd0 hd, one_pow,
        ← sum_filter_add_sum_filter_not univ unifGoodPred] at this
      have h0 : ∑ p ∈ univ.filter (fun p => ¬@unifGoodPred l p),
          ‖(unifGoodState l d hd).ofLp p‖ ^ 2 = 0 :=
        sum_eq_zero fun p hp => by simp [hG_supp p (mem_filter.mp hp).2]
      linarith
    rw [hsumG, mul_one]
  have hvBad_norm : ‖vBad‖ = b := by
    have hsq : ‖vBad‖ ^ 2 = b ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, ← sum_filter_add_sum_filter_not univ unifGoodPred]
      have h0 : ∑ p ∈ univ.filter (@unifGoodPred l), ‖vBad.ofLp p‖ ^ 2 = 0 :=
        sum_eq_zero fun p hp => by simp [hvBad_supp p (mem_filter.mp hp).2]
      rw [h0, zero_add]
      have hcompl_eq : univ.filter (fun p : UnifReg l => ¬unifGoodPred p) =
          (univ.filter unifGoodPred)ᶜ := by ext p; simp
      have hterm : ∑ p ∈ univ.filter (fun p : UnifReg l => ¬unifGoodPred p), ‖vBad.ofLp p‖ ^ 2 =
          measureProb (unifPsiRy l d hd θ) (univ.filter unifGoodPred)ᶜ := by
        rw [hcompl_eq, measureProb]
        refine sum_congr rfl fun p hp => ?_
        have hnp : ¬unifGoodPred p := by simpa using hp
        simp [vBad, hG_supp p hnp]
      rw [hterm, measureProb_compl, norm_unifPsiRy, one_pow, hprob_good]
      linarith
    nlinarith [norm_nonneg vBad]
  let ψBad : EuclideanSpace ℂ (UnifReg l) := (((b⁻¹ : ℝ) : ℂ)) • vBad
  refine ⟨ψBad, ?_, ?_, hab, ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb_pos),
      hvBad_norm, inv_mul_cancel₀ (ne_of_gt hb_pos)]
  · intro p hp
    simp [ψBad, hvBad_supp p hp]
  · have hmul : (b : ℂ) • ψBad = vBad := by
      rw [smul_smul]
      have h1 : (b : ℂ) * ((b⁻¹ : ℝ) : ℂ) = 1 := by
        norm_cast
        exact mul_inv_cancel₀ (ne_of_gt hb_pos)
      rw [h1, one_smul]
    rw [hmul, add_sub_cancel]

/-- Exact one-round amplitude amplification on `|ψ_{R_y}(θ)⟩` for any rotation angle `θ`:
the good-state amplitude becomes `3a - 4a³` (with `a = √(d / 2^l) cos(θ/2)`), the probability of
measuring `|0⟩_anc1 |0⟩_anc2` is `(3a - 4a³)²`, and the conditioned good-state vector remains
proportional to the exact uniform superposition `|ψ_unif⟩` (Appendix, p. 5–6). -/
theorem uniformPrep_one_round_perturbed_prob {l d : ℕ} (hd0 : 0 < d) (hd : d < 2 ^ l) (θ : ℝ) :
    let ψ := unifPsiRy l d hd θ
    let hψ : ‖ψ‖ = 1 := norm_unifPsiRy l d hd θ
    let a := perturbedGoodAmp l d θ
    (∀ p, unifGoodPred p →
      (ampAmpStep ψ hψ unifGoodPred ψ).ofLp p =
        ((3 * a - 4 * a ^ 3 : ℝ) : ℂ) * (unifGoodState l d hd).ofLp p) ∧
    measureProb (ampAmpStep ψ hψ unifGoodPred ψ) (univ.filter unifGoodPred) =
      (3 * a - 4 * a ^ 3) ^ 2 := by
  intro ψ hψ a
  obtain ⟨ψBad, hB_norm, hB_supp, hab, hdecomp⟩ := unifPsiRy_decomp hd0 hd θ
  have hG_norm : ‖unifGoodState l d hd‖ = 1 := norm_unifGoodState hd0 hd
  have hG_supp : ∀ p, ¬unifGoodPred p → (unifGoodState l d hd).ofLp p = 0 := by
    intro p hp
    obtain ⟨i, y, a1, a2⟩ := p
    rw [unifGoodState_apply, ite_eq_right]
    rintro ⟨_, h2⟩
    exact hp (congrArg Prod.snd h2)
  have hamp := ampAmpStep_decomp hψ hdecomp hG_norm hB_norm hG_supp hB_supp hab
  constructor
  · intro p hp
    rw [hamp, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, hB_supp p hp, smul_zero, add_zero,
      smul_eq_mul]
  · rw [measureProb]
    have hterm : ∀ p ∈ univ.filter (@unifGoodPred l),
        ‖(ampAmpStep ψ hψ unifGoodPred ψ).ofLp p‖ ^ 2 =
          (3 * a - 4 * a ^ 3) ^ 2 * ‖(unifGoodState l d hd).ofLp p‖ ^ 2 := by
      intro p hp
      rw [hamp, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
        hB_supp p (mem_filter.mp hp).2, smul_zero, add_zero, norm_smul, Complex.norm_real,
        Real.norm_eq_abs, mul_pow, sq_abs]
    rw [sum_congr rfl hterm, ← mul_sum]
    have hsumG : ∑ p ∈ univ.filter (@unifGoodPred l), ‖(unifGoodState l d hd).ofLp p‖ ^ 2 = 1 := by
      have := (EuclideanSpace.norm_sq_eq (unifGoodState l d hd)).symm
      rw [hG_norm, one_pow, ← sum_filter_add_sum_filter_not univ unifGoodPred] at this
      have h0 : ∑ p ∈ univ.filter (fun p => ¬@unifGoodPred l p),
          ‖(unifGoodState l d hd).ofLp p‖ ^ 2 = 0 :=
        sum_eq_zero fun p hp => by simp [hG_supp p (mem_filter.mp hp).2]
      linarith
    rw [hsumG, mul_one]

/-! ### Ideal Angle `θ = 2 arccos √(2^{l-2} / d)` and Exact 1-Round Amplification -/

/-- Ideal rotation angle `θ = 2 arccos √(2^{l-2} / d)` (Appendix, Step (3)). -/
noncomputable def idealAngle (l d : ℕ) : ℝ :=
  2 * Real.arccos (Real.sqrt (((2 ^ (l - 2) : ℕ) : ℝ) / (d : ℝ)))

private theorem two_le_of_between_pow {l d : ℕ} (hlo : 2 ^ (l - 1) < d) (hhi : d < 2 ^ l) :
    2 ≤ l := by
  by_contra h
  have hl : l = 0 ∨ l = 1 := by omega
  rcases hl with rfl | rfl <;> norm_num at hlo hhi <;> omega

private theorem pow_sub_two_mul_four {l : ℕ} (hl : 2 ≤ l) :
    4 * 2 ^ (l - 2) = 2 ^ l := by
  have : 2 ^ l = 2 ^ (2 + (l - 2)) := by congr 1; omega
  rw [this, pow_add]
  norm_num

private theorem pos_of_pow_lt {l d : ℕ} (hlo : 2 ^ (l - 1) < d) : 0 < d :=
  lt_of_le_of_lt (Nat.zero_le _) hlo

private theorem arccos_half_eq : Real.arccos (1 / 2 : ℝ) = Real.pi / 3 := by
  rw [← Real.cos_pi_div_three,
    Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]

private theorem arccos_sqrt_two_div_two_eq :
    Real.arccos (Real.sqrt 2 / 2 : ℝ) = Real.pi / 4 := by
  rw [← Real.cos_pi_div_four,
    Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]

private theorem arcsin_half_eq : Real.arcsin (1 / 2 : ℝ) = Real.pi / 6 := by
  rw [← Real.sin_pi_div_six,
    Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]

private theorem abs_sin_lt_abs_of_ne_zero {u : ℝ} (hu : u ≠ 0) : |Real.sin u| < |u| := by
  have hpos : 0 < |u| := abs_pos.mpr hu
  have hsin_eq : |Real.sin u| = |Real.sin (abs u)| := by
    rcases le_total 0 u with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, Real.sin_neg, abs_neg]
  rw [hsin_eq]
  by_cases hnn : 0 ≤ Real.sin (abs u)
  · rw [abs_of_nonneg hnn]
    exact Real.sin_lt hpos
  · push Not at hnn
    have hgt : Real.pi < abs u := by
      by_contra hle
      push Not at hle
      linarith [Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt hpos) hle]
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    rw [abs_of_neg hnn]
    linarith [Real.neg_one_le_sin (abs u)]

/-- Range of `cos(θ/2)`, `θ/2`, and `sin(θ/2)` for `2^{l-1} < d < 2^l` (Appendix, p. 5). -/
theorem idealAngle_bounds {l d : ℕ} (hlo : 2 ^ (l - 1) < d) (hhi : d < 2 ^ l) :
    1 / 2 < Real.cos (idealAngle l d / 2) ∧
    Real.cos (idealAngle l d / 2) < 1 / Real.sqrt 2 ∧
    Real.pi / 4 < idealAngle l d / 2 ∧
    idealAngle l d / 2 < Real.pi / 3 ∧
    Real.sqrt 2 / 2 < Real.sin (idealAngle l d / 2) ∧
    Real.sin (idealAngle l d / 2) < Real.sqrt 3 / 2 := by
  have hl : 2 ≤ l := two_le_of_between_pow hlo hhi
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr (pos_of_pow_lt hlo)
  have h4 : (4 : ℝ) * ((2 ^ (l - 2) : ℕ) : ℝ) = ((2 ^ l : ℕ) : ℝ) := by
    exact_mod_cast pow_sub_two_mul_four hl
  have h2 : (2 : ℝ) * ((2 ^ (l - 2) : ℕ) : ℝ) = ((2 ^ (l - 1) : ℕ) : ℝ) := by
    have : 2 * 2 ^ (l - 2) = 2 ^ (l - 1) := by
      have hpow : l - 1 = 1 + (l - 2) := by omega
      rw [hpow, pow_add, pow_one]
    exact_mod_cast this
  have hratio_lo : (1 / 4 : ℝ) < ((2 ^ (l - 2) : ℕ) : ℝ) / (d : ℝ) := by
    rw [div_lt_div_iff₀ (by norm_num) hd0]
    have hhi' : (d : ℝ) < ((2 ^ l : ℕ) : ℝ) := by exact_mod_cast hhi
    linarith
  have hratio_hi : ((2 ^ (l - 2) : ℕ) : ℝ) / (d : ℝ) < 1 / 2 := by
    rw [div_lt_div_iff₀ hd0 (by norm_num)]
    have hlo' : ((2 ^ (l - 1) : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast hlo
    linarith
  have hsqrt_lo : (1 / 2 : ℝ) < Real.sqrt (((2 ^ (l - 2) : ℕ) : ℝ) / (d : ℝ)) := by
    have : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [this]
    exact Real.sqrt_lt_sqrt (by norm_num) hratio_lo
  have hsqrt_hi : Real.sqrt (((2 ^ (l - 2) : ℕ) : ℝ) / (d : ℝ)) < 1 / Real.sqrt 2 := by
    have h1 : (1 / Real.sqrt 2 : ℝ) = Real.sqrt (1 / 2) := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
    rw [h1]
    exact Real.sqrt_lt_sqrt (by positivity) hratio_hi
  have hsqrt_le1 : Real.sqrt (((2 ^ (l - 2) : ℕ) : ℝ) / (d : ℝ)) ≤ 1 := by
    have hle : 1 / Real.sqrt 2 ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
    linarith
  have hhalf : idealAngle l d / 2 =
      Real.arccos (Real.sqrt (((2 ^ (l - 2) : ℕ) : ℝ) / (d : ℝ))) := by
    rw [idealAngle]
    ring
  have hcos : Real.cos (idealAngle l d / 2) =
      Real.sqrt (((2 ^ (l - 2) : ℕ) : ℝ) / (d : ℝ)) := by
    rw [hhalf]
    exact Real.cos_arccos (by linarith) hsqrt_le1
  have hangle_lo : Real.pi / 4 < idealAngle l d / 2 := by
    rw [hhalf, ← arccos_sqrt_two_div_two_eq]
    have hinv : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
      rw [div_eq_div_iff (ne_of_gt (Real.sqrt_pos.mpr (by norm_num))) (by norm_num)]
      linarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hle1 : Real.sqrt 2 / 2 ≤ 1 := by
      have h2 : Real.sqrt 2 ≤ 2 := by
        calc Real.sqrt 2 ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
          _ = 2 := Real.sqrt_sq (by norm_num)
      linarith
    exact Real.arccos_lt_arccos (by linarith) (by linarith) hle1
  have hangle_hi : idealAngle l d / 2 < Real.pi / 3 := by
    rw [hhalf, ← arccos_half_eq]
    exact Real.arccos_lt_arccos (by norm_num) hsqrt_lo hsqrt_le1
  have hsin_lo : Real.sqrt 2 / 2 < Real.sin (idealAngle l d / 2) := by
    rw [← Real.sin_pi_div_four]
    exact Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      hangle_lo
  have hsin_hi : Real.sin (idealAngle l d / 2) < Real.sqrt 3 / 2 := by
    rw [← Real.sin_pi_div_three]
    exact Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      hangle_hi
  exact ⟨by linarith, by linarith, hangle_lo, hangle_hi, hsin_lo, hsin_hi⟩

/-- At the ideal angle `θ = 2 arccos √(2^{l-2} / d)`, the pre-amplification good-state amplitude
equals `1/2` identically (Appendix Eq. (12)). -/
theorem perturbedGoodAmp_ideal {l d : ℕ} (hlo : 2 ^ (l - 1) < d) (hhi : d < 2 ^ l) :
    perturbedGoodAmp l d (idealAngle l d) = 1 / 2 := by
  have hl : 2 ≤ l := two_le_of_between_pow hlo hhi
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr (pos_of_pow_lt hlo)
  have h4 : (4 : ℝ) * ((2 ^ (l - 2) : ℕ) : ℝ) = ((2 ^ l : ℕ) : ℝ) := by
    exact_mod_cast pow_sub_two_mul_four hl
  have hcos : Real.cos (idealAngle l d / 2) =
      Real.sqrt (((2 ^ (l - 2) : ℕ) : ℝ) / (d : ℝ)) := by
    rw [idealAngle, mul_div_cancel_left₀ _ (by norm_num)]
    have hsq : Real.sqrt (((2 ^ (l - 2) : ℕ) : ℝ) / (d : ℝ)) ≤ 1 := by
      have h1 : (1 / Real.sqrt 2 : ℝ) ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
      have hlt : Real.sqrt (((2 ^ (l - 2) : ℕ) : ℝ) / (d : ℝ)) < 1 / Real.sqrt 2 := by
        have h1' : (1 / Real.sqrt 2 : ℝ) = Real.sqrt (1 / 2) := by
          rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
        rw [h1']
        apply Real.sqrt_lt_sqrt (by positivity)
        have h2 : (2 : ℝ) * ((2 ^ (l - 2) : ℕ) : ℝ) = ((2 ^ (l - 1) : ℕ) : ℝ) := by
          have : 2 * 2 ^ (l - 2) = 2 ^ (l - 1) := by
            have hpow' : l - 1 = 1 + (l - 2) := by omega
            rw [hpow', pow_add, pow_one]
          exact_mod_cast this
        rw [div_lt_div_iff₀ hd0 (by norm_num)]
        have hlo' : ((2 ^ (l - 1) : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast hlo
        linarith
      linarith
    exact Real.cos_arccos (by linarith [Real.sqrt_nonneg (((2 ^ (l - 2) : ℕ) : ℝ) / (d : ℝ))]) hsq
  rw [perturbedGoodAmp, hcos, ← Real.sqrt_mul (by positivity)]
  have hprod : ((d : ℝ) / ((2 ^ l : ℕ) : ℝ)) * (((2 ^ (l - 2) : ℕ) : ℝ) / (d : ℝ)) = 1 / 4 := by
    field_simp
    linarith
  rw [hprod, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Appendix Main Theorem (Eq. (12) & p. 5): for any `2^{l-1} < d < 2^l`, the pre-amplification
state has exact good-state probability `1/4`, and **one round** of standard amplitude
amplification produces the exact uniform superposition `|ψ_unif⟩ |d⟩_D |0⟩_anc1 |0⟩_anc2` with
probability `1` (requiring no measurement). -/
theorem uniformPrep_one_round_exact {l d : ℕ} (hlo : 2 ^ (l - 1) < d) (hhi : d < 2 ^ l) :
    let ψ := unifPsiRy l d hhi (idealAngle l d)
    let hψ : ‖ψ‖ = 1 := norm_unifPsiRy l d hhi (idealAngle l d)
    measureProb ψ (univ.filter unifGoodPred) = 1 / 4 ∧
    ampAmpStep ψ hψ unifGoodPred ψ = unifGoodState l d hhi ∧
    measureProb (ampAmpStep ψ hψ unifGoodPred ψ) (univ.filter unifGoodPred) = 1 := by
  intro ψ hψ
  have hd0 : 0 < d := pos_of_pow_lt hlo
  have ha : perturbedGoodAmp l d (idealAngle l d) = 1 / 2 := perturbedGoodAmp_ideal hlo hhi
  obtain ⟨ψBad, hB_norm, hB_supp, hab, hdecomp⟩ := unifPsiRy_decomp hd0 hhi (idealAngle l d)
  rw [ha] at hab hdecomp
  have hG_norm : ‖unifGoodState l d hhi‖ = 1 := norm_unifGoodState hd0 hhi
  have hG_supp : ∀ p, ¬unifGoodPred p → (unifGoodState l d hhi).ofLp p = 0 := by
    intro p hp
    obtain ⟨i, y, a1, a2⟩ := p
    rw [unifGoodState_apply, ite_eq_right]
    rintro ⟨_, h2⟩
    exact hp (congrArg Prod.snd h2)
  have hexact : ampAmpStep ψ hψ unifGoodPred ψ = unifGoodState l d hhi :=
    ampAmpStep_exact_half hψ hdecomp hG_norm hB_norm hG_supp hB_supp hab
  have hprob_after :
      measureProb (ampAmpStep ψ hψ unifGoodPred ψ) (univ.filter unifGoodPred) = 1 := by
    have h := (uniformPrep_one_round_perturbed_prob hd0 hhi (idealAngle l d)).2
    rw [ha] at h
    norm_num at h
    exact h
  have hprob_before : measureProb ψ (univ.filter unifGoodPred) = 1 / 4 := by
    rw [measureProb]
    have hterm : ∀ p ∈ univ.filter (@unifGoodPred l),
        ‖ψ.ofLp p‖ ^ 2 = (1 / 4 : ℝ) * ‖(unifGoodState l d hhi).ofLp p‖ ^ 2 := by
      intro p hp
      rw [unifPsiRy_apply_of_good hd0 hhi (idealAngle l d) (mem_filter.mp hp).2, ha, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      norm_num
    rw [sum_congr rfl hterm, ← mul_sum]
    have hsumG : ∑ p ∈ univ.filter (@unifGoodPred l), ‖(unifGoodState l d hhi).ofLp p‖ ^ 2 = 1 := by
      have := (EuclideanSpace.norm_sq_eq (unifGoodState l d hhi)).symm
      rw [hG_norm, one_pow, ← sum_filter_add_sum_filter_not univ unifGoodPred] at this
      have h0 : ∑ p ∈ univ.filter (fun p => ¬@unifGoodPred l p),
          ‖(unifGoodState l d hhi).ofLp p‖ ^ 2 = 0 :=
        sum_eq_zero fun p hp => by simp [hG_supp p (mem_filter.mp hp).2]
      linarith
    rw [hsumG, mul_one]
  exact ⟨hprob_before, hexact, hprob_after⟩

/-! ### Counterexamples to Printed Eqs. (13)–(14) (Documented in `## Formalization Notes`) -/

/-- Counterexample to the literal sign in Appendix Eqs. (13) and (14) (`arXiv:2112.05937`, p. 5):
on `l = 2, d = 3` (`2^1 < 3 < 2^2`) with `ε₀ = 1/10`, because `cos` is strictly decreasing on
`[0, π]` and `θ / 2 ∈ (π / 4, π / 3)`, the printed difference `cos(θ/2) - cos((θ - ε₀)/2)` is
strictly negative (violating `ε₀ / 4 < cos(θ/2) - cos((θ - ε₀)/2)`). -/
theorem eq13_literal_sign_counterexample :
    2 ^ (2 - 1) < 3 ∧ 3 < 2 ^ 2 ∧
    Real.cos (idealAngle 2 3 / 2) - Real.cos ((idealAngle 2 3 - 1 / 10) / 2) < 0 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  obtain ⟨_, _, hlo, hhi, _, _⟩ := idealAngle_bounds (l := 2) (d := 3) (by norm_num) (by norm_num)
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hlt : (idealAngle 2 3 - 1 / 10) / 2 < idealAngle 2 3 / 2 := by linarith
  have hcos_lt : Real.cos (idealAngle 2 3 / 2) < Real.cos ((idealAngle 2 3 - 1 / 10) / 2) :=
    Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hlt
  linarith

/-- Counterexample showing that even after correcting the sign to `θ + ε₀`, the tighter
intermediate upper bound `(√3 / 2) * (ε₀ / 2)` in Eq. (13) requires `(θ + ε₀) / 2 ≤ π / 3`
and fails when `(θ + ε₀) / 2` enters `(π / 3, π / 2]`: witnessed on `l = 2, d = 3` with
`ε₀ = π - idealAngle 2 3 ∈ (π / 3, π / 2)`. -/
theorem eq13_upper_derivative_counterexample :
    let θ := idealAngle 2 3
    let ε₀ := Real.pi - θ
    0 < ε₀ ∧
    (Real.sqrt 3 / 2) * (ε₀ / 2) < Real.cos (θ / 2) - Real.cos ((θ + ε₀) / 2) := by
  intro θ ε₀
  obtain ⟨_, _, hlo, hhi, _, _⟩ := idealAngle_bounds (l := 2) (d := 3) (by norm_num) (by norm_num)
  have hε0 : 0 < ε₀ := by
    simp only [ε₀]
    linarith [Real.pi_pos]
  refine ⟨hε0, ?_⟩
  have hcos_half : Real.cos (θ / 2) = 1 / Real.sqrt 3 := by
    have hb := perturbedGoodAmp_ideal (l := 2) (d := 3) (by norm_num) (by norm_num)
    rw [perturbedGoodAmp] at hb
    have hsqrt3 : Real.sqrt (3 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have h4 : (((2 ^ 2 : ℕ) : ℝ)) = 4 := by norm_num
    rw [h4, Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at hb
    field_simp at hb ⊢
    linarith
  have hcos_sum : Real.cos ((θ + ε₀) / 2) = 0 := by
    have : (θ + ε₀) / 2 = Real.pi / 2 := by simp only [ε₀]; ring
    rw [this, Real.cos_pi_div_two]
  have hsin_gt : (50 / 81 : ℝ) < Real.sin (2 / 3) := by
    have hcube := Real.sin_gt_sub_cube (x := 2 / 3) (by norm_num)
    linarith
  have hinv_lt : 1 / Real.sqrt 3 < 50 / 81 := by
    have hsq : (1 / Real.sqrt 3 : ℝ) ^ 2 < (50 / 81 : ℝ) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [div_pos (by norm_num : (0 : ℝ) < 1) (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))]
  have hcos_lt : Real.cos (θ / 2) < Real.cos (Real.pi / 2 - 2 / 3) := by
    rw [Real.cos_pi_div_two_sub, hcos_half]
    linarith
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hangle_gt : Real.pi / 2 - 2 / 3 < θ / 2 := by
    by_contra hle
    push Not at hle
    have hge : Real.cos (Real.pi / 2 - 2 / 3) ≤ Real.cos (θ / 2) :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hle
    linarith
  have hε_lt : ε₀ / 2 < 2 / 3 := by
    simp only [ε₀]
    linarith
  rw [hcos_sum, sub_zero, hcos_half]
  have hmul : (Real.sqrt 3 / 2) * (ε₀ / 2) < (Real.sqrt 3 / 2) * (2 / 3) :=
    mul_lt_mul_of_pos_left hε_lt (by positivity)
  have heq : (Real.sqrt 3 / 2) * (2 / 3) = 1 / Real.sqrt 3 := by
    have h3 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp
    linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  linarith

/-! ### Repaired Eqs. (13)–(15) and Unconditional Quadratic Error Bounds -/

/-- Repaired Eq. (13): for `2^{l-1} < d < 2^l` and positive angle error `0 < ε₀ ≤ 2π/3 - θ`,
the full Eq. (13) chain holds for `cos(θ/2) - cos((θ + ε₀)/2)`. -/
theorem eq13_repaired_full {l d : ℕ} (hlo : 2 ^ (l - 1) < d) (hhi : d < 2 ^ l)
    {ε₀ : ℝ} (hε0 : 0 < ε₀) (hε_hi : ε₀ ≤ 2 * Real.pi / 3 - idealAngle l d) :
    let θ := idealAngle l d
    ε₀ / 4 < (Real.sqrt 2 / 2) * (ε₀ / 2) ∧
    (Real.sqrt 2 / 2) * (ε₀ / 2) ≤ Real.cos (θ / 2) - Real.cos ((θ + ε₀) / 2) ∧
    Real.cos (θ / 2) - Real.cos ((θ + ε₀) / 2) ≤ (Real.sqrt 3 / 2) * (ε₀ / 2) ∧
    (Real.sqrt 3 / 2) * (ε₀ / 2) < ε₀ / 2 := by
  intro θ
  obtain ⟨_, _, hθ_lo, _, _, _⟩ := idealAngle_bounds hlo hhi
  have hlt : θ / 2 < (θ + ε₀) / 2 := by linarith
  have hdiff : ∀ x ∈ Set.Ioo (θ / 2) ((θ + ε₀) / 2),
      HasDerivAt Real.cos (-Real.sin x) x := fun x _ => Real.hasDerivAt_cos x
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope Real.cos (fun x => -Real.sin x) hlt
    Real.continuous_cos.continuousOn hdiff
  have hmvt : Real.cos (θ / 2) - Real.cos ((θ + ε₀) / 2) = Real.sin ξ * (ε₀ / 2) := by
    have hden : (θ + ε₀) / 2 - θ / 2 = ε₀ / 2 := by ring
    rw [hden] at hslope
    have hne : ε₀ / 2 ≠ 0 := by linarith
    have := (eq_div_iff hne).mp hslope
    linarith
  have hξ_lo : Real.pi / 4 < ξ := lt_trans hθ_lo hξ.1
  have hξ_hi : ξ < Real.pi / 3 := lt_of_lt_of_le hξ.2 (by linarith)
  have hsin_lo : Real.sqrt 2 / 2 < Real.sin ξ := by
    rw [← Real.sin_pi_div_four]
    exact Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hξ_lo
  have hsin_hi : Real.sin ξ < Real.sqrt 3 / 2 := by
    rw [← Real.sin_pi_div_three]
    exact Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hξ_hi
  have hsqrt2 : (1 : ℝ) < Real.sqrt 2 := by
    simpa using Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (1 : ℝ) < 2)
  have hsqrt3 : Real.sqrt 3 < 2 := by
    have : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [this]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨by nlinarith, ?_, ?_, by nlinarith⟩
  · rw [hmvt]; nlinarith
  · rw [hmvt]; nlinarith

/-- Unconditional strict Lipschitz bound for `cos`: for all `a, b` with `|a - b| ≤ ε₀` and
`0 < ε₀`, `|cos(a/2) - cos(b/2)| < ε₀ / 2`. -/
theorem abs_cos_half_sub_lt {a b ε₀ : ℝ} (hε0 : 0 < ε₀) (hab : |a - b| ≤ ε₀) :
    |Real.cos (a / 2) - Real.cos (b / 2)| < ε₀ / 2 := by
  by_cases heq : a = b
  · subst heq
    simp [hε0]
  · have hdiff : Real.cos (a / 2) - Real.cos (b / 2) =
        -2 * Real.sin ((a / 2 + b / 2) / 2) * Real.sin ((a / 2 - b / 2) / 2) :=
      Real.cos_sub_cos (a / 2) (b / 2)
    have hne : (a / 2 - b / 2) / 2 ≠ 0 := fun h0 => heq (by linarith)
    have hsin_lt : |Real.sin ((a / 2 - b / 2) / 2)| < |(a / 2 - b / 2) / 2| :=
      abs_sin_lt_abs_of_ne_zero hne
    rw [hdiff, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 : |Real.sin ((a / 2 + b / 2) / 2)| ≤ 1 := Real.abs_sin_le_one _
    have h2 : |(a / 2 - b / 2) / 2| = |a - b| / 4 := by
      have : (a / 2 - b / 2) / 2 = (a - b) / 4 := by ring
      rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hmul : 2 * |Real.sin ((a / 2 + b / 2) / 2)| * |Real.sin ((a / 2 - b / 2) / 2)| ≤
        2 * 1 * |Real.sin ((a / 2 - b / 2) / 2)| := by
      nlinarith [abs_nonneg (Real.sin ((a / 2 - b / 2) / 2))]
    linarith

/-- Repaired Eq. (14): for `2^{l-1} < d < 2^l` and `0 < ε₀ ≤ π / 2`, the full Eq. (14) chain
holds for `√(d / 2^l) * (cos(θ/2) - cos((θ + ε₀)/2))`. -/
theorem eq14_repaired {l d : ℕ} (hlo : 2 ^ (l - 1) < d) (hhi : d < 2 ^ l)
    {ε₀ : ℝ} (hε0 : 0 < ε₀) (hε_hi : ε₀ ≤ Real.pi / 2) :
    let θ := idealAngle l d
    let r := Real.sqrt ((d : ℝ) / ((2 ^ l : ℕ) : ℝ))
    ε₀ / 8 < r * (ε₀ / 4) ∧
    r * (ε₀ / 4) < r * (Real.cos (θ / 2) - Real.cos ((θ + ε₀) / 2)) ∧
    r * (Real.cos (θ / 2) - Real.cos ((θ + ε₀) / 2)) < r * (ε₀ / 2) ∧
    r * (ε₀ / 2) < ε₀ / 2 := by
  intro θ r
  have hl : 2 ≤ l := two_le_of_between_pow hlo hhi
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr (pos_of_pow_lt hlo)
  have hpow : (0 : ℝ) < ((2 ^ l : ℕ) : ℝ) := by positivity
  have hr_gt_half : (1 / 2 : ℝ) < r := by
    have h12 : (1 / 2 : ℝ) < (d : ℝ) / ((2 ^ l : ℕ) : ℝ) := by
      have h2 : (2 : ℝ) * ((2 ^ (l - 1) : ℕ) : ℝ) = ((2 ^ l : ℕ) : ℝ) := by
        have : 2 * 2 ^ (l - 1) = 2 ^ l := by
          have : l = 1 + (l - 1) := by omega
          conv_rhs => rw [this, pow_add, pow_one]
        exact_mod_cast this
      rw [div_lt_div_iff₀ (by norm_num) hpow]
      have hlo' : ((2 ^ (l - 1) : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast hlo
      linarith
    have hq : (1 / 4 : ℝ) < (d : ℝ) / ((2 ^ l : ℕ) : ℝ) := by linarith
    have : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [this]
    exact Real.sqrt_lt_sqrt (by norm_num) hq
  have hr_lt_one : r < 1 := by
    have hlt : (d : ℝ) / ((2 ^ l : ℕ) : ℝ) < 1 := (div_lt_one hpow).mpr (by exact_mod_cast hhi)
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by positivity) hlt
  have hr_pos : 0 < r := by linarith
  obtain ⟨_, _, hθ_lo, hθ_hi, _, _⟩ := idealAngle_bounds hlo hhi
  have hlt : θ / 2 < (θ + ε₀) / 2 := by linarith
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope Real.cos (fun x => -Real.sin x) hlt
    Real.continuous_cos.continuousOn (fun x _ => Real.hasDerivAt_cos x)
  have hmvt : Real.cos (θ / 2) - Real.cos ((θ + ε₀) / 2) = Real.sin ξ * (ε₀ / 2) := by
    have hden : (θ + ε₀) / 2 - θ / 2 = ε₀ / 2 := by ring
    rw [hden] at hslope
    have := (eq_div_iff (by linarith : ε₀ / 2 ≠ 0)).mp hslope
    linarith
  have hξ_lo : Real.pi / 4 < ξ := lt_trans hθ_lo hξ.1
  have hξ_hi : ξ < 3 * Real.pi / 4 := by linarith [hξ.2, Real.pi_pos]
  have hsin_gt : (1 / 2 : ℝ) < Real.sin ξ := by
    have hgt : Real.sqrt 2 / 2 < Real.sin ξ := by
      rcases le_total ξ (Real.pi / 2) with hle | hge
      · rw [← Real.sin_pi_div_four]
        exact Real.strictMonoOn_sin
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], hle⟩ hξ_lo
      · rw [← Real.sin_pi_sub, ← Real.sin_pi_div_four]
        exact Real.strictMonoOn_sin
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith)
    have hsqrt2 : (1 : ℝ) < Real.sqrt 2 := by
      simpa using Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (1 : ℝ) < 2)
    linarith
  have hupper : Real.cos (θ / 2) - Real.cos ((θ + ε₀) / 2) < ε₀ / 2 := by
    have hab : |θ - (θ + ε₀)| ≤ ε₀ := by
      rw [show θ - (θ + ε₀) = -ε₀ by ring, abs_neg, abs_of_pos hε0]
    exact lt_of_le_of_lt (le_abs_self _) (abs_cos_half_sub_lt hε0 hab)
  have hlower : ε₀ / 4 < Real.cos (θ / 2) - Real.cos ((θ + ε₀) / 2) := by
    rw [hmvt]
    nlinarith
  refine ⟨by nlinarith, mul_lt_mul_of_pos_left hlower hr_pos,
    mul_lt_mul_of_pos_left hupper hr_pos, by nlinarith⟩

/-- Appendix angle-interval analysis (p. 6): for `0 < ε₀ ≤ 1`, the perturbed amplitude
`a(θ + ε₀)` has angle `φ̃ = arcsin(a(θ + ε₀)) ∈ (π/6 - ε₀, π/6 - ε₀/8)`, so after one round
of amplitude amplification `3 φ̃ ∈ (π/2 - 3ε₀, π/2 - 3ε₀/8)` and
`sin(3 φ̃) ∈ (cos(3ε₀), cos(3ε₀/8))`. -/
theorem amplified_angle_interval {l d : ℕ} (hlo : 2 ^ (l - 1) < d) (hhi : d < 2 ^ l)
    {ε₀ : ℝ} (hε0 : 0 < ε₀) (hε1 : ε₀ ≤ 1) :
    let a := perturbedGoodAmp l d (idealAngle l d + ε₀)
    let φ := Real.arcsin a
    Real.pi / 6 - ε₀ < φ ∧ φ < Real.pi / 6 - ε₀ / 8 ∧
    Real.pi / 2 - 3 * ε₀ < 3 * φ ∧ 3 * φ < Real.pi / 2 - 3 * ε₀ / 8 ∧
    Real.cos (3 * ε₀) < Real.sin (3 * φ) ∧ Real.sin (3 * φ) < Real.cos (3 * ε₀ / 8) := by
  intro a φ
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  obtain ⟨h1, h2, h3, h4⟩ := eq14_repaired hlo hhi hε0 (by linarith)
  have hdiff_eq : (1 / 2 : ℝ) - a =
      Real.sqrt ((d : ℝ) / ((2 ^ l : ℕ) : ℝ)) *
        (Real.cos (idealAngle l d / 2) - Real.cos ((idealAngle l d + ε₀) / 2)) := by
    have hideal := perturbedGoodAmp_ideal hlo hhi
    simp only [a]
    rw [← hideal, perturbedGoodAmp, perturbedGoodAmp]
    ring
  have hdiff_lo : ε₀ / 8 < 1 / 2 - a := by linarith
  have hdiff_hi : 1 / 2 - a < ε₀ / 2 := by linarith
  have ha_pos : 0 < a := by linarith [hdiff_hi]
  have ha_lt : a < 1 / 2 := by linarith [hdiff_lo]
  have hderiv : ∀ x ∈ Set.Ioo a (1 / 2 : ℝ),
      HasDerivAt Real.arcsin (1 / Real.sqrt (1 - x ^ 2)) x := fun x hx =>
    Real.hasDerivAt_arcsin (by linarith [hx.1]) (by linarith [hx.2])
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope Real.arcsin
    (fun x => 1 / Real.sqrt (1 - x ^ 2)) ha_lt Real.continuous_arcsin.continuousOn hderiv
  have hmvt : Real.pi / 6 - φ = (1 / Real.sqrt (1 - ξ ^ 2)) * (1 / 2 - a) := by
    rw [arcsin_half_eq] at hslope
    have := (eq_div_iff (by linarith : (1 / 2 : ℝ) - a ≠ 0)).mp hslope
    linarith
  have hξ_pos : 0 < ξ := lt_trans ha_pos hξ.1
  have hξ_lt : ξ < 1 / 2 := hξ.2
  have hinv_ge : 1 ≤ 1 / Real.sqrt (1 - ξ ^ 2) := by
    have hsq_le : Real.sqrt (1 - ξ ^ 2) ≤ 1 := by
      calc Real.sqrt (1 - ξ ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith)
        _ = 1 := Real.sqrt_one
    have hsq_pos : 0 < Real.sqrt (1 - ξ ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
    rw [one_div]
    exact (one_le_inv₀ hsq_pos).mpr hsq_le
  have hinv_le : 1 / Real.sqrt (1 - ξ ^ 2) ≤ 2 := by
    have hsq_ge : (1 / 2 : ℝ) ≤ Real.sqrt (1 - ξ ^ 2) := by
      have : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [this]
      exact Real.sqrt_le_sqrt (by nlinarith)
    rw [one_div]
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hsq_ge
    linarith
  have hφ_lo : Real.pi / 6 - ε₀ < φ := by nlinarith
  have hφ_hi : φ < Real.pi / 6 - ε₀ / 8 := by nlinarith
  have h3_lo : Real.pi / 2 - 3 * ε₀ < 3 * φ := by linarith
  have h3_hi : 3 * φ < Real.pi / 2 - 3 * ε₀ / 8 := by linarith
  have hsin_eq : Real.sin (3 * φ) = Real.cos (Real.pi / 2 - 3 * φ) :=
    (Real.cos_pi_div_two_sub (3 * φ)).symm
  have hsin_lo : Real.cos (3 * ε₀) < Real.sin (3 * φ) := by
    rw [hsin_eq]
    exact Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hsin_hi : Real.sin (3 * φ) < Real.cos (3 * ε₀ / 8) := by
    rw [hsin_eq]
    exact Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  exact ⟨hφ_lo, hφ_hi, h3_lo, h3_hi, hsin_lo, hsin_hi⟩

/-- Elementary strict cosine Taylor lower bound `1 - cos x < x² / 2` for `x ≠ 0`
(Appendix Eq. (15), p. 6). -/
theorem one_sub_cos_lt_sq_div_two {x : ℝ} (hx : x ≠ 0) :
    1 - Real.cos x < x ^ 2 / 2 := by
  have hcos : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    have h := Real.cos_two_mul (x / 2)
    have h2 : 2 * (x / 2) = x := by ring
    rw [h2] at h
    linarith [Real.sin_sq_add_cos_sq (x / 2)]
  have hsin_lt : |Real.sin (x / 2)| < |x / 2| :=
    abs_sin_lt_abs_of_ne_zero (by intro h0; exact hx (by linarith))
  have hsq_lt : Real.sin (x / 2) ^ 2 < (x / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (x / 2)), ← sq_abs (x / 2)]
    exact sq_lt_sq.mpr (by simpa [abs_abs] using hsin_lt)
  rw [hcos]
  linarith

/-- Appendix Eq. (15) full chain for any two-sided angle perturbation `|θ' - θ| ≤ ε₀` with
`0 < ε₀ ≤ √3 - 1`: `ε_u ≤ 1 - cos(3ε₀) < (3ε₀)² / 2 < 2³ ε₀²`. -/
theorem eq15_error_chain {l d : ℕ} (hlo : 2 ^ (l - 1) < d) (hhi : d < 2 ^ l)
    {θ' ε₀ : ℝ} (hε0 : 0 < ε₀) (hε_le : ε₀ ≤ Real.sqrt 3 - 1)
    (hpert : |θ' - idealAngle l d| ≤ ε₀) :
    let a := perturbedGoodAmp l d θ'
    let ε_u := 1 - (3 * a - 4 * a ^ 3)
    ε_u ≤ 1 - Real.cos (3 * ε₀) ∧
    1 - Real.cos (3 * ε₀) < (3 * ε₀) ^ 2 / 2 ∧
    (3 * ε₀) ^ 2 / 2 < 2 ^ 3 * ε₀ ^ 2 := by
  intro a ε_u
  have hpow : (0 : ℝ) < ((2 ^ l : ℕ) : ℝ) := by positivity
  have hr_lt : Real.sqrt ((d : ℝ) / ((2 ^ l : ℕ) : ℝ)) < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by positivity) ((div_lt_one hpow).mpr (by exact_mod_cast hhi))
  have hdiff_lt : |a - 1 / 2| < ε₀ / 2 := by
    have hideal := perturbedGoodAmp_ideal hlo hhi
    simp only [a]
    rw [← hideal, perturbedGoodAmp, perturbedGoodAmp, ← mul_sub, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    have hcos_lt := abs_cos_half_sub_lt hε0 hpert
    have h1 : Real.sqrt ((d : ℝ) / ((2 ^ l : ℕ) : ℝ)) *
        |Real.cos (θ' / 2) - Real.cos (idealAngle l d / 2)| ≤
        1 * |Real.cos (θ' / 2) - Real.cos (idealAngle l d / 2)| :=
      mul_le_mul_of_nonneg_right (le_of_lt hr_lt) (abs_nonneg _)
    linarith
  have hsqrt3 : Real.sqrt 3 < 2 := by
    have : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [this]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have ha_lo : 0 < a := by
    have := (abs_lt.mp hdiff_lt).1
    linarith
  have ha_hi : a < Real.sqrt 3 / 2 := by
    have := (abs_lt.mp hdiff_lt).2
    linarith
  have hφ_diff : |Real.arcsin a - Real.pi / 6| ≤ ε₀ := by
    by_cases heq : a = 1 / 2
    · rw [heq, arcsin_half_eq, sub_self, abs_zero]
      exact le_of_lt hε0
    · have hbound : ∀ u v : ℝ, 0 < u → u < v → v ≤ Real.sqrt 3 / 2 →
          Real.arcsin v - Real.arcsin u ≤ 2 * (v - u) := by
        intro u v hu huv hv
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope Real.arcsin
          (fun x => 1 / Real.sqrt (1 - x ^ 2)) huv Real.continuous_arcsin.continuousOn
          (fun x hx => Real.hasDerivAt_arcsin (by linarith [hx.1]) (by linarith [hx.2]))
        have hsq_ge : (1 / 2 : ℝ) ≤ Real.sqrt (1 - ξ ^ 2) := by
          have hξ_sq : ξ ^ 2 ≤ 3 / 4 := by
            have h1 : ξ ≤ Real.sqrt 3 / 2 := le_trans (le_of_lt hξ.2) hv
            have h2 : 0 ≤ ξ := le_of_lt (lt_trans hu hξ.1)
            have hsq3 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
              rw [div_pow, Real.sq_sqrt (by norm_num)]
              norm_num
            nlinarith
          have : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
            rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          rw [this]
          exact Real.sqrt_le_sqrt (by linarith)
        have hinv_le : 1 / Real.sqrt (1 - ξ ^ 2) ≤ 2 := by
          rw [one_div]
          have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hsq_ge
          linarith
        have hmul : Real.arcsin v - Real.arcsin u = (1 / Real.sqrt (1 - ξ ^ 2)) * (v - u) := by
          have := (eq_div_iff (by linarith : v - u ≠ 0)).mp hslope
          linarith
        nlinarith
      rcases lt_or_gt_of_ne heq with hlt | hgt
      · have h1 := hbound a (1 / 2) ha_lo hlt (by linarith)
        rw [arcsin_half_eq] at h1
        have hneg : Real.arcsin a - Real.pi / 6 ≤ 0 := by
          rw [← arcsin_half_eq]
          linarith [Real.arcsin_le_arcsin (le_of_lt hlt)]
        rw [abs_of_nonpos hneg]
        have := (abs_lt.mp hdiff_lt).1
        linarith
      · have h1 := hbound (1 / 2) a (by norm_num) hgt (le_of_lt ha_hi)
        rw [arcsin_half_eq] at h1
        have hpos : 0 ≤ Real.arcsin a - Real.pi / 6 := by
          rw [← arcsin_half_eq]
          linarith [Real.arcsin_le_arcsin (le_of_lt hgt)]
        rw [abs_of_nonneg hpos]
        have := (abs_lt.mp hdiff_lt).2
        linarith
  have hsin3 : 3 * a - 4 * a ^ 3 = Real.cos (3 * (Real.arcsin a - Real.pi / 6)) := by
    have ha_le1 : a ≤ 1 := by linarith
    have hsin : Real.sin (Real.arcsin a) = a := Real.sin_arcsin (by linarith) ha_le1
    have htriple : Real.sin (3 * Real.arcsin a) = 3 * a - 4 * a ^ 3 := by
      rw [Real.sin_three_mul, hsin]
    rw [← htriple, show 3 * (Real.arcsin a - Real.pi / 6) = 3 * Real.arcsin a - Real.pi / 2 by ring,
      Real.cos_sub_pi_div_two]
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h3ε_le : 3 * ε₀ ≤ Real.pi := by linarith
  have hcos_ge : Real.cos (3 * ε₀) ≤ 3 * a - 4 * a ^ 3 := by
    rw [hsin3, ← Real.cos_abs (3 * (Real.arcsin a - Real.pi / 6))]
    have habs_le : |3 * (Real.arcsin a - Real.pi / 6)| ≤ 3 * ε₀ := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      linarith
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg _, le_trans habs_le h3ε_le⟩ ⟨by linarith, h3ε_le⟩ habs_le
  refine ⟨by simp only [ε_u]; linarith, one_sub_cos_lt_sq_div_two (by linarith), ?_⟩
  nlinarith

/-- Unconditional Appendix headline error bounds (p. 6): for **every** `2^{l-1} < d < 2^l`,
**every** `ε₀ > 0`, and **every** perturbed rotation angle `θ'` with `|θ' - idealAngle l d| ≤ ε₀`,
one round of amplitude amplification boosts the amplitude of `|0⟩_anc1 |0⟩_anc2` to strictly
more than `1 - 2³ ε₀²` (in fact `> 1 - 2 ε₀²`) and the probability of obtaining the exact
uniform superposition `|ψ_unif⟩` to strictly more than `1 - 2⁴ ε₀²`. -/
theorem uniformPrep_perturbed_amplitude_and_prob {l d : ℕ}
    (hlo : 2 ^ (l - 1) < d) (hhi : d < 2 ^ l)
    {θ' ε₀ : ℝ} (hε0 : 0 < ε₀) (hpert : |θ' - idealAngle l d| ≤ ε₀) :
    let ψ := unifPsiRy l d hhi θ'
    let hψ : ‖ψ‖ = 1 := norm_unifPsiRy l d hhi θ'
    let a := perturbedGoodAmp l d θ'
    1 - 2 ^ 3 * ε₀ ^ 2 < 3 * a - 4 * a ^ 3 ∧
    1 - 2 ^ 4 * ε₀ ^ 2 <
      measureProb (ampAmpStep ψ hψ unifGoodPred ψ) (univ.filter unifGoodPred) := by
  intro ψ hψ a
  have hd0 : 0 < d := pos_of_pow_lt hlo
  have hpow : (0 : ℝ) < ((2 ^ l : ℕ) : ℝ) := by positivity
  have hr_lt : Real.sqrt ((d : ℝ) / ((2 ^ l : ℕ) : ℝ)) < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by positivity) ((div_lt_one hpow).mpr (by exact_mod_cast hhi))
  have ha_abs : |a| < 1 := by
    simp only [a]
    rw [perturbedGoodAmp, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc Real.sqrt ((d : ℝ) / ((2 ^ l : ℕ) : ℝ)) * |Real.cos (θ' / 2)|
        ≤ Real.sqrt ((d : ℝ) / ((2 ^ l : ℕ) : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.sqrt_nonneg _)
      _ < 1 := by linarith
  have hdiff_lt : |a - 1 / 2| < ε₀ / 2 := by
    have hideal := perturbedGoodAmp_ideal hlo hhi
    simp only [a]
    rw [← hideal, perturbedGoodAmp, perturbedGoodAmp, ← mul_sub, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    have hcos_lt := abs_cos_half_sub_lt hε0 hpert
    have h1 : Real.sqrt ((d : ℝ) / ((2 ^ l : ℕ) : ℝ)) *
        |Real.cos (θ' / 2) - Real.cos (idealAngle l d / 2)| ≤
        1 * |Real.cos (θ' / 2) - Real.cos (idealAngle l d / 2)| :=
      mul_le_mul_of_nonneg_right (le_of_lt hr_lt) (abs_nonneg _)
    linarith
  -- Exact algebraic error identity: `1 - (3a - 4a³) = (1 - 2a)² (1 + a)`
  have hident : 1 - (3 * a - 4 * a ^ 3) = (2 * (a - 1 / 2)) ^ 2 * (1 + a) := by ring
  have hsq_lt : (2 * (a - 1 / 2)) ^ 2 < ε₀ ^ 2 := by
    have habs : |2 * (a - 1 / 2)| < ε₀ := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    rw [← sq_abs (2 * (a - 1 / 2)), ← sq_abs ε₀]
    exact sq_lt_sq.mpr (by simpa [abs_of_pos hε0] using habs)
  have h1a_lt : 1 + a < 2 := by linarith [(abs_lt.mp ha_abs).2]
  have herr_lt : 1 - (3 * a - 4 * a ^ 3) < 2 * ε₀ ^ 2 := by
    rw [hident]
    nlinarith [sq_nonneg (2 * (a - 1 / 2)), h1a_lt]
  have hamp_gt : 1 - 2 ^ 3 * ε₀ ^ 2 < 3 * a - 4 * a ^ 3 := by nlinarith
  have hprob_eq := (uniformPrep_one_round_perturbed_prob hd0 hhi θ').2
  refine ⟨hamp_gt, ?_⟩
  rw [hprob_eq]
  by_cases hneg : 1 - 2 ^ 3 * ε₀ ^ 2 ≤ 0
  · nlinarith [sq_nonneg (3 * a - 4 * a ^ 3)]
  · push Not at hneg
    nlinarith

/-! ### Concrete Non-Degenerate Intended-Domain Witnesses -/

/-- Non-vacuity witness for exact 1-round uniform superposition preparation on `l = 3, d = 5`
(`2^2 < 5 < 2^3`). -/
theorem uniformPrep_exact_witness_d5 :
    let ψ := unifPsiRy 3 5 (by norm_num) (idealAngle 3 5)
    let hψ : ‖ψ‖ = 1 := norm_unifPsiRy 3 5 (by norm_num) (idealAngle 3 5)
    ampAmpStep ψ hψ unifGoodPred ψ = unifGoodState 3 5 (by norm_num) ∧
    measureProb (ampAmpStep ψ hψ unifGoodPred ψ) (univ.filter unifGoodPred) = 1 := by
  have h := uniformPrep_one_round_exact (l := 3) (d := 5) (by norm_num) (by norm_num)
  exact ⟨h.2.1, h.2.2⟩

/-- Non-vacuity witness for perturbed rotation-angle error bounds (`l = 3, d = 5, ε₀ = 1/10`). -/
theorem uniformPrep_perturbed_witness_d5 :
    let θ' := idealAngle 3 5 + 1 / 10
    let ψ := unifPsiRy 3 5 (by norm_num) θ'
    1 - 2 ^ 4 * (1 / 10 : ℝ) ^ 2 <
      measureProb (ampAmpStep ψ (norm_unifPsiRy 3 5 (by norm_num) θ') unifGoodPred ψ)
        (univ.filter unifGoodPred) := by
  intro θ'
  have hpert : |θ' - idealAngle 3 5| ≤ 1 / 10 := by
    simp [θ']
  exact (uniformPrep_perturbed_amplitude_and_prob (l := 3) (d := 5)
    (by norm_num) (by norm_num) (by norm_num) hpert).2

end Papers.arxiv_2112_05937
