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

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Combination of Unitaries (Eq. 3) and Quantum Amplitude Amplification

This module formalizes two foundational primitives used throughout Wang et al.,
*"Fast Black-Box Quantum State Preparation Based on Linear Combination of Unitaries"*
(`arXiv:2105.06230`):

1. **General LCU Theorem (Section 2, Eq. (3))**: Given a prepare unitary `A` mapping `|0⟩` to
   `(1 / √a) ∑_i √(a_i) |i⟩` (`a = ∑_i a_i > 0`) and a block-encoded select unitary
   `U = ∑_i |i⟩⟨i| ⊗ U_i`, the unitary `W = (A† ⊗ I) U (A ⊗ I)` satisfies
   `W (|0⟩ ⊗ |φ⟩) = (1 / a) (|0⟩ ⊗ V |φ⟩) + |Φ⊥⟩` with `(|0⟩⟨0| ⊗ I) |Φ⊥⟩ = 0` (`lcu_action`),
   succeeds with probability `(‖V |φ⟩‖ / a)²` (`lcu_success_prob`), and yields the normalized
   post-measurement state `V |φ⟩ / ‖V |φ⟩‖` (`lcu_postMeasure`).
2. **Quantum Amplitude Amplification (Ref. [17], Sections 2–5)**: Exact 2D invariant-subspace
   rotation `Q^r |Ψ⟩ = sin((2r + 1)θ) |Ψ_good⟩ + cos((2r + 1)θ) |Ψ_bad⟩` (`ampAmp_iterate`),
   1-round probability `p (3 - 4p)²` (`ampAmp_one_round_prob`), and optimal round count
   `r = ⌊π / (4θ)⌋ ≤ π / (4√p)` achieving success probability `≥ 1 - p` (`ampAmp_optimal_rounds`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2105_06230

open Cslib.Quantum Matrix Finset Real
open scoped Kronecker

/-! ### General Linear Combination of Unitaries (Section 2, Eq. 3) -/

section LCU

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

/-- The block-encoding select unitary `U = ∑_i |i⟩⟨i| ⊗ U_i` on `κ × ι`. -/
noncomputable def lcuSelect (U : κ → unitaryGroup ι ℂ) : unitaryGroup (κ × ι) ℂ :=
  ⟨Matrix.of fun y x =>
      if y.1 = x.1 then (U x.1 : Matrix ι ι ℂ) y.2 x.2 else 0, by
    rw [mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
    simp only [Matrix.star_apply, Matrix.of_apply]
    by_cases h1 : y.1 = x.1
    · rw [Finset.sum_eq_single y.1]
      · have hU : (U y.1 : Matrix ι ι ℂ) * star (U y.1 : Matrix ι ι ℂ) = 1 :=
          mem_unitaryGroup_iff.mp (U y.1).2
        have hentry := congrFun (congrFun hU y.2) x.2
        rw [Matrix.mul_apply, Matrix.one_apply] at hentry
        have hpair : (y = x) ↔ y.2 = x.2 := by
          constructor
          · intro h; rw [h]
          · intro h; exact Prod.ext h1 h
        rw [if_congr hpair rfl rfl]
        simpa [h1] using hentry
      · intro k _ hk
        refine Finset.sum_eq_zero fun z _ => ?_
        simp [Ne.symm hk]
      · simp
    · have hpair : y ≠ x := fun h => h1 (congrArg Prod.fst h)
      simp only [hpair, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun z _ => ?_
      by_cases hyk : y.1 = k
      · have hxk : x.1 ≠ k := fun h => h1 (hyk.trans h.symm)
        simp [hxk]
      · simp [hyk]⟩

/-- Action of `lcuSelect U` on a product state `|i⟩ ⊗ φ`: gives `|i⟩ ⊗ U_i φ`. -/
theorem lcuSelect_prodState_ket (U : κ → unitaryGroup ι ℂ) (i : κ)
    (φ : EuclideanSpace ℂ ι) :
    unitaryEquiv (lcuSelect U) (prodState (ket i) φ) =
      prodState (ket i) (unitaryEquiv (U i) φ) := by
  ext ⟨k, y⟩
  simp only [unitaryEquiv_apply, mulVec, dotProduct, prodState_apply, ket_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp only [lcuSelect, Matrix.of_apply, ↓reduceIte, one_mul]
    by_cases hki : k = i
    · subst hki
      simp
    · simp [hki]
  · intro j _ hj
    refine Finset.sum_eq_zero fun z _ => ?_
    simp [hj]
  · simp

/-- The LCU unitary `W = (A† ⊗ I) U (A ⊗ I)` from Section 2 of `arXiv:2105.06230`. -/
noncomputable def lcuUnitary (A : unitaryGroup κ ℂ) (U : κ → unitaryGroup ι ℂ) :
    unitaryGroup (κ × ι) ℂ :=
  ⟨((star A : unitaryGroup κ ℂ) : Matrix κ κ ℂ) ⊗ₖ (1 : Matrix ι ι ℂ) *
      (lcuSelect U : Matrix (κ × ι) (κ × ι) ℂ) *
      ((A : Matrix κ κ ℂ) ⊗ₖ (1 : Matrix ι ι ℂ)), by
    have hA : (A : Matrix κ κ ℂ) ⊗ₖ (1 : Matrix ι ι ℂ) ∈ unitaryGroup (κ × ι) ℂ :=
      kronecker_mem_unitary A.2 (one_mem _)
    have hAs : ((star A : unitaryGroup κ ℂ) : Matrix κ κ ℂ) ⊗ₖ (1 : Matrix ι ι ℂ) ∈
        unitaryGroup (κ × ι) ℂ :=
      kronecker_mem_unitary (star A).2 (one_mem _)
    exact mul_mem (mul_mem hAs (lcuSelect U).2) hA⟩

/-- The target linear combination operator `V φ = ∑_i a_i U_i φ`. -/
noncomputable def lcuOperator (w : κ → ℝ) (U : κ → unitaryGroup ι ℂ)
    (φ : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  ∑ i : κ, (w i : ℂ) • unitaryEquiv (U i) φ

omit [DecidableEq κ] in
private theorem kronecker_one_mulVec_prodState (M : Matrix κ κ ℂ)
    (ψ : EuclideanSpace ℂ κ) (φ : EuclideanSpace ℂ ι) :
    WithLp.toLp 2 ((M ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ (prodState ψ φ).ofLp) =
      prodState (WithLp.toLp 2 (M *ᵥ ψ.ofLp)) φ := by
  ext ⟨k, y⟩
  simp only [kronecker_mulVec_prodState, prodState_apply, Matrix.one_mulVec]

/-- Conditional state of `W (|0⟩ ⊗ φ)` on ancilla outcome `|0⟩`: equals `(1 / a) V φ` (Eq. 3). -/
theorem lcu_condState {zero : κ} {w : κ → ℝ} (hw : ∀ i, 0 ≤ w i) (ha : 0 < ∑ i : κ, w i)
    (A : unitaryGroup κ ℂ)
    (hA : unitaryEquiv A (ket zero) =
      (((Real.sqrt (∑ i : κ, w i))⁻¹ : ℝ) : ℂ) • ∑ i : κ, (Real.sqrt (w i) : ℂ) • ket i)
    (U : κ → unitaryGroup ι ℂ) (φ : EuclideanSpace ℂ ι) :
    condState zero (unitaryEquiv (lcuUnitary A U) (prodState (ket zero) φ)) =
      (((∑ i : κ, w i : ℝ)⁻¹ : ℝ) : ℂ) • lcuOperator w U φ := by
  set a : ℝ := ∑ i : κ, w i
  set c : ℂ := (((Real.sqrt a)⁻¹ : ℝ) : ℂ)
  have hcol : ∀ i : κ, (A : Matrix κ κ ℂ) i zero = c * (Real.sqrt (w i) : ℂ) := by
    intro i
    have hi := congrArg (fun v : EuclideanSpace ℂ κ => v.ofLp i) hA
    simp only [unitaryEquiv_apply, mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, PiLp.smul_apply, WithLp.ofLp_sum,
      Finset.sum_apply, smul_eq_mul, Finset.sum_ite_eq] at hi
    exact hi
  have hstar_row : ∀ i : κ,
      (((star A : unitaryGroup κ ℂ) : Matrix κ κ ℂ)) zero i = c * (Real.sqrt (w i) : ℂ) := by
    intro i
    change star ((A : Matrix κ κ ℂ) i zero) = _
    rw [hcol i]
    simp only [c, map_mul, RCLike.star_def, Complex.conj_ofReal]
  have hstep1 : WithLp.toLp 2 (((A : Matrix κ κ ℂ) ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ
      (prodState (ket zero) φ).ofLp) =
      c • ∑ i : κ, (Real.sqrt (w i) : ℂ) • prodState (ket i) φ := by
    rw [kronecker_one_mulVec_prodState]
    have hA' : WithLp.toLp 2 ((A : Matrix κ κ ℂ) *ᵥ (ket zero).ofLp) = unitaryEquiv A (ket zero) :=
      rfl
    rw [hA', hA, prodState_smul_left]
    congr 1
    ext ⟨k, y⟩
    simp only [prodState_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
      ket_apply, Finset.sum_mul, mul_assoc]
  have hstep2 : unitaryEquiv (lcuSelect U)
      (c • ∑ i : κ, (Real.sqrt (w i) : ℂ) • prodState (ket i) φ) =
      c • ∑ i : κ, (Real.sqrt (w i) : ℂ) • prodState (ket i) (unitaryEquiv (U i) φ) := by
    rw [map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, lcuSelect_prodState_ket]
  have hfull : unitaryEquiv (lcuUnitary A U) (prodState (ket zero) φ) =
      WithLp.toLp 2 ((((star A : unitaryGroup κ ℂ) : Matrix κ κ ℂ) ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ
        (c • ∑ i : κ, (Real.sqrt (w i) : ℂ) • prodState (ket i) (unitaryEquiv (U i) φ)).ofLp) := by
    ext p
    have hmul : ((lcuUnitary A U : Matrix (κ × ι) (κ × ι) ℂ) *ᵥ (prodState (ket zero) φ).ofLp) p =
        ((((star A : unitaryGroup κ ℂ) : Matrix κ κ ℂ) ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ
          ((lcuSelect U : Matrix (κ × ι) (κ × ι) ℂ) *ᵥ
            (((A : Matrix κ κ ℂ) ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ (prodState (ket zero) φ).ofLp))) p := by
      simp only [lcuUnitary, ← mulVec_mulVec]
    rw [unitaryEquiv_apply, hmul]
    have h1' : (((A : Matrix κ κ ℂ) ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ (prodState (ket zero) φ).ofLp) =
        (c • ∑ i : κ, (Real.sqrt (w i) : ℂ) • prodState (ket i) φ).ofLp :=
      congrArg WithLp.ofLp hstep1
    rw [h1']
    have h2' : ((lcuSelect U : Matrix (κ × ι) (κ × ι) ℂ) *ᵥ
        (c • ∑ i : κ, (Real.sqrt (w i) : ℂ) • prodState (ket i) φ).ofLp) =
        (c • ∑ i : κ, (Real.sqrt (w i) : ℂ) • prodState (ket i) (unitaryEquiv (U i) φ)).ofLp :=
      congrArg WithLp.ofLp hstep2
    rw [h2']
  rw [hfull]
  ext y
  simp only [condState_apply, mulVec, dotProduct, kroneckerMap_apply, Matrix.one_apply,
    PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, prodState_apply, ket_apply,
    lcuOperator]
  rw [Fintype.sum_prod_type]
  have hterm : ∀ k : κ, ∑ z : ι,
      ((((star A : unitaryGroup κ ℂ) : Matrix κ κ ℂ)) zero k * if y = z then (1 : ℂ) else 0) *
        (c * ∑ i : κ, (Real.sqrt (w i) : ℂ) *
          ((if k = i then (1 : ℂ) else 0) * (unitaryEquiv (U i) φ).ofLp z)) =
      (((a⁻¹ : ℝ) : ℂ)) * ((w k : ℂ) * (unitaryEquiv (U k) φ).ofLp y) := by
    intro k
    rw [Finset.sum_eq_single y]
    · simp only [↓reduceIte, mul_one, hstar_row k]
      have hsumk : (∑ i : κ, (Real.sqrt (w i) : ℂ) *
          ((if k = i then (1 : ℂ) else 0) * (unitaryEquiv (U i) φ).ofLp y)) =
          (Real.sqrt (w k) : ℂ) * (unitaryEquiv (U k) φ).ofLp y := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro i _ hik
          simp [Ne.symm hik]
        · simp
      rw [hsumk]
      have hcc : c * c = ((a⁻¹ : ℝ) : ℂ) := by
        simp only [c, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (le_of_lt ha)]
      have hww : (Real.sqrt (w k) : ℂ) * (Real.sqrt (w k) : ℂ) = (w k : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hw k)]
      calc c * (Real.sqrt (w k) : ℂ) * (c * ((Real.sqrt (w k) : ℂ) * (unitaryEquiv (U k) φ).ofLp y))
          = (c * c) * ((Real.sqrt (w k) : ℂ) * (Real.sqrt (w k) : ℂ)) *
              (unitaryEquiv (U k) φ).ofLp y := by ring
        _ = ((a⁻¹ : ℝ) : ℂ) * (w k : ℂ) * (unitaryEquiv (U k) φ).ofLp y := by rw [hcc, hww]
        _ = ((a⁻¹ : ℝ) : ℂ) * ((w k : ℂ) * (unitaryEquiv (U k) φ).ofLp y) := by ring
    · intro z _ hz
      simp [Ne.symm hz]
    · simp
  simp_rw [hterm, ← Finset.mul_sum]

/-- **Eq. (3) of `arXiv:2105.06230`** (LCU decomposition):
`W (|0⟩ ⊗ |φ⟩) = (1 / a) (|0⟩ ⊗ V |φ⟩) + |Φ⊥⟩`, where `(|0⟩⟨0| ⊗ I) |Φ⊥⟩ = 0` and
`⟨0, ψ | Φ⊥⟩ = 0` for every state `ψ`. -/
theorem lcu_action {zero : κ} {w : κ → ℝ} (hw : ∀ i, 0 ≤ w i) (ha : 0 < ∑ i : κ, w i)
    (A : unitaryGroup κ ℂ)
    (hA : unitaryEquiv A (ket zero) =
      (((Real.sqrt (∑ i : κ, w i))⁻¹ : ℝ) : ℂ) • ∑ i : κ, (Real.sqrt (w i) : ℂ) • ket i)
    (U : κ → unitaryGroup ι ℂ) (φ : EuclideanSpace ℂ ι) :
    ∃ Φ_perp : EuclideanSpace ℂ (κ × ι),
      condState zero Φ_perp = 0 ∧
      (∀ ψ : EuclideanSpace ℂ ι, inner ℂ (prodState (ket zero) ψ) Φ_perp = 0) ∧
      unitaryEquiv (lcuUnitary A U) (prodState (ket zero) φ) =
        (((∑ i : κ, w i : ℝ)⁻¹ : ℝ) : ℂ) • prodState (ket zero) (lcuOperator w U φ) + Φ_perp := by
  let Wφ := unitaryEquiv (lcuUnitary A U) (prodState (ket zero) φ)
  let good := (((∑ i : κ, w i : ℝ)⁻¹ : ℝ) : ℂ) • prodState (ket zero) (lcuOperator w U φ)
  have hcond : condState zero (Wφ - good) = 0 := by
    rw [map_sub, lcu_condState hw ha A hA U φ]
    simp only [good, map_smul, condState_prodState, ket_apply, ↓reduceIte, one_smul, sub_self]
  refine ⟨Wφ - good, hcond, ?_, (add_sub_cancel good Wφ).symm⟩
  intro ψ
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single zero]
  · refine Finset.sum_eq_zero fun y _ => ?_
    have h0 := congrArg (fun v : EuclideanSpace ℂ ι => v.ofLp y) hcond
    simp only [condState_apply, PiLp.zero_apply] at h0
    simp [h0]
  · intro k _ hk
    refine Finset.sum_eq_zero fun y _ => ?_
    simp [prodState_apply, ket_apply, hk]
  · simp

/-- Success probability of measuring ancilla `|0⟩` in Eq. (3) is `(‖V |φ⟩‖ / a)²`. -/
theorem lcu_success_prob {zero : κ} {w : κ → ℝ} (hw : ∀ i, 0 ≤ w i) (ha : 0 < ∑ i : κ, w i)
    (A : unitaryGroup κ ℂ)
    (hA : unitaryEquiv A (ket zero) =
      (((Real.sqrt (∑ i : κ, w i))⁻¹ : ℝ) : ℂ) • ∑ i : κ, (Real.sqrt (w i) : ℂ) • ket i)
    (U : κ → unitaryGroup ι ℂ) (φ : EuclideanSpace ℂ ι) :
    measureProb (unitaryEquiv (lcuUnitary A U) (prodState (ket zero) φ))
      (Finset.univ.filter fun p => p.1 = zero) =
      (‖lcuOperator w U φ‖ / ∑ i : κ, w i) ^ 2 := by
  rw [← norm_condState_sq, lcu_condState hw ha A hA U φ, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (le_of_lt ha)), inv_mul_eq_div]

/-- Post-measurement state conditioned on ancilla outcome `|0⟩` is `V |φ⟩ / ‖V |φ⟩‖`. -/
theorem lcu_postMeasure {zero : κ} {w : κ → ℝ} (hw : ∀ i, 0 ≤ w i) (ha : 0 < ∑ i : κ, w i)
    (A : unitaryGroup κ ℂ)
    (hA : unitaryEquiv A (ket zero) =
      (((Real.sqrt (∑ i : κ, w i))⁻¹ : ℝ) : ℂ) • ∑ i : κ, (Real.sqrt (w i) : ℂ) • ket i)
    (U : κ → unitaryGroup ι ℂ) (φ : EuclideanSpace ℂ ι) :
    postMeasure zero (unitaryEquiv (lcuUnitary A U) (prodState (ket zero) φ)) =
      ((‖lcuOperator w U φ‖⁻¹ : ℝ) : ℂ) • lcuOperator w U φ := by
  rw [postMeasure_def, lcu_condState hw ha A hA U φ, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (le_of_lt ha)), mul_inv, inv_inv, smul_smul,
    ← Complex.ofReal_mul]
  congr 1
  have hne : ∑ i : κ, w i ≠ 0 := ne_of_gt ha
  congr 1
  field_simp [hne]

end LCU

/-! ### General Quantum Amplitude Amplification (Brassard–Høyer–Mosca–Tapp, Ref. [17]) -/

section AmplitudeAmplification

/-- Orthogonal projection onto the subspace spanned by good basis states `S : Finset ι`. -/
noncomputable def goodProj {ι : Type*} (S : Finset ι) :
    EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι := by
  classical
  exact
    { toFun := fun ψ => WithLp.toLp 2 fun x => if x ∈ S then ψ.ofLp x else 0
      map_add' := fun ψ φ => by
        ext x
        simp only [PiLp.add_apply]
        split_ifs <;> simp
      map_smul' := fun c ψ => by
        ext x
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }

/-- Orthogonal projection onto the subspace spanned by bad basis states `Sᶜ`. -/
noncomputable def badProj {ι : Type*} (S : Finset ι) :
    EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι := by
  classical
  exact
    { toFun := fun ψ => WithLp.toLp 2 fun x => if x ∈ S then 0 else ψ.ofLp x
      map_add' := fun ψ φ => by
        ext x
        simp only [PiLp.add_apply]
        split_ifs <;> simp
      map_smul' := fun c ψ => by
        ext x
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }

private theorem goodProj_apply {ι : Type*} (S : Finset ι) (ψ : EuclideanSpace ℂ ι) (x : ι) :
    (goodProj S ψ).ofLp x = @ite _ (x ∈ S) (Classical.propDecidable _) (ψ.ofLp x) 0 := by
  classical
  unfold goodProj
  by_cases hx : x ∈ S <;> simp [hx]

private theorem badProj_apply {ι : Type*} (S : Finset ι) (ψ : EuclideanSpace ℂ ι) (x : ι) :
    (badProj S ψ).ofLp x = @ite _ (x ∈ S) (Classical.propDecidable _) 0 (ψ.ofLp x) := by
  classical
  unfold badProj
  by_cases hx : x ∈ S <;> simp [hx]

/-- Decomposition `ψ = goodProj S ψ + badProj S ψ`. -/
theorem goodProj_add_badProj {ι : Type*} (S : Finset ι) (ψ : EuclideanSpace ℂ ι) :
    goodProj S ψ + badProj S ψ = ψ := by
  ext x
  simp only [PiLp.add_apply, goodProj_apply, badProj_apply]
  split_ifs <;> simp

/-- Coordinate of `goodProj S ψ` on `x ∈ S` equals `ψ.ofLp x`. -/
theorem goodProj_ofLp_mem {ι : Type*} {S : Finset ι} {ψ : EuclideanSpace ℂ ι} {x : ι}
    (hx : x ∈ S) : (goodProj S ψ).ofLp x = ψ.ofLp x := by
  rw [goodProj_apply]
  simp [hx]

/-- Coordinate of `goodProj S ψ` on `x ∉ S` equals `0`. -/
theorem goodProj_ofLp_not_mem {ι : Type*} {S : Finset ι} {ψ : EuclideanSpace ℂ ι} {x : ι}
    (hx : x ∉ S) : (goodProj S ψ).ofLp x = 0 := by
  rw [goodProj_apply]
  simp [hx]

/-- `goodProj S` is idempotent (`goodProj S (goodProj S ψ) = goodProj S ψ`). -/
theorem goodProj_idem {ι : Type*} (S : Finset ι) (ψ : EuclideanSpace ℂ ι) :
    goodProj S (goodProj S ψ) = goodProj S ψ := by
  ext x
  by_cases hx : x ∈ S
  · rw [goodProj_ofLp_mem hx, goodProj_ofLp_mem hx]
  · rw [goodProj_ofLp_not_mem hx, goodProj_ofLp_not_mem hx]

section FiniteAA

variable {ι : Type*} [Fintype ι]

/-- The squared norm of `goodProj S ψ` equals `measureProb ψ S`. -/
theorem norm_goodProj_sq (S : Finset ι) (ψ : EuclideanSpace ℂ ι) :
    ‖goodProj S ψ‖ ^ 2 = measureProb ψ S := by
  classical
  rw [EuclideanSpace.norm_sq_eq, measureProb]
  have hite : ∀ x : ι, ‖(goodProj S ψ).ofLp x‖ ^ 2 = if x ∈ S then ‖ψ.ofLp x‖ ^ 2 else 0 := by
    intro x
    rw [goodProj_apply]
    split_ifs <;> simp
  simp_rw [hite, ← Finset.sum_filter]
  refine Finset.sum_congr (by ext x; simp) fun _ _ => rfl

/-- The squared norm of `badProj S ψ` equals `‖ψ‖² - measureProb ψ S`. -/
theorem norm_badProj_sq (S : Finset ι) (ψ : EuclideanSpace ℂ ι) :
    ‖badProj S ψ‖ ^ 2 = ‖ψ‖ ^ 2 - measureProb ψ S := by
  classical
  rw [← measureProb_compl, EuclideanSpace.norm_sq_eq, measureProb]
  have hite : ∀ x : ι, ‖(badProj S ψ).ofLp x‖ ^ 2 = if x ∉ S then ‖ψ.ofLp x‖ ^ 2 else 0 := by
    intro x
    rw [badProj_apply]
    split_ifs <;> simp_all
  simp_rw [hite, ← Finset.sum_filter]
  refine Finset.sum_congr (by ext x; simp) fun _ _ => rfl

/-- `goodProj S ψ` and `badProj S φ` are orthogonal. -/
theorem inner_goodProj_badProj (S : Finset ι) (ψ φ : EuclideanSpace ℂ ι) :
    inner ℂ (goodProj S ψ) (badProj S φ) = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_eq_zero fun x _ => ?_
  simp only [Pi.star_apply, goodProj_apply, badProj_apply]
  split_ifs <;> simp

/-- The good-subspace phase-flip reflection `S_χ = I - 2 Π_S`, negating amplitudes in `S`. -/
noncomputable def goodReflect (S : Finset ι) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
  let T : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι := LinearMap.id - (2 : ℂ) • goodProj S
  have hinv : T.comp T = LinearMap.id := by
    ext ψ x
    simp only [T, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.smul_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, goodProj_apply]
    split_ifs <;> ring
  { toLinearEquiv := LinearEquiv.ofLinearMap T T hinv hinv
    norm_map' := fun ψ => by
      have hsq : ‖T ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [T, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
          PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, goodProj_apply]
        split_ifs
        · have hneg : ψ.ofLp x - 2 * ψ.ofLp x = -ψ.ofLp x := by ring
          rw [hneg, norm_neg]
        · simp
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }

/-- `goodReflect S` negates vectors in the good subspace. -/
theorem goodReflect_goodProj (S : Finset ι) (ψ : EuclideanSpace ℂ ι) :
    goodReflect S (goodProj S ψ) = -goodProj S ψ := by
  ext x
  change ((LinearMap.id - (2 : ℂ) • goodProj S : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι)
    (goodProj S ψ)).ofLp x = (-goodProj S ψ).ofLp x
  simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
    PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, goodProj_apply]
  split_ifs <;> ring

/-- `goodReflect S` fixes vectors in the bad subspace. -/
theorem goodReflect_badProj (S : Finset ι) (ψ : EuclideanSpace ℂ ι) :
    goodReflect S (badProj S ψ) = badProj S ψ := by
  ext x
  change ((LinearMap.id - (2 : ℂ) • goodProj S : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι)
    (badProj S ψ)).ofLp x = (badProj S ψ).ofLp x
  simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, goodProj_apply, badProj_apply]
  split_ifs <;> ring

/-- Reflection about a unit state `ψ`: `v ↦ 2 ⟨ψ, v⟩ ψ - v`. -/
noncomputable def stateReflect (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
  let T : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι :=
    { toFun := fun v => (2 * inner ℂ ψ v) • ψ - v
      map_add' := fun u v => by
        rw [inner_add_right, mul_add, add_smul]
        abel
      map_smul' := fun c v => by
        rw [inner_smul_right, RingHom.id_apply, smul_sub, smul_smul]
        congr 1
        ring_nf }
  have hinner : inner ℂ ψ ψ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hψ]
    norm_num
  have hinv : T.comp T = LinearMap.id := by
    ext v x
    simp only [LinearMap.comp_apply, LinearMap.id_apply, T, LinearMap.coe_mk, AddHom.coe_mk,
      inner_sub_right, inner_smul_right, hinner, mul_one, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul]
    ring
  { toLinearEquiv := LinearEquiv.ofLinearMap T T hinv hinv
    norm_map' := fun v => by
      have hsq : ‖T v‖ ^ 2 = ‖v‖ ^ 2 := by
        have h1 : ((‖T v‖ ^ 2 : ℝ) : ℂ) = inner ℂ (T v) (T v) := by
          rw [Complex.ofReal_pow]
          exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (T v)).symm
        have h2 : ((‖v‖ ^ 2 : ℝ) : ℂ) = inner ℂ v v := by
          rw [Complex.ofReal_pow]
          exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v).symm
        have heq : inner ℂ (T v) (T v) = inner ℂ v v := by
          simp only [T, LinearMap.coe_mk, AddHom.coe_mk, inner_sub_left, inner_sub_right,
            inner_smul_left, inner_smul_right, hinner, mul_one, map_mul, Complex.conj_ofNat,
            inner_conj_symm]
          ring
        exact Complex.ofReal_injective (h1.trans (heq.trans h2.symm))
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }

/-- Action of `stateReflect ψ hψ` on `v` is `2 ⟨ψ, v⟩ ψ - v`. -/
theorem stateReflect_apply (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1) (v : EuclideanSpace ℂ ι) :
    stateReflect ψ hψ v = (2 * inner ℂ ψ v) • ψ - v := by
  rfl

/-- One amplitude amplification iteration `Q = 𝒜 (2 |ψ₀⟩⟨ψ₀| - I) 𝒜† S_χ` (Ref. [17]). -/
noncomputable def ampAmpIter (𝒜 : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (ψ₀ : EuclideanSpace ℂ ι) (hψ₀ : ‖ψ₀‖ = 1) (S : Finset ι) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
  ((goodReflect S).trans 𝒜.symm).trans ((stateReflect ψ₀ hψ₀).trans 𝒜)

/-- `ampAmpIter 𝒜 ψ₀ hψ₀ S` equals `(2 |𝒜 ψ₀⟩⟨𝒜 ψ₀| - I) ∘ S_χ`. -/
theorem ampAmpIter_apply (𝒜 : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (ψ₀ : EuclideanSpace ℂ ι) (hψ₀ : ‖ψ₀‖ = 1) (S : Finset ι) (v : EuclideanSpace ℂ ι) :
    ampAmpIter 𝒜 ψ₀ hψ₀ S v =
      (2 * inner ℂ (𝒜 ψ₀) (goodReflect S v)) • (𝒜 ψ₀) - goodReflect S v := by
  simp only [ampAmpIter, LinearIsometryEquiv.trans_apply, stateReflect_apply, map_sub, map_smul,
    LinearIsometryEquiv.apply_symm_apply]
  have hinner : inner ℂ ψ₀ (𝒜.symm (goodReflect S v)) = inner ℂ (𝒜 ψ₀) (goodReflect S v) := by
    rw [← 𝒜.inner_map_map ψ₀ (𝒜.symm (goodReflect S v)), LinearIsometryEquiv.apply_symm_apply]
  rw [hinner]

/-- The amplification angle `θ = arcsin (√p) ∈ [0, π / 2]`. -/
noncomputable def ampAmpAngle (p : ℝ) : ℝ :=
  Real.arcsin (Real.sqrt p)

/-- `sin (ampAmpAngle p) = √p` for `p ≤ 1`. -/
theorem sin_ampAmpAngle {p : ℝ} (hp1 : p ≤ 1) :
    Real.sin (ampAmpAngle p) = Real.sqrt p := by
  unfold ampAmpAngle
  refine Real.sin_arcsin (by linarith [Real.sqrt_nonneg p]) ?_
  calc Real.sqrt p ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hp1
    _ = 1 := Real.sqrt_one

/-- `cos (ampAmpAngle p) = √(1 - p)` for `0 ≤ p`. -/
theorem cos_ampAmpAngle {p : ℝ} (hp0 : 0 ≤ p) :
    Real.cos (ampAmpAngle p) = Real.sqrt (1 - p) := by
  unfold ampAmpAngle
  rw [Real.cos_arcsin, Real.sq_sqrt hp0]

/-- `0 ≤ ampAmpAngle p ≤ π / 2`. -/
theorem ampAmpAngle_mem_Icc (p : ℝ) : 0 ≤ ampAmpAngle p ∧ ampAmpAngle p ≤ π / 2 :=
  ⟨Real.arcsin_nonneg.mpr (Real.sqrt_nonneg p), Real.arcsin_le_pi_div_two _⟩

private theorem pow_succ_apply (Q : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (k : ℕ) (v : EuclideanSpace ℂ ι) :
    (Q ^ (k + 1)) v = Q ((Q ^ k) v) := by
  rw [pow_succ']
  rfl

/-- **Exact 2D invariant-subspace rotation of Amplitude Amplification**:
after `r` iterations of `Q = ampAmpIter 𝒜 ψ₀ hψ₀ S`,
`Q^r (𝒜 ψ₀) = sin((2r + 1)θ) |Ψ_good⟩ + cos((2r + 1)θ) |Ψ_bad⟩`. -/
theorem ampAmp_iterate (𝒜 : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (ψ₀ : EuclideanSpace ℂ ι) (hψ₀ : ‖ψ₀‖ = 1) (S : Finset ι)
    (hp0 : 0 < measureProb (𝒜 ψ₀) S) (hp1 : measureProb (𝒜 ψ₀) S < 1) (r : ℕ) :
    let Ψ := 𝒜 ψ₀
    let p := measureProb Ψ S
    let θ := ampAmpAngle p
    let ψ_good := (((Real.sqrt p)⁻¹ : ℝ) : ℂ) • goodProj S Ψ
    let ψ_bad := (((Real.sqrt (1 - p))⁻¹ : ℝ) : ℂ) • badProj S Ψ
    ((ampAmpIter 𝒜 ψ₀ hψ₀ S) ^ r) Ψ =
      (Real.sin ((2 * r + 1 : ℕ) * θ) : ℂ) • ψ_good +
      (Real.cos ((2 * r + 1 : ℕ) * θ) : ℂ) • ψ_bad := by
  intro Ψ p θ ψ_good ψ_bad
  have hΨ_norm : ‖Ψ‖ = 1 := by simp [Ψ, hψ₀]
  have hp_le : p ≤ 1 := le_of_lt hp1
  have hp_nn : 0 ≤ p := le_of_lt hp0
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hsin : Real.sin θ = Real.sqrt p := sin_ampAmpAngle hp_le
  have hcos : Real.cos θ = Real.sqrt (1 - p) := cos_ampAmpAngle hp_nn
  have hΨ_decomp : Ψ = (Real.sin θ : ℂ) • ψ_good + (Real.cos θ : ℂ) • ψ_bad := by
    rw [← goodProj_add_badProj S Ψ]
    congr 1
    · dsimp only [ψ_good]
      rw [smul_smul, ← Complex.ofReal_mul, hsin,
        mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr hp0)), Complex.ofReal_one, one_smul]
    · dsimp only [ψ_bad]
      rw [smul_smul, ← Complex.ofReal_mul, hcos,
        mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr h1p_pos)), Complex.ofReal_one, one_smul]
  have hgood_norm : ‖goodProj S Ψ‖ ^ 2 = p := norm_goodProj_sq S Ψ
  have hbad_norm : ‖badProj S Ψ‖ ^ 2 = 1 - p := by
    rw [norm_badProj_sq, hΨ_norm]; ring
  have hinner_g : inner ℂ Ψ ψ_good = (Real.sin θ : ℂ) := by
    rw [← goodProj_add_badProj S Ψ, inner_add_left]
    have h0 : inner ℂ (badProj S Ψ) ψ_good = 0 := by
      simp only [ψ_good, inner_smul_right]
      have hgb := inner_goodProj_badProj S Ψ Ψ
      rw [← inner_conj_symm] at hgb
      have hbg : inner ℂ (badProj S Ψ) (goodProj S Ψ) = 0 := by
        simpa using congrArg (starRingEnd ℂ) hgb
      rw [hbg, mul_zero]
    rw [h0, add_zero]
    simp only [ψ_good, inner_smul_right, inner_self_eq_norm_sq_to_K]
    change (((Real.sqrt p)⁻¹ : ℝ) : ℂ) * ((‖goodProj S Ψ‖ : ℝ) : ℂ) ^ 2 = (Real.sin θ : ℂ)
    rw [← Complex.ofReal_pow, hgood_norm, ← Complex.ofReal_mul, hsin]
    have hsq : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp_nn
    have hsne : Real.sqrt p ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp0)
    congr 1
    field_simp [hsne]
    exact hsq.symm
  have hinner_b : inner ℂ Ψ ψ_bad = (Real.cos θ : ℂ) := by
    rw [← goodProj_add_badProj S Ψ, inner_add_left]
    have h0 : inner ℂ (goodProj S Ψ) ψ_bad = 0 := by
      simp only [ψ_bad, inner_smul_right, inner_goodProj_badProj, mul_zero]
    rw [h0, zero_add]
    simp only [ψ_bad, inner_smul_right, inner_self_eq_norm_sq_to_K]
    change (((Real.sqrt (1 - p))⁻¹ : ℝ) : ℂ) * ((‖badProj S Ψ‖ : ℝ) : ℂ) ^ 2 = (Real.cos θ : ℂ)
    rw [← Complex.ofReal_pow, hbad_norm, ← Complex.ofReal_mul, hcos]
    have hsq : Real.sqrt (1 - p) ^ 2 = 1 - p :=
      Real.sq_sqrt (le_of_lt h1p_pos)
    have hsne : Real.sqrt (1 - p) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1p_pos)
    congr 1
    field_simp [hsne]
    exact hsq.symm
  have hQg : ampAmpIter 𝒜 ψ₀ hψ₀ S ψ_good =
      (Real.cos (2 * θ) : ℂ) • ψ_good - (Real.sin (2 * θ) : ℂ) • ψ_bad := by
    rw [ampAmpIter_apply]
    have hrg : goodReflect S ψ_good = -ψ_good := by
      simp only [ψ_good, map_smul, goodReflect_goodProj, smul_neg]
    change (2 * inner ℂ Ψ (goodReflect S ψ_good)) • Ψ - goodReflect S ψ_good = _
    rw [hrg, inner_neg_right, hinner_g, hΨ_decomp]
    have hc : (Real.cos (2 * θ) : ℂ) = 1 - 2 * (Real.sin θ : ℂ) * (Real.sin θ : ℂ) := by
      exact_mod_cast (by rw [Real.cos_two_mul']; linear_combination Real.cos_sq_add_sin_sq θ :
        Real.cos (2 * θ) = 1 - 2 * Real.sin θ * Real.sin θ)
    have hs : (Real.sin (2 * θ) : ℂ) = 2 * (Real.sin θ : ℂ) * (Real.cos θ : ℂ) := by
      exact_mod_cast Real.sin_two_mul θ
    rw [hc, hs]
    ext x
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
    ring
  have hQb : ampAmpIter 𝒜 ψ₀ hψ₀ S ψ_bad =
      (Real.sin (2 * θ) : ℂ) • ψ_good + (Real.cos (2 * θ) : ℂ) • ψ_bad := by
    rw [ampAmpIter_apply]
    have hrb : goodReflect S ψ_bad = ψ_bad := by
      simp only [ψ_bad, map_smul, goodReflect_badProj]
    change (2 * inner ℂ Ψ (goodReflect S ψ_bad)) • Ψ - goodReflect S ψ_bad = _
    rw [hrb, hinner_b, hΨ_decomp]
    have hc : (Real.cos (2 * θ) : ℂ) = 2 * (Real.cos θ : ℂ) * (Real.cos θ : ℂ) - 1 := by
      exact_mod_cast (by rw [Real.cos_two_mul]; ring :
        Real.cos (2 * θ) = 2 * Real.cos θ * Real.cos θ - 1)
    have hs : (Real.sin (2 * θ) : ℂ) = 2 * (Real.cos θ : ℂ) * (Real.sin θ : ℂ) := by
      exact_mod_cast (by rw [Real.sin_two_mul]; ring :
        Real.sin (2 * θ) = 2 * Real.cos θ * Real.sin θ)
    rw [hc, hs]
    ext x
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  induction r with
  | zero =>
    simpa [one_mul] using hΨ_decomp
  | succ k ih =>
    rw [pow_succ_apply, ih, map_add,
      (ampAmpIter 𝒜 ψ₀ hψ₀ S).map_smul _ ψ_good,
      (ampAmpIter 𝒜 ψ₀ hψ₀ S).map_smul _ ψ_bad, hQg, hQb]
    have hangle : ((2 * (k + 1) + 1 : ℕ) : ℝ) * θ = ((2 * k + 1 : ℕ) : ℝ) * θ + 2 * θ := by
      push_cast; ring
    rw [hangle, Real.sin_add, Real.cos_add]
    ext x
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
    ring

/-- After `r` rounds of Amplitude Amplification starting from initial success probability
`p = measureProb (𝒜 ψ₀) S`, the success probability is `sin²((2r + 1) * arcsin(√p))`. -/
theorem ampAmp_success_prob (𝒜 : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (ψ₀ : EuclideanSpace ℂ ι) (hψ₀ : ‖ψ₀‖ = 1) (S : Finset ι) (r : ℕ) :
    measureProb (((ampAmpIter 𝒜 ψ₀ hψ₀ S) ^ r) (𝒜 ψ₀)) S =
      Real.sin ((2 * r + 1 : ℕ) * ampAmpAngle (measureProb (𝒜 ψ₀) S)) ^ 2 := by
  set Ψ := 𝒜 ψ₀
  set p := measureProb Ψ S
  have hΨ_norm : ‖Ψ‖ = 1 := by simp [Ψ, hψ₀]
  have hp_nn : 0 ≤ p := measureProb_nonneg Ψ S
  have hp_le : p ≤ 1 := by
    calc p ≤ measureProb Ψ Finset.univ := measureProb_le_measureProb_univ Ψ S
      _ = ‖Ψ‖ ^ 2 := measureProb_univ Ψ
      _ = 1 := by rw [hΨ_norm]; norm_num
  by_cases hp0 : p = 0
  · have hgood0 : goodProj S Ψ = 0 := by
      have hsq := norm_goodProj_sq S Ψ
      rw [show measureProb Ψ S = 0 from hp0] at hsq
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hQfix : ampAmpIter 𝒜 ψ₀ hψ₀ S Ψ = Ψ := by
      rw [ampAmpIter_apply]
      have hrg : goodReflect S Ψ = Ψ := by
        rw [← goodProj_add_badProj S Ψ, hgood0, zero_add, goodReflect_badProj]
      rw [hrg, inner_self_eq_norm_sq_to_K, hΨ_norm]
      ext x
      simp only [Ψ, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      push_cast
      ring
    have hpow : ((ampAmpIter 𝒜 ψ₀ hψ₀ S) ^ r) Ψ = Ψ := by
      induction r with
      | zero => rfl
      | succ k ih => rw [pow_succ_apply, ih, hQfix]
    rw [hpow]
    simp [p, hp0, ampAmpAngle]
  · by_cases hp1 : p = 1
    · have hbad0 : badProj S Ψ = 0 := by
        have hsq := norm_badProj_sq S Ψ
        rw [hΨ_norm, show measureProb Ψ S = 1 from hp1] at hsq
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
      have hQfix : ampAmpIter 𝒜 ψ₀ hψ₀ S Ψ = -Ψ := by
        rw [ampAmpIter_apply]
        have hrg : goodReflect S Ψ = -Ψ := by
          rw [← goodProj_add_badProj S Ψ, hbad0, add_zero, goodReflect_goodProj]
        rw [hrg, inner_neg_right, inner_self_eq_norm_sq_to_K, hΨ_norm]
        ext x
        simp only [Ψ, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
        push_cast
        ring
      have hpow : ((ampAmpIter 𝒜 ψ₀ hψ₀ S) ^ r) Ψ = ((-1 : ℂ) ^ r) • Ψ := by
        induction r with
        | zero => simp
        | succ k ih =>
          rw [pow_succ_apply, ih, map_smul, hQfix, pow_succ]
          ext x
          simp only [PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
          ring
      rw [hpow, measureProb_smul, norm_pow, norm_neg, norm_one, one_pow, one_pow, one_mul]
      have hθ : ampAmpAngle p = π / 2 := by
        simp [ampAmpAngle, hp1]
      rw [hθ]
      have hsin1 : Real.sin (((2 * r + 1 : ℕ) : ℝ) * (π / 2)) ^ 2 = 1 := by
        have hmul : ((2 * r + 1 : ℕ) : ℝ) * (π / 2) = π / 2 + (r : ℝ) * π := by
          push_cast; ring
        rw [hmul, Real.sin_add_nat_mul_pi, Real.sin_pi_div_two]
        have hpow_sq : ((-1 : ℝ) ^ r) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm, pow_mul]
          norm_num
        simpa [mul_pow] using hpow_sq
      rw [hsin1]
      exact hp1
    · have hp_pos : 0 < p := lt_of_le_of_ne hp_nn (Ne.symm hp0)
      have hp_lt1 : p < 1 := lt_of_le_of_ne hp_le hp1
      rw [← norm_goodProj_sq, ampAmp_iterate 𝒜 ψ₀ hψ₀ S hp_pos hp_lt1 r]
      have hgg : goodProj S (goodProj S Ψ) = goodProj S Ψ := by
        ext x; simp only [goodProj_apply]; split_ifs <;> simp
      have hgb : goodProj S (badProj S Ψ) = 0 := by
        ext x; simp only [goodProj_apply, badProj_apply, PiLp.zero_apply]; split_ifs <;> simp
      rw [map_add, map_smul, map_smul, map_smul, map_smul, hgg, hgb, smul_zero, smul_zero,
        add_zero, norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
        norm_goodProj_sq, inv_pow, Real.sq_sqrt hp_nn]
      change Real.sin (((2 * r + 1 : ℕ) : ℝ) * ampAmpAngle p) ^ 2 * (p⁻¹ * p) = _
      rw [inv_mul_cancel₀ (ne_of_gt hp_pos), mul_one]

/-- After one round of Amplitude Amplification, the success probability is `p (3 - 4p)²`. -/
theorem ampAmp_one_round_prob (𝒜 : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (ψ₀ : EuclideanSpace ℂ ι) (hψ₀ : ‖ψ₀‖ = 1) (S : Finset ι) :
    measureProb (ampAmpIter 𝒜 ψ₀ hψ₀ S (𝒜 ψ₀)) S =
      measureProb (𝒜 ψ₀) S * (3 - 4 * measureProb (𝒜 ψ₀) S) ^ 2 := by
  have h1 := ampAmp_success_prob 𝒜 ψ₀ hψ₀ S 1
  simp only [pow_one] at h1
  rw [h1]
  set p := measureProb (𝒜 ψ₀) S
  have hp_nn : 0 ≤ p := measureProb_nonneg (𝒜 ψ₀) S
  have hp_le : p ≤ 1 := by
    calc p ≤ measureProb (𝒜 ψ₀) Finset.univ := measureProb_le_measureProb_univ _ S
      _ = ‖𝒜 ψ₀‖ ^ 2 := measureProb_univ _
      _ = 1 := by simp [hψ₀]
  have hsin : Real.sin (ampAmpAngle p) = Real.sqrt p := sin_ampAmpAngle hp_le
  have h3 : ((2 * 1 + 1 : ℕ) : ℝ) * ampAmpAngle p = 3 * ampAmpAngle p := by norm_num
  rw [h3, Real.sin_three_mul, hsin]
  have hsq : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp_nn
  calc (3 * Real.sqrt p - 4 * Real.sqrt p ^ 3) ^ 2
      = Real.sqrt p ^ 2 * (3 - 4 * Real.sqrt p ^ 2) ^ 2 := by ring
    _ = p * (3 - 4 * p) ^ 2 := by rw [hsq]

/-- **Optimal Amplitude Amplification round count**: for any initial success probability `p > 0`,
`r = ⌊π / (4 * arcsin(√p))⌋₊` satisfies `r ≤ π / (4 √p)` (`O(1 / √p)` rounds) and achieves
success probability at least `1 - p`. -/
theorem ampAmp_optimal_rounds (𝒜 : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (ψ₀ : EuclideanSpace ℂ ι) (hψ₀ : ‖ψ₀‖ = 1) (S : Finset ι)
    (hp : 0 < measureProb (𝒜 ψ₀) S) :
    let p := measureProb (𝒜 ψ₀) S
    let r := ⌊π / (4 * ampAmpAngle p)⌋₊
    (r : ℝ) ≤ π / (4 * Real.sqrt p) ∧
    1 - p ≤ measureProb (((ampAmpIter 𝒜 ψ₀ hψ₀ S) ^ r) (𝒜 ψ₀)) S := by
  intro p r
  have hp_le : p ≤ 1 := by
    calc p ≤ measureProb (𝒜 ψ₀) Finset.univ := measureProb_le_measureProb_univ _ S
      _ = ‖𝒜 ψ₀‖ ^ 2 := measureProb_univ _
      _ = 1 := by simp [hψ₀]
  set θ := ampAmpAngle p
  have hθ_pos : 0 < θ := by
    unfold θ ampAmpAngle
    exact Real.arcsin_pos.mpr (Real.sqrt_pos.mpr hp)
  have hθ_le : θ ≤ π / 2 := (ampAmpAngle_mem_Icc p).2
  have hsin_le : Real.sqrt p ≤ θ := by
    rw [← sin_ampAmpAngle hp_le]
    exact Real.sin_le (le_of_lt hθ_pos)
  constructor
  · have hr_le : (r : ℝ) ≤ π / (4 * θ) :=
      Nat.floor_le (div_nonneg (le_of_lt Real.pi_pos) (by positivity))
    calc (r : ℝ) ≤ π / (4 * θ) := hr_le
      _ ≤ π / (4 * Real.sqrt p) := by
        exact div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by positivity)
          (by linarith)
  · rw [ampAmp_success_prob]
    have hr_le : (r : ℝ) ≤ π / (4 * θ) :=
      Nat.floor_le (div_nonneg (le_of_lt Real.pi_pos) (by positivity))
    have hlt_r : π / (4 * θ) < (r : ℝ) + 1 := Nat.lt_floor_add_one _
    have h4r_le : 4 * ((r : ℝ) * θ) ≤ π := by
      have hmul := mul_le_mul_of_nonneg_right hr_le (show 0 ≤ 4 * θ by positivity)
      rw [div_mul_cancel₀ _ (by positivity)] at hmul
      linarith
    have h4r_gt : π < 4 * ((r : ℝ) * θ) + 4 * θ := by
      have hmul := mul_lt_mul_of_pos_right hlt_r (show 0 < 4 * θ by positivity)
      rw [div_mul_cancel₀ _ (by positivity)] at hmul
      linarith
    set δ : ℝ := ((2 * r + 1 : ℕ) : ℝ) * θ - π / 2
    have hδ_eq : δ = 2 * ((r : ℝ) * θ) + θ - π / 2 := by
      dsimp only [δ]; push_cast; ring
    have hδ_abs : |δ| ≤ θ := by
      rw [abs_le, hδ_eq]
      constructor <;> linarith [h4r_le, h4r_gt]
    have hsin_cos : Real.sin (((2 * r + 1 : ℕ) : ℝ) * θ) = Real.cos δ := by
      have harg : ((2 * r + 1 : ℕ) : ℝ) * θ = δ + π / 2 := by ring
      rw [harg, Real.sin_add_pi_div_two]
    rw [hsin_cos]
    have hcos_le : Real.cos θ ≤ Real.cos δ := by
      rw [← Real.cos_abs δ]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg δ)
        (le_trans hθ_le (by linarith [Real.pi_pos])) hδ_abs
    have hcos_nn : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ_pos], hθ_le⟩
    have hsq : Real.cos θ ^ 2 ≤ Real.cos δ ^ 2 :=
      pow_le_pow_left₀ hcos_nn hcos_le 2
    have hcos_sq : Real.cos θ ^ 2 = 1 - p := by
      rw [cos_ampAmpAngle (le_of_lt hp), Real.sq_sqrt (sub_nonneg.mpr hp_le)]
    linarith

end FiniteAA

end AmplitudeAmplification

end Papers.arxiv_2105_06230
