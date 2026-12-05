module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João H. Romeiro, Frederico Brito, "Quantum
   amplitude damping for solving homogeneous linear differential equations: A noninterferometric
   algorithm", arXiv:2111.05646, https://arxiv.org/abs/2111.05646, DOI:
   https://doi.org/10.1103/PhysRevA.107.012431. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05646.AmplitudeDamping
public import Papers.arxiv_2111_05646.QPE

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full Quantum Circuit, Deferred Measurement, and Exact-Phase Correctness

Formalizes Section 3.2.3–3.2.4 (Eq. 7) and Appendix A (lines 393–407) of Romeiro and Brito
(`arXiv:2111.05646`):

* Full 3-register unitary circuit `fullCircuitUnitary U θ` on
  `(Fin l → Bool) × (ZMod (2 ^ l) × ι)` (Environment × Phase × Work), combining QPE, the `l`-qubit
  `sim`-AD chain, and inverse QPE.
* Deferred measurement theorems (`deferred_measurement_condState`, `deferred_measurement_prob`,
  `deferred_measurement_postMeasure`): pushing environment measurement past inverse QPE preserves
  the success probability `p_S` and applies `U_QPE†` to the post-measurement state (Section 3.2.4).
* Conditioning on `|0⟩^{⊗ l}_env` equals the non-unitary operator `U_QPE† (G₀ ⊗ I) U_QPE`, with
  exact spectral success-probability formula `norm_sq_dampedPhaseWork_eq_sum`.
* Exact-phase correctness (`exact_phase_algorithm_correct`, Eq. 7 and Section 3.2.4): exact output
  `|ψ₃⟩`, `p_S = γ(t)`, `|ψ₄⟩ = |0⟩_phase ⊗ |x(t)⟩`, and exact reconstruction of `x(t)`.
* Idealized QPE state rounding bound (`round_div_sub_le`), no-wraparound lemma, and convergence
  of the idealized damped state as `l → ∞` (Appendix A, lines 399–407).
-/

public section

namespace Papers.arxiv_2111_05646

open scoped ComplexOrder Kronecker Matrix
open Filter Matrix Topology

section DeferredMeasurement

/-- **Deferred measurement (conditioning, Section 3.2.4):** applying a unitary `W` to the second
register commutes with conditioning on measurement outcome `e` of the first register. -/
theorem deferred_measurement_condState {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (W : Matrix.unitaryGroup β ℂ) (e : α) (Ψ : EuclideanSpace ℂ (α × β)) :
    Cslib.Quantum.condState e
        (Matrix.toEuclideanCLM (𝕜 := ℂ)
          (Cslib.Quantum.onSecond (ι := α) W : Matrix (α × β) (α × β) ℂ) Ψ) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (W : Matrix β β ℂ) (Cslib.Quantum.condState e Ψ) := by
  apply PiLp.ext
  intro b
  rw [Cslib.Quantum.condState_apply, Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM,
    Cslib.Quantum.coe_onSecond]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Cslib.Quantum.condState_apply]
  rw [Finset.sum_eq_single e]
  · simp
  · intro a _ ha; simp [Ne.symm ha]
  · intro h; exact absurd (Finset.mem_univ e) h

/-- **Deferred measurement (probability, Section 3.2.4):** applying a unitary `W` to the second
register does not change the probability of observing outcome `e` on the first register. -/
theorem deferred_measurement_prob {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (W : Matrix.unitaryGroup β ℂ) (e : α) (Ψ : EuclideanSpace ℂ (α × β)) :
    ‖Cslib.Quantum.condState e
        (Matrix.toEuclideanCLM (𝕜 := ℂ)
          (Cslib.Quantum.onSecond (ι := α) W : Matrix (α × β) (α × β) ℂ) Ψ)‖ ^ 2 =
      ‖Cslib.Quantum.condState e Ψ‖ ^ 2 := by
  rw [deferred_measurement_condState, norm_toEuclideanCLM_unitary]

/-- **Deferred measurement (normalized post-measurement state, Section 3.2.4):** applying a unitary
`W` after vs. before measuring the first register yields the same normalized post-measurement state
on the second register. -/
theorem deferred_measurement_postMeasure {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (W : Matrix.unitaryGroup β ℂ) (e : α) (Ψ : EuclideanSpace ℂ (α × β)) :
    Cslib.Quantum.postMeasure e
        (Matrix.toEuclideanCLM (𝕜 := ℂ)
          (Cslib.Quantum.onSecond (ι := α) W : Matrix (α × β) (α × β) ℂ) Ψ) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (W : Matrix β β ℂ) (Cslib.Quantum.postMeasure e Ψ) := by
  rw [Cslib.Quantum.postMeasure_def, Cslib.Quantum.postMeasure_def, deferred_measurement_condState,
    norm_toEuclideanCLM_unitary, map_smul]

end DeferredMeasurement

section FullThreeRegisterCircuit

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `l`-qubit `sim`-AD chain unitary reindexed to `(Fin l → Bool) × ZMod (2 ^ l)` via
`bitsEquivZMod l`. -/
noncomputable def simADChainZMod {l : ℕ} (θ : Fin l → ℝ) :
    Matrix.unitaryGroup ((Fin l → Bool) × ZMod (2 ^ l)) ℂ :=
  have : NeZero (2 ^ l) := ⟨by positivity⟩
  let e : ((Fin l → Bool) × ZMod (2 ^ l)) ≃ ((Fin l → Bool) × (Fin l → Bool)) :=
    (Equiv.refl (Fin l → Bool)).prodCongr (bitsEquivZMod l).symm
  ⟨(simADChainUnitary θ).submatrix e e, by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    have hunit : (simADChainUnitary θ)ᴴ * simADChainUnitary θ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff'.mp (simADChainUnitary_mem_unitaryGroup θ)
    ext p q
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
      Matrix.one_apply]
    rw [Equiv.sum_comp e (fun r ↦ star (simADChainUnitary θ r (e p)) * simADChainUnitary θ r (e q))]
    have h := congrFun (congrFun hunit (e p)) (e q)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
    rw [h]
    by_cases hpq : p = q
    · subst hpq; simp
    · have hne : e p ≠ e q := fun h' ↦ hpq (e.injective h')
      simp [hpq, hne]⟩

/-- The `l`-qubit `sim`-AD chain lifted to `(Fin l → Bool) × (ZMod (2 ^ l) × ι)`, acting trivially
on the work register `ι` (Fig. 1). -/
noncomputable def simADChainThree {l : ℕ} (θ : Fin l → ℝ) :
    Matrix.unitaryGroup ((Fin l → Bool) × (ZMod (2 ^ l) × ι)) ℂ :=
  have : NeZero (2 ^ l) := ⟨by positivity⟩
  ⟨Matrix.of fun p q ↦
      if p.2.2 = q.2.2 then
        (simADChainZMod θ : Matrix ((Fin l → Bool) × ZMod (2 ^ l)) _ ℂ) (p.1, p.2.1) (q.1, q.2.1)
      else 0, by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    have hunit : ((simADChainZMod θ).1)ᴴ * (simADChainZMod θ).1 = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self (simADChainZMod θ)
    ext ⟨e₁, j₁, a₁⟩ ⟨e₂, j₂, a₂⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
      Fintype.sum_prod_type]
    by_cases ha : a₁ = a₂
    · subst ha
      have hinner : ∀ e : Fin l → Bool, ∀ j : ZMod (2 ^ l),
          ∑ a : ι,
            star (if a = a₁ then (simADChainZMod θ : Matrix _ _ ℂ) (e, j) (e₁, j₁) else 0) *
            (if a = a₁ then (simADChainZMod θ : Matrix _ _ ℂ) (e, j) (e₂, j₂) else 0) =
          star ((simADChainZMod θ : Matrix _ _ ℂ) (e, j) (e₁, j₁)) *
            (simADChainZMod θ : Matrix _ _ ℂ) (e, j) (e₂, j₂) := by
        intro e j
        rw [Finset.sum_eq_single a₁]
        · simp
        · intro a _ ha'; simp [ha']
        · intro h; exact absurd (Finset.mem_univ a₁) h
      simp_rw [hinner]
      have hpair := congrFun (congrFun hunit (e₁, j₁)) (e₂, j₂)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
        Fintype.sum_prod_type] at hpair
      rw [hpair]
      by_cases hej : (e₁, j₁) = (e₂, j₂)
      · rcases Prod.mk.inj hej with ⟨rfl, rfl⟩; simp
      · have hne : (e₁, j₁, a₁) ≠ (e₂, j₂, a₁) := by
          intro h
          rcases Prod.mk.inj h with ⟨rfl, h2⟩
          rcases Prod.mk.inj h2 with ⟨rfl, _⟩
          exact hej rfl
        simp [hej, hne]
    · have hne : (e₁, j₁, a₁) ≠ (e₂, j₂, a₂) := fun h ↦ ha (congrArg (fun x ↦ x.2.2) h)
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun j _ ↦
        Finset.sum_eq_zero fun a _ ↦ ?_
      by_cases ha1 : a = a₁
      · subst ha1; simp [ha]
      · simp [ha1]⟩

/-- Full 4-stage quantum circuit unitary `U_full = (I ⊗ U_QPE†) · U_AD_chain · (I ⊗ U_QPE)`
on `(Fin l → Bool) × (ZMod (2 ^ l) × ι)` (Section 3.2, Fig. 1). -/
noncomputable def fullCircuitUnitary (U : Matrix.unitaryGroup ι ℂ) {l : ℕ} (θ : Fin l → ℝ) :
    Matrix.unitaryGroup ((Fin l → Bool) × (ZMod (2 ^ l) × ι)) ℂ :=
  have : NeZero (2 ^ l) := ⟨by positivity⟩
  Cslib.Quantum.onSecond (star (qpeUnitary U l)) *
    simADChainThree θ *
    Cslib.Quantum.onSecond (qpeUnitary U l)

/-- Unnormalized state on `(Phase, Work)` right after the `sim`-AD stage conditioned on measuring
`|0⟩^{⊗ l}` on the environment register: `(G ⊗ I) U_QPE (|0⟩ ⊗ |ψ⟩)`. -/
noncomputable def dampedPhaseWork (U : Matrix.unitaryGroup ι ℂ) {l : ℕ}
    (G : Matrix (ZMod (2 ^ l)) (ZMod (2 ^ l)) ℂ) (ψ : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ (ZMod (2 ^ l) × ι) :=
  have : NeZero (2 ^ l) := ⟨by positivity⟩
  Matrix.toEuclideanCLM (𝕜 := ℂ) (G ⊗ₖ (1 : Matrix ι ι ℂ))
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (qpeUnitary U l : Matrix _ _ ℂ)
      (Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : ZMod (2 ^ l))) ψ))

/-- Explicit action formula for `dampedPhaseWork`. -/
theorem dampedPhaseWork_eq (U : Matrix.unitaryGroup ι ℂ) {l : ℕ}
    (G : Matrix (ZMod (2 ^ l)) (ZMod (2 ^ l)) ℂ) (ψ : EuclideanSpace ℂ ι) :
    dampedPhaseWork U G ψ =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (G ⊗ₖ (1 : Matrix ι ι ℂ))
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (qpeUnitary U l : Matrix _ _ ℂ)
          (Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : ZMod (2 ^ l))) ψ)) := by
  rfl

/-- Unnormalized state on `(Phase, Work)` at the end of the full circuit (after inverse QPE),
conditioned on measuring `|0⟩^{⊗ l}` on the environment register:
`U_QPE† (G ⊗ I) U_QPE (|0⟩ ⊗ |ψ⟩)`. -/
noncomputable def unnormalizedCircuitOutput (U : Matrix.unitaryGroup ι ℂ) {l : ℕ}
    (G : Matrix (ZMod (2 ^ l)) (ZMod (2 ^ l)) ℂ) (ψ : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ (ZMod (2 ^ l) × ι) :=
  have : NeZero (2 ^ l) := ⟨by positivity⟩
  Matrix.toEuclideanCLM (𝕜 := ℂ) (star (qpeUnitary U l) : Matrix _ _ ℂ)
    (dampedPhaseWork U G ψ)

/-- Explicit action formula for `unnormalizedCircuitOutput`. -/
theorem unnormalizedCircuitOutput_eq (U : Matrix.unitaryGroup ι ℂ) {l : ℕ}
    (G : Matrix (ZMod (2 ^ l)) (ZMod (2 ^ l)) ℂ) (ψ : EuclideanSpace ℂ ι) :
    unnormalizedCircuitOutput U G ψ =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (star (qpeUnitary U l) : Matrix _ _ ℂ)
        (dampedPhaseWork U G ψ) := by
  rfl

/-- Conditioning `simADChainThree θ` applied to `|0⟩^{⊗ l}_env ⊗ Φ` on `env = |0⟩^{⊗ l}` equals
`(G ⊗ I) Φ` whenever `tensorKrausE0 θ` matches `G` under `bitsEquivZMod l`. -/
theorem simADChainThree_condState_zero {l : ℕ} (θ : Fin l → ℝ)
    (G : Matrix (ZMod (2 ^ l)) (ZMod (2 ^ l)) ℂ)
    (hG : ∀ x y : Fin l → Bool,
      tensorKrausE0 θ x y = G (bitsEquivZMod l x) (bitsEquivZMod l y))
    (Φ : EuclideanSpace ℂ (ZMod (2 ^ l) × ι)) :
    Cslib.Quantum.condState (fun _ : Fin l ↦ false)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (simADChainThree (ι := ι) θ).1
          (Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ : Fin l ↦ false)) Φ)) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (G ⊗ₖ (1 : Matrix ι ι ℂ)) Φ := by
  have : NeZero (2 ^ l) := ⟨by positivity⟩
  apply PiLp.ext
  rintro ⟨j, a⟩
  rw [Cslib.Quantum.condState_apply, Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, simADChainThree,
    Matrix.of_apply, Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (fun _ : Fin l ↦ false)]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single a, Finset.sum_eq_single a]
    · simp only [↓reduceIte, one_mul, mul_one]
      congr 1
      have hsim : (simADChainZMod θ).1 ((fun _ : Fin l ↦ false), j)
            ((fun _ : Fin l ↦ false), k) =
          tensorKrausE0 θ ((bitsEquivZMod l).symm j) ((bitsEquivZMod l).symm k) := by
        simp only [simADChainZMod, Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.refl_apply,
          Prod.map_apply, simADChainUnitary_apply, tensorKrausE0_apply]
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        simpa using simADGate_apply_input_false (θ r) false
          ((bitsEquivZMod l).symm j r) ((bitsEquivZMod l).symm k r)
      rw [hsim, hG, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ a) h
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ a) h
  · intro e _ he
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    simp [he]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Conditioning the full 3-register circuit on measuring `|0⟩^{⊗ l}` on the environment register
yields `unnormalizedCircuitOutput U G ψ` (Section 3.2.4). -/
theorem fullCircuitUnitary_condState_zero (U : Matrix.unitaryGroup ι ℂ) {l : ℕ}
    (θ : Fin l → ℝ) (G : Matrix (ZMod (2 ^ l)) (ZMod (2 ^ l)) ℂ)
    (hG : ∀ x y : Fin l → Bool,
      tensorKrausE0 θ x y = G (bitsEquivZMod l x) (bitsEquivZMod l y))
    (ψ : EuclideanSpace ℂ ι) :
    Cslib.Quantum.condState (fun _ : Fin l ↦ false)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (fullCircuitUnitary U θ : Matrix _ _ ℂ)
          (Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ : Fin l ↦ false))
            (Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : ZMod (2 ^ l))) ψ))) =
      unnormalizedCircuitOutput U G ψ := by
  have : NeZero (2 ^ l) := ⟨by positivity⟩
  have hmul : (fullCircuitUnitary U θ).1 =
      (Cslib.Quantum.onSecond (ι := Fin l → Bool) (star (qpeUnitary U l))).1 *
        (simADChainThree (ι := ι) θ).1 *
        (Cslib.Quantum.onSecond (ι := Fin l → Bool) (qpeUnitary U l)).1 := by
    simp [fullCircuitUnitary]
  rw [hmul, map_mul, map_mul]
  change Cslib.Quantum.condState (fun _ : Fin l ↦ false)
      (Matrix.toEuclideanCLM (𝕜 := ℂ)
        (Cslib.Quantum.onSecond (ι := Fin l → Bool) (star (qpeUnitary U l))).1
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (simADChainThree (ι := ι) θ).1
          (Matrix.toEuclideanCLM (𝕜 := ℂ)
            (Cslib.Quantum.onSecond (ι := Fin l → Bool) (qpeUnitary U l)).1
            (Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ : Fin l ↦ false))
              (Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : ZMod (2 ^ l))) ψ))))) =
    unnormalizedCircuitOutput U G ψ
  have hstep1 : Matrix.toEuclideanCLM (𝕜 := ℂ)
        (Cslib.Quantum.onSecond (ι := Fin l → Bool) (qpeUnitary U l)).1
        (Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ : Fin l ↦ false))
          (Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : ZMod (2 ^ l))) ψ)) =
      Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ : Fin l ↦ false))
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (qpeUnitary U l).1
          (Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : ZMod (2 ^ l))) ψ)) := by
    apply PiLp.ext
    rintro ⟨e, p⟩
    rw [Matrix.ofLp_toEuclideanCLM, Cslib.Quantum.coe_onSecond,
      Cslib.Quantum.kronecker_mulVec_prodState, Matrix.one_mulVec,
      Cslib.Quantum.prodState_apply, Matrix.ofLp_toEuclideanCLM]
  rw [hstep1, deferred_measurement_condState, simADChainThree_condState_zero θ G hG]
  rfl

/-- Success probability of measuring `|0⟩^{⊗ l}` on the environment register at the end of the
full circuit equals `‖dampedPhaseWork U G ψ‖²`. -/
theorem fullCircuitUnitary_successProb_eq (U : Matrix.unitaryGroup ι ℂ) {l : ℕ}
    (θ : Fin l → ℝ) (G : Matrix (ZMod (2 ^ l)) (ZMod (2 ^ l)) ℂ)
    (hG : ∀ x y : Fin l → Bool,
      tensorKrausE0 θ x y = G (bitsEquivZMod l x) (bitsEquivZMod l y))
    (ψ : EuclideanSpace ℂ ι) :
    ‖Cslib.Quantum.condState (fun _ : Fin l ↦ false)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (fullCircuitUnitary U θ : Matrix _ _ ℂ)
          (Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ : Fin l ↦ false))
            (Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : ZMod (2 ^ l))) ψ)))‖ ^ 2 =
      ‖dampedPhaseWork U G ψ‖ ^ 2 := by
  have : NeZero (2 ^ l) := ⟨by positivity⟩
  rw [fullCircuitUnitary_condState_zero U θ G hG ψ, unnormalizedCircuitOutput,
    ← Unitary.coe_star, norm_toEuclideanCLM_unitary (star (qpeUnitary U l))]

/-- Action of a diagonal phase operator `diagonal d ⊗ₖ 1` on a product state `|φ⟩ ⊗ |v⟩`. -/
theorem diagonal_kronecker_one_prodState {L : ℕ} [NeZero L] (g : ZMod L → ℂ)
    (φ : EuclideanSpace ℂ (ZMod L)) (v : EuclideanSpace ℂ ι) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal g ⊗ₖ (1 : Matrix ι ι ℂ))
        (Cslib.Quantum.prodState φ v) =
      Cslib.Quantum.prodState (WithLp.toLp 2 fun j ↦ g j * φ.ofLp j) v := by
  apply PiLp.ext
  rintro ⟨j, a⟩
  rw [Matrix.ofLp_toEuclideanCLM, Cslib.Quantum.kronecker_mulVec_prodState, Matrix.one_mulVec]
  simp [Matrix.mulVec_diagonal, Cslib.Quantum.prodState_apply]

/-- Exact spectral formula for the success probability `p_S` of the full circuit with any unitary
`U` diagonalized in `hA.eigenvectorBasis` and any diagonal damping operator `G = diagonal g`. -/
theorem norm_sq_dampedPhaseWork_eq_sum {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (U : Matrix.unitaryGroup ι ℂ) (φ : ι → ℝ)
    (hU : ∀ i : ι, Matrix.toEuclideanCLM (𝕜 := ℂ) (U : Matrix ι ι ℂ) (hA.eigenvectorBasis i) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (φ i : ℂ)) • hA.eigenvectorBasis i)
    (l : ℕ) (g : ZMod (2 ^ l) → ℂ) (ψ : EuclideanSpace ℂ ι) :
    ‖dampedPhaseWork U (Matrix.diagonal g) ψ‖ ^ 2 =
      ∑ i : ι, ‖eigenCoeff hA ψ i‖ ^ 2 *
        ∑ j : ZMod (2 ^ l), ‖qpeAmp (2 ^ l) (φ i) j‖ ^ 2 * ‖g j‖ ^ 2 := by
  have : NeZero (2 ^ l) := ⟨by positivity⟩
  have hψ : ψ = ∑ i : ι, eigenCoeff hA ψ i • hA.eigenvectorBasis i := by
    simpa [eigenCoeff_eq_repr] using (hA.eigenvectorBasis.sum_repr ψ).symm
  have hdamp : dampedPhaseWork U (Matrix.diagonal g) ψ =
      ∑ i : ι, eigenCoeff hA ψ i •
        Cslib.Quantum.prodState
          (WithLp.toLp 2 fun j : ZMod (2 ^ l) ↦ g j * qpeAmp (2 ^ l) (φ i) j)
          (hA.eigenvectorBasis i) := by
    rw [dampedPhaseWork]
    conv_lhs => rw [hψ]
    rw [prodState_sum_right, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul, qpeUnitary_apply_eigenstate U l (hU i),
      diagonal_kronecker_one_prodState]
    simp only [qpePhaseState_ofLp]
  rw [hdamp, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  have hcoord : ∀ j : ZMod (2 ^ l),
      ∑ a : ι,
        ‖(∑ i : ι, eigenCoeff hA ψ i •
            Cslib.Quantum.prodState
              (WithLp.toLp 2 fun k : ZMod (2 ^ l) ↦ g k * qpeAmp (2 ^ l) (φ i) k)
              (hA.eigenvectorBasis i)).ofLp (j, a)‖ ^ 2 =
      ∑ i : ι, ‖eigenCoeff hA ψ i * (g j * qpeAmp (2 ^ l) (φ i) j)‖ ^ 2 := by
    intro j
    let vec : EuclideanSpace ℂ ι :=
      ∑ i : ι, (eigenCoeff hA ψ i * (g j * qpeAmp (2 ^ l) (φ i) j)) • hA.eigenvectorBasis i
    have hEq : ∀ a : ι,
        (∑ i : ι, eigenCoeff hA ψ i •
          Cslib.Quantum.prodState
            (WithLp.toLp 2 fun k : ZMod (2 ^ l) ↦ g k * qpeAmp (2 ^ l) (φ i) k)
            (hA.eigenvectorBasis i)).ofLp (j, a) = vec.ofLp a := by
      intro a
      simp only [vec, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Cslib.Quantum.prodState_apply]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    simp_rw [hEq]
    have hnorm : ∑ a : ι, ‖vec.ofLp a‖ ^ 2 = ‖vec‖ ^ 2 := (EuclideanSpace.norm_sq_eq vec).symm
    rw [hnorm, ← hA.eigenvectorBasis.repr.norm_map vec, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrepr : hA.eigenvectorBasis.repr vec i =
        eigenCoeff hA ψ i * (g j * qpeAmp (2 ^ l) (φ i) j) := by
      simp [vec, map_sum, map_smul, OrthonormalBasis.repr_self, Pi.single_apply]
    rw [hrepr]
  simp_rw [hcoord]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [norm_mul, norm_mul, mul_pow, mul_pow]
  ring

end FullThreeRegisterCircuit

section ExactPhaseAndAppendixA

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- Right scalar multiplication of `Cslib.Quantum.prodState`. -/
theorem prodState_smul_right {α : Type*} (c : ℂ) (ψ : EuclideanSpace ℂ α)
    (v : EuclideanSpace ℂ ι) :
    Cslib.Quantum.prodState ψ (c • v) = c • Cslib.Quantum.prodState ψ v := by
  apply PiLp.ext
  rintro ⟨j, a⟩
  simp [Cslib.Quantum.prodState_apply, mul_left_comm]

/-- Identification of `eigenCoeff hA (normalizedState x₀) i` with `normalizedCoeff hA x₀ i`. -/
theorem eigenCoeff_normalizedState {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (x₀ : EuclideanSpace ℂ ι) (i : ι) :
    eigenCoeff hA (normalizedState x₀) i = normalizedCoeff hA x₀ i := by
  rw [eigenCoeff_eq_repr, normalizedState_eq, map_smul, PiLp.smul_apply, smul_eq_mul,
    normalizedCoeff_eq_div, eigenCoeff_eq_repr, div_eq_inv_mul]

/-- **Exact-phase correctness theorem (Section 3.2.3 Eq. 7 and Section 3.2.4):**
when every eigenphase `φ_i = 1 - a_i / ‖A‖₂` is represented exactly by an `l`-bit integer `d i`,
conditioning the full positive-definite circuit on environment outcome `|0⟩^{⊗ l}` yields:
1. Unnormalized damped state `(G₀ ⊗ I) |ψ₂⟩ = ∑_i c_i exp(-(‖A‖₂ - a_i) t) |d_i⟩ ⊗ |v_i⟩` (Eq. 7);
2. Exact success probability `p_S = γ(t)` (Section 3.2.4);
3. Normalized final state `|ψ₄⟩ = |0⟩_phase ⊗ |x(t)⟩` (Section 3.2.4);
4. Exact HLDE solution reconstruction `x(t) = √p_S ‖x₀‖ exp(‖A‖₂ t) |x(t)⟩`. -/
theorem exact_phase_algorithm_correct {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (hAne : A ≠ 0)
    {x₀ : EuclideanSpace ℂ ι} (hx₀ : x₀ ≠ 0) {t : ℝ} (ht : 0 ≤ t) (l : ℕ)
    (d : ι → ZMod (2 ^ l))
    (hd : ∀ i : ι, ((2 ^ l : ℕ) : ℝ) * posDefPhase hA i = ((d i).val : ℝ)) :
    let U : Matrix.unitaryGroup ι ℂ := ⟨posDefUnitary A, posDefUnitary_mem_unitaryGroup hA⟩
    let θ : Fin l → ℝ := fun k ↦ adAngle (spectralOpNorm A) t l k.val
    let init : EuclideanSpace ℂ ((Fin l → Bool) × (ZMod (2 ^ l) × ι)) :=
      Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ : Fin l ↦ false))
        (Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : ZMod (2 ^ l))) (normalizedState x₀))
    let out : EuclideanSpace ℂ ((Fin l → Bool) × (ZMod (2 ^ l) × ι)) :=
      Matrix.toEuclideanCLM (𝕜 := ℂ) (fullCircuitUnitary U θ : Matrix _ _ ℂ) init
    dampedPhaseWork U (dampingOp (spectralOpNorm A) t l) (normalizedState x₀) =
      ∑ i : ι, ((Real.exp (-(spectralOpNorm A - hA.eigenvalues i) * t) : ℝ) : ℂ) •
        (normalizedCoeff hA x₀ i •
          Cslib.Quantum.prodState (Cslib.Quantum.ket (d i)) (hA.eigenvectorBasis i)) ∧
    ‖Cslib.Quantum.condState (fun _ : Fin l ↦ false) out‖ ^ 2 = normFactor hA x₀ t ∧
    Cslib.Quantum.postMeasure (fun _ : Fin l ↦ false) out =
      Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : ZMod (2 ^ l))) (targetState hA x₀ t) ∧
    exactSolution A x₀ t =
      ((Real.sqrt (‖Cslib.Quantum.condState (fun _ : Fin l ↦ false) out‖ ^ 2) *
        ‖x₀‖ * Real.exp (spectralOpNorm A * t) : ℝ) : ℂ) • targetState hA x₀ t := by
  have : NeZero (2 ^ l) := ⟨by positivity⟩
  set U : Matrix.unitaryGroup ι ℂ := ⟨posDefUnitary A, posDefUnitary_mem_unitaryGroup hA⟩
  set θ : Fin l → ℝ := fun k ↦ adAngle (spectralOpNorm A) t l k.val
  set init := Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ : Fin l ↦ false))
    (Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : ZMod (2 ^ l))) (normalizedState x₀))
  set out := Matrix.toEuclideanCLM (𝕜 := ℂ) (fullCircuitUnitary U θ : Matrix _ _ ℂ) init
  have hLpos : (0 : ℝ) < ((2 ^ l : ℕ) : ℝ) := by positivity
  have hAnorm_pos : 0 < spectralOpNorm A := spectralOpNorm_pos_of_ne_zero hAne
  have hG : ∀ x y : Fin l → Bool,
      tensorKrausE0 θ x y =
        dampingOp (spectralOpNorm A) t l (bitsEquivZMod l x) (bitsEquivZMod l y) :=
    fun x y ↦ tensorKrausE0_eq_dampingOp hAnorm_pos.le ht l x y
  have hphase_exact : ∀ i : ι,
      qpePhaseState (2 ^ l) (posDefPhase hA i) = Cslib.Quantum.ket (d i) := fun i ↦
    qpePhaseState_exact ⟨0, by simpa using hd i⟩
  have hexp_eq : ∀ i : ι,
      -spectralOpNorm A * ((d i).val : ℝ) * t / ((2 ^ l : ℕ) : ℝ) =
        -(spectralOpNorm A - hA.eigenvalues i) * t := by
    intro i
    have hdi := hd i
    rw [posDefPhase_eq] at hdi
    rw [← hdi]
    field_simp [hLpos.ne', hAnorm_pos.ne']
  -- Part 1: exact formula for dampedPhaseWork (Eq. 7)
  have h1 : dampedPhaseWork U (dampingOp (spectralOpNorm A) t l) (normalizedState x₀) =
      ∑ i : ι, ((Real.exp (-(spectralOpNorm A - hA.eigenvalues i) * t) : ℝ) : ℂ) •
        (normalizedCoeff hA x₀ i •
          Cslib.Quantum.prodState (Cslib.Quantum.ket (d i)) (hA.eigenvectorBasis i)) := by
    rw [dampedPhaseWork, qpeUnitary_apply_posDef hA x₀ l, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, hphase_exact i, dampingOp_eq_diagonal, diagonal_kronecker_one_prodState]
    have hdiag_ket : (WithLp.toLp 2 fun j : ZMod (2 ^ l) ↦
        (Real.exp (-spectralOpNorm A * (j.val : ℝ) * t / ((2 ^ l : ℕ) : ℝ)) : ℂ) *
          (Cslib.Quantum.ket (d i)).ofLp j) =
        ((Real.exp (-(spectralOpNorm A - hA.eigenvalues i) * t) : ℝ) : ℂ) •
          Cslib.Quantum.ket (d i) := by
      apply PiLp.ext
      intro j
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Cslib.Quantum.ket_apply]
      by_cases hjd : j = d i
      · subst hjd
        simp only [↓reduceIte, mul_one]
        rw [hexp_eq i]
      · simp [hjd]
    rw [hdiag_ket, Cslib.Quantum.prodState_smul_left, smul_comm]
  -- Part 2: success probability equals γ(t)
  have h2 : ‖Cslib.Quantum.condState (fun _ : Fin l ↦ false) out‖ ^ 2 = normFactor hA x₀ t := by
    have hprob := fullCircuitUnitary_successProb_eq U θ (dampingOp (spectralOpNorm A) t l) hG
      (normalizedState x₀)
    change ‖Cslib.Quantum.condState (fun _ : Fin l ↦ false) out‖ ^ 2 = normFactor hA x₀ t
    rw [hprob, dampingOp_eq_diagonal,
      norm_sq_dampedPhaseWork_eq_sum hA U (posDefPhase hA)
        (posDefUnitary_toEuclideanCLM_eigenvectorBasis hA) l _ (normalizedState x₀),
      normFactor_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hamp : ∀ j : ZMod (2 ^ l),
        qpeAmp (2 ^ l) (posDefPhase hA i) j = if j = d i then 1 else 0 := by
      intro j
      have h := congrArg (fun v : EuclideanSpace ℂ (ZMod (2 ^ l)) ↦ v.ofLp j) (hphase_exact i)
      simpa [Cslib.Quantum.ket_apply] using h
    rw [Finset.sum_eq_single (d i)]
    · simp only [hamp (d i), ↓reduceIte, norm_one, one_pow, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
      rw [eigenCoeff_normalizedState, hexp_eq i]
      congr 2
      ring
    · intro j _ hj; simp [hamp j, hj]
    · intro h; exact absurd (Finset.mem_univ (d i)) h
  -- Part 3: inverse QPE uncomputes phase register to |0⟩ ⊗ |x(t)⟩
  have h3 : Cslib.Quantum.postMeasure (fun _ : Fin l ↦ false) out =
      Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : ZMod (2 ^ l))) (targetState hA x₀ t) := by
    rw [Cslib.Quantum.postMeasure_def]
    have hcond : Cslib.Quantum.condState (fun _ : Fin l ↦ false) out =
        unnormalizedCircuitOutput U (dampingOp (spectralOpNorm A) t l) (normalizedState x₀) :=
      fullCircuitUnitary_condState_zero U θ (dampingOp (spectralOpNorm A) t l) hG
        (normalizedState x₀)
    have hnorm_cond : ‖Cslib.Quantum.condState (fun _ : Fin l ↦ false) out‖ =
        Real.sqrt (normFactor hA x₀ t) := by
      rw [← Real.sqrt_sq (norm_nonneg _), h2]
    rw [hnorm_cond, hcond, unnormalizedCircuitOutput, h1, map_sum, targetState_eq,
      prodState_smul_right, prodState_sum_right, Complex.ofReal_inv]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul, prodState_smul_right]
    have hqpe_inv :
        Matrix.toEuclideanCLM (𝕜 := ℂ) (star (qpeUnitary U l) : Matrix _ _ ℂ)
          (Cslib.Quantum.prodState (Cslib.Quantum.ket (d i)) (hA.eigenvectorBasis i)) =
        Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : ZMod (2 ^ l))) (hA.eigenvectorBasis i) := by
      have hfwd :=
        qpeUnitary_apply_eigenstate U l (posDefUnitary_toEuclideanCLM_eigenvectorBasis hA i)
      rw [hphase_exact i] at hfwd
      rw [← hfwd, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
        Unitary.coe_star_mul_self, map_one]
      rfl
    rw [hqpe_inv]
  -- Part 4: exact reconstruction
  have h4 : exactSolution A x₀ t =
      ((Real.sqrt (‖Cslib.Quantum.condState (fun _ : Fin l ↦ false) out‖ ^ 2) *
        ‖x₀‖ * Real.exp (spectralOpNorm A * t) : ℝ) : ℂ) • targetState hA x₀ t := by
    rw [h2]
    exact exactSolution_eq_scale_targetState hA hx₀ t
  exact ⟨h1, h2, h3, h4⟩

/-- Rounding accuracy bound (Appendix A, line 404): `|⌊L z⌉ / L - z| ≤ 1 / (2 L) ≤ 1 / L`. -/
theorem round_div_sub_le {L : ℕ} (hL : 1 ≤ L) (z : ℝ) :
    |(round ((L : ℝ) * z) : ℝ) / (L : ℝ) - z| ≤ 1 / (2 * (L : ℝ)) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr : |(round ((L : ℝ) * z) : ℝ) - (L : ℝ) * z| ≤ 1 / 2 := by
    rw [abs_sub_comm]
    exact abs_sub_round ((L : ℝ) * z)
  have hrew : (round ((L : ℝ) * z) : ℝ) / (L : ℝ) - z =
      ((round ((L : ℝ) * z) : ℝ) - (L : ℝ) * z) / (L : ℝ) := by
    field_simp [hLpos.ne']
  rw [hrew, abs_div, abs_of_pos hLpos]
  calc |(round ((L : ℝ) * z) : ℝ) - (L : ℝ) * z| / (L : ℝ)
      ≤ (1 / 2) / (L : ℝ) := div_le_div_of_nonneg_right hr hLpos.le
    _ = 1 / (2 * (L : ℝ)) := by ring

/-- When `0 ≤ z` and `L * z < L - 1/2`, the modular reduction in `nearestPhaseIndex L z` does not
wrap around: `((nearestPhaseIndex L z).val : ℝ) = (round (L * z) : ℝ)` (Appendix A, line 399). -/
theorem nearestPhaseIndex_val_eq_round {L : ℕ} [NeZero L] {z : ℝ}
    (hz0 : 0 ≤ z) (hz1 : (L : ℝ) * z < (L : ℝ) - 1 / 2) :
    ((nearestPhaseIndex L z).val : ℝ) = (round ((L : ℝ) * z) : ℝ) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hnn : 0 ≤ (round ((L : ℝ) * z) : ℤ) := by
    by_contra hlt0
    push Not at hlt0
    have hle1 : (round ((L : ℝ) * z) : ℝ) ≤ -1 := by
      exact_mod_cast Int.le_sub_one_of_lt hlt0
    have hmul_nn : 0 ≤ (L : ℝ) * z := mul_nonneg hLpos.le hz0
    linarith [(abs_le.mp (abs_sub_round ((L : ℝ) * z))).2]
  have hlt : (round ((L : ℝ) * z) : ℤ) < (L : ℤ) := by
    have hdiff := abs_sub_round ((L : ℝ) * z)
    have hupper : (round ((L : ℝ) * z) : ℝ) < (L : ℝ) := by
      linarith [(abs_le.mp hdiff).1]
    exact_mod_cast hupper
  set r : ℕ := (round ((L : ℝ) * z)).toNat
  have hr_eq : (r : ℤ) = round ((L : ℝ) * z) := Int.toNat_of_nonneg hnn
  have hr_lt : r < L := by omega
  have hval : (nearestPhaseIndex L z).val = r := by
    rw [nearestPhaseIndex_eq, ← hr_eq, Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hr_lt]
  rw [hval]
  exact_mod_cast hr_eq

/-- Idealized QPE state `|ψ₂^{id}⟩ = ∑_i c_i |d_i⟩ |v_i⟩` (Section 3.2.2 Eq. 4). -/
noncomputable def idealizedQPEState {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (x₀ : EuclideanSpace ℂ ι) (l : ℕ) : EuclideanSpace ℂ (ZMod (2 ^ l) × ι) :=
  have : NeZero (2 ^ l) := ⟨by positivity⟩
  ∑ i : ι, normalizedCoeff hA x₀ i •
    Cslib.Quantum.prodState
      (Cslib.Quantum.ket (nearestPhaseIndex (2 ^ l) (posDefPhase hA i)))
      (hA.eigenvectorBasis i)

/-- **Appendix A (line 396):** explicit action of `G₀ ⊗ I` on the idealized QPE state
`|ψ₂^{id}⟩`. -/
theorem dampingOp_idealizedQPEState {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (x₀ : EuclideanSpace ℂ ι) (t : ℝ) (l : ℕ) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (dampingOp (spectralOpNorm A) t l ⊗ₖ (1 : Matrix ι ι ℂ))
        (idealizedQPEState hA x₀ l) =
      ∑ i : ι,
        (((Real.exp (-spectralOpNorm A *
            ((nearestPhaseIndex (2 ^ l) (posDefPhase hA i)).val : ℝ) * t / ((2 ^ l : ℕ) : ℝ)) :
          ℝ) : ℂ) * normalizedCoeff hA x₀ i) •
          Cslib.Quantum.prodState
            (Cslib.Quantum.ket (nearestPhaseIndex (2 ^ l) (posDefPhase hA i)))
            (hA.eigenvectorBasis i) := by
  have : NeZero (2 ^ l) := ⟨by positivity⟩
  rw [idealizedQPEState, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, dampingOp_eq_diagonal, diagonal_kronecker_one_prodState]
  set di := nearestPhaseIndex (2 ^ l) (posDefPhase hA i)
  have hket : (WithLp.toLp 2 fun j : ZMod (2 ^ l) ↦
      (Real.exp (-spectralOpNorm A * (j.val : ℝ) * t / ((2 ^ l : ℕ) : ℝ)) : ℂ) *
        (Cslib.Quantum.ket di).ofLp j) =
      ((Real.exp (-spectralOpNorm A * (di.val : ℝ) * t / ((2 ^ l : ℕ) : ℝ)) : ℝ) : ℂ) •
        Cslib.Quantum.ket di := by
    apply PiLp.ext
    intro j
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Cslib.Quantum.ket_apply]
    by_cases hjd : j = di
    · subst hjd; simp
    · simp [hjd]
  rw [hket, Cslib.Quantum.prodState_smul_left, smul_smul, mul_comm]

/-- **Appendix A convergence (lines 401–407):** for positive-definite `A`, the discrepancy between
`(G₀ ⊗ I) |ψ₂^{id}⟩` and the exact-exponent state `∑_i c_i exp(-(‖A‖₂ - a_i) t) |d_i⟩ |v_i⟩`
tends to `0` as `l → ∞`. -/
theorem tendsto_idealized_damping_error_zero {A : Matrix ι ι ℂ} (hA : A.PosDef)
    (x₀ : EuclideanSpace ℂ ι) (t : ℝ) :
    Tendsto (fun l : ℕ ↦
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (dampingOp (spectralOpNorm A) t l ⊗ₖ (1 : Matrix ι ι ℂ))
          (idealizedQPEState hA.1 x₀ l) -
        ∑ i : ι,
          (((Real.exp (-(spectralOpNorm A - hA.1.eigenvalues i) * t) : ℝ) : ℂ) *
            normalizedCoeff hA.1 x₀ i) •
            Cslib.Quantum.prodState
              (Cslib.Quantum.ket (nearestPhaseIndex (2 ^ l) (posDefPhase hA.1 i)))
              (hA.1.eigenvectorBasis i)‖) atTop (𝓝 0) := by
  by_cases hne : Nonempty ι
  · have hAne : A ≠ 0 := by
      intro h0
      obtain ⟨i₀⟩ := hne
      have hpos := hA.eigenvalues_pos i₀
      have hzero : hA.1.eigenvalues = 0 := hA.1.eigenvalues_eq_zero_iff.mpr h0
      rw [hzero] at hpos
      exact lt_irrefl 0 hpos
    have hAnorm_pos : 0 < spectralOpNorm A := spectralOpNorm_pos_of_ne_zero hAne
    -- Bound the norm by a finite sum of mode amplitude errors that each converge to 0.
    let modeErr : ι → ℕ → ℝ := fun i l ↦
      |Real.exp (-spectralOpNorm A *
          ((nearestPhaseIndex (2 ^ l) (posDefPhase hA.1 i)).val : ℝ) * t / ((2 ^ l : ℕ) : ℝ)) -
        Real.exp (-(spectralOpNorm A - hA.1.eigenvalues i) * t)| * ‖normalizedCoeff hA.1 x₀ i‖
    have hbound : ∀ l : ℕ,
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (dampingOp (spectralOpNorm A) t l ⊗ₖ (1 : Matrix ι ι ℂ))
            (idealizedQPEState hA.1 x₀ l) -
          ∑ i : ι,
            (((Real.exp (-(spectralOpNorm A - hA.1.eigenvalues i) * t) : ℝ) : ℂ) *
              normalizedCoeff hA.1 x₀ i) •
              Cslib.Quantum.prodState
                (Cslib.Quantum.ket (nearestPhaseIndex (2 ^ l) (posDefPhase hA.1 i)))
                (hA.1.eigenvectorBasis i)‖ ≤
          ∑ i : ι, modeErr i l := by
      intro l
      have : NeZero (2 ^ l) := ⟨by positivity⟩
      rw [dampingOp_idealizedQPEState, ← Finset.sum_sub_distrib]
      calc ‖∑ i : ι, _‖
          ≤ ∑ i : ι, ‖(((Real.exp (-spectralOpNorm A *
                ((nearestPhaseIndex (2 ^ l) (posDefPhase hA.1 i)).val : ℝ) * t /
                  ((2 ^ l : ℕ) : ℝ)) : ℝ) : ℂ) * normalizedCoeff hA.1 x₀ i) •
              Cslib.Quantum.prodState
                (Cslib.Quantum.ket (nearestPhaseIndex (2 ^ l) (posDefPhase hA.1 i)))
                (hA.1.eigenvectorBasis i) -
              (((Real.exp (-(spectralOpNorm A - hA.1.eigenvalues i) * t) : ℝ) : ℂ) *
                normalizedCoeff hA.1 x₀ i) •
              Cslib.Quantum.prodState
                (Cslib.Quantum.ket (nearestPhaseIndex (2 ^ l) (posDefPhase hA.1 i)))
                (hA.1.eigenvectorBasis i)‖ := norm_sum_le _ _
        _ = ∑ i : ι, modeErr i l := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← sub_smul, ← sub_mul, norm_smul, Cslib.Quantum.norm_prodState,
              Cslib.Quantum.norm_ket, hA.1.eigenvectorBasis.orthonormal.1 i, mul_one, mul_one,
              norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hmode_tendsto : ∀ i : ι, Tendsto (modeErr i) atTop (𝓝 0) := by
      intro i
      have hai_pos : 0 < hA.1.eigenvalues i := hA.eigenvalues_pos i
      have hφ_nn : 0 ≤ posDefPhase hA.1 i := by
        rw [posDefPhase_eq]
        have := (div_le_one hAnorm_pos).mpr (eigenvalue_le_spectralOpNorm hA.1 i)
        linarith
      have hφ_lt1 : posDefPhase hA.1 i < 1 := by
        rw [posDefPhase_eq]
        have : 0 < hA.1.eigenvalues i / spectralOpNorm A := div_pos hai_pos hAnorm_pos
        linarith
      -- Ratio `((nearestPhaseIndex (2^l) φ_i).val : ℝ) / 2^l → φ_i` as `l → ∞`.
      have hratio : Tendsto (fun l : ℕ ↦
          ((nearestPhaseIndex (2 ^ l) (posDefPhase hA.1 i)).val : ℝ) / ((2 ^ l : ℕ) : ℝ))
          atTop (𝓝 (posDefPhase hA.1 i)) := by
        have hinv : Tendsto (fun l : ℕ ↦ (1 : ℝ) / (2 * ((2 ^ l : ℕ) : ℝ))) atTop (𝓝 0) := by
          have hpow : Tendsto (fun l : ℕ ↦ ((2 ^ l : ℕ) : ℝ)) atTop atTop := by
            simpa using tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
          have h2pow : Tendsto (fun l : ℕ ↦ 2 * ((2 ^ l : ℕ) : ℝ)) atTop atTop :=
            Tendsto.const_mul_atTop (by norm_num) hpow
          exact tendsto_const_nhds.div_atTop h2pow
        rw [Metric.tendsto_atTop] at hinv ⊢
        intro ε hε
        obtain ⟨N₁, hN₁⟩ := hinv ε hε
        have hgap : 0 < 1 - posDefPhase hA.1 i := by linarith
        obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / (2 * (1 - posDefPhase hA.1 i)))
        refine ⟨max N₁ N₂, fun l hl ↦ ?_⟩
        have : NeZero (2 ^ l) := ⟨by positivity⟩
        have hL_ge : (N₂ : ℝ) ≤ ((2 ^ l : ℕ) : ℝ) := by
          have hle : N₂ ≤ l := le_trans (le_max_right _ _) hl
          have hpow : l ≤ 2 ^ l := le_of_lt (Nat.lt_two_pow_self)
          exact_mod_cast le_trans hle hpow
        have hL_gt : 1 / (2 * (1 - posDefPhase hA.1 i)) < ((2 ^ l : ℕ) : ℝ) :=
          lt_of_lt_of_le hN₂ hL_ge
        have hnowrap : ((2 ^ l : ℕ) : ℝ) * posDefPhase hA.1 i < ((2 ^ l : ℕ) : ℝ) - 1 / 2 := by
          have hmul : 1 / 2 < ((2 ^ l : ℕ) : ℝ) * (1 - posDefPhase hA.1 i) := by
            have := (div_lt_iff₀ (by linarith : 0 < 2 * (1 - posDefPhase hA.1 i))).mp hL_gt
            linarith
          linarith
        rw [Real.dist_eq, nearestPhaseIndex_val_eq_round hφ_nn hnowrap]
        have hbd := round_div_sub_le (L := 2 ^ l) Nat.one_le_two_pow (posDefPhase hA.1 i)
        have hε' := hN₁ l (le_trans (le_max_left _ _) hl)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hε'
        exact lt_of_le_of_lt hbd hε'
      have hexp_lim : Tendsto (fun l : ℕ ↦
          Real.exp (-spectralOpNorm A *
            ((nearestPhaseIndex (2 ^ l) (posDefPhase hA.1 i)).val : ℝ) * t / ((2 ^ l : ℕ) : ℝ)))
          atTop (𝓝 (Real.exp (-(spectralOpNorm A - hA.1.eigenvalues i) * t))) := by
        have hmul := (hratio.const_mul (-spectralOpNorm A * t))
        have htarget : -spectralOpNorm A * t * posDefPhase hA.1 i =
            -(spectralOpNorm A - hA.1.eigenvalues i) * t := by
          rw [posDefPhase_eq]
          field_simp [hAnorm_pos.ne']
        rw [htarget] at hmul
        refine (Real.continuous_exp.continuousAt.tendsto.comp hmul).congr fun l ↦ ?_
        simp only [Function.comp_apply]
        congr 1
        ring
      have hdiff : Tendsto (fun l : ℕ ↦
          |Real.exp (-spectralOpNorm A *
              ((nearestPhaseIndex (2 ^ l) (posDefPhase hA.1 i)).val : ℝ) * t / ((2 ^ l : ℕ) : ℝ)) -
            Real.exp (-(spectralOpNorm A - hA.1.eigenvalues i) * t)|) atTop (𝓝 0) := by
        have h :=
          (hexp_lim.sub_const (Real.exp (-(spectralOpNorm A - hA.1.eigenvalues i) * t))).abs
        simpa using h
      simpa [modeErr] using hdiff.mul_const ‖normalizedCoeff hA.1 x₀ i‖
    have hsum_tendsto : ∀ s : Finset ι, Tendsto (fun l : ℕ ↦ ∑ i ∈ s, modeErr i l) atTop (𝓝 0) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have hadd := (hmode_tendsto a).add ih
        simp only [add_zero] at hadd
        refine hadd.congr fun l ↦ (Finset.sum_insert ha).symm
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound (hsum_tendsto Finset.univ)
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    have hzero : ∀ l : ℕ,
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (dampingOp (spectralOpNorm A) t l ⊗ₖ (1 : Matrix ι ι ℂ))
            (idealizedQPEState hA.1 x₀ l) -
          ∑ i : ι,
            (((Real.exp (-(spectralOpNorm A - hA.1.eigenvalues i) * t) : ℝ) : ℂ) *
              normalizedCoeff hA.1 x₀ i) •
              Cslib.Quantum.prodState
                (Cslib.Quantum.ket (nearestPhaseIndex (2 ^ l) (posDefPhase hA.1 i)))
                (hA.1.eigenvectorBasis i)‖ = 0 := by
      intro l
      simp [idealizedQPEState]
    simp_rw [hzero]
    exact tendsto_const_nhds

end ExactPhaseAndAppendixA

end Papers.arxiv_2111_05646

end
