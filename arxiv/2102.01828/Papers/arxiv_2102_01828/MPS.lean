module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Zhao, Xiao-Shan Gao, "Analyzing the
   barren plateau phenomenon in training quantum neural networks with the ZX-calculus",
   arXiv:2102.01828, https://arxiv.org/abs/2102.01828, DOI:
   https://doi.org/10.22331/q-2021-06-04-466. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_01828.TreeTensorNetworkDefs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.4: MPS-Inspired Ansatz (`eq-gao44`, `main.tex:689-716`)

Formalizes Section 4.4 (`sub:mps_inspired_ansatz`, `eq-gao44`, `main.tex:689-716`) proving exact
exponential variance decay (`≤ 3 / 2^n`, and `= 1 / 2^n` on an explicit Pauli state witness) for
the `n`-qubit MPS-inspired ansatz with `H = I^{⊗(n-1)} ⊗ X`.

## Main definitions

* `mpsTailPQC`, `mpsPQC`: concrete `n`-qubit (`n ≥ 2`), `(2n - 1)`-parameter MPS-inspired ansatz.
* `mpsPattern`: Pauli string `I^{⊗ r} ⊗ P_{lead} ⊗ Y^{⊗ (n - 2 - r)} ⊗ P_{last}` governing the
  exact backward contraction of `H = I^{⊗(n-1)} ⊗ X`.

## Main results

* `mpsPQC_isAssumptionOne`, `mpsPQC_distinctParams`: Assumption 1 satisfaction for `mpsPQC`.
* `pauliExpect_sq_le_one`: `|pauliExpect ρ p| ≤ 1` for every density matrix `ρ` and Pauli `p`.
* `mps_variance_exact`: exact closed-form 4-term gradient variance formula (`main.tex:712-715`).
* `mps_variance_exponential_decay`: universal `0 ≤ Var ≤ 3 / 2^n` barren-plateau bound for all
  density matrices `ρ` and all `n ≥ 2`.
* `mps_variance_nonzero_witness`: explicit density matrix achieving `Var = 1 / 2^n > 0`.
-/

public section

namespace Papers.arxiv_2102_01828

open Complex Matrix Finset Cslib.Quantum
open scoped ComplexOrder

/-! ### Part 1: Section 4.4 — MPS-Inspired Ansatz (`eq-gao44`, `main.tex:689-716`) -/

/-- Recursive stair-step tail of the `n`-qubit MPS-inspired ansatz (`eq-gao44`, `main.tex:698`):
applies `CZ(k, k+1), R_X(2k+1)_{k+1}, R_Z(2k+2)_{k+1}` for `k = 0, …, r - 1`. -/
@[expose] noncomputable def mpsTailPQC (n : ℕ) (hn : 2 ≤ n) :
    (r : ℕ) → r ≤ n - 1 → PQC n (2 * n - 1)
  | 0, _ => []
  | r + 1, hr =>
      let a : Fin n := ⟨r, by omega⟩
      let b : Fin n := ⟨r + 1, by omega⟩
      have hab : a ≠ b := fun h => by have := congrArg Fin.val h; dsimp [a, b] at this; omega
      mpsTailPQC n hn r (by omega) ++
        czGadget a b hab ++
        RotAxis.X.gadget b ⟨2 * r + 1, by omega⟩ ++
        RotAxis.Z.gadget b ⟨2 * r + 2, by omega⟩

/-- Concrete `n`-qubit (`n ≥ 2`), `(2n - 1)`-parameter MPS-inspired ansatz (`eq-gao44`,
`main.tex:698`): initial `R_X(θ₀)` on qubit `0` followed by the `n - 1` stair-step blocks
`CZ(k, k+1), R_X(θ_{2k+1})_{k+1}, R_Z(θ_{2k+2})_{k+1}`. -/
@[expose] noncomputable def mpsPQC (n : ℕ) (hn : 2 ≤ n) : PQC n (2 * n - 1) :=
  RotAxis.X.gadget ⟨0, by omega⟩ ⟨0, by omega⟩ ++ mpsTailPQC n hn (n - 1) le_rfl

private theorem mpsTailPQC_isAssumptionOne (n : ℕ) (hn : 2 ≤ n) :
    ∀ (r : ℕ) (hr : r ≤ n - 1), (mpsTailPQC n hn r hr).IsAssumptionOne
  | 0, _ => by rw [mpsTailPQC, PQC.isAssumptionOne_iff]; simp
  | r + 1, hr => by
    have hcz : ∀ (a b : Fin n) (hab : a ≠ b),
        (czGadget (m := 2 * n - 1) a b hab).IsAssumptionOne := fun a b hab =>
      czGadget_isAssumptionOne a b hab
    have hrx : ∀ (q : Fin n) (k : Fin (2 * n - 1)), (RotAxis.X.gadget q k).IsAssumptionOne :=
      fun q k => by
        rw [RotAxis.gadget_X, PQC.isAssumptionOne_iff]; intro g hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        subst hg; exact ParameterizedGate.isAssumptionOne_rotX _ _
    have hrz : ∀ (q : Fin n) (k : Fin (2 * n - 1)), (RotAxis.Z.gadget q k).IsAssumptionOne :=
      fun q k => by
        rw [RotAxis.gadget_Z, PQC.isAssumptionOne_iff]; intro g hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        subst hg; exact ParameterizedGate.isAssumptionOne_rotZ _ _
    simp only [mpsTailPQC, PQC.isAssumptionOne_append]
    exact ⟨⟨⟨mpsTailPQC_isAssumptionOne n hn r (by omega), hcz _ _ _⟩, hrx _ _⟩, hrz _ _⟩

/-- `mpsPQC n hn` satisfies Assumption 1(1) (`main.tex:192, 698`). -/
theorem mpsPQC_isAssumptionOne (n : ℕ) (hn : 2 ≤ n) : (mpsPQC n hn).IsAssumptionOne := by
  have hrx : (RotAxis.X.gadget (⟨0, by omega⟩ : Fin n)
      (⟨0, by omega⟩ : Fin (2 * n - 1))).IsAssumptionOne := by
    rw [RotAxis.gadget_X, PQC.isAssumptionOne_iff]; intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    subst hg; exact ParameterizedGate.isAssumptionOne_rotX _ _
  rw [mpsPQC, PQC.isAssumptionOne_append]
  exact ⟨hrx, mpsTailPQC_isAssumptionOne n hn (n - 1) le_rfl⟩

private theorem mpsTailPQC_paramCount (n : ℕ) (hn : 2 ≤ n) :
    ∀ (r : ℕ) (hr : r ≤ n - 1) (j : Fin (2 * n - 1)),
      (mpsTailPQC n hn r hr).paramCount j = if 1 ≤ j.1 ∧ j.1 ≤ 2 * r then 1 else 0
  | 0, _, j => by simp [mpsTailPQC]; omega
  | r + 1, hr, j => by
    simp only [mpsTailPQC, PQC.paramCount_append, mpsTailPQC_paramCount n hn r (by omega) j,
      czGadget_paramCount, RotAxis.gadget_paramCount, add_zero]
    have hiff1 : ∀ hc, (j = (⟨2 * r + 1, hc⟩ : Fin (2 * n - 1))) ↔ j.1 = 2 * r + 1 :=
      fun _ => ⟨fun h => by rw [h], fun h => Fin.ext h⟩
    have hiff2 : ∀ hc, (j = (⟨2 * r + 2, hc⟩ : Fin (2 * n - 1))) ↔ j.1 = 2 * r + 2 :=
      fun _ => ⟨fun h => by rw [h], fun h => Fin.ext h⟩
    simp only [hiff1, hiff2]
    split_ifs <;> omega

/-- Every parameter in `mpsPQC n hn` occurs exactly once (`DistinctParams`). -/
theorem mpsPQC_distinctParams (n : ℕ) (hn : 2 ≤ n) : (mpsPQC n hn).DistinctParams := by
  rw [PQC.distinctParams_iff]; intro j
  simp only [mpsPQC, PQC.paramCount_append, RotAxis.gadget_paramCount,
    mpsTailPQC_paramCount n hn (n - 1) le_rfl j]
  have hiff0 : ∀ hc, (j = (⟨0, hc⟩ : Fin (2 * n - 1))) ↔ j.1 = 0 :=
    fun _ => ⟨fun h => by rw [h], fun h => Fin.ext h⟩
  simp only [hiff0]
  split_ifs <;> omega

/-- Canonical Pauli string arising in the backward MPS contraction of `H = I^{⊗(n-1)} ⊗ X`:
`I` on qubits `< r`, `cLead` on qubit `r`, `Y` on qubits `r < i < n - 1`, and `cLast` on
qubit `n - 1` (`r ≤ n - 2`). -/
@[expose] def mpsPattern (n r : ℕ) (cLast cLead : Fin 4) : Fin n → Fin 4 :=
  fun i =>
    if i.1 < r then 0
    else if i.1 = r then cLead
    else if i.1 = n - 1 then cLast
    else 2

/-- Diagonal Pauli pullback of one MPS stair-step block `CZ(a, b), R_X(b), R_Z(b)`. -/
noncomputable def mpsBlockOp {n : ℕ} (a b : Fin n) (w : (Fin n → Fin 4) → ℝ) :
    (Fin n → Fin 4) → ℝ :=
  diagCzPullback a b (diagAvgRot .X b (diagAvgRot .Z b w))

/-- Diagonal Pauli pullback of `mpsTailPQC n hn r hr`. -/
noncomputable def mpsTailOp (n : ℕ) (hn : 2 ≤ n) :
    (r : ℕ) → r ≤ n - 1 → ((Fin n → Fin 4) → ℝ) → ((Fin n → Fin 4) → ℝ)
  | 0, _, w => w
  | r + 1, hr, w =>
      mpsTailOp n hn r (by omega) (mpsBlockOp ⟨r, by omega⟩ ⟨r + 1, by omega⟩ w)

private theorem peel_mpsTail_derivSq (n : ℕ) (hn : 2 ≤ n) :
    ∀ (r : ℕ) (hr : r ≤ n - 1) (w : (Fin n → Fin 4) → ℝ)
      (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
      uniformExpect (2 * n - 1)
          (circuit2CopyDerivSq (RotAxis.X.gadget ⟨0, by omega⟩ ⟨0, by omega⟩ ++
              mpsTailPQC n hn r hr) ⟨0, by omega⟩ (pauliDiag w) ρ) =
        uniformExpect (2 * n - 1)
          (circuit2CopyDerivSq (RotAxis.X.gadget ⟨0, by omega⟩ ⟨0, by omega⟩)
            ⟨0, by omega⟩ (pauliDiag (mpsTailOp n hn r hr w)) ρ)
  | 0, _, w, ρ => by simp [mpsTailPQC, mpsTailOp]
  | r + 1, hr, w, ρ => by
    let p0 : Fin (2 * n - 1) := ⟨0, by omega⟩
    let p1 : Fin (2 * n - 1) := ⟨2 * r + 1, by omega⟩
    let p2 : Fin (2 * n - 1) := ⟨2 * r + 2, by omega⟩
    let a : Fin n := ⟨r, by omega⟩
    let b : Fin n := ⟨r + 1, by omega⟩
    have hab : a ≠ b := fun h => by have := congrArg Fin.val h; dsimp [a, b] at this; omega
    let C0 := RotAxis.X.gadget ⟨0, by omega⟩ p0 ++ mpsTailPQC n hn r (by omega)
    let C1 := C0 ++ czGadget a b hab
    let C2 := C1 ++ RotAxis.X.gadget b p1
    have happ : RotAxis.X.gadget ⟨0, by omega⟩ p0 ++ mpsTailPQC n hn (r + 1) hr =
        C2 ++ RotAxis.Z.gadget b p2 := by
      simp only [mpsTailPQC, C2, C1, C0, a, b, p1, p2, List.append_assoc]
    have hdist_r : (C2 ++ RotAxis.Z.gadget b p2).DistinctParams := by
      rw [PQC.distinctParams_iff]; intro j
      rw [← happ, PQC.paramCount_append, RotAxis.gadget_paramCount,
        mpsTailPQC_paramCount n hn (r + 1) hr j]
      have hiff0 : ∀ hc, (j = (⟨0, hc⟩ : Fin (2 * n - 1))) ↔ j.1 = 0 :=
        fun _ => ⟨fun h => by rw [h], fun h => Fin.ext h⟩
      dsimp only [p0]
      simp only [hiff0]
      split_ifs <;> omega
    have hdl : ∀ {A B : PQC n (2 * n - 1)}, (A ++ B).DistinctParams → A.DistinctParams := by
      intro A B hAB; rw [PQC.distinctParams_iff]; intro j
      have := PQC.distinctParams_apply hAB j; rw [PQC.paramCount_append] at this; omega
    have hdist2 : C2.DistinctParams := hdl hdist_r
    have hp1_ne : p1 ≠ p0 := fun h => by have := congrArg Fin.val h; dsimp [p1, p0] at this; omega
    have hp2_ne : p2 ≠ p0 := fun h => by have := congrArg Fin.val h; dsimp [p2, p0] at this; omega
    have hp12_ne : p1 ≠ p2 := fun h => by have := congrArg Fin.val h; dsimp [p1, p2] at this; omega
    have hC1_p1 : C1.paramCount p1 = 0 := by
      simp only [C1, C0, PQC.paramCount_append, RotAxis.gadget_paramCount_ne .X _ hp1_ne,
        mpsTailPQC_paramCount n hn r (by omega) p1, czGadget_paramCount, add_zero]
      have hnot : ¬(1 ≤ p1.1 ∧ p1.1 ≤ 2 * r) := by dsimp [p1]; omega
      simp [hnot]
    have hC2_p2 : C2.paramCount p2 = 0 := by
      simp only [C2, C1, C0, PQC.paramCount_append, RotAxis.gadget_paramCount_ne .X _ hp2_ne,
        RotAxis.gadget_paramCount_ne .X _ hp12_ne.symm,
        mpsTailPQC_paramCount n hn r (by omega) p2, czGadget_paramCount, add_zero]
      have hnot : ¬(1 ≤ p2.1 ∧ p2.1 ≤ 2 * r) := by dsimp [p2]; omega
      simp [hnot]
    rw [happ,
      uniformExpect_circuit2CopyDerivSq_append_rot_ne C2 .Z b hp2_ne hC2_p2 hdist_r,
      avgRotPullback_pauliDiag,
      uniformExpect_circuit2CopyDerivSq_append_rot_ne C1 .X b hp1_ne hC1_p1 hdist2,
      avgRotPullback_pauliDiag,
      uniformExpect_congr fun θ => circuit2CopyDerivSq_append_czGadget C0 p0 a b hab _ _ θ,
      czPullback_pauliDiag a b hab]
    exact peel_mpsTail_derivSq n hn r (by omega) (mpsBlockOp a b w) ρ

/-- Backward step-down sequence starting from `w` after `k` MPS blocks (from qubit `n - 1` down to
qubit `n - 1 - k`). -/
private noncomputable def mpsStepDown (n : ℕ) (hn : 2 ≤ n) (w : (Fin n → Fin 4) → ℝ) :
    (k : ℕ) → k ≤ n - 1 → (Fin n → Fin 4) → ℝ
  | 0, _ => w
  | k + 1, hk =>
      mpsBlockOp ⟨n - 2 - k, by omega⟩ ⟨n - 1 - k, by omega⟩ (mpsStepDown n hn w k (by omega))

private theorem mpsStepDown_congr (n : ℕ) (hn : 2 ≤ n) (w : (Fin n → Fin 4) → ℝ)
    {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ n - 1) (hk₂ : k₂ ≤ n - 1) (h : k₁ = k₂) :
    mpsStepDown n hn w k₁ hk₁ = mpsStepDown n hn w k₂ hk₂ := by
  subst h; rfl

private theorem mpsTailOp_mpsStepDown (n : ℕ) (hn : 2 ≤ n) (w : (Fin n → Fin 4) → ℝ) :
    ∀ (r : ℕ) (hr : r ≤ n - 1),
      mpsTailOp n hn r hr (mpsStepDown n hn w (n - 1 - r) (by omega)) =
        mpsStepDown n hn w (n - 1) le_rfl
  | 0, _ => by simp [mpsTailOp]
  | r + 1, hr => by
    rw [mpsTailOp]
    have hidx : n - 1 - r = (n - 1 - (r + 1)) + 1 := by omega
    have hstep : mpsBlockOp ⟨r, by omega⟩ ⟨r + 1, by omega⟩
          (mpsStepDown n hn w (n - 1 - (r + 1)) (by omega)) =
        mpsStepDown n hn w (n - 1 - r) (by omega) := by
      rw [mpsStepDown_congr n hn w (by omega) (by omega) hidx, mpsStepDown]
      have ha : (⟨r, by omega⟩ : Fin n) = ⟨n - 2 - (n - 1 - (r + 1)), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hb : (⟨r + 1, by omega⟩ : Fin n) = ⟨n - 1 - (n - 1 - (r + 1)), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [ha, hb]
    rw [hstep]
    exact mpsTailOp_mpsStepDown n hn w r (by omega)

/-- Exact closed-form evaluation of `mpsStepDown` on all non-zero-prefix Pauli strings:
for `0 ≤ k ≤ n - 2` (so `r = n - 2 - k` descends from `n - 2` down to `0`), whenever `p` is NOT
all-`I` on qubits `{0, …, r}`, `mpsStepDown` equals `(1 / 2^(k+1)) δ_{mpsPattern n r 1 3} +
(1 / 2^(k+2)) δ_{mpsPattern n r 2 3}`. -/
private theorem mpsStepDown_eval (n : ℕ) (hn : 2 ≤ n) :
    let wInit : (Fin n → Fin 4) → ℝ :=
      fun p => if p = Function.update (0 : Fin n → Fin 4) ⟨n - 1, by omega⟩ 1 then 1 else 0
    ∀ (k : ℕ) (hk : k ≤ n - 2) (p : Fin n → Fin 4),
      (∃ i : Fin n, i.1 ≤ n - 2 - k ∧ p i ≠ 0) →
      mpsStepDown n hn wInit (k + 1) (by omega) p =
        (if p = mpsPattern n (n - 2 - k) 1 3 then (1 / (2 : ℝ) ^ (k + 1)) else 0) +
        (if p = mpsPattern n (n - 2 - k) 2 3 then (1 / (2 : ℝ) ^ (k + 2)) else 0) := by
  intro wInit k
  induction k with
  | zero =>
    intro hk p ⟨i₀, hi₀_le, hi₀_ne⟩
    let a : Fin n := ⟨n - 2, by omega⟩
    let b : Fin n := ⟨n - 1, by omega⟩
    have hab : a ≠ b := fun h => by have := congrArg Fin.val h; dsimp [a, b] at this; omega
    have hstep0 : mpsStepDown n hn wInit 1 (by omega) p = mpsBlockOp a b wInit p := rfl
    rw [hstep0, mpsBlockOp, diagCzPullback_apply]
    let q := Function.update (Function.update p a (czPerm (p a, p b)).1) b (czPerm (p a, p b)).2
    have hq_other : ∀ i : Fin n, i ≠ a → i ≠ b → q i = p i := fun i hia hib => by
      simp [q, hia, hib]
    have hq_a : q a = (czPerm (p a, p b)).1 := by simp [q, hab]
    have hq_b : q b = (czPerm (p a, p b)).2 := by simp [q]
    have hrot_eval : ∀ r : Fin n → Fin 4,
        diagAvgRot .X b (diagAvgRot .Z b wInit) r =
          if ∀ i : Fin n, i ≠ b → r i = 0 then
            match r b with
            | 0 => 0
            | 1 => 1 / 2
            | 2 => 1 / 4
            | 3 => 1 / 4
          else 0 := by
      intro r
      have hwInit_eq : ∀ s : Fin n → Fin 4,
          wInit s = if (∀ i : Fin n, i ≠ b → s i = 0) ∧ s b = 1 then 1 else 0 := by
        intro s
        change (if s = Function.update (0 : Fin n → Fin 4) b 1 then 1 else 0) = _
        have hiff : s = Function.update (0 : Fin n → Fin 4) b 1 ↔
            (∀ i : Fin n, i ≠ b → s i = 0) ∧ s b = 1 := by
          constructor
          · rintro rfl; exact ⟨fun i hi => by simp [hi], by simp⟩
          · rintro ⟨hall, hb1⟩; funext i
            by_cases hi : i = b
            · subst hi; simp [hb1]
            · simp [hi, hall i hi]
        simp only [hiff]
      simp only [diagAvgRot_apply, hwInit_eq, Function.update_self, Function.update_idem]
      by_cases hall : ∀ i : Fin n, i ≠ b → r i = 0
      · have hall' : ∀ c : Fin 4, ∀ i : Fin n, i ≠ b → Function.update r b c i = 0 :=
          fun c i hi => by rw [Function.update_of_ne hi]; exact hall i hi
        simp only [iff_true_intro hall, iff_true_intro (hall' _), true_and, ↓reduceIte]
        generalize r b = c
        fin_cases c <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, RotAxis.idx_X, RotAxis.idx_Z,
            RotAxis.partner_X_two, RotAxis.partner_X_three, RotAxis.partner_Z_one,
            RotAxis.partner_Z_two, Fin.reduceEq, or_self, or_true, or_false, ↓reduceIte] <;>
          norm_num
      · have hall' : ∀ c : Fin 4, ¬∀ i : Fin n, i ≠ b → Function.update r b c i = 0 :=
          fun c h => hall fun i hi => by have := h i hi; rwa [Function.update_of_ne hi] at this
        simp only [iff_false_intro hall, iff_false_intro (hall' _), false_and, ↓reduceIte]
        split_ifs <;> ring
    change diagAvgRot .X b (diagAvgRot .Z b wInit) q = _
    rw [hrot_eval q]
    have hpat_iff : ∀ c : Fin 4, p = mpsPattern n (n - 2 - 0) c 3 ↔
        (∀ i : Fin n, i ≠ a → i ≠ b → p i = 0) ∧ p a = 3 ∧ p b = c := by
      intro c; rw [Nat.sub_zero]; constructor
      · rintro rfl; refine ⟨fun i hia hib => ?_, ?_, ?_⟩
        · have hlt : i.1 < n - 2 := by
            have h1 : i.1 ≠ n - 2 := fun h => hia (Fin.ext h)
            have h2 : i.1 ≠ n - 1 := fun h => hib (Fin.ext h)
            omega
          simp [mpsPattern, hlt]
        · simp [mpsPattern, a]
        · have h1 : ¬(b.1 < n - 2) := by dsimp [b]; omega
          have h2 : ¬(b.1 = n - 2) := by dsimp [b]; omega
          simp [mpsPattern, h1, h2, b]
      · rintro ⟨hall, hpa, hpb⟩; funext i
        by_cases hia : i = a
        · subst hia; simp [mpsPattern, a, hpa]
        · by_cases hib : i = b
          · subst hib
            have h1 : ¬(b.1 < n - 2) := by dsimp [b]; omega
            have h2 : ¬(b.1 = n - 2) := by dsimp [b]; omega
            simp [mpsPattern, h1, h2, b, hpb]
          · have hlt : i.1 < n - 2 := by
              have h1 : i.1 ≠ n - 2 := fun h => hia (Fin.ext h)
              have h2 : i.1 ≠ n - 1 := fun h => hib (Fin.ext h)
              omega
            simp [mpsPattern, hlt, hall i hia hib]
    simp only [hpat_iff 1, hpat_iff 2]
    by_cases hother : ∀ i : Fin n, i ≠ a → i ≠ b → p i = 0
    · have hpa_ne : p a ≠ 0 := by
        by_cases hi0 : i₀ = a
        · rwa [← hi0]
        · have hi0b : i₀ ≠ b := fun h => by have := congrArg Fin.val h; dsimp [b] at this; omega
          exact absurd (hother i₀ hi0 hi0b) hi₀_ne
      have hq_iff : (∀ i : Fin n, i ≠ b → q i = 0) ↔ (czPerm (p a, p b)).1 = 0 := by
        constructor
        · intro h; rw [← hq_a]; exact h a hab
        · intro ha0 i hib
          by_cases hia : i = a
          · subst hia; rw [hq_a, ha0]
          · rw [hq_other i hia hib, hother i hia hib]
      simp only [hq_iff, hq_b, iff_true_intro hother, true_and]
      generalize p a = u, p b = v at hpa_ne ⊢
      fin_cases u <;> fin_cases v <;>
        (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, czPerm_zero_left, czPerm_one_left,
          czPerm_two_left, czPerm_three_left, Fin.reduceEq, or_self, or_true, or_false,
          and_self, and_false, false_and, ↓reduceIte] at hpa_ne ⊢;
          first | exact absurd rfl hpa_ne | norm_num)
    · have hnotq : ¬∀ i : Fin n, i ≠ b → q i = 0 := by
        intro hall; apply hother; intro i hia hib
        rw [← hq_other i hia hib]; exact hall i hib
      simp only [iff_false_intro hother, iff_false_intro hnotq, false_and, ↓reduceIte, add_zero]
  | succ k ih =>
    intro hk p ⟨i₀, hi₀_le, hi₀_ne⟩
    let r : ℕ := n - 2 - (k + 1)
    let a : Fin n := ⟨r, by omega⟩
    let b : Fin n := ⟨r + 1, by omega⟩
    have hab : a ≠ b := fun h => by have := congrArg Fin.val h; dsimp [a, b] at this; omega
    have hb_eq : (⟨n - 1 - (k + 1), by omega⟩ : Fin n) = b := Fin.ext (by dsimp [b, r]; omega)
    have hr_succ : n - 2 - k = r + 1 := by omega
    change mpsBlockOp a ⟨n - 1 - (k + 1), by omega⟩
        (mpsStepDown n hn wInit (k + 1) (by omega)) p = _
    rw [hb_eq, mpsBlockOp, diagCzPullback_apply]
    let q := Function.update (Function.update p a (czPerm (p a, p b)).1) b (czPerm (p a, p b)).2
    have hq_other : ∀ i : Fin n, i ≠ a → i ≠ b → q i = p i := fun i hia hib => by
      simp [q, hia, hib]
    have hq_a : q a = (czPerm (p a, p b)).1 := by simp [q, hab]
    have hq_b : q b = (czPerm (p a, p b)).2 := by simp [q]
    have hlt_other : ∀ s : Fin n → Fin 4, (∃ i : Fin n, i.1 < r ∧ s i ≠ 0) →
        ∀ c : Fin 4, s ≠ mpsPattern n (r + 1) c 3 := by
      rintro s ⟨i, hir, hsi⟩ c rfl
      have : i.1 < r + 1 := by omega
      simp [mpsPattern, this] at hsi
    by_cases hpre : ∃ i : Fin n, i.1 < r ∧ p i ≠ 0
    · -- Nonzero coordinate strictly before `r` → stays nonzero in all `b`-variants -> `0`!
      rcases hpre with ⟨i, hir, hpi⟩
      have hia : i ≠ a := fun h => by have := congrArg Fin.val h; dsimp [a] at this; omega
      have hib : i ≠ b := fun h => by have := congrArg Fin.val h; dsimp [b] at this; omega
      have hzero_b : ∀ c : Fin 4,
          mpsStepDown n hn wInit (k + 1) (by omega) (Function.update q b c) = 0 := by
        intro c
        have hnz : Function.update q b c i ≠ 0 := by
          rw [Function.update_of_ne hib, hq_other i hia hib]; exact hpi
        rw [ih (by omega) _ ⟨i, by omega, hnz⟩]
        have hne1 := hlt_other (Function.update q b c) ⟨i, hir, hnz⟩ 1
        have hne2 := hlt_other (Function.update q b c) ⟨i, hir, hnz⟩ 2
        rw [hr_succ]
        simp only [iff_false_intro hne1, iff_false_intro hne2, ↓reduceIte, add_zero]
      have hlhs : diagAvgRot .X b (diagAvgRot .Z b (mpsStepDown n hn wInit (k + 1) (by omega)))
          q = 0 := by
        have hq0 : mpsStepDown n hn wInit (k + 1) (by omega) q = 0 := by
          have := hzero_b (q b); rwa [Function.update_eq_self] at this
        simp only [diagAvgRot_apply, Function.update_self, Function.update_idem, hq0, hzero_b]
        split_ifs <;> ring
      have hne_p1 : p ≠ mpsPattern n r 1 3 := by
        rintro rfl; simp [mpsPattern, hir] at hpi
      have hne_p2 : p ≠ mpsPattern n r 2 3 := by
        rintro rfl; simp [mpsPattern, hir] at hpi
      change diagAvgRot .X b (diagAvgRot .Z b (mpsStepDown n hn wInit (k + 1) (by omega))) q =
        (if p = mpsPattern n r 1 3 then (1 / (2 : ℝ) ^ (k + 1 + 1)) else 0) +
        (if p = mpsPattern n r 2 3 then (1 / (2 : ℝ) ^ (k + 1 + 2)) else 0)
      rw [hlhs]
      simp only [iff_false_intro hne_p1, iff_false_intro hne_p2, ↓reduceIte, add_zero]
    · -- All coordinates `< r` are `0`, so `p a ≠ 0`!
      push Not at hpre
      have hpa_ne : p a ≠ 0 := by
        by_cases hia : i₀ = a
        · rwa [← hia]
        · have hlt : i₀.1 < r := by
            have : i₀.1 ≠ r := fun h => hia (Fin.ext h); omega
          exact absurd (hpre i₀ hlt) hi₀_ne
      by_cases hqa0 : q a = 0
      · -- `q a = 0`, which with `p a ≠ 0` forces `p a = 3` and `p b ∈ {1, 2}`!
        have hupd3_iff : ∀ c : Fin 4, Function.update q b 3 = mpsPattern n (r + 1) c 3 ↔
            ∀ i : Fin n, i ≠ a → i ≠ b → p i = mpsPattern n (r + 1) c 3 i := by
          intro c; constructor
          · intro heq i hia hib
            have := congrFun heq i
            rwa [Function.update_of_ne hib, hq_other i hia hib] at this
          · intro hall; funext i
            by_cases hib : i = b
            · subst hib
              simp [mpsPattern, b]
            · by_cases hia : i = a
              · subst hia
                have h1 : a.1 < r + 1 := by dsimp [a]; omega
                rw [Function.update_of_ne hab, hqa0]; simp [mpsPattern, h1]
              · rw [Function.update_of_ne hib, hq_other i hia hib]; exact hall i hia hib
        have hp_iff : ∀ c : Fin 4, p = mpsPattern n r c 3 ↔
            (∀ i : Fin n, i ≠ a → i ≠ b → p i = mpsPattern n (r + 1) c 3 i) ∧
              p a = 3 ∧ p b = 2 := by
          intro c; constructor
          · rintro rfl; refine ⟨fun i hia hib => ?_, ?_, ?_⟩
            · by_cases hlt : i.1 < r
              · have hlt1 : i.1 < r + 1 := by omega
                simp [mpsPattern, hlt, hlt1]
              · have h1 : ¬(i.1 = r) := fun h => hia (Fin.ext h)
                have h2 : ¬(i.1 < r + 1) := by omega
                have h3 : ¬(i.1 = r + 1) := fun h => hib (Fin.ext h)
                simp [mpsPattern, hlt, h1, h2, h3]
            · simp [mpsPattern, a]
            · have h1 : ¬(b.1 < r) := by dsimp [b]; omega
              have h2 : ¬(b.1 = r) := by dsimp [b]; omega
              have h3 : ¬(b.1 = n - 1) := by dsimp [b, r]; omega
              simp [mpsPattern, h1, h2, h3]
          · rintro ⟨hall, hpa, hpb⟩; funext i
            by_cases hia : i = a
            · subst hia; simp [mpsPattern, a, hpa]
            · by_cases hib : i = b
              · subst hib
                have h1 : ¬(b.1 < r) := by dsimp [b]; omega
                have h2 : ¬(b.1 = r) := by dsimp [b]; omega
                have h3 : ¬(b.1 = n - 1) := by dsimp [b, r]; omega
                simp [mpsPattern, h1, h2, h3, hpb]
              · rw [hall i hia hib]
                by_cases hlt : i.1 < r
                · have hlt1 : i.1 < r + 1 := by omega
                  simp [mpsPattern, hlt, hlt1]
                · have h1 : ¬(i.1 = r) := fun h => hia (Fin.ext h)
                  have h2 : ¬(i.1 < r + 1) := by omega
                  have h3 : ¬(i.1 = r + 1) := fun h => hib (Fin.ext h)
                  simp [mpsPattern, hlt, h1, h2, h3]
        -- Evaluate `mpsStepDown (k + 1)` at `Function.update q b c` for `c = 1, 2, 3`!
        have hev_b12 : ∀ c : Fin 4, c = 1 ∨ c = 2 →
            mpsStepDown n hn wInit (k + 1) (by omega) (Function.update q b c) = 0 := by
          intro c hc
          have hnz : Function.update q b c b ≠ 0 := by
            rw [Function.update_self]; rcases hc with rfl | rfl <;> decide
          rw [ih (by omega) _ ⟨b, by dsimp [b, r]; omega, hnz⟩, hr_succ]
          have hne : ∀ cl : Fin 4, Function.update q b c ≠ mpsPattern n (r + 1) cl 3 := by
            intro cl heq
            have hb3 := congrFun heq b
            have h1 : ¬(b.1 < r + 1) := by dsimp [b]; omega
            simp only [Function.update_self, mpsPattern, h1, ↓reduceIte, b] at hb3
            rcases hc with rfl | rfl <;> exact absurd hb3 (by decide)
          simp only [iff_false_intro (hne 1), iff_false_intro (hne 2), ↓reduceIte, add_zero]
        have hev_b3 : mpsStepDown n hn wInit (k + 1) (by omega) (Function.update q b 3) =
            (if ∀ i : Fin n, i ≠ a → i ≠ b → p i = mpsPattern n (r + 1) 1 3 i
              then (1 / (2 : ℝ) ^ (k + 1)) else 0) +
            (if ∀ i : Fin n, i ≠ a → i ≠ b → p i = mpsPattern n (r + 1) 2 3 i
              then (1 / (2 : ℝ) ^ (k + 2)) else 0) := by
          have hnz : Function.update q b 3 b ≠ 0 := by rw [Function.update_self]; decide
          rw [ih (by omega) _ ⟨b, by dsimp [b, r]; omega, hnz⟩, hr_succ]
          simp only [hupd3_iff 1, hupd3_iff 2]
        have hpa_pb : p a = 3 ∧ (p b = 1 ∨ p b = 2) := by
          have hcz0 : (czPerm (p a, p b)).1 = 0 := by rwa [hq_a] at hqa0
          have hdec : ∀ u v : Fin 4, u ≠ 0 → (czPerm (u, v)).1 = 0 → u = 3 ∧ (v = 1 ∨ v = 2) := by
            decide
          exact hdec (p a) (p b) hpa_ne hcz0
        change diagAvgRot .X b (diagAvgRot .Z b (mpsStepDown n hn wInit (k + 1) (by omega))) q =
          (if p = mpsPattern n r 1 3 then (1 / (2 : ℝ) ^ (k + 1 + 1)) else 0) +
          (if p = mpsPattern n r 2 3 then (1 / (2 : ℝ) ^ (k + 1 + 2)) else 0)
        simp only [hp_iff 1, hp_iff 2]
        rcases hpa_pb with ⟨hpa3, hpb1 | hpb2⟩
        · have hqb1 : q b = 1 := by rw [hq_b, hpa3, hpb1]; rfl
          have hq_u1 : q = Function.update q b 1 := by
            funext i; by_cases hib : i = b
            · subst hib; simp [hqb1]
            · simp [hib]
          generalize hq_gen : q = q' at hqb1 hq_u1 hev_b12 hev_b3 ⊢
          have hq_ev1 : mpsStepDown n hn wInit (k + 1) (by omega) q' = 0 := by
            rw [hq_u1]; exact hev_b12 1 (Or.inl rfl)
          simp only [diagAvgRot_apply, hqb1, RotAxis.idx_X, RotAxis.idx_Z, RotAxis.partner_Z_one,
            Fin.reduceEq, or_true, or_false, ↓reduceIte]
          rw [hq_ev1, hev_b12 2 (Or.inr rfl)]
          simp only [hpb1, Fin.reduceEq, and_false, ↓reduceIte]; norm_num
        · have hqb2 : q b = 2 := by rw [hq_b, hpa3, hpb2]; rfl
          have hq_u2 : q = Function.update q b 2 := by
            funext i; by_cases hib : i = b
            · subst hib; simp [hqb2]
            · simp [hib]
          generalize hq_gen : q = q' at hqb2 hq_u2 hev_b12 hev_b3 ⊢
          have hq_ev2 : mpsStepDown n hn wInit (k + 1) (by omega) q' = 0 := by
            rw [hq_u2]; exact hev_b12 2 (Or.inr rfl)
          simp only [diagAvgRot_apply, hqb2, RotAxis.idx_X, RotAxis.idx_Z, RotAxis.partner_X_two,
            RotAxis.partner_Z_two, Fin.reduceEq, or_self, or_true, ↓reduceIte, Function.update_self]
          rw [hq_ev2, hev_b12 1 (Or.inl rfl), hev_b3]
          simp only [hpa3, hpb2, and_self, and_true]
          split_ifs <;>
            (simp only [pow_succ, one_div, mul_inv]; ring)
      · -- `q a ≠ 0`: every `b`-variant of `q` still has coordinate `a` nonzero (`a.1 = r < r + 1`),
        -- so `mpsStepDown (k + 1)` vanishes on all of them, AND `p ≠ mpsPattern n r _ 3`!
        have hzero_b : ∀ c : Fin 4,
            mpsStepDown n hn wInit (k + 1) (by omega) (Function.update q b c) = 0 := by
          intro c
          have hnz : Function.update q b c a ≠ 0 := by rw [Function.update_of_ne hab]; exact hqa0
          rw [ih (by omega) _ ⟨a, by dsimp [a, r]; omega, hnz⟩, hr_succ]
          have hne : ∀ cl : Fin 4, Function.update q b c ≠ mpsPattern n (r + 1) cl 3 := by
            intro cl heq
            have ha0 := congrFun heq a
            have h1 : a.1 < r + 1 := by dsimp [a]; omega
            simp only [Function.update_of_ne hab, mpsPattern, h1, ↓reduceIte] at ha0
            exact hqa0 ha0
          simp only [iff_false_intro (hne 1), iff_false_intro (hne 2), ↓reduceIte, add_zero]
        have hlhs : diagAvgRot .X b (diagAvgRot .Z b (mpsStepDown n hn wInit (k + 1) (by omega)))
            q = 0 := by
          have hq0 : mpsStepDown n hn wInit (k + 1) (by omega) q = 0 := by
            have := hzero_b (q b); rwa [Function.update_eq_self] at this
          simp only [diagAvgRot_apply, Function.update_self, Function.update_idem, hq0, hzero_b]
          split_ifs <;> ring
        have hne_p : ∀ cl : Fin 4, p ≠ mpsPattern n r cl 3 := by
          intro cl heq
          have hpa3 : p a = 3 := by rw [heq]; simp [mpsPattern, a]
          have hpb2 : p b = 2 := by
            rw [heq]
            have h1 : ¬(b.1 < r) := by dsimp [b]; omega
            have h2 : ¬(b.1 = r) := by dsimp [b]; omega
            have h3 : ¬(b.1 = n - 1) := by dsimp [b, r]; omega
            simp [mpsPattern, h1, h2, h3]
          apply hqa0; rw [hq_a, hpa3, hpb2]; rfl
        change diagAvgRot .X b (diagAvgRot .Z b (mpsStepDown n hn wInit (k + 1) (by omega))) q =
          (if p = mpsPattern n r 1 3 then (1 / (2 : ℝ) ^ (k + 1 + 1)) else 0) +
          (if p = mpsPattern n r 2 3 then (1 / (2 : ℝ) ^ (k + 1 + 2)) else 0)
        rw [hlhs]
        simp only [iff_false_intro (hne_p 1), iff_false_intro (hne_p 2), ↓reduceIte, add_zero]

/-- **Section 4.4 Exact Variance Formula (`main.tex:700-715`)**:
For every `n ≥ 2` and every state `ρ`, the gradient variance of the first `R_X` parameter `θ₀`
of `mpsPQC n hn` with respect to `H = I^{⊗(n-1)} ⊗ X` equals
`2^{-n} (⟨Y⋯YX⟩² + ⟨ZY⋯YX⟩²) + 2^{-(n+1)} (⟨Y⋯YY⟩² + ⟨ZY⋯YY⟩²)`. -/
theorem mps_variance_exact (n : ℕ) (hn : 2 ≤ n)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    uniformVariance (2 * n - 1)
        (fun θ => partialDeriv
          (fun φ => realCostExpectation ρ (singleQubitObs ⟨n - 1, by omega⟩ 0 1 0 0)
            ((mpsPQC n hn).unitary φ : Matrix _ _ ℂ))
          ⟨0, by omega⟩ θ) =
      (1 / (2 : ℝ) ^ n) *
        ((pauliExpect ρ (mpsPattern n 0 1 2)) ^ 2 + (pauliExpect ρ (mpsPattern n 0 1 3)) ^ 2) +
      (1 / (2 : ℝ) ^ (n + 1)) *
        ((pauliExpect ρ (mpsPattern n 0 2 2)) ^ 2 + (pauliExpect ρ (mpsPattern n 0 2 3)) ^ 2) := by
  let bLast : Fin n := ⟨n - 1, by omega⟩
  let q0 : Fin n := ⟨0, by omega⟩
  let wInit : (Fin n → Fin 4) → ℝ :=
    fun p => if p = Function.update (0 : Fin n → Fin 4) bLast 1 then 1 else 0
  rw [uniformVariance_pqc_eq_circuit2CopyDerivSq (mpsPQC n hn) (mpsPQC_distinctParams n hn) ρ
    (singleQubitObs_isHermitian bLast 0 1 0 0)]
  have houter : (pauliOuter fun p => (pauliCoord (singleQubitObs bLast 0 1 0 0) p).re) =
      pauliDiag wInit := by
    funext p q; rw [pauliOuter_apply, pauliDiag_apply]
    have hcoord_eq : ∀ s : Fin n → Fin 4,
        (pauliCoord (singleQubitObs bLast 0 1 0 0) s).re =
          if s = Function.update (0 : Fin n → Fin 4) bLast 1 then 1 else 0 := by
      intro s
      rw [pauliCoord_singleQubitObs]
      by_cases hs : s = Function.update (0 : Fin n → Fin 4) bLast 1
      · subst hs
        have hall : ∀ i : Fin n, i ≠ bLast →
            Function.update (0 : Fin n → Fin 4) bLast 1 i = 0 := fun i hi => by simp [hi]
        simp only [iff_true_intro hall, ↓reduceIte, Function.update_self]
      · simp only [iff_false_intro hs, ↓reduceIte]
        by_cases hall : ∀ i : Fin n, i ≠ bLast → s i = 0
        · have hne1 : s bLast ≠ 1 := fun h1 => hs (funext fun i => by
            by_cases hi : i = bLast
            · subst hi; simp [h1]
            · simp [hi, hall i hi])
          simp only [iff_true_intro hall, ↓reduceIte]
          generalize s bLast = c at hne1; fin_cases c <;> simp at hne1 ⊢
        · simp [hall]
    rw [hcoord_eq p, hcoord_eq q]
    by_cases hpq : p = q
    · subst hpq; simp only [↓reduceIte, wInit]; split_ifs <;> norm_num
    · simp only [iff_false_intro hpq, ↓reduceIte]
      split_ifs with hp hq
      · exact absurd (hp.trans hq.symm) hpq
      · ring
      · ring
      · ring
  rw [houter, mpsPQC, peel_mpsTail_derivSq n hn (n - 1) le_rfl wInit ρ]
  have h0eq : RotAxis.X.gadget q0 (⟨0, by omega⟩ : Fin (2 * n - 1)) =
      ([] : PQC n (2 * n - 1)) ++ RotAxis.X.gadget q0 ⟨0, by omega⟩ := rfl
  have hdist0 : PQC.DistinctParams
      (([] : PQC n (2 * n - 1)) ++ RotAxis.X.gadget q0 ⟨0, by omega⟩) := by
    rw [PQC.distinctParams_iff]; intro j; simp [RotAxis.gadget_paramCount]; split_ifs <;> omega
  rw [h0eq,
    uniformExpect_circuit2CopyDerivSq_append_rot_eq [] .X q0 ⟨0, by omega⟩ (by simp) hdist0,
    derivRotPullback_pauliDiag]
  have hnil := uniformExpect_congr (m := 2 * n - 1) fun θ =>
    circuit2CopyExpect_nil_diag
      (diagDerivRot .X q0 (mpsTailOp n hn (n - 1) le_rfl wInit)) ρ θ
  rw [hnil, uniformExpect_const]
  have htail : mpsTailOp n hn (n - 1) le_rfl wInit =
      mpsStepDown n hn wInit (n - 1) le_rfl := by
    have h := mpsTailOp_mpsStepDown n hn wInit (n - 1) le_rfl
    have hsub : n - 1 - (n - 1) = 0 := Nat.sub_self _
    have hstep0 : mpsStepDown n hn wInit (n - 1 - (n - 1)) (by omega) = wInit :=
      mpsStepDown_congr n hn wInit (by omega) (Nat.zero_le _) hsub
    rwa [hstep0] at h
  rw [htail]
  let p1 := mpsPattern n 0 1 2
  let p2 := mpsPattern n 0 1 3
  let p3 := mpsPattern n 0 2 2
  let p4 := mpsPattern n 0 2 3
  have hne12 : p1 ≠ p2 := fun h => by
    have := congrFun h q0; simp [p1, p2, mpsPattern, q0] at this
  have hne13 : p1 ≠ p3 := fun h => by
    have := congrFun h bLast
    have hne : bLast.1 ≠ 0 := by dsimp [bLast]; omega
    simp [p1, p3, mpsPattern, bLast, hne] at this
  have hne14 : p1 ≠ p4 := fun h => by
    have := congrFun h q0; simp [p1, p4, mpsPattern, q0] at this
  have hne23 : p2 ≠ p3 := fun h => by
    have := congrFun h q0; simp [p2, p3, mpsPattern, q0] at this
  have hne24 : p2 ≠ p4 := fun h => by
    have := congrFun h bLast
    have hne : bLast.1 ≠ 0 := by dsimp [bLast]; omega
    simp [p2, p4, mpsPattern, bLast, hne] at this
  have hne34 : p3 ≠ p4 := fun h => by
    have := congrFun h q0; simp [p3, p4, mpsPattern, q0] at this
  have hfin_wt : ∀ p : Fin n → Fin 4,
      diagDerivRot .X q0 (mpsStepDown n hn wInit (n - 1) le_rfl) p =
        (if p = p1 then 1 / (2 : ℝ) ^ n else 0) +
        (if p = p2 then 1 / (2 : ℝ) ^ n else 0) +
        (if p = p3 then 1 / (2 : ℝ) ^ (n + 1) else 0) +
        (if p = p4 then 1 / (2 : ℝ) ^ (n + 1) else 0) := by
    intro p
    rw [diagDerivRot_apply]
    have hstep_eq : mpsStepDown n hn wInit (n - 1) le_rfl =
        mpsStepDown n hn wInit ((n - 2) + 1) (by omega) := by
      congr 1; omega
    by_cases hfix : p q0 = 0 ∨ p q0 = RotAxis.X.idx
    · simp only [iff_true_intro hfix, ↓reduceIte]
      have hne_all : ∀ cl c0, c0 = 2 ∨ c0 = 3 → p ≠ mpsPattern n 0 cl c0 := by
        intro cl c0 hc0 heq
        have h0 := congrFun heq q0
        simp only [mpsPattern, q0, Nat.not_lt_zero, ↓reduceIte] at h0
        rcases hfix with h | h
        · rw [h0] at h; rcases hc0 with rfl | rfl <;> exact absurd h (by decide)
        · rw [h0] at h; rcases hc0 with rfl | rfl <;> simp at h
      dsimp only [p1, p2, p3, p4]
      simp only [iff_false_intro (hne_all 1 2 (Or.inl rfl)),
        iff_false_intro (hne_all 1 3 (Or.inr rfl)),
        iff_false_intro (hne_all 2 2 (Or.inl rfl)),
        iff_false_intro (hne_all 2 3 (Or.inr rfl)), ↓reduceIte, add_zero]
    · simp only [iff_false_intro hfix, ↓reduceIte]
      have hp0_23 : p q0 = 2 ∨ p q0 = 3 := by
        generalize p q0 = c at hfix; fin_cases c <;> simp at hfix ⊢
      have hp_nz : ∃ i : Fin n, i.1 ≤ n - 2 - (n - 2) ∧ p i ≠ 0 := by
        refine ⟨q0, by dsimp [q0]; omega, ?_⟩
        rcases hp0_23 with h | h <;> rw [h] <;> decide
      have hp'_nz : ∃ i : Fin n, i.1 ≤ n - 2 - (n - 2) ∧
          Function.update p q0 (RotAxis.X.partner (p q0)) i ≠ 0 := by
        refine ⟨q0, by dsimp [q0]; omega, ?_⟩
        rw [Function.update_self]
        rcases hp0_23 with h | h <;> simp [h]
      rw [hstep_eq, mpsStepDown_eval n hn (n - 2) le_rfl p hp_nz,
        mpsStepDown_eval n hn (n - 2) le_rfl _ hp'_nz]
      have hsub0 : n - 2 - (n - 2) = 0 := Nat.sub_self _
      have hpow1 : (n - 2) + 1 = n - 1 := by omega
      have hpow2 : (n - 2) + 2 = n := by omega
      rw [hsub0, hpow1, hpow2]
      have h2pow1 : (1 / 2 : ℝ) * (1 / (2 : ℝ) ^ (n - 1)) = 1 / (2 : ℝ) ^ n := by
        have : n = (n - 1) + 1 := by omega
        conv_rhs => rw [this, pow_succ]
        ring
      have h2pow2 : (1 / 2 : ℝ) * (1 / (2 : ℝ) ^ n) = 1 / (2 : ℝ) ^ (n + 1) := by
        rw [pow_succ]; ring
      rcases hp0_23 with h2 | h3
      · have hupd_iff : ∀ cl : Fin 4,
            Function.update p q0 (RotAxis.X.partner (p q0)) = mpsPattern n 0 cl 3 ↔
              p = mpsPattern n 0 cl 2 := by
          intro cl; rw [h2]; simp only [RotAxis.partner_X_two]
          constructor
          · intro heq; funext i
            by_cases hi : i = q0
            · subst hi; simp [mpsPattern, q0, h2]
            · have := congrFun heq i; rw [Function.update_of_ne hi] at this
              rw [this]; have hne0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
              simp [mpsPattern, hne0]
          · rintro rfl; funext i
            by_cases hi : i = q0
            · subst hi; simp [mpsPattern, q0]
            · have hne0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
              simp [mpsPattern, hi, hne0]
        have hne_p2 : p ≠ p2 := fun h => by
          have := congrFun h q0; simp [p2, mpsPattern, q0, h2] at this
        have hne_p4 : p ≠ p4 := fun h => by
          have := congrFun h q0; simp [p4, mpsPattern, q0, h2] at this
        simp only [hupd_iff 1, hupd_iff 2]
        simp only [p1, p2, p3, p4] at hne_p2 hne_p4 ⊢
        simp only [iff_false_intro hne_p2, iff_false_intro hne_p4, ↓reduceIte, add_zero, zero_add]
        split_ifs <;> linarith [h2pow1, h2pow2]
      · have hupd_ne : ∀ cl : Fin 4,
            Function.update p q0 (RotAxis.X.partner (p q0)) ≠ mpsPattern n 0 cl 3 := by
          intro cl heq
          have := congrFun heq q0
          simp [mpsPattern, q0, h3] at this
        have hne_p1 : p ≠ p1 := fun h => by
          have := congrFun h q0; simp [p1, mpsPattern, q0, h3] at this
        have hne_p3 : p ≠ p3 := fun h => by
          have := congrFun h q0; simp [p3, mpsPattern, q0, h3] at this
        simp only [p1, p2, p3, p4] at hne_p1 hne_p3 ⊢
        simp only [iff_false_intro (hupd_ne 1), iff_false_intro (hupd_ne 2),
          iff_false_intro hne_p1, iff_false_intro hne_p3, ↓reduceIte, add_zero, zero_add]
        split_ifs <;> linarith [h2pow1, h2pow2]
  simp_rw [hfin_wt]
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  ring

/-- Every Pauli expectation of a valid density matrix satisfies `(pauliExpect ρ p)² ≤ 1`. -/
theorem pauliExpect_sq_le_one {n : ℕ} {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hρ : IsDensityMatrix ρ) (p : Fin n → Fin 4) : (pauliExpect ρ p) ^ 2 ≤ 1 := by
  have htr_nonneg : ∀ A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ,
      0 ≤ (ρ * (Aᴴ * A)).trace.re := by
    intro A
    have hcyc : (ρ * (Aᴴ * A)).trace = (A * ρ * Aᴴ).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
    rw [hcyc, Matrix.trace, Complex.re_sum]
    refine Finset.sum_nonneg fun x _ => ?_
    let v : (Fin n → Bool) → ℂ := fun z => star (A x z)
    have hdiag : (A * ρ * Aᴴ).diag x = dotProduct (star v) (ρ.mulVec v) := by
      simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct,
        Matrix.mulVec, Pi.star_apply, v, star_star, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring
    rw [hdiag]
    exact (Complex.le_def.mp (hρ.1.dotProduct_mulVec_nonneg v)).1
  have hplus : (1 + pauliString p)ᴴ * (1 + pauliString p) = (2 : ℂ) • (1 + pauliString p) := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, (pauliString_isHermitian p).eq,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      pauliString_mul_self]
    ext y x; simp; ring
  have hminus : (1 - pauliString p)ᴴ * (1 - pauliString p) = (2 : ℂ) • (1 - pauliString p) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, (pauliString_isHermitian p).eq,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      pauliString_mul_self]
    ext y x; simp; ring
  have h1 := htr_nonneg (1 + pauliString p)
  have h2 := htr_nonneg (1 - pauliString p)
  rw [hplus, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.trace_smul, Matrix.trace_add,
    hρ.2, smul_eq_mul] at h1
  rw [hminus, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_smul, Matrix.trace_sub,
    hρ.2, smul_eq_mul] at h2
  have hex : pauliExpect ρ p = (ρ * pauliString p).trace.re := by rw [pauliExpect_eq]
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
    Complex.add_re, Complex.sub_re, Complex.one_re] at h1 h2
  rw [hex]
  nlinarith

/-- **Section 4.4 Universal Barren Plateau Bound (`main.tex:700-715`)**:
For every `n ≥ 2` and EVERY valid density matrix `ρ`, the gradient variance of `θ₀` in the
MPS-inspired ansatz `mpsPQC n hn` decays exponentially in `n`:
`0 ≤ Var(∂_{θ₀} ⟨I^{⊗(n-1)} ⊗ X⟩) ≤ 3 / 2^n`. -/
theorem mps_variance_exponential_decay (n : ℕ) (hn : 2 ≤ n)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    0 ≤ uniformVariance (2 * n - 1)
        (fun θ => partialDeriv
          (fun φ => realCostExpectation ρ (singleQubitObs ⟨n - 1, by omega⟩ 0 1 0 0)
            ((mpsPQC n hn).unitary φ : Matrix _ _ ℂ))
          ⟨0, by omega⟩ θ) ∧
    uniformVariance (2 * n - 1)
        (fun θ => partialDeriv
          (fun φ => realCostExpectation ρ (singleQubitObs ⟨n - 1, by omega⟩ 0 1 0 0)
            ((mpsPQC n hn).unitary φ : Matrix _ _ ℂ))
          ⟨0, by omega⟩ θ) ≤ 3 / (2 : ℝ) ^ n := by
  rw [mps_variance_exact n hn ρ]
  have h1 := pauliExpect_sq_le_one hρ (mpsPattern n 0 1 2)
  have h2 := pauliExpect_sq_le_one hρ (mpsPattern n 0 1 3)
  have h3 := pauliExpect_sq_le_one hρ (mpsPattern n 0 2 2)
  have h4 := pauliExpect_sq_le_one hρ (mpsPattern n 0 2 3)
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  constructor
  · positivity
  · have hpow : (1 / (2 : ℝ) ^ (n + 1)) = (1 / 2 : ℝ) * (1 / (2 : ℝ) ^ n) := by
      rw [pow_succ]; ring
    rw [hpow]
    have hinv_nn : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ n := by positivity
    have ha : (1 / (2 : ℝ) ^ n) *
        ((pauliExpect ρ (mpsPattern n 0 1 2)) ^ 2 + (pauliExpect ρ (mpsPattern n 0 1 3)) ^ 2) ≤
        (1 / (2 : ℝ) ^ n) * 2 := mul_le_mul_of_nonneg_left (by linarith) hinv_nn
    have hb : (1 / 2 : ℝ) * (1 / (2 : ℝ) ^ n) *
        ((pauliExpect ρ (mpsPattern n 0 2 2)) ^ 2 + (pauliExpect ρ (mpsPattern n 0 2 3)) ^ 2) ≤
        (1 / 2 : ℝ) * (1 / (2 : ℝ) ^ n) * 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith [show (1 / (2 : ℝ) ^ n) * 2 + (1 / 2 : ℝ) * (1 / (2 : ℝ) ^ n) * 2 =
      3 / (2 : ℝ) ^ n by ring]

/-- Nonzero witness showing exact `Θ(2^{-n})` scaling of the MPS-inspired ansatz variance:
at `ρ = pauliState n (mpsPattern n 0 1 2)`, the variance equals `1 / 2^n > 0`. -/
theorem mps_variance_nonzero_witness (n : ℕ) (hn : 2 ≤ n) :
    ∃ ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ, IsDensityMatrix ρ ∧
      uniformVariance (2 * n - 1)
        (fun θ => partialDeriv
          (fun φ => realCostExpectation ρ (singleQubitObs ⟨n - 1, by omega⟩ 0 1 0 0)
            ((mpsPQC n hn).unitary φ : Matrix _ _ ℂ))
          ⟨0, by omega⟩ θ) = 1 / (2 : ℝ) ^ n := by
  let p1 := mpsPattern n 0 1 2
  refine ⟨pauliState n p1, pauliState_isDensityMatrix n p1, ?_⟩
  rw [mps_variance_exact n hn (pauliState n p1)]
  let q0 : Fin n := ⟨0, by omega⟩
  let bLast : Fin n := ⟨n - 1, by omega⟩
  have hne0 : ∀ cl c0, c0 = 2 ∨ c0 = 3 → mpsPattern n 0 cl c0 ≠ 0 := by
    intro cl c0 hc0 heq
    have h0 := congrFun heq q0
    simp only [mpsPattern, q0, Nat.not_lt_zero, ↓reduceIte, Pi.zero_apply] at h0
    rcases hc0 with rfl | rfl <;> exact absurd h0 (by decide)
  have hne12 : mpsPattern n 0 1 3 ≠ p1 := fun h => by
    have := congrFun h q0; simp [p1, mpsPattern, q0] at this
  have hne13 : mpsPattern n 0 2 2 ≠ p1 := fun h => by
    have := congrFun h bLast
    have hne : bLast.1 ≠ 0 := by dsimp [bLast]; omega
    simp [p1, mpsPattern, bLast, hne] at this
  have hne14 : mpsPattern n 0 2 3 ≠ p1 := fun h => by
    have := congrFun h q0; simp [p1, mpsPattern, q0] at this
  rw [pauliExpect_pauliState, pauliExpect_pauliState, pauliExpect_pauliState,
    pauliExpect_pauliState]
  have hp1_eq : mpsPattern n 0 1 2 = p1 := rfl
  simp only [hp1_eq, iff_false_intro (hne0 1 3 (Or.inr rfl)),
    iff_false_intro (hne0 2 2 (Or.inl rfl)), iff_false_intro (hne0 2 3 (Or.inr rfl)),
    iff_false_intro hne12, iff_false_intro hne13, iff_false_intro hne14, or_self, or_true,
    ↓reduceIte]
  ring


end Papers.arxiv_2102_01828

end
