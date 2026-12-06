module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas G. Draper, "Evaluating NISQ Devices
   with Quadratic Nonresidues", arXiv:2110.09483, https://arxiv.org/abs/2110.09483. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import CslibFrontier.Foundations.Quantum.Measurement.Readout
public import Papers.arxiv_2110_09483.GroverAmplification
import CslibFrontier.Probability.PMF.UniformSubset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fermat Prime QNR Amplification and Balanced Indicator Permutations (Section 7)

This module formalizes the Fermat prime specialization of the quadratic nonresidue quantum
algorithm from Section 7 of Thomas G. Draper, *Evaluating NISQ Devices with Quadratic Nonresidues*
(`arXiv:2110.09483`).

## Main definitions

* `phaseSGate`, `czGate`, `ancillaOracleGate`: elementary quantum gates used in Algorithm 3.
* `fermatQnrAncillaCircuit`: Algorithm 3 (``, `main.tex:807-829`) on `2^n + 1`
  qubits with ancilla uncomputation.

## Main results

* `fermat_full_width_angle`: Eq. `\ref{eq:fermat}` (`main.tex:782-785`), `θ = π` for
  `N = 2^(2^n + 1)`.
* `fermat_reduced_width_angle`: `θ = π / 2` when saving one qubit (`N' = 2^(2^n)`, `main.tex:791`).
* `qnrIndicator_fermat_eq`: redundancy of `[x < F_n]` on `2^n` bits (`main.tex:793-794`).
* `fermatQnrAncilla_run_apply`, `fermatQnrAncilla_measureOut_uniform`: exact Step 1–7 correctness
  and uniform QNR output distribution of Algorithm 3 (`main.tex:807-832`).
* `exists_perm_of_balanced`, `exists_perm_fixing_lsb_of_fermat_qnr`: every balanced Boolean
  function is a coordinate of a permutation, and for every Fermat prime `F_n` (`n ≥ 1`), the QNR
  indicator is the `x_1`-coordinate of a permutation fixing the parity wire `x_0`
  (`main.tex:835-836, 843`).
-/

public section

namespace Papers.arxiv_2110_09483

open Cslib.Quantum Cslib.BitString Finset

/-! ### Rotation Angles and Indicator Simplification for Fermat Primes -/

/-- Section 7, Eq. `\ref{eq:fermat}` (`main.tex:782-785`): with full width `2^n + 1` bits, the
rotation angle for `F_n = 2^(2^n) + 1` is `π`. -/
theorem fermat_full_width_angle (n : ℕ) :
    qnrRotationAngle (fermatNumber n) (2 ^ n + 1) = Real.pi := by
  refine qnrRotationAngle_eq_pi (one_lt_fermatNumber n) ?_
  rw [fermatNumber_sub_one, pow_succ, mul_comm]

/-- Section 7 (`main.tex:791`): saving one qubit (`N' = 2^(2^n)` bits), the rotation angle for
`F_n = 2^(2^n) + 1` is `π / 2`. -/
theorem fermat_reduced_width_angle (n : ℕ) :
    qnrRotationAngle (fermatNumber n) (2 ^ n) = Real.pi / 2 :=
  qnrRotationAngle_eq_pi_div_two (one_lt_fermatNumber n) (fermatNumber_sub_one n).symm

/-- On `2^n` bits for `F_n = 2^(2^n) + 1`, the `[x < F_n]` guard is redundant (`main.tex:793-794`):
`qnrIndicator (fermatNumber n) (2^n) x` depends solely on the Jacobi symbol. -/
theorem qnrIndicator_fermat_eq (n : ℕ) (x : Fin (2 ^ n) → Bool) :
    qnrIndicator (fermatNumber n) (2 ^ n) x =
      decide (jacobiSym (equivFin (2 ^ n) x).val (fermatNumber n) = -1) :=
  qnrIndicator_of_lt (lt_fermatNumber_of_lt_two_pow (equivFin (2 ^ n) x).isLt)

/-! ### Algorithm 3 (``): Fermat Prime QNR Circuit with Ancilla -/

/-- The `S` phase gate `diag(1, i)` (`main.tex:819`). -/
noncomputable def phaseSGate : Gate 1 :=
  diagPhaseGate (fun b : Fin 1 → Bool ↦ if b 0 then Complex.I else 1) (by
    intro b; split_ifs <;> simp)

/-- Action of a placed `phaseSGate` on a computational basis state `ket x`. -/
theorem eval_phaseSGate_ket {n : ℕ} (e : Fin 1 ↪ Fin n) (x : Fin n → Bool) :
    (PlacedGate.mk 1 phaseSGate e).eval (ket x) =
      (if x (e 0) then Complex.I else 1) • ket x := by
  rw [phaseSGate, eval_placed_diagPhaseGate_ket]
  rfl

/-- The `CZ` gate `controlled pauliZ` (`main.tex:817`). -/
noncomputable def czGate : Gate 2 :=
  Gate.controlled Gate.pauliZ

/-- Matrix entry of `czGate`: `-1` when both qubits are `true`, `1` on other diagonal entries. -/
theorem czGate_apply (y x : Fin 2 → Bool) :
    (czGate : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
      if y = x then (if x 0 && x 1 then -1 else 1) else 0 := by
  rw [czGate, Gate.controlled_apply, Gate.pauliZ_apply]
  by_cases hyx : y = x
  · subst hyx
    cases h0 : y 0 <;> cases h1 : y 1 <;> simp
  · simp only [hyx, ↓reduceIte]
    by_cases h0 : y 0 = x 0
    · simp only [h0, ↓reduceIte]
      have h1 : y 1 ≠ x 1 := by
        intro h1
        apply hyx
        funext i
        fin_cases i
        · exact h0
        · exact h1
      cases hx0 : x 0 <;> simp [h1]
    · simp [h0]

/-- `czGate` equals the diagonal phase gate sending `(true, true) ↦ -1`. -/
theorem czGate_eq_diagPhaseGate :
    czGate = diagPhaseGate (fun b : Fin 2 → Bool ↦ if b 0 && b 1 then -1 else 1) (by
      intro b; split_ifs <;> simp) := by
  apply Subtype.ext
  ext y x
  rw [czGate_apply, diagPhaseGate_apply]

/-- Involution flipping the last (ancilla) wire by `g` of the first `m` wires. -/
noncomputable def ancillaOraclePerm {m : ℕ} (g : (Fin m → Bool) → Bool) :
    Equiv.Perm (Fin (m + 1) → Bool) :=
  Equiv.ofBijective
    (fun z ↦ Function.update z (Fin.last m) (z (Fin.last m) ^^ g (fun i ↦ z i.castSucc)))
    (Function.Involutive.bijective fun z ↦ by
      funext j
      by_cases hj : j = Fin.last m
      · subst hj
        simp
      · simp [hj])

/-- Reversible ancilla XOR oracle `|x⟩|b⟩ ↦ |x⟩|b ⊕ g(x)⟩` on `m + 1` qubits (data on `0..m-1`,
ancilla on wire `m`). -/
noncomputable def ancillaOracleGate {m : ℕ} (g : (Fin m → Bool) → Bool) : Gate (m + 1) :=
  Gate.ofPerm (ancillaOraclePerm g)

/-- Action of `ancillaOracleGate g` on computational basis states. -/
theorem eval_ancillaOracleGate_ket {m : ℕ} (g : (Fin m → Bool) → Bool) (z : Fin (m + 1) → Bool) :
    (fullPlacedGate (ancillaOracleGate g)).eval (ket z) =
      ket (Function.update z (Fin.last m) (z (Fin.last m) ^^ g (fun i ↦ z i.castSucc))) := by
  rw [ancillaOracleGate, eval_fullPlacedGate_ofPerm_ket]
  rfl

/-- Wire embedding for `(0, m)` in `Fin (m + 1)` when `0 < m`. -/
def zeroLastEmb {m : ℕ} (hm : 0 < m) : Fin 2 ↪ Fin (m + 1) :=
  ⟨fun i ↦ if i = 0 then ⟨0, Nat.zero_lt_succ m⟩ else Fin.last m, by
    intro i j hij
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · rw [hi, hj]
    · simp only [hi, hj, ↓reduceIte] at hij
      have hv := congrArg Fin.val hij
      simp only [Fin.val_last] at hv
      omega
    · simp only [hi, hj, ↓reduceIte] at hij
      have hv := congrArg Fin.val hij
      simp only [Fin.val_last] at hv
      omega
    · fin_cases i <;> fin_cases j <;> simp_all⟩

/-- Algorithm 3 (``, `main.tex:807-829`) for a Fermat prime `F_n`: uses `m = 2^n`
data qubits (wires `0..m-1`) and `1` ancilla qubit (wire `m`), with `H^{⊗ m}`, Jacobi indicator
oracle, `CZ(0, m)`, `S(m)`, uncomputation oracle, and Grover diffusion on the `m` data qubits. -/
noncomputable def fermatQnrAncillaCircuit (n : ℕ) : Circuit (2 ^ n + 1) :=
  let m := 2 ^ n
  let g := qnrIndicator (fermatNumber n) m
  let dataEmb : Fin m ↪ Fin (m + 1) := ⟨Fin.castSucc, Fin.castSucc_injective m⟩
  let sEmb : Fin 1 ↪ Fin (m + 1) := ⟨fun _ ↦ Fin.last m, fun i j _ ↦ Subsingleton.elim i j⟩
  Circuit.mapWires dataEmb (hadamardLayer m) ++
    [fullPlacedGate (ancillaOracleGate g),
     ⟨2, czGate, zeroLastEmb (Nat.two_pow_pos n)⟩,
     ⟨1, phaseSGate, sEmb⟩,
     fullPlacedGate (ancillaOracleGate g)] ++
    Circuit.mapWires dataEmb (groverDiffusion m)

/-- Helper: on `2^n` bits for `F_n`, `qnrPhaseFactor` equals `I ^ ((2 * x_0 + 1) * g(x))`. -/
private theorem qnrPhaseFactor_fermat_eq_pow_I (n : ℕ) (x : Fin (2 ^ n) → Bool) :
    qnrPhaseFactor (fermatNumber n) (2 ^ n) x =
      Complex.I ^
        ((2 * (lowBit x).toNat + 1) * (qnrIndicator (fermatNumber n) (2 ^ n) x).toNat) := by
  have hθ := fermat_reduced_width_angle n
  have hexp_pos : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    have h1 : Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I :=
      mul_comm _ _
    rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hexp_neg : Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
    have h1 : -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  cases hgx : qnrIndicator (fermatNumber n) (2 ^ n) x
  · rw [qnrPhaseFactor_of_false hgx]
    simp
  · cases hlx : lowBit x
    · rw [qnrPhaseFactor_of_true_false hgx hlx, hθ, hexp_pos]
      simp
    · rw [qnrPhaseFactor_of_true_true hgx hlx, hθ, hexp_neg]
      norm_num [pow_succ]

/-- Algorithm 3 (``, `main.tex:807-832`): executing `fermatQnrAncillaCircuit n`
on `|0⟩^{⊗ (2^n + 1)}` returns the ancilla cleanly to `|0⟩` and produces on the data register the
exact amplitude `(1 - i^{(2 x_0 + 1) g(x)}) / 2^{2^{n-1}}` (up to global phase `-1`). -/
theorem fermatQnrAncilla_run_apply {n : ℕ} (hn : 1 ≤ n) [Fact (fermatNumber n).Prime]
    (z : Fin (2 ^ n + 1) → Bool) :
    (-((fermatQnrAncillaCircuit n).run (fun _ ↦ false))).ofLp z =
      if z (Fin.last (2 ^ n)) = false then
        (1 - Complex.I ^
          ((2 * (lowBit (fun i : Fin (2 ^ n) ↦ z i.castSucc)).toNat + 1) *
            (qnrIndicator (fermatNumber n) (2 ^ n) (fun i ↦ z i.castSucc)).toNat)) *
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (2 ^ n)
      else 0 := by
  let m := 2 ^ n
  let g := qnrIndicator (fermatNumber n) m
  let dataEmb : Fin m ↪ Fin (m + 1) := ⟨Fin.castSucc, Fin.castSucc_injective m⟩
  let czEmb : Fin 2 ↪ Fin (m + 1) := zeroLastEmb (Nat.two_pow_pos n)
  let sEmb : Fin 1 ↪ Fin (m + 1) := ⟨fun _ ↦ Fin.last m, fun i j _ ↦ Subsingleton.elim i j⟩
  have hsnoc_cast : ∀ (x : Fin m → Bool) (b : Bool),
      Fin.snoc (α := fun _ : Fin (m + 1) ↦ Bool) x b ∘ dataEmb = x := by
    intro x b; funext i; simp [dataEmb]
  have hnot_mem_dataEmb : ∀ j : Fin (m + 1), (∀ i : Fin m, dataEmb i ≠ j) ↔ j = Fin.last m := by
    intro j
    constructor
    · intro h
      by_contra hne
      exact h (j.castPred hne) (Fin.castSucc_castPred j hne)
    · rintro rfl i
      exact Fin.castSucc_ne_last i
  have hpre :
      Circuit.eval
        (Circuit.mapWires dataEmb (hadamardLayer m) ++
          [fullPlacedGate (ancillaOracleGate g), ⟨2, czGate, czEmb⟩,
           ⟨1, phaseSGate, sEmb⟩, fullPlacedGate (ancillaOracleGate g)])
        (ket (fun _ ↦ false)) =
      ∑ x : Fin m → Bool,
        ((qnrPhaseFactor (fermatNumber n) m x * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m) •
          ket (Fin.snoc (α := fun _ : Fin (m + 1) ↦ Bool) x false)) := by
    have hmapH :
        (Circuit.mapWires dataEmb (hadamardLayer m)).eval (ket (fun _ ↦ false)) =
          ∑ x : Fin m → Bool,
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m) •
              ket (Fin.snoc (α := fun _ : Fin (m + 1) ↦ Bool) x false) := by
      ext w
      rw [Circuit.eval_ket_apply, Circuit.matrix_mapWires]
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        ket_apply]
      by_cases hw : w (Fin.last m) = false
      · have hagree : AgreeOff dataEmb w (fun _ ↦ false) := by
          intro j hj
          have hjeq : j = Fin.last m := (hnot_mem_dataEmb j).1 hj
          subst hjeq; exact hw
        simp only [hagree, ↓reduceIte]
        rw [← Circuit.eval_ket_apply]
        have hzero_comp : (fun _ : Fin (m + 1) ↦ false) ∘ dataEmb = (fun _ : Fin m ↦ false) := rfl
        rw [hzero_comp, eval_hadamardLayer_zero]
        rw [Finset.sum_eq_single (fun i : Fin m ↦ w i.castSucc)]
        · have hsnoc : Fin.snoc (α := fun _ : Fin (m + 1) ↦ Bool)
              (fun i : Fin m ↦ w i.castSucc) false = w := by
            funext j
            refine Fin.lastCases ?_ ?_ j
            · simp [hw]
            · intro i; simp
          simp [hsnoc]
        · intro x _ hne
          have : w ≠ Fin.snoc (α := fun _ : Fin (m + 1) ↦ Bool) x false := by
            intro heq
            apply hne
            funext i
            have := congrFun heq i.castSucc
            simpa using this.symm
          simp [this]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · have hnag : ¬ AgreeOff dataEmb w (fun _ ↦ false) := by
          intro hag
          have hlast := hag (Fin.last m) ((hnot_mem_dataEmb (Fin.last m)).2 rfl)
          exact hw hlast
        simp only [hnag, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        have : w ≠ Fin.snoc (α := fun _ : Fin (m + 1) ↦ Bool) x false := by
          intro heq
          apply hw
          rw [heq]
          simp
        simp [this]
    rw [Circuit.eval_append, hmapH]
    simp only [Circuit.eval_cons, Circuit.eval_nil, map_sum, map_smul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [eval_ancillaOracleGate_ket]
    have hsnoc1 :
        Function.update (Fin.snoc (α := fun _ : Fin (m + 1) ↦ Bool) x false) (Fin.last m)
          (Fin.snoc (α := fun _ : Fin (m + 1) ↦ Bool) x false (Fin.last m) ^^
            g fun i ↦ Fin.snoc (α := fun _ : Fin (m + 1) ↦ Bool) x false i.castSucc) =
        Fin.snoc (α := fun _ : Fin (m + 1) ↦ Bool) x (g x) := by
      funext j
      refine Fin.lastCases ?_ ?_ j
      · simp
      · intro i; simp
    rw [hsnoc1]
    have hcz :
        (PlacedGate.mk 2 czGate czEmb).eval
          (ket (Fin.snoc (α := fun _ : Fin (m + 1) ↦ Bool) x (g x))) =
          (if lowBit x && g x then (-1 : ℂ) else 1) •
            ket (Fin.snoc (α := fun _ : Fin (m + 1) ↦ Bool) x (g x)) := by
      rw [czGate_eq_diagPhaseGate, eval_placed_diagPhaseGate_ket]
      congr 1
      have hmpos : 0 < m := Nat.two_pow_pos n
      have h0 : Fin.snoc (α := fun _ : Fin (m + 1) ↦ Bool) x (g x) (czEmb 0) = lowBit x := by
        have hcz0 : czEmb 0 = (⟨0, hmpos⟩ : Fin m).castSucc := by
          apply Fin.ext; simp [czEmb, zeroLastEmb]
        rw [hcz0, Fin.snoc_castSucc, lowBit_of_pos hmpos]
      have h1 : Fin.snoc (α := fun _ : Fin (m + 1) ↦ Bool) x (g x) (czEmb 1) = g x := by
        have hcz1 : czEmb 1 = Fin.last m := by simp [czEmb, zeroLastEmb]
        rw [hcz1, Fin.snoc_last]
      simp only [Function.comp_apply, h0, h1]
    rw [hcz, map_smul, map_smul]
    have hS :
        (PlacedGate.mk 1 phaseSGate sEmb).eval
          (ket (Fin.snoc (α := fun _ : Fin (m + 1) ↦ Bool) x (g x))) =
          (if g x then Complex.I else 1) •
            ket (Fin.snoc (α := fun _ : Fin (m + 1) ↦ Bool) x (g x)) := by
      rw [phaseSGate, eval_placed_diagPhaseGate_ket]
      congr 1
      have hs0 : Fin.snoc (α := fun _ : Fin (m + 1) ↦ Bool) x (g x) (sEmb 0) = g x := by
        have : sEmb 0 = Fin.last m := rfl
        rw [this, Fin.snoc_last]
      simp only [Function.comp_apply, hs0]
    rw [hS, map_smul, eval_ancillaOracleGate_ket]
    have hsnoc2 :
        Function.update (Fin.snoc (α := fun _ : Fin (m + 1) ↦ Bool) x (g x)) (Fin.last m)
          (Fin.snoc (α := fun _ : Fin (m + 1) ↦ Bool) x (g x) (Fin.last m) ^^
            g fun i ↦ Fin.snoc (α := fun _ : Fin (m + 1) ↦ Bool) x (g x) i.castSucc) =
        Fin.snoc (α := fun _ : Fin (m + 1) ↦ Bool) x false := by
      funext j
      refine Fin.lastCases ?_ ?_ j
      · simp
      · intro i; simp
    rw [hsnoc2, smul_smul, smul_smul, qnrPhaseFactor_fermat_eq_pow_I n x]
    congr 1
    cases hgx : qnrIndicator (fermatNumber n) m x <;> cases hlx : lowBit x
    · simp [g, hgx]
    · simp [g, hgx]
    · simp [g, hgx]; ring
    · simp only [g, hgx, Bool.and_self, ↓reduceIte, Bool.toNat_true]
      norm_num [pow_succ]
      ring
  have hrun_eq :
      (fermatQnrAncillaCircuit n).run (fun _ ↦ false) =
        (Circuit.mapWires dataEmb (groverDiffusion m)).eval
          (∑ x : Fin m → Bool,
            ((qnrPhaseFactor (fermatNumber n) m x * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m) •
              ket (Fin.snoc (α := fun _ : Fin (m + 1) ↦ Bool) x false))) := by
    rw [Circuit.run, fermatQnrAncillaCircuit, Circuit.eval_append, hpre]
  rw [hrun_eq, map_sum]
  simp_rw [map_smul]
  have hfinal_val :
      (∑ x : Fin m → Bool,
        (qnrPhaseFactor (fermatNumber n) m x * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m) •
          (Circuit.mapWires dataEmb (groverDiffusion m)).eval
            (ket (Fin.snoc (α := fun _ : Fin (m + 1) ↦ Bool) x false))).ofLp z =
      if z (Fin.last m) = false then
        ((groverDiffusion m).eval (qnrRotatedState (fermatNumber n) m)).ofLp
          (fun i ↦ z i.castSucc)
      else 0 := by
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      Circuit.eval_ket_apply, Circuit.matrix_mapWires]
    by_cases hz : z (Fin.last m) = false
    · simp only [hz, ↓reduceIte]
      have hagree : ∀ x : Fin m → Bool,
          AgreeOff dataEmb z (Fin.snoc (α := fun _ : Fin (m + 1) ↦ Bool) x false) := by
        intro x j hj
        have hjeq : j = Fin.last m := (hnot_mem_dataEmb j).1 hj
        subst hjeq
        simp [hz]
      simp only [hagree, ↓reduceIte, hsnoc_cast]
      conv_rhs => rw [← sum_smul_ket (qnrRotatedState (fermatNumber n) m)]
      rw [map_sum]
      simp only [map_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, Circuit.eval_ket_apply, qnrRotatedState_apply]
      rfl
    · simp only [hz]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hnag : ¬ AgreeOff dataEmb z (Fin.snoc (α := fun _ : Fin (m + 1) ↦ Bool) x false) := by
        intro hag
        have h := hag (Fin.last m) ((hnot_mem_dataEmb (Fin.last m)).2 rfl)
        simp only [Fin.snoc_last] at h
        exact hz h
      simp [hnag]
  rw [WithLp.ofLp_neg, Pi.neg_apply, hfinal_val]
  split_ifs with hz
  · have hhp4 : fermatNumber n % 4 = 1 := fermatNumber_mod_four_eq_one hn
    have hmpos : 0 < m := Nat.two_pow_pos n
    have hge : fermatNumber n - 1 ≤ 2 ^ m := by
      rw [fermatNumber_sub_one]
    have hle : 2 ^ m ≤ 2 * (fermatNumber n - 1) := by
      rw [fermatNumber_sub_one]
      have : 0 < 2 ^ m := Nat.two_pow_pos m
      simp only [m]
      omega
    have hneg := eval_groverDiffusion_neg_apply (qnrRotatedState (fermatNumber n) m)
      (fun i : Fin m ↦ z i.castSucc)
    rw [WithLp.ofLp_neg, Pi.neg_apply] at hneg
    rw [hneg, qnrRotatedState_mean hhp4 hmpos hge hle, qnrRotatedState_apply,
      qnrPhaseFactor_fermat_eq_pow_I n (fun i ↦ z i.castSucc)]
    ring
  · simp

/-- Measuring the `2^n`-qubit data register of Algorithm 3 (`fermatQnrAncillaCircuit n`) samples
uniformly over all quadratic nonresidues of the Fermat prime `F_n` (`main.tex:831-832`). -/
theorem fermatQnrAncilla_measureOut_uniform {n : ℕ} (hn : 1 ≤ n) [Fact (fermatNumber n).Prime] :
    measureOut ((fermatQnrAncillaCircuit n).run (fun _ ↦ false))
      (Circuit.norm_run _ _) (fun z : Fin (2 ^ n + 1) → Bool ↦ fun i : Fin (2 ^ n) ↦ z i.castSucc) =
      Cslib.Probability.PMF.uniformOfFinset
        (Finset.univ.filter fun x : Fin (2 ^ n) → Bool ↦
          qnrIndicator (fermatNumber n) (2 ^ n) x = true)
        (Finset.card_pos.mp (by
          rw [card_qnr_bits (fermatNumber_mod_four_eq_one hn) (Nat.two_pow_pos n)
            (fermatNumber_sub_one n).le, fermatNumber_sub_one]
          have h2 : 2 ≤ 2 ^ (2 ^ n) := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (2 ^ n) := Nat.pow_le_pow_right (by norm_num) (by
                calc 1 ≤ 2 ^ 1 := by norm_num
                  _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn)
          omega)) := by
  refine Cslib.Probability.PMF.pmf_eq_uniformOfFinset_of_ite_const _
    (c := ENNReal.ofReal (2 / (2 ^ (2 ^ n) : ℝ))) fun x ↦ ?_
  rw [measureOut_eq_ofReal_measureProb]
  have hset :
      (Finset.univ.filter fun z : Fin (2 ^ n + 1) → Bool ↦
        (fun i : Fin (2 ^ n) ↦ z i.castSucc) = x) =
      {Fin.snoc (α := fun _ ↦ Bool) x false, Fin.snoc (α := fun _ ↦ Bool) x true} := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hz
      cases hlast : z (Fin.last (2 ^ n))
      · left
        funext j
        refine Fin.lastCases ?_ ?_ j
        · simp [hlast]
        · intro i; simp [← hz]
      · right
        funext j
        refine Fin.lastCases ?_ ?_ j
        · simp [hlast]
        · intro i; simp [← hz]
    · rintro (rfl | rfl) <;> funext i <;> simp
  have hne_snoc :
      Fin.snoc (α := fun _ ↦ Bool) x false ≠ Fin.snoc (α := fun _ ↦ Bool) x true := by
    intro h
    have := congrFun h (Fin.last (2 ^ n))
    simp at this
  have hprob :
      measureProb ((fermatQnrAncillaCircuit n).run (fun _ ↦ false))
        (Finset.univ.filter fun z : Fin (2 ^ n + 1) → Bool ↦
          (fun i : Fin (2 ^ n) ↦ z i.castSucc) = x) =
      ‖((fermatQnrAncillaCircuit n).run (fun _ ↦ false)).ofLp
          (Fin.snoc (α := fun _ ↦ Bool) x false)‖ ^ 2 +
      ‖((fermatQnrAncillaCircuit n).run (fun _ ↦ false)).ofLp
          (Fin.snoc (α := fun _ ↦ Bool) x true)‖ ^ 2 := by
    unfold measureProb
    rw [hset, Finset.sum_pair hne_snoc]
  rw [hprob]
  have htrue0 :
      ((fermatQnrAncillaCircuit n).run (fun _ ↦ false)).ofLp
        (Fin.snoc (α := fun _ ↦ Bool) x true) = 0 := by
    have h := fermatQnrAncilla_run_apply hn (Fin.snoc (α := fun _ ↦ Bool) x true)
    simp only [WithLp.ofLp_neg, Pi.neg_apply, Fin.snoc_last, Bool.true_eq_false, ↓reduceIte,
      neg_eq_zero] at h
    exact h
  rw [htrue0, norm_zero, zero_pow (by norm_num), add_zero]
  have hfalse :
      ‖((fermatQnrAncillaCircuit n).run (fun _ ↦ false)).ofLp
          (Fin.snoc (α := fun _ ↦ Bool) x false)‖ ^ 2 =
        if qnrIndicator (fermatNumber n) (2 ^ n) x then 2 / (2 ^ (2 ^ n) : ℝ) else 0 := by
    have h := fermatQnrAncilla_run_apply hn (Fin.snoc (α := fun _ ↦ Bool) x false)
    have hneg :
        ‖((fermatQnrAncillaCircuit n).run (fun _ ↦ false)).ofLp
            (Fin.snoc (α := fun _ ↦ Bool) x false)‖ =
        ‖(-((fermatQnrAncillaCircuit n).run (fun _ ↦ false))).ofLp
            (Fin.snoc (α := fun _ ↦ Bool) x false)‖ := by simp
    rw [hneg, h]
    simp only [Fin.snoc_last, ↓reduceIte]
    have hcast : (fun i : Fin (2 ^ n) ↦ Fin.snoc (α := fun _ ↦ Bool) x false i.castSucc) = x := by
      funext i; simp
    rw [hcast, norm_mul, mul_pow, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have hnorm_pow : (((Real.sqrt 2)⁻¹) ^ (2 ^ n)) ^ 2 = (2 ^ (2 ^ n) : ℝ)⁻¹ := by
      rw [← pow_mul, mul_comm (2 ^ n) 2, pow_mul, inv_pow, Real.sq_sqrt (by norm_num), inv_pow]
    rw [hnorm_pow]
    cases hgx : qnrIndicator (fermatNumber n) (2 ^ n) x
    · simp
    · simp only [↓reduceIte, Bool.toNat_true, mul_one]
      cases lowBit x
      · simp only [Bool.toNat_false, mul_zero, zero_add, pow_one]
        have hnorm : ‖(1 : ℂ) - Complex.I‖ ^ 2 = 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; norm_num
        rw [hnorm, div_eq_mul_inv]
      · simp only [Bool.toNat_true]
        have hI3 : Complex.I ^ (2 * 1 + 1) = -Complex.I := by norm_num [pow_succ]
        rw [hI3, sub_neg_eq_add]
        have hnorm : ‖(1 : ℂ) + Complex.I‖ ^ 2 = 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; norm_num
        rw [hnorm, div_eq_mul_inv]
  rw [hfalse]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs <;> simp

/-! ### Balanced Indicator Permutations (`main.tex:835-836, 843`) -/

/-- Section 7 (`main.tex:835-836`): any balanced Boolean function `g : (Fin m → Bool) → Bool`
(with `m ≥ 1` and `2^(m-1)` true inputs) is a coordinate function of a permutation
`σ : Equiv.Perm (Fin m → Bool)`. -/
theorem exists_perm_of_balanced {m : ℕ} (hm : 1 ≤ m) (g : (Fin m → Bool) → Bool)
    (hbal : (Finset.univ.filter fun x ↦ g x = true).card = 2 ^ (m - 1)) :
    ∃ σ : Equiv.Perm (Fin m → Bool), ∀ x, σ x ⟨0, hm⟩ = g x := by
  let S_true := Finset.univ.filter fun x : Fin m → Bool ↦ g x = true
  let S_false := Finset.univ.filter fun x : Fin m → Bool ↦ g x = false
  let T_true := Finset.univ.filter fun y : Fin m → Bool ↦ y ⟨0, hm⟩ = true
  let T_false := Finset.univ.filter fun y : Fin m → Bool ↦ y ⟨0, hm⟩ = false
  have hT_true : T_true.card = 2 ^ (m - 1) := by
    have hcard : T_true.card = Fintype.card ({i : Fin m // i ≠ ⟨0, hm⟩} → Bool) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun y _ ↦ fun i : {i : Fin m // i ≠ ⟨0, hm⟩} ↦ y i.1) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro y₁ hy₁ y₂ hy₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, T_true] at hy₁ hy₂
        funext i
        by_cases hi : i = ⟨0, hm⟩
        · subst hi; rw [hy₁, hy₂]
        · exact congrFun heq ⟨i, hi⟩
      · intro f _
        refine ⟨fun i ↦ if hi : i = ⟨0, hm⟩ then true else f ⟨i, hi⟩, ?_, ?_⟩
        · simp [T_true]
        · funext ⟨i, hi⟩; simp [hi]
    rw [hcard, Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_fin]
    have h1 : Fintype.card {x : Fin m // x = ⟨0, hm⟩} = 1 := Fintype.card_unique
    rw [h1]
  have htot : (Finset.univ : Finset (Fin m → Bool)).card = 2 ^ m := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hS_false : S_false.card = 2 ^ (m - 1) := by
    have hsum : S_true.card + S_false.card = 2 ^ m := by
      rw [← htot, ← Finset.card_union_of_disjoint]
      · congr 1; ext x
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
          S_true, S_false]
        cases g x <;> simp
      · rw [Finset.disjoint_filter]
        intro x _ h1 h2; rw [h1] at h2; exact Bool.noConfusion h2
    have h2 : 2 ^ m = 2 * 2 ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_comm]
    change S_true.card = 2 ^ (m - 1) at hbal
    omega
  have hT_false : T_false.card = 2 ^ (m - 1) := by
    have hsum : T_true.card + T_false.card = 2 ^ m := by
      rw [← htot, ← Finset.card_union_of_disjoint]
      · congr 1; ext x
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
          T_true, T_false]
        cases x ⟨0, hm⟩ <;> simp
      · rw [Finset.disjoint_filter]
        intro x _ h1 h2; rw [h1] at h2; exact Bool.noConfusion h2
    have h2 : 2 ^ m = 2 * 2 ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_comm]
    omega
  have hne1 : Fintype.card {x // x ∈ S_true} = Fintype.card {y // y ∈ T_true} := by
    simp only [Fintype.card_coe, hT_true]; exact hbal
  have hne2 : Fintype.card {x // x ∈ S_false} = Fintype.card {y // y ∈ T_false} := by
    simp only [Fintype.card_coe, hS_false, hT_false]
  let eT : {x // x ∈ S_true} ≃ {y // y ∈ T_true} := Fintype.equivOfCardEq hne1
  let eF : {x // x ∈ S_false} ≃ {y // y ∈ T_false} := Fintype.equivOfCardEq hne2
  have hmemF : ∀ {x : Fin m → Bool}, x ∉ S_true → x ∈ S_false := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_true, S_false] at hx ⊢
    cases hgx : g x <;> simp_all
  let f : (Fin m → Bool) → (Fin m → Bool) := fun x ↦
    if hx : x ∈ S_true then (eT ⟨x, hx⟩).1 else (eF ⟨x, hmemF hx⟩).1
  have hf_bij : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).2 ⟨?_, rfl⟩
    intro x₁ x₂ heq
    by_cases h1 : x₁ ∈ S_true <;> by_cases h2 : x₂ ∈ S_true
    · simp only [f, h1, h2, ↓reduceDIte] at heq
      exact congrArg Subtype.val (eT.injective (Subtype.ext heq))
    · simp only [f, h1, h2, ↓reduceDIte] at heq
      have ht := (eT ⟨x₁, h1⟩).2
      have hf := (eF ⟨x₂, hmemF h2⟩).2
      rw [heq] at ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, T_true, T_false] at ht hf
      rw [ht] at hf; exact Bool.noConfusion hf
    · simp only [f, h1, h2, ↓reduceDIte] at heq
      have ht := (eT ⟨x₂, h2⟩).2
      have hf := (eF ⟨x₁, hmemF h1⟩).2
      rw [← heq] at ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, T_true, T_false] at ht hf
      rw [ht] at hf; exact Bool.noConfusion hf
    · simp only [f, h1, h2, ↓reduceDIte] at heq
      exact congrArg Subtype.val (eF.injective (Subtype.ext heq))
  refine ⟨Equiv.ofBijective f hf_bij, fun x ↦ ?_⟩
  change f x ⟨0, hm⟩ = g x
  by_cases hx : x ∈ S_true
  · simp only [f, hx, ↓reduceDIte]
    have ht := (eT ⟨x, hx⟩).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_true, T_true] at hx ht
    rw [ht, hx]
  · simp only [f, hx, ↓reduceDIte]
    have hf := (eF ⟨x, hmemF hx⟩).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_true, T_false] at hx hf
    cases hgx : g x
    · exact hf
    · exact absurd hgx hx

/-- Section 7 & Section 8 (`main.tex:835-836, 843`): for any Fermat prime `F_n` (`n ≥ 1`), there
exists a permutation `σ` of `Fin (2^n) → Bool` whose wire `1` computes the QNR indicator and whose
wire `0` (the parity bit) is left unchanged. -/
theorem exists_perm_fixing_lsb_of_fermat_qnr {n : ℕ} (hn : 1 ≤ n) [Fact (fermatNumber n).Prime] :
    ∃ σ : Equiv.Perm (Fin (2 ^ n) → Bool),
      ∀ x,
        σ x ⟨0, Nat.two_pow_pos n⟩ = x ⟨0, Nat.two_pow_pos n⟩ ∧
        σ x ⟨1, by
          calc 1 < 2 ^ 1 := by norm_num
            _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn⟩ =
          qnrIndicator (fermatNumber n) (2 ^ n) x := by
  have hm2 : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hm1 : 1 ≤ 2 ^ n - 1 := by omega
  let m' := 2 ^ n - 1
  let splitBit (b : Bool) (u : Fin m' → Bool) : Fin (2 ^ n) → Bool := fun i ↦
    if h : i.val = 0 then b else u ⟨i.val - 1, by omega⟩
  let tail (x : Fin (2 ^ n) → Bool) : Fin m' → Bool := fun j ↦ x ⟨j.val + 1, by omega⟩
  have htail_split : ∀ b u, tail (splitBit b u) = u := by
    intro b u; funext j; simp [tail, splitBit]
  have hhead_split : ∀ b u, splitBit b u ⟨0, Nat.two_pow_pos n⟩ = b := by
    intro b u; simp [splitBit]
  have hrec : ∀ x, splitBit (x ⟨0, Nat.two_pow_pos n⟩) (tail x) = x := by
    intro x; funext i
    by_cases hi : i.val = 0
    · have hi0 : i = ⟨0, Nat.two_pow_pos n⟩ := Fin.ext hi
      subst hi0; simp [splitBit]
    · simp only [splitBit, tail, hi, ↓reduceDIte]
      have hidx : (⟨i.val - 1 + 1, by omega⟩ : Fin (2 ^ n)) = i := by
        apply Fin.ext; dsimp; omega
      rw [hidx]
  have hsplit_inj : ∀ b : Bool,
      ∀ u₁ u₂ : Fin m' → Bool, splitBit b u₁ = splitBit b u₂ → u₁ = u₂ := by
    intro b u₁ u₂ heq
    have := congrArg tail heq
    simpa [htail_split] using this
  have hbal_b : ∀ b : Bool,
      (Finset.univ.filter fun u : Fin m' → Bool ↦
        qnrIndicator (fermatNumber n) (2 ^ n) (splitBit b u) = true).card = 2 ^ (m' - 1) := by
    intro b
    have hcount :
        (Finset.univ.filter fun u : Fin m' → Bool ↦
          qnrIndicator (fermatNumber n) (2 ^ n) (splitBit b u) = true).card =
        (Finset.univ.filter fun x : Fin (2 ^ n) → Bool ↦
          qnrIndicator (fermatNumber n) (2 ^ n) x = true ∧ lowBit x = b).card := by
      refine Finset.card_bij (fun u _ ↦ splitBit b u) ?_ ?_ ?_
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        rw [lowBit_of_pos (Nat.two_pow_pos n)]
        exact ⟨hu, hhead_split b u⟩
      · intro u₁ _ u₂ _ heq; exact hsplit_inj b u₁ u₂ heq
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hxb : x ⟨0, Nat.two_pow_pos n⟩ = b := by
          rw [← lowBit_of_pos (Nat.two_pow_pos n) x]; exact hx.2
        refine ⟨tail x, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← hxb, hrec x]; exact hx.1
        · rw [← hxb, hrec x]
    rw [hcount]
    have hp4 := fermatNumber_mod_four_eq_one hn
    have hge : fermatNumber n - 1 ≤ 2 ^ (2 ^ n) := (fermatNumber_sub_one n).le
    cases b
    · rw [card_even_qnr_bits hp4 (Nat.two_pow_pos n) hge, fermatNumber_sub_one]
      have hdiv : 2 ^ (2 ^ n) / 4 = 2 ^ (2 ^ n - 2) := by
        conv_lhs => rw [show 2 ^ n = (2 ^ n - 2) + 2 by omega, pow_add]
        norm_num
      rw [hdiv]
      congr 1
    · rw [card_odd_qnr_bits hp4 (Nat.two_pow_pos n) hge, fermatNumber_sub_one]
      have hdiv : 2 ^ (2 ^ n) / 4 = 2 ^ (2 ^ n - 2) := by
        conv_lhs => rw [show 2 ^ n = (2 ^ n - 2) + 2 by omega, pow_add]
        norm_num
      rw [hdiv]
      congr 1
  obtain ⟨σF, hσF⟩ := exists_perm_of_balanced hm1
    (fun u ↦ qnrIndicator (fermatNumber n) (2 ^ n) (splitBit false u)) (hbal_b false)
  obtain ⟨σT, hσT⟩ := exists_perm_of_balanced hm1
    (fun u ↦ qnrIndicator (fermatNumber n) (2 ^ n) (splitBit true u)) (hbal_b true)
  let toFun (x : Fin (2 ^ n) → Bool) : Fin (2 ^ n) → Bool :=
    let b := x ⟨0, Nat.two_pow_pos n⟩
    splitBit b (if b then σT (tail x) else σF (tail x))
  let invFun (y : Fin (2 ^ n) → Bool) : Fin (2 ^ n) → Bool :=
    let b := y ⟨0, Nat.two_pow_pos n⟩
    splitBit b (if b then σT.symm (tail y) else σF.symm (tail y))
  refine ⟨⟨toFun, invFun, ?_, ?_⟩, fun x ↦ ?_⟩
  · intro x
    simp only [invFun, toFun, hhead_split, htail_split]
    cases hb : x ⟨0, Nat.two_pow_pos n⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, Equiv.symm_apply_apply]
      rw [← hb]; exact hrec x
    · simp only [↓reduceIte, Equiv.symm_apply_apply]
      rw [← hb]; exact hrec x
  · intro y
    simp only [toFun, invFun, hhead_split, htail_split]
    cases hb : y ⟨0, Nat.two_pow_pos n⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, Equiv.apply_symm_apply]
      rw [← hb]; exact hrec y
    · simp only [↓reduceIte, Equiv.apply_symm_apply]
      rw [← hb]; exact hrec y
  · constructor
    · change toFun x ⟨0, Nat.two_pow_pos n⟩ = x ⟨0, Nat.two_pow_pos n⟩
      exact hhead_split _ _
    · change toFun x ⟨1, _⟩ = _
      simp only [toFun, splitBit, show (1 : ℕ) ≠ 0 by norm_num, ↓reduceDIte]
      cases hb : x ⟨0, Nat.two_pow_pos n⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have h1 : (⟨1 - 1, by omega⟩ : Fin m') = ⟨0, hm1⟩ := rfl
        rw [h1, hσF]
        congr 1
        rw [← hb]; exact hrec x
      · simp only [↓reduceIte]
        have h1 : (⟨1 - 1, by omega⟩ : Fin m') = ⟨0, hm1⟩ := rfl
        rw [h1, hσT]
        congr 1
        rw [← hb]; exact hrec x

end Papers.arxiv_2110_09483
