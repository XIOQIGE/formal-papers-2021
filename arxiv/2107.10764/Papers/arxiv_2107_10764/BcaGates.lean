module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naixu Guo, Kosuke Mitarai, Keisuke Fujii,
   "Nonlinear transformation of complex amplitudes via quantum singular value transformation",
   arXiv:2107.10764, https://arxiv.org/abs/2107.10764. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_10764.MultiControlled
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block-Encoding of Amplitudes: Circuits `W`/`W'`, Reflection `G`, and Spectral Analysis

This module formalizes the core constructions and spectral analysis for Section 3.1
(`main.tex:153-235`) and Appendix A (`main.tex:485-542`) of Guo–Mitarai–Fujii (`arXiv:2107.10764`):

1. Register layout `(ad, da, B)` on `2 * n + 1` qubits (`adWire`, `daWire`, `bWire`, `bcaBits`,
   `bcaBitsEquiv`, `bcaKet`).
2. The state-encoding circuits `W` and `W'` (`bcaWCircuit`, Fig. 1, Appendix A.1, Eq.
   `\label{eq:op_W}`), using `1` call to `ctrl-U` and `≤ 15 * n + 5` elementary 1- and 2-qubit
   gates.
3. The reflection-product unitaries `G = W S_0 W† Z_B` and `G' = W' S_0 W'† Z_B` (`bcaGGate`,
   Fig. 2, Eq. `\label{eq:def_G}`), together with the 2D invariant subspace eigenvectors
   `|k⟩|Ψ_{k±}⟩` and eigenvalues `-x_k ± i √(1 - x_k^2)` (Appendix A.2, Eq.
   `\label{eq:eigenvector_G_overline}`).
4. The Hermitian operators `-(G + G†)/2` and `-(G' + G'†)/2` (`bcaHermOp`) with orthonormal
   eigenstates `|Ψ_k⟩ = W |k⟩|0^n⟩|0⟩` and `|Ψ'_k⟩ = W' |k⟩|0^n⟩|0⟩` and exact eigenvalues
   `x_k = Re(c_k)` and `y_k = Im(c_k)` for ALL `c_k` (including `x_k = ±1` and `y_k = ±1`).

## Main results

* `Papers.«arxiv-2107.10764».eval_bcaWGate_eq`: Eq. (`\label{eq:op_W}`) and primed variant.
* `Papers.«arxiv-2107.10764».bcaGGate_eigenvec_pm`: Appendix A.2 eigenvectors and eigenvalues of
  `G`.
* `Papers.«arxiv-2107.10764».bcaHermOp_eigenvec`: exact eigenstates `|Ψ_k⟩`, `|Ψ'_k⟩` with
  eigenvalues `Re(c_k)` and `Im(c_k)`.
-/

public section

namespace Papers.arxiv_2107_10764

open Cslib.Quantum Matrix Finset
open scoped Matrix.Norms.L2Operator

/-! ### Register Layout `(ad, da, B)` on `2 * n + 1` Qubits -/

/-- Address wire `ad_r` (`0 .. n - 1`) inside the `(2 * n + 1)`-qubit BCA register. -/
def adWire (n : ℕ) (r : Fin n) : Fin (2 * n + 1) := ⟨r.1, by omega⟩

/-- Data wire `da_r` (`n .. 2n - 1`) inside the `(2 * n + 1)`-qubit BCA register. -/
def daWire (n : ℕ) (r : Fin n) : Fin (2 * n + 1) := ⟨n + r.1, by omega⟩

/-- Ancilla qubit `B` (wire `2n`) inside the `(2 * n + 1)`-qubit BCA register. -/
def bWire (n : ℕ) : Fin (2 * n + 1) := ⟨2 * n, by omega⟩

@[simp] theorem adWire_val (n : ℕ) (r : Fin n) : (adWire n r).1 = r.1 := by rfl

@[simp] theorem daWire_val (n : ℕ) (r : Fin n) : (daWire n r).1 = n + r.1 := by rfl

@[simp] theorem bWire_val (n : ℕ) : (bWire n).1 = 2 * n := by rfl

theorem adWire_ne_bWire (n : ℕ) (r : Fin n) : adWire n r ≠ bWire n := by
  intro h; have := congrArg Fin.val h; simp at this; omega

theorem adWire_ne_daWire (n : ℕ) (r s : Fin n) : adWire n r ≠ daWire n s := by
  intro h; have := congrArg Fin.val h; simp at this; omega

theorem bWire_ne_daWire (n : ℕ) (r : Fin n) : bWire n ≠ daWire n r := by
  intro h; have := congrArg Fin.val h; simp at this; omega

/-- Assemble a `(2 * n + 1)`-qubit basis bitstring from `(ad, da, B)` components. -/
def bcaBits (n : ℕ) (kBits dBits : Fin n → Bool) (b : Bool) : Fin (2 * n + 1) → Bool :=
  fun i ↦
    if h1 : i.1 < n then kBits ⟨i.1, h1⟩
    else if h2 : i.1 < 2 * n then dBits ⟨i.1 - n, by omega⟩
    else b

/-- Equivalence decomposing a `(2 * n + 1)`-qubit bitstring into `(ad, da, B)`. -/
def bcaBitsEquiv (n : ℕ) :
    (Fin (2 * n + 1) → Bool) ≃ (Fin n → Bool) × (Fin n → Bool) × Bool where
  toFun z := (fun r ↦ z (adWire n r), fun r ↦ z (daWire n r), z (bWire n))
  invFun t := bcaBits n t.1 t.2.1 t.2.2
  left_inv z := by
    ext i
    simp only [bcaBits, adWire, daWire, bWire]
    split_ifs with h1 h2
    · rfl
    · congr 1; ext; dsimp; omega
    · congr 1; ext; dsimp; omega
  right_inv t := by
    rcases t with ⟨kB, dB, b⟩
    refine Prod.ext (funext fun r ↦ ?_) (Prod.ext (funext fun r ↦ ?_) ?_)
    · simp [bcaBits, adWire, r.2]
    · have h1 : ¬(n + r.1 < n) := by omega
      have h2 : n + r.1 < 2 * n := by omega
      simp only [bcaBits, daWire, h1, h2, ↓reduceDIte]
      congr 1; ext; dsimp; omega
    · have h1 : ¬(2 * n < n) := by omega
      simp [bcaBits, bWire, h1]

@[simp] theorem bcaBitsEquiv_bcaBits (n : ℕ) (kB dB : Fin n → Bool) (b : Bool) :
    bcaBitsEquiv n (bcaBits n kB dB b) = (kB, dB, b) :=
  (bcaBitsEquiv n).apply_symm_apply (kB, dB, b)

@[simp] theorem bcaBits_adWire (n : ℕ) (kB dB : Fin n → Bool) (b : Bool) (r : Fin n) :
    bcaBits n kB dB b (adWire n r) = kB r := by
  simp [bcaBits, adWire, r.2]

@[simp] theorem bcaBits_daWire (n : ℕ) (kB dB : Fin n → Bool) (b : Bool) (r : Fin n) :
    bcaBits n kB dB b (daWire n r) = dB r := by
  have h1 : ¬(n + r.1 < n) := by omega
  have h2 : n + r.1 < 2 * n := by omega
  simp only [bcaBits, daWire, h1, h2, ↓reduceDIte]
  congr 1; ext; dsimp; omega

@[simp] theorem bcaBits_bWire (n : ℕ) (kB dB : Fin n → Bool) (b : Bool) :
    bcaBits n kB dB b (bWire n) = b := by
  have h1 : ¬(2 * n < n) := by omega
  simp [bcaBits, bWire, h1]

/-- Product state `|kBits⟩_ad ⊗ ψ_da ⊗ |b⟩_B` in `Qubits (2 * n + 1)`. -/
noncomputable def bcaKet (n : ℕ) (kBits : Fin n → Bool) (ψ : Qubits n) (b : Bool) :
    Qubits (2 * n + 1) :=
  WithLp.toLp 2 fun z ↦
    if (bcaBitsEquiv n z).1 = kBits ∧ (bcaBitsEquiv n z).2.2 = b then
      ψ.ofLp (bcaBitsEquiv n z).2.1
    else 0

theorem bcaKet_apply (n : ℕ) (kBits : Fin n → Bool) (ψ : Qubits n) (b : Bool)
    (z : Fin (2 * n + 1) → Bool) :
    (bcaKet n kBits ψ b).ofLp z =
      if (bcaBitsEquiv n z).1 = kBits ∧ (bcaBitsEquiv n z).2.2 = b then
        ψ.ofLp (bcaBitsEquiv n z).2.1
      else 0 := by
  rfl

theorem bcaKet_ket (n : ℕ) (kBits dBits : Fin n → Bool) (b : Bool) :
    bcaKet n kBits (ket dBits) b = ket (bcaBits n kBits dBits b) := by
  ext z
  simp only [bcaKet_apply, ket_apply]
  by_cases hz : z = bcaBits n kBits dBits b
  · subst hz; simp
  · simp only [hz, ↓reduceIte]
    split_ifs with h1 h2
    · exfalso; apply hz; apply (bcaBitsEquiv n).injective
      rw [bcaBitsEquiv_bcaBits]
      exact Prod.ext h1.1 (Prod.ext h2 h1.2)
    · rfl
    · rfl

theorem bcaKet_zero (n : ℕ) (kBits : Fin n → Bool) (b : Bool) :
    bcaKet n kBits 0 b = 0 := by
  ext z; simp [bcaKet_apply]

theorem bcaKet_add (n : ℕ) (kBits : Fin n → Bool) (ψ₁ ψ₂ : Qubits n) (b : Bool) :
    bcaKet n kBits (ψ₁ + ψ₂) b = bcaKet n kBits ψ₁ b + bcaKet n kBits ψ₂ b := by
  ext z; simp only [bcaKet_apply, PiLp.add_apply]; split_ifs <;> simp

theorem bcaKet_sub (n : ℕ) (kBits : Fin n → Bool) (ψ₁ ψ₂ : Qubits n) (b : Bool) :
    bcaKet n kBits (ψ₁ - ψ₂) b = bcaKet n kBits ψ₁ b - bcaKet n kBits ψ₂ b := by
  ext z; simp only [bcaKet_apply, PiLp.sub_apply]; split_ifs <;> simp

theorem bcaKet_smul (n : ℕ) (kBits : Fin n → Bool) (c : ℂ) (ψ : Qubits n) (b : Bool) :
    bcaKet n kBits (c • ψ) b = c • bcaKet n kBits ψ b := by
  ext z; simp only [bcaKet_apply, PiLp.smul_apply, smul_eq_mul]; split_ifs <;> simp

theorem bcaKet_eq_sum_ket (n : ℕ) (kBits : Fin n → Bool) (ψ : Qubits n) (b : Bool) :
    bcaKet n kBits ψ b = ∑ d : Fin n → Bool, ψ.ofLp d • ket (bcaBits n kBits d b) := by
  have hsum : ∀ (s : Finset (Fin n → Bool)) (f : (Fin n → Bool) → Qubits n),
      bcaKet n kBits (∑ d ∈ s, f d) b = ∑ d ∈ s, bcaKet n kBits (f d) b := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty => simp [bcaKet_zero]
    | insert a s ha ih => simp [Finset.sum_insert ha, bcaKet_add, ih]
  conv_lhs => rw [← sum_smul_ket ψ]
  rw [hsum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [bcaKet_smul, bcaKet_ket]

theorem inner_bcaKet (n : ℕ) (k₁ k₂ : Fin n → Bool) (ψ₁ ψ₂ : Qubits n) (b₁ b₂ : Bool) :
    inner ℂ (bcaKet n k₁ ψ₁ b₁) (bcaKet n k₂ ψ₂ b₂) =
      if k₁ = k₂ ∧ b₁ = b₂ then inner ℂ ψ₁ ψ₂ else 0 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, bcaKet_apply]
  rw [← (bcaBitsEquiv n).symm.sum_comp, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply]
  by_cases hkb : k₁ = k₂ ∧ b₁ = b₂
  · rcases hkb with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    rw [Finset.sum_eq_single k₁]
    · simp only [true_and]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [Finset.sum_eq_single b₁]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    · intro k _ hk
      refine Finset.sum_eq_zero fun d _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      simp [hk]
    · simp
  · simp only [hkb, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun d _ ↦
      Finset.sum_eq_zero fun b _ ↦ ?_
    split_ifs with h1 h2
    · exact absurd ⟨h2.1.symm.trans h1.1, h2.2.symm.trans h1.2⟩ hkb
    · simp
    · simp
    · simp

theorem eval_place_pauliZ_ket {m : ℕ} (w : Fin m) (x : Fin m → Bool) :
    unitaryEquiv (place (wire1 w) Gate.pauliZ) (ket x) =
      (if x w then (-1 : ℂ) else 1) • ket x := by
  have hZ : Gate.pauliZ = diagGate (fun z : Fin 1 → Bool ↦ if z 0 then (-1 : ℂ) else 1)
      (fun z ↦ by cases z 0 <;> simp) := by
    apply Subtype.ext; ext y x
    rw [Gate.pauliZ_apply, diagGate_apply]
    have heq : y = x ↔ y 0 = x 0 :=
      ⟨fun h ↦ h ▸ rfl, fun h ↦ funext fun i ↦ by rwa [Subsingleton.elim i 0]⟩
    by_cases h : y = x
    · subst h; simp
    · simp [h, heq.not.mp h]
  rw [hZ]
  simpa [Function.comp_def] using eval_place_diagGate_ket (wire1 w)
    (fun z : Fin 1 → Bool ↦ if z 0 then (-1 : ℂ) else 1) (fun z ↦ by cases z 0 <;> simp) x

theorem star_place_pauliZ {m : ℕ} (w : Fin m) :
    star (place (wire1 w) Gate.pauliZ) = place (wire1 w) Gate.pauliZ := by
  have hsq : place (wire1 w) Gate.pauliZ * place (wire1 w) Gate.pauliZ = 1 := by
    apply Subtype.ext
    have hkk : ∀ z : Fin m → Bool,
        unitaryEquiv (place (wire1 w) Gate.pauliZ * place (wire1 w) Gate.pauliZ) (ket z) =
          ket z := fun z ↦ by
      rw [unitaryEquiv_mul, eval_place_pauliZ_ket, map_smul, eval_place_pauliZ_ket, smul_smul]
      split_ifs <;> simp
    ext y z
    have h := congrFun (congrArg WithLp.ofLp (hkk z)) y
    simpa [unitaryEquiv_apply, mulVec, dotProduct, ket_apply, Matrix.one_apply] using h
  calc star (place (wire1 w) Gate.pauliZ)
      = star (place (wire1 w) Gate.pauliZ) *
          (place (wire1 w) Gate.pauliZ * place (wire1 w) Gate.pauliZ) := by rw [hsq, mul_one]
    _ = (star (place (wire1 w) Gate.pauliZ) * place (wire1 w) Gate.pauliZ) *
          place (wire1 w) Gate.pauliZ := by rw [mul_assoc]
    _ = place (wire1 w) Gate.pauliZ := by rw [Unitary.star_mul_self, one_mul]

private theorem eval_pauliZ_bcaKet (n : ℕ) (kB : Fin n → Bool) (ψ : Qubits n) (b : Bool) :
    unitaryEquiv (place (wire1 (bWire n)) Gate.pauliZ) (bcaKet n kB ψ b) =
      (if b then (-1 : ℂ) else 1) • bcaKet n kB ψ b := by
  rw [bcaKet_eq_sum_ket, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [map_smul, eval_place_pauliZ_ket, bcaBits_bWire, smul_comm]

/-! ### Construction of `W` and `W'` (Fig. 1, Appendix A.1, Eq. `\label{eq:op_W}`) -/

/-- Embedding of `(B, da_0, …, da_{n-1})` for `1`-controlled `U` inside `2 * n + 1` qubits. -/
def bcaCtrlUWires (n : ℕ) : Fin (n + 1) ↪ Fin (2 * n + 1) where
  toFun := Fin.cases (bWire n) (daWire n)
  inj' x y hxy := by
    revert hxy
    refine Fin.cases ?_ (fun i ↦ ?_) x
    · refine Fin.cases (fun _ ↦ rfl) (fun j h ↦ ?_) y
      simp only [Fin.cases_zero, Fin.cases_succ] at h
      exact absurd h (bWire_ne_daWire n j)
    · refine Fin.cases (fun h ↦ ?_) (fun j h ↦ ?_) y
      · simp only [Fin.cases_zero, Fin.cases_succ] at h
        exact absurd h.symm (bWire_ne_daWire n i)
      · simp only [Fin.cases_succ] at h
        have hv := congrArg Fin.val h
        simp only [daWire_val] at hv
        exact congrArg Fin.succ (Fin.ext (by omega))

@[simp] theorem bcaCtrlUWires_zero (n : ℕ) : bcaCtrlUWires n 0 = bWire n := by
  change Fin.cases (bWire n) (daWire n) 0 = bWire n
  rfl

@[simp] theorem bcaCtrlUWires_succ (n : ℕ) (i : Fin n) :
    bcaCtrlUWires n i.succ = daWire n i := by
  change Fin.cases (bWire n) (daWire n) i.succ = daWire n i
  rfl

/-- Sequence of `n` Toffoli gates `(ad_r, B → da_r)` compiled into elementary 1- and 2-qubit
gates (`15 * n` elementary gates, `0` oracle calls, `0` ancillas). -/
noncomputable def bcaToffoliCopyCircuit (n : ℕ) : OracleCircuit n (2 * n + 1) :=
  (List.finRange n).flatMap fun r ↦
    toffoliOracleCircuit (k := n) (adWire n r) (bWire n) (daWire n r)
      (adWire_ne_bWire n r) (adWire_ne_daWire n r r) (bWire_ne_daWire n r)

/-- Explicit `OracleCircuit` implementing `W` (`withS = false`) and `W'` (`withS = true`) of
Fig. 1 / Appendix A.1 on `2 * n + 1` qubits, using `0` direct oracle calls, `1` `ctrl-U` call,
and `≤ 15 * n + 5` elementary 1- and 2-qubit gates. -/
noncomputable def bcaWCircuit (n : ℕ) (withS : Bool) : OracleCircuit n (2 * n + 1) :=
  [elemGate1 Gate.hadamard (bWire n),
   elemGate1 Gate.not (bWire n),
   .ctrlOracle false (bcaCtrlUWires n),
   elemGate1 Gate.not (bWire n)] ++
  bcaToffoliCopyCircuit n ++
  (if withS then [elemGate1 gateS (bWire n)] else []) ++
  [elemGate1 Gate.hadamard (bWire n)]

/-- Unitary `W` (`withS = false`) or `W'` (`withS = true`) on `2 * n + 1` qubits. -/
noncomputable def bcaWGate (n : ℕ) (U : Gate n) (withS : Bool) : Gate (2 * n + 1) :=
  Circuit.matrix (OracleCircuit.toCircuit U (bcaWCircuit n withS))

/-- `bcaWCircuit` has matrix equal to `bcaWGate`. -/
theorem matrix_bcaWCircuit (n : ℕ) (U : Gate n) (withS : Bool) :
    (OracleCircuit.toCircuit U (bcaWCircuit n withS)).matrix = bcaWGate n U withS := by
  rfl

/-- Factorization of `bcaWGate` separating the final `H_B` and optional `S_B` from the shared
`ctrl-U` + Toffoli-copy prefix. -/
theorem bcaWGate_decomp (n : ℕ) (U : Gate n) (withS : Bool) :
    bcaWGate n U withS =
      place (wire1 (bWire n)) Gate.hadamard *
      (if withS then place (wire1 (bWire n)) gateS else 1) *
      (OracleCircuit.toCircuit U
        ([elemGate1 Gate.hadamard (bWire n),
          elemGate1 Gate.not (bWire n),
          .ctrlOracle false (bcaCtrlUWires n),
          elemGate1 Gate.not (bWire n)] ++ bcaToffoliCopyCircuit n)).matrix := by
  cases withS <;>
    simp [bcaWGate, bcaWCircuit, OracleCircuit.toCircuit_append, Circuit.matrix_append,
      PlacedGate.matrix, mul_assoc]

/-- `bcaToffoliCopyCircuit` uses `15 * n` elementary gates. -/
@[simp] theorem elemCount_bcaToffoliCopyCircuit (n : ℕ) :
    OracleCircuit.elemCount (bcaToffoliCopyCircuit n) = 15 * n := by
  have haux : ∀ l : List (Fin n),
      OracleCircuit.elemCount (l.flatMap fun r ↦
        toffoliOracleCircuit (k := n) (adWire n r) (bWire n) (daWire n r)
          (adWire_ne_bWire n r) (adWire_ne_daWire n r r) (bWire_ne_daWire n r)) =
      15 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons r rs ih =>
      simp only [List.flatMap_cons, OracleCircuit.elemCount_append,
        elemCount_toffoliOracleCircuit, ih, List.length_cons]
      ring
  simpa [bcaToffoliCopyCircuit, List.length_finRange] using haux (List.finRange n)

/-- `bcaToffoliCopyCircuit` uses zero direct oracle calls. -/
@[simp] theorem oracleCount_bcaToffoliCopyCircuit (n : ℕ) :
    OracleCircuit.oracleCount (bcaToffoliCopyCircuit n) = 0 := by
  have haux : ∀ l : List (Fin n),
      OracleCircuit.oracleCount (l.flatMap fun r ↦
        toffoliOracleCircuit (k := n) (adWire n r) (bWire n) (daWire n r)
          (adWire_ne_bWire n r) (adWire_ne_daWire n r r) (bWire_ne_daWire n r)) = 0 := by
    intro l; induction l with
    | nil => simp
    | cons r rs ih =>
      simp only [List.flatMap_cons, OracleCircuit.oracleCount_append,
        oracleCount_toffoliOracleCircuit, ih]
  exact haux _

/-- `bcaToffoliCopyCircuit` uses zero controlled oracle calls. -/
@[simp] theorem ctrlOracleCount_bcaToffoliCopyCircuit (n : ℕ) :
    OracleCircuit.ctrlOracleCount (bcaToffoliCopyCircuit n) = 0 := by
  have haux : ∀ l : List (Fin n),
      OracleCircuit.ctrlOracleCount (l.flatMap fun r ↦
        toffoliOracleCircuit (k := n) (adWire n r) (bWire n) (daWire n r)
          (adWire_ne_bWire n r) (adWire_ne_daWire n r r) (bWire_ne_daWire n r)) = 0 := by
    intro l; induction l with
    | nil => simp
    | cons r rs ih =>
      simp only [List.flatMap_cons, OracleCircuit.ctrlOracleCount_append,
        ctrlOracleCount_toffoliOracleCircuit, ih]
  exact haux _

/-- Elementary gate count of `bcaWCircuit`: `≤ 15 * n + 5`. -/
theorem elemCount_bcaWCircuit (n : ℕ) (withS : Bool) :
    OracleCircuit.elemCount (bcaWCircuit n withS) ≤ 15 * n + 5 := by
  have htof : OracleCircuit.elemCount (bcaToffoliCopyCircuit n) = 15 * n := by
    have haux : ∀ l : List (Fin n),
        OracleCircuit.elemCount (l.flatMap fun r ↦
          toffoliOracleCircuit (k := n) (adWire n r) (bWire n) (daWire n r)
            (adWire_ne_bWire n r) (adWire_ne_daWire n r r) (bWire_ne_daWire n r)) =
        15 * l.length := by
      intro l
      induction l with
      | nil => simp
      | cons r rs ih =>
        simp only [List.flatMap_cons, OracleCircuit.elemCount_append,
          elemCount_toffoliOracleCircuit, ih, List.length_cons]
        ring
    simpa [bcaToffoliCopyCircuit, List.length_finRange] using haux (List.finRange n)
  unfold bcaWCircuit
  simp only [OracleCircuit.elemCount_append, elemCount_cons_elemGate1,
    OracleCircuit.elemCount_cons_ctrlOracle, OracleCircuit.elemCount_nil, htof]
  cases withS <;> simp <;> omega

/-- `bcaWCircuit` uses zero direct oracle calls. -/
@[simp] theorem oracleCount_bcaWCircuit (n : ℕ) (withS : Bool) :
    OracleCircuit.oracleCount (bcaWCircuit n withS) = 0 := by
  have htof : OracleCircuit.oracleCount (bcaToffoliCopyCircuit n) = 0 := by
    have haux : ∀ l : List (Fin n),
        OracleCircuit.oracleCount (l.flatMap fun r ↦
          toffoliOracleCircuit (k := n) (adWire n r) (bWire n) (daWire n r)
            (adWire_ne_bWire n r) (adWire_ne_daWire n r r) (bWire_ne_daWire n r)) = 0 := by
      intro l; induction l with
      | nil => simp
      | cons r rs ih =>
        simp only [List.flatMap_cons, OracleCircuit.oracleCount_append,
          oracleCount_toffoliOracleCircuit, ih]
    exact haux _
  unfold bcaWCircuit
  cases withS <;> simp [htof]

/-- `bcaWCircuit` uses exact `1` controlled oracle call (`ctrl-U`). -/
@[simp] theorem ctrlOracleCount_bcaWCircuit (n : ℕ) (withS : Bool) :
    OracleCircuit.ctrlOracleCount (bcaWCircuit n withS) = 1 := by
  have htof : OracleCircuit.ctrlOracleCount (bcaToffoliCopyCircuit n) = 0 := by
    have haux : ∀ l : List (Fin n),
        OracleCircuit.ctrlOracleCount (l.flatMap fun r ↦
          toffoliOracleCircuit (k := n) (adWire n r) (bWire n) (daWire n r)
            (adWire_ne_bWire n r) (adWire_ne_daWire n r r) (bWire_ne_daWire n r)) = 0 := by
      intro l; induction l with
      | nil => simp
      | cons r rs ih =>
        simp only [List.flatMap_cons, OracleCircuit.ctrlOracleCount_append,
          ctrlOracleCount_toffoliOracleCircuit, ih]
    exact haux _
  unfold bcaWCircuit
  cases withS <;> simp [htof]

/-- Basis eigenstate `|Ψ_k⟩ = W |k⟩_ad |0^n⟩_da |0⟩_B` (`withS = false`) or
`|Ψ'_k⟩ = W' |k⟩_ad |0^n⟩_da |0⟩_B` (`withS = true`). -/
noncomputable def bcaPsiState (n : ℕ) (U : Gate n) (withS : Bool) (kBits : Fin n → Bool) :
    Qubits (2 * n + 1) :=
  unitaryEquiv (bcaWGate n U withS) (ket (bcaBits n kBits (zeroBits n) false))

/-- Unfolding formula for `bcaPsiState`. -/
theorem bcaPsiState_eq (n : ℕ) (U : Gate n) (withS : Bool) (kBits : Fin n → Bool) :
    bcaPsiState n U withS kBits =
      unitaryEquiv (bcaWGate n U withS) (ket (bcaBits n kBits (zeroBits n) false)) := by rfl

theorem eval_bcaToffoliCopy_ket (n : ℕ) (U : Gate n) (kB dB : Fin n → Bool) (b : Bool) :
    (OracleCircuit.toCircuit U (bcaToffoliCopyCircuit n)).eval (ket (bcaBits n kB dB b)) =
      ket (bcaBits n kB (fun r ↦ dB r ^^ (kB r && b)) b) := by
  have haux : ∀ (l : List (Fin n)), l.Nodup →
      ∀ (d0 : Fin n → Bool),
      (OracleCircuit.toCircuit U (l.flatMap fun r ↦
        toffoliOracleCircuit (k := n) (adWire n r) (bWire n) (daWire n r)
          (adWire_ne_bWire n r) (adWire_ne_daWire n r r) (bWire_ne_daWire n r))).eval
        (ket (bcaBits n kB d0 b)) =
      ket (bcaBits n kB (fun r ↦ if r ∈ l then d0 r ^^ (kB r && b) else d0 r) b) := by
    intro l
    induction l with
    | nil => intro _ d0; simp
    | cons r₀ rs ih =>
      intro hnd d0
      obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
      simp only [List.flatMap_cons, OracleCircuit.toCircuit_append, Circuit.eval_append]
      have h1 : (OracleCircuit.toCircuit U
          (toffoliOracleCircuit (k := n) (adWire n r₀) (bWire n) (daWire n r₀)
            (adWire_ne_bWire n r₀) (adWire_ne_daWire n r₀ r₀) (bWire_ne_daWire n r₀))).eval
          (ket (bcaBits n kB d0 b)) =
          ket (bcaBits n kB (Function.update d0 r₀ (d0 r₀ ^^ (kB r₀ && b))) b) := by
        rw [Circuit.eval, matrix_toffoliOracleCircuit, eval_place_toffoli_ket,
          bcaBits_adWire, bcaBits_bWire, bcaBits_daWire]
        congr 1
        apply (bcaBitsEquiv n).injective
        rw [bcaBitsEquiv_bcaBits]
        refine Prod.ext (funext fun r ↦ ?_) (Prod.ext (funext fun r ↦ ?_) ?_)
        · simp [bcaBitsEquiv, Function.update, adWire_ne_daWire]
        · by_cases hr : r = r₀
          · subst hr; simp [bcaBitsEquiv]
          · have hne : daWire n r ≠ daWire n r₀ := fun h ↦
              hr (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
            simp [bcaBitsEquiv, Function.update, hr, hne]
        · simp [bcaBitsEquiv, Function.update, bWire_ne_daWire]
      rw [h1, ih hnd']
      congr 2; ext r
      by_cases hr : r = r₀
      · subst hr; simp [hnot]
      · simp [hr, Function.update]
  have h := haux (List.finRange n) (List.nodup_finRange n) dB
  simpa [bcaToffoliCopyCircuit, List.mem_finRange] using h

private theorem eval_ctrlU_bcaKet (n : ℕ) (U : Gate n) (kB dB : Fin n → Bool) (b : Bool) :
    unitaryEquiv (place (bcaCtrlUWires n) (ctrl1Gate U)) (ket (bcaBits n kB dB b)) =
      if b then bcaKet n kB (unitaryEquiv U (ket dB)) true
      else ket (bcaBits n kB dB false) := by
  ext y
  rw [unitaryEquiv_apply, mulVec, dotProduct, Finset.sum_eq_single (bcaBits n kB dB b)]
  · simp only [ket_apply, ↓reduceIte, mul_one, place_apply, controlledGate_apply]
    have hcomp_x0 : (bcaBits n kB dB b ∘ bcaCtrlUWires n) 0 = b := by
      simp
    have hcomp_xs : (fun i : Fin n ↦ (bcaBits n kB dB b ∘ bcaCtrlUWires n) i.succ) = dB := by
      ext i; simp
    have hcomp_y0 : (y ∘ bcaCtrlUWires n) 0 = (bcaBitsEquiv n y).2.2 := rfl
    have hcomp_ys : (fun i : Fin n ↦ (y ∘ bcaCtrlUWires n) i.succ) = (bcaBitsEquiv n y).2.1 := rfl
    have hoff_iff : (∀ j : Fin (2 * n + 1),
        (¬∃ i : Fin (n + 1), bcaCtrlUWires n i = j) → y j = bcaBits n kB dB b j) ↔
        (bcaBitsEquiv n y).1 = kB := by
      constructor
      · intro h; ext r
        have hnot : ¬∃ i : Fin (n + 1), bcaCtrlUWires n i = adWire n r := by
          rintro ⟨i, hi⟩
          revert hi
          refine Fin.cases (fun h' ↦ ?_) (fun s h' ↦ ?_) i
          · rw [bcaCtrlUWires_zero] at h'; exact adWire_ne_bWire n r h'.symm
          · rw [bcaCtrlUWires_succ] at h'; exact adWire_ne_daWire n r s h'.symm
        simpa [bcaBitsEquiv] using h (adWire n r) hnot
      · intro hk j hj
        have hjlt : j.1 < n := by
          by_contra hge
          by_cases hlt2 : j.1 < 2 * n
          · exact hj ⟨Fin.succ ⟨j.1 - n, by omega⟩, by
              rw [bcaCtrlUWires_succ]; exact Fin.ext (by simp; omega)⟩
          · exact hj ⟨0, by rw [bcaCtrlUWires_zero]; exact Fin.ext (by simp; omega)⟩
        have hjeq : j = adWire n ⟨j.1, hjlt⟩ := rfl
        rw [hjeq, bcaBits_adWire]
        exact congrFun hk ⟨j.1, hjlt⟩
    rw [hcomp_x0, hcomp_xs, hcomp_y0, hcomp_ys]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, ket_apply]
      by_cases hy : y = bcaBits n kB dB false
      · subst hy
        simp
      · simp only [hy, ↓reduceIte]
        split_ifs with h1 h2 h3
        · exfalso; apply hy; apply (bcaBitsEquiv n).injective
          rw [bcaBitsEquiv_bcaBits]
          exact Prod.ext (hoff_iff.mp h1) (Prod.ext h3 h2)
        · rfl
        · rfl
        · rfl
    · simp only [↓reduceIte, bcaKet_apply, unitaryEquiv_apply, mulVec, dotProduct, ket_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
      by_cases hcond : (bcaBitsEquiv n y).1 = kB ∧ (bcaBitsEquiv n y).2.2 = true
      · simp only [eq_true (hoff_iff.mpr hcond.1), hcond.1, hcond.2, and_self, ↓reduceIte]
      · simp only [hcond, ↓reduceIte]
        split_ifs with h1 h2
        · exact absurd ⟨hoff_iff.mp h1, h2⟩ hcond
        · rfl
        · rfl
  · intro z _ hz; simp [ket_apply, hz]
  · simp

/-- **Eq. (`\label{eq:op_W}`, `main.tex:196-199`, Appendix A.1)**:
Exact action of `W` (`withS = false`) and `W'` (`withS = true`) on `|k⟩_ad |0^n⟩_da |0⟩_B`:
* `W |k, 0^n, 0⟩ = (1/2) (|k⟩ (|ψ⟩ + |k⟩) |0⟩ + |k⟩ (|ψ⟩ - |k⟩) |1⟩)`;
* `W' |k, 0^n, 0⟩ = (1/2) (|k⟩ (|ψ⟩ + i |k⟩) |0⟩ + |k⟩ (|ψ⟩ - i |k⟩) |1⟩)`. -/
theorem eval_bcaWGate_eq (n : ℕ) (U : Gate n) (withS : Bool) (kBits : Fin n → Bool) :
    bcaPsiState n U withS kBits =
      (1 / 2 : ℂ) •
        (bcaKet n kBits (preparedState U + (if withS then Complex.I else 1) • ket kBits) false +
         bcaKet n kBits (preparedState U - (if withS then Complex.I else 1) • ket kBits) true) := by
  unfold bcaPsiState bcaWGate
  change (OracleCircuit.toCircuit U (bcaWCircuit n withS)).eval
      (ket (bcaBits n kBits (zeroBits n) false)) = _
  unfold bcaWCircuit
  simp only [OracleCircuit.toCircuit_append, OracleCircuit.toCircuit_cons,
    OracleCircuit.toCircuit_nil, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil,
    toPlacedGate_elemGate1, OracleCircuit.toPlacedGate_ctrlOracle_false, PlacedGate.eval,
    PlacedGate.matrix]
  have hupd_b : ∀ (dB : Fin n → Bool) (b b' : Bool),
      Function.update (bcaBits n kBits dB b) (bWire n) b' = bcaBits n kBits dB b' := by
    intro dB b b'
    apply (bcaBitsEquiv n).injective
    rw [bcaBitsEquiv_bcaBits]
    refine Prod.ext (funext fun r ↦ ?_) (Prod.ext (funext fun r ↦ ?_) ?_)
    · simp [bcaBitsEquiv, Function.update, adWire_ne_bWire]
    · simp [bcaBitsEquiv, Function.update, (bWire_ne_daWire n r).symm]
    · simp [bcaBitsEquiv]
  -- Step 1: H_B
  rw [eval_place_hadamard_ket, bcaBits_bWire, hupd_b, hupd_b]
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
  -- Step 2: X_B
  rw [map_add, map_smul, map_smul, eval_place_not_ket, eval_place_not_ket,
    bcaBits_bWire, bcaBits_bWire, Bool.not_false, Bool.not_true, hupd_b, hupd_b]
  -- Step 3: ctrl-U
  rw [map_add, map_smul, map_smul, eval_ctrlU_bcaKet, eval_ctrlU_bcaKet]
  simp only [↓reduceIte, Bool.false_eq_true]
  -- Step 4: X_B
  have hX_bca : ∀ (ψ : Qubits n) (b : Bool),
      unitaryEquiv (place (wire1 (bWire n)) Gate.not) (bcaKet n kBits ψ b) =
        bcaKet n kBits ψ (!b) := by
    intro ψ b
    ext z
    have hinv := PlacedGate.eval_apply_of_involutive ⟨1, Gate.not, wire1 (bWire n)⟩
      (fun w ↦ by ext j; by_cases h : j = bWire n <;> simp [Function.update, h])
      (fun w ↦ eval_place_not_ket (bWire n) w) (bcaKet n kBits ψ b) z
    rw [show (unitaryEquiv (place (wire1 (bWire n)) Gate.not) (bcaKet n kBits ψ b)).ofLp z =
      (bcaKet n kBits ψ b).ofLp (Function.update z (bWire n) (!z (bWire n))) from hinv]
    simp only [bcaKet_apply]
    have h1 : (bcaBitsEquiv n (Function.update z (bWire n) (!z (bWire n)))).1 =
        (bcaBitsEquiv n z).1 := by
      ext r; simp [bcaBitsEquiv, Function.update, adWire_ne_bWire]
    have h2 : (bcaBitsEquiv n (Function.update z (bWire n) (!z (bWire n)))).2.1 =
        (bcaBitsEquiv n z).2.1 := by
      ext r; simp [bcaBitsEquiv, Function.update, (bWire_ne_daWire n r).symm]
    have h3 : (bcaBitsEquiv n (Function.update z (bWire n) (!z (bWire n)))).2.2 =
        !(bcaBitsEquiv n z).2.2 := by simp [bcaBitsEquiv]
    rw [h1, h2, h3]
    cases (bcaBitsEquiv n z).2.2 <;> cases b <;> simp
  rw [map_add, map_smul, map_smul, hX_bca, eval_place_not_ket, bcaBits_bWire, Bool.not_true,
    Bool.not_false, hupd_b]
  -- Step 5: bcaToffoliCopyCircuit
  have htof_false : (OracleCircuit.toCircuit U (bcaToffoliCopyCircuit n)).eval
      (bcaKet n kBits (unitaryEquiv U (ket (zeroBits n))) false) =
      bcaKet n kBits (preparedState U) false := by
    rw [← preparedState_eq U, bcaKet_eq_sum_ket, map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [map_smul, eval_bcaToffoliCopy_ket]
    simp
  rw [map_add, map_smul, map_smul, htof_false, eval_bcaToffoliCopy_ket]
  have hcopy_k : (fun r ↦ zeroBits n r ^^ (kBits r && true)) = kBits := by
    ext r; simp
  rw [hcopy_k]
  -- Step 6: optional S_B and Step 7: H_B
  have hS_bca : ∀ (ψ : Qubits n) (b : Bool),
      unitaryEquiv (place (wire1 (bWire n)) gateS) (bcaKet n kBits ψ b) =
        (if b then Complex.I else 1) • bcaKet n kBits ψ b := by
    intro ψ b
    rw [bcaKet_eq_sum_ket, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [map_smul, eval_place_gateS_ket, bcaBits_bWire, smul_comm]
  have hH_bca : ∀ (ψ : Qubits n) (b : Bool),
      unitaryEquiv (place (wire1 (bWire n)) Gate.hadamard) (bcaKet n kBits ψ b) =
        (((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) • bcaKet n kBits ψ false +
        ((if b then -1 else 1 : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) • bcaKet n kBits ψ true := by
    intro ψ b
    rw [bcaKet_eq_sum_ket n kBits ψ b, bcaKet_eq_sum_ket n kBits ψ false,
      bcaKet_eq_sum_ket n kBits ψ true, map_sum, Finset.smul_sum, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [map_smul, eval_place_hadamard_ket, bcaBits_bWire, hupd_b, hupd_b, smul_add,
      smul_comm (ψ.ofLp d), smul_comm (ψ.ofLp d)]
  have hsq2 : (((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    push_cast; ring
  have hket_eq : ket (bcaBits n kBits kBits true) = bcaKet n kBits (ket kBits) true :=
    (bcaKet_ket n kBits kBits true).symm
  rw [hket_eq]
  cases withS
  · simp only [Bool.false_eq_true, ↓reduceIte, OracleCircuit.toCircuit_nil, Circuit.eval_nil,
      one_smul, map_add, map_smul, hH_bca, bcaKet_add, bcaKet_sub]
    ext z
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination
      ((bcaKet n kBits (preparedState U) false).ofLp z +
        (bcaKet n kBits (ket kBits) false).ofLp z +
        (bcaKet n kBits (preparedState U) true).ofLp z -
        (bcaKet n kBits (ket kBits) true).ofLp z) * hsq2
  · simp only [↓reduceIte, OracleCircuit.toCircuit_cons, OracleCircuit.toCircuit_nil,
      toPlacedGate_elemGate1, Circuit.eval_cons, Circuit.eval_nil, PlacedGate.eval,
      PlacedGate.matrix, map_add, map_smul, hS_bca, Bool.false_eq_true, one_smul, hH_bca,
      bcaKet_add, bcaKet_sub, bcaKet_smul]
    ext z
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination
      ((bcaKet n kBits (preparedState U) false).ofLp z +
        Complex.I * (bcaKet n kBits (ket kBits) false).ofLp z +
        (bcaKet n kBits (preparedState U) true).ofLp z -
        Complex.I * (bcaKet n kBits (ket kBits) true).ofLp z) * hsq2

/-- Exact inner product `⟨Ψ_j | Z_B | Ψ_k⟩ = δ_{jk} x_k` (and `δ_{jk} y_k` for `W'`). -/
theorem inner_bcaPsiState_pauliZ (n : ℕ) (U : Gate n) (withS : Bool) (jBits kBits : Fin n → Bool) :
    inner ℂ (bcaPsiState n U withS jBits)
      (unitaryEquiv (place (wire1 (bWire n)) Gate.pauliZ) (bcaPsiState n U withS kBits)) =
      if jBits = kBits then
        ((if withS then ((preparedState U).ofLp kBits).im
          else ((preparedState U).ofLp kBits).re) : ℂ)
      else 0 := by
  rw [eval_bcaWGate_eq, eval_bcaWGate_eq, map_smul, map_add, eval_pauliZ_bcaKet,
    eval_pauliZ_bcaKet]
  simp only [Bool.false_eq_true, ↓reduceIte, one_smul, neg_one_smul]
  rw [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_add_right,
    inner_neg_right, inner_neg_right, inner_bcaKet, inner_bcaKet, inner_bcaKet, inner_bcaKet]
  simp only [Bool.false_eq_true, Bool.true_eq_false, and_false, and_true, ↓reduceIte,
    add_zero, zero_add, neg_zero]
  by_cases hjk : jBits = kBits
  · subst hjk
    simp only [↓reduceIte]
    set s : ℂ := if withS then Complex.I else 1
    have hnorm_diff :
        inner ℂ (preparedState U + s • ket jBits) (preparedState U + s • ket jBits) -
        inner ℂ (preparedState U - s • ket jBits) (preparedState U - s • ket jBits) =
        2 * (s * inner ℂ (preparedState U) (ket jBits) +
             star s * inner ℂ (ket jBits) (preparedState U)) := by
      rw [inner_add_left, inner_add_right, inner_add_right, inner_sub_left, inner_sub_right,
        inner_sub_right, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right]
      simp only [RCLike.star_def]
      ring
    rw [← sub_eq_add_neg, hnorm_diff]
    have hinner_kp : inner ℂ (ket jBits) (preparedState U) = (preparedState U).ofLp jBits := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, ket_apply]
      rw [Finset.sum_eq_single jBits]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    have hinner_pk : inner ℂ (preparedState U) (ket jBits) =
        star ((preparedState U).ofLp jBits) := by
      rw [← hinner_kp, ← inner_conj_symm]; rfl
    rw [hinner_kp, hinner_pk]
    have hc4 : (starRingEnd ℂ) (1 / 2 : ℂ) * (1 / 2 : ℂ) = (1 / 4 : ℂ) := by
      rw [map_div₀, map_one, map_ofNat]; norm_num
    rw [← mul_assoc, hc4]
    cases withS
    · simp only [s, Bool.false_eq_true, ↓reduceIte, one_mul, star_one, RCLike.star_def]
      have hre := Complex.add_conj ((preparedState U).ofLp jBits)
      push_cast at hre
      linear_combination (1 / 2 : ℂ) * hre
    · simp only [s, ↓reduceIte, RCLike.star_def, Complex.conj_I]
      have him := Complex.sub_conj ((preparedState U).ofLp jBits)
      push_cast at him
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination -(1 / 2 : ℂ) * Complex.I * him -
        ((preparedState U).ofLp jBits).im * hI2
  · simp [hjk]

/-! ### Reflection Operator `G`, Hermitian `-(G + G†)/2`, and Appendix A.2 Eigenvectors -/

/-- Conditional phase-shift reflection `S_0 = I_{ad} ⊗ (I_{da,B} - 2 |0^{n+1}⟩⟨0^{n+1}|_{da,B})`
on `2 * n + 1` qubits (`main.tex:201`). -/
noncomputable def bcaS0Gate (n : ℕ) : Gate (2 * n + 1) :=
  multiCtrlReflectGate (2 * n + 1)
    ((List.ofFn fun r : Fin n ↦ (daWire n r, false)) ++ [(bWire n, false)])

/-- Unfolding lemma for `bcaS0Gate`. -/
theorem bcaS0Gate_eq (n : ℕ) :
    bcaS0Gate n = multiCtrlReflectGate (2 * n + 1)
      ((List.ofFn fun r : Fin n ↦ (daWire n r, false)) ++ [(bWire n, false)]) := by
  rfl

/-- Reflection-product unitary `G = W S_0 W† Z_B` (`withS = false`) and `G' = W' S_0 W'† Z_B`
(`withS = true`) (Eq. `\label{eq:def_G}`, `main.tex:203-205`). -/
noncomputable def bcaGGate (n : ℕ) (U : Gate n) (withS : Bool) : Gate (2 * n + 1) :=
  bcaWGate n U withS * bcaS0Gate n * star (bcaWGate n U withS) *
    place (wire1 (bWire n)) Gate.pauliZ

/-- Unfolding lemma for `bcaGGate`. -/
theorem bcaGGate_eq (n : ℕ) (U : Gate n) (withS : Bool) :
    bcaGGate n U withS =
      bcaWGate n U withS * bcaS0Gate n * star (bcaWGate n U withS) *
        place (wire1 (bWire n)) Gate.pauliZ := by
  rfl

/-- Target Hermitian `(2 * n + 1)`-qubit operator `-(G + G†) / 2` (or `-(G' + G'†) / 2`)
block-encoded by `Gtilde` (`main.tex:226-229`). -/
noncomputable def bcaHermOp (n : ℕ) (U : Gate n) (withS : Bool) :
    Matrix (Fin (2 * n + 1) → Bool) (Fin (2 * n + 1) → Bool) ℂ :=
  (-(1 / 2 : ℂ)) • ((bcaGGate n U withS : Matrix _ _ ℂ) + (bcaGGate n U withS : Matrix _ _ ℂ)ᴴ)

/-- Unfolding lemma for `bcaHermOp`. -/
theorem bcaHermOp_eq (n : ℕ) (U : Gate n) (withS : Bool) :
    bcaHermOp n U withS =
      (-(1 / 2 : ℂ)) •
        ((bcaGGate n U withS : Matrix _ _ ℂ) + (bcaGGate n U withS : Matrix _ _ ℂ)ᴴ) := by
  rfl

/-- `bcaHermOp n U withS` is Hermitian. -/
theorem bcaHermOp_isHermitian (n : ℕ) (U : Gate n) (withS : Bool) :
    (bcaHermOp n U withS).IsHermitian := by
  unfold bcaHermOp Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose]
  have hcomm : (bcaGGate n U withS).1ᴴ + (bcaGGate n U withS).1 =
      (bcaGGate n U withS).1 + (bcaGGate n U withS).1ᴴ := add_comm _ _
  rw [hcomm]
  congr 1
  simp

/-- `bcaHermOp n U withS` is a contraction (`‖bcaHermOp n U withS‖ ≤ 1`). -/
theorem l2OpNorm_bcaHermOp_le_one (n : ℕ) (U : Gate n) (withS : Bool) :
    ‖bcaHermOp n U withS‖ ≤ 1 := by
  unfold bcaHermOp
  rw [norm_smul]
  have hn : ‖-(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [hn]
  have h1 : ‖(bcaGGate n U withS).1‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]; exact l2OpNorm_gate_le_one _
  have h2 : ‖(bcaGGate n U withS).1ᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]; exact h1
  have h3 := (norm_add_le (bcaGGate n U withS).1 (bcaGGate n U withS).1ᴴ).trans (add_le_add h1 h2)
  linarith

theorem eval_bcaS0Gate_ket (n : ℕ) (kB dB : Fin n → Bool) (b : Bool) :
    unitaryEquiv (bcaS0Gate n) (ket (bcaBits n kB dB b)) =
      (if dB = zeroBits n ∧ b = false then (-1 : ℂ) else 1) • ket (bcaBits n kB dB b) := by
  unfold bcaS0Gate
  rw [eval_multiCtrlReflectGate_ket]
  congr 1
  have hall : ((List.ofFn fun r : Fin n ↦ (daWire n r, false)) ++ [(bWire n, false)]).all
      (fun p ↦ bcaBits n kB dB b p.1 == p.2) = decide (dB = zeroBits n ∧ b = false) := by
    by_cases h : dB = zeroBits n ∧ b = false
    · rcases h with ⟨rfl, rfl⟩
      simp only [and_self, decide_true, List.all_eq_true, List.mem_append, List.mem_ofFn,
        List.mem_singleton]
      rintro p (⟨r, rfl⟩ | rfl)
      · simp
      · simp
    · simp only [h, decide_false]
      by_contra hne
      have ht : ((List.ofFn fun r : Fin n ↦ (daWire n r, false)) ++ [(bWire n, false)]).all
          (fun p ↦ bcaBits n kB dB b p.1 == p.2) = true := by
        cases h' : ((List.ofFn fun r : Fin n ↦ (daWire n r, false)) ++ [(bWire n, false)]).all
            (fun p ↦ bcaBits n kB dB b p.1 == p.2) <;> simp_all
      rw [List.all_eq_true] at ht
      apply h
      refine ⟨funext fun r ↦ ?_, ?_⟩
      · have hr := ht (daWire n r, false) (List.mem_append_left _ (List.mem_ofFn.mpr ⟨r, rfl⟩))
        simpa using hr
      · have hb := ht (bWire n, false) (List.mem_append_right _ (List.mem_singleton.mpr rfl))
        simpa using hb
  rw [hall]
  by_cases h : dB = zeroBits n ∧ b = false <;> simp [h]

theorem star_bcaS0Gate (n : ℕ) : star (bcaS0Gate n) = bcaS0Gate n := by
  have hsq : bcaS0Gate n * bcaS0Gate n = 1 := by
    apply Subtype.ext
    have hkk : ∀ z : Fin (2 * n + 1) → Bool,
        unitaryEquiv (bcaS0Gate n * bcaS0Gate n) (ket z) = ket z := fun z ↦ by
      have hz : z = bcaBits n (bcaBitsEquiv n z).1 (bcaBitsEquiv n z).2.1
          (bcaBitsEquiv n z).2.2 := ((bcaBitsEquiv n).symm_apply_apply z).symm
      rw [unitaryEquiv_mul, hz, eval_bcaS0Gate_ket, map_smul, eval_bcaS0Gate_ket, smul_smul]
      split_ifs <;> simp
    ext y z
    have h := congrFun (congrArg WithLp.ofLp (hkk z)) y
    simpa [unitaryEquiv_apply, mulVec, dotProduct, ket_apply, Matrix.one_apply] using h
  calc star (bcaS0Gate n) = star (bcaS0Gate n) * (bcaS0Gate n * bcaS0Gate n) := by rw [hsq, mul_one]
    _ = (star (bcaS0Gate n) * bcaS0Gate n) * bcaS0Gate n := by rw [mul_assoc]
    _ = bcaS0Gate n := by rw [Unitary.star_mul_self, one_mul]

private theorem eval_bcaS0Gate_eq_sub_proj (n : ℕ) (ψ : Qubits (2 * n + 1)) :
    unitaryEquiv (bcaS0Gate n) ψ =
      ψ - (2 : ℂ) • ∑ j : Fin n → Bool,
        inner ℂ (ket (bcaBits n j (zeroBits n) false)) ψ •
          ket (bcaBits n j (zeroBits n) false) := by
  have hinner : ∀ j : Fin n → Bool,
      inner ℂ (ket (bcaBits n j (zeroBits n) false)) ψ =
        ψ.ofLp (bcaBits n j (zeroBits n) false) := by
    intro j
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, ket_apply]
    rw [Finset.sum_eq_single (bcaBits n j (zeroBits n) false)]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  simp_rw [hinner]
  have hsum_lhs : unitaryEquiv (bcaS0Gate n) ψ =
      ∑ z : Fin (2 * n + 1) → Bool,
        (ψ.ofLp z * (if (bcaBitsEquiv n z).2.1 = zeroBits n ∧ (bcaBitsEquiv n z).2.2 = false
          then (-1 : ℂ) else 1)) • ket z := by
    conv_lhs => rw [← sum_smul_ket ψ]
    rw [map_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [map_smul]
    have hz : z = bcaBits n (bcaBitsEquiv n z).1 (bcaBitsEquiv n z).2.1
        (bcaBitsEquiv n z).2.2 := ((bcaBitsEquiv n).symm_apply_apply z).symm
    conv_lhs => rw [hz]
    rw [eval_bcaS0Gate_ket, ← hz, smul_smul]
  have hsum_rhs : ∑ j : Fin n → Bool,
      ψ.ofLp (bcaBits n j (zeroBits n) false) • ket (bcaBits n j (zeroBits n) false) =
      ∑ z : Fin (2 * n + 1) → Bool,
        (if (bcaBitsEquiv n z).2.1 = zeroBits n ∧ (bcaBitsEquiv n z).2.2 = false
          then ψ.ofLp z else 0) • ket z := by
    rw [← (bcaBitsEquiv n).symm.sum_comp, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    symm
    rw [Finset.sum_eq_single (zeroBits n)]
    · rw [Finset.sum_eq_single false]
      · simp only [Equiv.apply_symm_apply, and_self, ↓reduceIte]
        rfl
      · intro b _ hb; simp [bcaBitsEquiv, hb]
      · simp
    · intro d _ hd
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      simp [bcaBitsEquiv, hd]
    · simp
  rw [hsum_lhs, hsum_rhs]
  ext y
  rw [sum_smul_ket_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, sum_smul_ket_apply]
  by_cases h : (bcaBitsEquiv n y).2.1 = zeroBits n ∧ (bcaBitsEquiv n y).2.2 = false
  · simp [h]; ring
  · simp [h]

/-- Exact action of `W S_0 W†`: reflection `I - 2 ∑_j |Ψ_j⟩⟨Ψ_j|`. -/
theorem eval_W_S0_Wdag (n : ℕ) (U : Gate n) (withS : Bool) (ψ : Qubits (2 * n + 1)) :
    unitaryEquiv (bcaWGate n U withS * bcaS0Gate n * star (bcaWGate n U withS)) ψ =
      ψ - (2 : ℂ) • ∑ j : Fin n → Bool,
        inner ℂ (bcaPsiState n U withS j) ψ • bcaPsiState n U withS j := by
  rw [unitaryEquiv_mul, unitaryEquiv_mul, eval_bcaS0Gate_eq_sub_proj, map_sub, map_smul, map_sum,
    ← unitaryEquiv_mul, Unitary.mul_star_self, unitaryEquiv_one]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul]
  have hinner : inner ℂ (ket (bcaBits n j (zeroBits n) false))
      (unitaryEquiv (star (bcaWGate n U withS)) ψ) = inner ℂ (bcaPsiState n U withS j) ψ := by
    have h := (unitaryEquiv (bcaWGate n U withS)).inner_map_map
      (ket (bcaBits n j (zeroBits n) false)) (unitaryEquiv (star (bcaWGate n U withS)) ψ)
    rw [← unitaryEquiv_mul, Unitary.mul_star_self, unitaryEquiv_one] at h
    exact h.symm
  rw [hinner]
  rfl

/-- **Eq. (`\label{BCFA1}`, `\label{BCFA2}`, `main.tex:158-160`, `228-230`)**:
For every basis index `kBits : Fin n → Bool` (including boundary amplitudes `x_k = ±1` or
`y_k = ±1`), `|Ψ_k⟩ = W |k, 0^n, 0⟩` is a unit eigenvector of `-(G + G†)/2` with eigenvalue
`Re(⟨k | U | 0^n⟩)`, and `|Ψ'_k⟩ = W' |k, 0^n, 0⟩` is a unit eigenvector of `-(G' + G'†)/2` with
eigenvalue `Im(⟨k | U | 0^n⟩)`. -/
theorem bcaHermOp_eigenvec (n : ℕ) (U : Gate n) (withS : Bool) (kBits : Fin n → Bool) :
    bcaHermOp n U withS *ᵥ (bcaPsiState n U withS kBits).ofLp =
      ((if withS then ((preparedState U).ofLp kBits).im
        else ((preparedState U).ofLp kBits).re) : ℂ) •
      (bcaPsiState n U withS kBits).ofLp := by
  have hG : unitaryEquiv (bcaGGate n U withS) (bcaPsiState n U withS kBits) =
      unitaryEquiv (place (wire1 (bWire n)) Gate.pauliZ) (bcaPsiState n U withS kBits) -
      (2 : ℂ) • (((if withS then ((preparedState U).ofLp kBits).im
        else ((preparedState U).ofLp kBits).re) : ℂ) • bcaPsiState n U withS kBits) := by
    unfold bcaGGate
    rw [unitaryEquiv_mul, eval_W_S0_Wdag]
    congr 2
    rw [Finset.sum_eq_single kBits]
    · rw [inner_bcaPsiState_pauliZ]; simp
    · intro j _ hjk; rw [inner_bcaPsiState_pauliZ]; simp [hjk]
    · simp
  have hGdag : unitaryEquiv (star (bcaGGate n U withS)) (bcaPsiState n U withS kBits) =
      -unitaryEquiv (place (wire1 (bWire n)) Gate.pauliZ) (bcaPsiState n U withS kBits) := by
    have hstarG : star (bcaGGate n U withS) =
        place (wire1 (bWire n)) Gate.pauliZ *
          (bcaWGate n U withS * (bcaS0Gate n * star (bcaWGate n U withS))) := by
      unfold bcaGGate
      simp only [star_mul, star_star, star_place_pauliZ, star_bcaS0Gate]
    rw [hstarG, unitaryEquiv_mul, unitaryEquiv_mul, unitaryEquiv_mul, bcaPsiState]
    rw [← unitaryEquiv_mul (star (bcaWGate n U withS)) (bcaWGate n U withS),
      Unitary.star_mul_self, unitaryEquiv_one, eval_bcaS0Gate_ket]
    simp only [and_self, ↓reduceIte, neg_one_smul, map_neg]
  ext z
  have hadd := congrFun (congrArg WithLp.ofLp (congrArg (fun v ↦ (-(1 / 2 : ℂ)) • v)
    (congrArg₂ (· + ·) hG hGdag))) z
  simp only [bcaHermOp, Matrix.smul_mulVec, Matrix.add_mulVec, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul]
  simp only [unitaryEquiv_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose, PiLp.smul_apply,
    PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, smul_eq_mul] at hadd
  rw [hadd]
  ring

/-- The BCA eigenstates `|Ψ_k⟩` (`withS = false`) and `|Ψ'_k⟩` (`withS = true`) are orthonormal. -/
theorem orthonormal_bcaPsiState (n : ℕ) (U : Gate n) (withS : Bool) :
    Orthonormal ℂ (bcaPsiState n U withS) := by
  refine orthonormal_iff_ite.mpr fun j k ↦ ?_
  unfold bcaPsiState
  rw [(unitaryEquiv (bcaWGate n U withS)).inner_map_map]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, ket_apply]
  rw [Finset.sum_eq_single (bcaBits n j (zeroBits n) false)]
  · by_cases hjk : j = k
    · subst hjk; simp
    · have hne : bcaBits n j (zeroBits n) false ≠ bcaBits n k (zeroBits n) false := fun h ↦
        hjk (by have := congrArg (fun z ↦ (bcaBitsEquiv n z).1) h; simpa using this)
      simp [hjk, hne]
  · intro z _ hz; simp [hz]
  · simp

/-- **Appendix A.2 (`\label{app.op.G}`, Eq. `\label{eq:eigenvector_G_overline}`,
`main.tex:507-532`)**:
For any `kBits` with `|x_k| < 1` (so `α_k = √((1 + x_k)/2) > 0` and `β_k = √((1 - x_k)/2) > 0`),
the normalized states `|k⟩|Ψ_{k±}⟩ = (1/√2) (|k⟩|Ψ_{k0}⟩ ± i |k⟩|Ψ_{k1}⟩)` are unit eigenvectors
of `G` with eigenvalues `-x_k ± i √(1 - x_k^2)`. -/
theorem bcaGGate_eigenvec_pm (n : ℕ) (U : Gate n) (kBits : Fin n → Bool) (sgn : Bool)
    (hx : |((preparedState U).ofLp kBits).re| < 1) :
    let xk : ℝ := ((preparedState U).ofLp kBits).re
    let αk : ℝ := Real.sqrt ((1 + xk) / 2)
    let βk : ℝ := Real.sqrt ((1 - xk) / 2)
    let psi0 : Qubits (2 * n + 1) :=
      (((2 * αk)⁻¹ : ℝ) : ℂ) • bcaKet n kBits (preparedState U + ket kBits) false
    let psi1 : Qubits (2 * n + 1) :=
      (((2 * βk)⁻¹ : ℝ) : ℂ) • bcaKet n kBits (preparedState U - ket kBits) true
    let psiPM : Qubits (2 * n + 1) :=
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (psi0 + (if sgn then Complex.I else -Complex.I) • psi1)
    let ev : ℂ := ((-xk : ℝ) : ℂ) +
      (if sgn then Complex.I else -Complex.I) * (Real.sqrt (1 - xk ^ 2) : ℂ)
    ‖psiPM‖ = 1 ∧ unitaryEquiv (bcaGGate n U false) psiPM = ev • psiPM := by
  intro xk αk βk psi0 psi1 psiPM ev
  have h1p : 0 < 1 + xk := by linarith [(abs_lt.mp hx).1]
  have h1m : 0 < 1 - xk := by linarith [(abs_lt.mp hx).2]
  have hα_pos : 0 < αk := Real.sqrt_pos.mpr (by linarith)
  have hβ_pos : 0 < βk := Real.sqrt_pos.mpr (by linarith)
  have hα_sq : αk ^ 2 = (1 + xk) / 2 := Real.sq_sqrt (by linarith)
  have hβ_sq : βk ^ 2 = (1 - xk) / 2 := Real.sq_sqrt (by linarith)
  have h2αβ : 2 * αk * βk = Real.sqrt (1 - xk ^ 2) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * αk * βk)]
    congr 1
    calc (2 * αk * βk) ^ 2 = 4 * αk ^ 2 * βk ^ 2 := by ring
      _ = 4 * ((1 + xk) / 2) * ((1 - xk) / 2) := by rw [hα_sq, hβ_sq]
      _ = 1 - xk ^ 2 := by ring
  have hinner_kp : inner ℂ (ket kBits) (preparedState U) = (preparedState U).ofLp kBits := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, ket_apply]
    rw [Finset.sum_eq_single kBits]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  have hinner_pk : inner ℂ (preparedState U) (ket kBits) =
      star ((preparedState U).ofLp kBits) := by rw [← hinner_kp, ← inner_conj_symm]; rfl
  have hre_sum : inner ℂ (preparedState U) (ket kBits) + inner ℂ (ket kBits) (preparedState U) =
      (2 * xk : ℂ) := by
    rw [hinner_kp, hinner_pk, RCLike.star_def, add_comm, Complex.add_conj]
    push_cast; ring
  have hnorm0 : inner ℂ psi0 psi0 = 1 := by
    simp only [psi0, inner_smul_left, inner_smul_right, inner_bcaKet, and_self, ↓reduceIte,
      inner_add_left, inner_add_right, Complex.conj_ofReal]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, norm_preparedState, norm_ket]
    simp only [one_pow, RCLike.ofReal_one]
    have hsum : (1 : ℂ) + inner ℂ (ket kBits) (preparedState U) +
        (inner ℂ (preparedState U) (ket kBits) + 1) = 4 * (αk : ℂ) ^ 2 := by
      have hαc : (αk : ℂ) ^ 2 = (1 + (xk : ℂ)) / 2 := by exact_mod_cast hα_sq
      linear_combination hre_sum - 4 * hαc
    rw [hsum]
    have hαne : (αk : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hα_pos)
    push_cast; field_simp; ring
  have hnorm1 : inner ℂ psi1 psi1 = 1 := by
    simp only [psi1, inner_smul_left, inner_smul_right, inner_bcaKet, and_self, ↓reduceIte,
      inner_sub_left, inner_sub_right, Complex.conj_ofReal]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, norm_preparedState, norm_ket]
    simp only [one_pow, RCLike.ofReal_one]
    have hsum : (1 : ℂ) - inner ℂ (ket kBits) (preparedState U) -
        (inner ℂ (preparedState U) (ket kBits) - 1) = 4 * (βk : ℂ) ^ 2 := by
      have hβc : (βk : ℂ) ^ 2 = (1 - (xk : ℂ)) / 2 := by exact_mod_cast hβ_sq
      linear_combination -hre_sum - 4 * hβc
    rw [hsum]
    have hβne : (βk : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hβ_pos)
    push_cast; field_simp; ring
  have horth01 : inner ℂ psi0 psi1 = 0 := by
    simp only [psi0, psi1, inner_smul_left, inner_smul_right, inner_bcaKet, Bool.false_eq_true,
      and_false, ↓reduceIte, mul_zero]
  have horth10 : inner ℂ psi1 psi0 = 0 := by
    simp only [psi0, psi1, inner_smul_left, inner_smul_right, inner_bcaKet, Bool.true_eq_false,
      and_false, ↓reduceIte, mul_zero]
  have hpsi_decomp : bcaPsiState n U false kBits = (αk : ℂ) • psi0 + (βk : ℂ) • psi1 := by
    rw [eval_bcaWGate_eq]
    simp only [Bool.false_eq_true, ↓reduceIte, one_smul, psi0, psi1, smul_smul, smul_add]
    have hαne : αk ≠ 0 := ne_of_gt hα_pos
    have hβne : βk ≠ 0 := ne_of_gt hβ_pos
    have h1 : (αk : ℂ) * (((2 * αk)⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
      rw [← Complex.ofReal_mul, show αk * (2 * αk)⁻¹ = 1 / 2 by field_simp]
      norm_num
    have h2 : (βk : ℂ) * (((2 * βk)⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
      rw [← Complex.ofReal_mul, show βk * (2 * βk)⁻¹ = 1 / 2 by field_simp]
      norm_num
    rw [h1, h2]
  constructor
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← Complex.ofReal_inj]
    have hsq : ((‖psiPM‖ ^ 2 : ℝ) : ℂ) = inner ℂ psiPM psiPM := by
      rw [inner_self_eq_norm_sq_to_K]; simp [Complex.ofReal_pow]
    rw [hsq]
    simp only [psiPM, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
      hnorm0, hnorm1, horth01, horth10, mul_zero, add_zero, zero_add, Complex.conj_ofReal]
    have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; push_cast; ring
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    cases sgn
    · simp only [Bool.false_eq_true, ↓reduceIte, map_neg, Complex.conj_I, Complex.ofReal_one]
      linear_combination 2 * h2 - (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 * hI2
    · simp only [↓reduceIte, Complex.conj_I, Complex.ofReal_one]
      linear_combination 2 * h2 - (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 * hI2
  · have hZ0 : unitaryEquiv (place (wire1 (bWire n)) Gate.pauliZ) psi0 = psi0 := by
      simp only [psi0, map_smul, eval_pauliZ_bcaKet, Bool.false_eq_true, ↓reduceIte, one_smul]
    have hZ1 : unitaryEquiv (place (wire1 (bWire n)) Gate.pauliZ) psi1 = -psi1 := by
      simp only [psi1, map_smul, eval_pauliZ_bcaKet, ↓reduceIte, neg_one_smul, smul_neg]
    have hinner_j0 : ∀ j : Fin n → Bool,
        inner ℂ (bcaPsiState n U false j) psi0 = if j = kBits then (αk : ℂ) else 0 := by
      intro j
      by_cases hjk : j = kBits
      · subst hjk
        rw [hpsi_decomp, inner_add_left, inner_smul_left, hnorm0, inner_smul_left, horth10,
          Complex.conj_ofReal]
        simp
      · rw [eval_bcaWGate_eq]
        simp only [psi0, inner_smul_left, inner_smul_right, inner_add_left, inner_bcaKet, hjk,
          false_and, ↓reduceIte, mul_zero, add_zero]
    have hinner_j1 : ∀ j : Fin n → Bool,
        inner ℂ (bcaPsiState n U false j) psi1 = if j = kBits then (βk : ℂ) else 0 := by
      intro j
      by_cases hjk : j = kBits
      · subst hjk
        rw [hpsi_decomp, inner_add_left, inner_smul_left, horth01, inner_smul_left, hnorm1,
          Complex.conj_ofReal]
        simp
      · rw [eval_bcaWGate_eq]
        simp only [psi1, inner_smul_left, inner_smul_right, inner_add_left, inner_bcaKet, hjk,
          false_and, ↓reduceIte, mul_zero, add_zero]
    have hG0 : unitaryEquiv (bcaGGate n U false) psi0 =
        (1 - 2 * (αk : ℂ) ^ 2) • psi0 + (-(2 * (αk : ℂ) * (βk : ℂ))) • psi1 := by
      unfold bcaGGate
      rw [unitaryEquiv_mul, hZ0, eval_W_S0_Wdag]
      rw [Finset.sum_eq_single kBits]
      · simp only [hinner_j0 kBits, ↓reduceIte]
        rw [hpsi_decomp]
        ext z; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      · intro j _ hjk; simp [hinner_j0 j, hjk]
      · simp
    have hG1 : unitaryEquiv (bcaGGate n U false) psi1 =
        (2 * (αk : ℂ) * (βk : ℂ)) • psi0 + (-(1 - 2 * (βk : ℂ) ^ 2)) • psi1 := by
      unfold bcaGGate
      rw [unitaryEquiv_mul, hZ1, map_neg, eval_W_S0_Wdag]
      rw [Finset.sum_eq_single kBits]
      · simp only [hinner_j1 kBits, ↓reduceIte]
        rw [hpsi_decomp]
        ext z; simp only [PiLp.neg_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul]; ring
      · intro j _ hjk; simp [hinner_j1 j, hjk]
      · simp
    have hαc : (αk : ℂ) ^ 2 = (1 + (xk : ℂ)) / 2 := by exact_mod_cast hα_sq
    have hβc : (βk : ℂ) ^ 2 = (1 - (xk : ℂ)) / 2 := by exact_mod_cast hβ_sq
    have h2αβc : 2 * (αk : ℂ) * (βk : ℂ) = (Real.sqrt (1 - xk ^ 2) : ℂ) := by
      exact_mod_cast h2αβ
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    simp only [psiPM, map_smul, map_add, hG0, hG1, ev, Complex.ofReal_neg]
    ext z
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    cases sgn
    · simp only [Bool.false_eq_true, ↓reduceIte]
      linear_combination
        (-2 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * psi0.ofLp z) * hαc +
        (-2 * Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * psi1.ofLp z) * hβc +
        (-(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * psi1.ofLp z -
          Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * psi0.ofLp z) * h2αβc -
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (Real.sqrt (1 - xk ^ 2) : ℂ) * psi1.ofLp z * hI2
    · simp only [↓reduceIte]
      linear_combination
        (-2 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * psi0.ofLp z) * hαc +
        (2 * Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * psi1.ofLp z) * hβc +
        (-(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * psi1.ofLp z +
          Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * psi0.ofLp z) * h2αβc +
        (-(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (Real.sqrt (1 - xk ^ 2) : ℂ) * psi1.ofLp z) * hI2

end Papers.arxiv_2107_10764
