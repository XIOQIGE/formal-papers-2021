module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ciarán M. Gilligan-Lee, "Computation in a
   general physical setting", arXiv:2108.11454, https://arxiv.org/abs/2108.11454, DOI:
   https://doi.org/10.1088/1751-8121/ac2007. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_11454.BGPBounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Non-Free Affine Circuit Theory and Its Operational Properties

This module constructs the non-free generalised probabilistic theory `affineCircuitTheory` of
Section 4 (`main.tex:268-281`, Theorem 8 / Lee & Selby 2016) of Ciarán M. Gilligan-Lee,
*"Computation in a general physical setting"* (`arXiv:2108.11454`), establishes that it satisfies
causality (Definition 1) and tomographic locality for both states and transformations
(Definitions 2 and 3) while failing to be a free theory (`main.tex:272, 278`), and equips it with
a finite rational gate set `affineGateSet` used in `NonFreeTheorySim.lean` to prove
`BGP = AWPP`.

## Main definitions

* `Papers.arxiv_2108_11454.bitsEquiv`: big-endian equivalence `(Fin N → Bool) ≃ Fin (2 ^ N)`
  aligned with `finProdFinEquiv`.
* `Papers.arxiv_2108_11454.affineCircuitTheory`: the non-free tomographically local affine
  circuit theory (`TomographicallyLocalGPT`).
* `Papers.arxiv_2108_11454.affineGateSet`: finite 11-gate rational gate set (`prep0`, `prep1`,
  `prepCoin`, `prepFork`, `prepSignPair`, `NOT`, `CNOT`, `SWAP`, `Toffoli`, `discard`, `measZ`).

## Main results

* `Papers.arxiv_2108_11454.affineCircuitTheory_isCausal`: causality (Definition 1).
* `Papers.arxiv_2108_11454.affineCircuitTheory_stateLocal`: state tomographic locality
  (Definition 2).
* `Papers.arxiv_2108_11454.affineCircuitTheory_transfLocal`: transformation tomographic
  locality (Definition 3).
* `Papers.arxiv_2108_11454.affineCircuitTheory_nonFree`: `affineCircuitTheory` is not a free
  GPT (`¬ ∃ F : FreeGPT, F.toGPT = affineCircuitTheory.toGPT`).
-/

public section

namespace Papers.arxiv_2108_11454

open scoped BigOperators Matrix

/-! ### Part 1: Big-endian bitstring indexing aligned with `finProdFinEquiv` -/

/-- Big-endian bitstring concatenation `(xL, xR) ↦ xL ++ xR` on `Fin (L + R) → Bool`. -/
@[expose] def appendBits {L R : ℕ} (xL : Fin L → Bool) (xR : Fin R → Bool) :
    Fin (L + R) → Bool :=
  fun i => if h : i.val < L then xL ⟨i.val, h⟩ else xR ⟨i.val - L, by omega⟩

/-- Pointwise evaluation of `appendBits` on an index `i : Fin (L + R)`. -/
theorem appendBits_apply {L R : ℕ} (xL : Fin L → Bool) (xR : Fin R → Bool)
    (i : Fin (L + R)) :
    appendBits xL xR i =
      if h : i.val < L then xL ⟨i.val, h⟩ else xR ⟨i.val - L, by omega⟩ := rfl

/-- Left prefix projection of `appendBits`. -/
theorem appendBits_left {L R : ℕ} (xL : Fin L → Bool) (xR : Fin R → Bool)
    (i : Fin (L + R)) (hi : i.val < L) :
    appendBits xL xR i = xL ⟨i.val, hi⟩ := by
  simp [appendBits, hi]

/-- Right suffix projection of `appendBits`. -/
theorem appendBits_right {L R : ℕ} (xL : Fin L → Bool) (xR : Fin R → Bool)
    (i : Fin (L + R)) (hi : ¬ i.val < L) :
    appendBits xL xR i = xR ⟨i.val - L, by omega⟩ := by
  simp [appendBits, hi]

/-- Big-endian equivalence `(Fin N → Bool) ≃ Fin (2 ^ N)` where bit `0` is most significant,
compatible with `finProdFinEquiv` under system concatenation. -/
@[expose] def bitsEquiv : (N : ℕ) → (Fin N → Bool) ≃ Fin (2 ^ N)
  | 0 =>
    { toFun := fun _ => ⟨0, by norm_num⟩
      invFun := fun _ i => i.elim0
      left_inv := fun x => funext fun i => i.elim0
      right_inv := fun j => Fin.ext (by have hj := j.isLt; simp at hj; omega) }
  | N + 1 =>
    { toFun := fun x =>
        (finProdFinEquiv
          (⟨if x 0 then 1 else 0, by split_ifs <;> omega⟩,
            bitsEquiv N (fun i => x i.succ))).cast (pow_succ' 2 N).symm
      invFun := fun j =>
        let p := finProdFinEquiv.symm (j.cast (pow_succ' 2 N))
        Fin.cases (decide (p.1.val = 1)) ((bitsEquiv N).symm p.2)
      left_inv := fun x => by
        funext i
        dsimp only
        have hcast :
            ((finProdFinEquiv
              (⟨if x 0 then 1 else 0, by split_ifs <;> omega⟩,
                bitsEquiv N (fun k => x k.succ))).cast (pow_succ' 2 N).symm).cast
              (pow_succ' 2 N) =
            finProdFinEquiv
              (⟨if x 0 then 1 else 0, by split_ifs <;> omega⟩,
                bitsEquiv N (fun k => x k.succ)) := by
          ext; rfl
        rw [hcast, Equiv.symm_apply_apply]
        refine Fin.cases ?_ ?_ i
        · simp only [Fin.cases_zero]
          cases x 0 <;> rfl
        · intro k
          simp only [Fin.cases_succ, Equiv.symm_apply_apply]
      right_inv := fun j => by
        dsimp only
        set p := finProdFinEquiv.symm (j.cast (pow_succ' 2 N))
        have hp1 : (⟨if decide (p.1.val = 1) then 1 else 0, by split_ifs <;> omega⟩ : Fin 2) =
            p.1 := by
          ext
          have hlt := p.1.isLt
          by_cases h1 : p.1.val = 1
          · simp [h1]
          · simp [h1]; omega
        have hp2 : bitsEquiv N (fun k =>
            (Fin.cases (decide (p.1.val = 1)) ((bitsEquiv N).symm p.2) :
              Fin (N + 1) → Bool) k.succ) = p.2 := by
          simp only [Fin.cases_succ, Equiv.apply_symm_apply]
        ext
        change (finProdFinEquiv
          (⟨if (Fin.cases (decide (p.1.val = 1)) ((bitsEquiv N).symm p.2) :
              Fin (N + 1) → Bool) 0 then 1 else 0, by split_ifs <;> omega⟩,
            bitsEquiv N (fun k =>
              (Fin.cases (decide (p.1.val = 1)) ((bitsEquiv N).symm p.2) :
                Fin (N + 1) → Bool) k.succ))).val = j.val
        have h0 : (Fin.cases (decide (p.1.val = 1)) ((bitsEquiv N).symm p.2) :
            Fin (N + 1) → Bool) 0 = decide (p.1.val = 1) := rfl
        simp only [h0, hp1, hp2]
        have happ := finProdFinEquiv.apply_symm_apply (j.cast (pow_succ' 2 N))
        exact congrArg Fin.val happ }

/-- Value of `bitsEquiv 0`. -/
theorem bitsEquiv_zero_val (x : Fin 0 → Bool) : (bitsEquiv 0 x).val = 0 := rfl

/-- Recursive value formula for `bitsEquiv (N + 1)`. -/
theorem bitsEquiv_succ_val {N : ℕ} (x : Fin (N + 1) → Bool) :
    (bitsEquiv (N + 1) x).val =
      (if x 0 then 1 else 0) * 2 ^ N + (bitsEquiv N (fun i => x i.succ)).val := by
  simp only [bitsEquiv, Equiv.coe_fn_mk, Fin.val_cast, finProdFinEquiv]
  ring

/-- Casting the wire count preserves the numerical value of `bitsEquiv`. -/
theorem bitsEquiv_cast_val {N M : ℕ} (h : N = M) (x : Fin N → Bool) :
    (bitsEquiv M (fun i => x (i.cast h.symm))).val = (bitsEquiv N x).val := by
  subst h; rfl

/-- Big-endian compatibility of `bitsEquiv` with bitstring concatenation `appendBits`. -/
theorem bitsEquiv_append_val {L R : ℕ} (xL : Fin L → Bool) (xR : Fin R → Bool) :
    (bitsEquiv (L + R) (appendBits xL xR)).val =
      (bitsEquiv L xL).val * 2 ^ R + (bitsEquiv R xR).val := by
  induction L with
  | zero =>
    have h0 : 0 + R = R := Nat.zero_add R
    have hfun : appendBits xL xR = fun i => xR (i.cast h0) := by
      funext i
      simp only [appendBits, Nat.not_lt_zero, ↓reduceDIte]
      exact congrArg xR (Fin.ext (by simp))
    rw [hfun, bitsEquiv_cast_val h0.symm xR, bitsEquiv_zero_val, zero_mul, zero_add]
  | succ L ih =>
    have h1 : (L + 1) + R = (L + R) + 1 := by omega
    have hfun : appendBits xL xR =
        fun i => (fun j : Fin ((L + R) + 1) =>
          Fin.cases (xL 0) (appendBits (fun k => xL k.succ) xR) j) (i.cast h1) := by
      funext i
      dsimp only [appendBits]
      by_cases hi0 : i.val = 0
      · have hi_lt : i.val < L + 1 := by omega
        simp only [hi_lt, ↓reduceDIte]
        have hic : i.cast h1 = 0 := Fin.ext (by simpa using hi0)
        rw [hic, Fin.cases_zero]
        exact congrArg xL (Fin.ext hi0)
      · have hi_cast : i.cast h1 = Fin.succ ⟨i.val - 1, by omega⟩ := Fin.ext (by simp; omega)
        rw [hi_cast, Fin.cases_succ]
        by_cases hiL : i.val < L + 1
        · have hiL' : i.val - 1 < L := by omega
          simp only [hiL, ↓reduceDIte]
          change xL ⟨i.val, hiL⟩ =
            (if h : i.val - 1 < L then xL (Fin.succ ⟨i.val - 1, h⟩) else _)
          simp only [hiL', ↓reduceDIte]
          exact congrArg xL (Fin.ext (by dsimp only [Fin.val_succ]; omega))
        · have hiL' : ¬ (i.val - 1 < L) := by omega
          simp only [hiL, ↓reduceDIte]
          change xR ⟨i.val - (L + 1), _⟩ =
            (if h : i.val - 1 < L then _ else xR ⟨i.val - 1 - L, _⟩)
          simp only [hiL', ↓reduceDIte]
          exact congrArg xR (Fin.ext (by dsimp only; omega))
    rw [hfun, bitsEquiv_cast_val h1.symm, bitsEquiv_succ_val]
    simp only [Fin.cases_zero, Fin.cases_succ]
    rw [ih (fun k => xL k.succ), bitsEquiv_succ_val, pow_add]
    cases hx : xL 0 <;> simp only [Bool.false_eq_true, ↓reduceIte, one_mul, zero_mul,
      zero_add]; ring

/-- Three-block big-endian value formula for `L + (M + R)` wires. -/
theorem bitsEquiv_three_val {L M R : ℕ}
    (xL : Fin L → Bool) (xM : Fin M → Bool) (xR : Fin R → Bool) :
    (bitsEquiv (L + (M + R)) (appendBits xL (appendBits xM xR))).val =
      (bitsEquiv L xL).val * (2 ^ M * 2 ^ R) +
        (bitsEquiv M xM).val * 2 ^ R + (bitsEquiv R xR).val := by
  rw [bitsEquiv_append_val, bitsEquiv_append_val, pow_add]
  ring

/-- `bitsEquiv 1` maps `![b]` to `0` if `b = false` and `1` if `b = true`. -/
theorem bitsEquiv_one_val (x : Fin 1 → Bool) :
    (bitsEquiv 1 x).val = if x 0 then 1 else 0 := by
  rw [bitsEquiv_succ_val, bitsEquiv_zero_val]
  simp

/-- `bitsEquiv 2` maps `(b₀, b₁)` to `2 * b₀ + b₁`. -/
theorem bitsEquiv_two_val (x : Fin 2 → Bool) :
    (bitsEquiv 2 x).val = (if x 0 then 2 else 0) + (if x 1 then 1 else 0) := by
  rw [bitsEquiv_succ_val, bitsEquiv_one_val]
  have h1 : x (Fin.succ 0) = x 1 := rfl
  rw [h1]
  cases x 0 <;> cases x 1 <;> rfl

/-- `bitsEquiv 3` maps `(b₀, b₁, b₂)` to `4 * b₀ + 2 * b₁ + b₂`. -/
theorem bitsEquiv_three_bits_val (x : Fin 3 → Bool) :
    (bitsEquiv 3 x).val =
      (if x 0 then 4 else 0) + (if x 1 then 2 else 0) + (if x 2 then 1 else 0) := by
  rw [bitsEquiv_succ_val, bitsEquiv_two_val]
  have h1 : x (Fin.succ 0) = x 1 := rfl
  have h2 : x (Fin.succ 1) = x 2 := rfl
  rw [h1, h2]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> rfl

/-! ### Part 2: The non-free affine circuit GPT (`main.tex:272-280`) -/

/-- Multiplicative composite state-space dimension `2 ^ (As ++ Bs).length = 2 ^ |As| * 2 ^ |Bs|`. -/
private theorem affine_dim_append (As Bs : List Unit) :
    2 ^ (As ++ Bs).length = 2 ^ As.length * 2 ^ Bs.length := by
  simp [pow_add]

/-- The raw `GPT` underlying the non-free affine circuit theory (`main.tex:272-280`):
composite systems are lists of bits (`dim As = 2^|As|`), states are affine vectors summing to `1`,
effects lie in `[0, 1]`, measurements partition `1`, transformations are column-sum-`1` affine
matrices, instruments have column-sum-`1` coarse-grainings, and allowed closed circuits are those
assigning a valid probability distribution over outcomes. -/
@[expose] noncomputable def affineCircuitGPT : GPT where
  Sys := Unit
  dim As := 2 ^ As.length
  dim_nil := rfl
  States As := { s : Fin (2 ^ As.length) → ℝ | ∑ x, s x = 1 }
  Effects As := { e : Fin (2 ^ As.length) → ℝ | ∀ x, 0 ≤ e x ∧ e x ≤ 1 }
  Measurements As m :=
    { M : Fin m → Fin (2 ^ As.length) → ℝ |
      (∀ r x, 0 ≤ M r x ∧ M r x ≤ 1) ∧ ∀ x, ∑ r, M r x = 1 }
  meas_mem_effects := fun h r => h.1 r
  Transfs As Bs :=
    { T : Matrix (Fin (2 ^ Bs.length)) (Fin (2 ^ As.length)) ℝ | ∀ j, ∑ i, T i j = 1 }
  Instruments As Bs m :=
    { I : Fin m → Matrix (Fin (2 ^ Bs.length)) (Fin (2 ^ As.length)) ℝ |
      ∀ j, ∑ r, ∑ i, I r i j = 1 }
  inst_sum_mem_transfs := by
    intro As Bs m inst hinst j
    simp only [Matrix.sum_apply]
    rw [Finset.sum_comm]
    exact hinst j
  parState := fun {As Bs} s₁ s₂ i =>
    let p := finProdFinEquiv.symm (i.cast (by simp [pow_add]))
    s₁ p.1 * s₂ p.2
  parEff := fun {As Bs} e₁ e₂ i =>
    let p := finProdFinEquiv.symm (i.cast (by simp [pow_add]))
    e₁ p.1 * e₂ p.2
  parTransf := fun {As Bs Cs Ds} T₁ T₂ i j =>
    let pi := finProdFinEquiv.symm (i.cast (by simp [pow_add]))
    let pj := finProdFinEquiv.symm (j.cast (by simp [pow_add]))
    T₁ pi.1 pj.1 * T₂ pi.2 pj.2
  par_factorize := by
    intro As Bs e₁ e₂ s₁ s₂
    dsimp only [dotProduct]
    let eqv : Fin (2 ^ (As ++ Bs).length) ≃ Fin (2 ^ As.length) × Fin (2 ^ Bs.length) :=
      (finCongr (affine_dim_append As Bs)).trans finProdFinEquiv.symm
    have hsum :
        ∑ i : Fin (2 ^ (As ++ Bs).length),
          (e₁ (eqv i).1 * e₂ (eqv i).2) * (s₁ (eqv i).1 * s₂ (eqv i).2) =
        ∑ p : Fin (2 ^ As.length) × Fin (2 ^ Bs.length),
          (e₁ p.1 * e₂ p.2) * (s₁ p.1 * s₂ p.2) :=
      Fintype.sum_equiv eqv _ _ fun _ => rfl
    change ∑ i : Fin (2 ^ (As ++ Bs).length),
        (e₁ (eqv i).1 * e₂ (eqv i).2) * (s₁ (eqv i).1 * s₂ (eqv i).2) = _
    rw [hsum, Fintype.sum_prod_type]
    calc
      ∑ a : Fin (2 ^ As.length), ∑ b : Fin (2 ^ Bs.length),
          (e₁ a * e₂ b) * (s₁ a * s₂ b)
        = ∑ a : Fin (2 ^ As.length),
            (e₁ a * s₁ a) * (∑ b : Fin (2 ^ Bs.length), e₂ b * s₂ b) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
      _ = (∑ a : Fin (2 ^ As.length), e₁ a * s₁ a) *
            (∑ b : Fin (2 ^ Bs.length), e₂ b * s₂ b) := by
          rw [Finset.sum_mul]
  permEff := fun {As} σ e i =>
    e (bitsEquiv (List.ofFn fun j => As[σ j]).length
      (fun j => (bitsEquiv As.length).symm i (σ (j.cast List.length_ofFn))))
  AllowedCircuits := {C | (∀ z, 0 ≤ C.prob rfl z) ∧ ∑ z : C.Outcome, C.prob rfl z = 1}
  allowed_prob_nonneg := fun h => h.1
  allowed_prob_sum_one := fun h => h.2

/-- Allowed circuits of `affineCircuitGPT` are precisely those whose probabilities are nonnegative
and sum to `1`. -/
theorem affineCircuitGPT_allowed_iff {C : ClosedCircuit affineCircuitGPT.dim} :
    affineCircuitGPT.AllowedCircuit C ↔
      (∀ z, 0 ≤ C.prob affineCircuitGPT.dim_nil z) ∧
        ∑ z : C.Outcome, C.prob affineCircuitGPT.dim_nil z = 1 :=
  Iff.rfl

/-! ### Part 3: Causality and tomographic locality of `affineCircuitGPT` -/

/-- **Causality (Definition 1, `main.tex:88-90`)**: the unique deterministic effect on every
composite system `As` of `affineCircuitGPT` is the all-ones covector `fun _ => 1`. -/
theorem affineCircuitGPT_isCausal : affineCircuitGPT.IsCausal := by
  intro As
  refine ⟨fun _ => 1, ?_, ?_⟩
  · refine ⟨fun _ _ => ⟨by norm_num, by norm_num⟩, fun _ => by simp⟩
  · intro u hu
    funext x
    have h1 := hu.2 x
    simpa using h1

/-- Noisy single-bit `Z`-measurement `M_ε` with bias `ε ∈ (0, 1/2]`:
outcome `0` has effect `(1/2 + ε, 1/2 - ε)` and outcome `1` has effect `(1/2 - ε, 1/2 + ε)`. -/
private noncomputable def noisyMeas (ε : ℝ) (r x : Fin 2) : ℝ :=
  if r = x then 1 / 2 + ε else 1 / 2 - ε

private theorem noisyMeas_mem {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 2)
    (a : affineCircuitGPT.Sys) :
    noisyMeas ε ∈ affineCircuitGPT.Measurements [a] 2 := by
  refine ⟨fun r x => ?_, fun x => ?_⟩
  · dsimp only [noisyMeas]
    split_ifs <;> constructor <;> linarith
  · have hx : ∀ c : Fin 2, ∑ r : Fin 2, noisyMeas ε r c = 1 := fun c => by
      rw [Fin.sum_univ_two]
      fin_cases c <;> simp [noisyMeas] <;> ring
    exact hx x

private theorem noisyMeas_sub_half {ε : ℝ} (h0 : 0 ≤ ε) (r : Fin 2) (x : Fin 2) :
    |noisyMeas ε r x - 1 / 2| = ε := by
  dsimp only [noisyMeas]
  split_ifs
  · simp [abs_of_nonneg h0]
  · simp [abs_neg, abs_of_nonneg h0]

private theorem noisyMeas_mem_Icc {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 2)
    (r : Fin 2) (x : Fin 2) :
    0 ≤ noisyMeas ε r x ∧ noisyMeas ε r x ≤ 1 :=
  (noisyMeas_mem h0 h1 ()).1 r x

/-- Product of `noisyMeas ε` across every wire of `As`. -/
private noncomputable def noisyProdMeas (As : List affineCircuitGPT.Sys) (ε : ℝ) :
    Fin (affineCircuitGPT.localProductCard As fun _ => 2) →
      Fin (affineCircuitGPT.dim As) → ℝ :=
  affineCircuitGPT.localProductMeas As (fun _ => 2) (fun _ => noisyMeas ε)

private theorem noisyProdMeas_cons (a : affineCircuitGPT.Sys) (As : List affineCircuitGPT.Sys)
    (ε : ℝ) (r : Fin (affineCircuitGPT.localProductCard (a :: As) fun _ => 2))
    (x : Fin (affineCircuitGPT.dim (a :: As))) :
    noisyProdMeas (a :: As) ε r x =
      noisyMeas ε (finProdFinEquiv.symm r).1
        (finProdFinEquiv.symm (x.cast (affine_dim_append [a] As))).1 *
      noisyProdMeas As ε (finProdFinEquiv.symm r).2
        (finProdFinEquiv.symm (x.cast (affine_dim_append [a] As))).2 :=
  rfl

private theorem noisyProdMeas_mem_Icc (As : List affineCircuitGPT.Sys) {ε : ℝ}
    (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 2) :
    ∀ r x, 0 ≤ noisyProdMeas As ε r x ∧ noisyProdMeas As ε r x ≤ 1 := by
  induction As with
  | nil =>
    intro r x
    have h1 : noisyProdMeas [] ε r x = 1 := GPT.localProductMeas_nil affineCircuitGPT _ _ r x
    simp [h1]
  | cons a As ih =>
    intro r x
    rw [noisyProdMeas_cons]
    have ha := noisyMeas_mem_Icc h0 h1 (finProdFinEquiv.symm r).1
      (finProdFinEquiv.symm (x.cast (affine_dim_append [a] As))).1
    have hb := ih (finProdFinEquiv.symm r).2
      (finProdFinEquiv.symm (x.cast (affine_dim_append [a] As))).2
    exact ⟨mul_nonneg ha.1 hb.1, by nlinarith⟩

private theorem noisyProdMeas_sum_one (As : List affineCircuitGPT.Sys) (ε : ℝ) :
    ∀ x, ∑ r, noisyProdMeas As ε r x = 1 := by
  induction As with
  | nil =>
    intro x
    change ∑ _ : Fin 1, (1 : ℝ) = 1
    simp
  | cons a As ih =>
    intro x
    let p := finProdFinEquiv.symm (x.cast (affine_dim_append [a] As))
    have hsum :
        ∑ r : Fin (affineCircuitGPT.localProductCard (a :: As) fun _ => 2),
          noisyProdMeas (a :: As) ε r x =
        ∑ q : Fin 2 × Fin (affineCircuitGPT.localProductCard As fun _ => 2),
          noisyMeas ε q.1 p.1 * noisyProdMeas As ε q.2 p.2 :=
      Fintype.sum_equiv finProdFinEquiv.symm _ _ fun r => rfl
    rw [hsum, Fintype.sum_prod_type]
    calc
      ∑ r₁ : Fin 2, ∑ r₂, noisyMeas ε r₁ p.1 * noisyProdMeas As ε r₂ p.2
        = ∑ r₁ : Fin 2, noisyMeas ε r₁ p.1 * (∑ r₂, noisyProdMeas As ε r₂ p.2) := by
          refine Finset.sum_congr rfl fun r₁ _ => ?_
          rw [Finset.mul_sum]
      _ = ∑ r₁ : Fin 2, noisyMeas ε r₁ p.1 := by
          refine Finset.sum_congr rfl fun r₁ _ => ?_
          rw [ih p.2, mul_one]
      _ = 1 := by
          have hp1 : ∀ c : Fin 2, ∑ r₁ : Fin 2, noisyMeas ε r₁ c = 1 := fun c => by
            rw [Fin.sum_univ_two]
            fin_cases c <;> simp [noisyMeas] <;> ring
          exact hp1 p.1

private theorem noisyProdMeas_sub_half_pow (As : List affineCircuitGPT.Sys) {ε : ℝ}
    (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 2) :
    ∀ r x, |noisyProdMeas As ε r x - (1 / 2 : ℝ) ^ As.length| ≤ (As.length : ℝ) * ε := by
  induction As with
  | nil =>
    intro r x
    have h1 : noisyProdMeas [] ε r x = 1 := GPT.localProductMeas_nil affineCircuitGPT _ _ r x
    simp [h1]
  | cons a As ih =>
    intro r x
    let pr := finProdFinEquiv.symm r
    let px := finProdFinEquiv.symm (x.cast (affine_dim_append [a] As))
    change |noisyMeas ε pr.1 px.1 * noisyProdMeas As ε pr.2 px.2 -
        (1 / 2 : ℝ) ^ (As.length + 1)| ≤ ((As.length + 1 : ℕ) : ℝ) * ε
    have ha_err : |noisyMeas ε pr.1 px.1 - 1 / 2| = ε := noisyMeas_sub_half h0 pr.1 px.1
    have hb_icc := noisyProdMeas_mem_Icc As h0 h1 pr.2 px.2
    have hb_err := ih pr.2 px.2
    have hsplit :
        noisyMeas ε pr.1 px.1 * noisyProdMeas As ε pr.2 px.2 - (1 / 2 : ℝ) ^ (As.length + 1) =
        (noisyMeas ε pr.1 px.1 - 1 / 2) * noisyProdMeas As ε pr.2 px.2 +
          (1 / 2 : ℝ) * (noisyProdMeas As ε pr.2 px.2 - (1 / 2 : ℝ) ^ As.length) := by
      rw [pow_succ']
      ring
    rw [hsplit]
    calc
      |(noisyMeas ε pr.1 px.1 - 1 / 2) * noisyProdMeas As ε pr.2 px.2 +
          (1 / 2 : ℝ) * (noisyProdMeas As ε pr.2 px.2 - (1 / 2 : ℝ) ^ As.length)|
        ≤ |(noisyMeas ε pr.1 px.1 - 1 / 2) * noisyProdMeas As ε pr.2 px.2| +
            |(1 / 2 : ℝ) * (noisyProdMeas As ε pr.2 px.2 - (1 / 2 : ℝ) ^ As.length)| :=
          abs_add_le _ _
      _ = |noisyMeas ε pr.1 px.1 - 1 / 2| * |noisyProdMeas As ε pr.2 px.2| +
            (1 / 2 : ℝ) * |noisyProdMeas As ε pr.2 px.2 - (1 / 2 : ℝ) ^ As.length| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      _ ≤ ε * 1 + 1 * ((As.length : ℝ) * ε) := by
          rw [ha_err, abs_of_nonneg hb_icc.1]
          have hterm1 : ε * noisyProdMeas As ε pr.2 px.2 ≤ ε * 1 :=
            mul_le_mul_of_nonneg_left hb_icc.2 h0
          have hterm2 : (1 / 2 : ℝ) * |noisyProdMeas As ε pr.2 px.2 - (1 / 2 : ℝ) ^ As.length| ≤
              1 * ((As.length : ℝ) * ε) := by
            have hnn : 0 ≤ |noisyProdMeas As ε pr.2 px.2 - (1 / 2 : ℝ) ^ As.length| :=
              abs_nonneg _
            nlinarith
          linarith
      _ = ((As.length + 1 : ℕ) : ℝ) * ε := by push_cast; ring

private theorem noisyProdMeas_injective (As : List affineCircuitGPT.Sys) {ε : ℝ} (hε : 0 < ε)
    (v : Fin (affineCircuitGPT.dim As) → ℝ)
    (hv : ∀ r, dotProduct (noisyProdMeas As ε r) v = 0) :
    v = 0 := by
  induction As with
  | nil =>
    funext i
    have h0 := hv ⟨0, by simp [GPT.localProductCard_nil]⟩
    have hi : i = ⟨0, Nat.zero_lt_one⟩ := by
      apply Fin.ext
      have hlt : i.val < 1 := i.isLt
      change i.val = 0
      omega
    subst hi
    have hsum : ∑ x : Fin 1, (1 : ℝ) * v x = 0 := h0
    rw [Fin.sum_univ_one, one_mul] at hsum
    exact hsum
  | cons a As ih =>
    let eqv : Fin (affineCircuitGPT.dim (a :: As)) ≃
        Fin 2 × Fin (affineCircuitGPT.dim As) :=
      (finCongr (affine_dim_append [a] As)).trans finProdFinEquiv.symm
    have hslice : ∀ b : Fin 2,
        (fun j : Fin (affineCircuitGPT.dim As) => v (eqv.symm (b, j))) = 0 := by
      intro b
      refine ih (fun j => v (eqv.symm (b, j))) fun r₂ => ?_
      let u : Fin 2 → ℝ := fun c =>
        ∑ j : Fin (affineCircuitGPT.dim As),
          noisyProdMeas As ε r₂ j * v (eqv.symm (c, j))
      have heval : ∀ r₁ : Fin 2,
          noisyMeas ε r₁ 0 * u 0 + noisyMeas ε r₁ 1 * u 1 = 0 := fun r₁ => by
        let r : Fin (affineCircuitGPT.localProductCard (a :: As) fun _ => 2) :=
          finProdFinEquiv (r₁, r₂)
        have hdot := hv r
        dsimp only [dotProduct] at hdot
        have hrew :
            ∑ x : Fin (affineCircuitGPT.dim (a :: As)), noisyProdMeas (a :: As) ε r x * v x =
            ∑ p : Fin 2 × Fin (affineCircuitGPT.dim As),
              (noisyMeas ε r₁ p.1 * noisyProdMeas As ε r₂ p.2) * v (eqv.symm p) := by
          refine Fintype.sum_equiv eqv _ _ fun x => ?_
          rw [eqv.symm_apply_apply x, noisyProdMeas_cons]
          have hr : finProdFinEquiv.symm r = (r₁, r₂) := finProdFinEquiv.symm_apply_apply (r₁, r₂)
          rw [hr]
          rfl
        rw [hrew, Fintype.sum_prod_type] at hdot
        have h2 :
            ∑ c : Fin 2,
              ∑ j : Fin (affineCircuitGPT.dim As),
                (noisyMeas ε r₁ c * noisyProdMeas As ε r₂ j) * v (eqv.symm (c, j)) =
            noisyMeas ε r₁ 0 * u 0 + noisyMeas ε r₁ 1 * u 1 := by
          rw [Fin.sum_univ_two]
          simp only [u, Finset.mul_sum, mul_assoc]
        rw [← h2]
        exact hdot
      have h0 := heval 0
      have h1 := heval 1
      simp only [noisyMeas] at h0 h1
      norm_num at h0 h1
      have hu0 : u 0 = 0 := by nlinarith
      have hu1 : u 1 = 0 := by nlinarith
      change u b = 0
      fin_cases b
      · exact hu0
      · exact hu1
    funext x
    have hx := congrFun (hslice (eqv x).1) (eqv x).2
    simpa [Equiv.symm_apply_apply] using hx

/-- Given two affine states `s₁, s₂` on `As`, there exists a small bias `ε ∈ (0, 1/2]` such that
performing `noisyProdMeas As ε` on either `s₁` or `s₂` yields nonnegative probabilities summing
to `1`. -/
private theorem exists_noisyProdMeas_prob (As : List affineCircuitGPT.Sys)
    {s₁ s₂ : Fin (affineCircuitGPT.dim As) → ℝ}
    (hs₁ : s₁ ∈ affineCircuitGPT.States As) (hs₂ : s₂ ∈ affineCircuitGPT.States As) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
      (∀ r, 0 ≤ dotProduct (noisyProdMeas As ε r) s₁) ∧
      (∑ r, dotProduct (noisyProdMeas As ε r) s₁ = 1) ∧
      (∀ r, 0 ≤ dotProduct (noisyProdMeas As ε r) s₂) ∧
      (∑ r, dotProduct (noisyProdMeas As ε r) s₂ = 1) := by
  let B : ℝ := (∑ x, (|s₁ x| + |s₂ x|)) + 1
  have hB_ge_one : 1 ≤ B := by
    have hnn : 0 ≤ ∑ x, (|s₁ x| + |s₂ x|) :=
      Finset.sum_nonneg fun x _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
    linarith
  have hB_pos : 0 < B := by linarith
  let ε : ℝ := (1 / 2 : ℝ) ^ (As.length + 1) / (((As.length : ℝ) + 1) * B)
  have hden_pos : 0 < ((As.length : ℝ) + 1) * B := by positivity
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ 1 / 2 := by
    rw [div_le_iff₀ hden_pos]
    have hpow : (1 / 2 : ℝ) ^ (As.length + 1) ≤ 1 / 2 := by
      rw [pow_succ']
      have hle1 : (1 / 2 : ℝ) ^ As.length ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have hN1 : (1 : ℝ) ≤ (As.length : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) As.length]
    nlinarith
  have hnonneg : ∀ s : Fin (affineCircuitGPT.dim As) → ℝ,
      ∑ x, s x = 1 → (∑ x, |s x|) ≤ B →
      ∀ r, 0 ≤ dotProduct (noisyProdMeas As ε r) s := by
    intro s hs hleB r
    have hsplit : dotProduct (noisyProdMeas As ε r) s =
        (1 / 2 : ℝ) ^ As.length +
          ∑ x, (noisyProdMeas As ε r x - (1 / 2 : ℝ) ^ As.length) * s x := by
      dsimp only [dotProduct]
      calc
        ∑ x, noisyProdMeas As ε r x * s x
          = ∑ x, ((1 / 2 : ℝ) ^ As.length * s x +
              (noisyProdMeas As ε r x - (1 / 2 : ℝ) ^ As.length) * s x) := by
            refine Finset.sum_congr rfl fun x _ => by ring
        _ = (1 / 2 : ℝ) ^ As.length * (∑ x, s x) +
              ∑ x, (noisyProdMeas As ε r x - (1 / 2 : ℝ) ^ As.length) * s x := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = (1 / 2 : ℝ) ^ As.length +
              ∑ x, (noisyProdMeas As ε r x - (1 / 2 : ℝ) ^ As.length) * s x := by
            rw [hs, mul_one]
    have herr : |∑ x, (noisyProdMeas As ε r x - (1 / 2 : ℝ) ^ As.length) * s x| ≤
        (1 / 2 : ℝ) ^ (As.length + 1) := by
      calc
        |∑ x, (noisyProdMeas As ε r x - (1 / 2 : ℝ) ^ As.length) * s x|
          ≤ ∑ x, |(noisyProdMeas As ε r x - (1 / 2 : ℝ) ^ As.length) * s x| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ x, |noisyProdMeas As ε r x - (1 / 2 : ℝ) ^ As.length| * |s x| := by
            refine Finset.sum_congr rfl fun x _ => abs_mul _ _
        _ ≤ ∑ x, ((As.length : ℝ) * ε) * |s x| := by
            refine Finset.sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_right
                (noisyProdMeas_sub_half_pow As (le_of_lt hε_pos) hε_le r x) (abs_nonneg _)
        _ = ((As.length : ℝ) * ε) * (∑ x, |s x|) := by rw [← Finset.mul_sum]
        _ ≤ ((As.length : ℝ) * ε) * B :=
            mul_le_mul_of_nonneg_left hleB (by positivity)
        _ ≤ (((As.length : ℝ) + 1) * ε) * B := by
            have hle : (As.length : ℝ) ≤ (As.length : ℝ) + 1 := by linarith
            have : (As.length : ℝ) * ε ≤ ((As.length : ℝ) + 1) * ε :=
              mul_le_mul_of_nonneg_right hle (le_of_lt hε_pos)
            exact mul_le_mul_of_nonneg_right this (le_of_lt hB_pos)
        _ = (1 / 2 : ℝ) ^ (As.length + 1) := by
            dsimp only [ε]
            field_simp [ne_of_gt hden_pos]
    have hlow := (abs_le.mp herr).1
    have hpow_le : (1 / 2 : ℝ) ^ (As.length + 1) ≤ (1 / 2 : ℝ) ^ As.length := by
      rw [pow_succ']
      have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ As.length := by positivity
      linarith
    linarith
  have hsum_one : ∀ s : Fin (affineCircuitGPT.dim As) → ℝ,
      ∑ x, s x = 1 → ∑ r, dotProduct (noisyProdMeas As ε r) s = 1 := by
    intro s hs
    simp only [dotProduct]
    rw [Finset.sum_comm]
    calc
      ∑ x, ∑ r, noisyProdMeas As ε r x * s x
        = ∑ x, (∑ r, noisyProdMeas As ε r x) * s x := by
          refine Finset.sum_congr rfl fun x _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ x, 1 * s x := by
          refine Finset.sum_congr rfl fun x _ => by rw [noisyProdMeas_sum_one As ε x]
      _ = 1 := by simpa using hs
  have hB₁ : (∑ x, |s₁ x|) ≤ B := by
    have hle : ∑ x, |s₁ x| ≤ ∑ x, (|s₁ x| + |s₂ x|) :=
      Finset.sum_le_sum fun x _ => le_add_of_nonneg_right (abs_nonneg _)
    linarith
  have hB₂ : (∑ x, |s₂ x|) ≤ B := by
    have hle : ∑ x, |s₂ x| ≤ ∑ x, (|s₁ x| + |s₂ x|) :=
      Finset.sum_le_sum fun x _ => le_add_of_nonneg_left (abs_nonneg _)
    linarith
  exact ⟨ε, hε_pos, hε_le, hnonneg s₁ hs₁ hB₁, hsum_one s₁ hs₁,
    hnonneg s₂ hs₂ hB₂, hsum_one s₂ hs₂⟩

/-- **Tomographic locality for states (Definition 2, `main.tex:92-94, 280`)** of
`affineCircuitGPT`: any two affine states with identical statistics under all allowed local
product measurements coincide. -/
theorem affineCircuitGPT_stateLocal :
    affineCircuitGPT.SatisfiesStateTomographicLocality := by
  intro As s₁ s₂ hs₁ hs₂ hstats
  obtain ⟨ε, hε_pos, hε_le, hnn₁, hsum₁, hnn₂, hsum₂⟩ :=
    exists_noisyProdMeas_prob As hs₁ hs₂
  have hall : ∀ s : Fin (affineCircuitGPT.dim As) → ℝ,
      (∀ r, 0 ≤ dotProduct (noisyProdMeas As ε r) s) →
      (∑ r, dotProduct (noisyProdMeas As ε r) s = 1) →
      affineCircuitGPT.AllowedCircuit
        (ClosedCircuit.ofStateMeas As s (noisyProdMeas As ε)) := by
    intro s hnn hsum
    rw [affineCircuitGPT_allowed_iff]
    constructor
    · intro z
      rw [ClosedCircuit.prob_ofStateMeas]
      exact hnn _
    · let e : (ClosedCircuit.ofStateMeas (dim := affineCircuitGPT.dim)
          As s (noisyProdMeas As ε)).Outcome ≃
          Fin (affineCircuitGPT.localProductCard As fun _ => 2) :=
        { toFun := fun z => z ⟨1, Nat.one_lt_two⟩
          invFun := fun r t =>
            match t with
            | ⟨0, _⟩ => ⟨0, Nat.zero_lt_one⟩
            | ⟨1, _⟩ => r
          left_inv := fun z => by
            funext t
            rcases t with ⟨t, ht⟩
            match t with
            | 0 =>
              have hlt : (z ⟨0, ht⟩).val < 1 := (z ⟨0, ht⟩).isLt
              exact Fin.ext (by change (0 : ℕ) = (z ⟨0, ht⟩).val; omega)
            | 1 => rfl
          right_inv := fun r => rfl }
      rw [Fintype.sum_equiv e _ (fun r => dotProduct (noisyProdMeas As ε r) s)
        fun z => ClosedCircuit.prob_ofStateMeas affineCircuitGPT.dim_nil As s
          (noisyProdMeas As ε) z]
      exact hsum
  have heq := hstats (fun _ => 2) (fun _ => noisyMeas ε)
    (fun i => noisyMeas_mem (le_of_lt hε_pos) hε_le (As.get i))
    (hall s₁ hnn₁ hsum₁) (hall s₂ hnn₂ hsum₂)
  have hdiff : ∀ r, dotProduct (noisyProdMeas As ε r) (s₁ - s₂) = 0 := fun r => by
    rw [dotProduct_sub]
    have hr : noisyProdMeas As ε r ⬝ᵥ s₁ = noisyProdMeas As ε r ⬝ᵥ s₂ := heq r
    linarith
  exact sub_eq_zero.mp (noisyProdMeas_injective As hε_pos (s₁ - s₂) hdiff)

/-- Single-bit computational basis state `e_0 = (1, 0)` or `e_1 = (0, 1)`. -/
@[expose] def bitState (b : Bool) (x : Fin 2) : ℝ :=
  if x.val = (if b then 1 else 0) then 1 else 0

private theorem bitState_mem (b : Bool) (a : affineCircuitGPT.Sys) :
    bitState b ∈ affineCircuitGPT.States [a] := by
  change ∑ x : Fin 2, bitState b x = 1
  rw [Fin.sum_univ_two]
  cases b <;> simp [bitState]

private theorem localProductState_bitState_cons (a : affineCircuitGPT.Sys)
    (As : List affineCircuitGPT.Sys) (u : Fin (a :: As).length → Bool)
    (x : Fin (affineCircuitGPT.dim (a :: As))) :
    affineCircuitGPT.localProductState (a :: As) (fun i => bitState (u i)) x =
      bitState (u 0) (finProdFinEquiv.symm (x.cast (affine_dim_append [a] As))).1 *
      affineCircuitGPT.localProductState As (fun i => bitState (u i.succ))
        (finProdFinEquiv.symm (x.cast (affine_dim_append [a] As))).2 :=
  rfl

/-- Product of computational basis states `bitState (u i)` equals the Kronecker delta at
`bitsEquiv As.length u`. -/
theorem localProductState_bitState (As : List affineCircuitGPT.Sys) (u : Fin As.length → Bool) :
    affineCircuitGPT.localProductState As (fun i => bitState (u i)) =
      fun x => if x.val = (bitsEquiv As.length u).val then 1 else 0 := by
  induction As with
  | nil =>
    funext x
    have hx : x.val = (bitsEquiv 0 u).val := by
      have h1 : x.val < 1 := x.isLt
      have h2 := bitsEquiv_zero_val u
      omega
    exact (GPT.localProductState_nil affineCircuitGPT _ x).trans (by simp [hx])
  | cons a As ih =>
    funext x
    rw [localProductState_bitState_cons, ih (fun i => u i.succ)]
    let p := finProdFinEquiv.symm (x.cast (affine_dim_append [a] As))
    have hxeq : (x.val = (bitsEquiv (a :: As).length u).val) ↔
        (p.1.val = (if u 0 then 1 else 0) ∧
          p.2.val = (bitsEquiv As.length (fun i => u i.succ)).val) := by
      have hpval : x.val = p.1.val * 2 ^ As.length + p.2.val := by
        have happ := congrArg Fin.val
          (finProdFinEquiv.apply_symm_apply (x.cast (affine_dim_append [a] As)))
        have h1 : (finProdFinEquiv p).val = x.val := happ
        have h2 : (finProdFinEquiv p).val = p.2.val + 2 ^ As.length * p.1.val := rfl
        linarith
      have hlen : (bitsEquiv (a :: As).length u).val =
          (if u 0 then 1 else 0) * 2 ^ As.length +
            (bitsEquiv As.length (fun i => u i.succ)).val :=
        bitsEquiv_succ_val u
      rw [hlen, hpval]
      constructor
      · intro h
        have hp2_lt : p.2.val < 2 ^ As.length := p.2.isLt
        have hu2_lt : (bitsEquiv As.length (fun i => u i.succ)).val < 2 ^ As.length :=
          (bitsEquiv As.length (fun i => u i.succ)).isLt
        have hq : p.1.val = if u 0 then 1 else 0 := by
          have hd := congrArg (· / 2 ^ As.length) h
          have hpos : 0 < 2 ^ As.length := by positivity
          rw [mul_comm p.1.val, mul_comm (if u 0 then 1 else 0),
            Nat.mul_add_div hpos, Nat.mul_add_div hpos,
            Nat.div_eq_of_lt hp2_lt, Nat.div_eq_of_lt hu2_lt] at hd
          simpa using hd
        refine ⟨hq, ?_⟩
        rw [hq] at h
        omega
      · rintro ⟨h1, h2⟩
        rw [h1, h2]
    change bitState (u 0) p.1 *
        (if p.2.val = (bitsEquiv As.length (fun i => u i.succ)).val then 1 else 0) =
      if x.val = (bitsEquiv (a :: As).length u).val then 1 else 0
    dsimp only [bitState]
    by_cases h1 : p.1.val = (if u 0 then 1 else 0)
    · by_cases h2 : p.2.val = (bitsEquiv As.length (fun i => u i.succ)).val
      · have hx : x.val = (bitsEquiv (a :: As).length u).val := hxeq.mpr ⟨h1, h2⟩
        simp only [h1, h2, hx, ↓reduceIte, mul_one]
      · have hx : x.val ≠ (bitsEquiv (a :: As).length u).val := fun hx => h2 (hxeq.mp hx).2
        simp only [h1, h2, hx, ↓reduceIte, mul_zero]
    · have hx : x.val ≠ (bitsEquiv (a :: As).length u).val := fun hx => h1 (hxeq.mp hx).1
      simp only [h1, hx, ↓reduceIte, zero_mul]

private theorem mulVec_mem_states {As Bs : List affineCircuitGPT.Sys}
    {T : Matrix (Fin (affineCircuitGPT.dim Bs)) (Fin (affineCircuitGPT.dim As)) ℝ}
    {s : Fin (affineCircuitGPT.dim As) → ℝ}
    (hT : T ∈ affineCircuitGPT.Transfs As Bs) (hs : s ∈ affineCircuitGPT.States As) :
    T.mulVec s ∈ affineCircuitGPT.States Bs := by
  change ∑ i, (T.mulVec s) i = 1
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  calc
    ∑ j, ∑ i, T i j * s j = ∑ j, (∑ i, T i j) * s j := by
      refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ j, 1 * s j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hTj : ∑ i, T i j = 1 := hT j
      rw [hTj]
    _ = ∑ j, s j := by simp
    _ = 1 := hs

/-- **Tomographic locality for transformations (Definition 3, `main.tex:96-98, 280`)** of
`affineCircuitGPT`: any two affine transformations with identical statistics on local product
input states and local product output measurements coincide. -/
theorem affineCircuitGPT_transfLocal :
    affineCircuitGPT.SatisfiesTransfTomographicLocality := by
  intro As Bs T₁ T₂ hT₁ hT₂ hstats
  ext i j
  let u : Fin As.length → Bool := (bitsEquiv As.length).symm j
  let s := affineCircuitGPT.localProductState As (fun k => bitState (u k))
  have hs_eq : s = fun x => if x = j then 1 else 0 := by
    dsimp only [s]
    rw [localProductState_bitState As u]
    have hj : (bitsEquiv As.length u).val = j.val :=
      congrArg Fin.val ((bitsEquiv As.length).apply_symm_apply j)
    funext x
    simp only [hj, Fin.ext_iff]
  have hs_mem : s ∈ affineCircuitGPT.States As := by
    change ∑ x, s x = 1
    rw [hs_eq]
    simp
  have hTs₁ : T₁.mulVec s ∈ affineCircuitGPT.States Bs := mulVec_mem_states hT₁ hs_mem
  have hTs₂ : T₂.mulVec s ∈ affineCircuitGPT.States Bs := mulVec_mem_states hT₂ hs_mem
  obtain ⟨ε, hε_pos, hε_le, hnn₁, hsum₁, hnn₂, hsum₂⟩ :=
    exists_noisyProdMeas_prob Bs hTs₁ hTs₂
  have hall : ∀ (T : Matrix (Fin (affineCircuitGPT.dim Bs)) (Fin (affineCircuitGPT.dim As)) ℝ),
      (∀ r, 0 ≤ dotProduct (noisyProdMeas Bs ε r) (T.mulVec s)) →
      (∑ r, dotProduct (noisyProdMeas Bs ε r) (T.mulVec s) = 1) →
      affineCircuitGPT.AllowedCircuit
        (ClosedCircuit.ofStateTransfMeas As Bs s T (noisyProdMeas Bs ε)) := by
    intro T hnn hsum
    rw [affineCircuitGPT_allowed_iff]
    constructor
    · intro z
      rw [ClosedCircuit.prob_ofStateTransfMeas]
      exact hnn _
    · let e : (ClosedCircuit.ofStateTransfMeas (dim := affineCircuitGPT.dim)
          As Bs s T (noisyProdMeas Bs ε)).Outcome ≃
          Fin (affineCircuitGPT.localProductCard Bs fun _ => 2) :=
        { toFun := fun z => z ⟨2, Nat.lt_succ_self 2⟩
          invFun := fun r t =>
            match t with
            | ⟨0, _⟩ => ⟨0, Nat.zero_lt_one⟩
            | ⟨1, _⟩ => ⟨0, Nat.zero_lt_one⟩
            | ⟨2, _⟩ => r
          left_inv := fun z => by
            funext t
            rcases t with ⟨t, ht⟩
            match t with
            | 0 =>
              have hlt : (z ⟨0, ht⟩).val < 1 := (z ⟨0, ht⟩).isLt
              exact Fin.ext (by change (0 : ℕ) = (z ⟨0, ht⟩).val; omega)
            | 1 =>
              have hlt : (z ⟨1, ht⟩).val < 1 := (z ⟨1, ht⟩).isLt
              exact Fin.ext (by change (0 : ℕ) = (z ⟨1, ht⟩).val; omega)
            | 2 => rfl
          right_inv := fun r => rfl }
      rw [Fintype.sum_equiv e _ (fun r => dotProduct (noisyProdMeas Bs ε r) (T.mulVec s))
        fun z => ClosedCircuit.prob_ofStateTransfMeas affineCircuitGPT.dim_nil As Bs s T
          (noisyProdMeas Bs ε) z]
      exact hsum
  have heq := hstats (fun k => bitState (u k)) (fun _ => 2) (fun _ => noisyMeas ε)
    (fun k => bitState_mem (u k) (As.get k))
    (fun k => noisyMeas_mem (le_of_lt hε_pos) hε_le (Bs.get k))
    (hall T₁ hnn₁ hsum₁) (hall T₂ hnn₂ hsum₂)
  have hdiff : ∀ r, dotProduct (noisyProdMeas Bs ε r) (T₁.mulVec s - T₂.mulVec s) = 0 :=
    fun r => by
      rw [dotProduct_sub]
      have hr : noisyProdMeas Bs ε r ⬝ᵥ T₁.mulVec s =
          noisyProdMeas Bs ε r ⬝ᵥ T₂.mulVec s := heq r
      linarith
  have hvec : T₁.mulVec s = T₂.mulVec s :=
    sub_eq_zero.mp (noisyProdMeas_injective Bs hε_pos _ hdiff)
  have hi := congrFun hvec i
  simpa [Matrix.mulVec, dotProduct, hs_eq] using hi

/-- The non-free affine circuit theory packaged as a `TomographicallyLocalGPT`
(`main.tex:272-280`), ready for Theorem 6 (`bgp_subset_awpp_of_tomographicLocality`). -/
@[expose] noncomputable def affineCircuitTheory : TomographicallyLocalGPT where
  toGPT := affineCircuitGPT
  stateLocal := affineCircuitGPT_stateLocal
  transfLocal := affineCircuitGPT_transfLocal
  permEff_id := by
    intro As h e
    funext i
    have hrew : ∀ (L₁ L₂ L₃ : List Unit) (h₁ : L₁ = L₂) (h₃ : L₁ = L₃)
        (e' : Fin (2 ^ L₁.length) → ℝ) (idx : Fin (2 ^ L₃.length)),
        (h₁ ▸ e') (bitsEquiv L₂.length
          (fun j => (bitsEquiv L₃.length).symm idx
            (j.cast (congrArg List.length (h₃.symm.trans h₁)).symm))) =
        (h₃ ▸ e') idx := by
      intro L₁ L₂ L₃ h₁ h₃ e' idx
      subst h₁; subst h₃
      change e' (bitsEquiv L₁.length ((bitsEquiv L₁.length).symm idx)) = e' idx
      rw [Equiv.apply_symm_apply]
    exact hrew (As.map fun A => [A]).flatten
      (List.ofFn fun j => As.get ((Equiv.refl (Fin As.length)) j)) As h
      (GPT.flatten_map_singleton As) e i
  dim_append := fun As Bs => by
    change 2 ^ (As ++ Bs).length = 2 ^ As.length * 2 ^ Bs.length
    simp [pow_add]
  parTransf_eq_kronecker := fun _ _ _ _ => rfl

/-- **Causality** of `affineCircuitTheory` (Definition 1, `main.tex:278`). -/
theorem affineCircuitTheory_isCausal : affineCircuitTheory.toGPT.IsCausal :=
  affineCircuitGPT_isCausal

/-- **Non-freeness (`main.tex:272, 278`)**: `affineCircuitTheory` is genuinely non-free, because
composing the valid affine state `(2, -1)` with the valid measurement `measZ` yields negative
probability `-1` on outcome `1`, violating `FreeGPT.all_circuits_allowed`. -/
theorem affineCircuitTheory_nonFree :
    ¬ ∃ F : FreeGPT, F.toGPT = affineCircuitTheory.toGPT := by
  rintro ⟨F, hF⟩
  have hAll : ∀ (C : ClosedCircuit affineCircuitGPT.dim),
      (∀ t : Fin C.len, C.layerMat t ∈
        affineCircuitGPT.Instruments (C.wires t.castSucc) (C.wires t.succ) (C.outcomes t)) →
      affineCircuitGPT.AllowedCircuit C := by
    intro C hC
    cases F with
    | mk G hall =>
      dsimp only at hF
      subst hF
      exact hall C hC
  let u0 : affineCircuitGPT.Sys := ()
  let sNeg : Fin 2 → ℝ := ![2, -1]
  let measZ : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]
  let C := ClosedCircuit.ofStateMeas (dim := affineCircuitGPT.dim) [u0] sNeg measZ
  have hC : ∀ t : Fin C.len,
      C.layerMat t ∈ affineCircuitGPT.Instruments (C.wires t.castSucc) (C.wires t.succ)
        (C.outcomes t) := by
    intro t
    fin_cases t
    · intro j
      have h0 : ∀ a : Fin 1,
          ∑ r : Fin 1, ∑ i : Fin 2, stateToMatrix (d := 2) (d0 := 1) sNeg i a = 1 := fun a => by
        rw [Fin.sum_univ_one, Fin.sum_univ_two, stateToMatrix_apply, stateToMatrix_apply]
        norm_num [sNeg]
      exact h0 j
    · intro j
      have h1 : ∀ a : Fin 2,
          ∑ r : Fin 2, ∑ i : Fin 1,
            effectToMatrix (d := 2) (d0 := 1) (measZ r) i a = 1 := fun a => by
        rw [Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one,
          effectToMatrix_apply, effectToMatrix_apply]
        fin_cases a <;> simp [measZ]
      exact h1 j
  have hAllowed := hAll C hC
  let z : C.Outcome := fun t =>
    match t with
    | ⟨0, _⟩ => ⟨0, Nat.zero_lt_one⟩
    | ⟨1, _⟩ => ⟨1, Nat.one_lt_two⟩
  have hnn := affineCircuitGPT.allowed_prob_nonneg hAllowed z
  have hprob : C.prob affineCircuitGPT.dim_nil z = -1 := by
    refine (ClosedCircuit.prob_ofStateMeas affineCircuitGPT.dim_nil [u0]
      (sNeg : Fin (affineCircuitGPT.dim [u0]) → ℝ)
      (measZ : Fin 2 → Fin (affineCircuitGPT.dim [u0]) → ℝ) z).trans ?_
    change ∑ i : Fin 2, measZ 1 i * sNeg i = -1
    rw [Fin.sum_univ_two]
    norm_num [measZ, sNeg]
  linarith

/-! ### Part 4: Finite rational affine gate set `affineGateSet` (`main.tex:280`) -/

/-- Build the `2^k × 2^k` permutation matrix associated with a Boolean bijection
`π : (Fin k → Bool) → (Fin k → Bool)`. -/
@[expose] def boolPermMat (k : ℕ) (π : (Fin k → Bool) → (Fin k → Bool)) :
    Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ :=
  Matrix.of fun i j => if i = bitsEquiv k (π ((bitsEquiv k).symm j)) then 1 else 0

/-- Entry formula for `boolPermMat k π`. -/
theorem boolPermMat_apply (k : ℕ) (π : (Fin k → Bool) → (Fin k → Bool))
    (i j : Fin (2 ^ k)) :
    boolPermMat k π i j = if i = bitsEquiv k (π ((bitsEquiv k).symm j)) then 1 else 0 := rfl

private theorem boolPermMat_colSum_one (k : ℕ) (π : (Fin k → Bool) → (Fin k → Bool))
    (j : Fin (2 ^ k)) :
    ∑ i : Fin (2 ^ k), boolPermMat k π i j = 1 := by
  simp [boolPermMat]

private theorem boolPermMat_entry_computable (k : ℕ) (π : (Fin k → Bool) → (Fin k → Bool))
    (i j : Fin (2 ^ k)) :
    PolyTimeComputableReal (boolPermMat k π i j) := by
  dsimp only [boolPermMat, Matrix.of_apply]
  split_ifs
  · simpa using PolyTimeComputableReal.of_int 1
  · simpa using PolyTimeComputableReal.of_int 0

/-- Single-bit NOT involution `![b] ↦ ![!b]`. -/
@[expose] def notPerm : (Fin 1 → Bool) → (Fin 1 → Bool) :=
  fun x _ => !(x 0)

/-- Coordinate evaluation of `notPerm`. -/
theorem notPerm_apply (x : Fin 1 → Bool) (i : Fin 1) : notPerm x i = !(x 0) := rfl

/-- `notPerm` is an involution. -/
theorem notPerm_involutive (x : Fin 1 → Bool) : notPerm (notPerm x) = x := by
  funext i; fin_cases i; simp [notPerm]

/-- Two-bit CNOT involution `![c, t] ↦ ![c, t ^^ c]`. -/
@[expose] def cnotPerm : (Fin 2 → Bool) → (Fin 2 → Bool) :=
  fun x => ![x 0, x 1 ^^ x 0]

/-- Coordinate evaluation of `cnotPerm` on bit `0` and bit `1`. -/
theorem cnotPerm_apply (x : Fin 2 → Bool) :
    cnotPerm x 0 = x 0 ∧ cnotPerm x 1 = (x 1 ^^ x 0) := ⟨rfl, rfl⟩

/-- `cnotPerm` is an involution. -/
theorem cnotPerm_involutive (x : Fin 2 → Bool) : cnotPerm (cnotPerm x) = x := by
  funext i; fin_cases i <;> simp [cnotPerm]

/-- Two-bit SWAP involution `![a, b] ↦ ![b, a]`. -/
@[expose] def swapPerm : (Fin 2 → Bool) → (Fin 2 → Bool) :=
  fun x => ![x 1, x 0]

/-- Coordinate evaluation of `swapPerm` on bit `0` and bit `1`. -/
theorem swapPerm_apply (x : Fin 2 → Bool) :
    swapPerm x 0 = x 1 ∧ swapPerm x 1 = x 0 := ⟨rfl, rfl⟩

/-- `swapPerm` is an involution. -/
theorem swapPerm_involutive (x : Fin 2 → Bool) : swapPerm (swapPerm x) = x := by
  funext i; fin_cases i <;> simp [swapPerm]

/-- Three-bit Toffoli involution `![c₁, c₂, t] ↦ ![c₁, c₂, t ^^ (c₁ && c₂)]`. -/
@[expose] def toffoliPerm : (Fin 3 → Bool) → (Fin 3 → Bool) :=
  fun x => ![x 0, x 1, x 2 ^^ (x 0 && x 1)]

/-- Coordinate evaluation of `toffoliPerm` on bits `0`, `1`, and `2`. -/
theorem toffoliPerm_apply (x : Fin 3 → Bool) :
    toffoliPerm x 0 = x 0 ∧ toffoliPerm x 1 = x 1 ∧ toffoliPerm x 2 = (x 2 ^^ (x 0 && x 1)) :=
  ⟨rfl, rfl, rfl⟩

/-- `toffoliPerm` is an involution. -/
theorem toffoliPerm_involutive (x : Fin 3 → Bool) : toffoliPerm (toffoliPerm x) = x := by
  funext i; fin_cases i <;> simp [toffoliPerm]

/-- Helper: `PolyTimeComputableReal` for `1 / 2`. -/
private theorem polyTimeComputableReal_half : PolyTimeComputableReal ((1 : ℝ) / 2) := by
  simpa using PolyTimeComputableReal.of_rat (1 / 2 : ℚ)

/-- Helper: `PolyTimeComputableReal` for `-1`. -/
private theorem polyTimeComputableReal_neg_one : PolyTimeComputableReal (-1 : ℝ) := by
  simpa using PolyTimeComputableReal.of_int (-1)

/-- Helper: `PolyTimeComputableReal` for `0`. -/
private theorem polyTimeComputableReal_zero : PolyTimeComputableReal (0 : ℝ) := by
  simpa using PolyTimeComputableReal.of_int 0

/-- Helper: `PolyTimeComputableReal` for `1`. -/
private theorem polyTimeComputableReal_one : PolyTimeComputableReal (1 : ℝ) := by
  simpa using PolyTimeComputableReal.of_int 1

/-- Finite 11-gate rational gate set for `affineCircuitTheory` (`main.tex:280`):
- `0`: `prep0` (`|0⟩ = (1, 0)`)
- `1`: `prep1` (`|1⟩ = (0, 1)`)
- `2`: `prepCoin` (`(1/2, 1/2)`)
- `3`: `prepFork` (`(1, 0, 1, -1)` on 2 bits: active flag `0` yields uniform `+1` over `{0, 1}`)
- `4`: `prepSignPair` (`(1, -1, 1, 0)` on 2 bits: `00 ↦ +1`, `01 ↦ -1`, `10 ↦ +1`)
- `5`: `NOT`
- `6`: `CNOT`
- `7`: `SWAP`
- `8`: `Toffoli`
- `9`: `discard` (`(1, 1)`)
- `10`: `measZ` (2-outcome computational-basis measurement `(1, 0)` / `(0, 1)`) -/
@[expose] noncomputable def affineGateSet : GateSet affineCircuitTheory.toGPT where
  numSys := 1
  sys _ := ()
  numGates := 11
  inSys
    | ⟨0, _⟩ => []
    | ⟨1, _⟩ => []
    | ⟨2, _⟩ => []
    | ⟨3, _⟩ => []
    | ⟨4, _⟩ => []
    | ⟨5, _⟩ => [0]
    | ⟨6, _⟩ => [0, 0]
    | ⟨7, _⟩ => [0, 0]
    | ⟨8, _⟩ => [0, 0, 0]
    | ⟨9, _⟩ => [0]
    | ⟨10, _⟩ => [0]
  outSys
    | ⟨0, _⟩ => [0]
    | ⟨1, _⟩ => [0]
    | ⟨2, _⟩ => [0]
    | ⟨3, _⟩ => [0, 0]
    | ⟨4, _⟩ => [0, 0]
    | ⟨5, _⟩ => [0]
    | ⟨6, _⟩ => [0, 0]
    | ⟨7, _⟩ => [0, 0]
    | ⟨8, _⟩ => [0, 0, 0]
    | ⟨9, _⟩ => []
    | ⟨10, _⟩ => []
  outcomes
    | ⟨10, _⟩ => 2
    | ⟨_, _⟩ => 1
  inst
    | ⟨0, _⟩ => fun _ => stateToMatrix ![1, 0]
    | ⟨1, _⟩ => fun _ => stateToMatrix ![0, 1]
    | ⟨2, _⟩ => fun _ => stateToMatrix ![1 / 2, 1 / 2]
    | ⟨3, _⟩ => fun _ => stateToMatrix ![1, 0, 1, -1]
    | ⟨4, _⟩ => fun _ => stateToMatrix ![1, -1, 1, 0]
    | ⟨5, _⟩ => fun _ => boolPermMat 1 notPerm
    | ⟨6, _⟩ => fun _ => boolPermMat 2 cnotPerm
    | ⟨7, _⟩ => fun _ => boolPermMat 2 swapPerm
    | ⟨8, _⟩ => fun _ => boolPermMat 3 toffoliPerm
    | ⟨9, _⟩ => fun _ => effectToMatrix ![1, 1]
    | ⟨10, _⟩ => fun r =>
      match r with
      | ⟨0, _⟩ => effectToMatrix ![1, 0]
      | ⟨1, _⟩ => effectToMatrix ![0, 1]
  inst_mem := by
    intro g j
    fin_cases g
    · change ∑ r : Fin 1, ∑ i : Fin 2, stateToMatrix ![1, 0] i j = 1
      simp [Fin.sum_univ_two, stateToMatrix_apply]
    · change ∑ r : Fin 1, ∑ i : Fin 2, stateToMatrix ![0, 1] i j = 1
      simp [Fin.sum_univ_two, stateToMatrix_apply]
    · change ∑ r : Fin 1, ∑ i : Fin 2, stateToMatrix ![1 / 2, 1 / 2] i j = 1
      rw [Fin.sum_univ_one, Fin.sum_univ_two]
      simp only [stateToMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      norm_num
    · change ∑ r : Fin 1, ∑ i : Fin 4, stateToMatrix ![1, 0, 1, -1] i j = 1
      rw [Fin.sum_univ_one, Fin.sum_univ_four]
      simp only [stateToMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    · change ∑ r : Fin 1, ∑ i : Fin 4, stateToMatrix ![1, -1, 1, 0] i j = 1
      rw [Fin.sum_univ_one, Fin.sum_univ_four]
      simp only [stateToMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    · change ∑ r : Fin 1, ∑ i : Fin (2 ^ 1), boolPermMat 1 notPerm i j = 1
      rw [Fin.sum_univ_one]; exact boolPermMat_colSum_one 1 notPerm j
    · change ∑ r : Fin 1, ∑ i : Fin (2 ^ 2), boolPermMat 2 cnotPerm i j = 1
      rw [Fin.sum_univ_one]; exact boolPermMat_colSum_one 2 cnotPerm j
    · change ∑ r : Fin 1, ∑ i : Fin (2 ^ 2), boolPermMat 2 swapPerm i j = 1
      rw [Fin.sum_univ_one]; exact boolPermMat_colSum_one 2 swapPerm j
    · change ∑ r : Fin 1, ∑ i : Fin (2 ^ 3), boolPermMat 3 toffoliPerm i j = 1
      rw [Fin.sum_univ_one]; exact boolPermMat_colSum_one 3 toffoliPerm j
    · change ∑ r : Fin 1, ∑ i : Fin 1, effectToMatrix ![1, 1] i j = 1
      rw [Fin.sum_univ_one, Fin.sum_univ_one]
      fin_cases j <;> simp [effectToMatrix_apply]
    · change ∑ r : Fin 2, ∑ i : Fin 1,
          (match r with | ⟨0, _⟩ => effectToMatrix ![1, 0] | ⟨1, _⟩ => effectToMatrix ![0, 1])
            i j = 1
      rw [Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
      fin_cases j <;> simp [effectToMatrix_apply]
  entry_computable := by
    intro g r i j
    fin_cases g <;> dsimp only at r i j ⊢
    · have h : ∀ (a : Fin 2) (b : Fin 1),
          PolyTimeComputableReal (stateToMatrix (d := 2) (d0 := 1) ![1, 0] a b) := fun a b => by
        rw [stateToMatrix_apply]
        fin_cases a
        · exact polyTimeComputableReal_one
        · exact polyTimeComputableReal_zero
      exact h i j
    · have h : ∀ (a : Fin 2) (b : Fin 1),
          PolyTimeComputableReal (stateToMatrix (d := 2) (d0 := 1) ![0, 1] a b) := fun a b => by
        rw [stateToMatrix_apply]
        fin_cases a
        · exact polyTimeComputableReal_zero
        · exact polyTimeComputableReal_one
      exact h i j
    · have h : ∀ (a : Fin 2) (b : Fin 1),
          PolyTimeComputableReal (stateToMatrix (d := 2) (d0 := 1) ![1 / 2, 1 / 2] a b) :=
        fun a b => by
          rw [stateToMatrix_apply]
          fin_cases a <;> exact polyTimeComputableReal_half
      exact h i j
    · have h : ∀ (a : Fin 4) (b : Fin 1),
          PolyTimeComputableReal (stateToMatrix (d := 4) (d0 := 1) ![1, 0, 1, -1] a b) :=
        fun a b => by
          rw [stateToMatrix_apply]
          fin_cases a
          · exact polyTimeComputableReal_one
          · exact polyTimeComputableReal_zero
          · exact polyTimeComputableReal_one
          · exact polyTimeComputableReal_neg_one
      exact h i j
    · have h : ∀ (a : Fin 4) (b : Fin 1),
          PolyTimeComputableReal (stateToMatrix (d := 4) (d0 := 1) ![1, -1, 1, 0] a b) :=
        fun a b => by
          rw [stateToMatrix_apply]
          fin_cases a
          · exact polyTimeComputableReal_one
          · exact polyTimeComputableReal_neg_one
          · exact polyTimeComputableReal_one
          · exact polyTimeComputableReal_zero
      exact h i j
    · exact boolPermMat_entry_computable 1 notPerm i j
    · exact boolPermMat_entry_computable 2 cnotPerm i j
    · exact boolPermMat_entry_computable 2 swapPerm i j
    · exact boolPermMat_entry_computable 3 toffoliPerm i j
    · have h : ∀ (a : Fin 1) (b : Fin 2),
          PolyTimeComputableReal (effectToMatrix (d := 2) (d0 := 1) ![1, 1] a b) := fun a b => by
        rw [effectToMatrix_apply]
        fin_cases b <;> exact polyTimeComputableReal_one
      exact h i j
    · fin_cases r <;> dsimp only
      · have h0 : ∀ (a : Fin 1) (b : Fin 2),
            PolyTimeComputableReal (effectToMatrix (d := 2) (d0 := 1) ![1, 0] a b) :=
          fun a b => by
            rw [effectToMatrix_apply]
            fin_cases b
            · exact polyTimeComputableReal_one
            · exact polyTimeComputableReal_zero
        exact h0 i j
      · have h1 : ∀ (a : Fin 1) (b : Fin 2),
            PolyTimeComputableReal (effectToMatrix (d := 2) (d0 := 1) ![0, 1] a b) :=
          fun a b => by
            rw [effectToMatrix_apply]
            fin_cases b
            · exact polyTimeComputableReal_zero
            · exact polyTimeComputableReal_one
        exact h1 i j

/-! ### Part 5: Explicit action of foliated `affineGateSet` layers on bitstring vectors -/

/-- Exact matrix-vector action of `I_L ⊗ T ⊗ I_R` on a vector `v : Fin (2 ^ (L + inN + R)) → ℝ`
evaluated at a three-block bitstring `appendBits xL (appendBits xM xR)`. -/
theorem layerTransf_mulVec_bitsEquiv {L inN outN R : ℕ}
    (T : Matrix (Fin (2 ^ outN)) (Fin (2 ^ inN)) ℝ)
    (v : Fin (2 ^ (L + (inN + R))) → ℝ)
    (xL : Fin L → Bool) (xM : Fin outN → Bool) (xR : Fin R → Bool) :
    let u0 : affineCircuitTheory.Sys := ()
    let left : List affineCircuitTheory.Sys := List.replicate L u0
    let right : List affineCircuitTheory.Sys := List.replicate R u0
    let inS : List affineCircuitTheory.Sys := List.replicate inN u0
    let outS : List affineCircuitTheory.Sys := List.replicate outN u0
    have hIn : affineCircuitTheory.dim (left ++ (inS ++ right)) = 2 ^ (L + (inN + R)) := by
      change 2 ^ (left ++ (inS ++ right)).length = 2 ^ (L + (inN + R))
      simp [left, inS, right]
    have hOut : affineCircuitTheory.dim (left ++ (outS ++ right)) = 2 ^ (L + (outN + R)) := by
      change 2 ^ (left ++ (outS ++ right)).length = 2 ^ (L + (outN + R))
      simp [left, outS, right]
    have hOutD : affineCircuitTheory.dim outS = 2 ^ outN := by
      change 2 ^ outS.length = 2 ^ outN
      simp [outS]
    have hInD : affineCircuitTheory.dim inS = 2 ^ inN := by
      change 2 ^ inS.length = 2 ^ inN
      simp [inS]
    let T' : Matrix (Fin (affineCircuitTheory.dim outS))
        (Fin (affineCircuitTheory.dim inS)) ℝ :=
      Matrix.of fun a b => T (a.cast hOutD) (b.cast hInD)
    (affineCircuitTheory.toGPT.layerTransf left right T').mulVec
      (v ∘ Fin.cast hIn)
      ((bitsEquiv (L + (outN + R)) (appendBits xL (appendBits xM xR))).cast hOut.symm) =
    ∑ yM : Fin inN → Bool,
      T (bitsEquiv outN xM) (bitsEquiv inN yM) *
        v (bitsEquiv (L + (inN + R)) (appendBits xL (appendBits yM xR))) := by
  intro u0 left right inS outS hIn hOut hOutD hInD T'
  have hdR : affineCircuitTheory.dim right = 2 ^ R := by
    change 2 ^ right.length = 2 ^ R
    simp [right]
  let iIdx : Fin (affineCircuitTheory.dim (left ++ (outS ++ right))) :=
    (bitsEquiv (L + (outN + R)) (appendBits xL (appendBits xM xR))).cast hOut.symm
  have hIval : iIdx.val =
      (bitsEquiv L xL).val * (2 ^ outN * 2 ^ R) +
        (bitsEquiv outN xM).val * 2 ^ R + (bitsEquiv R xR).val := by
    change ((bitsEquiv (L + (outN + R)) (appendBits xL (appendBits xM xR))).cast hOut.symm).val = _
    rw [Fin.val_cast]
    exact bitsEquiv_three_val xL xM xR
  have h2R_pos : 0 < 2 ^ R := by positivity
  have h2OR_pos : 0 < 2 ^ outN * 2 ^ R := by positivity
  have h2IR_pos : 0 < 2 ^ inN * 2 ^ R := by positivity
  have hxR_lt : (bitsEquiv R xR).val < 2 ^ R := (bitsEquiv R xR).isLt
  have hxM_lt : (bitsEquiv outN xM).val < 2 ^ outN := (bitsEquiv outN xM).isLt
  have hiL : iIdx.val / (2 ^ outN * 2 ^ R) = (bitsEquiv L xL).val := by
    rw [hIval, add_assoc, mul_comm (bitsEquiv L xL).val]
    have hrem : (bitsEquiv outN xM).val * 2 ^ R + (bitsEquiv R xR).val < 2 ^ outN * 2 ^ R := by
      nlinarith
    rw [Nat.mul_add_div h2OR_pos, Nat.div_eq_of_lt hrem, add_zero]
  have hiMid : (iIdx.val % (2 ^ outN * 2 ^ R)) / 2 ^ R = (bitsEquiv outN xM).val := by
    rw [hIval, add_assoc, mul_comm (bitsEquiv L xL).val]
    have hrem : (bitsEquiv outN xM).val * 2 ^ R + (bitsEquiv R xR).val < 2 ^ outN * 2 ^ R := by
      nlinarith
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem, mul_comm (bitsEquiv outN xM).val,
      Nat.mul_add_div h2R_pos, Nat.div_eq_of_lt hxR_lt, add_zero]
  have hiR : iIdx.val % 2 ^ R = (bitsEquiv R xR).val := by
    rw [hIval]
    have h1 : (bitsEquiv L xL).val * (2 ^ outN * 2 ^ R) + (bitsEquiv outN xM).val * 2 ^ R =
        ((bitsEquiv L xL).val * 2 ^ outN + (bitsEquiv outN xM).val) * 2 ^ R := by ring
    rw [h1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hxR_lt]
  dsimp only [Matrix.mulVec, dotProduct]
  let eJ : Fin (affineCircuitTheory.dim (left ++ (inS ++ right))) ≃
      (Fin L → Bool) × (Fin inN → Bool) × (Fin R → Bool) :=
    { toFun := fun j =>
        let w := (bitsEquiv (L + (inN + R))).symm (j.cast hIn)
        (fun a => w ⟨a.val, by omega⟩,
         fun b => w ⟨L + b.val, by omega⟩,
         fun c => w ⟨L + inN + c.val, by omega⟩)
      invFun := fun t =>
        (bitsEquiv (L + (inN + R)) (appendBits t.1 (appendBits t.2.1 t.2.2))).cast hIn.symm
      left_inv := fun j => by
        ext
        have hfun : appendBits
            (fun a : Fin L =>
              ((bitsEquiv (L + (inN + R))).symm (j.cast hIn)) ⟨a.val, by omega⟩)
            (appendBits
              (fun b : Fin inN =>
                ((bitsEquiv (L + (inN + R))).symm (j.cast hIn)) ⟨L + b.val, by omega⟩)
              (fun c : Fin R =>
                ((bitsEquiv (L + (inN + R))).symm (j.cast hIn)) ⟨L + inN + c.val, by omega⟩)) =
            (bitsEquiv (L + (inN + R))).symm (j.cast hIn) := by
          funext k
          dsimp only [appendBits]
          by_cases hk1 : k.val < L
          · simp only [hk1, ↓reduceDIte]
          · simp only [hk1, ↓reduceDIte]
            by_cases hk2 : k.val - L < inN
            · simp only [hk2, ↓reduceDIte]
              exact congrArg _ (Fin.ext (by dsimp only; omega))
            · simp only [hk2, ↓reduceDIte]
              exact congrArg _ (Fin.ext (by dsimp only; omega))
        change (bitsEquiv (L + (inN + R)) _).val = j.val
        rw [hfun, Equiv.apply_symm_apply]
        rfl
      right_inv := fun ⟨a, b, c⟩ => by
        dsimp only
        have hcast :
            ((bitsEquiv (L + (inN + R)) (appendBits a (appendBits b c))).cast hIn.symm).cast hIn =
            bitsEquiv (L + (inN + R)) (appendBits a (appendBits b c)) := by ext; rfl
        rw [hcast, Equiv.symm_apply_apply]
        refine Prod.ext (funext fun k => ?_) (Prod.ext (funext fun k => ?_) (funext fun k => ?_))
        · simp [appendBits, k.isLt]
        · have h1 : ¬ (L + k.val < L) := by omega
          have h2 : L + k.val - L < inN := by omega
          simp only [appendBits, h1, h2, ↓reduceDIte]
          exact congrArg b (Fin.ext (by dsimp only; omega))
        · have h1 : ¬ (L + inN + k.val < L) := by omega
          have h2 : ¬ (L + inN + k.val - L < inN) := by omega
          simp only [appendBits, h1, h2, ↓reduceDIte]
          exact congrArg c (Fin.ext (by dsimp only; omega)) }
  rw [Fintype.sum_equiv eJ _ (fun t =>
      (affineCircuitTheory.toGPT.layerTransf left right T') iIdx (eJ.symm t) *
        v (bitsEquiv (L + (inN + R)) (appendBits t.1 (appendBits t.2.1 t.2.2))))
    fun j => by
      have hj : eJ.symm (eJ j) = j := eJ.symm_apply_apply j
      have harg : j.cast hIn =
          bitsEquiv (L + (inN + R))
            (appendBits (eJ j).1 (appendBits (eJ j).2.1 (eJ j).2.2)) := by
        have h1 := congrArg (fun x => x.cast hIn) hj.symm
        simpa [eJ] using h1
      simp only [hj, Function.comp_apply, harg]
      rfl]
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single xL]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun yM _ => ?_
    rw [Fintype.sum_eq_single xR]
    · have hentry := affineCircuitTheory.layerTransf_entry left right T' iIdx
        (eJ.symm (xL, yM, xR))
      dsimp only at hentry
      have hjval : (eJ.symm (xL, yM, xR)).val =
          (bitsEquiv L xL).val * (2 ^ inN * 2 ^ R) +
            (bitsEquiv inN yM).val * 2 ^ R + (bitsEquiv R xR).val := by
        change ((bitsEquiv (L + (inN + R)) (appendBits xL (appendBits yM xR))).cast hIn.symm).val =
          _
        rw [Fin.val_cast]
        exact bitsEquiv_three_val xL yM xR
      have hyM_lt : (bitsEquiv inN yM).val < 2 ^ inN := (bitsEquiv inN yM).isLt
      have hjL : (eJ.symm (xL, yM, xR)).val / (2 ^ inN * 2 ^ R) = (bitsEquiv L xL).val := by
        rw [hjval, add_assoc, mul_comm (bitsEquiv L xL).val]
        have hrem : (bitsEquiv inN yM).val * 2 ^ R + (bitsEquiv R xR).val < 2 ^ inN * 2 ^ R := by
          nlinarith
        rw [Nat.mul_add_div h2IR_pos, Nat.div_eq_of_lt hrem, add_zero]
      have hjMid : ((eJ.symm (xL, yM, xR)).val % (2 ^ inN * 2 ^ R)) / 2 ^ R =
          (bitsEquiv inN yM).val := by
        rw [hjval, add_assoc, mul_comm (bitsEquiv L xL).val]
        have hrem : (bitsEquiv inN yM).val * 2 ^ R + (bitsEquiv R xR).val < 2 ^ inN * 2 ^ R := by
          nlinarith
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem, mul_comm (bitsEquiv inN yM).val,
          Nat.mul_add_div h2R_pos, Nat.div_eq_of_lt hxR_lt, add_zero]
      have hjR : (eJ.symm (xL, yM, xR)).val % 2 ^ R = (bitsEquiv R xR).val := by
        rw [hjval]
        have h1 : (bitsEquiv L xL).val * (2 ^ inN * 2 ^ R) + (bitsEquiv inN yM).val * 2 ^ R =
            ((bitsEquiv L xL).val * 2 ^ inN + (bitsEquiv inN yM).val) * 2 ^ R := by ring
        rw [h1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hxR_lt]
      have hcond :
          iIdx.val / (affineCircuitTheory.dim outS * affineCircuitTheory.dim right) =
            (eJ.symm (xL, yM, xR)).val /
              (affineCircuitTheory.dim inS * affineCircuitTheory.dim right) ∧
          iIdx.val % affineCircuitTheory.dim right =
            (eJ.symm (xL, yM, xR)).val % affineCircuitTheory.dim right := by
        rw [hOutD, hInD, hdR, hiL, hjL, hiR, hjR]
        exact ⟨rfl, rfl⟩
      simp only [hcond.1, hcond.2, and_self, ↓reduceDIte] at hentry
      rw [hentry]
      dsimp only [T', Matrix.of_apply]
      congr 1
      have ha : (⟨(iIdx.val % (affineCircuitTheory.dim outS * affineCircuitTheory.dim right)) /
          affineCircuitTheory.dim right, by rw [hOutD, hdR, hiMid]; exact hxM_lt⟩ :
          Fin (affineCircuitTheory.dim outS)).cast hOutD =
          bitsEquiv outN xM := Fin.ext (by simp [hOutD, hdR, hiMid])
      have hb : (⟨((eJ.symm (xL, yM, xR)).val %
          (affineCircuitTheory.dim inS * affineCircuitTheory.dim right)) /
          affineCircuitTheory.dim right, by rw [hInD, hdR, hjMid]; exact hyM_lt⟩ :
          Fin (affineCircuitTheory.dim inS)).cast hInD =
          bitsEquiv inN yM := Fin.ext (by simp [hInD, hdR, hjMid])
      rw [ha, hb]
    · intro yR hyR
      have hentry := affineCircuitTheory.layerTransf_entry left right T' iIdx
        (eJ.symm (xL, yM, yR))
      dsimp only at hentry
      have hjval : (eJ.symm (xL, yM, yR)).val =
          (bitsEquiv L xL).val * (2 ^ inN * 2 ^ R) +
            (bitsEquiv inN yM).val * 2 ^ R + (bitsEquiv R yR).val := by
        change ((bitsEquiv (L + (inN + R)) (appendBits xL (appendBits yM yR))).cast hIn.symm).val =
          _
        rw [Fin.val_cast]
        exact bitsEquiv_three_val xL yM yR
      have hjR : (eJ.symm (xL, yM, yR)).val % 2 ^ R = (bitsEquiv R yR).val := by
        rw [hjval]
        have h1 : (bitsEquiv L xL).val * (2 ^ inN * 2 ^ R) + (bitsEquiv inN yM).val * 2 ^ R =
            ((bitsEquiv L xL).val * 2 ^ inN + (bitsEquiv inN yM).val) * 2 ^ R := by ring
        rw [h1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (bitsEquiv R yR).isLt]
      have hne : (bitsEquiv R xR).val ≠ (bitsEquiv R yR).val := fun h =>
        hyR ((bitsEquiv R).injective (Fin.ext h)).symm
      have hfalse : ¬ (
          iIdx.val / (affineCircuitTheory.dim outS * affineCircuitTheory.dim right) =
            (eJ.symm (xL, yM, yR)).val /
              (affineCircuitTheory.dim inS * affineCircuitTheory.dim right) ∧
          iIdx.val % affineCircuitTheory.dim right =
            (eJ.symm (xL, yM, yR)).val % affineCircuitTheory.dim right) := fun h => by
        have h2 := h.2
        rw [hdR, hiR, hjR] at h2
        exact hne h2
      simp only [hfalse, ↓reduceDIte] at hentry
      rw [hentry, zero_mul]
  · intro yL hyL
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun yM _ => Finset.sum_eq_zero fun yR _ => ?_
    have hentry := affineCircuitTheory.layerTransf_entry left right T' iIdx
      (eJ.symm (yL, yM, yR))
    dsimp only at hentry
    have hjval : (eJ.symm (yL, yM, yR)).val =
        (bitsEquiv L yL).val * (2 ^ inN * 2 ^ R) +
          (bitsEquiv inN yM).val * 2 ^ R + (bitsEquiv R yR).val := by
      change ((bitsEquiv (L + (inN + R)) (appendBits yL (appendBits yM yR))).cast hIn.symm).val = _
      rw [Fin.val_cast]
      exact bitsEquiv_three_val yL yM yR
    have hyM_lt : (bitsEquiv inN yM).val < 2 ^ inN := (bitsEquiv inN yM).isLt
    have hyR_lt : (bitsEquiv R yR).val < 2 ^ R := (bitsEquiv R yR).isLt
    have hjL : (eJ.symm (yL, yM, yR)).val / (2 ^ inN * 2 ^ R) = (bitsEquiv L yL).val := by
      rw [hjval, add_assoc, mul_comm (bitsEquiv L yL).val]
      have hrem : (bitsEquiv inN yM).val * 2 ^ R + (bitsEquiv R yR).val < 2 ^ inN * 2 ^ R := by
        nlinarith
      rw [Nat.mul_add_div h2IR_pos, Nat.div_eq_of_lt hrem, add_zero]
    have hne : (bitsEquiv L xL).val ≠ (bitsEquiv L yL).val := fun h =>
      hyL ((bitsEquiv L).injective (Fin.ext h)).symm
    have hfalse : ¬ (
        iIdx.val / (affineCircuitTheory.dim outS * affineCircuitTheory.dim right) =
          (eJ.symm (yL, yM, yR)).val /
            (affineCircuitTheory.dim inS * affineCircuitTheory.dim right) ∧
        iIdx.val % affineCircuitTheory.dim right =
          (eJ.symm (yL, yM, yR)).val % affineCircuitTheory.dim right) := fun h => by
      have h1 := h.1
      rw [hOutD, hInD, hdR, hiL, hjL] at h1
      exact hne h1
    simp only [hfalse, ↓reduceDIte] at hentry
    rw [hentry, zero_mul]

end Papers.arxiv_2108_11454
