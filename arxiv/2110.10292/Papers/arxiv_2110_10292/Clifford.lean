module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vlad Gheorghiu, Michele Mosca, Priyanka
   Mukhopadhyay, "T-count and T-depth of any multi-qubit unitary", arXiv:2110.10292,
   https://arxiv.org/abs/2110.10292, DOI: https://doi.org/10.1038/s41534-022-00651-y. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Papers.arxiv_2110_10292.Pauli

import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Multi-Qubit Clifford Group, Pauli Conjugation, and Fact A.1

This module formalizes the $n$-qubit Clifford group $\mathcal{C}_n = \langle H, S, \mathrm{CNOT}
\rangle$ from Gheorghiu, Mosca, and Mukhopadhyay, *"T-count and T-depth of any multi-qubit
unitary"* (`arXiv:2110.10292`), Appendix A.1:

* Pauli-normalization $C P C^\dagger = (-1)^b P'$ (`main.tex`, L853–856);
* **Fact A.1** (`\label{fact:cliffConj}`, `main.tex` L858–861): transitivity of $\mathcal{C}_n$ on
  $\mathcal{P}_n \setminus \{\mathbb{I}\}$ with an explicit $O(n)$-gate $\{H, S, \mathrm{CNOT}\}$
  circuit;
* **CNOT realization of $\mathrm{SL}_n(\mathbb{F}_2)$**: every invertible $\mathbb{F}_2$-linear
  basis permutation $|x\rangle \mapsto |Ax\rangle$ lies in $\mathcal{C}_n$.

## Main definitions

* `Papers.arxiv_2110_10292.phaseS`: single-qubit phase gate $S = T^2 = \mathrm{diag}(1, i)$.
* `Papers.arxiv_2110_10292.wire2`: two-qubit wire embedding `Fin 2 ↪ Fin n`.
* `Papers.arxiv_2110_10292.placedH`, `placedS`, `placedCNOT`, `cliffordGroup`,
  `cliffordCircuitGateSet`: generators and subgroup $\mathcal{C}_n \le \mathcal{U}_n$.
* `Papers.arxiv_2110_10292.linearPermGate`: reversible linear unitary
  $|x\rangle \mapsto |Ax\rangle$ for $A \in \mathrm{SL}_n(\mathbb{F}_2)$.

## Main results

* `Papers.arxiv_2110_10292.clifford_conj_pauli`: every $C \in \mathcal{C}_n$ maps every
  $P \in \mathcal{P}_n$ to $(-1)^b P'$.
* `Papers.arxiv_2110_10292.fact_cliffConj`,
  `Papers.arxiv_2110_10292.fact_cliffConj_circuit`: Fact A.1.
* `Papers.arxiv_2110_10292.linearPermGate_mem_cliffordGroup`: every $\mathrm{SL}_n(\mathbb{F}_2)$
  linear permutation unitary lies in $\mathcal{C}_n$.
-/

public section

namespace Papers.arxiv_2110_10292

open Matrix Finset Cslib.Quantum

/-! ### Single-qubit phase gate $S = T^2$ and wire embeddings -/

/-- Single-qubit phase gate $S = T^2 = \mathrm{diag}(1, i)$ (`main.tex`, L846–849, L905). -/
noncomputable def phaseS : Gate 1 := Gate.phaseT * Gate.phaseT

private lemma exp_I_pi_div_four_sq :
    Complex.exp (Complex.I * (Real.pi / 4)) * Complex.exp (Complex.I * (Real.pi / 4)) =
      Complex.I := by
  rw [← Complex.exp_add]
  have harg : Complex.I * ((Real.pi : ℂ) / 4) + Complex.I * ((Real.pi : ℂ) / 4) =
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_mul_I]
  simp only [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.cos_pi_div_two,
    Complex.sin_pi_div_two, zero_add, one_mul]

theorem phaseS_apply (y x : Fin 1 → Bool) :
    phaseS.val y x = if y 0 = x 0 then (if x 0 then Complex.I else 1) else 0 := by
  change (Gate.phaseT.val * Gate.phaseT.val) y x = _
  rw [Matrix.mul_apply]
  let eqv1 : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
  rw [Fintype.sum_equiv eqv1 _ (fun b : Bool ↦
    (if y 0 = b then (if b then Complex.exp (Complex.I * (Real.pi / 4)) else 1) else 0) *
      (if b = x 0 then (if x 0 then Complex.exp (Complex.I * (Real.pi / 4)) else 1) else 0))
    (fun z ↦ by simp [Gate.phaseT_apply, eqv1])]
  rw [Fintype.sum_bool]
  cases hy : y 0 <;> cases hx : x 0 <;> simp [exp_I_pi_div_four_sq]

theorem phaseS_eq_phaseT_sq : phaseS = Gate.phaseT * Gate.phaseT := by rfl

theorem phaseS_mul_self : phaseS * phaseS = Gate.pauliZ := by
  apply Subtype.ext
  ext y x
  change (phaseS.val * phaseS.val) y x = Gate.pauliZ.val y x
  rw [Matrix.mul_apply, Gate.pauliZ_apply]
  let eqv1 : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
  rw [Fintype.sum_equiv eqv1 _ (fun b : Bool ↦
    (if y 0 = b then (if b then Complex.I else 1) else 0) *
      (if b = x 0 then (if x 0 then Complex.I else 1) else 0))
    (fun z ↦ by simp [phaseS_apply, eqv1])]
  rw [Fintype.sum_bool]
  cases hy : y 0 <;> cases hx : x 0 <;> simp

theorem phaseS_pow_four : phaseS ^ 4 = 1 := by
  have hZ2 : Gate.pauliZ * Gate.pauliZ = 1 := by
    apply Subtype.ext
    ext y x
    change (Gate.pauliZ.val * Gate.pauliZ.val) y x = (1 : Matrix (Fin 1 → Bool) _ ℂ) y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    let eqv1 : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
    rw [Fintype.sum_equiv eqv1 _ (fun b : Bool ↦
      (if y 0 = b then (if y 0 then (-1 : ℂ) else 1) else 0) *
        (if b = x 0 then (if b then (-1 : ℂ) else 1) else 0))
      (fun z ↦ by simp [Gate.pauliZ_apply, eqv1])]
    rw [Fintype.sum_bool]
    have heq : (y = x) ↔ y 0 = x 0 :=
      ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩
    rw [if_congr heq rfl rfl]
    cases hy : y 0 <;> cases hx : x 0 <;> simp
  calc phaseS ^ 4 = (phaseS * phaseS) * (phaseS * phaseS) := by simp [pow_succ, mul_assoc]
    _ = Gate.pauliZ * Gate.pauliZ := by rw [phaseS_mul_self]
    _ = 1 := hZ2

theorem phaseS_inv : phaseS⁻¹ = phaseS ^ 3 := by
  apply inv_eq_of_mul_eq_one_right
  calc phaseS * phaseS ^ 3 = phaseS ^ 4 := by group
    _ = 1 := phaseS_pow_four

theorem phaseT_pow_eight : Gate.phaseT ^ 8 = 1 := by
  calc Gate.phaseT ^ 8 = (Gate.phaseT * Gate.phaseT) ^ 4 := by simp [pow_succ, mul_assoc]
    _ = phaseS ^ 4 := rfl
    _ = 1 := phaseS_pow_four

theorem phaseT_inv : Gate.phaseT⁻¹ = Gate.phaseT ^ 7 := by
  apply inv_eq_of_mul_eq_one_right
  calc Gate.phaseT * Gate.phaseT ^ 7 = Gate.phaseT ^ 8 := by group
    _ = 1 := phaseT_pow_eight

/-- Two-qubit wire embedding mapping `0 ↦ c`, `1 ↦ t` for distinct qubits `c ≠ t`. -/
def wire2 {n : ℕ} (c t : Fin n) (h : c ≠ t) : Fin 2 ↪ Fin n :=
  ⟨fun i ↦ if i = 0 then c else t, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩

@[simp] theorem wire2_zero {n : ℕ} (c t : Fin n) (h : c ≠ t) : wire2 c t h 0 = c := by rfl
@[simp] theorem wire2_one {n : ℕ} (c t : Fin n) (h : c ≠ t) : wire2 c t h 1 = t := by rfl

/-! ### The Clifford group $\mathcal{C}_n$ -/

/-- Hadamard gate $H_{(q)}$ placed on qubit `q`. -/
noncomputable def placedH {n : ℕ} (q : Fin n) : Gate n := place (wire1 q) Gate.hadamard

/-- Phase gate $S_{(q)}$ placed on qubit `q`. -/
noncomputable def placedS {n : ℕ} (q : Fin n) : Gate n := place (wire1 q) phaseS

/-- Controlled-NOT gate $\mathrm{CNOT}_{(c, t)}$ with control `c` and target `t` (`c ≠ t`). -/
noncomputable def placedCNOT {n : ℕ} (c t : Fin n) (h : c ≠ t) : Gate n :=
  place (wire2 c t h) Gate.cnot

/-- Elementary Clifford generator set $\{H_{(i)}, S_{(i)}, \mathrm{CNOT}_{(i, j)}\}$
(`main.tex`, Appendix A.1, L836–851). -/
def cliffordGenSet (n : ℕ) : Set (Gate n) :=
  {U | (∃ q : Fin n, U = placedH q) ∨
       (∃ q : Fin n, U = placedS q) ∨
       (∃ (c t : Fin n) (h : c ≠ t), U = placedCNOT c t h)}

/-- The $n$-qubit Clifford group $\mathcal{C}_n = \langle H_{(i)}, S_{(i)}, \mathrm{CNOT}_{(i,j)}
\rangle \le \mathcal{U}_n$ (`main.tex`, Appendix A.1). -/
def cliffordGroup (n : ℕ) : Subgroup (Gate n) := Subgroup.closure (cliffordGenSet n)

/-- Elementary Clifford circuit gate set $\{H, S, \mathrm{CNOT}\}$ for `Cslib.Quantum.Circuit`. -/
noncomputable def cliffordCircuitGateSet : Set (Σ k, Gate k) :=
  {⟨1, Gate.hadamard⟩, ⟨1, phaseS⟩, ⟨2, Gate.cnot⟩}

theorem placedH_eq_place {n : ℕ} (q : Fin n) :
    placedH q = place (wire1 q) Gate.hadamard := by rfl

theorem placedS_eq_place {n : ℕ} (q : Fin n) :
    placedS q = place (wire1 q) phaseS := by rfl

theorem placedCNOT_eq_place {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    placedCNOT c t h = place (wire2 c t h) Gate.cnot := by rfl

theorem mem_cliffordCircuitGateSet_iff (g : Σ k, Gate k) :
    g ∈ cliffordCircuitGateSet ↔
      g = ⟨1, Gate.hadamard⟩ ∨ g = ⟨1, phaseS⟩ ∨ g = ⟨2, Gate.cnot⟩ := by
  simp [cliffordCircuitGateSet]

theorem placedH_mem_cliffordGroup {n : ℕ} (q : Fin n) : placedH q ∈ cliffordGroup n :=
  Subgroup.subset_closure (Or.inl ⟨q, rfl⟩)

theorem placedS_mem_cliffordGroup {n : ℕ} (q : Fin n) : placedS q ∈ cliffordGroup n :=
  Subgroup.subset_closure (Or.inr (Or.inl ⟨q, rfl⟩))

theorem placedCNOT_mem_cliffordGroup {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    placedCNOT c t h ∈ cliffordGroup n :=
  Subgroup.subset_closure (Or.inr (Or.inr ⟨c, t, h, rfl⟩))

/-- Induction principle for membership in the $n$-qubit Clifford group $\mathcal{C}_n$. -/
theorem cliffordGroup_induction {n : ℕ} {p : (C : Gate n) → C ∈ cliffordGroup n → Prop}
    (hH : ∀ q, p (placedH q) (placedH_mem_cliffordGroup q))
    (hS : ∀ q, p (placedS q) (placedS_mem_cliffordGroup q))
    (hCNOT : ∀ c t (h : c ≠ t), p (placedCNOT c t h) (placedCNOT_mem_cliffordGroup c t h))
    (one : p 1 (cliffordGroup n).one_mem)
    (mul : ∀ x y hx hy, p x hx → p y hy → p (x * y) ((cliffordGroup n).mul_mem hx hy))
    (inv : ∀ x hx, p x hx → p x⁻¹ ((cliffordGroup n).inv_mem hx))
    {C : Gate n} (hC : C ∈ cliffordGroup n) : p C hC := by
  refine Subgroup.closure_induction (p := p) ?_ one mul inv hC
  intro U hU
  rcases hU with ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨c, t, h, rfl⟩
  · exact hH q
  · exact hS q
  · exact hCNOT c t h

theorem placedH_mul_self {n : ℕ} (q : Fin n) : placedH q * placedH q = 1 := by
  rw [placedH, ← map_mul, Gate.hadamard_mul_self, map_one]

theorem placedCNOT_mul_self {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    placedCNOT c t h * placedCNOT c t h = 1 := by
  have hcnot2 : Gate.cnot * Gate.cnot = 1 := by
    apply Subtype.ext
    change Gate.cnot.val * Gate.cnot.val = 1
    rw [Gate.cnot_eq_submatrix_cnotMatrix, Matrix.submatrix_mul_equiv, Gate.cnotMatrix_mul_self,
      Matrix.submatrix_one_equiv]
  rw [placedCNOT, ← map_mul, hcnot2, map_one]

/-- Every circuit over $\{H, S, \mathrm{CNOT}\}$ evaluates to a unitary in $\mathcal{C}_n$. -/
theorem circuit_matrix_mem_cliffordGroup {n : ℕ} {C : Circuit n}
    (hC : Circuit.IsOver cliffordCircuitGateSet C) :
    Circuit.matrix C ∈ cliffordGroup n := by
  induction C with
  | nil => exact (cliffordGroup n).one_mem
  | cons g C ih =>
    rw [Circuit.matrix_cons]
    refine (cliffordGroup n).mul_mem (ih fun g' hg' ↦ hC g' (List.mem_cons_of_mem g hg')) ?_
    have hg := hC g (List.mem_cons_self ..)
    simp only [cliffordCircuitGateSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with h1 | h2 | h3
    · rcases g with ⟨arity, gate, wires⟩
      cases h1
      have hw : wires = wire1 (wires 0) := by
        ext i; rw [Fin.eq_zero i]; simp
      rw [PlacedGate.matrix, hw]
      exact placedH_mem_cliffordGroup (wires 0)
    · rcases g with ⟨arity, gate, wires⟩
      cases h2
      have hw : wires = wire1 (wires 0) := by
        ext i; rw [Fin.eq_zero i]; simp
      rw [PlacedGate.matrix, hw]
      exact placedS_mem_cliffordGroup (wires 0)
    · rcases g with ⟨arity, gate, wires⟩
      cases h3
      have hne : wires 0 ≠ wires 1 := fun h ↦ by
        have := wires.injective h; exact zero_ne_one this
      have hw : wires = wire2 (wires 0) (wires 1) hne := by
        ext i; fin_cases i <;> rfl
      rw [PlacedGate.matrix, hw]
      exact placedCNOT_mem_cliffordGroup (wires 0) (wires 1) hne

/-! ### Local conjugation helpers for 1-qubit and 2-qubit placed gates -/

private lemma wire1_off_iff {n : ℕ} (q : Fin n) (y u : Fin n → Bool) :
    (∀ j : Fin n, (¬∃ i : Fin 1, wire1 q i = j) → y j = u j) ↔
      u = Function.update y q (u q) := by
  constructor
  · intro h
    funext j
    by_cases hj : j = q
    · subst hj; simp
    · rw [Function.update_of_ne hj]
      exact (h j (fun ⟨i, hi⟩ ↦ hj (by simpa using hi.symm))).symm
  · intro hu j hj
    have hjq : j ≠ q := fun h ↦ hj ⟨(0 : Fin 1), by simp [h]⟩
    rw [hu, Function.update_of_ne hjq]

/-- General 1-qubit placement conjugation on an $n$-qubit Pauli matrix. -/
theorem place_wire1_conj_pauliMat {n : ℕ} (q : Fin n) (U : Gate 1)
    {a b : SinglePauli} {c : ℂ}
    (h1 : ∀ y₀ x₀ : Bool,
      ∑ u₀ : Bool, ∑ v₀ : Bool,
        U.val (fun _ ↦ y₀) (fun _ ↦ u₀) * SinglePauli.toMatrix a u₀ v₀ *
          star (U.val (fun _ ↦ x₀) (fun _ ↦ v₀)) =
        c * SinglePauli.toMatrix b y₀ x₀)
    (p : PauliLabel n) (hp : p q = a) :
    (place (wire1 q) U).val * pauliMat p * (place (wire1 q) U).valᴴ =
      c • pauliMat (Function.update p q b) := by
  ext y x
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, pauliMat_apply]
  have hleft : ∀ v : Fin n → Bool,
      ((place (wire1 q) U).val * pauliMat p) y v =
        ∑ u₀ : Bool, U.val (fun _ ↦ y q) (fun _ ↦ u₀) *
          pauliMat p (Function.update y q u₀) v := fun v ↦ by
    rw [Matrix.mul_apply]
    have hsum :
        (∑ u : Fin n → Bool, (place (wire1 q) U).val y u * pauliMat p u v) =
          ∑ u : Fin n → Bool,
            if u = Function.update y q (u q) then
              U.val (fun _ ↦ y q) (fun _ ↦ u q) * pauliMat p u v
            else 0 := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [place_apply, if_congr (wire1_off_iff q y u) rfl rfl]
      split_ifs
      · have hyc : y ∘ wire1 q = fun _ ↦ y q := funext fun _ ↦ by simp
        have huc : u ∘ wire1 q = fun _ ↦ u q := funext fun _ ↦ by simp
        rw [hyc, huc]
      · simp
    rw [hsum, ← Finset.sum_filter]
    refine Finset.sum_nbij' (fun u ↦ u q) (fun u₀ ↦ Function.update y q u₀)
      (fun _ _ ↦ mem_univ _) (fun u₀ _ ↦ by simp)
      (fun u hu ↦ (mem_filter.mp hu).2.symm)
      (fun u₀ _ ↦ Function.update_self q u₀ y)
      (fun u hu ↦ by
        have hq := (mem_filter.mp hu).2
        conv_lhs => rw [hq]
        simp)
  have hright : ∀ v : Fin n → Bool,
      (place (wire1 q) U).valᴴ v x =
        if v = Function.update x q (v q) then
          star (U.val (fun _ ↦ x q) (fun _ ↦ v q))
        else 0 := fun v ↦ by
    rw [conjTranspose_apply, place_apply, if_congr (wire1_off_iff q x v) rfl rfl]
    split_ifs
    · have hxc : x ∘ wire1 q = fun _ ↦ x q := funext fun _ ↦ by simp
      have hvc : v ∘ wire1 q = fun _ ↦ v q := funext fun _ ↦ by simp
      rw [hxc, hvc]
    · simp
  simp_rw [hleft, hright]
  have hfilter :
      (∑ v : Fin n → Bool,
          (∑ u₀ : Bool, U.val (fun _ ↦ y q) (fun _ ↦ u₀) *
            pauliMat p (Function.update y q u₀) v) *
            (if v = Function.update x q (v q) then
              star (U.val (fun _ ↦ x q) (fun _ ↦ v q)) else 0)) =
        ∑ v₀ : Bool,
          (∑ u₀ : Bool, U.val (fun _ ↦ y q) (fun _ ↦ u₀) *
            pauliMat p (Function.update y q u₀) (Function.update x q v₀)) *
            star (U.val (fun _ ↦ x q) (fun _ ↦ v₀)) := by
    have hite :
        (∑ v : Fin n → Bool,
            (∑ u₀ : Bool, U.val (fun _ ↦ y q) (fun _ ↦ u₀) *
              pauliMat p (Function.update y q u₀) v) *
              (if v = Function.update x q (v q) then
                star (U.val (fun _ ↦ x q) (fun _ ↦ v q)) else 0)) =
          ∑ v ∈ univ.filter (fun v : Fin n → Bool ↦ v = Function.update x q (v q)),
            (∑ u₀ : Bool, U.val (fun _ ↦ y q) (fun _ ↦ u₀) *
              pauliMat p (Function.update y q u₀) v) *
              star (U.val (fun _ ↦ x q) (fun _ ↦ v q)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
    rw [hite]
    refine Finset.sum_nbij' (fun v ↦ v q) (fun v₀ ↦ Function.update x q v₀)
      (fun _ _ ↦ mem_univ _) (fun v₀ _ ↦ by simp)
      (fun v hv ↦ (mem_filter.mp hv).2.symm)
      (fun v₀ _ ↦ Function.update_self q v₀ x)
      (fun v hv ↦ by
        have hq := (mem_filter.mp hv).2
        conv_lhs => rw [hq]
        simp)
  rw [hfilter]
  set rest : ℂ := ∏ k ∈ univ.erase q, SinglePauli.toMatrix (p k) (y k) (x k)
  have hfactor : ∀ u₀ v₀ : Bool,
      pauliMat p (Function.update y q u₀) (Function.update x q v₀) =
        SinglePauli.toMatrix a u₀ v₀ * rest := fun u₀ v₀ ↦ by
    rw [pauliMat_apply, ← Finset.mul_prod_erase univ _ (mem_univ q)]
    simp only [hp, Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hkq : k ≠ q := (mem_erase.mp hk).1
    simp [Function.update_of_ne hkq]
  have hrhs : ∏ k : Fin n, SinglePauli.toMatrix (Function.update p q b k) (y k) (x k) =
      SinglePauli.toMatrix b (y q) (x q) * rest := by
    rw [← Finset.mul_prod_erase univ _ (mem_univ q), Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [Function.update_of_ne (mem_erase.mp hk).1]
  rw [hrhs]
  simp_rw [hfactor, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hpull :
      (∑ u₀ : Bool, ∑ v₀ : Bool,
          U.val (fun _ ↦ y q) (fun _ ↦ u₀) * (SinglePauli.toMatrix a u₀ v₀ * rest) *
            star (U.val (fun _ ↦ x q) (fun _ ↦ v₀))) =
        (∑ u₀ : Bool, ∑ v₀ : Bool,
          U.val (fun _ ↦ y q) (fun _ ↦ u₀) * SinglePauli.toMatrix a u₀ v₀ *
            star (U.val (fun _ ↦ x q) (fun _ ↦ v₀))) * rest := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u₀ _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v₀ _ ↦ ?_
    ring
  rw [hpull, h1 (y q) (x q), mul_assoc]

/-- Action of Hadamard $H$ on a single-qubit Pauli label. -/
@[expose] def hadamardPauli : SinglePauli → SinglePauli
  | .I => .I
  | .X => .Z
  | .Y => .Y
  | .Z => .X

/-- Sign of $H P H^\dagger$ (`true` means `-1`). -/
@[expose] def hadamardSign : SinglePauli → Bool
  | .Y => true
  | _ => false

/-- Action of phase gate $S$ on a single-qubit Pauli label. -/
@[expose] def phaseSPauli : SinglePauli → SinglePauli
  | .I => .I
  | .X => .Y
  | .Y => .X
  | .Z => .Z

/-- Sign of $S P S^\dagger$ (`true` means `-1`). -/
@[expose] def phaseSSign : SinglePauli → Bool
  | .Y => true
  | _ => false

@[simp] theorem hadamardPauli_I : hadamardPauli .I = .I := by rfl
@[simp] theorem hadamardPauli_Z : hadamardPauli .Z = .X := by rfl
@[simp] theorem hadamardSign_I : hadamardSign .I = false := by rfl
@[simp] theorem hadamardSign_Z : hadamardSign .Z = false := by rfl
@[simp] theorem phaseSPauli_I : phaseSPauli .I = .I := by rfl
@[simp] theorem phaseSPauli_Y : phaseSPauli .Y = .X := by rfl
@[simp] theorem phaseSPauli_Z : phaseSPauli .Z = .Z := by rfl
@[simp] theorem phaseSSign_I : phaseSSign .I = false := by rfl
@[simp] theorem phaseSSign_Y : phaseSSign .Y = true := by rfl
@[simp] theorem phaseSSign_Z : phaseSSign .Z = false := by rfl

private lemma hadamard_conj_single (a : SinglePauli) (y₀ x₀ : Bool) :
    ∑ u₀ : Bool, ∑ v₀ : Bool,
      Gate.hadamard.val (fun _ ↦ y₀) (fun _ ↦ u₀) * SinglePauli.toMatrix a u₀ v₀ *
        star (Gate.hadamard.val (fun _ ↦ x₀) (fun _ ↦ v₀)) =
      (if hadamardSign a then (-1 : ℂ) else 1) * SinglePauli.toMatrix (hadamardPauli a) y₀ x₀ := by
  have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = 1 / 2 := by
    rw [sq, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hconj : star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    simp
  cases a <;> cases y₀ <;> cases x₀ <;>
    simp only [Fintype.sum_bool, Gate.hadamard_apply, SinglePauli.toMatrix_I,
      SinglePauli.toMatrix_X, SinglePauli.toMatrix_Y, SinglePauli.toMatrix_Z,
      Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliY_apply, Cslib.Quantum.pauliZ_apply,
      hadamardSign, hadamardPauli, Matrix.one_apply,
      Bool.true_and, Bool.false_and, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true,
      Bool.not_true, Bool.not_false, star_mul', star_neg, star_one, hconj] <;>
    ring_nf <;> simp only [h2] <;> ring

theorem placedH_conj_pauliMat {n : ℕ} (q : Fin n) (p : PauliLabel n) :
    (placedH q).val * pauliMat p * (placedH q).valᴴ =
      (if hadamardSign (p q) then (-1 : ℂ) else 1) •
        pauliMat (Function.update p q (hadamardPauli (p q))) :=
  place_wire1_conj_pauliMat q Gate.hadamard (hadamard_conj_single (p q)) p rfl

private lemma phaseS_conj_single (a : SinglePauli) (y₀ x₀ : Bool) :
    ∑ u₀ : Bool, ∑ v₀ : Bool,
      phaseS.val (fun _ ↦ y₀) (fun _ ↦ u₀) * SinglePauli.toMatrix a u₀ v₀ *
        star (phaseS.val (fun _ ↦ x₀) (fun _ ↦ v₀)) =
      (if phaseSSign a then (-1 : ℂ) else 1) * SinglePauli.toMatrix (phaseSPauli a) y₀ x₀ := by
  cases a <;> cases y₀ <;> cases x₀ <;>
    simp [phaseS_apply, Cslib.Quantum.pauliX_apply,
      Cslib.Quantum.pauliY_apply, Cslib.Quantum.pauliZ_apply, phaseSSign, phaseSPauli]

theorem placedS_conj_pauliMat {n : ℕ} (q : Fin n) (p : PauliLabel n) :
    (placedS q).val * pauliMat p * (placedS q).valᴴ =
      (if phaseSSign (p q) then (-1 : ℂ) else 1) •
        pauliMat (Function.update p q (phaseSPauli (p q))) :=
  place_wire1_conj_pauliMat q phaseS (phaseS_conj_single (p q)) p rfl

/-- Action of $\mathrm{CNOT}_{(c, t)}$ on a pair of Pauli labels `(a, b)` on control `c` and
target `t`: `(x_c, z_c; x_t, z_t) ↦ (x_c, z_c + z_t; x_t + x_c, z_t)`. -/
@[expose] def cnotPauli : SinglePauli → SinglePauli → SinglePauli × SinglePauli
  | .I, .I => (.I, .I)
  | .I, .X => (.I, .X)
  | .I, .Y => (.Z, .Y)
  | .I, .Z => (.Z, .Z)
  | .X, .I => (.X, .X)
  | .X, .X => (.X, .I)
  | .X, .Y => (.Y, .Z)
  | .X, .Z => (.Y, .Y)
  | .Y, .I => (.Y, .X)
  | .Y, .X => (.Y, .I)
  | .Y, .Y => (.X, .Z)
  | .Y, .Z => (.X, .Y)
  | .Z, .I => (.Z, .I)
  | .Z, .X => (.Z, .X)
  | .Z, .Y => (.I, .Y)
  | .Z, .Z => (.I, .Z)

/-- Sign of $\mathrm{CNOT}(a \otimes b)\mathrm{CNOT}$ (`true` means `-1`). -/
@[expose] def cnotSign : SinglePauli → SinglePauli → Bool
  | .X, .Z => true
  | .Y, .Y => true
  | _, _ => false

/-- Conjugation action of `placedCNOT c t hct` on an $n$-qubit Pauli matrix. -/
theorem placedCNOT_conj_pauliMat {n : ℕ} (c t : Fin n) (hct : c ≠ t) (p : PauliLabel n) :
    (placedCNOT c t hct).val * pauliMat p * (placedCNOT c t hct).valᴴ =
      (if cnotSign (p c) (p t) then (-1 : ℂ) else 1) •
        pauliMat (Function.update (Function.update p c (cnotPauli (p c) (p t)).1)
          t (cnotPauli (p c) (p t)).2) := by
  have hcnot_entry : ∀ y u : Fin n → Bool,
      (placedCNOT c t hct).val y u =
        if y = Function.update u t (u t ^^ u c) then 1 else 0 := by
    intro y u
    rw [placedCNOT, place_apply, Gate.cnot_apply]
    have hiff : ((∀ j : Fin n, (¬∃ i : Fin 2, wire2 c t hct i = j) → y j = u j) ∧
        y ∘ wire2 c t hct = Function.update (u ∘ wire2 c t hct) 1
          ((u ∘ wire2 c t hct) 1 ^^ (u ∘ wire2 c t hct) 0)) ↔
        y = Function.update u t (u t ^^ u c) := by
      constructor
      · rintro ⟨hoff, hon⟩
        funext j
        by_cases hjt : j = t
        · subst hjt
          have h1 := congrFun hon 1
          simpa [Function.update] using h1
        · rw [Function.update_of_ne hjt]
          by_cases hjc : j = c
          · subst hjc
            have h0 := congrFun hon 0
            simpa [Function.update] using h0
          · exact hoff j (fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp_all)
      · intro hy
        refine ⟨fun j hj ↦ ?_, ?_⟩
        · have hjt : j ≠ t := fun h ↦ hj ⟨(1 : Fin 2), by simp [h]⟩
          rw [hy, Function.update_of_ne hjt]
        · funext i
          fin_cases i
          · simp [hy, Function.update_of_ne hct]
          · simp [hy]
    by_cases h : y = Function.update u t (u t ^^ u c)
    · subst h
      obtain ⟨h1, h2⟩ := hiff.mpr rfl
      simp only [↓reduceIte]
      split_ifs
      rfl
    · simp only [h, ↓reduceIte]
      split_ifs with h1 h2
      · exact (h (hiff.mp ⟨h1, h2⟩)).elim
      · rfl
      · rfl
  let f : (Fin n → Bool) → (Fin n → Bool) := fun u ↦ Function.update u t (u t ^^ u c)
  have hf_inv : Function.Involutive f := by
    intro u
    funext j
    by_cases hjt : j = t
    · subst hjt
      simp [f, Function.update_of_ne hct]
    · simp [f, Function.update_of_ne hjt]
  ext y x
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  have hleft : ∀ v : Fin n → Bool,
      ((placedCNOT c t hct).val * pauliMat p) y v = pauliMat p (f y) v := fun v ↦ by
    rw [Matrix.mul_apply]
    simp_rw [hcnot_entry]
    rw [Finset.sum_eq_single (f y)]
    · change (if y = f (f y) then (1 : ℂ) else 0) * pauliMat p (f y) v = pauliMat p (f y) v
      rw [hf_inv y]; simp
    · intro u _ huy
      have hne : y ≠ f u := fun h ↦ huy (by rw [h, hf_inv])
      simp [f, hne]
    · intro hmem; exact (hmem (mem_univ _)).elim
  have hright : ∀ v : Fin n → Bool,
      (placedCNOT c t hct).valᴴ v x = if v = f x then 1 else 0 := fun v ↦ by
    rw [conjTranspose_apply, hcnot_entry]
    have hiff : (x = f v) ↔ v = f x := ⟨fun h ↦ by rw [h, hf_inv], fun h ↦ by rw [h, hf_inv]⟩
    rw [if_congr hiff rfl rfl]
    split_ifs <;> simp
  simp_rw [hleft, hright]
  rw [Finset.sum_eq_single (f x)]
  · simp only [↓reduceIte, mul_one]
    rw [pauliMat_apply, pauliMat_apply]
    have ht_mem : t ∈ univ.erase c := mem_erase.mpr ⟨hct.symm, mem_univ t⟩
    rw [← Finset.mul_prod_erase univ _ (mem_univ c),
      ← Finset.mul_prod_erase (univ.erase c) _ ht_mem]
    rw [← Finset.mul_prod_erase univ _ (mem_univ c),
      ← Finset.mul_prod_erase (univ.erase c) _ ht_mem]
    have hrest :
        (∏ k ∈ (univ.erase c).erase t, SinglePauli.toMatrix (p k) (f y k) (f x k)) =
          ∏ k ∈ (univ.erase c).erase t,
            SinglePauli.toMatrix
              (Function.update (Function.update p c (cnotPauli (p c) (p t)).1)
                t (cnotPauli (p c) (p t)).2 k) (y k) (x k) := by
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hkt : k ≠ t := (mem_erase.mp hk).1
      have hkc : k ≠ c := (mem_erase.mp (mem_erase.mp hk).2).1
      simp [f, Function.update_of_ne hkt, Function.update_of_ne hkc]
    rw [hrest]
    simp only [f, Function.update_self, Function.update_of_ne hct]
    have h2q : ∀ (a b : SinglePauli) (yc yt xc xt : Bool),
        SinglePauli.toMatrix a yc xc * SinglePauli.toMatrix b (yt ^^ yc) (xt ^^ xc) =
          (if cnotSign a b then (-1 : ℂ) else 1) *
            (SinglePauli.toMatrix (cnotPauli a b).1 yc xc *
              SinglePauli.toMatrix (cnotPauli a b).2 yt xt) := by
      intro a b yc yt xc xt
      cases a <;> cases b <;> cases yc <;> cases yt <;> cases xc <;> cases xt <;>
        simp [Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliY_apply,
          Cslib.Quantum.pauliZ_apply, cnotSign, cnotPauli]
    have h2 := h2q (p c) (p t) (y c) (y t) (x c) (x t)
    linear_combination
      (∏ k ∈ (univ.erase c).erase t,
        SinglePauli.toMatrix
          (Function.update (Function.update p c (cnotPauli (p c) (p t)).1)
            t (cnotPauli (p c) (p t)).2 k) (y k) (x k)) * h2
  · intro v _ hvx; simp [hvx]
  · intro hmem; exact (hmem (mem_univ _)).elim

@[simp] theorem cnotPauli_Z_I : cnotPauli .Z .I = (.Z, .I) := by rfl
@[simp] theorem cnotSign_Z_I : cnotSign .Z .I = false := by rfl
@[simp] theorem cnotPauli_X_X : cnotPauli .X .X = (.X, .I) := by rfl
@[simp] theorem cnotSign_X_X : cnotSign .X .X = false := by rfl

/-- Conjugation by any Clifford $C \in \mathcal{C}_n$ maps every $P \in \mathcal{P}_n$ to
$(-1)^b P'$ (`main.tex`, Appendix A.1, L853–856). -/
theorem clifford_conj_pauli {n : ℕ} {C : Gate n} (hC : C ∈ cliffordGroup n) (P : PauliLabel n) :
    ∃ (b : Bool) (P' : PauliLabel n),
      C.val * pauliMat P * C.valᴴ = (if b then (-1 : ℂ) else 1) • pauliMat P' := by
  induction hC using Subgroup.closure_induction generalizing P with
  | mem U hU =>
    rcases hU with ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨c, t, hct, rfl⟩
    · exact ⟨hadamardSign (P q), Function.update P q (hadamardPauli (P q)),
        placedH_conj_pauliMat q P⟩
    · exact ⟨phaseSSign (P q), Function.update P q (phaseSPauli (P q)),
        placedS_conj_pauliMat q P⟩
    · exact ⟨cnotSign (P c) (P t),
        Function.update (Function.update P c (cnotPauli (P c) (P t)).1)
          t (cnotPauli (P c) (P t)).2,
        placedCNOT_conj_pauliMat c t hct P⟩
  | one =>
    exact ⟨false, P, by simp⟩
  | mul A B _ _ ihA ihB =>
    obtain ⟨bB, PB, hPB⟩ := ihB P
    obtain ⟨bA, PA, hPA⟩ := ihA PB
    refine ⟨xor bA bB, PA, ?_⟩
    have hmul : (A * B).val * pauliMat P * (A * B).valᴴ =
        A.val * (B.val * pauliMat P * B.valᴴ) * A.valᴴ := by
      simp only [Submonoid.coe_mul, conjTranspose_mul, Matrix.mul_assoc]
    rw [hmul, hPB, Matrix.mul_smul, Matrix.smul_mul, hPA, smul_smul]
    congr 1
    cases bA <;> cases bB <;> simp
  | inv A _ ihA =>
    let act : PauliLabel n → PauliLabel n := fun Q ↦ (ihA Q).choose_spec.choose
    have hact_inj : Function.Injective act := by
      intro Q₁ Q₂ hQ
      set b₁ := (ihA Q₁).choose
      set b₂ := (ihA Q₂).choose
      have h1 : A.val * pauliMat Q₁ * A.valᴴ =
          (if b₁ then (-1 : ℂ) else 1) • pauliMat (act Q₁) :=
        (ihA Q₁).choose_spec.choose_spec
      have h2 : A.val * pauliMat Q₂ * A.valᴴ =
          (if b₂ then (-1 : ℂ) else 1) • pauliMat (act Q₂) :=
        (ihA Q₂).choose_spec.choose_spec
      have heq : A.val * pauliMat Q₁ * A.valᴴ =
          ((if b₁ then (-1 : ℂ) else 1) * (if b₂ then (-1 : ℂ) else 1)) •
            (A.val * pauliMat Q₂ * A.valᴴ) := by
        rw [h1, h2, ← hQ, smul_smul]
        congr 1; cases b₂ <;> simp
      have hQeq : pauliMat Q₁ =
          ((if b₁ then (-1 : ℂ) else 1) * (if b₂ then (-1 : ℂ) else 1)) • pauliMat Q₂ := by
        have hA1 : A.valᴴ * A.val = 1 := by
          simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp A.2
        have hmul := congrArg (fun M ↦ A.valᴴ * M * A.val) heq
        simp only [Matrix.mul_smul, Matrix.smul_mul] at hmul
        have hsimp : ∀ M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ,
            A.valᴴ * (A.val * M * A.valᴴ) * A.val = M := fun M ↦ by
          calc A.valᴴ * (A.val * M * A.valᴴ) * A.val
              = (A.valᴴ * A.val) * M * (A.valᴴ * A.val) := by simp [Matrix.mul_assoc]
            _ = M := by rw [hA1, Matrix.one_mul, Matrix.mul_one]
        simpa only [hsimp] using hmul
      have htr : (pauliMat Q₁ * pauliMat Q₂).trace =
          ((if b₁ then (-1 : ℂ) else 1) * (if b₂ then (-1 : ℂ) else 1)) * (2 ^ n : ℂ) := by
        rw [hQeq, Matrix.smul_mul, pauliMat_mul_self, trace_smul, smul_eq_mul,
          Matrix.trace_one, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        norm_cast
      rw [trace_pauliMat_mul] at htr
      by_contra hne
      simp only [hne, ↓reduceIte] at htr
      have hnz : ((if b₁ then (-1 : ℂ) else 1) * (if b₂ then (-1 : ℂ) else 1)) *
          (2 ^ n : ℂ) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero ?_ ?_) (pow_ne_zero n (by norm_num)) <;>
          · split_ifs <;> norm_num
      exact hnz htr.symm
    have hact_surj : Function.Surjective act := Finite.injective_iff_surjective.mp hact_inj
    obtain ⟨Q, hQ⟩ := hact_surj P
    have hspec := (ihA Q).choose_spec.choose_spec
    set b := (ihA Q).choose
    refine ⟨b, Q, ?_⟩
    have hA1 : A.valᴴ * A.val = 1 := by
      simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp A.2
    have hinv_coe : (A⁻¹).val = A.valᴴ := by simp [star_eq_conjTranspose]
    rw [hinv_coe, Matrix.conjTranspose_conjTranspose]
    have hmul := congrArg (fun M ↦ A.valᴴ * M * A.val) hspec
    have hlhs : A.valᴴ * (A.val * pauliMat Q * A.valᴴ) * A.val = pauliMat Q := by
      calc A.valᴴ * (A.val * pauliMat Q * A.valᴴ) * A.val
          = (A.valᴴ * A.val) * pauliMat Q * (A.valᴴ * A.val) := by simp [Matrix.mul_assoc]
        _ = pauliMat Q := by rw [hA1, Matrix.one_mul, Matrix.mul_one]
    rw [hlhs, Matrix.mul_smul, Matrix.smul_mul] at hmul
    dsimp only [act] at hQ
    rw [hQ] at hmul
    have hmul2 := congrArg (fun M ↦ (if b then (-1 : ℂ) else 1) • M) hmul.symm
    rw [smul_smul] at hmul2
    have hsq : (if b then (-1 : ℂ) else 1) * (if b then (-1 : ℂ) else 1) = 1 := by
      cases b <;> simp
    rw [hsq, one_smul] at hmul2
    exact hmul2

/-- Every single-qubit Pauli $Z_{(q)}, X_{(q)}, Y_{(q)}$ lies in $\mathcal{C}_n$. -/
theorem pauliGate_singleZ_mem_cliffordGroup {n : ℕ} (q : Fin n) :
    pauliGate (singleZ q) ∈ cliffordGroup n := by
  have heq : pauliGate (singleZ q) = placedS q * placedS q := by
    apply Subtype.ext
    rw [coe_pauliGate, ← place_pauliZ_eq_pauliMat, placedS, ← map_mul, phaseS_mul_self]
  rw [heq]
  exact (cliffordGroup n).mul_mem (placedS_mem_cliffordGroup q) (placedS_mem_cliffordGroup q)

theorem pauliGate_singleX_mem_cliffordGroup {n : ℕ} (q : Fin n) :
    pauliGate (singleX q) ∈ cliffordGroup n := by
  have heq : pauliGate (singleX q) = placedH q * pauliGate (singleZ q) * (placedH q)⁻¹ := by
    apply Subtype.ext
    have hconj := placedH_conj_pauliMat q (singleZ q)
    simp only [singleZ_self, hadamardSign, hadamardPauli, Bool.false_eq_true,
      ↓reduceIte, one_smul] at hconj
    have hupd : Function.update (singleZ q) q SinglePauli.X = singleX q := by
      funext k
      by_cases h : k = q
      · subst h; simp
      · simp [h]
    rw [hupd] at hconj
    simpa [star_eq_conjTranspose] using hconj.symm
  rw [heq]
  exact (cliffordGroup n).mul_mem
    ((cliffordGroup n).mul_mem (placedH_mem_cliffordGroup q)
      (pauliGate_singleZ_mem_cliffordGroup q))
    ((cliffordGroup n).inv_mem (placedH_mem_cliffordGroup q))

theorem pauliGate_singleY_mem_cliffordGroup {n : ℕ} (q : Fin n) :
    pauliGate (singleY q) ∈ cliffordGroup n := by
  have heq : pauliGate (singleY q) = placedS q * pauliGate (singleX q) * (placedS q)⁻¹ := by
    apply Subtype.ext
    have hconj := placedS_conj_pauliMat q (singleX q)
    simp only [singleX_self, phaseSSign, phaseSPauli, Bool.false_eq_true,
      ↓reduceIte, one_smul] at hconj
    have hupd : Function.update (singleX q) q SinglePauli.Y = singleY q := by
      funext k
      by_cases h : k = q
      · subst h; simp
      · simp [h]
    rw [hupd] at hconj
    simpa [star_eq_conjTranspose] using hconj.symm
  rw [heq]
  exact (cliffordGroup n).mul_mem
    ((cliffordGroup n).mul_mem (placedS_mem_cliffordGroup q)
      (pauliGate_singleX_mem_cliffordGroup q))
    ((cliffordGroup n).inv_mem (placedS_mem_cliffordGroup q))

/-- Every $n$-qubit Pauli operator $P \in \mathcal{P}_n$ lies in $\mathcal{C}_n$. -/
theorem pauliGate_mem_cliffordGroup {n : ℕ} (p : PauliLabel n) :
    pauliGate p ∈ cliffordGroup n := by
  have hlist : ∀ l : List (Fin n), l.Nodup →
      (l.map fun q ↦ pauliGate (singlePauliOn q (p q))).prod.val =
        pauliMat (fun k ↦ if k ∈ l then p k else SinglePauli.I) := by
    intro l hl
    induction l with
    | nil =>
      have h : (fun _ : Fin n ↦ SinglePauli.I) = pauliId n :=
        funext fun k ↦ (pauliId_apply k).symm
      simp [h]
    | cons a t ih =>
      rw [List.nodup_cons] at hl
      rw [List.map_cons, List.prod_cons, Submonoid.coe_mul, ih hl.2, coe_pauliGate, pauliMat_mul]
      have hph : pauliMulPhase (singlePauliOn a (p a))
          (fun k ↦ if k ∈ t then p k else SinglePauli.I) = 1 := by
        rw [pauliMulPhase_eq_prod]
        refine Finset.prod_eq_one fun k _ ↦ ?_
        by_cases hka : k = a
        · subst hka; simp [hl.1]
        · simp [singlePauliOn_ne hka]
      rw [hph, one_smul]
      congr 1
      funext k
      rw [pauliMul_apply]
      by_cases hka : k = a
      · subst hka; simp [hl.1, SinglePauli.mulLabel_I_right]
      · simp [hka, SinglePauli.mulLabel_I_left]
  have hprod : pauliGate p =
      ((List.finRange n).map fun q ↦ pauliGate (singlePauliOn q (p q))).prod := by
    apply Subtype.ext
    rw [hlist (List.finRange n) (List.nodup_finRange n), coe_pauliGate]
    congr 1
    funext k
    simp [List.mem_finRange]
  rw [hprod]
  refine (cliffordGroup n).list_prod_mem fun g hg ↦ ?_
  rw [List.mem_map] at hg
  obtain ⟨q, _, rfl⟩ := hg
  cases h : p q
  · have : singlePauliOn q SinglePauli.I = pauliId n := by
      funext k; by_cases hkq : k = q <;> simp [hkq]
    rw [this]
    have h1 : pauliGate (pauliId n) = 1 := Subtype.ext (by rw [coe_pauliGate, pauliMat_id]; rfl)
    rw [h1]; exact (cliffordGroup n).one_mem
  · have : singlePauliOn q SinglePauli.X = singleX q := by
      funext k; by_cases hkq : k = q <;> simp [hkq]
    rw [this]; exact pauliGate_singleX_mem_cliffordGroup q
  · have : singlePauliOn q SinglePauli.Y = singleY q := by
      funext k; by_cases hkq : k = q <;> simp [hkq]
    rw [this]; exact pauliGate_singleY_mem_cliffordGroup q
  · have : singlePauliOn q SinglePauli.Z = singleZ q := by
      funext k; by_cases hkq : k = q <;> simp [hkq]
    rw [this]; exact pauliGate_singleZ_mem_cliffordGroup q

/-! ### Fact A.1: Explicit $O(n)$-gate Clifford conjugation circuit -/

private noncomputable def pgH {n : ℕ} (q : Fin n) : PlacedGate n :=
  ⟨1, Gate.hadamard, wire1 q⟩

private noncomputable def pgS {n : ℕ} (q : Fin n) : PlacedGate n :=
  ⟨1, phaseS, wire1 q⟩

private noncomputable def pgCNOT {n : ℕ} (c t : Fin n) (h : c ≠ t) : PlacedGate n :=
  ⟨2, Gate.cnot, wire2 c t h⟩

private noncomputable def localToZCircuit {n : ℕ} (q : Fin n) : SinglePauli → Circuit n
  | .X => [pgH q]
  | .Y => [pgS q, pgS q, pgS q, pgH q]
  | _ => []

private lemma localToZCircuit_isOver {n : ℕ} (q : Fin n) (a : SinglePauli) :
    Circuit.IsOver cliffordCircuitGateSet (localToZCircuit q a) := by
  cases a <;> simp [localToZCircuit, Circuit.IsOver, cliffordCircuitGateSet, pgH, pgS]

private lemma localToZCircuit_length_le {n : ℕ} (q : Fin n) (a : SinglePauli) :
    (localToZCircuit q a).length ≤ 4 := by
  cases a <;> simp [localToZCircuit]

private lemma localToZCircuit_conj {n : ℕ} (q : Fin n) (p : PauliLabel n) :
    let U := Circuit.matrix (localToZCircuit q (p q))
    U.val * pauliMat p * U.valᴴ =
      pauliMat (Function.update p q
        (if p q = SinglePauli.I then SinglePauli.I else SinglePauli.Z)) := by
  intro U
  cases hq : p q
  · simp only [U, localToZCircuit, hq, Circuit.matrix_nil, Submonoid.coe_one, conjTranspose_one,
      Matrix.one_mul, Matrix.mul_one, ↓reduceIte]
    exact congrArg pauliMat (Function.update_eq_self_iff.mpr hq.symm).symm
  · have hU : U = placedH q := by
      simp [U, localToZCircuit, hq, pgH, PlacedGate.matrix, placedH]
    rw [hU]
    simpa [hq, hadamardSign, hadamardPauli] using placedH_conj_pauliMat q p
  · have hU : U = placedH q * (placedS q * (placedS q * placedS q)) := by
      simp [U, localToZCircuit, hq, pgH, pgS, PlacedGate.matrix, placedH, placedS, mul_assoc]
    rw [hU]
    have hstep1 : (placedS q).val * pauliMat p * (placedS q).valᴴ =
        (-1 : ℂ) • pauliMat (Function.update p q SinglePauli.X) := by
      simpa [hq, phaseSSign, phaseSPauli] using placedS_conj_pauliMat q p
    have hstep2 : (placedS q).val * pauliMat (Function.update p q SinglePauli.X) *
        (placedS q).valᴴ = pauliMat (Function.update p q SinglePauli.Y) := by
      have h := placedS_conj_pauliMat q (Function.update p q SinglePauli.X)
      simpa [phaseSSign, phaseSPauli, Function.update_idem] using h
    have hstep3 : (placedS q).val * pauliMat (Function.update p q SinglePauli.Y) *
        (placedS q).valᴴ = (-1 : ℂ) • pauliMat (Function.update p q SinglePauli.X) := by
      have h := placedS_conj_pauliMat q (Function.update p q SinglePauli.Y)
      simpa [phaseSSign, phaseSPauli, Function.update_idem] using h
    have hstep4 : (placedH q).val * pauliMat (Function.update p q SinglePauli.X) *
        (placedH q).valᴴ = pauliMat (Function.update p q SinglePauli.Z) := by
      have h := placedH_conj_pauliMat q (Function.update p q SinglePauli.X)
      simpa [hadamardSign, hadamardPauli, Function.update_idem] using h
    have hprod :
        (placedH q * (placedS q * (placedS q * placedS q))).val * pauliMat p *
          (placedH q * (placedS q * (placedS q * placedS q))).valᴴ =
        (placedH q).val * ((placedS q).val * ((placedS q).val *
          ((placedS q).val * pauliMat p * (placedS q).valᴴ) * (placedS q).valᴴ) *
            (placedS q).valᴴ) * (placedH q).valᴴ := by
      simp only [Submonoid.coe_mul, conjTranspose_mul, Matrix.mul_assoc]
    rw [hprod, hstep1, Matrix.mul_smul, Matrix.smul_mul, hstep2, Matrix.mul_smul, Matrix.smul_mul,
      hstep3, smul_smul, neg_mul_neg, one_mul, one_smul, hstep4]
    simp
  · simp only [U, localToZCircuit, hq, Circuit.matrix_nil, Submonoid.coe_one, conjTranspose_one,
      Matrix.one_mul, Matrix.mul_one, reduceCtorEq, ↓reduceIte]
    exact congrArg pauliMat (Function.update_eq_self_iff.mpr hq.symm).symm

private lemma exists_circuit_to_zType {n : ℕ} (P : PauliLabel n) :
    ∃ C : Circuit n, Circuit.IsOver cliffordCircuitGateSet C ∧ C.length ≤ 4 * n ∧
      (Circuit.matrix C).val * pauliMat P * (Circuit.matrix C).valᴴ =
        pauliMat (fun k ↦ if P k = SinglePauli.I then SinglePauli.I else SinglePauli.Z) := by
  have hrec : ∀ l : List (Fin n), l.Nodup →
      ∃ C : Circuit n, Circuit.IsOver cliffordCircuitGateSet C ∧ C.length ≤ 4 * l.length ∧
        (Circuit.matrix C).val * pauliMat P * (Circuit.matrix C).valᴴ =
          pauliMat (fun k ↦ if k ∈ l then
            (if P k = SinglePauli.I then SinglePauli.I else SinglePauli.Z) else P k) := by
    intro l hl
    induction l with
    | nil => exact ⟨[], (fun _ h ↦ nomatch h), by simp, by simp⟩
    | cons q qs ih =>
      rw [List.nodup_cons] at hl
      obtain ⟨C₀, hC₀_over, hC₀_len, hC₀_conj⟩ := ih hl.2
      let P₀ : PauliLabel n := fun k ↦
        if k ∈ qs then (if P k = SinglePauli.I then SinglePauli.I else SinglePauli.Z) else P k
      have hP₀q : P₀ q = P q := by simp [P₀, hl.1]
      let C₁ := localToZCircuit q (P q)
      refine ⟨C₀ ++ C₁, ?_, ?_, ?_⟩
      · intro g hg
        rcases List.mem_append.mp hg with h | h
        · exact hC₀_over g h
        · exact localToZCircuit_isOver q (P q) g h
      · rw [List.length_append, List.length_cons]
        have hlen1 : C₁.length ≤ 4 := localToZCircuit_length_le q (P q)
        omega
      · rw [Circuit.matrix_append]
        have hmul : (Circuit.matrix C₁ * Circuit.matrix C₀).val * pauliMat P *
            (Circuit.matrix C₁ * Circuit.matrix C₀).valᴴ =
            (Circuit.matrix C₁).val *
              ((Circuit.matrix C₀).val * pauliMat P * (Circuit.matrix C₀).valᴴ) *
              (Circuit.matrix C₁).valᴴ := by
          simp only [Submonoid.coe_mul, conjTranspose_mul, Matrix.mul_assoc]
        rw [hmul, hC₀_conj]
        have hstep := localToZCircuit_conj q P₀
        rw [hP₀q] at hstep
        rw [hstep]
        congr 1
        funext k
        by_cases hkq : k = q
        · subst hkq; simp [P₀, hl.1]
        · simp [P₀, hkq]
  obtain ⟨C, hCo, hCl, hCc⟩ := hrec (List.finRange n) (List.nodup_finRange n)
  refine ⟨C, hCo, by simpa using hCl, ?_⟩
  rw [hCc]
  congr 1
  funext k
  simp [List.mem_finRange]

private lemma exists_circuit_zType_to_singleZ {n : ℕ} (P : PauliLabel n)
    (hZ : ∀ k, P k = SinglePauli.I ∨ P k = SinglePauli.Z)
    (k₀ : Fin n) (hk₀ : P k₀ = SinglePauli.Z) :
    ∃ C : Circuit n, Circuit.IsOver cliffordCircuitGateSet C ∧ C.length ≤ n ∧
      (Circuit.matrix C).val * pauliMat P * (Circuit.matrix C).valᴴ = pauliMat (singleZ k₀) := by
  have hrec : ∀ l : List (Fin n), l.Nodup → k₀ ∉ l →
      ∃ C : Circuit n, Circuit.IsOver cliffordCircuitGateSet C ∧ C.length ≤ l.length ∧
        (Circuit.matrix C).val * pauliMat P * (Circuit.matrix C).valᴴ =
          pauliMat (fun k ↦ if k ∈ l then SinglePauli.I else P k) := by
    intro l hl hk₀l
    induction l with
    | nil => exact ⟨[], (fun _ h ↦ nomatch h), by simp, by simp⟩
    | cons j js ih =>
      rw [List.nodup_cons] at hl
      have hjk₀ : j ≠ k₀ := fun h ↦ hk₀l (h ▸ List.mem_cons_self ..)
      have hk₀js : k₀ ∉ js := fun h ↦ hk₀l (List.mem_cons_of_mem j h)
      obtain ⟨C₀, hC₀o, hC₀l, hC₀c⟩ := ih hl.2 hk₀js
      let P₀ : PauliLabel n := fun k ↦ if k ∈ js then SinglePauli.I else P k
      have hP₀k₀ : P₀ k₀ = SinglePauli.Z := by simp [P₀, hk₀js, hk₀]
      have hP₀j : P₀ j = P j := by simp [P₀, hl.1]
      rcases hZ j with hjI | hjZ
      · refine ⟨C₀, hC₀o, by simp; omega, ?_⟩
        rw [hC₀c]; congr 1; funext k
        by_cases hkj : k = j
        · subst hkj; simp [hjI]
        · simp [hkj]
      · refine ⟨C₀ ++ [pgCNOT j k₀ hjk₀], ?_, ?_, ?_⟩
        · intro g hg
          rcases List.mem_append.mp hg with h | h
          · exact hC₀o g h
          · simp only [List.mem_singleton] at h; subst h
            simp [cliffordCircuitGateSet, pgCNOT]
        · rw [List.length_append, List.length_singleton, List.length_cons]; omega
        · rw [Circuit.matrix_append]
          have hmul : (Circuit.matrix [pgCNOT j k₀ hjk₀] * Circuit.matrix C₀).val * pauliMat P *
              (Circuit.matrix [pgCNOT j k₀ hjk₀] * Circuit.matrix C₀).valᴴ =
              (placedCNOT j k₀ hjk₀).val *
                ((Circuit.matrix C₀).val * pauliMat P * (Circuit.matrix C₀).valᴴ) *
                (placedCNOT j k₀ hjk₀).valᴴ := by
            simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul, PlacedGate.matrix, pgCNOT,
              placedCNOT, Submonoid.coe_mul, conjTranspose_mul, Matrix.mul_assoc]
          rw [hmul, hC₀c]
          have hcn := placedCNOT_conj_pauliMat j k₀ hjk₀ P₀
          rw [hP₀j, hjZ, hP₀k₀] at hcn
          simp only [cnotSign, cnotPauli, Bool.false_eq_true, ↓reduceIte, one_smul] at hcn
          rw [hcn]
          congr 1; funext k
          by_cases hkk₀ : k = k₀
          · subst hkk₀; simp [hjk₀.symm, hk₀js, hk₀]
          · by_cases hkj : k = j
            · subst hkj; simp [Function.update_of_ne hkk₀]
            · simp [P₀, Function.update_of_ne hkk₀, hkj]
  let l := (List.finRange n).erase k₀
  have hl_nodup : l.Nodup := (List.nodup_finRange n).erase k₀
  have hk₀_notMem : k₀ ∉ l := by
    intro hmem
    have h1 : 1 ≤ l.count k₀ := List.count_pos_iff.mpr hmem
    have h2 : (List.finRange n).count k₀ = 1 := List.count_finRange k₀
    have h3 : l.count k₀ = (List.finRange n).count k₀ - 1 := List.count_erase_self
    omega
  obtain ⟨C, hCo, hCl, hCc⟩ := hrec l hl_nodup hk₀_notMem
  refine ⟨C, hCo, ?_, ?_⟩
  · have hlen : l.length ≤ n := by
      have h1 : l.length ≤ (List.finRange n).length := List.length_erase_le
      simpa using h1
    omega
  · rw [hCc]; congr 1; funext k
    by_cases hkk₀ : k = k₀
    · subst hkk₀; simp [hk₀_notMem, hk₀]
    · have hmem : k ∈ l := (List.mem_erase_of_ne hkk₀).mpr (List.mem_finRange k)
      simp [hmem, hkk₀]

private lemma exists_circuit_swap_singleZ {n : ℕ} (a b : Fin n) :
    ∃ C : Circuit n, Circuit.IsOver cliffordCircuitGateSet C ∧ C.length ≤ 3 ∧
      (Circuit.matrix C).val * pauliMat (singleZ a) * (Circuit.matrix C).valᴴ =
        pauliMat (singleZ b) := by
  by_cases hab : a = b
  · subst hab
    exact ⟨[], (fun _ h ↦ nomatch h), by simp, by simp⟩
  · refine ⟨[pgCNOT a b hab, pgCNOT b a (Ne.symm hab), pgCNOT a b hab], ?_, by simp, ?_⟩
    · intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl <;> simp [cliffordCircuitGateSet, pgCNOT]
    · have hmat : Circuit.matrix [pgCNOT a b hab, pgCNOT b a (Ne.symm hab), pgCNOT a b hab] =
          placedCNOT a b hab * (placedCNOT b a (Ne.symm hab) * placedCNOT a b hab) := by
        simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul, PlacedGate.matrix,
          pgCNOT, placedCNOT, mul_assoc]
      rw [hmat]
      have hstep1 : (placedCNOT a b hab).val * pauliMat (singleZ a) * (placedCNOT a b hab).valᴴ =
          pauliMat (singleZ a) := by
        have h := placedCNOT_conj_pauliMat a b hab (singleZ a)
        simp only [singleZ_self, singleZ_ne (Ne.symm hab), cnotSign, cnotPauli,
          Bool.false_eq_true, ↓reduceIte, one_smul] at h
        rw [h]; congr 1; funext k
        by_cases hkb : k = b
        · subst hkb; simp [Ne.symm hab]
        · by_cases hka : k = a
          · subst hka; simp [Function.update_of_ne hkb]
          · simp [Function.update_of_ne hkb, Function.update_of_ne hka]
      let zab : PauliLabel n := Function.update (singleZ a) b SinglePauli.Z
      have hstep2 : (placedCNOT b a (Ne.symm hab)).val * pauliMat (singleZ a) *
          (placedCNOT b a (Ne.symm hab)).valᴴ = pauliMat zab := by
        have h := placedCNOT_conj_pauliMat b a (Ne.symm hab) (singleZ a)
        simp only [singleZ_self, singleZ_ne (Ne.symm hab), cnotSign, cnotPauli,
          Bool.false_eq_true, ↓reduceIte, one_smul] at h
        rw [h]; congr 1; funext k
        by_cases hka : k = a
        · subst hka; simp [zab, Function.update_of_ne hab]
        · by_cases hkb : k = b
          · subst hkb; simp [zab, Function.update_of_ne hka]
          · simp [zab, Function.update_of_ne hka, Function.update_of_ne hkb]
      have hstep3 : (placedCNOT a b hab).val * pauliMat zab * (placedCNOT a b hab).valᴴ =
          pauliMat (singleZ b) := by
        have h := placedCNOT_conj_pauliMat a b hab zab
        have hz_a : zab a = SinglePauli.Z := by simp [zab, Function.update_of_ne hab]
        have hz_b : zab b = SinglePauli.Z := by simp [zab]
        rw [hz_a, hz_b] at h
        simp only [cnotSign, cnotPauli, Bool.false_eq_true, ↓reduceIte, one_smul] at h
        rw [h]; congr 1; funext k
        by_cases hkb : k = b
        · subst hkb; simp
        · by_cases hka : k = a
          · subst hka; simp [hab]
          · simp [zab, hka, hkb]
      have hprod : (placedCNOT a b hab * (placedCNOT b a (Ne.symm hab) * placedCNOT a b hab)).val *
          pauliMat (singleZ a) *
          (placedCNOT a b hab * (placedCNOT b a (Ne.symm hab) * placedCNOT a b hab)).valᴴ =
          (placedCNOT a b hab).val * ((placedCNOT b a (Ne.symm hab)).val *
            ((placedCNOT a b hab).val * pauliMat (singleZ a) * (placedCNOT a b hab).valᴴ) *
            (placedCNOT b a (Ne.symm hab)).valᴴ) * (placedCNOT a b hab).valᴴ := by
        simp only [Submonoid.coe_mul, conjTranspose_mul, Matrix.mul_assoc]
      rw [hprod, hstep1, hstep2, hstep3]

private lemma invertCliffordCircuit {n : ℕ} {C : Circuit n}
    (hC : Circuit.IsOver cliffordCircuitGateSet C) :
    ∃ Cinv : Circuit n, Circuit.IsOver cliffordCircuitGateSet Cinv ∧
      Cinv.length ≤ 3 * C.length ∧ Circuit.matrix Cinv = (Circuit.matrix C)⁻¹ := by
  induction C with
  | nil => exact ⟨[], (fun _ h ↦ nomatch h), by simp, by simp⟩
  | cons g C ih =>
    obtain ⟨Cinv, hCinvo, hCinvl, hCinvm⟩ :=
      ih fun g' hg' ↦ hC g' (List.mem_cons_of_mem g hg')
    have hg := hC g (List.mem_cons_self ..)
    simp only [cliffordCircuitGateSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    have hginv : ∃ ginv : Circuit n, Circuit.IsOver cliffordCircuitGateSet ginv ∧
        ginv.length ≤ 3 ∧ Circuit.matrix ginv = g.matrix⁻¹ := by
      rcases g with ⟨arity, gate, wires⟩
      rcases hg with h1 | h2 | h3
      · obtain ⟨rfl, rfl⟩ : arity = 1 ∧ HEq gate Gate.hadamard := by simpa using h1
        refine ⟨[⟨1, Gate.hadamard, wires⟩], ?_, by simp, ?_⟩
        · intro x hx; simp only [List.mem_singleton] at hx; subst hx
          simp [cliffordCircuitGateSet]
        · symm
          apply inv_eq_of_mul_eq_one_right
          simp [Circuit.matrix, PlacedGate.matrix, ← map_mul, Gate.hadamard_mul_self]
      · obtain ⟨rfl, rfl⟩ : arity = 1 ∧ HEq gate phaseS := by simpa using h2
        refine ⟨[⟨1, phaseS, wires⟩, ⟨1, phaseS, wires⟩, ⟨1, phaseS, wires⟩], ?_, by simp, ?_⟩
        · intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;> simp [cliffordCircuitGateSet]
        · symm
          apply inv_eq_of_mul_eq_one_right
          simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul, PlacedGate.matrix, ← map_mul]
          have h4 : phaseS * (phaseS * (phaseS * phaseS)) = 1 := by
            calc phaseS * (phaseS * (phaseS * phaseS)) = phaseS ^ 4 := by simp [pow_succ, mul_assoc]
              _ = 1 := phaseS_pow_four
          rw [mul_assoc, h4, map_one]
      · obtain ⟨rfl, rfl⟩ : arity = 2 ∧ HEq gate Gate.cnot := by simpa using h3
        refine ⟨[⟨2, Gate.cnot, wires⟩], ?_, by simp, ?_⟩
        · intro x hx; simp only [List.mem_singleton] at hx; subst hx
          simp [cliffordCircuitGateSet]
        · symm
          apply inv_eq_of_mul_eq_one_right
          have hcnot2 : Gate.cnot * Gate.cnot = 1 := by
            apply Subtype.ext
            change Gate.cnot.val * Gate.cnot.val = 1
            rw [Gate.cnot_eq_submatrix_cnotMatrix, Matrix.submatrix_mul_equiv,
              Gate.cnotMatrix_mul_self, Matrix.submatrix_one_equiv]
          simp [Circuit.matrix, PlacedGate.matrix, ← map_mul, hcnot2]
    obtain ⟨ginv, hginvo, hginvl, hginvm⟩ := hginv
    refine ⟨Cinv ++ ginv, ?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact hCinvo x h
      · exact hginvo x h
    · rw [List.length_append, List.length_cons]; omega
    · rw [Circuit.matrix_append, Circuit.matrix_cons, _root_.mul_inv_rev, hCinvm, hginvm]

/-- Every Clifford unitary $C \in \mathcal{C}_n$ is realized by an explicit
$\{H, S, \mathrm{CNOT}\}$-circuit. -/
theorem exists_circuit_of_mem_cliffordGroup {n : ℕ} {C : Gate n} (hC : C ∈ cliffordGroup n) :
    ∃ circ : Circuit n, Circuit.IsOver cliffordCircuitGateSet circ ∧ Circuit.matrix circ = C := by
  induction hC using cliffordGroup_induction with
  | hH q =>
    refine ⟨[pgH q], fun g hg ↦ ?_, ?_⟩
    · simp only [List.mem_singleton] at hg; subst hg; simp [cliffordCircuitGateSet, pgH]
    · simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul, PlacedGate.matrix, pgH, placedH]
  | hS q =>
    refine ⟨[pgS q], fun g hg ↦ ?_, ?_⟩
    · simp only [List.mem_singleton] at hg; subst hg; simp [cliffordCircuitGateSet, pgS]
    · simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul, PlacedGate.matrix, pgS, placedS]
  | hCNOT c t h =>
    refine ⟨[pgCNOT c t h], fun g hg ↦ ?_, ?_⟩
    · simp only [List.mem_singleton] at hg; subst hg; simp [cliffordCircuitGateSet, pgCNOT]
    · simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul, PlacedGate.matrix, pgCNOT,
        placedCNOT]
  | one =>
    exact ⟨[], (fun _ h ↦ nomatch h), by simp⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨cx, hcxo, hcxm⟩ := ihx
    obtain ⟨cy, hcyo, hcym⟩ := ihy
    refine ⟨cy ++ cx, fun g hg ↦ ?_, ?_⟩
    · rcases List.mem_append.mp hg with h | h
      · exact hcyo g h
      · exact hcxo g h
    · rw [Circuit.matrix_append, hcxm, hcym]
  | inv x _ ihx =>
    obtain ⟨cx, hcxo, hcxm⟩ := ihx
    obtain ⟨cinv, hcinvo, _, hcinvm⟩ := invertCliffordCircuit hcxo
    exact ⟨cinv, hcinvo, by rw [hcinvm, hcxm]⟩

/-- Fact A.1 (`\label{fact:cliffConj}`, `main.tex` L858–861), constructive circuit form:
for any $P, P' \in \mathcal{P}_n \setminus \{\mathbb{I}\}$, there exists an explicit
$\{H, S, \mathrm{CNOT}\}$-circuit $C$ of length $\le 20 n + 12$ such that $C P C^\dagger = P'$. -/
theorem fact_cliffConj_circuit {n : ℕ} {P P' : PauliLabel n}
    (hP : P ≠ pauliId n) (hP' : P' ≠ pauliId n) :
    ∃ C : Circuit n, Circuit.IsOver cliffordCircuitGateSet C ∧ C.length ≤ 20 * n + 12 ∧
      (Circuit.matrix C).val * pauliMat P * (Circuit.matrix C).valᴴ = pauliMat P' := by
  have hex : ∀ Q : PauliLabel n, Q ≠ pauliId n → ∃ q₀ : Fin n, Q q₀ ≠ SinglePauli.I := by
    intro Q hQ
    by_contra hall
    push Not at hall
    exact hQ (funext fun k ↦ by rw [pauliId_apply]; exact hall k)
  obtain ⟨qP, hqP⟩ := hex P hP
  obtain ⟨qP', hqP'⟩ := hex P' hP'
  have htoZ0 : ∀ (Q : PauliLabel n) (q : Fin n), Q q ≠ SinglePauli.I →
      ∃ C : Circuit n, Circuit.IsOver cliffordCircuitGateSet C ∧ C.length ≤ 5 * n + 3 ∧
        (Circuit.matrix C).val * pauliMat Q * (Circuit.matrix C).valᴴ = pauliMat (singleZ qP) := by
    intro Q q hq
    obtain ⟨C₁, hC₁o, hC₁l, hC₁c⟩ := exists_circuit_to_zType Q
    let Qz : PauliLabel n := fun k ↦ if Q k = SinglePauli.I then SinglePauli.I else SinglePauli.Z
    have hQz : ∀ k, Qz k = SinglePauli.I ∨ Qz k = SinglePauli.Z := fun k ↦ by
      dsimp only [Qz]; split_ifs <;> simp
    have hQzq : Qz q = SinglePauli.Z := by simp [Qz, hq]
    obtain ⟨C₂, hC₂o, hC₂l, hC₂c⟩ := exists_circuit_zType_to_singleZ Qz hQz q hQzq
    obtain ⟨C₃, hC₃o, hC₃l, hC₃c⟩ := exists_circuit_swap_singleZ q qP
    refine ⟨C₁ ++ C₂ ++ C₃, ?_, ?_, ?_⟩
    · intro g hg
      rcases List.mem_append.mp hg with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · exact hC₁o g h1
        · exact hC₂o g h2
      · exact hC₃o g h3
    · simp only [List.length_append]; omega
    · simp only [Circuit.matrix_append, Submonoid.coe_mul, conjTranspose_mul]
      calc (Circuit.matrix C₃).val * ((Circuit.matrix C₂).val * (Circuit.matrix C₁).val) *
            pauliMat Q *
            (((Circuit.matrix C₁).valᴴ * (Circuit.matrix C₂).valᴴ) * (Circuit.matrix C₃).valᴴ)
          = (Circuit.matrix C₃).val * ((Circuit.matrix C₂).val *
              ((Circuit.matrix C₁).val * pauliMat Q * (Circuit.matrix C₁).valᴴ) *
              (Circuit.matrix C₂).valᴴ) * (Circuit.matrix C₃).valᴴ := by
                simp only [Matrix.mul_assoc]
        _ = (Circuit.matrix C₃).val * ((Circuit.matrix C₂).val * pauliMat Qz *
              (Circuit.matrix C₂).valᴴ) * (Circuit.matrix C₃).valᴴ := by rw [hC₁c]
        _ = (Circuit.matrix C₃).val * pauliMat (singleZ q) * (Circuit.matrix C₃).valᴴ := by
              rw [hC₂c]
        _ = pauliMat (singleZ qP) := hC₃c
  obtain ⟨CP, hCPo, hCPl, hCPc⟩ := htoZ0 P qP hqP
  obtain ⟨CP', hCP'o, hCP'l, hCP'c⟩ := htoZ0 P' qP' hqP'
  obtain ⟨CP'inv, hCP'invo, hCP'invl, hCP'invm⟩ := invertCliffordCircuit hCP'o
  refine ⟨CP ++ CP'inv, ?_, ?_, ?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with h | h
    · exact hCPo g h
    · exact hCP'invo g h
  · rw [List.length_append]; omega
  · rw [Circuit.matrix_append, hCP'invm]
    have hinv_conj : ((Circuit.matrix CP')⁻¹).val * pauliMat (singleZ qP) *
        ((Circuit.matrix CP')⁻¹).valᴴ = pauliMat P' := by
      have hU : (Circuit.matrix CP').valᴴ * (Circuit.matrix CP').val = 1 := by
        simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (Circuit.matrix CP').2
      have hinv : ((Circuit.matrix CP')⁻¹).val = (Circuit.matrix CP').valᴴ := by
        simp [star_eq_conjTranspose]
      rw [hinv, Matrix.conjTranspose_conjTranspose, ← hCP'c]
      calc (Circuit.matrix CP').valᴴ *
            ((Circuit.matrix CP').val * pauliMat P' * (Circuit.matrix CP').valᴴ) *
            (Circuit.matrix CP').val
          = ((Circuit.matrix CP').valᴴ * (Circuit.matrix CP').val) * pauliMat P' *
              ((Circuit.matrix CP').valᴴ * (Circuit.matrix CP').val) := by
                simp only [Matrix.mul_assoc]
        _ = pauliMat P' := by rw [hU, Matrix.one_mul, Matrix.mul_one]
    calc ((Circuit.matrix CP')⁻¹ * Circuit.matrix CP).val * pauliMat P *
          ((Circuit.matrix CP')⁻¹ * Circuit.matrix CP).valᴴ
        = ((Circuit.matrix CP')⁻¹).val *
            ((Circuit.matrix CP).val * pauliMat P * (Circuit.matrix CP).valᴴ) *
            ((Circuit.matrix CP')⁻¹).valᴴ := by
              simp only [Submonoid.coe_mul, conjTranspose_mul, Matrix.mul_assoc]
      _ = ((Circuit.matrix CP')⁻¹).val * pauliMat (singleZ qP) *
            ((Circuit.matrix CP')⁻¹).valᴴ := by rw [hCPc]
      _ = pauliMat P' := hinv_conj

/-- Fact A.1 (`\label{fact:cliffConj}`, `main.tex` L858–861): for any
$P, P' \in \mathcal{P}_n \setminus \{\mathbb{I}\}$, there exists $C \in \mathcal{C}_n$ such that
$C P C^\dagger = P'$. -/
theorem fact_cliffConj {n : ℕ} {P P' : PauliLabel n}
    (hP : P ≠ pauliId n) (hP' : P' ≠ pauliId n) :
    ∃ C : Gate n, C ∈ cliffordGroup n ∧ C.val * pauliMat P * C.valᴴ = pauliMat P' := by
  obtain ⟨circ, hco, _, hcc⟩ := fact_cliffConj_circuit hP hP'
  exact ⟨Circuit.matrix circ, circuit_matrix_mem_cliffordGroup hco, hcc⟩

/-! ### Reversible $\mathrm{SL}_n(\mathbb{F}_2)$ linear permutations lie in $\mathcal{C}_n$ -/

/-- Canonical equivalence `(Fin n → Bool) ≃ (Fin n → ZMod 2)` mapping `false ↦ 0`, `true ↦ 1`. -/
def bitVecEquiv (n : ℕ) : (Fin n → Bool) ≃ (Fin n → ZMod 2) :=
  Equiv.piCongrRight fun _ ↦
    { toFun := fun b ↦ if b then 1 else 0
      invFun := fun z ↦ decide (z = 1)
      left_inv := fun b ↦ by cases b <;> decide
      right_inv := fun z ↦ by revert z; decide }

theorem bitVecEquiv_apply {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    bitVecEquiv n x i = if x i then 1 else 0 := by rfl

/-- Reversible linear permutation unitary $|x\rangle \mapsto |A x\rangle$ on $n$ qubits induced by
$A \in \mathrm{SL}_n(\mathbb{F}_2)$. -/
noncomputable def linearPermGate {n : ℕ} (A : Matrix.SpecialLinearGroup (Fin n) (ZMod 2)) :
    Gate n :=
  Gate.ofPerm
    (((bitVecEquiv n).trans
      { toFun := fun v ↦ (A : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ v
        invFun := fun v ↦ ((A⁻¹ : Matrix.SpecialLinearGroup (Fin n) (ZMod 2)) :
          Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ v
        left_inv := fun v ↦ by
          dsimp only
          rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
            Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
        right_inv := fun v ↦ by
          dsimp only
          rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
            Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec] }).trans
      (bitVecEquiv n).symm)

theorem linearPermGate_apply {n : ℕ} (A : Matrix.SpecialLinearGroup (Fin n) (ZMod 2))
    (y x : Fin n → Bool) :
    (linearPermGate A).val y x =
      if bitVecEquiv n y = (A : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ bitVecEquiv n x then 1
      else 0 := by
  rw [linearPermGate, Gate.ofPerm_apply]
  refine if_congr ?_ rfl rfl
  simp only [Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.eq_symm_apply]

theorem linearPermGate_one (n : ℕ) :
    linearPermGate (1 : Matrix.SpecialLinearGroup (Fin n) (ZMod 2)) = 1 := by
  apply Subtype.ext; ext y x
  change (linearPermGate 1).val y x = (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x
  rw [linearPermGate_apply, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec, Matrix.one_apply]
  simp only [Equiv.apply_eq_iff_eq]

theorem linearPermGate_mul {n : ℕ} (A B : Matrix.SpecialLinearGroup (Fin n) (ZMod 2)) :
    linearPermGate (A * B) = linearPermGate A * linearPermGate B := by
  apply Subtype.ext; ext y x
  rw [linearPermGate_apply, Submonoid.coe_mul, Matrix.mul_apply]
  simp_rw [linearPermGate_apply]
  let z₀ : Fin n → Bool := (bitVecEquiv n).symm ((B : Matrix _ _ _) *ᵥ bitVecEquiv n x)
  rw [Finset.sum_eq_single z₀]
  · simp [z₀, Matrix.mulVec_mulVec]
  · intro z _ hz
    have hne : bitVecEquiv n z ≠ (B : Matrix _ _ _) *ᵥ bitVecEquiv n x := fun h ↦
      hz ((bitVecEquiv n).injective (by simp [z₀, h]))
    simp [hne]
  · intro h; exact (h (mem_univ _)).elim

private lemma linearPermGate_transvection_one {n : ℕ} {t c : Fin n} (htc : t ≠ c) :
    linearPermGate (Matrix.SpecialLinearGroup.transvection htc (1 : ZMod 2)) =
      placedCNOT c t htc.symm := by
  apply Subtype.ext; ext y x
  rw [linearPermGate_apply, placedCNOT, place_apply, Gate.cnot_apply]
  have htv : (Matrix.SpecialLinearGroup.transvection htc (1 : ZMod 2) :
        Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ bitVecEquiv n x =
      bitVecEquiv n (Function.update x t (x t ^^ x c)) := by
    funext i
    rw [Matrix.SpecialLinearGroup.transvection_coe, Matrix.add_mulVec, Matrix.one_mulVec,
      Pi.add_apply, Matrix.mulVec, dotProduct]
    by_cases hit : i = t
    · subst hit
      rw [Finset.sum_eq_single c (fun j _ hjc ↦ by simp [Matrix.single, hjc.symm]) (by simp)]
      simp only [Matrix.single_apply, true_and, ↓reduceIte, one_mul, bitVecEquiv_apply,
        Function.update_self]
      cases x i <;> cases x c <;> decide
    · have hzero : ∑ j : Fin n, Matrix.single t c (1 : ZMod 2) i j * bitVecEquiv n x j = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [Matrix.single, Ne.symm hit]
      rw [hzero, add_zero]
      simp [bitVecEquiv_apply, Function.update_of_ne hit]
  rw [htv]
  simp only [Equiv.apply_eq_iff_eq]
  have hiff : ((∀ j : Fin n, (¬∃ i : Fin 2, wire2 c t htc.symm i = j) → y j = x j) ∧
      y ∘ wire2 c t htc.symm = Function.update (x ∘ wire2 c t htc.symm) 1
        ((x ∘ wire2 c t htc.symm) 1 ^^ (x ∘ wire2 c t htc.symm) 0)) ↔
      y = Function.update x t (x t ^^ x c) := by
    constructor
    · rintro ⟨hoff, hon⟩
      funext j
      by_cases hjt : j = t
      · subst hjt; simpa [Function.update] using congrFun hon 1
      · rw [Function.update_of_ne hjt]
        by_cases hjc : j = c
        · subst hjc; simpa [Function.update] using congrFun hon 0
        · exact hoff j (fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp_all)
    · intro hy
      refine ⟨fun j hj ↦ ?_, funext fun i ↦ ?_⟩
      · have hjt : j ≠ t := fun h ↦ hj ⟨(1 : Fin 2), by simp [h]⟩
        rw [hy, Function.update_of_ne hjt]
      · fin_cases i
        · simp [hy, Function.update_of_ne htc.symm]
        · simp [hy]
  by_cases h : y = Function.update x t (x t ^^ x c)
  · subst h
    obtain ⟨h1, h2⟩ := hiff.mpr rfl
    simp only [↓reduceIte]
    split_ifs
    rfl
  · simp only [h, ↓reduceIte]
    split_ifs with h1 h2
    · exact (h (hiff.mp ⟨h1, h2⟩)).elim
    · rfl
    · rfl

/-- Every invertible $\mathbb{F}_2$-linear permutation unitary $|x\rangle \mapsto |Ax\rangle$
($A \in \mathrm{SL}_n(\mathbb{F}_2)$) lies in the $n$-qubit Clifford group $\mathcal{C}_n$. -/
theorem linearPermGate_mem_cliffordGroup {n : ℕ}
    (A : Matrix.SpecialLinearGroup (Fin n) (ZMod 2)) :
    linearPermGate A ∈ cliffordGroup n := by
  by_cases hn : n ≤ 1
  · have hA1 : A = 1 := by
      apply Subtype.ext; ext i j
      have hij : i = j := by omega
      subst hij
      have hdet := A.2
      have : Subsingleton (Fin n) := ⟨fun a b ↦ by omega⟩
      have h1 : (A : Matrix (Fin n) (Fin n) (ZMod 2)).det =
          (A : Matrix (Fin n) (Fin n) (ZMod 2)) i i :=
        Matrix.det_eq_elem_of_subsingleton _ i
      rw [h1] at hdet
      simp [hdet]
    rw [hA1, linearPermGate_one]
    exact (cliffordGroup n).one_mem
  · have : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
    refine Matrix.SpecialLinearGroup.diagonal_transvection_induction'
      (fun M ↦ linearPermGate M ∈ cliffordGroup n) A ?_ ?_ ?_
    · intro i j hij c hc
      have hc1 : c = 1 := by revert c hc; decide
      subst hc1
      have h1 : Matrix.SpecialLinearGroup.diag2n hij (1 : ZMod 2) hc = 1 := by
        apply Subtype.ext; ext a b
        simp [Matrix.SpecialLinearGroup.diag2n]
      rw [h1, linearPermGate_one]
      exact (cliffordGroup n).one_mem
    · intro i j hij a
      have ha : a = 0 ∨ a = 1 := by revert a; decide
      rcases ha with rfl | rfl
      · rw [Matrix.SpecialLinearGroup.transvection_coeff_zero, linearPermGate_one]
        exact (cliffordGroup n).one_mem
      · rw [linearPermGate_transvection_one hij]
        exact placedCNOT_mem_cliffordGroup j i hij.symm
    · intro X Y hX hY
      rw [linearPermGate_mul]
      exact (cliffordGroup n).mul_mem hX hY

end Papers.arxiv_2110_10292
