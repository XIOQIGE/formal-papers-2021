module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farid Shahandeh, "Quantum computational
   advantage implies contextuality", arXiv:2112.00024, https://arxiv.org/abs/2112.00024.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_00024.BeltramettiBugajski

/-!
# Unconditional Refutations of Ontic Product-Space Factorizations (`arXiv:2112.00024`)

This module refutes the single-qubit and pairwise ontic product-space factorization claims in the
proof of the Main Theorem of `main.tex` (`main.tex:348-366`,
`main.tex:411-412`):

* **Single-qubit factorization (`main.tex:351-354`)**: For every `n ≥ 2`, the unital, bijectively
  deterministic Beltrametti–Bugajski NCOM `beltramettiBugajskiModel n` — as well as the canonical
  operational-quotient NCOM over the 1- and 2-qubit gate set `{H, NOT, CNOT}` for `n = 2` — admits
  NO Cartesian product decomposition `Λ ≃ (∀ i, Λ_local i) × Λ_nl` in which single-qubit circuits
  on wire `i` modify only the `i`-th factor, witnessed by the Bell state `|Φ⁺⟩` under `Z^{(0)}` vs
  `Z^{(1)}` (`not_single_qubit_factorization_beltramettiBugajski`,
  `not_single_qubit_factorization_operationalQuotient`).
* **Pairwise factorization (`main.tex:356-365`, `411-412`)**: For every `n ≥ 4`,
  `beltramettiBugajskiModel n` — as well as `operationalQuotientModel` over `{H, NOT, CNOT}` for
  `n = 4` — admits NO pairwise product decomposition
  `Λ ≃ ((∀ i, Λ_local i) × (∀ i < j, Λ_pair i j)) × Λ_nl`, witnessed by the 4-qubit GHZ state
  `|GHZ₄⟩` under the genuinely entangling disjoint-pair gates `CZ_{0,1}` vs `CZ_{2,3}`
  (`not_pairwise_factorization_beltramettiBugajski`,
  `not_pairwise_factorization_operationalQuotient`).

## Main results

* `Papers.arxiv_2112_00024.disjoint_coordinate_action_fixed`
* `Papers.arxiv_2112_00024.not_single_qubit_factorization_beltramettiBugajski`
* `Papers.arxiv_2112_00024.not_single_qubit_factorization_operationalQuotient`
* `Papers.arxiv_2112_00024.not_pairwise_factorization_beltramettiBugajski`
* `Papers.arxiv_2112_00024.not_pairwise_factorization_operationalQuotient`
* `Papers.arxiv_2112_00024.beltramettiBugajski_twoQubit_nonvacuity`
-/

public section

namespace Papers.arxiv_2112_00024

open Cslib.Quantum MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

/-- General disjoint-coordinate obstruction: if `T₁, T₂ : Λ → Λ` act on a product space by
modifying disjoint sets of coordinates `S₁, S₂`, then any point where `T₁ l = T₂ l` must be a
fixed point `T₁ l = l`. -/
theorem disjoint_coordinate_action_fixed {Λ ι : Type*} {F : ι → Type*}
    (e : Λ ≃ ∀ c : ι, F c) {T₁ T₂ : Λ → Λ} {S₁ S₂ : Set ι}
    (hdisj : Disjoint S₁ S₂)
    (h₁ : ∀ l c, c ∉ S₁ → e (T₁ l) c = e l c)
    (h₂ : ∀ l c, c ∉ S₂ → e (T₂ l) c = e l c)
    {l : Λ} (heq : T₁ l = T₂ l) : T₁ l = l := by
  apply e.injective
  funext c
  by_cases hc : c ∈ S₁
  · have hc2 : c ∉ S₂ := Set.disjoint_left.mp hdisj hc
    rw [heq, h₂ l c hc2]
  · exact h₁ l c hc

/-- Single-qubit Cartesian product factorization claimed in `main.tex:351-354`:
`Λ ≃ (∀ i : Fin n, Λ_local i) × Λ_nl`, where every single-qubit circuit supported on wire `i`
acts deterministically by modifying only the `i`-th local factor `Λ_local i` and fixing all
other local factors and `Λ_nl`. -/
@[expose] def HasSingleQubitFactorization {n : ℕ} {O : OperationalCircuitTheory}
    (singleWire : Fin n → O.Trans → Prop) {Λ : Type} [MeasurableSpace Λ]
    (M : OntologicalModel O Λ) : Prop :=
  ∃ (Λ_local : Fin n → Type) (Λ_nl : Type) (e : Λ ≃ (∀ i : Fin n, Λ_local i) × Λ_nl),
    ∀ (i : Fin n) (t : O.Trans), singleWire i t →
      ∃ f : Λ_local i → Λ_local i, ∀ l : Λ,
        M.trans t l = Measure.dirac (e.symm (Function.update (e l).1 i (f ((e l).1 i)), (e l).2))

/-- Pairwise product factorization claimed in `main.tex:356-365` and `main.tex:411-412`:
`Λ ≃ ((∀ i : Fin n, Λ_local i) × (∀ p : {p : Fin n × Fin n // p.1 < p.2}, Λ_pair p)) × Λ_nl`,
where every two-qubit circuit supported on a pair `{i, j}` (`i < j`) acts deterministically while
leaving all other local coordinates `k ∉ {i, j}`, all other pairwise coordinates `p ≠ (i, j)`,
and the higher-order nonlocal space `Λ_nl` unchanged. -/
@[expose] def HasPairwiseFactorization {n : ℕ} {O : OperationalCircuitTheory}
    (pairWires : (i j : Fin n) → i < j → O.Trans → Prop) {Λ : Type} [MeasurableSpace Λ]
    (M : OntologicalModel O Λ) : Prop :=
  ∃ (Λ_local : Fin n → Type) (Λ_pair : {p : Fin n × Fin n // p.1 < p.2} → Type) (Λ_nl : Type)
    (e : Λ ≃ ((∀ i : Fin n, Λ_local i) × (∀ p : {p : Fin n × Fin n // p.1 < p.2}, Λ_pair p)) ×
      Λ_nl),
    ∀ (i j : Fin n) (hij : i < j) (t : O.Trans), pairWires i j hij t →
      ∃ T : Λ → Λ, (∀ l, M.trans t l = Measure.dirac (T l)) ∧
        (∀ l (k : Fin n), k ≠ i → k ≠ j → (e (T l)).1.1 k = (e l).1.1 k) ∧
        (∀ l (p : {p : Fin n × Fin n // p.1 < p.2}), p ≠ ⟨(i, j), hij⟩ →
          (e (T l)).1.2 p = (e l).1.2 p) ∧
        (∀ l, (e (T l)).2 = (e l).2)

/-- Support predicate for a circuit acting only on a single wire `i`. -/
@[expose] def SupportedOnWire {n : ℕ} (i : Fin n) (C : Circuit n) : Prop :=
  ∀ g ∈ C, ∀ a : Fin g.arity, g.wires a = i

/-- Support predicate for a circuit acting only on the pair of wires `{i, j}`. -/
@[expose] def SupportedOnPair {n : ℕ} (i j : Fin n) (_ : i < j) (C : Circuit n) : Prop :=
  ∀ g ∈ C, ∀ a : Fin g.arity, g.wires a = i ∨ g.wires a = j

/-- Place a 1-qubit gate `U` on wire `i : Fin n`. -/
noncomputable def placeSingle {n : ℕ} (U : Gate 1) (i : Fin n) : PlacedGate n where
  arity := 1
  gate := U
  wires := ⟨fun _ => i, fun a b _ => Subsingleton.elim a b⟩

/-- Place a 2-qubit gate `U` on distinct wires `i, j : Fin n`. -/
noncomputable def placePair {n : ℕ} (U : Gate 2) (i j : Fin n) (hij : i ≠ j) : PlacedGate n where
  arity := 2
  gate := U
  wires := ⟨fun a => if a = 0 then i else j, fun a b h => by
    fin_cases a <;> fin_cases b <;> simp_all⟩

/-- The single-qubit Pauli-Z circuit `H · NOT · H` on wire `i`, built strictly from
`{H, NOT} ⊆ twoQubitGateSet`. -/
noncomputable def pauliZCirc {n : ℕ} (i : Fin n) : Circuit n :=
  [placeSingle Gate.hadamard i, placeSingle Gate.not i, placeSingle Gate.hadamard i]

/-- The genuinely entangling two-qubit controlled-Z circuit `H_j · CNOT_{i,j} · H_j` on distinct
wires `i ≠ j`, built strictly from `{H, CNOT} ⊆ twoQubitGateSet`. -/
noncomputable def czCirc {n : ℕ} (i j : Fin n) (hij : i ≠ j) : Circuit n :=
  [placeSingle Gate.hadamard j, placePair Gate.cnot i j hij, placeSingle Gate.hadamard j]

private lemma pauliZCirc_isOver {n : ℕ} (i : Fin n) :
    (pauliZCirc i).IsOver twoQubitGateSet := by
  intro g hg
  simp only [pauliZCirc, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;>
    simp [placeSingle, mem_twoQubitGateSet_hadamard, mem_twoQubitGateSet_not]

private lemma czCirc_isOver {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    (czCirc i j hij).IsOver twoQubitGateSet := by
  intro g hg
  simp only [czCirc, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;>
    simp [placeSingle, placePair, mem_twoQubitGateSet_hadamard, mem_twoQubitGateSet_cnot]

private lemma pauliZCirc_supported {n : ℕ} (i : Fin n) :
    SupportedOnWire i (pauliZCirc i) := by
  intro g hg a
  simp only [pauliZCirc, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> rfl

private lemma czCirc_supported {n : ℕ} (i j : Fin n) (hij : i < j) :
    SupportedOnPair i j hij (czCirc i j hij.ne) := by
  intro g hg a
  simp only [czCirc, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact Or.inr rfl
  · fin_cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  · exact Or.inr rfl

private lemma eval_placeSingle_hadamard_ket {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    (placeSingle Gate.hadamard i).eval (ket x) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (Function.update x i false) +
        (if x i then (-1 : ℂ) else 1) • ket (Function.update x i true)) := by
  ext y
  unfold placeSingle
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
  simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    ket_apply]
  let A : Fin 1 ↪ Fin n := ⟨fun _ => i, fun a b _ => Subsingleton.elim a b⟩
  change (if ∀ j : Fin n, (¬∃ a : Fin 1, A a = j) → y j = x j then
      (Gate.hadamard : Matrix _ _ ℂ) (y ∘ A) (x ∘ A) else 0) = _
  by_cases hoff : ∀ j : Fin n, j ≠ i → y j = x j
  · have hcond : ∀ j : Fin n, (¬∃ a : Fin 1, A a = j) → y j = x j := fun j hj =>
      hoff j fun h => hj ⟨0, h.symm⟩
    rw [ite_eq_left hcond, Gate.hadamard_apply]
    have hA0 : A 0 = i := rfl
    simp only [Function.comp_apply, hA0]
    have hyf : y = Function.update x i false ↔ y i = false := by
      constructor
      · intro h; rw [h, Function.update_self]
      · intro hyi
        funext j
        by_cases hj : j = i
        · subst hj; rw [Function.update_self, hyi]
        · rw [Function.update_of_ne hj, hoff j hj]
    have hyt : y = Function.update x i true ↔ y i = true := by
      constructor
      · intro h; rw [h, Function.update_self]
      · intro hyi
        funext j
        by_cases hj : j = i
        · subst hj; rw [Function.update_self, hyi]
        · rw [Function.update_of_ne hj, hoff j hj]
    simp only [hyf, hyt]
    cases hxi : x i <;> cases hyi : y i <;> simp
  · push Not at hoff
    obtain ⟨j, hji, hyx⟩ := hoff
    have hcond : ¬ ∀ j : Fin n, (¬∃ a : Fin 1, A a = j) → y j = x j := fun h =>
      hyx (h j fun ⟨_, hEq⟩ => hji hEq.symm)
    rw [ite_eq_right hcond]
    have hne1 : y ≠ Function.update x i false := fun h =>
      hyx (by rw [h, Function.update_of_ne hji])
    have hne2 : y ≠ Function.update x i true := fun h =>
      hyx (by rw [h, Function.update_of_ne hji])
    simp [hne1, hne2]

private lemma eval_placeSingle_not_ket {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    (placeSingle Gate.not i).eval (ket x) = ket (Function.update x i (!x i)) := by
  unfold placeSingle Gate.not Gate.ofInvolutive
  exact PlacedGate.eval_ofPerm_ket_of_update _ _ 0 (fun z => !z 0) (fun z => by
    funext a
    rw [Subsingleton.elim a 0, Function.update_self]
    rfl) x

private lemma eval_placePair_cnot_ket {n : ℕ} (i j : Fin n) (hij : i ≠ j) (x : Fin n → Bool) :
    (placePair Gate.cnot i j hij).eval (ket x) =
      ket (Function.update x j (xor (x j) (x i))) := by
  unfold placePair Gate.cnot Gate.ofInvolutive
  exact PlacedGate.eval_ofPerm_ket_of_update _ _ 1 (fun z => xor (z 1) (z 0)) (fun _ => rfl) x

/-- Action of `pauliZCirc i` on any computational basis state: `Z_i |x⟩ = (-1)^{x_i} |x⟩`. -/
theorem eval_pauliZCirc_ket {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    (pauliZCirc i).eval (ket x) = (if x i then (-1 : ℂ) else 1) • ket x := by
  have hinv2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2⁻¹ : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    push_cast
    rfl
  simp only [pauliZCirc, Circuit.eval_cons, Circuit.eval_nil]
  rw [eval_placeSingle_hadamard_ket]
  simp only [map_smul, map_add, eval_placeSingle_not_ket, Function.update_self, Bool.not_false,
    Bool.not_true, Function.update_idem, eval_placeSingle_hadamard_ket, Bool.false_eq_true,
    ite_false, ite_true]
  ext y
  cases hxi : x i
  · have hx0 : Function.update x i false = x := Function.update_eq_self_iff.mpr hxi.symm
    rw [hx0]
    simp only [Bool.false_eq_true, ite_false, one_smul, WithLp.ofLp_smul, WithLp.ofLp_add,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    linear_combination ((ket x).ofLp y * 2) * hinv2
  · have hx1 : Function.update x i true = x := Function.update_eq_self_iff.mpr hxi.symm
    rw [hx1]
    simp only [ite_true, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul]
    linear_combination (-((ket x).ofLp y * 2)) * hinv2

/-- Action of `czCirc i j` on any computational basis state:
`CZ_{i,j} |x⟩ = (-1)^{x_i ∧ x_j} |x⟩`. -/
theorem eval_czCirc_ket {n : ℕ} (i j : Fin n) (hij : i ≠ j) (x : Fin n → Bool) :
    (czCirc i j hij).eval (ket x) = (if x i && x j then (-1 : ℂ) else 1) • ket x := by
  have hinv2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2⁻¹ : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    push_cast
    rfl
  simp only [czCirc, Circuit.eval_cons, Circuit.eval_nil]
  rw [eval_placeSingle_hadamard_ket]
  simp only [map_smul, map_add, eval_placePair_cnot_ket, Function.update_self,
    Function.update_of_ne hij, Function.update_idem, eval_placeSingle_hadamard_ket]
  ext y
  cases hxi : x i <;> cases hxj : x j
  · have hx0 : Function.update x j false = x := Function.update_eq_self_iff.mpr hxj.symm
    rw [hx0]
    simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.false_and, Bool.false_eq_true,
      ite_false, ite_true, one_smul, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply,
      Pi.add_apply, smul_eq_mul]
    linear_combination ((ket x).ofLp y * 2) * hinv2
  · have hx1 : Function.update x j true = x := Function.update_eq_self_iff.mpr hxj.symm
    rw [hx1]
    simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.false_and, Bool.false_eq_true,
      ite_false, ite_true, one_smul, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply,
      Pi.add_apply, smul_eq_mul]
    linear_combination ((ket x).ofLp y * 2) * hinv2
  · have hx0 : Function.update x j false = x := Function.update_eq_self_iff.mpr hxj.symm
    rw [hx0]
    simp only [Bool.false_xor, Bool.true_xor, Bool.not_true, Bool.and_false, Bool.false_eq_true,
      ite_false, ite_true, one_smul, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply,
      Pi.add_apply, smul_eq_mul]
    linear_combination ((ket x).ofLp y * 2) * hinv2
  · have hx1 : Function.update x j true = x := Function.update_eq_self_iff.mpr hxj.symm
    rw [hx1]
    simp only [Bool.false_xor, Bool.true_xor, Bool.not_true, Bool.and_self, Bool.false_eq_true,
      ite_false, ite_true, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul]
    linear_combination (-((ket x).ofLp y * 2)) * hinv2

/-- Prepare the Bell-type state `(|0…0⟩ + |110…0⟩)/√2` on `n ≥ 2` qubits via `H_0` then
`CNOT_{0,1}` (using only `{H, CNOT} ⊆ twoQubitGateSet`). -/
noncomputable def bellPrepCirc (n : ℕ) (hn : 2 ≤ n) : Circuit n :=
  [placeSingle Gate.hadamard ⟨0, by omega⟩,
   placePair Gate.cnot ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff])]

private lemma bellPrepCirc_isOver (n : ℕ) (hn : 2 ≤ n) :
    (bellPrepCirc n hn).IsOver twoQubitGateSet := by
  intro g hg
  simp only [bellPrepCirc, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl <;>
    simp [placeSingle, placePair, mem_twoQubitGateSet_hadamard, mem_twoQubitGateSet_cnot]

private def bellBit1 (n : ℕ) : Fin n → Bool :=
  fun k => k.1 == 0 || k.1 == 1

private lemma eval_bellPrepCirc_zero (n : ℕ) (hn : 2 ≤ n) :
    (bellPrepCirc n hn).eval (ket (fun _ => false)) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (fun _ => false) + ket (bellBit1 n)) := by
  simp only [bellPrepCirc, Circuit.eval_cons, Circuit.eval_nil]
  rw [eval_placeSingle_hadamard_ket, map_smul, map_add]
  simp only [Bool.false_eq_true, ite_false, one_smul, eval_placePair_cnot_ket]
  congr 1
  congr 1
  · congr 1
    funext k
    by_cases hk1 : k = ⟨1, by omega⟩
    · subst hk1
      simp [Function.update_self]
    · by_cases hk0 : k = ⟨0, by omega⟩
      · subst hk0; simp
      · simp [Function.update_of_ne hk1]
  · congr 1
    funext k
    by_cases hk1 : k = ⟨1, by omega⟩
    · subst hk1
      simp [Function.update_self, bellBit1]
    · by_cases hk0 : k = ⟨0, by omega⟩
      · subst hk0
        simp [bellBit1]
      · have h0 : k.1 ≠ 0 := fun h => hk0 (Fin.ext h)
        have h1 : k.1 ≠ 1 := fun h => hk1 (Fin.ext h)
        simp [Function.update_of_ne hk1, Function.update_of_ne hk0, bellBit1, h0, h1]

private lemma bell_z_same_and_distinct (n : ℕ) (hn : 2 ≤ n) :
    let ψBell := (bellPrepCirc n hn).eval (ket (fun _ => false))
    let w0 : Fin n := ⟨0, by omega⟩
    let w1 : Fin n := ⟨1, by omega⟩
    (pauliZCirc w0).eval ψBell = (pauliZCirc w1).eval ψBell ∧
    pureState ((pauliZCirc w0).eval ψBell) ≠ pureState ψBell := by
  intro ψBell w0 w1
  have hbell : ψBell = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
      (ket (fun _ => false) + ket (bellBit1 n)) := eval_bellPrepCirc_zero n hn
  have hz0 : (pauliZCirc w0).eval ψBell = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
      (ket (fun _ => false) - ket (bellBit1 n)) := by
    rw [hbell, map_smul, map_add, eval_pauliZCirc_ket, eval_pauliZCirc_ket]
    simp [w0, bellBit1, sub_eq_add_neg]
  have hz1 : (pauliZCirc w1).eval ψBell = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
      (ket (fun _ => false) - ket (bellBit1 n)) := by
    rw [hbell, map_smul, map_add, eval_pauliZCirc_ket, eval_pauliZCirc_ket]
    simp [w1, bellBit1, sub_eq_add_neg]
  refine ⟨hz0.trans hz1.symm, fun hEq => ?_⟩
  have hent := congrFun (congrFun hEq (fun _ => false)) (bellBit1 n)
  rw [hz0, hbell] at hent
  have hne : (fun _ : Fin n => false) ≠ bellBit1 n := fun h => by
    have := congrFun h w0
    simp [w0, bellBit1] at this
  simp only [pureState_apply, WithLp.ofLp_smul, WithLp.ofLp_add, WithLp.ofLp_sub,
    Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, ket_apply, ite_true, hne,
    hne.symm, ite_false, add_zero, zero_add, sub_zero, zero_sub, mul_neg, mul_one,
    star_neg] at hent
  have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2⁻¹ : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (by norm_num)]
    push_cast
    rfl
  rw [hsq] at hent
  norm_num at hent

private lemma dirac_injective {Λ : Type*} [MeasurableSpace Λ] [MeasurableSingletonClass Λ]
    {a b : Λ} (h : Measure.dirac a = Measure.dirac b) : a = b := by
  have h1 := congrArg (fun μ => μ {a}) h
  rw [Measure.dirac_apply' _ (measurableSet_singleton a),
    Measure.dirac_apply' _ (measurableSet_singleton a),
    Set.indicator_of_mem (Set.mem_singleton a), Pi.one_apply] at h1
  by_contra hne
  rw [Set.indicator_of_notMem (fun hm => hne (Set.mem_singleton_iff.mp hm).symm)] at h1
  exact one_ne_zero h1

/-- **Unconditional Refutation 1 (Single-Qubit Ontic Factorization, `main.tex:351-354`)**:
for every `n ≥ 2`, the unital, bijectively deterministic Beltrametti–Bugajski NCOM
`beltramettiBugajskiModel n` admits NO single-qubit Cartesian product factorization
`PureState n ≃ (∀ i : Fin n, Λ_local i) × Λ_nl`. -/
theorem not_single_qubit_factorization_beltramettiBugajski (n : ℕ) (hn : 2 ≤ n) :
    ¬ @HasSingleQubitFactorization n (fullQuantumCircuitTheory n)
        (fun i (C : Circuit n) => SupportedOnWire i C)
        (PureState n) (borel (PureState n)) (beltramettiBugajskiModel n) := by
  let _ : MeasurableSpace (PureState n) := borel (PureState n)
  have _ : MeasurableSingletonClass (PureState n) := measurableSingletonClass_borel_pureState n
  rintro ⟨Λ_local, Λ_nl, e, hfac⟩
  let w0 : Fin n := ⟨0, by omega⟩
  let w1 : Fin n := ⟨1, by omega⟩
  obtain ⟨f0, hf0⟩ := hfac w0 (pauliZCirc w0) (pauliZCirc_supported w0)
  obtain ⟨f1, hf1⟩ := hfac w1 (pauliZCirc w1) (pauliZCirc_supported w1)
  have hT0 : ∀ ρ : PureState n, PureState.evolve (pauliZCirc w0).matrix ρ =
      e.symm (Function.update (e ρ).1 w0 (f0 ((e ρ).1 w0)), (e ρ).2) := fun ρ =>
    dirac_injective ((beltramettiBugajskiModel_trans_apply n (pauliZCirc w0) ρ).symm.trans (hf0 ρ))
  have hT1 : ∀ ρ : PureState n, PureState.evolve (pauliZCirc w1).matrix ρ =
      e.symm (Function.update (e ρ).1 w1 (f1 ((e ρ).1 w1)), (e ρ).2) := fun ρ =>
    dirac_injective ((beltramettiBugajskiModel_trans_apply n (pauliZCirc w1) ρ).symm.trans (hf1 ρ))
  let ρBell : PureState n :=
    PureState.evolve (bellPrepCirc n hn).matrix (PureState.ofKet fun _ => false)
  have ⟨hzeq, hzneq⟩ := bell_z_same_and_distinct n hn
  have hact_eq : PureState.evolve (pauliZCirc w0).matrix ρBell =
      PureState.evolve (pauliZCirc w1).matrix ρBell := by
    simp only [ρBell, PureState.evolve_ofKet, PureState.evolve_ofUnit]
    exact PureState.ofUnit_congr hzeq
  have hact_neq : PureState.evolve (pauliZCirc w0).matrix ρBell ≠ ρBell := by
    intro h
    have hval := congrArg Subtype.val h
    simp only [ρBell, PureState.evolve_ofKet, PureState.evolve_ofUnit, PureState.val_ofUnit] at hval
    exact hzneq hval
  have hfixed : PureState.evolve (pauliZCirc w0).matrix ρBell = ρBell := by
    have he := congrArg e hact_eq
    rw [hT0, hT1, e.apply_symm_apply, e.apply_symm_apply] at he
    have hfst := congrArg (fun p => p.1 w0) he
    have hne01 : w0 ≠ w1 := by simp [w0, w1, Fin.ext_iff]
    simp only [Function.update_self, Function.update_of_ne hne01] at hfst
    rw [hT0, hfst, Function.update_eq_self, Prod.mk.eta, e.symm_apply_apply]
  exact hact_neq hfixed

/-- **Unconditional Refutation 2 (Single-Qubit Factorization on Finite Gate Set `{H, NOT, CNOT}`)**:
even restricted strictly to the 1- and 2-qubit gate set `twoQubitGateSet` (`{H, NOT, CNOT}`),
the unital deterministic NCOM `operationalQuotientModel (quantumCircuitTheory 2 twoQubitGateSet)`
admits NO single-qubit Cartesian product factorization (`main.tex:351-354`). -/
theorem not_single_qubit_factorization_operationalQuotient :
    ¬ @HasSingleQubitFactorization 2 (quantumCircuitTheory 2 twoQubitGateSet)
        (fun i (C : (quantumCircuitTheory 2 twoQubitGateSet).Trans) => SupportedOnWire i C.1)
        (OpState (quantumCircuitTheory 2 twoQubitGateSet)) ⊤
        (operationalQuotientModel (quantumCircuitTheory 2 twoQubitGateSet)) := by
  let _ : MeasurableSpace (OpState (quantumCircuitTheory 2 twoQubitGateSet)) := ⊤
  have _ : MeasurableSingletonClass (OpState (quantumCircuitTheory 2 twoQubitGateSet)) :=
    ⟨fun _ => trivial⟩
  rintro ⟨Λ_local, Λ_nl, e, hfac⟩
  let z0 : (quantumCircuitTheory 2 twoQubitGateSet).Trans := ⟨pauliZCirc 0, pauliZCirc_isOver 0⟩
  let z1 : (quantumCircuitTheory 2 twoQubitGateSet).Trans := ⟨pauliZCirc 1, pauliZCirc_isOver 1⟩
  let bPrep : (quantumCircuitTheory 2 twoQubitGateSet).Trans :=
    ⟨bellPrepCirc 2 (le_refl 2), bellPrepCirc_isOver 2 (le_refl 2)⟩
  obtain ⟨f0, hf0⟩ := hfac 0 z0 (pauliZCirc_supported 0)
  obtain ⟨f1, hf1⟩ := hfac 1 z1 (pauliZCirc_supported 1)
  have hT0 : ∀ l, opStateStep _ z0 l =
      e.symm (Function.update (e l).1 0 (f0 ((e l).1 0)), (e l).2) := fun l =>
    dirac_injective ((operationalQuotientModel_trans_apply _ z0 l).symm.trans (hf0 l))
  have hT1 : ∀ l, opStateStep _ z1 l =
      e.symm (Function.update (e l).1 1 (f1 ((e l).1 1)), (e l).2) := fun l =>
    dirac_injective ((operationalQuotientModel_trans_apply _ z1 l).symm.trans (hf1 l))
  let p0 : (quantumCircuitTheory 2 twoQubitGateSet).Prep := fun _ => false
  let lBell : OpState (quantumCircuitTheory 2 twoQubitGateSet) := ⟦(p0, bPrep)⟧
  have ⟨hzeq, _⟩ := bell_z_same_and_distinct 2 (le_refl 2)
  have hact_eq : opStateStep _ z0 lBell = opStateStep _ z1 lBell := by
    dsimp only [lBell]
    rw [opStateStep_mk, opStateStep_mk]
    refine Quotient.sound fun Cpost M y => ?_
    change M.outcomePMF (PureState.evolve ((bPrep.1 ++ z0.1) ++ Cpost.1).matrix
        (PureState.ofKet fun _ => false)) y =
      M.outcomePMF (PureState.evolve ((bPrep.1 ++ z1.1) ++ Cpost.1).matrix
        (PureState.ofKet fun _ => false)) y
    have hmat : PureState.evolve z0.1.matrix
          (PureState.evolve bPrep.1.matrix (PureState.ofKet fun _ => false)) =
        PureState.evolve z1.1.matrix
          (PureState.evolve bPrep.1.matrix (PureState.ofKet fun _ => false)) := by
      simp only [PureState.evolve_ofKet, PureState.evolve_ofUnit]
      exact PureState.ofUnit_congr hzeq
    simp only [Circuit.matrix_append, PureState.evolve_mul]
    rw [hmat]
  have hfixed : opStateStep _ z0 lBell = lBell := by
    have he := congrArg e hact_eq
    rw [hT0, hT1, e.apply_symm_apply, e.apply_symm_apply] at he
    have hfst := congrArg (fun p => p.1 0) he
    simp only [Function.update_self, Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide)] at hfst
    rw [hT0, hfst, Function.update_eq_self, Prod.mk.eta, e.symm_apply_apply]
  let uncomp : (quantumCircuitTheory 2 twoQubitGateSet).Trans :=
    ⟨[placePair Gate.cnot 0 1 (by decide), placeSingle Gate.hadamard 0], fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;>
        simp [placeSingle, placePair, mem_twoQubitGateSet_hadamard, mem_twoQubitGateSet_cnot]⟩
  dsimp only [lBell] at hfixed
  rw [opStateStep_mk] at hfixed
  have hprob_eq := Quotient.exact hfixed uncomp (SubsetMeas.full 2) [false, false]
  change (SubsetMeas.full 2).outcomePMF
      (PureState.evolve ((bPrep.1 ++ z0.1) ++ uncomp.1).matrix
        (PureState.ofKet fun _ => false)) [false, false] =
    (SubsetMeas.full 2).outcomePMF
      (PureState.evolve (bPrep.1 ++ uncomp.1).matrix
        (PureState.ofKet fun _ => false)) [false, false] at hprob_eq
  have hinv2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2⁻¹ : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    push_cast
    rfl
  have hplus_uncomp : uncomp.1.eval ((bellPrepCirc 2 (le_refl 2)).eval (ket fun _ => false)) =
      ket (fun _ => false) := by
    rw [eval_bellPrepCirc_zero]
    simp only [uncomp, Circuit.eval_cons, Circuit.eval_nil, map_smul, map_add,
      eval_placePair_cnot_ket, eval_placeSingle_hadamard_ket]
    have hbit0 : Function.update (fun _ : Fin 2 => false) 1 false = (fun _ : Fin 2 => false) := by
      funext k; fin_cases k <;> rfl
    have hbit1 : Function.update (bellBit1 2) 1 (xor (bellBit1 2 1) (bellBit1 2 0)) =
        Function.update (fun _ : Fin 2 => false) 0 true := by
      funext k; fin_cases k <;> rfl
    simp only [Bool.false_xor, hbit0, hbit1, Function.update_self, Function.update_idem]
    ext y
    simp only [Bool.false_eq_true, ite_false, ite_true, one_smul, WithLp.ofLp_smul,
      WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    have hupd0 : Function.update (fun _ : Fin 2 => false) 0 false = (fun _ : Fin 2 => false) := by
      funext k; fin_cases k <;> rfl
    rw [hupd0]
    linear_combination ((ket fun _ : Fin 2 => false).ofLp y * 2) * hinv2
  have hminus_uncomp : uncomp.1.eval
      ((pauliZCirc 0).eval ((bellPrepCirc 2 (le_refl 2)).eval (ket fun _ => false))) =
      ket (Function.update (fun _ : Fin 2 => false) 0 true) := by
    rw [eval_bellPrepCirc_zero, map_smul, map_add, eval_pauliZCirc_ket, eval_pauliZCirc_ket]
    have hz_one : (if bellBit1 2 0 then (-1 : ℂ) else 1) = -1 := by simp [bellBit1]
    have hz_zero : (if (fun _ : Fin 2 => false) 0 then (-1 : ℂ) else 1) = 1 := by simp
    rw [hz_one, hz_zero, one_smul]
    simp only [uncomp, Circuit.eval_cons, Circuit.eval_nil, map_smul, map_add,
      eval_placePair_cnot_ket]
    have hbit0 : Function.update (fun _ : Fin 2 => false) 1 false = (fun _ : Fin 2 => false) := by
      funext k; fin_cases k <;> rfl
    have hbit1 : Function.update (bellBit1 2) 1 (xor (bellBit1 2 1) (bellBit1 2 0)) =
        Function.update (fun _ : Fin 2 => false) 0 true := by
      funext k; fin_cases k <;> rfl
    simp only [Bool.false_xor, hbit0, hbit1, eval_placeSingle_hadamard_ket, Function.update_self,
      Function.update_idem]
    ext y
    simp only [Bool.false_eq_true, ite_false, ite_true, one_smul, WithLp.ofLp_smul,
      WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    have hupd0 : Function.update (fun _ : Fin 2 => false) 0 false = (fun _ : Fin 2 => false) := by
      funext k; fin_cases k <;> rfl
    rw [hupd0]
    linear_combination ((ket (Function.update (fun _ : Fin 2 => false) 0 true)).ofLp y * 2) * hinv2
  have hLHS : PureState.evolve ((bPrep.1 ++ z0.1) ++ uncomp.1).matrix
      (PureState.ofKet fun _ => false) =
      PureState.ofKet (Function.update (fun _ : Fin 2 => false) 0 true) := by
    rw [PureState.evolve_ofKet, PureState.ofKet_eq_ofUnit]
    refine PureState.ofUnit_congr ?_
    change Circuit.eval ((bPrep.1 ++ z0.1) ++ uncomp.1) (ket fun _ => false) = _
    rw [Circuit.eval_append, Circuit.eval_append]
    exact hminus_uncomp
  have hRHS : PureState.evolve (bPrep.1 ++ uncomp.1).matrix
      (PureState.ofKet fun _ => false) =
      PureState.ofKet (fun _ => false) := by
    rw [PureState.evolve_ofKet, PureState.ofKet_eq_ofUnit]
    refine PureState.ofUnit_congr ?_
    change Circuit.eval (bPrep.1 ++ uncomp.1) (ket fun _ => false) = _
    rw [Circuit.eval_append]
    exact hplus_uncomp
  rw [hLHS, hRHS, SubsetMeas.outcomePMF_apply, SubsetMeas.outcomePMF_apply,
    SubsetMeas.outcomeProb_ofKet, SubsetMeas.outcomeProb_ofKet] at hprob_eq
  have hL : List.ofFn ((Function.update (fun _ : Fin 2 => false) 0 true) ∘
      (SubsetMeas.full 2).wires) = [true, false] := by decide
  have hR : List.ofFn ((fun _ : Fin 2 => false) ∘ (SubsetMeas.full 2).wires) = [false, false] := by
    decide
  rw [hL, hR] at hprob_eq
  simp at hprob_eq

/-- Prepare the 4-qubit GHZ state `(|0…0⟩ + |11110…0⟩)/√2` on `n ≥ 4` qubits using only
`{H, CNOT} ⊆ twoQubitGateSet`. -/
noncomputable def ghz4PrepCirc (n : ℕ) (hn : 4 ≤ n) : Circuit n :=
  [placeSingle Gate.hadamard ⟨0, by omega⟩,
   placePair Gate.cnot ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff]),
   placePair Gate.cnot ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.ext_iff]),
   placePair Gate.cnot ⟨2, by omega⟩ ⟨3, by omega⟩ (by simp [Fin.ext_iff])]

private lemma ghz4PrepCirc_isOver (n : ℕ) (hn : 4 ≤ n) :
    (ghz4PrepCirc n hn).IsOver twoQubitGateSet := by
  intro g hg
  simp only [ghz4PrepCirc, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;>
    simp [placeSingle, placePair, mem_twoQubitGateSet_hadamard, mem_twoQubitGateSet_cnot]

private def ghz4Bit1 (n : ℕ) : Fin n → Bool :=
  fun k => k.1 < 4

private lemma eval_ghz4PrepCirc_zero (n : ℕ) (hn : 4 ≤ n) :
    (ghz4PrepCirc n hn).eval (ket (fun _ => false)) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (fun _ => false) + ket (ghz4Bit1 n)) := by
  simp only [ghz4PrepCirc, Circuit.eval_cons, Circuit.eval_nil]
  rw [eval_placeSingle_hadamard_ket]
  simp only [Bool.false_eq_true, ite_false, one_smul, map_smul, map_add, eval_placePair_cnot_ket]
  congr 1
  congr 1
  · congr 1
    funext k
    by_cases h3 : k = ⟨3, by omega⟩
    · subst h3; simp [Function.update_self, Function.update_of_ne, Fin.ext_iff]
    · by_cases h2 : k = ⟨2, by omega⟩
      · subst h2; simp [Function.update_self, Function.update_of_ne, Fin.ext_iff]
      · by_cases h1 : k = ⟨1, by omega⟩
        · subst h1; simp [Function.update_self, Function.update_of_ne, Fin.ext_iff]
        · by_cases h0 : k = ⟨0, by omega⟩
          · subst h0; simp [Function.update_self, Function.update_of_ne, Fin.ext_iff]
          · simp [Function.update_of_ne h3]
  · congr 1
    funext k
    by_cases h3 : k = ⟨3, by omega⟩
    · subst h3; simp [Function.update_self, Function.update_of_ne, Fin.ext_iff, ghz4Bit1]
    · by_cases h2 : k = ⟨2, by omega⟩
      · subst h2; simp [Function.update_self, Function.update_of_ne, Fin.ext_iff, ghz4Bit1]
      · by_cases h1 : k = ⟨1, by omega⟩
        · subst h1; simp [Function.update_self, Function.update_of_ne, Fin.ext_iff, ghz4Bit1]
        · by_cases h0 : k = ⟨0, by omega⟩
          · subst h0; simp [Function.update_self, Function.update_of_ne, Fin.ext_iff, ghz4Bit1]
          · have hge : ¬ k.1 < 4 := by
              intro hlt
              have : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 ∨ k.1 = 3 := by omega
              rcases this with h | h | h | h
              · exact h0 (Fin.ext h)
              · exact h1 (Fin.ext h)
              · exact h2 (Fin.ext h)
              · exact h3 (Fin.ext h)
            simp [Function.update_of_ne h3, Function.update_of_ne h2,
              Function.update_of_ne h1, Function.update_of_ne h0, ghz4Bit1, hge]

private lemma ghz4_cz_same_and_distinct (n : ℕ) (hn : 4 ≤ n) :
    let ψGHZ := (ghz4PrepCirc n hn).eval (ket (fun _ => false))
    let w0 : Fin n := ⟨0, by omega⟩
    let w1 : Fin n := ⟨1, by omega⟩
    let w2 : Fin n := ⟨2, by omega⟩
    let w3 : Fin n := ⟨3, by omega⟩
    (czCirc w0 w1 (by simp [w0, w1, Fin.ext_iff])).eval ψGHZ =
      (czCirc w2 w3 (by simp [w2, w3, Fin.ext_iff])).eval ψGHZ ∧
    pureState ((czCirc w0 w1 (by simp [w0, w1, Fin.ext_iff])).eval ψGHZ) ≠ pureState ψGHZ := by
  intro ψGHZ w0 w1 w2 w3
  have hghz : ψGHZ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
      (ket (fun _ => false) + ket (ghz4Bit1 n)) := eval_ghz4PrepCirc_zero n hn
  have hcz01 : (czCirc w0 w1 (by simp [w0, w1, Fin.ext_iff])).eval ψGHZ =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (fun _ => false) - ket (ghz4Bit1 n)) := by
    rw [hghz, map_smul, map_add, eval_czCirc_ket, eval_czCirc_ket]
    simp [w0, w1, ghz4Bit1, sub_eq_add_neg]
  have hcz23 : (czCirc w2 w3 (by simp [w2, w3, Fin.ext_iff])).eval ψGHZ =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (fun _ => false) - ket (ghz4Bit1 n)) := by
    rw [hghz, map_smul, map_add, eval_czCirc_ket, eval_czCirc_ket]
    simp [w2, w3, ghz4Bit1, sub_eq_add_neg]
  refine ⟨hcz01.trans hcz23.symm, fun hEq => ?_⟩
  have hent := congrFun (congrFun hEq (fun _ => false)) (ghz4Bit1 n)
  rw [hcz01, hghz] at hent
  have hne : (fun _ : Fin n => false) ≠ ghz4Bit1 n := fun h => by
    have := congrFun h w0
    simp [w0, ghz4Bit1] at this
  simp only [pureState_apply, WithLp.ofLp_smul, WithLp.ofLp_add, WithLp.ofLp_sub,
    Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, ket_apply, ite_true, hne,
    hne.symm, ite_false, add_zero, zero_add, sub_zero, zero_sub, mul_neg, mul_one,
    star_neg] at hent
  have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2⁻¹ : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (by norm_num)]
    push_cast
    rfl
  rw [hsq] at hent
  norm_num at hent

/-- **Unconditional Refutation 3 (Pairwise Ontic Factorization, `main.tex:356-365`, `411-412`)**:
for every `n ≥ 4`, the unital, bijectively deterministic Beltrametti–Bugajski NCOM
`beltramettiBugajskiModel n` admits NO pairwise product factorization
`PureState n ≃ ((∀ i, Λ_local i) × (∀ i < j, Λ_pair i j)) × Λ_nl`, witnessed by the 4-qubit GHZ
state under the genuinely entangling two-qubit gates `CZ_{0,1}` and `CZ_{2,3}` acting on
completely disjoint wire pairs `{0, 1}` and `{2, 3}`. -/
theorem not_pairwise_factorization_beltramettiBugajski (n : ℕ) (hn : 4 ≤ n) :
    ¬ @HasPairwiseFactorization n (fullQuantumCircuitTheory n)
        (fun i j hij (C : Circuit n) => SupportedOnPair i j hij C)
        (PureState n) (borel (PureState n)) (beltramettiBugajskiModel n) := by
  let _ : MeasurableSpace (PureState n) := borel (PureState n)
  have _ : MeasurableSingletonClass (PureState n) := measurableSingletonClass_borel_pureState n
  rintro ⟨Λ_local, Λ_pair, Λ_nl, e, hfac⟩
  let w0 : Fin n := ⟨0, by omega⟩
  let w1 : Fin n := ⟨1, by omega⟩
  let w2 : Fin n := ⟨2, by omega⟩
  let w3 : Fin n := ⟨3, by omega⟩
  have h01 : w0 < w1 := by simp [w0, w1, Fin.lt_def]
  have h23 : w2 < w3 := by simp [w2, w3, Fin.lt_def]
  obtain ⟨T01, hM01, hloc01, hpair01, hnl01⟩ :=
    hfac w0 w1 h01 (czCirc w0 w1 h01.ne) (czCirc_supported w0 w1 h01)
  obtain ⟨T23, hM23, hloc23, hpair23, _⟩ :=
    hfac w2 w3 h23 (czCirc w2 w3 h23.ne) (czCirc_supported w2 w3 h23)
  have hT01_eq : ∀ ρ, T01 ρ = PureState.evolve (czCirc w0 w1 h01.ne).matrix ρ := fun ρ =>
    dirac_injective ((hM01 ρ).symm.trans (beltramettiBugajskiModel_trans_apply n _ ρ))
  have hT23_eq : ∀ ρ, T23 ρ = PureState.evolve (czCirc w2 w3 h23.ne).matrix ρ := fun ρ =>
    dirac_injective ((hM23 ρ).symm.trans (beltramettiBugajskiModel_trans_apply n _ ρ))
  let ρGHZ : PureState n :=
    PureState.evolve (ghz4PrepCirc n hn).matrix (PureState.ofKet fun _ => false)
  have ⟨hzeq, hzneq⟩ := ghz4_cz_same_and_distinct n hn
  have hact_eq : T01 ρGHZ = T23 ρGHZ := by
    rw [hT01_eq, hT23_eq]
    simp only [ρGHZ, PureState.evolve_ofKet, PureState.evolve_ofUnit]
    exact PureState.ofUnit_congr hzeq
  have hact_neq : T01 ρGHZ ≠ ρGHZ := by
    rw [hT01_eq]
    intro h
    have hval := congrArg Subtype.val h
    simp only [ρGHZ, PureState.evolve_ofKet, PureState.evolve_ofUnit, PureState.val_ofUnit] at hval
    exact hzneq hval
  have hfixed : T01 ρGHZ = ρGHZ := by
    apply e.injective
    apply Prod.ext
    · apply Prod.ext
      · funext k
        by_cases hk : k = w0 ∨ k = w1
        · rcases hk with rfl | rfl
          · rw [hact_eq]
            exact hloc23 ρGHZ w0 (by simp [w0, w2, Fin.ext_iff]) (by simp [w0, w3, Fin.ext_iff])
          · rw [hact_eq]
            exact hloc23 ρGHZ w1 (by simp [w1, w2, Fin.ext_iff]) (by simp [w1, w3, Fin.ext_iff])
        · push Not at hk
          exact hloc01 ρGHZ k hk.1 hk.2
      · funext p
        by_cases hp : p = ⟨(w0, w1), h01⟩
        · subst hp
          rw [hact_eq]
          exact hpair23 ρGHZ ⟨(w0, w1), h01⟩ (by simp [w0, w2, Fin.ext_iff])
        · exact hpair01 ρGHZ p hp
    · exact hnl01 ρGHZ
  exact hact_neq hfixed

/-- **Unconditional Refutation 4 (Pairwise Factorization on Finite Gate Set `{H, NOT, CNOT}`)**:
even restricted strictly to `{H, NOT, CNOT}`,
`operationalQuotientModel (quantumCircuitTheory 4 twoQubitGateSet)` admits NO pairwise product
factorization (`main.tex:356-365`, `411-412`). -/
theorem not_pairwise_factorization_operationalQuotient :
    ¬ @HasPairwiseFactorization 4 (quantumCircuitTheory 4 twoQubitGateSet)
        (fun i j hij (C : (quantumCircuitTheory 4 twoQubitGateSet).Trans) =>
          SupportedOnPair i j hij C.1)
        (OpState (quantumCircuitTheory 4 twoQubitGateSet)) ⊤
        (operationalQuotientModel (quantumCircuitTheory 4 twoQubitGateSet)) := by
  let _ : MeasurableSpace (OpState (quantumCircuitTheory 4 twoQubitGateSet)) := ⊤
  have _ : MeasurableSingletonClass (OpState (quantumCircuitTheory 4 twoQubitGateSet)) :=
    ⟨fun _ => trivial⟩
  rintro ⟨Λ_local, Λ_pair, Λ_nl, e, hfac⟩
  have h01 : (0 : Fin 4) < 1 := by decide
  have h23 : (2 : Fin 4) < 3 := by decide
  let c01 : (quantumCircuitTheory 4 twoQubitGateSet).Trans :=
    ⟨czCirc 0 1 h01.ne, czCirc_isOver 0 1 h01.ne⟩
  let c23 : (quantumCircuitTheory 4 twoQubitGateSet).Trans :=
    ⟨czCirc 2 3 h23.ne, czCirc_isOver 2 3 h23.ne⟩
  let gPrep : (quantumCircuitTheory 4 twoQubitGateSet).Trans :=
    ⟨ghz4PrepCirc 4 (le_refl 4), ghz4PrepCirc_isOver 4 (le_refl 4)⟩
  obtain ⟨T01, hM01, hloc01, hpair01, hnl01⟩ :=
    hfac 0 1 h01 c01 (czCirc_supported 0 1 h01)
  obtain ⟨T23, hM23, hloc23, hpair23, _⟩ :=
    hfac 2 3 h23 c23 (czCirc_supported 2 3 h23)
  have hT01_eq : ∀ l, T01 l = opStateStep _ c01 l := fun l =>
    dirac_injective ((hM01 l).symm.trans (operationalQuotientModel_trans_apply _ c01 l))
  have hT23_eq : ∀ l, T23 l = opStateStep _ c23 l := fun l =>
    dirac_injective ((hM23 l).symm.trans (operationalQuotientModel_trans_apply _ c23 l))
  let p0 : (quantumCircuitTheory 4 twoQubitGateSet).Prep := fun _ => false
  let lGHZ : OpState (quantumCircuitTheory 4 twoQubitGateSet) := ⟦(p0, gPrep)⟧
  have ⟨hzeq, _⟩ := ghz4_cz_same_and_distinct 4 (le_refl 4)
  have hact_eq : T01 lGHZ = T23 lGHZ := by
    rw [hT01_eq, hT23_eq]
    dsimp only [lGHZ]
    rw [opStateStep_mk, opStateStep_mk]
    refine Quotient.sound fun Cpost M y => ?_
    change M.outcomePMF (PureState.evolve ((gPrep.1 ++ c01.1) ++ Cpost.1).matrix
        (PureState.ofKet fun _ => false)) y =
      M.outcomePMF (PureState.evolve ((gPrep.1 ++ c23.1) ++ Cpost.1).matrix
        (PureState.ofKet fun _ => false)) y
    have hmat : PureState.evolve c01.1.matrix
          (PureState.evolve gPrep.1.matrix (PureState.ofKet fun _ => false)) =
        PureState.evolve c23.1.matrix
          (PureState.evolve gPrep.1.matrix (PureState.ofKet fun _ => false)) := by
      simp only [PureState.evolve_ofKet, PureState.evolve_ofUnit]
      exact PureState.ofUnit_congr hzeq
    simp only [Circuit.matrix_append, PureState.evolve_mul]
    rw [hmat]
  have hfixed : opStateStep _ c01 lGHZ = lGHZ := by
    rw [← hT01_eq]
    apply e.injective
    apply Prod.ext
    · apply Prod.ext
      · funext k
        fin_cases k
        · rw [hact_eq]; exact hloc23 lGHZ 0 (by decide) (by decide)
        · rw [hact_eq]; exact hloc23 lGHZ 1 (by decide) (by decide)
        · exact hloc01 lGHZ 2 (by decide) (by decide)
        · exact hloc01 lGHZ 3 (by decide) (by decide)
      · funext p
        by_cases hp : p = ⟨(0, 1), h01⟩
        · subst hp
          rw [hact_eq]
          exact hpair23 lGHZ ⟨(0, 1), h01⟩ (by simp [Subtype.ext_iff])
        · exact hpair01 lGHZ p hp
    · exact hnl01 lGHZ
  let uncomp : (quantumCircuitTheory 4 twoQubitGateSet).Trans :=
    ⟨[placePair Gate.cnot 2 3 (by decide),
      placePair Gate.cnot 1 2 (by decide),
      placePair Gate.cnot 0 1 (by decide),
      placeSingle Gate.hadamard 0], fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl <;>
        simp [placeSingle, placePair, mem_twoQubitGateSet_hadamard, mem_twoQubitGateSet_cnot]⟩
  dsimp only [lGHZ] at hfixed
  rw [opStateStep_mk] at hfixed
  have hprob_eq := Quotient.exact hfixed uncomp (SubsetMeas.full 4) [false, false, false, false]
  change (SubsetMeas.full 4).outcomePMF
      (PureState.evolve ((gPrep.1 ++ c01.1) ++ uncomp.1).matrix
        (PureState.ofKet fun _ => false)) [false, false, false, false] =
    (SubsetMeas.full 4).outcomePMF
      (PureState.evolve (gPrep.1 ++ uncomp.1).matrix
        (PureState.ofKet fun _ => false)) [false, false, false, false] at hprob_eq
  have hinv2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2⁻¹ : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    push_cast
    rfl
  let cnotTail : Circuit 4 :=
    [placePair Gate.cnot 2 3 (by decide),
     placePair Gate.cnot 1 2 (by decide),
     placePair Gate.cnot 0 1 (by decide)]
  have hcnot_uncomp_zero :
      Circuit.eval cnotTail (ket fun _ => false) = ket (fun _ => false) := by
    simp only [cnotTail, Circuit.eval_cons, Circuit.eval_nil, eval_placePair_cnot_ket]
    congr 1
    funext k; fin_cases k <;> rfl
  have hcnot_uncomp_one :
      Circuit.eval cnotTail (ket (ghz4Bit1 4)) =
      ket (Function.update (fun _ : Fin 4 => false) 0 true) := by
    simp only [cnotTail, Circuit.eval_cons, Circuit.eval_nil, eval_placePair_cnot_ket]
    congr 1
    funext k; fin_cases k <;> rfl
  have hplus_uncomp : uncomp.1.eval ((ghz4PrepCirc 4 (le_refl 4)).eval (ket fun _ => false)) =
      ket (fun _ => false) := by
    rw [eval_ghz4PrepCirc_zero]
    have hsplit : uncomp.1 = cnotTail ++ [placeSingle Gate.hadamard 0] := rfl
    rw [hsplit, Circuit.eval_append, map_smul, map_add, hcnot_uncomp_zero, hcnot_uncomp_one]
    simp only [Circuit.eval_cons, Circuit.eval_nil, map_smul, map_add,
      eval_placeSingle_hadamard_ket, Function.update_self, Function.update_idem,
      Bool.false_eq_true, ite_false, ite_true, one_smul]
    ext y
    have hupd0 : Function.update (fun _ : Fin 4 => false) 0 false = (fun _ : Fin 4 => false) := by
      funext k; fin_cases k <;> rfl
    rw [hupd0]
    simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    linear_combination ((ket fun _ : Fin 4 => false).ofLp y * 2) * hinv2
  have hminus_uncomp : uncomp.1.eval
      ((czCirc 0 1 h01.ne).eval ((ghz4PrepCirc 4 (le_refl 4)).eval (ket fun _ => false))) =
      ket (Function.update (fun _ : Fin 4 => false) 0 true) := by
    rw [eval_ghz4PrepCirc_zero, map_smul, map_add, eval_czCirc_ket, eval_czCirc_ket]
    have hcz_one : (if ghz4Bit1 4 0 && ghz4Bit1 4 1 then (-1 : ℂ) else 1) = -1 := by simp [ghz4Bit1]
    have hcz_zero : (if (fun _ : Fin 4 => false) 0 && (fun _ : Fin 4 => false) 1
        then (-1 : ℂ) else 1) = 1 := by simp
    rw [hcz_one, hcz_zero, one_smul]
    have hsplit : uncomp.1 = cnotTail ++ [placeSingle Gate.hadamard 0] := rfl
    rw [hsplit, Circuit.eval_append]
    simp only [Circuit.eval_cons, Circuit.eval_nil, map_smul, map_add, hcnot_uncomp_zero,
      hcnot_uncomp_one, eval_placeSingle_hadamard_ket, Function.update_self, Function.update_idem,
      Bool.false_eq_true, ite_false, ite_true, one_smul]
    ext y
    have hupd0 : Function.update (fun _ : Fin 4 => false) 0 false = (fun _ : Fin 4 => false) := by
      funext k; fin_cases k <;> rfl
    rw [hupd0]
    simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    linear_combination ((ket (Function.update (fun _ : Fin 4 => false) 0 true)).ofLp y * 2) * hinv2
  have hLHS : PureState.evolve ((gPrep.1 ++ c01.1) ++ uncomp.1).matrix
      (PureState.ofKet fun _ => false) =
      PureState.ofKet (Function.update (fun _ : Fin 4 => false) 0 true) := by
    rw [PureState.evolve_ofKet, PureState.ofKet_eq_ofUnit]
    refine PureState.ofUnit_congr ?_
    change Circuit.eval ((gPrep.1 ++ c01.1) ++ uncomp.1) (ket fun _ => false) = _
    rw [Circuit.eval_append, Circuit.eval_append]
    exact hminus_uncomp
  have hRHS : PureState.evolve (gPrep.1 ++ uncomp.1).matrix
      (PureState.ofKet fun _ => false) =
      PureState.ofKet (fun _ => false) := by
    rw [PureState.evolve_ofKet, PureState.ofKet_eq_ofUnit]
    refine PureState.ofUnit_congr ?_
    change Circuit.eval (gPrep.1 ++ uncomp.1) (ket fun _ => false) = _
    rw [Circuit.eval_append]
    exact hplus_uncomp
  rw [hLHS, hRHS, SubsetMeas.outcomePMF_apply, SubsetMeas.outcomePMF_apply,
    SubsetMeas.outcomeProb_ofKet, SubsetMeas.outcomeProb_ofKet] at hprob_eq
  have hL : List.ofFn ((Function.update (fun _ : Fin 4 => false) 0 true) ∘
      (SubsetMeas.full 4).wires) = [true, false, false, false] := by decide
  have hR : List.ofFn ((fun _ : Fin 4 => false) ∘ (SubsetMeas.full 4).wires) =
      [false, false, false, false] := by decide
  rw [hL, hR] at hprob_eq
  simp at hprob_eq

/-- **Non-vacuity witness for standing hypotheses**: the full 2-qubit quantum circuit theory
admits the unital, bijectively deterministic Beltrametti–Bugajski NCOM on the canonical Borel
space `(PureState 2, borel (PureState 2))`, containing both computational-basis and genuinely
entangled Bell states. -/
theorem beltramettiBugajski_twoQubit_nonvacuity :
    @OntologicalModel.IsNCOM (fullQuantumCircuitTheory 2) (PureState 2) (borel (PureState 2))
      (beltramettiBugajskiModel 2) ∧
    @OntologicalModel.IsUnital (fullQuantumCircuitTheory 2) (PureState 2) (borel (PureState 2))
      (beltramettiBugajskiModel 2) ∧
    (∀ C : Circuit 2,
      @OntologicalModel.IsBijectiveDeterministicKernel (PureState 2) (borel (PureState 2))
        (@OntologicalModel.trans (fullQuantumCircuitTheory 2) (PureState 2)
          (borel (PureState 2)) (beltramettiBugajskiModel 2) C)) ∧
    PureState.evolve (bellPrepCirc 2 (le_refl 2)).matrix (PureState.ofKet fun _ => false) ≠
      PureState.ofKet (fun _ => false) := by
  refine ⟨beltramettiBugajskiModel_isNCOM 2, beltramettiBugajskiModel_isUnital 2,
    beltramettiBugajskiModel_bijectiveDeterministic 2, fun h => ?_⟩
  have hval := congrArg (fun ρ : PureState 2 => PureState.diagProb ρ (bellBit1 2)) h
  rw [PureState.evolve_ofKet, PureState.ofKet_eq_ofUnit, PureState.diagProb_ofUnit,
    PureState.diagProb_ofUnit] at hval
  have hev : (unitaryEquiv (bellPrepCirc 2 (le_refl 2)).matrix) (ket fun _ => false) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (fun _ => false) + ket (bellBit1 2)) :=
    eval_bellPrepCirc_zero 2 (le_refl 2)
  rw [hev] at hval
  have hne : bellBit1 2 ≠ (fun _ : Fin 2 => false) := fun hEq => by
    have := congrFun hEq 0
    simp [bellBit1] at this
  simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    ket_apply, ite_true, hne, ite_false, zero_add, mul_one, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), norm_zero,
    zero_pow two_ne_zero] at hval
  norm_num at hval

end Papers.arxiv_2112_00024
