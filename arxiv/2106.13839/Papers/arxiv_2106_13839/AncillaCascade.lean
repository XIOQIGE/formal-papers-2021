module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Miguel Arrazola, Olivia Di Matteo,
   Nicolás Quesada, Soran Jahangiri, Alain Delgado, Nathan Killoran, "Universal quantum circuits
   for quantum chemistry", arXiv:2106.13839, https://arxiv.org/abs/2106.13839, DOI:
   https://doi.org/10.22331/q-2022-06-20-742. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_13839.Defs
public import Papers.arxiv_2106_13839.TwoLevelDecomp
public import Papers.arxiv_2106_13839.Gates

import CslibFrontier.Computability.Circuit.Quantum.Parallel
import Mathlib.Tactic.FinCases

/-!
# Dual-rail ancillas, 3-Fredkin CC-SWAP, and multi-controlled gate cascades

This module formalizes the ancilla-assisted gate-decomposition machinery of Section 3.3
(`main.tex:341-376`, Figs. 6–7) of Arrazola et al., *Universal quantum circuits for quantum
chemistry* (`arXiv:2106.13839`):

1. **Dual-rail logical-zero ancilla register** (`dualRailZero`, `embedWithAncilla`,
   `ImplementsWithAncilla`): encodes `a` clean logical-zero dual-rail qubits as `|01⟩^{⊗ a}` and
   defines exact ancilla-assisted circuit implementation `C (|ψ⟩ ⊗ |anc⟩) = (U |ψ⟩) ⊗ |anc⟩`.
2. **Explicit 3-Fredkin decomposition of doubly-controlled SWAP** (`ccSwapGate`,
   `ccSwapThreeFredkinCircuit`, `ccSwapThreeFredkinCircuit_implements`): implements
   `CC-SWAP(b₁, b₂)` on 4 qubits using 3 Fredkin gates and 1 clean ancilla qubit initialized in
   `!b₂` (`main.tex:355-363`, Fig. 7).
3. **Recursive dual-rail cascade** (`multiControlledSingleExcitation_decompose_placed`):
   decomposes any placed `m`-controlled single-excitation gate `C^(m) G(U)` into a circuit over
   `controlledSingleExcitationGateSet` using `max m 1` dual-rail ancilla pairs initialized in
   `|01⟩^{⊗ max m 1}` and returned cleanly to `|01⟩^{⊗ max m 1}`.

## Main definitions

* `Papers.arxiv_2106_13839.dualRailZero`: the `2a`-qubit dual-rail logical-zero ancilla state
  `|01⟩^{⊗ a}` (`main.tex:345-350`).
* `Papers.arxiv_2106_13839.embedWithAncilla`: the linear isometry `|ψ⟩ ↦ |ψ⟩ ⊗ |anc⟩`.
* `Papers.arxiv_2106_13839.ImplementsWithAncilla`: exact ancilla-assisted implementation
  `C (|ψ⟩ ⊗ |anc⟩) = (U |ψ⟩) ⊗ |anc⟩`.
* `Papers.arxiv_2106_13839.ccSwapGate`, `Papers.arxiv_2106_13839.ccSwapThreeFredkinCircuit`:
  doubly-controlled SWAP and its 3-Fredkin decomposition (`main.tex:355-363`, Fig. 7).

## Main results

* `Papers.arxiv_2106_13839.hammingWeight_dualRailZero`: `hammingWeight (dualRailZero a) = a`.
* `Papers.arxiv_2106_13839.ccSwapThreeFredkinCircuit_isOver`,
  `Papers.arxiv_2106_13839.ccSwapThreeFredkinCircuit_implements`: exactness of the 3-Fredkin
  CC-SWAP decomposition.
* `Papers.arxiv_2106_13839.multiControlledSingleExcitation_decompose_placed`: recursive
  dual-rail decomposition of arbitrary `C^(m) G(U)` into three-qubit controlled single-excitation
  gates.

## References

* J. M. Arrazola, O. Di Matteo, N. Quesada, S. Jahangiri, A. Delgado, and N. Killoran,
  *Universal quantum circuits for quantum chemistry*, Quantum **6**, 742 (2022),
  `arXiv:2106.13839`, Section 3.3.
-/

public section

namespace Papers.arxiv_2106_13839

open scoped BigOperators
open Cslib.Quantum Finset Matrix

/-! ### Dual-rail ancillas and exact ancilla-assisted circuit implementation -/

/-- The `2a`-qubit **dual-rail logical-zero ancilla string** `|01⟩^{⊗ a}` (`main.tex:345-350`):
even positions are `|0⟩` (`false`) and odd positions are `|1⟩` (`true`). -/
def dualRailZero (a : ℕ) : Fin (2 * a) → Bool :=
  fun j ↦ decide (j.val % 2 = 1)

/-- Coordinate entries of `dualRailZero a`. -/
theorem dualRailZero_apply (a : ℕ) (j : Fin (2 * a)) :
    dualRailZero a j = decide (j.val % 2 = 1) := by
  rfl

/-- The Hamming weight of `dualRailZero a` is `a` (one particle per dual-rail pair). -/
theorem hammingWeight_dualRailZero (a : ℕ) : hammingWeight (dualRailZero a) = a := by
  rw [hammingWeight_eq_card]
  have hbij : #{j : Fin (2 * a) | dualRailZero a j = true} = (univ : Finset (Fin a)).card := by
    refine Finset.card_bij (fun j _ ↦ ⟨j.val / 2, by omega⟩) ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro j₁ hj₁ j₂ hj₂ h
      have h1 : j₁.val % 2 = 1 := by simpa [dualRailZero] using (mem_filter.mp hj₁).2
      have h2 : j₂.val % 2 = 1 := by simpa [dualRailZero] using (mem_filter.mp hj₂).2
      have hdiv : j₁.val / 2 = j₂.val / 2 := congrArg Fin.val h
      exact Fin.ext (by omega)
    · intro r _
      refine ⟨⟨2 * r.val + 1, by omega⟩, ?_, Fin.ext (by simp; omega)⟩
      simp only [mem_filter, mem_univ, true_and, dualRailZero, decide_eq_true_eq]
      omega
  simpa using hbij

/-- Linear isometry `|ψ⟩ ↦ |ψ⟩ ⊗ |anc⟩` embedding an `n`-qubit state into `(n + a)` qubits with
ancilla register initialized to the computational basis string `anc`. -/
noncomputable def embedWithAncilla {n a : ℕ} (anc : Fin a → Bool) :
    Qubits n →ₗᵢ[ℂ] Qubits (n + a) where
  toFun ψ := WithLp.toLp 2 fun z : Fin (n + a) → Bool ↦
    if (fun j : Fin a ↦ z (Fin.natAdd n j)) = anc then
      ψ.ofLp (fun i : Fin n ↦ z (Fin.castAdd a i))
    else 0
  map_add' ψ φ := by
    ext z
    simp only [PiLp.add_apply]
    split_ifs <;> simp
  map_smul' c ψ := by
    ext z
    simp only [PiLp.smul_apply, RingHom.id_apply]
    split_ifs <;> simp
  norm_map' ψ := by
    let eqv : (Fin (n + a) → Bool) ≃ (Fin n → Bool) × (Fin a → Bool) :=
      { toFun := fun z ↦ (fun i ↦ z (Fin.castAdd a i), fun j ↦ z (Fin.natAdd n j))
        invFun := fun p ↦ Fin.append p.1 p.2
        left_inv := fun z ↦ funext fun k ↦
          Fin.addCases (fun i ↦ by simp [Fin.append_left]) (fun j ↦ by simp [Fin.append_right]) k
        right_inv := fun p ↦ by
          ext i
          · simp [Fin.append_left]
          · simp [Fin.append_right] }
    let v : Qubits (n + a) := WithLp.toLp 2 fun z : Fin (n + a) → Bool ↦
      if (fun j : Fin a ↦ z (Fin.natAdd n j)) = anc then
        ψ.ofLp (fun i : Fin n ↦ z (Fin.castAdd a i))
      else 0
    change ‖v‖ = ‖ψ‖
    have hsq : ‖v‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hsum :
          (∑ z : Fin (n + a) → Bool, ‖v.ofLp z‖ ^ 2) =
          ∑ p : (Fin n → Bool) × (Fin a → Bool),
            ‖if p.2 = anc then ψ.ofLp p.1 else 0‖ ^ 2 :=
        Fintype.sum_equiv eqv _ _ (fun _ ↦ rfl)
      rw [hsum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_eq_single anc]
      · simp
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (mem_univ anc) h
    have hnn1 : 0 ≤ ‖v‖ := norm_nonneg _
    have hnn2 : 0 ≤ ‖ψ‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖v‖ - ‖ψ‖)]

/-- Coordinate entries of `embedWithAncilla anc ψ`. -/
theorem embedWithAncilla_apply {n a : ℕ} (anc : Fin a → Bool) (ψ : Qubits n)
    (z : Fin (n + a) → Bool) :
    (embedWithAncilla anc ψ).ofLp z =
      if (fun j : Fin a ↦ z (Fin.natAdd n j)) = anc then
        ψ.ofLp (fun i : Fin n ↦ z (Fin.castAdd a i))
      else 0 := by
  rfl

/-- `embedWithAncilla anc |x⟩ = |x ++ anc⟩`. -/
theorem embedWithAncilla_ket {n a : ℕ} (anc : Fin a → Bool) (x : Fin n → Bool) :
    embedWithAncilla anc (ket x) = ket (Fin.append x anc) := by
  ext z
  rw [embedWithAncilla_apply, ket_apply, ket_apply]
  have hiff : z = Fin.append x anc ↔
      (fun j : Fin a ↦ z (Fin.natAdd n j)) = anc ∧
      (fun i : Fin n ↦ z (Fin.castAdd a i)) = x := by
    constructor
    · rintro rfl
      exact ⟨funext fun j ↦ by simp [Fin.append_right],
        funext fun i ↦ by simp [Fin.append_left]⟩
    · rintro ⟨ha, hs⟩
      funext k
      exact Fin.addCases
        (fun i ↦ by simpa [Fin.append_left] using congrFun hs i)
        (fun j ↦ by simpa [Fin.append_right] using congrFun ha j) k
  rw [if_congr hiff rfl rfl]
  split_ifs <;> simp_all

/-- An `(n + a)`-qubit circuit `C` **implements `U : Gate n` with clean ancilla `anc`** if for
every `n`-qubit state `ψ`, `C (|ψ⟩ ⊗ |anc⟩) = (U |ψ⟩) ⊗ |anc⟩` (returning the ancillas cleanly
to `|anc⟩`). -/
def ImplementsWithAncilla {n a : ℕ} (anc : Fin a → Bool)
    (C : Circuit (n + a)) (U : Gate n) : Prop :=
  ∀ ψ : Qubits n, Circuit.eval C (embedWithAncilla anc ψ) =
    embedWithAncilla anc (unitaryEquiv U ψ)

/-- Apply `ImplementsWithAncilla` to a state `ψ`. -/
theorem ImplementsWithAncilla.apply {n a : ℕ} {anc : Fin a → Bool}
    {C : Circuit (n + a)} {U : Gate n} (h : ImplementsWithAncilla anc C U) (ψ : Qubits n) :
    Circuit.eval C (embedWithAncilla anc ψ) = embedWithAncilla anc (unitaryEquiv U ψ) :=
  h ψ

/-- Entry-level characterization of `ImplementsWithAncilla`. -/
theorem implementsWithAncilla_iff_entries {n a : ℕ} (anc : Fin a → Bool)
    (C : Circuit (n + a)) (U : Gate n) :
    ImplementsWithAncilla anc C U ↔
      ∀ (y : Fin (n + a) → Bool) (x : Fin n → Bool),
        (Circuit.matrix C : Matrix _ _ ℂ) y (Fin.append x anc) =
          if (fun j : Fin a ↦ y (Fin.natAdd n j)) = anc then
            (U : Matrix _ _ ℂ) (fun i : Fin n ↦ y (Fin.castAdd a i)) x
          else 0 := by
  constructor
  · intro h y x
    have hx := congrArg (fun φ : Qubits (n + a) ↦ φ.ofLp y) (h (ket x))
    rw [embedWithAncilla_ket, Circuit.eval_ket_apply, embedWithAncilla_apply] at hx
    rw [hx]
    split_ifs with hanc
    · simp [unitaryEquiv_apply, Matrix.mulVec, dotProduct, ket_apply]
    · rfl
  · intro h ψ
    rw [← sum_smul_ket ψ]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    congr 1
    ext y
    rw [embedWithAncilla_ket, Circuit.eval_ket_apply, embedWithAncilla_apply, h y x]
    split_ifs with hanc
    · simp [unitaryEquiv_apply, Matrix.mulVec, dotProduct, ket_apply]
    · rfl

/-- The empty circuit implements the identity unitary with any ancilla state. -/
theorem ImplementsWithAncilla.nil {n a : ℕ} (anc : Fin a → Bool) :
    ImplementsWithAncilla anc ([] : Circuit (n + a)) (1 : Gate n) := by
  intro ψ
  simp [Circuit.eval]

/-- Concatenation of circuits composes implemented unitaries (`C₁` applied first, then `C₂`). -/
theorem ImplementsWithAncilla.append {n a : ℕ} {anc : Fin a → Bool}
    {C₁ C₂ : Circuit (n + a)} {U₁ U₂ : Gate n}
    (h₁ : ImplementsWithAncilla anc C₁ U₁) (h₂ : ImplementsWithAncilla anc C₂ U₂) :
    ImplementsWithAncilla anc (C₁ ++ C₂) (U₂ * U₁) := by
  intro ψ
  have heval : ∀ φ, Circuit.eval (C₁ ++ C₂) φ = Circuit.eval C₂ (Circuit.eval C₁ φ) := by
    intro φ
    ext z
    simp [Circuit.eval, Circuit.matrix_append, unitaryEquiv_apply, Matrix.mulVec_mulVec]
  rw [heval, h₁ ψ, h₂ (unitaryEquiv U₁ ψ)]
  congr 1
  ext z
  simp [unitaryEquiv_apply, Matrix.mulVec_mulVec]

/-! ### Circuit composition & placed-ancilla infrastructure -/

/-- Concatenating two circuits over `G` yields a circuit over `G`. -/
theorem circuit_isOver_append {N : ℕ} {G : Set (Σ k, Gate k)} {C₁ C₂ : Circuit N}
    (h₁ : C₁.IsOver G) (h₂ : C₂.IsOver G) : (C₁ ++ C₂).IsOver G := by
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · exact h₁ g h
  · exact h₂ g h

/-- Exact entry-level implementation of an `N`-qubit unitary `W` by a circuit `C` whenever the
ancilla wires `ancEmb` are initialized in `anc`. -/
def ImplementsPlaced {N a : ℕ} (ancEmb : Fin a ↪ Fin N) (anc : Fin a → Bool)
    (C : Circuit N) (W : Gate N) : Prop :=
  ∀ y x : Fin N → Bool, x ∘ ancEmb = anc →
    (Circuit.matrix C : Matrix _ _ ℂ) y x = W.1 y x

/-- Characterization of `ImplementsPlaced`. -/
theorem implementsPlaced_iff {N a : ℕ} (ancEmb : Fin a ↪ Fin N) (anc : Fin a → Bool)
    (C : Circuit N) (W : Gate N) :
    ImplementsPlaced ancEmb anc C W ↔
      ∀ y x : Fin N → Bool, x ∘ ancEmb = anc →
        (Circuit.matrix C : Matrix _ _ ℂ) y x = W.1 y x := by
  rfl

/-- A unitary `W : Gate N` preserves the bit values on wires `ancEmb`. -/
def PreservesWires {N a : ℕ} (ancEmb : Fin a ↪ Fin N) (W : Gate N) : Prop :=
  ∀ y x : Fin N → Bool, W.1 y x ≠ 0 → y ∘ ancEmb = x ∘ ancEmb

/-- Any gate placed on wires disjoint from `ancEmb` preserves `ancEmb`. -/
theorem preservesWires_place_of_disjoint {N k a : ℕ}
    (e : Fin k ↪ Fin N) (ancEmb : Fin a ↪ Fin N)
    (hdisj : ∀ i j, e i ≠ ancEmb j) (U : Gate k) :
    PreservesWires ancEmb (place e U) := by
  intro y x hne
  rw [place_apply] at hne
  split_ifs at hne with hoff
  · funext j
    exact hoff (ancEmb j) fun ⟨i, hi⟩ ↦ hdisj i j hi
  · exact absurd rfl hne

/-- Sequential composition of `ImplementsPlaced`. -/
theorem implementsPlaced_append {N a : ℕ} {ancEmb : Fin a ↪ Fin N} {anc : Fin a → Bool}
    {C₁ C₂ : Circuit N} {W₁ W₂ : Gate N}
    (h₁ : ImplementsPlaced ancEmb anc C₁ W₁) (hP₁ : PreservesWires ancEmb W₁)
    (h₂ : ImplementsPlaced ancEmb anc C₂ W₂) :
    ImplementsPlaced ancEmb anc (C₁ ++ C₂) (W₂ * W₁) := by
  intro y x hx
  rw [Circuit.matrix_append, Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply,
    Matrix.mul_apply]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [h₁ z x hx]
  by_cases hz : W₁.1 z x = 0
  · simp [hz]
  · rw [h₂ y z ((hP₁ z x hz).trans hx)]

/-- Lifting `ImplementsPlaced` to a larger register via `Circuit.mapWires`. -/
private theorem implementsPlaced_mapWires {M N a : ℕ}
    (f : Fin M ↪ Fin N) {ancEmb : Fin a ↪ Fin M} {anc : Fin a → Bool}
    {C : Circuit M} {W : Gate M}
    (hC : ImplementsPlaced ancEmb anc C W) :
    ImplementsPlaced (ancEmb.trans f) anc (Circuit.mapWires f C) (place f W) := by
  intro y x hx
  rw [Circuit.matrix_mapWires, place_apply]
  have hiff : AgreeOff f y x ↔ ∀ j : Fin N, (¬∃ i : Fin M, f i = j) → y j = x j := by
    constructor
    · intro h j hj; exact h j (forall_not_of_not_exists hj)
    · intro h j hj; exact h j fun ⟨i, hi⟩ ↦ hj i hi
  rw [if_congr hiff rfl rfl]
  split_ifs with hoff
  · exact hC (y ∘ f) (x ∘ f) hx
  · rfl

/-- Strengthening the ancilla precondition by restricting to a subset of ancilla wires. -/
theorem implementsPlaced_of_sub {N a b : ℕ}
    {ancEmb : Fin a ↪ Fin N} {anc : Fin a → Bool}
    (j : Fin b ↪ Fin a) {C : Circuit N} {W : Gate N}
    (hC : ImplementsPlaced (j.trans ancEmb) (anc ∘ j) C W) :
    ImplementsPlaced ancEmb anc C W := by
  intro y x hx
  exact hC y x (by rw [← hx]; rfl)

/-- Disjoint union of two wire embeddings `a : Fin m ↪ Fin N` and `b : Fin k ↪ Fin N`. -/
def combineEmb {N m k : ℕ} (a : Fin m ↪ Fin N) (b : Fin k ↪ Fin N)
    (hdisj : ∀ i j, a i ≠ b j) : Fin (m + k) ↪ Fin N :=
  ⟨Fin.addCases (fun i ↦ a i) (fun j ↦ b j), by
    intro x y
    refine Fin.addCases (fun ix ↦ ?_) (fun jx ↦ ?_) x <;>
      refine Fin.addCases (fun iy ↦ ?_) (fun jy ↦ ?_) y <;> intro hxy
    · simp only [Fin.addCases_left] at hxy
      rw [a.injective hxy]
    · simp only [Fin.addCases_left, Fin.addCases_right] at hxy
      exact absurd hxy (hdisj ix jy)
    · simp only [Fin.addCases_left, Fin.addCases_right] at hxy
      exact absurd hxy.symm (hdisj iy jx)
    · simp only [Fin.addCases_right] at hxy
      rw [b.injective hxy]⟩

/-- Evaluation of `combineEmb` on the left summand. -/
theorem combineEmb_castAdd {N m k : ℕ} (a : Fin m ↪ Fin N) (b : Fin k ↪ Fin N)
    (hdisj : ∀ i j, a i ≠ b j) (i : Fin m) :
    combineEmb a b hdisj (Fin.castAdd k i) = a i := by
  change Fin.addCases (fun i ↦ a i) (fun j ↦ b j) (Fin.castAdd k i) = a i
  exact Fin.addCases_left i

/-- Evaluation of `combineEmb` on the right summand. -/
theorem combineEmb_natAdd {N m k : ℕ} (a : Fin m ↪ Fin N) (b : Fin k ↪ Fin N)
    (hdisj : ∀ i j, a i ≠ b j) (j : Fin k) :
    combineEmb a b hdisj (Fin.natAdd m j) = b j := by
  change Fin.addCases (fun i ↦ a i) (fun j ↦ b j) (Fin.natAdd m j) = b j
  exact Fin.addCases_right j

/-- Entries of a placed `multiControlledSingleExcitationGate`. -/
theorem place_multiControlledSingleExcitation_apply {N m : ℕ}
    (ctrl : Fin m ↪ Fin N) (tgt : Fin 2 ↪ Fin N) (hdisj : ∀ i j, ctrl i ≠ tgt j)
    (ctrlVals : Fin m → Bool) (U : unitaryGroup Bool ℂ) (y x : Fin N → Bool) :
    (place (combineEmb ctrl tgt hdisj)
        (multiControlledSingleExcitationGate m ctrlVals U) : Matrix _ _ ℂ) y x =
      if ∀ w : Fin N, (∀ j : Fin 2, tgt j ≠ w) → y w = x w then
        if x ∘ ctrl = ctrlVals then
          (singleExcitationGate U : Matrix _ _ ℂ) (y ∘ tgt) (x ∘ tgt)
        else if y ∘ tgt = x ∘ tgt then 1 else 0
      else 0 := by
  rw [place_apply, multiControlledSingleExcitationGate_eq, multiControlledGate_apply]
  have hcomp_c (z : Fin N → Bool) :
      (fun i : Fin m ↦ (z ∘ combineEmb ctrl tgt hdisj) (Fin.castAdd 2 i)) = z ∘ ctrl :=
    funext fun i ↦ by simp [combineEmb_castAdd]
  have hcomp_t (z : Fin N → Bool) :
      (fun j : Fin 2 ↦ (z ∘ combineEmb ctrl tgt hdisj) (Fin.natAdd m j)) = z ∘ tgt :=
    funext fun j ↦ by simp [combineEmb_natAdd]
  rw [hcomp_c y, hcomp_c x, hcomp_t y, hcomp_t x]
  have hiff : ((∀ w : Fin N, (¬∃ i : Fin (m + 2), combineEmb ctrl tgt hdisj i = w) → y w = x w) ∧
      y ∘ ctrl = x ∘ ctrl) ↔
      (∀ w : Fin N, (∀ j : Fin 2, tgt j ≠ w) → y w = x w) := by
    constructor
    · rintro ⟨hoff, hc⟩ w hw
      by_cases hmem : ∃ i : Fin m, ctrl i = w
      · obtain ⟨i, rfl⟩ := hmem
        exact congrFun hc i
      · apply hoff w
        rintro ⟨k, hk⟩
        revert hk
        refine Fin.addCases (fun i hk ↦ ?_) (fun j hk ↦ ?_) k
        · exact hmem ⟨i, by simpa [combineEmb_castAdd] using hk⟩
        · exact hw j (by simpa [combineEmb_natAdd] using hk)
    · intro h
      refine ⟨fun w hno ↦ h w fun j hj ↦ hno ⟨Fin.natAdd m j, by simpa [combineEmb_natAdd]⟩,
        funext fun i ↦ h (ctrl i) fun j hj ↦ hdisj i j hj.symm⟩
  by_cases hall : ∀ w : Fin N, (∀ j : Fin 2, tgt j ≠ w) → y w = x w
  · have h1 := hiff.mpr hall
    rw [ite_eq_left h1.1, ite_eq_left h1.2, ite_eq_left hall]
  · rw [ite_eq_right hall]
    by_cases hoff : ∀ w : Fin N, (¬∃ i : Fin (m + 2), combineEmb ctrl tgt hdisj i = w) → y w = x w
    · rw [ite_eq_left hoff]
      have hne : y ∘ ctrl ≠ x ∘ ctrl := fun hc ↦ hall (hiff.mp ⟨hoff, hc⟩)
      rw [ite_eq_right hne]
    · rw [ite_eq_right hoff]

/-! ### 3-Fredkin decomposition of doubly-controlled SWAP (`main.tex:355-363`, Fig. 7) -/

private def emb3 {N : ℕ} (w₀ w₁ w₂ : Fin N) (h01 : w₀ ≠ w₁) (h02 : w₀ ≠ w₂) (h12 : w₁ ≠ w₂) :
    Fin 3 ↪ Fin N :=
  ⟨![w₀, w₁, w₂], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [h01, h02, h12, h01.symm, h02.symm, h12.symm] at hij ⊢⟩

private theorem emb3_apply {N : ℕ} (w₀ w₁ w₂ : Fin N) (h01 h02 h12) (i : Fin 3) :
    emb3 w₀ w₁ w₂ h01 h02 h12 i = ![w₀, w₁, w₂] i := rfl

private def emb4 {N : ℕ} (w₀ w₁ w₂ w₃ : Fin N)
    (h01 : w₀ ≠ w₁) (h02 : w₀ ≠ w₂) (h03 : w₀ ≠ w₃)
    (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h23 : w₂ ≠ w₃) : Fin 4 ↪ Fin N :=
  ⟨![w₀, w₁, w₂, w₃], by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [h01, h02, h03, h12, h13, h23,
        h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm] at hij ⊢⟩

private theorem emb4_apply {N : ℕ} (w₀ w₁ w₂ w₃ : Fin N) (h01 h02 h03 h12 h13 h23) (i : Fin 4) :
    emb4 w₀ w₁ w₂ w₃ h01 h02 h03 h12 h13 h23 i = ![w₀, w₁, w₂, w₃] i := rfl

private def emb5 {N : ℕ} (w₀ w₁ w₂ w₃ w₄ : Fin N)
    (h01 : w₀ ≠ w₁) (h02 : w₀ ≠ w₂) (h03 : w₀ ≠ w₃) (h04 : w₀ ≠ w₄)
    (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h14 : w₁ ≠ w₄)
    (h23 : w₂ ≠ w₃) (h24 : w₂ ≠ w₄) (h34 : w₃ ≠ w₄) : Fin 5 ↪ Fin N :=
  ⟨![w₀, w₁, w₂, w₃, w₄], by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
        h01.symm, h02.symm, h03.symm, h04.symm, h12.symm, h13.symm, h14.symm,
        h23.symm, h24.symm, h34.symm] at hij ⊢⟩

private def fredkinPerm (b : Bool) (x : Fin 3 → Bool) : Fin 3 → Bool :=
  if x 0 = b then ![x 0, x 2, x 1] else x

private theorem fredkinGate_apply_perm (b : Bool) (y x : Fin 3 → Bool) :
    (fredkinGate b : Matrix _ _ ℂ) y x = if y = fredkinPerm b x then 1 else 0 := by
  rw [fredkinGate_eq, controlledSingleExcitationGate_eq, multiControlledGate_apply]
  have h1 : (fun i : Fin 1 ↦ y (Fin.castAdd 2 i)) = (fun i : Fin 1 ↦ x (Fin.castAdd 2 i)) ↔
      y 0 = x 0 := by
    simp [funext_iff]
  have h2 : (fun i : Fin 1 ↦ x (Fin.castAdd 2 i)) = (fun _ : Fin 1 ↦ b) ↔ x 0 = b := by
    simp [funext_iff]
  have h3 : (fun j : Fin 2 ↦ y (Fin.natAdd 1 j)) = (fun j : Fin 2 ↦ x (Fin.natAdd 1 j)) ↔
      y 1 = x 1 ∧ y 2 = x 2 := by
    simp [funext_iff, Fin.forall_fin_two]
  have hswap : (singleExcitationGate swapMat2 : Matrix _ _ ℂ)
      (fun j : Fin 2 ↦ y (Fin.natAdd 1 j)) (fun j : Fin 2 ↦ x (Fin.natAdd 1 j)) =
      if y 1 = x 2 ∧ y 2 = x 1 then 1 else 0 := by
    rw [singleExcitationGate_apply, twoLevelUnitary_apply]
    have h01_y : (fun j : Fin 2 ↦ y (Fin.natAdd 1 j)) = ket01 ↔ y 1 = false ∧ y 2 = true := by
      simp [funext_iff, Fin.forall_fin_two, ket01_apply]
    have h10_y : (fun j : Fin 2 ↦ y (Fin.natAdd 1 j)) = ket10 ↔ y 1 = true ∧ y 2 = false := by
      simp [funext_iff, Fin.forall_fin_two, ket10_apply]
    have h01_x : (fun j : Fin 2 ↦ x (Fin.natAdd 1 j)) = ket01 ↔ x 1 = false ∧ x 2 = true := by
      simp [funext_iff, Fin.forall_fin_two, ket01_apply]
    have h10_x : (fun j : Fin 2 ↦ x (Fin.natAdd 1 j)) = ket10 ↔ x 1 = true ∧ x 2 = false := by
      simp [funext_iff, Fin.forall_fin_two, ket10_apply]
    rw [if_congr h01_y (if_congr h01_x rfl (if_congr h10_x rfl rfl))
      (if_congr h10_y (if_congr h01_x rfl (if_congr h10_x rfl rfl)) (if_congr h3 rfl rfl))]
    cases y 1 <;> cases y 2 <;> cases x 1 <;> cases x 2 <;> simp [swapMat2_apply]
  rw [if_congr h1 (if_congr h2 hswap (if_congr h3 rfl rfl)) rfl]
  have hperm : y = fredkinPerm b x ↔
      y 0 = x 0 ∧ (if x 0 = b then y 1 = x 2 ∧ y 2 = x 1 else y 1 = x 1 ∧ y 2 = x 2) := by
    simp only [fredkinPerm]
    split_ifs with hxb
    · simp [funext_iff, Fin.forall_fin_succ]
    · simp [funext_iff, Fin.forall_fin_succ]
  rw [if_congr hperm rfl rfl]
  by_cases h0 : y 0 = x 0
  · by_cases hxb : x 0 = b <;> simp [h0, hxb]
  · simp [h0]

/-- The **4-qubit doubly-controlled SWAP gate** `CC-SWAP(b₁, b₂)` (`main.tex:355-363`, Fig. 7):
swaps targets `(2, 3)` iff controls `(0, 1)` equal `(b₁, b₂)`. -/
noncomputable def ccSwapGate (b₁ b₂ : Bool) : Gate 4 :=
  multiControlledSwapGate 2 ![b₁, b₂]

private def ccSwapPerm (b₁ b₂ : Bool) (x : Fin 4 → Bool) : Fin 4 → Bool :=
  if x 0 = b₁ ∧ x 1 = b₂ then ![x 0, x 1, x 3, x 2] else x

private theorem ccSwapGate_apply_perm (b₁ b₂ : Bool) (y x : Fin 4 → Bool) :
    (ccSwapGate b₁ b₂ : Matrix _ _ ℂ) y x = if y = ccSwapPerm b₁ b₂ x then 1 else 0 := by
  rw [ccSwapGate, multiControlledSwapGate_eq, multiControlledSingleExcitationGate_eq,
    multiControlledGate_apply]
  have h1 : (fun i : Fin 2 ↦ y (Fin.castAdd 2 i)) = (fun i : Fin 2 ↦ x (Fin.castAdd 2 i)) ↔
      y 0 = x 0 ∧ y 1 = x 1 := by
    simp [funext_iff, Fin.forall_fin_two]
  have h2 : (fun i : Fin 2 ↦ x (Fin.castAdd 2 i)) = ![b₁, b₂] ↔ x 0 = b₁ ∧ x 1 = b₂ := by
    simp [funext_iff, Fin.forall_fin_two]
  have h3 : (fun j : Fin 2 ↦ y (Fin.natAdd 2 j)) = (fun j : Fin 2 ↦ x (Fin.natAdd 2 j)) ↔
      y 2 = x 2 ∧ y 3 = x 3 := by
    simp [funext_iff, Fin.forall_fin_two]
  have hswap : (singleExcitationGate swapMat2 : Matrix _ _ ℂ)
      (fun j : Fin 2 ↦ y (Fin.natAdd 2 j)) (fun j : Fin 2 ↦ x (Fin.natAdd 2 j)) =
      if y 2 = x 3 ∧ y 3 = x 2 then 1 else 0 := by
    rw [singleExcitationGate_apply, twoLevelUnitary_apply]
    have h01_y : (fun j : Fin 2 ↦ y (Fin.natAdd 2 j)) = ket01 ↔ y 2 = false ∧ y 3 = true := by
      simp [funext_iff, Fin.forall_fin_two, ket01_apply]
    have h10_y : (fun j : Fin 2 ↦ y (Fin.natAdd 2 j)) = ket10 ↔ y 2 = true ∧ y 3 = false := by
      simp [funext_iff, Fin.forall_fin_two, ket10_apply]
    have h01_x : (fun j : Fin 2 ↦ x (Fin.natAdd 2 j)) = ket01 ↔ x 2 = false ∧ x 3 = true := by
      simp [funext_iff, Fin.forall_fin_two, ket01_apply]
    have h10_x : (fun j : Fin 2 ↦ x (Fin.natAdd 2 j)) = ket10 ↔ x 2 = true ∧ x 3 = false := by
      simp [funext_iff, Fin.forall_fin_two, ket10_apply]
    rw [if_congr h01_y (if_congr h01_x rfl (if_congr h10_x rfl rfl))
      (if_congr h10_y (if_congr h01_x rfl (if_congr h10_x rfl rfl)) (if_congr h3 rfl rfl))]
    cases y 2 <;> cases y 3 <;> cases x 2 <;> cases x 3 <;> simp [swapMat2_apply]
  rw [if_congr h1 (if_congr h2 hswap (if_congr h3 rfl rfl)) rfl]
  have hperm : y = ccSwapPerm b₁ b₂ x ↔
      (y 0 = x 0 ∧ y 1 = x 1) ∧
      (if x 0 = b₁ ∧ x 1 = b₂ then y 2 = x 3 ∧ y 3 = x 2 else y 2 = x 2 ∧ y 3 = x 3) := by
    simp only [ccSwapPerm]
    split_ifs with hxb
    · simp [funext_iff, Fin.forall_fin_succ, and_assoc]
    · simp [funext_iff, Fin.forall_fin_succ, and_assoc]
  rw [if_congr hperm rfl rfl]
  by_cases h01 : y 0 = x 0 ∧ y 1 = x 1
  · by_cases hxb : x 0 = b₁ ∧ x 1 = b₂ <;> simp [h01, hxb]
  · simp [h01]

/-- **Explicit 3-Fredkin circuit for `CC-SWAP(b₁, b₂)`** (Section 3.3, `main.tex:355-363`, Fig. 7):
on 5 wires `(c₁ = 0, c₂ = 1, t₀ = 2, t₁ = 3, anc = 4)` with `anc` initialized in `!b₂`, applies
`F(b₁; 0, 1, 4)`, then `F(b₂; 4, 2, 3)`, then `F(b₁; 0, 1, 4)`. -/
noncomputable def ccSwapThreeFredkinCircuit (b₁ b₂ : Bool) : Circuit 5 :=
  [ ⟨3, fredkinGate b₁, emb3 0 1 4 (by decide) (by decide) (by decide)⟩,
    ⟨3, fredkinGate b₂, emb3 4 2 3 (by decide) (by decide) (by decide)⟩,
    ⟨3, fredkinGate b₁, emb3 0 1 4 (by decide) (by decide) (by decide)⟩ ]

/-- Every gate in `ccSwapThreeFredkinCircuit b₁ b₂` belongs to
`controlledSingleExcitationGateSet`. -/
theorem ccSwapThreeFredkinCircuit_isOver (b₁ b₂ : Bool) :
    (ccSwapThreeFredkinCircuit b₁ b₂).IsOver controlledSingleExcitationGateSet := by
  intro g hg
  simp only [ccSwapThreeFredkinCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact fredkinGate_mem_controlledSingleExcitationGateSet b₁
  · exact fredkinGate_mem_controlledSingleExcitationGateSet b₂
  · exact fredkinGate_mem_controlledSingleExcitationGateSet b₁

private theorem place_fredkin_entry {N : ℕ} (b : Bool) (c t₀ t₁ : Fin N)
    (h01 : c ≠ t₀) (h02 : c ≠ t₁) (h12 : t₀ ≠ t₁) (y x : Fin N → Bool) :
    (place (emb3 c t₀ t₁ h01 h02 h12) (fredkinGate b) : Matrix _ _ ℂ) y x =
      if y = (if x c = b then
        Function.update (Function.update x t₀ (x t₁)) t₁ (x t₀) else x)
      then 1 else 0 := by
  rw [place_apply, fredkinGate_apply_perm]
  let σx : Fin N → Bool :=
    if x c = b then Function.update (Function.update x t₀ (x t₁)) t₁ (x t₀) else x
  have hiff : ((∀ j : Fin N, (¬∃ i : Fin 3, emb3 c t₀ t₁ h01 h02 h12 i = j) → y j = x j) ∧
      y ∘ emb3 c t₀ t₁ h01 h02 h12 = fredkinPerm b (x ∘ emb3 c t₀ t₁ h01 h02 h12)) ↔
      y = σx := by
    constructor
    · rintro ⟨hoff, hon⟩
      funext j
      by_cases hjc : j = c
      · subst hjc
        have h0 := congrFun hon 0
        by_cases hcb : x j = b <;>
          simpa [Function.comp_apply, fredkinPerm, emb3_apply, σx, hcb, h01, h02] using h0
      · by_cases hjt0 : j = t₀
        · subst hjt0
          have h1 := congrFun hon 1
          by_cases hcb : x c = b <;>
            simpa [Function.comp_apply, fredkinPerm, emb3_apply, σx, hcb, h12] using h1
        · by_cases hjt1 : j = t₁
          · subst hjt1
            have h2 := congrFun hon 2
            by_cases hcb : x c = b <;>
              simpa [Function.comp_apply, fredkinPerm, emb3_apply, σx, hcb] using h2
          · have hno : ¬∃ i : Fin 3, emb3 c t₀ t₁ h01 h02 h12 i = j := by
              rintro ⟨i, hi⟩
              fin_cases i
              · exact hjc (by simpa [emb3_apply] using hi.symm)
              · exact hjt0 (by simpa [emb3_apply] using hi.symm)
              · exact hjt1 (by simpa [emb3_apply] using hi.symm)
            rw [hoff j hno]
            by_cases hcb : x c = b <;> simp [σx, hcb, hjt0, hjt1]
    · rintro rfl
      refine ⟨fun j hno ↦ ?_, funext fun i ↦ ?_⟩
      · have hjt0 : j ≠ t₀ := fun h ↦ hno ⟨1, by rw [emb3_apply, h]; rfl⟩
        have hjt1 : j ≠ t₁ := fun h ↦ hno ⟨2, by rw [emb3_apply, h]; rfl⟩
        by_cases hcb : x c = b <;> simp [σx, hcb, hjt0, hjt1]
      · fin_cases i <;> by_cases hcb : x c = b <;>
          simp [Function.comp_apply, fredkinPerm, emb3_apply, σx, hcb, h01, h02, h12]
  by_cases hoff : ∀ j : Fin N, (¬∃ i : Fin 3, emb3 c t₀ t₁ h01 h02 h12 i = j) → y j = x j
  · rw [ite_eq_left hoff]
    have hiff' : y ∘ emb3 c t₀ t₁ h01 h02 h12 = fredkinPerm b (x ∘ emb3 c t₀ t₁ h01 h02 h12) ↔
        y = σx := ⟨fun hon ↦ hiff.mp ⟨hoff, hon⟩, fun hy ↦ (hiff.mpr hy).2⟩
    rw [if_congr hiff' rfl rfl]
  · rw [ite_eq_right hoff]
    have hne : y ≠ σx := fun h ↦ hoff (hiff.mpr h).1
    exact (ite_eq_right hne).symm

/-- **Exactness of the 3-Fredkin CC-SWAP decomposition** (`main.tex:355-363`, Fig. 7):
`ccSwapThreeFredkinCircuit b₁ b₂` implements `ccSwapGate b₁ b₂` on qubits `0..3` with ancilla
qubit `4` initialized in `!b₂` and returned cleanly to `!b₂`. -/
theorem ccSwapThreeFredkinCircuit_implements (b₁ b₂ : Bool) :
    ImplementsWithAncilla (fun _ : Fin 1 ↦ !b₂)
      (ccSwapThreeFredkinCircuit b₁ b₂) (ccSwapGate b₁ b₂) := by
  rw [implementsWithAncilla_iff_entries]
  intro y x
  let x₅ : Fin 5 → Bool := Fin.append x (fun _ : Fin 1 ↦ !b₂)
  let f1 (z : Fin 5 → Bool) : Fin 5 → Bool :=
    if z 0 = b₁ then Function.update (Function.update z 1 (z 4)) 4 (z 1) else z
  let f2 (z : Fin 5 → Bool) : Fin 5 → Bool :=
    if z 4 = b₂ then Function.update (Function.update z 2 (z 3)) 3 (z 2) else z
  let G1 : Gate 5 := place (emb3 (0 : Fin 5) 1 4 (by decide) (by decide) (by decide))
    (fredkinGate b₁)
  let G2 : Gate 5 := place (emb3 (4 : Fin 5) 2 3 (by decide) (by decide) (by decide))
    (fredkinGate b₂)
  have hmat : Circuit.matrix (ccSwapThreeFredkinCircuit b₁ b₂) = G1 * (G2 * G1) := by
    simp only [ccSwapThreeFredkinCircuit, Circuit.matrix_cons, Circuit.matrix_nil, one_mul,
      PlacedGate.matrix, G1, G2]
    rw [mul_assoc]
  have hG1 (a b : Fin 5 → Bool) : G1.1 a b = if a = f1 b then 1 else 0 :=
    place_fredkin_entry b₁ 0 1 4 _ _ _ a b
  have hG2 (a b : Fin 5 → Bool) : G2.1 a b = if a = f2 b then 1 else 0 :=
    place_fredkin_entry b₂ 4 2 3 _ _ _ a b
  have hprod : (G1 * (G2 * G1)).1 y x₅ = if y = f1 (f2 (f1 x₅)) then 1 else 0 := by
    rw [Submonoid.coe_mul, Matrix.mul_apply]
    have hmid (w : Fin 5 → Bool) : (G2 * G1).1 w x₅ = if w = f2 (f1 x₅) then 1 else 0 := by
      rw [Submonoid.coe_mul, Matrix.mul_apply]
      rw [Finset.sum_eq_single (f1 x₅)]
      · rw [hG1 (f1 x₅) x₅, ite_eq_left rfl, mul_one, hG2]
      · intro z _ hz; rw [hG1 z x₅, ite_eq_right hz, mul_zero]
      · intro h; exact absurd (mem_univ _) h
    simp_rw [hmid]
    rw [Finset.sum_eq_single (f2 (f1 x₅))]
    · rw [ite_eq_left rfl, mul_one, hG1]
    · intro w _ hw; rw [ite_eq_right hw, mul_zero]
    · intro h; exact absurd (mem_univ _) h
  change (Circuit.matrix (ccSwapThreeFredkinCircuit b₁ b₂)).1 y x₅ = _
  rw [hmat, hprod, ccSwapGate_apply_perm]
  have hx₅4 : x₅ 4 = !b₂ := by
    have h4 : (4 : Fin 5) = Fin.natAdd 4 (0 : Fin 1) := rfl
    simpa [x₅, h4] using Fin.append_right x (fun _ : Fin 1 ↦ !b₂) 0
  have hx₅_sys (i : Fin 4) : x₅ (Fin.castAdd 1 i) = x i := by
    simp [x₅, Fin.append_left]
  have hfinal : f1 (f2 (f1 x₅)) = Fin.append (ccSwapPerm b₁ b₂ x) (fun _ : Fin 1 ↦ !b₂) := by
    have hx₅_eq : x₅ = ![x 0, x 1, x 2, x 3, !b₂] := by
      funext k
      fin_cases k
      · exact hx₅_sys 0
      · exact hx₅_sys 1
      · exact hx₅_sys 2
      · exact hx₅_sys 3
      · exact hx₅4
    have hx_eq : x = ![x 0, x 1, x 2, x 3] := by
      funext k
      fin_cases k <;> rfl
    have hbool : ∀ (c1 c2 a0 a1 a2 a3 : Bool),
        (let f1' (z : Fin 5 → Bool) :=
          if z 0 = c1 then Function.update (Function.update z 1 (z 4)) 4 (z 1) else z
         let f2' (z : Fin 5 → Bool) :=
          if z 4 = c2 then Function.update (Function.update z 2 (z 3)) 3 (z 2) else z
         f1' (f2' (f1' ![a0, a1, a2, a3, !c2])) =
           Fin.append (ccSwapPerm c1 c2 ![a0, a1, a2, a3]) (fun _ : Fin 1 ↦ !c2)) := by
      decide
    rw [hx₅_eq]
    conv_rhs => rw [hx_eq]
    exact hbool b₁ b₂ (x 0) (x 1) (x 2) (x 3)
  rw [hfinal]
  have hiff : y = Fin.append (ccSwapPerm b₁ b₂ x) (fun _ : Fin 1 ↦ !b₂) ↔
      (fun j : Fin 1 ↦ y (Fin.natAdd 4 j)) = (fun _ : Fin 1 ↦ !b₂) ∧
      (fun i : Fin 4 ↦ y (Fin.castAdd 1 i)) = ccSwapPerm b₁ b₂ x := by
    constructor
    · rintro rfl
      exact ⟨funext fun j ↦ by simp [Fin.append_right],
        funext fun i ↦ by simp [Fin.append_left]⟩
    · rintro ⟨ha, hs⟩
      funext k
      exact Fin.addCases
        (fun i ↦ by simpa [Fin.append_left] using congrFun hs i)
        (fun j ↦ by simpa [Fin.append_right] using congrFun ha j) k
  rw [if_congr hiff rfl rfl]
  split_ifs <;> simp_all

/-- Functoriality of `place` under composition of wire embeddings. -/
theorem place_trans {k m N : ℕ} (e₁ : Fin k ↪ Fin m) (e₂ : Fin m ↪ Fin N)
    (U : Gate k) : place e₂ (place e₁ U) = place (e₁.trans e₂) U := by
  apply Subtype.ext
  ext y x
  rw [place_apply, place_apply, place_apply]
  have hiff : ((∀ j : Fin N, (¬∃ i : Fin m, e₂ i = j) → y j = x j) ∧
      ∀ j : Fin m, (¬∃ i : Fin k, e₁ i = j) → (y ∘ e₂) j = (x ∘ e₂) j) ↔
      ∀ j : Fin N, (¬∃ i : Fin k, (e₁.trans e₂) i = j) → y j = x j := by
    constructor
    · rintro ⟨h2, h1⟩ j hj
      by_cases hm : ∃ i : Fin m, e₂ i = j
      · obtain ⟨i, rfl⟩ := hm
        exact h1 i fun ⟨a, ha⟩ ↦ hj ⟨a, by simp [ha]⟩
      · exact h2 j hm
    · intro h
      refine ⟨fun j hj ↦ h j fun ⟨a, ha⟩ ↦ hj ⟨e₁ a, ha⟩,
        fun j hj ↦ h (e₂ j) fun ⟨a, ha⟩ ↦ hj ⟨a, e₂.injective ha⟩⟩
  by_cases h : ∀ j : Fin N, (¬∃ i : Fin k, (e₁.trans e₂) i = j) → y j = x j
  · have h' := hiff.mpr h
    rw [ite_eq_left h'.1, ite_eq_left h'.2, ite_eq_left h]
    rfl
  · rw [ite_eq_right h]
    by_cases h2 : ∀ j : Fin N, (¬∃ i : Fin m, e₂ i = j) → y j = x j
    · rw [ite_eq_left h2]
      have h1 : ¬∀ j : Fin m, (¬∃ i : Fin k, e₁ i = j) → (y ∘ e₂) j = (x ∘ e₂) j :=
        fun h1 ↦ h (hiff.mp ⟨h2, h1⟩)
      rw [ite_eq_right h1]
    · rw [ite_eq_right h2]

private theorem ccSwapThreeFredkinCircuit_implementsPlaced (b₁ b₂ : Bool) :
    ImplementsPlaced (Fin.natAddEmb 4 : Fin 1 ↪ Fin 5) (fun _ : Fin 1 ↦ !b₂)
      (ccSwapThreeFredkinCircuit b₁ b₂)
      (place (Fin.castAddEmb 1 : Fin 4 ↪ Fin 5) (ccSwapGate b₁ b₂)) := by
  intro y x hx
  have hx_nat (j : Fin 1) : x (Fin.natAdd 4 j) = !b₂ := congrFun hx j
  have hx_eq : x = Fin.append (fun i : Fin 4 ↦ x (Fin.castAdd 1 i)) (fun _ : Fin 1 ↦ !b₂) := by
    funext k
    exact Fin.addCases
      (fun i ↦ by simp [Fin.append_left])
      (fun j ↦ by rw [Fin.append_right]; exact hx_nat j) k
  conv_lhs => rw [hx_eq]
  rw [(implementsWithAncilla_iff_entries _ _ _).mp (ccSwapThreeFredkinCircuit_implements b₁ b₂)]
  rw [place_apply]
  have hiff : (∀ j : Fin 5, (¬∃ i : Fin 4, Fin.castAddEmb 1 i = j) → y j = x j) ↔
      (fun j : Fin 1 ↦ y (Fin.natAdd 4 j)) = (fun _ : Fin 1 ↦ !b₂) := by
    constructor
    · intro h
      funext j
      have hno : ¬∃ i : Fin 4, Fin.castAddEmb 1 i = Fin.natAdd 4 j := by
        rintro ⟨i, hi⟩
        have := congrArg Fin.val hi
        simp [Fin.castAddEmb] at this
        omega
      exact (h (Fin.natAdd 4 j) hno).trans (hx_nat j)
    · intro h j hno
      revert hno
      refine Fin.addCases (m := 4) (n := 1)
        (fun i hno ↦ absurd ⟨i, rfl⟩ hno)
        (fun r _ ↦ (congrFun h r).trans (hx_nat r).symm) j
  rw [if_congr hiff rfl rfl]
  split_ifs <;> rfl

private theorem circuit_isOver_mapWires_priv {m N : ℕ} {G : Set (Σ k, Gate k)} (e : Fin m ↪ Fin N)
    {C : Circuit m} (hC : C.IsOver G) : (Circuit.mapWires e C).IsOver G := by
  intro g hg
  obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
  exact hC g₀ hg₀

/-! ### Recursive dual-rail cascade for `C^(m) G(U)` (`main.tex:341-376`, Figs. 6–7) -/

private theorem multiControlledSingleExcitation_cascade_aux {N : ℕ} :
    ∀ (r : ℕ)
      (ctrl : Fin (r + 1) ↪ Fin N) (tgt : Fin 2 ↪ Fin N)
      (scratch : Fin 2 ↪ Fin N) (work : Fin (2 * r) ↪ Fin N)
      (hct : ∀ i j, ctrl i ≠ tgt j)
      (_ : ∀ i j, ctrl i ≠ scratch j)
      (_ : ∀ i j, ctrl i ≠ work j)
      (_ : ∀ i j, tgt i ≠ scratch j)
      (_ : ∀ i j, tgt i ≠ work j)
      (hsw : ∀ i j, scratch i ≠ work j)
      (ctrlVals : Fin (r + 1) → Bool) (U : unitaryGroup Bool ℂ),
      ∃ C : Circuit N,
        C.IsOver controlledSingleExcitationGateSet ∧
        ImplementsPlaced (combineEmb scratch work hsw)
          (Fin.append ket01 (dualRailZero r)) C
          (place (combineEmb ctrl tgt hct)
            (multiControlledSingleExcitationGate (r + 1) ctrlVals U)) := by
  intro r
  induction r with
  | zero =>
    intro ctrl tgt scratch work hct _ _ _ _ hsw ctrlVals U
    let e3 : Fin (1 + 2) ↪ Fin N := combineEmb ctrl tgt hct
    let g : PlacedGate N := ⟨3, controlledSingleExcitationGate (ctrlVals 0) U, e3⟩
    refine ⟨[g], ?_, ?_⟩
    · intro g' hg'
      have heq : g' = g := List.mem_singleton.mp hg'
      subst heq
      exact controlledSingleExcitationGate_mem_controlledSingleExcitationGateSet (ctrlVals 0) U
    · intro y x _
      rw [Circuit.matrix_cons, Circuit.matrix_nil, one_mul]
      have hval : ctrlVals = fun _ : Fin 1 ↦ ctrlVals 0 := funext fun i ↦ by fin_cases i; rfl
      rw [hval]
      change (place e3 (controlledSingleExcitationGate (ctrlVals 0) U)).1 y x = _
      rw [controlledSingleExcitationGate_eq, multiControlledSingleExcitationGate_eq]
  | succ r ih =>
    intro ctrl tgt scratch work hct hcs hcw hts htw hsw ctrlVals U
    let a : Fin 2 ↪ Fin N :=
      ⟨fun j ↦ work ⟨j.val, by omega⟩, fun i j h ↦ Fin.ext (by
        have := congrArg Fin.val (work.injective h)
        simpa using this)⟩
    let work' : Fin (2 * r) ↪ Fin N :=
      ⟨fun j ↦ work ⟨j.val + 2, by omega⟩, fun i j h ↦ Fin.ext (by
        have := congrArg Fin.val (work.injective h)
        simpa using this)⟩
    have hsw' : ∀ i j, scratch i ≠ work' j := fun i j ↦ hsw i ⟨j.val + 2, by omega⟩
    have haw' : ∀ i j, a i ≠ work' j := fun i j h ↦ by
      have := congrArg Fin.val (work.injective h)
      simp at this
      omega
    let b₁ : Bool := ctrlVals 0
    let b₂ : Bool := ctrlVals 1
    let sWire : Fin N := if b₂ then scratch 0 else scratch 1
    have hc01 : ctrl 0 ≠ ctrl 1 := fun h ↦ by
      have := congrArg Fin.val (ctrl.injective h); simp at this
    have hc0a0 : ctrl 0 ≠ a 0 := hcw 0 ⟨0, by omega⟩
    have hc0a1 : ctrl 0 ≠ a 1 := hcw 0 ⟨1, by omega⟩
    have hc0s : ctrl 0 ≠ sWire := by dsimp only [sWire]; cases b₂ <;> exact hcs 0 _
    have hc1a0 : ctrl 1 ≠ a 0 := hcw 1 ⟨0, by omega⟩
    have hc1a1 : ctrl 1 ≠ a 1 := hcw 1 ⟨1, by omega⟩
    have hc1s : ctrl 1 ≠ sWire := by dsimp only [sWire]; cases b₂ <;> exact hcs 1 _
    have ha01 : a 0 ≠ a 1 := fun h ↦ by
      have := congrArg Fin.val (a.injective h); simp at this
    have ha0s : a 0 ≠ sWire := by dsimp only [sWire]; cases b₂ <;> exact (hsw _ ⟨0, by omega⟩).symm
    have ha1s : a 1 ≠ sWire := by dsimp only [sWire]; cases b₂ <;> exact (hsw _ ⟨1, by omega⟩).symm
    let e5 : Fin 5 ↪ Fin N := emb5 (ctrl 0) (ctrl 1) (a 0) (a 1) sWire
      hc01 hc0a0 hc0a1 hc0s hc1a0 hc1a1 hc1s ha01 ha0s ha1s
    let e4 : Fin 4 ↪ Fin N := emb4 (ctrl 0) (ctrl 1) (a 0) (a 1)
      hc01 hc0a0 hc0a1 hc1a0 hc1a1 ha01
    let C_comp : Circuit N := Circuit.mapWires e5 (ccSwapThreeFredkinCircuit b₁ b₂)
    have hC_comp_ov : C_comp.IsOver controlledSingleExcitationGateSet :=
      circuit_isOver_mapWires_priv e5 (ccSwapThreeFredkinCircuit_isOver b₁ b₂)
    have he4_eq : (Fin.castAddEmb 1 : Fin 4 ↪ Fin 5).trans e5 = e4 := by
      ext i; fin_cases i <;> rfl
    have hplace_e5 : place e5 (place (Fin.castAddEmb 1 : Fin 4 ↪ Fin 5) (ccSwapGate b₁ b₂)) =
        place e4 (ccSwapGate b₁ b₂) := by
      rw [place_trans, he4_eq]
    let ancSW' : Fin (2 + 2 * r) ↪ Fin N := combineEmb scratch work' hsw'
    let ancSW'_val : Fin (2 + 2 * r) → Bool := Fin.append ket01 (dualRailZero r)
    have hC_comp_impl :
        ImplementsPlaced ancSW' ancSW'_val C_comp (place e4 (ccSwapGate b₁ b₂)) := by
      have h0 := implementsPlaced_mapWires e5 (ccSwapThreeFredkinCircuit_implementsPlaced b₁ b₂)
      rw [hplace_e5] at h0
      let jEmb : Fin 1 ↪ Fin (2 + 2 * r) :=
        ⟨fun _ ↦ Fin.castAdd (2 * r) (if b₂ then 0 else 1),
          fun i j _ ↦ by fin_cases i; fin_cases j; rfl⟩
      have hj_trans : jEmb.trans ancSW' = (Fin.natAddEmb 4 : Fin 1 ↪ Fin 5).trans e5 := by
        ext i; fin_cases i
        change (ancSW' (Fin.castAdd (2 * r) (if b₂ then 0 else 1))).val = (e5 4).val
        rw [combineEmb_castAdd]
        change (scratch (if b₂ then 0 else 1)).val = sWire.val
        simp only [sWire]
        split_ifs <;> rfl
      have hj_val : ancSW'_val ∘ jEmb = fun _ : Fin 1 ↦ !b₂ := by
        funext i; fin_cases i
        change Fin.append ket01 (dualRailZero r)
          (Fin.castAdd (2 * r) (if b₂ then 0 else 1)) = !b₂
        rw [Fin.append_left]
        cases b₂ <;> decide
      have h1 : ImplementsPlaced (jEmb.trans ancSW') (ancSW'_val ∘ jEmb) C_comp
          (place e4 (ccSwapGate b₁ b₂)) := by
        rw [hj_trans, hj_val]; exact h0
      exact implementsPlaced_of_sub jEmb h1
    have hP_comp : PreservesWires ancSW' (place e4 (ccSwapGate b₁ b₂)) := by
      refine preservesWires_place_of_disjoint e4 ancSW' (fun i j ↦ ?_) _
      refine Fin.addCases (fun js ↦ ?_) (fun jw ↦ ?_) j
      · rw [combineEmb_castAdd]
        fin_cases i
        · exact hcs 0 js
        · exact hcs 1 js
        · exact (hsw js ⟨0, by omega⟩).symm
        · exact (hsw js ⟨1, by omega⟩).symm
      · rw [combineEmb_natAdd]
        fin_cases i
        · exact hcw 0 ⟨jw.val + 2, by omega⟩
        · exact hcw 1 ⟨jw.val + 2, by omega⟩
        · exact haw' 0 jw
        · exact haw' 1 jw
    let ctrl' : Fin (r + 1) ↪ Fin N :=
      ⟨fun i ↦ if h : i.val = 0 then a 0 else ctrl ⟨i.val + 1, by omega⟩, by
        intro i j hij
        by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
        · exact Fin.ext (hi.trans hj.symm)
        · simp only [hi, hj, ↓reduceDIte] at hij
          exact absurd hij.symm (hcw ⟨j.val + 1, by omega⟩ ⟨0, by omega⟩)
        · simp only [hi, hj, ↓reduceDIte] at hij
          exact absurd hij (hcw ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩)
        · simp only [hi, hj, ↓reduceDIte] at hij
          have := congrArg Fin.val (ctrl.injective hij)
          dsimp only at this
          exact Fin.ext (by omega)⟩
    let ctrlVals' : Fin (r + 1) → Bool :=
      fun i ↦ if h : i.val = 0 then true else ctrlVals ⟨i.val + 1, by omega⟩
    have hc't : ∀ i j, ctrl' i ≠ tgt j := fun i j ↦ by
      change (if h : i.val = 0 then a 0 else ctrl ⟨i.val + 1, by omega⟩) ≠ tgt j
      split_ifs
      · exact (htw j ⟨0, by omega⟩).symm
      · exact hct _ j
    have hc's : ∀ i j, ctrl' i ≠ scratch j := fun i j ↦ by
      change (if h : i.val = 0 then a 0 else ctrl ⟨i.val + 1, by omega⟩) ≠ scratch j
      split_ifs
      · exact (hsw j ⟨0, by omega⟩).symm
      · exact hcs _ j
    have hc'w' : ∀ i j, ctrl' i ≠ work' j := fun i j ↦ by
      change (if h : i.val = 0 then a 0 else ctrl ⟨i.val + 1, by omega⟩) ≠ work' j
      split_ifs
      · exact haw' 0 j
      · exact hcw _ ⟨j.val + 2, by omega⟩
    have htw' : ∀ i j, tgt i ≠ work' j := fun i j ↦ htw i ⟨j.val + 2, by omega⟩
    obtain ⟨C_rec, hC_rec_ov, hC_rec_impl⟩ :=
      ih ctrl' tgt scratch work' hc't hc's hc'w' hts htw' hsw' ctrlVals' U
    let W_rec : Gate N := place (combineEmb ctrl' tgt hc't)
      (multiControlledSingleExcitationGate (r + 1) ctrlVals' U)
    have hP_rec : PreservesWires ancSW' W_rec := by
      refine preservesWires_place_of_disjoint (combineEmb ctrl' tgt hc't) ancSW' (fun i j ↦ ?_) _
      refine Fin.addCases (fun ic ↦ ?_) (fun it ↦ ?_) i <;>
        refine Fin.addCases (fun js ↦ ?_) (fun jw ↦ ?_) j
      · rw [combineEmb_castAdd, combineEmb_castAdd]; exact hc's ic js
      · rw [combineEmb_castAdd, combineEmb_natAdd]; exact hc'w' ic jw
      · rw [combineEmb_natAdd, combineEmb_castAdd]; exact hts it js
      · rw [combineEmb_natAdd, combineEmb_natAdd]; exact htw' it jw
    refine ⟨C_comp ++ C_rec ++ C_comp,
      circuit_isOver_append (circuit_isOver_append hC_comp_ov hC_rec_ov) hC_comp_ov, ?_⟩
    have hcomp_all : ImplementsPlaced ancSW' ancSW'_val (C_comp ++ C_rec ++ C_comp)
        (place e4 (ccSwapGate b₁ b₂) * (W_rec * place e4 (ccSwapGate b₁ b₂))) := by
      rw [List.append_assoc, ← mul_assoc]
      exact implementsPlaced_append hC_comp_impl hP_comp
        (implementsPlaced_append hC_rec_impl hP_rec hC_comp_impl)
    intro y x hx
    have hx_sw' : x ∘ ancSW' = ancSW'_val := by
      funext k
      refine Fin.addCases (fun js ↦ ?_) (fun jw ↦ ?_) k
      · have h0 := congrFun hx (Fin.castAdd (2 * (r + 1)) js)
        simpa [ancSW', ancSW'_val, combineEmb_castAdd, Fin.append_left] using h0
      · have h0 := congrFun hx (Fin.natAdd 2 ⟨jw.val + 2, by omega⟩)
        have hmod : (jw.val + 2) % 2 = jw.val % 2 := by omega
        rw [Function.comp_apply, combineEmb_natAdd]
        change x (work ⟨jw.val + 2, by omega⟩) = Fin.append ket01 (dualRailZero r) (Fin.natAdd 2 jw)
        rw [Fin.append_right]
        rw [Function.comp_apply, combineEmb_natAdd, Fin.append_right] at h0
        simpa [dualRailZero, hmod] using h0
    have hxa0 : x (a 0) = false := by
      have h0 := congrFun hx (Fin.natAdd 2 ⟨0, by omega⟩)
      rw [Function.comp_apply, combineEmb_natAdd, Fin.append_right] at h0
      change x (work ⟨0, by omega⟩) = false
      simpa [dualRailZero] using h0
    have hxa1 : x (a 1) = true := by
      have h0 := congrFun hx (Fin.natAdd 2 ⟨1, by omega⟩)
      rw [Function.comp_apply, combineEmb_natAdd, Fin.append_right] at h0
      change x (work ⟨1, by omega⟩) = true
      simpa [dualRailZero] using h0
    rw [hcomp_all y x hx_sw']
    let P : Gate N := place e4 (ccSwapGate b₁ b₂)
    let σ (z : Fin N → Bool) : Fin N → Bool :=
      if z (ctrl 0) = b₁ ∧ z (ctrl 1) = b₂ then
        Function.update (Function.update z (a 0) (z (a 1))) (a 1) (z (a 0))
      else z
    have hσ_ne (z : Fin N → Bool) {w : Fin N} (hw0 : w ≠ a 0) (hw1 : w ≠ a 1) : σ z w = z w := by
      simp only [σ]
      split_ifs
      · rw [Function.update_of_ne hw1, Function.update_of_ne hw0]
      · rfl
    have hP_entry (u v : Fin N → Bool) : P.1 u v = if u = σ v then 1 else 0 := by
      rw [place_apply, ccSwapGate_apply_perm]
      have hiff : ((∀ j : Fin N, (¬∃ i : Fin 4, e4 i = j) → u j = v j) ∧
          u ∘ e4 = ccSwapPerm b₁ b₂ (v ∘ e4)) ↔ u = σ v := by
        constructor
        · rintro ⟨hoff, hon⟩
          funext j
          by_cases hj0 : j = ctrl 0
          · subst hj0
            have h0 := congrFun hon 0
            by_cases hc : v (ctrl 0) = b₁ ∧ v (ctrl 1) = b₂ <;>
              simpa [Function.comp_apply, e4, emb4_apply, ccSwapPerm, σ, hc, hc0a0, hc0a1]
                using h0
          · by_cases hj1 : j = ctrl 1
            · subst hj1
              have h1 := congrFun hon 1
              by_cases hc : v (ctrl 0) = b₁ ∧ v (ctrl 1) = b₂ <;>
                simpa [Function.comp_apply, e4, emb4_apply, ccSwapPerm, σ, hc, hc1a0, hc1a1]
                  using h1
            · by_cases hja0 : j = a 0
              · subst hja0
                have h2 := congrFun hon 2
                by_cases hc : v (ctrl 0) = b₁ ∧ v (ctrl 1) = b₂ <;>
                  simpa [Function.comp_apply, e4, emb4_apply, ccSwapPerm, σ, hc, ha01] using h2
              · by_cases hja1 : j = a 1
                · subst hja1
                  have h3 := congrFun hon 3
                  by_cases hc : v (ctrl 0) = b₁ ∧ v (ctrl 1) = b₂ <;>
                    simpa [Function.comp_apply, e4, emb4_apply, ccSwapPerm, σ, hc] using h3
                · have hno : ¬∃ i : Fin 4, e4 i = j := by
                    rintro ⟨i, hi⟩
                    fin_cases i
                    · exact hj0 (by simpa [e4, emb4_apply] using hi.symm)
                    · exact hj1 (by simpa [e4, emb4_apply] using hi.symm)
                    · exact hja0 (by simpa [e4, emb4_apply] using hi.symm)
                    · exact hja1 (by simpa [e4, emb4_apply] using hi.symm)
                  rw [hoff j hno, hσ_ne v hja0 hja1]
        · rintro rfl
          refine ⟨fun j hno ↦ ?_, funext fun i ↦ ?_⟩
          · have hja0 : j ≠ a 0 := fun h ↦ hno ⟨2, by rw [show e4 2 = a 0 from rfl, h]⟩
            have hja1 : j ≠ a 1 := fun h ↦ hno ⟨3, by rw [show e4 3 = a 1 from rfl, h]⟩
            exact hσ_ne v hja0 hja1
          · fin_cases i <;> by_cases hc : v (ctrl 0) = b₁ ∧ v (ctrl 1) = b₂ <;>
              simp [Function.comp_apply, e4, emb4_apply, ccSwapPerm, σ, hc, hc0a0, hc0a1,
                hc1a0, hc1a1, ha01]
      by_cases hoff : ∀ j : Fin N, (¬∃ i : Fin 4, e4 i = j) → u j = v j
      · rw [ite_eq_left hoff]
        have hiff' : u ∘ e4 = ccSwapPerm b₁ b₂ (v ∘ e4) ↔ u = σ v :=
          ⟨fun hon ↦ hiff.mp ⟨hoff, hon⟩, fun hu ↦ (hiff.mpr hu).2⟩
        rw [if_congr hiff' rfl rfl]
      · rw [ite_eq_right hoff]
        have hne : u ≠ σ v := fun h ↦ hoff (hiff.mpr h).1
        exact (ite_eq_right hne).symm
    have hσ_inv (z : Fin N → Bool) : σ (σ z) = z := by
      have hc0 : σ z (ctrl 0) = z (ctrl 0) := hσ_ne z hc0a0 hc0a1
      have hc1 : σ z (ctrl 1) = z (ctrl 1) := hσ_ne z hc1a0 hc1a1
      have hσ_step (u : Fin N → Bool) :
          σ u = if u (ctrl 0) = b₁ ∧ u (ctrl 1) = b₂ then
            Function.update (Function.update u (a 0) (u (a 1))) (a 1) (u (a 0)) else u := rfl
      rw [hσ_step (σ z), hc0, hc1]
      by_cases hc : z (ctrl 0) = b₁ ∧ z (ctrl 1) = b₂
      · rw [ite_eq_left hc, hσ_step z, ite_eq_left hc]
        funext j
        by_cases hj1 : j = a 1
        · subst hj1; simp [ha01]
        · by_cases hj0 : j = a 0
          · subst hj0; simp [hj1]
          · simp [hj0, hj1]
      · rw [ite_eq_right hc, hσ_step z, ite_eq_right hc]
    have hconj : (P * (W_rec * P)).1 y x = W_rec.1 (σ y) (σ x) := by
      rw [Submonoid.coe_mul, Matrix.mul_apply]
      have hmid (w : Fin N → Bool) : (W_rec * P).1 w x = W_rec.1 w (σ x) := by
        rw [Submonoid.coe_mul, Matrix.mul_apply]
        rw [Finset.sum_eq_single (σ x)]
        · rw [hP_entry (σ x) x, ite_eq_left rfl, mul_one]
        · intro z _ hz; rw [hP_entry z x, ite_eq_right hz, mul_zero]
        · intro h; exact absurd (mem_univ _) h
      simp_rw [hmid]
      rw [Finset.sum_eq_single (σ y)]
      · rw [hP_entry y (σ y), hσ_inv, ite_eq_left rfl, one_mul]
      · intro w _ hwy
        rw [hP_entry y w, ite_eq_right, zero_mul]
        intro h; apply hwy
        have := congrArg σ h
        rw [hσ_inv] at this
        exact this.symm
      · intro h; exact absurd (mem_univ _) h
    change (P * (W_rec * P)).1 y x = _
    rw [hconj]
    simp only [W_rec, place_multiControlledSingleExcitation_apply]
    have hσ_tgt (z : Fin N → Bool) : σ z ∘ tgt = z ∘ tgt :=
      funext fun j ↦ hσ_ne z (htw j ⟨0, by omega⟩) (htw j ⟨1, by omega⟩)
    have hσ_off_iff : (∀ w : Fin N, (∀ j : Fin 2, tgt j ≠ w) → σ y w = σ x w) ↔
        (∀ w : Fin N, (∀ j : Fin 2, tgt j ≠ w) → y w = x w) := by
      have hctrl_eq : (∀ w : Fin N, (∀ j : Fin 2, tgt j ≠ w) → σ y w = σ x w) →
          y (ctrl 0) = x (ctrl 0) ∧ y (ctrl 1) = x (ctrl 1) := by
        intro h
        have h0 := h (ctrl 0) fun j hj ↦ hct 0 j hj.symm
        have h1 := h (ctrl 1) fun j hj ↦ hct 1 j hj.symm
        rw [hσ_ne y hc0a0 hc0a1, hσ_ne x hc0a0 hc0a1] at h0
        rw [hσ_ne y hc1a0 hc1a1, hσ_ne x hc1a0 hc1a1] at h1
        exact ⟨h0, h1⟩
      constructor
      · intro h w hw
        obtain ⟨hc0, hc1⟩ := hctrl_eq h
        have hw' := h w hw
        by_cases hwa0 : w = a 0
        · subst hwa0
          have hwa1 := h (a 1) fun j hj ↦ htw j ⟨1, by omega⟩ hj
          simp only [σ, hc0, hc1] at hw' hwa1
          split_ifs at hw' hwa1
          · simpa [ha01] using hwa1
          · exact hw'
        · by_cases hwa1 : w = a 1
          · subst hwa1
            have hwa0' := h (a 0) fun j hj ↦ htw j ⟨0, by omega⟩ hj
            simp only [σ, hc0, hc1] at hw' hwa0'
            split_ifs at hw' hwa0'
            · simpa [ha01] using hwa0'
            · exact hw'
          · rwa [hσ_ne y hwa0 hwa1, hσ_ne x hwa0 hwa1] at hw'
      · intro h w hw
        have hc0 : y (ctrl 0) = x (ctrl 0) := h (ctrl 0) fun j hj ↦ hct 0 j hj.symm
        have hc1 : y (ctrl 1) = x (ctrl 1) := h (ctrl 1) fun j hj ↦ hct 1 j hj.symm
        have ha0 : y (a 0) = x (a 0) := h (a 0) fun j hj ↦ htw j ⟨0, by omega⟩ hj
        have ha1 : y (a 1) = x (a 1) := h (a 1) fun j hj ↦ htw j ⟨1, by omega⟩ hj
        simp only [σ, hc0, hc1]
        split_ifs
        · by_cases hwa1 : w = a 1
          · subst hwa1; simp [ha0]
          · by_cases hwa0 : w = a 0
            · subst hwa0; simp [hwa1, ha1]
            · simp [hwa0, hwa1, h w hw]
        · exact h w hw
    have hctrl_iff : σ x ∘ ctrl' = ctrlVals' ↔ x ∘ ctrl = ctrlVals := by
      have hσ_a0 : σ x (a 0) = true ↔ x (ctrl 0) = b₁ ∧ x (ctrl 1) = b₂ := by
        simp only [σ]
        split_ifs with hc
        · simp [hc, ha01, hxa1]
        · simp [hc, hxa0]
      have hctrl'_apply (k : Fin (r + 1)) :
          ctrl' k = if h : k.val = 0 then a 0 else ctrl ⟨k.val + 1, by omega⟩ := rfl
      constructor
      · intro h
        funext i
        by_cases hi0 : i.val = 0
        · have hi : i = 0 := Fin.ext hi0
          subst hi
          have h0 := congrFun h 0
          simp only [Function.comp_apply, hctrl'_apply, ctrlVals', Fin.val_zero, ↓reduceDIte] at h0
          exact (hσ_a0.mp h0).1
        · by_cases hi1 : i.val = 1
          · have hi : i = 1 := Fin.ext hi1
            subst hi
            have h0 := congrFun h 0
            simp only [Function.comp_apply, hctrl'_apply, ctrlVals', Fin.val_zero, ↓reduceDIte]
              at h0
            exact (hσ_a0.mp h0).2
          · let j : Fin (r + 1) := ⟨i.val - 1, by omega⟩
            have hj0 : j.val ≠ 0 := by simp [j]; omega
            have hji : (⟨j.val + 1, by omega⟩ : Fin (r + 2)) = i := Fin.ext (by simp [j]; omega)
            have hj := congrFun h j
            simp only [Function.comp_apply, hctrl'_apply, ctrlVals', hj0, ↓reduceDIte, hji] at hj
            have hσi : σ x (ctrl i) = x (ctrl i) :=
              hσ_ne x (hcw i ⟨0, by omega⟩) (hcw i ⟨1, by omega⟩)
            rwa [hσi] at hj
      · intro h
        funext j
        by_cases hj0 : j.val = 0
        · simp only [Function.comp_apply, hctrl'_apply, ctrlVals', hj0, ↓reduceDIte]
          exact hσ_a0.mpr ⟨congrFun h 0, congrFun h 1⟩
        · simp only [Function.comp_apply, hctrl'_apply, ctrlVals', hj0, ↓reduceDIte]
          have hσj : σ x (ctrl ⟨j.val + 1, by omega⟩) = x (ctrl ⟨j.val + 1, by omega⟩) :=
            hσ_ne x (hcw _ ⟨0, by omega⟩) (hcw _ ⟨1, by omega⟩)
          rw [hσj]
          exact congrFun h ⟨j.val + 1, by omega⟩
    rw [hσ_tgt y, hσ_tgt x, if_congr hσ_off_iff (if_congr hctrl_iff rfl rfl) rfl]

/-- **Section 3.3 general decomposition of `C^(m) G(U)` for any `m ≥ 0`**: decomposes any placed
`m`-controlled single-excitation gate into a circuit over `controlledSingleExcitationGateSet`
using `max m 1` dual-rail ancilla pairs initialized in `|01⟩^{⊗ max m 1}` and returned cleanly
to `|01⟩^{⊗ max m 1}`. -/
theorem multiControlledSingleExcitation_decompose_placed {N m : ℕ}
    (ctrl : Fin m ↪ Fin N) (tgt : Fin 2 ↪ Fin N)
    (anc : Fin (2 * max m 1) ↪ Fin N)
    (hct : ∀ i j, ctrl i ≠ tgt j)
    (hca : ∀ i j, ctrl i ≠ anc j)
    (hta : ∀ i j, tgt i ≠ anc j)
    (ctrlVals : Fin m → Bool) (U : unitaryGroup Bool ℂ) :
    ∃ C : Circuit N,
      C.IsOver controlledSingleExcitationGateSet ∧
      ImplementsPlaced anc (dualRailZero (max m 1)) C
        (place (combineEmb ctrl tgt hct)
          (multiControlledSingleExcitationGate m ctrlVals U)) := by
  cases m with
  | zero =>
    have ha1t0 : anc ⟨1, by omega⟩ ≠ tgt 0 := (hta 0 _).symm
    have ha1t1 : anc ⟨1, by omega⟩ ≠ tgt 1 := (hta 1 _).symm
    have ht01 : tgt 0 ≠ tgt 1 := fun h ↦ by
      have := congrArg Fin.val (tgt.injective h); simp at this
    let e3 : Fin 3 ↪ Fin N := emb3 (anc ⟨1, by omega⟩) (tgt 0) (tgt 1) ha1t0 ha1t1 ht01
    let g : PlacedGate N := ⟨3, controlledSingleExcitationGate true U, e3⟩
    refine ⟨[g], ?_, ?_⟩
    · intro g' hg'
      have heq : g' = g := List.mem_singleton.mp hg'
      subst heq
      exact controlledSingleExcitationGate_mem_controlledSingleExcitationGateSet true U
    · intro y x hx
      rw [Circuit.matrix_cons, Circuit.matrix_nil, one_mul]
      have hxa1 : x (anc ⟨1, by omega⟩) = true := by
        have h0 := congrFun hx ⟨1, by omega⟩
        simpa [dualRailZero] using h0
      let ctrl1 : Fin 1 ↪ Fin N :=
        ⟨fun _ ↦ anc ⟨1, by omega⟩, fun i j _ ↦ by fin_cases i; fin_cases j; rfl⟩
      have hge3 : g.matrix = place (combineEmb ctrl1 tgt (fun _ j ↦ (hta j _).symm))
          (multiControlledSingleExcitationGate 1 (fun _ ↦ true) U) := by
        have heq : e3 = combineEmb ctrl1 tgt (fun _ j ↦ (hta j _).symm) := by
          ext i; fin_cases i <;> rfl
        change place e3 (controlledSingleExcitationGate true U) = _
        rw [heq, controlledSingleExcitationGate_eq, multiControlledSingleExcitationGate_eq]
      rw [hge3, place_multiControlledSingleExcitation_apply,
        place_multiControlledSingleExcitation_apply]
      have hctrl1 : x ∘ ctrl1 = fun _ ↦ true := funext fun _ ↦ hxa1
      have hctrl0 : x ∘ ctrl = ctrlVals := funext fun i ↦ Fin.elim0 i
      simp [hctrl1, hctrl0]
  | succ r =>
    let scratch : Fin 2 ↪ Fin N :=
      ⟨fun j ↦ anc ⟨j.val, by omega⟩, fun i j h ↦ Fin.ext (by
        have := congrArg Fin.val (anc.injective h); simpa using this)⟩
    let work : Fin (2 * r) ↪ Fin N :=
      ⟨fun j ↦ anc ⟨j.val + 2, by omega⟩, fun i j h ↦ Fin.ext (by
        have := congrArg Fin.val (anc.injective h); simpa using this)⟩
    have hcs : ∀ i j, ctrl i ≠ scratch j := fun i j ↦ hca i ⟨j.val, by omega⟩
    have hcw : ∀ i j, ctrl i ≠ work j := fun i j ↦ hca i ⟨j.val + 2, by omega⟩
    have hts : ∀ i j, tgt i ≠ scratch j := fun i j ↦ hta i ⟨j.val, by omega⟩
    have htw : ∀ i j, tgt i ≠ work j := fun i j ↦ hta i ⟨j.val + 2, by omega⟩
    have hsw : ∀ i j, scratch i ≠ work j := fun i j h ↦ by
      have := congrArg Fin.val (anc.injective h)
      simp at this
      omega
    obtain ⟨C, hCov, hCimpl⟩ :=
      multiControlledSingleExcitation_cascade_aux r ctrl tgt scratch work
        hct hcs hcw hts htw hsw ctrlVals U
    refine ⟨C, hCov, ?_⟩
    intro y x hx
    refine hCimpl y x ?_
    funext k
    refine Fin.addCases (fun js ↦ ?_) (fun jw ↦ ?_) k
    · have h0 := congrFun hx ⟨js.val, by omega⟩
      rw [Function.comp_apply, combineEmb_castAdd, Fin.append_left]
      change x (anc ⟨js.val, by omega⟩) = ket01 js
      fin_cases js <;> simpa [ket01_apply, dualRailZero] using h0
    · have h0 := congrFun hx ⟨jw.val + 2, by omega⟩
      have hmod : (jw.val + 2) % 2 = jw.val % 2 := by omega
      rw [Function.comp_apply, combineEmb_natAdd, Fin.append_right]
      change x (anc ⟨jw.val + 2, by omega⟩) = dualRailZero r jw
      simpa [dualRailZero, hmod] using h0

end Papers.arxiv_2106_13839
