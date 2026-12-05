module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danylo Lykov, Yuri Alexeev, "Importance of
   Diagonal Gates in Tensor Network Simulations", arXiv:2106.15740,
   https://arxiv.org/abs/2106.15740. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_15740.QAOAAnsatz
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Tensor Network Contraction and Diagonal Gate Simplification

Formalizes the tensor network contraction model, sequential index elimination (bucket
elimination), diagonal gate tensor elimination, and 4-index-to-2-index `ZZ` gate tensor
reduction from Sections 3 and 4.2 of `arXiv:2106.15740` (*Importance of Diagonal Gates in Tensor
Network Simulations*, Lykov & Alexeev, 2021).

## Main definitions

* `Papers.arxiv_2106_15740.productState`: `n`-qubit product state from `2n` single-qubit
  amplitudes (`main.tex:229–242`).
* `Papers.arxiv_2106_15740.HyperTensorNetwork`: hypergraph tensor network with open indices `O`,
  contracted indices `C`, hyperedges `F`, and local tensors (`eq:tn`).
* `Papers.arxiv_2106_15740.HyperTensorNetwork.contraction`, `contractIndex`:
  tensor network contraction sum and sequential index-elimination step (`main.tex:254–276`).
* `Papers.arxiv_2106_15740.HyperTensorNetwork.elimDiagPair`, `elimDiagTwoQubit`:
  diagonal 2-index and 4-index gate tensor elimination (`sec:diagonal_gates`).
* `Papers.arxiv_2106_15740.zzReducedTensor`, `circuitToHyperTensorNetwork`:
  the 2-index reduced `ZZ(γ)` tensor `[[ρ, conj ρ], [conj ρ, ρ]]` and circuit compilation.

## Main results

* `Papers.arxiv_2106_15740.placedGate_eval_apply`: arbitrary placed gates act by contracting
  gate indices with the state tensor (`main.tex:226–227`).
* `Papers.arxiv_2106_15740.HyperTensorNetwork.card_contraction_domain_qubit`
  (`card_contraction_domain_qubit`): Boolean contraction domain size `2 ^ |C|` (`main.tex:265–267`).
* `Papers.arxiv_2106_15740.HyperTensorNetwork.contraction_ofFrontierNetwork`: equivalence with
  `Cslib.Circuits.Frontier.TensorNetwork.contraction`.
* `Papers.arxiv_2106_15740.HyperTensorNetwork.contraction_contractIndex`: bucket elimination
  preserves contraction.
* `Papers.arxiv_2106_15740.HyperTensorNetwork.twoGate_diag_mulVec`: 2-gate diagonal matrix example
  (`eq:example`).
* `Papers.arxiv_2106_15740.HyperTensorNetwork.contraction_elimDiagPair`,
  `Papers.arxiv_2106_15740.HyperTensorNetwork.contraction_elimDiagTwoQubit`: eliminating diagonal
  2-index and 4-index gate tensors shrinks `|C|` while preserving contraction.
* `Papers.arxiv_2106_15740.zzMatrix_eq_diagonal`, `zzMatrix_fourIndex_eq`:
  Eq. `(7)` and 4-index-to-2-index factorization of `ZZ(γ)`.
* `Papers.arxiv_2106_15740.qaoa_twoQubit_zz_diagonal_amplitude_eq`:
  end-to-end equivalence combining Eq. `(4)` gate merging and `ZZ(γ)` diagonal tensor reduction.
-/

public section

namespace Papers.arxiv_2106_15740

open Matrix NormedSpace Finset Cslib.Quantum
open scoped Kronecker

/-! ### Product states and single-gate tensor contraction (`main.tex:224–242`) -/

/-- Product state `⨂_{k} ψ_k` on `n` qubits represented by `2n` single-qubit amplitudes. -/
noncomputable def productState {n : ℕ} (ψ : Fin n → Bool → ℂ) : Qubits n :=
  WithLp.toLp 2 fun x => ∏ k : Fin n, ψ k (x k)

theorem productState_apply {n : ℕ} (ψ : Fin n → Bool → ℂ) (x : Fin n → Bool) :
    (productState ψ).ofLp x = ∏ k : Fin n, ψ k (x k) := by
  rw [productState, WithLp.ofLp_toLp]

/-- The all-zero computational basis state `|0⟩^{⊗ n}` is a product state. -/
theorem productState_ketZero (n : ℕ) :
    productState (fun _ b => if b then 0 else 1) = ket (fun _ : Fin n => false) := by
  ext x
  rw [productState_apply, ket_apply]
  by_cases hx : x = fun _ => false
  · subst hx; simp
  · have hex : ∃ k : Fin n, x k = true := by
      by_contra h
      push Not at h
      apply hx
      funext k
      exact Bool.eq_false_iff.mpr (h k)
    obtain ⟨k, hk⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])]
    simp [hx]

/-- The uniform superposition state `|+⟩^{⊗ n}` is a product state. -/
theorem productState_ketPlus (n : ℕ) :
    productState (fun _ _ => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) = ketPlus n := by
  ext x
  simp [productState_apply, ketPlus_apply]

/-- Two-qubit `(X₀ ⊗ I₁) |ψ⟩` in tensor index contraction form (`main.tex:226–227`):
`φ_{i' j} = ∑_i X_{i' i} ψ_{i j}`. -/
theorem kronecker_pauliX_one_mulVec (v : Bool × Bool → ℂ) (i' j : Bool) :
    ((pauliX ⊗ₖ (1 : Matrix Bool Bool ℂ)) *ᵥ v) (i', j) =
      ∑ i : Bool, pauliX i' i * v (i, j) := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb.symm]) (by simp)]
  simp

/-- General tensor contraction law for any placed `k`-qubit gate `g : PlacedGate n` acting on a
state vector `ψ : Qubits n`. -/
theorem placedGate_eval_apply {n : ℕ} (g : PlacedGate n) (ψ : Qubits n) (y : Fin n → Bool) :
    (g.eval ψ).ofLp y =
      ∑ b : Fin g.arity → Bool,
        (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ) (y ∘ g.wires) b *
          ψ.ofLp (glue g.wires b y) := by
  simp only [PlacedGate.eval, unitaryEquiv_apply, mulVec, dotProduct, PlacedGate.matrix_apply]
  have hsum : (∑ x : Fin n → Bool,
      (if ∀ j, (¬∃ i, g.wires i = j) → y j = x j then
        (g.gate : Matrix _ _ ℂ) (y ∘ g.wires) (x ∘ g.wires) else 0) * ψ.ofLp x) =
      ∑ x : Fin n → Bool,
        if AgreeOff g.wires x y then
          (g.gate : Matrix _ _ ℂ) (y ∘ g.wires) (x ∘ g.wires) * ψ.ofLp x
        else 0 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have hiff : (∀ j, (¬∃ i, g.wires i = j) → y j = x j) ↔ AgreeOff g.wires x y := by
      constructor
      · intro h j hj; exact (h j (by rintro ⟨i, rfl⟩; exact hj i rfl)).symm
      · intro h j hj; exact (h j (fun i hi => hj ⟨i, hi⟩)).symm
    by_cases h1 : ∀ j, (¬∃ i, g.wires i = j) → y j = x j
    · have h2 := hiff.mp h1
      simp only [eq_true h1, eq_true h2, ↓reduceIte]
    · have h2 : ¬AgreeOff g.wires x y := fun h => h1 (hiff.mpr h)
      simp only [eq_false h1, eq_false h2, ↓reduceIte, zero_mul]
  rw [hsum, sum_agreeOff g.wires y fun x =>
    (g.gate : Matrix _ _ ℂ) (y ∘ g.wires) (x ∘ g.wires) * ψ.ofLp x]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [glue_comp]

/-- Placed Pauli-X on qubit `0` contracts over the first index (`main.tex:226–227`). -/
theorem placedPauliX0_twoQubit_apply (ψ : Qubits 2) (y : Fin 2 → Bool) :
    ((placeOne Gate.not (0 : Fin 2)).eval ψ).ofLp y =
      ∑ i : Bool, pauliX (y 0) i * ψ.ofLp (Function.update y 0 i) := by
  rw [placedGate_eval_apply]
  let e : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
  exact Fintype.sum_equiv e
    (fun b => (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
      (y ∘ (placeOne Gate.not (0 : Fin 2)).wires) b *
      ψ.ofLp (glue (placeOne Gate.not (0 : Fin 2)).wires b y))
    (fun i => pauliX (y 0) i * ψ.ofLp (Function.update y 0 i))
    fun b => by
      have hnot : (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
          (y ∘ (placeOne Gate.not (0 : Fin 2)).wires) b = pauliX (y 0) (e b) := by
        rw [Gate.not_eq_submatrix_pauliX, submatrix_apply]
        rfl
      have hglue : glue (placeOne Gate.not (0 : Fin 2)).wires b y = Function.update y 0 (e b) := by
        funext k
        fin_cases k
        · change glue (placeOne Gate.not (0 : Fin 2)).wires b y 0 = Function.update y 0 (e b) 0
          have hw : (0 : Fin 2) = (placeOne Gate.not (0 : Fin 2)).wires (0 : Fin 1) := by
            rw [placeOne_wires]
          calc
            glue (placeOne Gate.not (0 : Fin 2)).wires b y 0
              = glue (placeOne Gate.not (0 : Fin 2)).wires b y
                  ((placeOne Gate.not (0 : Fin 2)).wires 0) := congrArg _ hw
            _ = b 0 := glue_apply_emb _ _ _ _
            _ = e b := rfl
            _ = Function.update y 0 (e b) 0 := (Function.update_self 0 (e b) y).symm
        · change glue (placeOne Gate.not (0 : Fin 2)).wires b y 1 = Function.update y 0 (e b) 1
          have hne : ∀ i : Fin 1, (placeOne Gate.not (0 : Fin 2)).wires i ≠ 1 := by
            intro i
            rw [Fin.eq_zero i, placeOne_wires]
            decide
          rw [glue_of_not _ _ _ hne, Function.update_of_ne (by decide)]
      rw [hnot, hglue]

/-! ### Hypergraph tensor networks and bucket elimination (`eq:tn`, `main.tex:251–276`) -/

/-- A hypergraph tensor network over commutative semiring `R` with index alphabet `α`, open
indices `O`, contracted indices `C`, and hyperedges (tensor nodes) `F` (`eq:tn`). Each
hyperedge `f` depends only on the index values on `openSupp f` and `boundSupp f`. -/
@[ext]
structure HyperTensorNetwork (R α O C F : Type*) where
  /-- Open indices incident to each hyperedge `f`. -/
  openSupp : F → Set O
  /-- Contracted (bound) indices incident to each hyperedge `f`. -/
  boundSupp : F → Set C
  /-- Tensor value at hyperedge `f` given open assignment `x : O → α` and bound `y : C → α`. -/
  tensor : (f : F) → (O → α) → (C → α) → R
  /-- Locality: `tensor f x y` depends only on `x` on `openSupp f` and `y` on `boundSupp f`. -/
  tensor_congr : ∀ f x₁ x₂ y₁ y₂,
    (∀ i ∈ openSupp f, x₁ i = x₂ i) →
    (∀ j ∈ boundSupp f, y₁ j = y₂ j) →
    tensor f x₁ y₁ = tensor f x₂ y₂

namespace HyperTensorNetwork

section Contraction

variable {R α O C F : Type*}

/-- **Hypergraph tensor network contraction (`eq:tn`)**:
`R(x) = ∑_{y : C → α} ∏_{f ∈ F} W^f(x, y)`. -/
def contraction [CommSemiring R] [Fintype α] [Fintype C] [Fintype F] [DecidableEq C]
    (N : HyperTensorNetwork R α O C F) (x : O → α) : R :=
  ∑ y : C → α, ∏ f : F, N.tensor f x y

/-- For two-level quantum systems (`α = Bool`) with `q = |C|` contracted indices, the
contraction sum has `2 ^ q` terms (`main.tex:265–267`). -/
theorem card_contraction_domain_qubit [Fintype C] [DecidableEq C] :
    Fintype.card (C → Bool) = 2 ^ Fintype.card C := by
  simp

/-- Dual conversion from `Cslib.Circuits.Frontier.TensorNetwork R α V E` (where edges carry
values and vertices carry tensors) to a closed (`O = Empty`) `HyperTensorNetwork`. -/
def ofFrontierNetwork {R α V E : Type*} (N : Cslib.Circuits.Frontier.TensorNetwork R α V E) :
    HyperTensorNetwork R α Empty E V where
  openSupp _ := ∅
  boundSupp v := {e | N.src e = v ∨ N.tgt e = v}
  tensor v _ y := N.tensor v y
  tensor_congr v _ _ y₁ y₂ _ hy := N.tensor_congr v y₁ y₂ hy

/-- Contraction of `ofFrontierNetwork N` matches
`Cslib.Circuits.Frontier.TensorNetwork.contraction`. -/
theorem contraction_ofFrontierNetwork {R α V E : Type*} [CommSemiring R] [Fintype α]
    [Fintype V] [Fintype E] [DecidableEq E]
    (N : Cslib.Circuits.Frontier.TensorNetwork R α V E) :
    (ofFrontierNetwork N).contraction Empty.elim = N.contraction := by
  rw [contraction, ofFrontierNetwork]
  rfl

/-- Extend a partial assignment `y : {j : C // j ≠ j₀} → α` by setting `j₀` to `a`. -/
def insertIdx {α C : Type*} [DecidableEq C] (j₀ : C) (a : α)
    (y : {j : C // j ≠ j₀} → α) (j : C) : α :=
  if h : j = j₀ then a else y ⟨j, h⟩

theorem insertIdx_self {α C : Type*} [DecidableEq C] (j₀ : C) (a : α)
    (y : {j : C // j ≠ j₀} → α) : insertIdx j₀ a y j₀ = a := by
  simp [insertIdx]

theorem insertIdx_ne {α C : Type*} [DecidableEq C] {j₀ j : C} (hj : j ≠ j₀) (a : α)
    (y : {j : C // j ≠ j₀} → α) : insertIdx j₀ a y j = y ⟨j, hj⟩ := by
  simp [insertIdx, hj]

/-- Equivalence splitting `C → α` into `(α × ({j : C // j ≠ j₀} → α))`. -/
def splitIdxEquiv {α C : Type*} [DecidableEq C] (j₀ : C) :
    (C → α) ≃ α × ({j : C // j ≠ j₀} → α) where
  toFun y := (y j₀, fun j => y j.1)
  invFun p := insertIdx j₀ p.1 p.2
  left_inv y := by
    funext j
    by_cases hj : j = j₀
    · subst hj; simp [insertIdx_self]
    · simp [insertIdx_ne hj]
  right_inv p := by
    ext
    · simp [insertIdx_self]
    · rename_i j; simp [insertIdx_ne j.2]

/-- **Sequential vertex contraction / bucket elimination (`main.tex:269–276`)**: summing over
contracted index `j₀ : C` the product of only the hyperedges incident to `j₀` produces one
intermediate hyperedge `Sum.inr ()` on `(⋃ inc, openSupp) ∪ (⋃ inc, boundSupp \ {j₀})`,
eliminating `j₀`. -/
noncomputable def contractIndex [CommSemiring R] [Fintype α] [Fintype F]
    [DecidableEq C] [Nonempty α] (N : HyperTensorNetwork R α O C F) (j₀ : C)
    [DecidablePred (fun f : F => j₀ ∈ N.boundSupp f)] :
    HyperTensorNetwork R α O {j : C // j ≠ j₀} ({f : F // j₀ ∉ N.boundSupp f} ⊕ Unit) where
  openSupp
    | .inl f => N.openSupp f.1
    | .inr () => ⋃ f ∈ {f : F | j₀ ∈ N.boundSupp f}, N.openSupp f
  boundSupp
    | .inl f => {j | j.1 ∈ N.boundSupp f.1}
    | .inr () => {j | ∃ f : F, j₀ ∈ N.boundSupp f ∧ j.1 ∈ N.boundSupp f}
  tensor
    | .inl f, x, y => N.tensor f.1 x (insertIdx j₀ (Classical.arbitrary α) y)
    | .inr (), x, y =>
      ∑ a : α, ∏ f : {f : F // j₀ ∈ N.boundSupp f}, N.tensor f.1 x (insertIdx j₀ a y)
  tensor_congr := by
    rintro (f | ⟨⟩) x₁ x₂ y₁ y₂ hx hy
    · refine N.tensor_congr f.1 x₁ x₂ _ _ hx fun j hj => ?_
      have hne : j ≠ j₀ := fun h => f.2 (h ▸ hj)
      rw [insertIdx_ne hne, insertIdx_ne hne]
      exact hy ⟨j, hne⟩ hj
    · refine Finset.sum_congr rfl fun a _ => Finset.prod_congr rfl fun f _ => ?_
      refine N.tensor_congr f.1 x₁ x₂ _ _ (fun i hi => hx i ?_) (fun j hj => ?_)
      · exact Set.mem_iUnion₂.mpr ⟨f.1, f.2, hi⟩
      · by_cases hjj : j = j₀
        · subst hjj; simp [insertIdx_self]
        · rw [insertIdx_ne hjj, insertIdx_ne hjj]
          exact hy ⟨j, hjj⟩ ⟨f.1, f.2, hj⟩

/-- **Bucket elimination correctness (`main.tex:269–276`)**: contracting an arbitrary index `j₀`
preserves the tensor network contraction `contraction` identically. -/
theorem contraction_contractIndex [CommSemiring R] [Fintype α] [Fintype C] [Fintype F]
    [DecidableEq C] [Nonempty α] (N : HyperTensorNetwork R α O C F) (j₀ : C)
    [DecidablePred (fun f : F => j₀ ∈ N.boundSupp f)] (x : O → α) :
    (N.contractIndex j₀).contraction x = N.contraction x := by
  dsimp [contraction, contractIndex]
  rw [← (splitIdxEquiv (α := α) j₀).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [splitIdxEquiv, Equiv.coe_fn_symm_mk]
  have hsplit (a : α) :
      (∏ f : F, N.tensor f x (insertIdx j₀ a y)) =
        (∏ f : {f : F // j₀ ∉ N.boundSupp f},
            N.tensor f.1 x (insertIdx j₀ (Classical.arbitrary α) y)) *
          (∏ f : {f : F // j₀ ∈ N.boundSupp f}, N.tensor f.1 x (insertIdx j₀ a y)) := by
    let e : F ≃ {f : F // j₀ ∉ N.boundSupp f} ⊕ {f : F // j₀ ∈ N.boundSupp f} :=
      ⟨fun f => if h : j₀ ∈ N.boundSupp f then .inr ⟨f, h⟩ else .inl ⟨f, h⟩,
       Sum.elim Subtype.val Subtype.val,
       fun f => by by_cases hf : j₀ ∈ N.boundSupp f <;> simp [hf],
       by rintro (⟨f, hf⟩ | ⟨f, hf⟩) <;> simp [hf]⟩
    rw [Fintype.prod_equiv e (fun f => N.tensor f x (insertIdx j₀ a y))
      (Sum.elim
        (fun f : {f : F // j₀ ∉ N.boundSupp f} => N.tensor f.1 x (insertIdx j₀ a y))
        (fun f : {f : F // j₀ ∈ N.boundSupp f} => N.tensor f.1 x (insertIdx j₀ a y)))
      (by rintro f; by_cases hf : j₀ ∈ N.boundSupp f <;> simp [e, hf]),
      Fintype.prod_sum_type]
    congr 1
    refine Finset.prod_congr rfl fun f _ => ?_
    refine N.tensor_congr f.1 x x _ _ (fun _ _ => rfl) fun j hj => ?_
    have hne : j ≠ j₀ := fun h => f.2 (h ▸ hj)
    simp [insertIdx_ne hne]
  simp_rw [hsplit, ← Finset.mul_sum, Fintype.prod_sum_type, Fintype.prod_unique]

end Contraction

/-! ### Diagonal gate simplification (`sec:diagonal_gates`, `eq:example`, Eq. 7) -/

section Diagonal

variable {R α O C F : Type*}

/-- **Two-gate diagonal matrix example (`eq:example`, `main.tex:342–352`)**:
for `|φ⟩ = U D |ψ⟩` with diagonal `D_{jk} = d_j δ_{jk}`,
`φ_i = ∑_{j,k} U_{ij} D_{jk} ψ_k = ∑_j U_{ij} d_j ψ_j`. -/
theorem twoGate_diag_mulVec {R ι κ : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    (U : Matrix κ ι R) (d : ι → R) (ψ : ι → R) (i : κ) :
    (U *ᵥ (Matrix.diagonal d *ᵥ ψ)) i =
      ∑ j : ι, ∑ k : ι, U i j * (if j = k then d j else 0) * ψ k ∧
    ∑ j : ι, ∑ k : ι, U i j * (if j = k then d j else 0) * ψ k =
      ∑ j : ι, U i j * d j * ψ j := by
  have hmid : (U *ᵥ (Matrix.diagonal d *ᵥ ψ)) i =
      ∑ j : ι, ∑ k : ι, U i j * (if j = k then d j else 0) * ψ k := by
    simp only [mulVec, dotProduct, Matrix.diagonal_apply, Finset.mul_sum, mul_assoc]
  have hfin : (∑ j : ι, ∑ k : ι, U i j * (if j = k then d j else 0) * ψ k) =
      ∑ j : ι, U i j * d j * ψ j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [hk.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  exact ⟨hmid, hfin⟩

/-- Any assignment `y` where the two indices `(l, m)` of a diagonal 2-index tensor `W_{lm} =
d(y_l) δ_{lm}` differ contributes `0` to the tensor network sum (`main.tex:330–337`). -/
theorem pathWeight_eq_zero_of_diag_ne {R α O C F : Type*} [CommSemiring R] [Fintype F]
    [DecidableEq α] (N : HyperTensorNetwork R α O C F) (f₀ : F) (l m : C) (d : α → R)
    (hdiag : ∀ x y, N.tensor f₀ x y = if y l = y m then d (y l) else 0)
    (x : O → α) {y : C → α} (hne : y l ≠ y m) :
    (∏ f : F, N.tensor f x y) = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_univ f₀) ?_
  rw [hdiag]
  split_ifs with h
  · exact absurd h hne
  · rfl

/-- **Counterexample witness for the minor prose slip at `main.tex:334`**: the text says *"in
which values of the diagonal tensor indices match"* where the formula `W_{lm} = α_l δ_{lm}` and
the surrounding sentence mean *"differ"*; when `y l = y m`, the product weight need not be `0`. -/
theorem diag_prose_match_counterexample :
    ∃ (N : HyperTensorNetwork ℂ Bool Empty (Fin 2) Unit)
      (y : Fin 2 → Bool),
      (∀ x y', N.tensor () x y' = if y' 0 = y' 1 then (2 : ℂ) else 0) ∧
      y 0 = y 1 ∧
      (∏ f : Unit, N.tensor f Empty.elim y) ≠ 0 := by
  refine ⟨{
    openSupp := fun _ => ∅
    boundSupp := fun _ => Set.univ
    tensor := fun _ _ y' => if y' 0 = y' 1 then (2 : ℂ) else 0
    tensor_congr := fun _ _ _ _ _ _ hy => by
      simp [hy 0 (Set.mem_univ 0), hy 1 (Set.mem_univ 1)]
  }, fun _ => false, fun _ _ => rfl, rfl, by norm_num⟩

/-- Substitute index `m` by `l` on a contracted index assignment `y : {j : C // j ≠ m} → α`. -/
def substIdx {α C : Type*} [DecidableEq C] (l m : C) (hlm : l ≠ m)
    (y : {j : C // j ≠ m} → α) (j : C) : α :=
  if h : j = m then y ⟨l, hlm⟩ else y ⟨j, h⟩

theorem substIdx_self {α C : Type*} [DecidableEq C] {l m : C} (hlm : l ≠ m)
    (y : {j : C // j ≠ m} → α) : substIdx l m hlm y m = y ⟨l, hlm⟩ := by
  simp [substIdx]

theorem substIdx_ne {α C : Type*} [DecidableEq C] {l m j : C} (hlm : l ≠ m) (hj : j ≠ m)
    (y : {j : C // j ≠ m} → α) : substIdx l m hlm y j = y ⟨j, hj⟩ := by
  simp [substIdx, hj]

/-- **Diagonal 2-index tensor elimination (`main.tex:330–337`)**: given a diagonal tensor `f₀` on
distinct contracted indices `(l, m)` (`W_{lm} = d(y_l) δ_{lm}`), eliminate index `m` by merging `m
↦ l` and replace `f₀` with the 1-index tensor `d(y_l)`. -/
def elimDiagPair {R α O C F : Type*} [DecidableEq C] [DecidableEq F]
    (N : HyperTensorNetwork R α O C F) (f₀ : F) (l m : C) (hlm : l ≠ m) (d : α → R) :
    HyperTensorNetwork R α O {j : C // j ≠ m} F where
  openSupp f := if f = f₀ then ∅ else N.openSupp f
  boundSupp f :=
    if f = f₀ then {⟨l, hlm⟩}
    else {j | j.1 ∈ N.boundSupp f ∨ (j.1 = l ∧ m ∈ N.boundSupp f)}
  tensor f x y :=
    if f = f₀ then d (y ⟨l, hlm⟩)
    else N.tensor f x (substIdx l m hlm y)
  tensor_congr f x₁ x₂ y₁ y₂ hx hy := by
    by_cases hf : f = f₀
    · subst hf
      simp only [↓reduceIte]
      rw [hy ⟨l, hlm⟩ (by simp)]
    · simp only [hf, ↓reduceIte]
      refine N.tensor_congr f x₁ x₂ _ _ (fun i hi => hx i (by simp [hf, hi])) fun j hj => ?_
      by_cases hjm : j = m
      · subst hjm
        rw [substIdx_self hlm, substIdx_self hlm]
        exact hy ⟨l, hlm⟩ (by simp [hf, hj])
      · rw [substIdx_ne hlm hjm, substIdx_ne hlm hjm]
        exact hy ⟨j, hjm⟩ (by simp [hf, hj])

theorem card_elimDiagPair [Fintype C] [DecidableEq C] (m : C) :
    Fintype.card {j : C // j ≠ m} + 1 = Fintype.card C := by
  classical
  have h : Fintype.card {j : C // j ≠ m} = Fintype.card C - 1 := by
    rw [Fintype.card_subtype_compl (fun j : C => j = m), Fintype.card_subtype_eq]
  have hle : 1 ≤ Fintype.card C := Fintype.card_pos_iff.mpr ⟨m⟩
  omega

/-- **Diagonal 2-index elimination preserves contraction (`main.tex:336–337`)**. -/
theorem contraction_elimDiagPair {R α O C F : Type*} [CommSemiring R] [Fintype α] [Fintype C]
    [Fintype F] [DecidableEq α] [DecidableEq C] [DecidableEq F]
    (N : HyperTensorNetwork R α O C F) (f₀ : F) (l m : C) (hlm : l ≠ m) (d : α → R)
    (hdiag : ∀ x y, N.tensor f₀ x y = if y l = y m then d (y l) else 0) (x : O → α) :
    (N.elimDiagPair f₀ l m hlm d).contraction x = N.contraction x := by
  classical
  dsimp [contraction, elimDiagPair]
  have hsplit :
      (∑ y : C → α, ∏ f : F, N.tensor f x y) =
        ∑ y : C → α, if y l = y m then ∏ f : F, N.tensor f x y else 0 := by
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs with heq
    · rfl
    · exact pathWeight_eq_zero_of_diag_ne N f₀ l m d hdiag x heq
  let e : ({j : C // j ≠ m} → α) ≃ {y : C → α // y l = y m} :=
    ⟨fun y => ⟨substIdx l m hlm y, by simp [substIdx_ne hlm hlm, substIdx_self hlm]⟩,
     fun y j => y.1 j.1,
     fun y => by funext ⟨j, hj⟩; simp [substIdx_ne hlm hj],
     fun y => Subtype.ext (by
       funext j
       by_cases hj : j = m
       · subst hj; simp [substIdx_self hlm, y.2]
       · simp [substIdx_ne hlm hj])⟩
  rw [hsplit, ← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter,
    show (Finset.univ : Finset (C → α)).subtype (fun y => y l = y m) = Finset.univ by ext; simp]
  exact Fintype.sum_equiv e
    (fun y : {j : C // j ≠ m} → α =>
      ∏ f : F, if f = f₀ then d (y ⟨l, hlm⟩) else N.tensor f x (substIdx l m hlm y))
    (fun y : {y : C → α // y l = y m} => ∏ f : F, N.tensor f x y.1)
    fun y => by
      have hprod : (∏ f : F, N.tensor f x (substIdx l m hlm y)) =
          ∏ f : F, if f = f₀ then d (y ⟨l, hlm⟩) else N.tensor f x (substIdx l m hlm y) := by
        refine Finset.prod_congr rfl fun f _ => ?_
        by_cases hf : f = f₀
        · subst hf
          rw [hdiag, substIdx_ne hlm hlm, substIdx_self hlm]
          simp
        · simp [hf]
      exact hprod.symm

end Diagonal

end HyperTensorNetwork

/-! ### `ZZ(γ)` diagonal matrix (Eq. 7) and 4-index to 2-index reduction -/

/-- `Z ⊗ Z = diag(1, -1, -1, 1)` on `Bool × Bool`. -/
theorem pauliZ_kronecker_pauliZ_eq_diagonal :
    (pauliZ ⊗ₖ pauliZ) = Matrix.diagonal fun p : Bool × Bool => if p.1 = p.2 then 1 else -1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [kroneckerMap_apply, pauliZ_apply]

/-- **Eq. (7) (`main.tex:360–368`)**: `ZZ(γ) = exp(i γ Z ⊗ Z) = diag(e^{iγ}, e^{-iγ}, e^{-iγ},
e^{iγ})`. -/
theorem zzMatrix_eq_diagonal (γ : ℂ) :
    zzMatrix γ = Matrix.diagonal fun p : Bool × Bool =>
      if p.1 = p.2 then Complex.exp (Complex.I * γ) else Complex.exp (-Complex.I * γ) := by
  have hdiag : (Complex.I * γ) • (pauliZ ⊗ₖ pauliZ) =
      Matrix.diagonal fun p : Bool × Bool =>
        if p.1 = p.2 then Complex.I * γ else -Complex.I * γ := by
    rw [pauliZ_kronecker_pauliZ_eq_diagonal]
    ext ⟨a, b⟩ ⟨c, d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> simp
  rw [zzMatrix_eq_exp, hdiag, Matrix.exp_diagonal]
  ext ⟨a, b⟩ ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp [Complex.exp_eq_exp_ℂ]

/-- Explicit 4-entry table of `zzMatrix γ` (`diag(e^{iγ}, e^{-iγ}, e^{-iγ}, e^{iγ})`). -/
theorem zzMatrix_entries (γ : ℂ) :
    zzMatrix γ (false, false) (false, false) = Complex.exp (Complex.I * γ) ∧
    zzMatrix γ (false, true) (false, true) = Complex.exp (-Complex.I * γ) ∧
    zzMatrix γ (true, false) (true, false) = Complex.exp (-Complex.I * γ) ∧
    zzMatrix γ (true, true) (true, true) = Complex.exp (Complex.I * γ) := by
  simp [zzMatrix_eq_diagonal]

/-- The 2-index tensor `[[ρ, conj ρ], [conj ρ, ρ]]` with `ρ = exp(i γ)` (`main.tex:372–373`). -/
noncomputable def zzReducedTensor (γ : ℝ) (a b : Bool) : ℂ :=
  if a = b then Complex.exp (Complex.I * γ) else star (Complex.exp (Complex.I * γ))

theorem zzReducedTensor_apply (γ : ℝ) (a b : Bool) :
    zzReducedTensor γ a b =
      if a = b then Complex.exp (Complex.I * γ) else Complex.exp (-Complex.I * γ) := by
  have hconj : star (Complex.exp (Complex.I * (γ : ℂ))) = Complex.exp (-Complex.I * (γ : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  simp [zzReducedTensor, hconj]

/-- **4-index-to-2-index diagonal `ZZ` tensor identity (`main.tex:370–375`)**:
`(ZZ(γ))_{(i₀,i₁),(j₀,j₁)} = δ_{i₀ j₀} δ_{i₁ j₁} · zzReducedTensor γ i₀ i₁`. -/
theorem zzMatrix_fourIndex_eq (γ : ℝ) (i₀ i₁ j₀ j₁ : Bool) :
    zzMatrix γ (i₀, i₁) (j₀, j₁) =
      if i₀ = j₀ ∧ i₁ = j₁ then zzReducedTensor γ i₀ i₁ else 0 := by
  rw [zzMatrix_eq_diagonal, zzReducedTensor_apply]
  cases i₀ <;> cases i₁ <;> cases j₀ <;> cases j₁ <;> simp

namespace HyperTensorNetwork

section ElimTwoQubit

variable {R α O C F : Type*}

/-- **Diagonal 2-qubit (4-index) gate tensor elimination (`main.tex:370–375`)**: given a 4-index
diagonal tensor `f₀` on 4 distinct contracted indices `(i₀, i₁, j₀, j₁)` with
`W_{f₀}(i₀, i₁, j₀, j₁) = δ_{i₀ j₀} δ_{i₁ j₁} M(i₀, i₁)`, eliminate `(j₀, j₁)` (merging
`j₀ ↦ i₀`, `j₁ ↦ i₁`) and replace the 4-index tensor with the 2-index tensor `M(i₀, i₁)`. -/
def elimDiagTwoQubit [DecidableEq C] [DecidableEq F]
    (N : HyperTensorNetwork R α O C F) (f₀ : F) (i₀ i₁ j₀ j₁ : C)
    (hi₀j₀ : i₀ ≠ j₀) (hi₀j₁ : i₀ ≠ j₁) (hi₁j₀ : i₁ ≠ j₀) (hi₁j₁ : i₁ ≠ j₁)
    (hj₀j₁ : j₀ ≠ j₁) (M : α → α → R) :
    HyperTensorNetwork R α O {k : C // k ≠ j₀ ∧ k ≠ j₁} F where
  openSupp f := if f = f₀ then ∅ else N.openSupp f
  boundSupp f :=
    if f = f₀ then {⟨i₀, hi₀j₀, hi₀j₁⟩, ⟨i₁, hi₁j₀, hi₁j₁⟩}
    else {k | k.1 ∈ N.boundSupp f ∨
      (k.1 = i₀ ∧ j₀ ∈ N.boundSupp f) ∨ (k.1 = i₁ ∧ j₁ ∈ N.boundSupp f)}
  tensor f x y :=
    if f = f₀ then M (y ⟨i₀, hi₀j₀, hi₀j₁⟩) (y ⟨i₁, hi₁j₀, hi₁j₁⟩)
    else N.tensor f x fun k =>
      if h0 : k = j₀ then y ⟨i₀, hi₀j₀, hi₀j₁⟩
      else if h1 : k = j₁ then y ⟨i₁, hi₁j₀, hi₁j₁⟩
      else y ⟨k, h0, h1⟩
  tensor_congr f x₁ x₂ y₁ y₂ hx hy := by
    by_cases hf : f = f₀
    · subst hf
      simp only [↓reduceIte]
      rw [hy ⟨i₀, hi₀j₀, hi₀j₁⟩ (by simp), hy ⟨i₁, hi₁j₀, hi₁j₁⟩ (by simp)]
    · simp only [hf, ↓reduceIte]
      refine N.tensor_congr f x₁ x₂ _ _ (fun i hi => hx i (by simp [hf, hi])) fun k hk => ?_
      by_cases hk0 : k = j₀
      · subst hk0
        simp only [↓reduceDIte]
        exact hy ⟨i₀, hi₀j₀, hi₀j₁⟩ (by simp [hf, hk])
      · by_cases hk1 : k = j₁
        · subst hk1
          simp only [hj₀j₁.symm, ↓reduceDIte]
          exact hy ⟨i₁, hi₁j₀, hi₁j₁⟩ (by simp [hf, hk])
        · simp only [hk0, hk1, ↓reduceDIte]
          exact hy ⟨k, hk0, hk1⟩ (by simp [hf, hk])

theorem card_elimDiagTwoQubit [Fintype C] [DecidableEq C] {j₀ j₁ : C} (hj : j₀ ≠ j₁) :
    Fintype.card {k : C // k ≠ j₀ ∧ k ≠ j₁} + 2 = Fintype.card C := by
  classical
  let e : {k : C // k ≠ j₀ ∧ k ≠ j₁} ⊕ Bool ≃ C :=
    ⟨fun s => match s with
       | .inl k => k.1
       | .inr false => j₀
       | .inr true => j₁,
     fun c => if h0 : c = j₀ then .inr false
       else if h1 : c = j₁ then .inr true
       else .inl ⟨c, h0, h1⟩,
     by
       rintro (k | ⟨_ | _⟩)
       · simp [k.2.1, k.2.2]
       · simp
       · simp [hj.symm],
     fun c => by
       by_cases h0 : c = j₀
       · subst h0; simp
       · by_cases h1 : c = j₁
         · subst h1; simp [h0]
         · simp [h0, h1]⟩
  have hc := Fintype.card_congr e
  simpa [Fintype.card_sum, Fintype.card_bool] using hc

/-- **4-index-to-2-index diagonal gate elimination preserves contraction (`main.tex:370–375`)**. -/
theorem contraction_elimDiagTwoQubit [CommSemiring R] [Fintype α] [Fintype C]
    [Fintype F] [DecidableEq α] [DecidableEq C] [DecidableEq F]
    (N : HyperTensorNetwork R α O C F) (f₀ : F) (i₀ i₁ j₀ j₁ : C)
    (hi₀j₀ : i₀ ≠ j₀) (hi₀j₁ : i₀ ≠ j₁) (hi₁j₀ : i₁ ≠ j₀) (hi₁j₁ : i₁ ≠ j₁)
    (hj₀j₁ : j₀ ≠ j₁) (M : α → α → R)
    (hdiag : ∀ x y, N.tensor f₀ x y =
      if y i₀ = y j₀ ∧ y i₁ = y j₁ then M (y i₀) (y i₁) else 0) (x : O → α) :
    (N.elimDiagTwoQubit f₀ i₀ i₁ j₀ j₁ hi₀j₀ hi₀j₁ hi₁j₀ hi₁j₁ hj₀j₁ M).contraction x =
      N.contraction x := by
  classical
  dsimp [contraction, elimDiagTwoQubit]
  have hsplit :
      (∑ y : C → α, ∏ f : F, N.tensor f x y) =
        ∑ y : C → α, if y i₀ = y j₀ ∧ y i₁ = y j₁ then ∏ f : F, N.tensor f x y else 0 := by
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs with heq
    · rfl
    · have h0 : N.tensor f₀ x y = 0 := by rw [hdiag]; simp [heq]
      exact Finset.prod_eq_zero (f := fun f => N.tensor f x y) (Finset.mem_univ f₀) h0
  let merge (y : {k : C // k ≠ j₀ ∧ k ≠ j₁} → α) (k : C) : α :=
    if h0 : k = j₀ then y ⟨i₀, hi₀j₀, hi₀j₁⟩
    else if h1 : k = j₁ then y ⟨i₁, hi₁j₀, hi₁j₁⟩
    else y ⟨k, h0, h1⟩
  let e : ({k : C // k ≠ j₀ ∧ k ≠ j₁} → α) ≃ {y : C → α // y i₀ = y j₀ ∧ y i₁ = y j₁} :=
    ⟨fun y => ⟨merge y, by
        simp [merge, hi₀j₀, hi₀j₁, hi₁j₀, hi₁j₁, hj₀j₁.symm]⟩,
     fun y k => y.1 k.1,
     fun y => by
       funext ⟨k, hk0, hk1⟩
       simp [merge, hk0, hk1],
     fun y => Subtype.ext (by
       funext k
       by_cases hk0 : k = j₀
       · subst hk0; simp [merge, y.2.1]
       · by_cases hk1 : k = j₁
         · subst hk1; simp [merge, hj₀j₁.symm, y.2.2]
         · simp [merge, hk0, hk1])⟩
  rw [hsplit, ← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter,
    show (Finset.univ : Finset (C → α)).subtype (fun y => y i₀ = y j₀ ∧ y i₁ = y j₁) =
      Finset.univ by ext; simp]
  exact Fintype.sum_equiv e
    (fun y : {k : C // k ≠ j₀ ∧ k ≠ j₁} → α =>
      ∏ f : F, if f = f₀ then M (y ⟨i₀, hi₀j₀, hi₀j₁⟩) (y ⟨i₁, hi₁j₀, hi₁j₁⟩)
      else N.tensor f x (merge y))
    (fun y : {y : C → α // y i₀ = y j₀ ∧ y i₁ = y j₁} => ∏ f : F, N.tensor f x y.1)
    fun y => by
      have hprod : (∏ f : F, N.tensor f x (merge y)) =
          ∏ f : F, if f = f₀ then M (y ⟨i₀, hi₀j₀, hi₀j₁⟩) (y ⟨i₁, hi₁j₀, hi₁j₁⟩)
          else N.tensor f x (merge y) := by
        refine Finset.prod_congr rfl fun f _ => ?_
        by_cases hf : f = f₀
        · subst hf
          have hm : merge y i₀ = merge y j₀ ∧ merge y i₁ = merge y j₁ :=
            ⟨by simp [merge, hi₀j₀, hi₀j₁],
              by simp [merge, hi₁j₀, hi₁j₁, hj₀j₁.symm]⟩
          rw [hdiag]
          simp only [eq_true hm, ↓reduceIte]
          simp [merge, hi₀j₀, hi₀j₁, hi₁j₀, hi₁j₁]
        · simp [hf]
      exact hprod.symm

end ElimTwoQubit

end HyperTensorNetwork

/-! ### Circuit amplitude tensor network compilation and end-to-end QAOA equivalence -/

/-- Node labels for the closed tensor network representing `⟨y_out | C | ψ_in⟩`:
`.inl false` is the input state tensor `ψ_in`, `.inl true` is the output projection `⟨y_out |`,
and `.inr k` is gate `k` of the circuit. -/
abbrev CircuitNode (m : ℕ) := Bool ⊕ Fin m

/-- Closed hypergraph tensor network for the single amplitude `⟨y_out | C | ψ_in⟩` of a circuit `C`
on `n` qubits (`main.tex:432–434`), with contracted wire indices
`(k, q) : Fin (C.length + 1) × Fin n` between circuit layers (`k = 0` is the input layer;
`k = Fin.last C.length` is the output layer). -/
noncomputable def circuitToHyperTensorNetwork {n : ℕ} (C : Circuit n) (ψ_in : Qubits n)
    (y_out : Fin n → Bool) :
    HyperTensorNetwork ℂ Bool Empty (Fin (C.length + 1) × Fin n) (CircuitNode C.length) where
  openSupp _ := ∅
  boundSupp
    | .inl false => {p | p.1 = 0}
    | .inl true => {p | p.1 = Fin.last C.length}
    | .inr k => {p | p.1 = k.castSucc ∨ p.1 = k.succ}
  tensor
    | .inl false, _, y => ψ_in.ofLp fun q => y (0, q)
    | .inl true, _, y => if (fun q => y (Fin.last C.length, q)) = y_out then 1 else 0
    | .inr k, _, y =>
      ((C[k].matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
        (fun q => y (k.succ, q)) (fun q => y (k.castSucc, q)))
  tensor_congr := by
    rintro (b | k) x₁ x₂ y₁ y₂ _ hy
    · cases b
      · have h0 : (fun q => y₁ (0, q)) = fun q => y₂ (0, q) :=
          funext fun q => hy (0, q) rfl
        simp [h0]
      · have hL : (fun q => y₁ (Fin.last C.length, q)) = fun q => y₂ (Fin.last C.length, q) :=
          funext fun q => hy (Fin.last C.length, q) rfl
        simp [hL]
    · have h1 : (fun q => y₁ (k.succ, q)) = fun q => y₂ (k.succ, q) :=
        funext fun q => hy (k.succ, q) (Or.inr rfl)
      have h0 : (fun q => y₁ (k.castSucc, q)) = fun q => y₂ (k.castSucc, q) :=
        funext fun q => hy (k.castSucc, q) (Or.inl rfl)
      simp [h1, h0]

/-- **Circuit-to-hypergraph contraction equivalence (`main.tex:432–434`)**: contracting
`circuitToHyperTensorNetwork C ψ_in y_out` yields the exact circuit output amplitude
`(Circuit.eval C ψ_in).ofLp y_out`. -/
theorem contraction_circuitToHyperTensorNetwork {n : ℕ} (C : Circuit n) (ψ_in : Qubits n)
    (y_out : Fin n → Bool) :
    (circuitToHyperTensorNetwork C ψ_in y_out).contraction Empty.elim =
      (Circuit.eval C ψ_in).ofLp y_out := by
  induction C generalizing ψ_in with
  | nil =>
    dsimp only [HyperTensorNetwork.contraction]
    let e : (Fin (List.length ([] : Circuit n) + 1) × Fin n → Bool) ≃ (Fin n → Bool) :=
      ⟨fun y q => y (0, q), fun b p => b p.2,
        fun y => by funext ⟨k, q⟩; fin_cases k; rfl, fun b => rfl⟩
    have : IsEmpty (Fin ([] : Circuit n).length) := by
      simp only [List.length_nil]
      infer_instance
    have hsum :
        (∑ y : Fin (([] : Circuit n).length + 1) × Fin n → Bool,
          ∏ f : CircuitNode ([] : Circuit n).length,
            (circuitToHyperTensorNetwork ([] : Circuit n) ψ_in y_out).tensor f Empty.elim y) =
        ∑ b : Fin n → Bool, (if b = y_out then (1 : ℂ) else 0) * ψ_in.ofLp b := by
      refine Fintype.sum_equiv e _ _ fun y => ?_
      dsimp only [circuitToHyperTensorNetwork, CircuitNode]
      rw [Fintype.prod_sum_type, Fintype.prod_bool, Fintype.prod_empty, mul_one]
      rfl
    have hbase : (∑ b : Fin n → Bool,
        (if b = y_out then (1 : ℂ) else 0) * ψ_in.ofLp b) = ψ_in.ofLp y_out := by
      simp
    have heval : Circuit.eval ([] : Circuit n) ψ_in = ψ_in := by
      simp [Circuit.eval, Circuit.matrix_nil]
    calc
      (∑ y : Fin (([] : Circuit n).length + 1) × Fin n → Bool,
          ∏ f : CircuitNode ([] : Circuit n).length,
            (circuitToHyperTensorNetwork ([] : Circuit n) ψ_in y_out).tensor f Empty.elim y)
        = ∑ b : Fin n → Bool, (if b = y_out then (1 : ℂ) else 0) * ψ_in.ofLp b := hsum
      _ = (Circuit.eval ([] : Circuit n) ψ_in).ofLp y_out := by rw [hbase, heval]
  | cons g C ih =>
    have hih := ih (g.eval ψ_in)
    dsimp only [HyperTensorNetwork.contraction]
    let e : (Fin ((g :: C).length + 1) × Fin n → Bool) ≃
        (Fin n → Bool) × (Fin (C.length + 1) × Fin n → Bool) :=
      ⟨fun y => (fun q => y (0, q), fun p => y (p.1.succ, p.2)),
       fun p ⟨k, q⟩ => Fin.cases p.1 (fun k' => fun q' => p.2 (k', q')) k q,
       fun y => by
         funext ⟨k, q⟩
         refine Fin.cases ?_ ?_ k
         · rfl
         · intro k'; rfl,
       fun p => by
         ext q
         · rfl
         · rfl⟩
    have hsum : (∑ y : Fin ((g :: C).length + 1) × Fin n → Bool,
          ∏ f : CircuitNode (g :: C).length,
            (circuitToHyperTensorNetwork (g :: C) ψ_in y_out).tensor f Empty.elim y) =
        ∑ p : (Fin n → Bool) × (Fin (C.length + 1) × Fin n → Bool),
          (if (fun q => p.2 (Fin.last C.length, q)) = y_out then (1 : ℂ) else 0) *
            (ψ_in.ofLp p.1 * ((g.matrix : Matrix _ _ ℂ) (fun q => p.2 (0, q)) p.1) *
              ∏ k : Fin C.length, ((C[k].matrix : Matrix _ _ ℂ)
                (fun q => p.2 (k.succ, q)) (fun q => p.2 (k.castSucc, q)))) := by
      refine Fintype.sum_equiv e _ _ fun y => ?_
      dsimp only [circuitToHyperTensorNetwork, CircuitNode]
      rw [Fintype.prod_sum_type, Fintype.prod_bool]
      have hfin : (∏ k : Fin (g :: C).length,
            ((g :: C)[k].matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
              (fun q => y (k.succ, q)) (fun q => y (k.castSucc, q))) =
          ((g.matrix : Matrix _ _ ℂ) (fun q => y (1, q)) (fun q => y (0, q))) *
            ∏ k : Fin C.length, ((C[k].matrix : Matrix _ _ ℂ)
              (fun q => y (k.succ.succ, q)) (fun q => y (k.castSucc.succ, q))) := by
        let equivFin : Fin (g :: C).length ≃ Fin (C.length + 1) := finCongr List.length_cons
        have hpe := Fintype.prod_equiv equivFin
          (fun k : Fin (g :: C).length =>
            ((g :: C)[k].matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
              (fun q => y (k.succ, q)) (fun q => y (k.castSucc, q)))
          (fun k : Fin (C.length + 1) =>
            (((g :: C)[k.1]'(by simp [k.2])).matrix : Matrix _ _ ℂ)
              (fun q => y (⟨k.1 + 1, by simp only [List.length_cons]; omega⟩, q))
              (fun q => y (⟨k.1, by simp only [List.length_cons]; omega⟩, q)))
          (fun k => rfl)
        rw [hpe, Fin.prod_univ_succ]
        rfl
      have hlast : (Fin.last (g :: C).length : Fin ((g :: C).length + 1)) =
          Fin.succ (Fin.last C.length) := Fin.ext rfl
      rw [hfin, hlast]
      dsimp [e]
      ring
    rw [hsum, Fintype.sum_prod_type, Finset.sum_comm]
    have hinner : (∑ zT : Fin (C.length + 1) × Fin n → Bool, ∑ z0 : Fin n → Bool,
        (if (fun q => zT (Fin.last C.length, q)) = y_out then (1 : ℂ) else 0) *
          (ψ_in.ofLp z0 * ((g.matrix : Matrix _ _ ℂ) (fun q => zT (0, q)) z0) *
            ∏ k : Fin C.length, ((C[k].matrix : Matrix _ _ ℂ)
              (fun q => zT (k.succ, q)) (fun q => zT (k.castSucc, q))))) =
        (circuitToHyperTensorNetwork C (g.eval ψ_in) y_out).contraction Empty.elim := by
      dsimp only [HyperTensorNetwork.contraction, circuitToHyperTensorNetwork]
      refine Finset.sum_congr rfl fun zT _ => ?_
      have hfactor : (∑ z0 : Fin n → Bool,
          (if (fun q => zT (Fin.last C.length, q)) = y_out then (1 : ℂ) else 0) *
            (ψ_in.ofLp z0 * ((g.matrix : Matrix _ _ ℂ) (fun q => zT (0, q)) z0) *
              ∏ k : Fin C.length, ((C[k].matrix : Matrix _ _ ℂ)
                (fun q => zT (k.succ, q)) (fun q => zT (k.castSucc, q))))) =
          (if (fun q => zT (Fin.last C.length, q)) = y_out then (1 : ℂ) else 0) *
            (∑ z0 : Fin n → Bool,
              ((g.matrix : Matrix _ _ ℂ) (fun q => zT (0, q)) z0) * ψ_in.ofLp z0) *
            ∏ k : Fin C.length, ((C[k].matrix : Matrix _ _ ℂ)
              (fun q => zT (k.succ, q)) (fun q => zT (k.castSucc, q))) := by
        symm
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun z0 _ => ?_
        ring
      have heval : (∑ z0 : Fin n → Bool,
          ((g.matrix : Matrix _ _ ℂ) (fun q => zT (0, q)) z0) * ψ_in.ofLp z0) =
          (g.eval ψ_in).ofLp (fun q => zT (0, q)) := by
        simp [PlacedGate.eval, unitaryEquiv_apply, mulVec, dotProduct]
      rw [hfactor, heval]
      simp only [CircuitNode, Fintype.prod_sum_type, Fintype.prod_bool]
    rw [hinner, hih, Circuit.eval_cons]

private theorem placeTwo_zz_apply (γ : ℝ) (u v : Fin 2 → Bool) :
    ((placeTwo (zzGate γ) (0 : Fin 2) 1 (by decide)).matrix :
        Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) u v =
      if v 0 = u 0 ∧ v 1 = u 1 then zzReducedTensor γ (v 0) (v 1) else 0 := by
  rw [placeTwo_zz_matrix_finTwo, submatrix_apply, finTwoArrowEquiv_apply, piFinTwoEquiv]
  dsimp only
  rw [zzMatrix_fourIndex_eq]
  by_cases h : v 0 = u 0 ∧ v 1 = u 1
  · simp only [h.1, h.2, and_self, ↓reduceIte]
  · have hu : ¬(u 0 = v 0 ∧ u 1 = v 1) := fun hx => h ⟨hx.1.symm, hx.2.symm⟩
    simp only [eq_false h, eq_false hu, ↓reduceIte]

/-- **End-to-end gate merging + diagonal `ZZ` tensor reduction (`sec:zzgate`, `sec:diagonal_gates`,
`main.tex:296–375`)**: rewriting `qaoaBlockUnoptimized γ β` via Eq. `(4)` and compiling to a
closed hypergraph tensor network allows `elimDiagTwoQubit` to eliminate the 4-index `ZZ(γ)` gate
tensor in favor of the 2-index tensor `zzReducedTensor γ`, shrinking contracted indices from `8`
to `6` while preserving exact output amplitudes. -/
theorem qaoa_twoQubit_zz_diagonal_amplitude_eq (γ β : ℝ) (ψ_in : Qubits 2)
    (y_out : Fin 2 → Bool) :
    let len := (qaoaBlockOptimized γ β).length
    let hpos : 0 < len := by simp [len]
    let k0 : Fin len := ⟨0, hpos⟩
    let i₀ : Fin (len + 1) × Fin 2 := (k0.castSucc, 0)
    let i₁ : Fin (len + 1) × Fin 2 := (k0.castSucc, 1)
    let j₀ : Fin (len + 1) × Fin 2 := (k0.succ, 0)
    let j₁ : Fin (len + 1) × Fin 2 := (k0.succ, 1)
    let N := circuitToHyperTensorNetwork (qaoaBlockOptimized γ β) ψ_in y_out
    let N_diag := N.elimDiagTwoQubit (.inr k0) i₀ i₁ j₀ j₁
      (fun h => (Fin.castSucc_lt_succ (i := k0)).ne (congrArg Prod.fst h))
      (fun h => (Fin.castSucc_lt_succ (i := k0)).ne (congrArg Prod.fst h))
      (fun h => (Fin.castSucc_lt_succ (i := k0)).ne (congrArg Prod.fst h))
      (fun h => (Fin.castSucc_lt_succ (i := k0)).ne (congrArg Prod.fst h))
      (fun h => absurd (congrArg Prod.snd h) (show (0 : Fin 2) ≠ 1 from by decide))
      (zzReducedTensor γ)
    Fintype.card {k : Fin (len + 1) × Fin 2 // k ≠ j₀ ∧ k ≠ j₁} = 6 ∧
    N_diag.contraction Empty.elim = ((qaoaBlockUnoptimized γ β).eval ψ_in).ofLp y_out := by
  intro len hpos k0 i₀ i₁ j₀ j₁ N N_diag
  have hlen : len = 3 := qaoaBlockOptimized_length γ β
  have hcard : Fintype.card {k : Fin (len + 1) × Fin 2 // k ≠ j₀ ∧ k ≠ j₁} = 6 := by
    have hc := HyperTensorNetwork.card_elimDiagTwoQubit (C := Fin (len + 1) × Fin 2)
      (j₀ := j₀) (j₁ := j₁)
      (fun h => absurd (congrArg Prod.snd h) (show (0 : Fin 2) ≠ 1 from by decide))
    simp only [Fintype.card_prod, Fintype.card_fin, hlen] at hc
    omega
  have hdiag : ∀ (x : Empty → Bool) (y : Fin (len + 1) × Fin 2 → Bool),
      N.tensor (.inr k0) x y =
        if y i₀ = y j₀ ∧ y i₁ = y j₁ then zzReducedTensor γ (y i₀) (y i₁) else 0 := by
    intro x y
    change ((qaoaBlockOptimized γ β)[↑k0].matrix : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
        (fun q => y (k0.succ, q)) (fun q => y (k0.castSucc, q)) =
      if y i₀ = y j₀ ∧ y i₁ = y j₁ then zzReducedTensor γ (y i₀) (y i₁) else 0
    have hgate := congrArg
      (fun g : PlacedGate 2 => (g.matrix : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
        (fun q => y (k0.succ, q)) (fun q => y (k0.castSucc, q)))
      (qaoaBlockOptimized_getElem_zero γ β hpos)
    exact hgate.trans (placeTwo_zz_apply γ _ _)
  refine ⟨hcard, ?_⟩
  rw [HyperTensorNetwork.contraction_elimDiagTwoQubit N (.inr k0) i₀ i₁ j₀ j₁
    _ _ _ _ _ (zzReducedTensor γ) hdiag Empty.elim,
    contraction_circuitToHyperTensorNetwork, ← eq4_twoQubitCircuit_eval]

/-- Joint non-vacuity witness on non-degenerate `K_3` MaxCut, causal lightcone pruning on `n = 3`
qubits, and 2-qubit Eq. `(4)` + diagonal `ZZ(γ)` tensor elimination with `(γ, β) = (π/4, π/8)`. -/
theorem nonvacuity_qaoa_circuit_and_tensor_network :
    let G : SimpleGraph (Fin 3) := ⊤
    let x : Fin 3 → Bool := fun i => decide (i = 0)
    cutSize G x = 2 ∧
    SupportsOn {0, 1} (edgeCutTerm (n := 3) s(0, 1)) ∧
    expectation (edgeCutTerm (n := 3) s(0, 1))
      (Circuit.eval [placeOne (rxGate (Real.pi / 8)) (2 : Fin 3)]
        (productState fun _ b => if b then 0 else 1)) =
      expectation (edgeCutTerm (n := 3) s(0, 1))
        (productState fun _ b => if b then 0 else 1) ∧
    (circuitToHyperTensorNetwork (qaoaBlockOptimized (Real.pi / 4) (Real.pi / 8))
      (ketPlus 2) (fun _ => false)).contraction Empty.elim =
      ((qaoaBlockUnoptimized (Real.pi / 4) (Real.pi / 8)).eval (ketPlus 2)).ofLp
        (fun _ => false) := by
  intro G x
  have hcut : cutSize G x = 2 := by
    have he : G.edgeFinset = {s(0, 1), s(0, 2), s(1, 2)} := by
      ext e
      induction e using Sym2.ind with
      | _ a b => fin_cases a <;> fin_cases b <;> simp [G]
    rw [cutSize_eq_card_filter, he]
    decide
  have hsup : SupportsOn {0, 1} (edgeCutTerm (n := 3) s(0, 1)) :=
    supportsOn_edgeCutTerm 0 1
  have hdisj : ∀ i, (placeOne (rxGate (Real.pi / 8)) (2 : Fin 3)).wires i ∉
      ({0, 1} : Finset (Fin 3)) := by
    intro i
    rw [placeOne_wires]
    decide
  have hlc : lightconeCircuit {0, 1} [placeOne (rxGate (Real.pi / 8)) (2 : Fin 3)] = [] :=
    lightconeCircuit_singleton_of_disjoint {0, 1} _ hdisj
  have hexp :
      expectation (edgeCutTerm (n := 3) s(0, 1))
        (Circuit.eval [placeOne (rxGate (Real.pi / 8)) (2 : Fin 3)]
          (productState fun _ b => if b then 0 else 1)) =
        expectation (edgeCutTerm (n := 3) s(0, 1))
          (productState fun _ b => if b then 0 else 1) := by
    rw [expectation_lightconeCircuit_eq {0, 1} _ hsup, hlc]
    simp [Circuit.eval, Circuit.matrix_nil]
  have hcontr :
      (circuitToHyperTensorNetwork (qaoaBlockOptimized (Real.pi / 4) (Real.pi / 8))
        (ketPlus 2) (fun _ => false)).contraction Empty.elim =
        ((qaoaBlockUnoptimized (Real.pi / 4) (Real.pi / 8)).eval (ketPlus 2)).ofLp
          (fun _ => false) := by
    rw [contraction_circuitToHyperTensorNetwork, ← eq4_twoQubitCircuit_eval]
  exact ⟨hcut, hsup, hexp, hcontr⟩

end Papers.arxiv_2106_15740
