module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Mukherjee, "A Grover search-based
   algorithm for the list coloring problem", arXiv:2108.09061, https://arxiv.org/abs/2108.09061,
   DOI: https://doi.org/10.1109/TQE.2022.3151137. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2108_09061.OracleReduction
public import Papers.arxiv_2108_09061.RestrictedGrover

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full List Coloring Oracle (Algorithm 2) and Quantum List Coloring Algorithm (Theorem 2)

This module formalizes Section 3 (Setup, Initialization `eq:init-A`, Full Oracle `algo:oraclefull`,
Diffusion), Theorem 2 (`thm:qListColoring`, `main.tex:95-98`), and the classical preprocessing
reductions in Section 5 (`main.tex:509`) of Sayan Mukherjee's *"A Grover search-based algorithm
for the list coloring problem"* (`arXiv:2108.09061`).

## Main definitions

* `Papers.arxiv_2108_09061.prefixSum`, `vertexWireEmb`, `vertexBitsEquiv`: partitioning the
  `∑_{v ∈ V} j_v` vertex qubits into pairwise disjoint blocks of size `j_v`.
* `Papers.arxiv_2108_09061.encodedListSpace`, `vertexInitCircuit`, `vertexInitUnitary`:
  product-register initialization `A = ⊗_{v ∈ V} U_v` (`eq:init-A`, `main.tex:204-212`).
* `Papers.arxiv_2108_09061.fullColoringOracle`: Algorithm 2 (`algo:oraclefull`,
  `main.tex:304-318`) combining per-edge `oracleReduction` circuits `O_{u,v}`, an `m`-controlled
  NOT onto `q*`, and uncomputation of all `m` edge qubits.
* `Papers.arxiv_2108_09061.listColoringCircuit`: the complete `(∑_{v ∈ V} j_v + m + 1)`-qubit
  quantum list coloring Grover circuit.
* `Papers.arxiv_2108_09061.IsValidListColoring`: proper coloring `c : V → ℕ` respecting `L`.

## Main results

* `preparesUniformOn_vertexInitUnitary`: `A = ⊗_{v ∈ V} U_v` prepares the uniform superposition
  `⊗_{v ∈ V} χ_v` over `∏_{v ∈ V} L_v`.
* `fullColoringOracle_isPhaseOracleOn`: Algorithm 2 marks valid list colorings with phase `-1`
  and uncomputes all `m` edge ancillas back to `|0⟩_m`.
* `thm_qListColoring`: **Theorem 2 (`thm:qListColoring`, `main.tex:95-98`)** — for any finite
  graph `G` on `n` vertices and `m` edges and positive-integer color lists `L_v ⊆ ℕ_{>0}`
  admitting a valid list coloring, using `j_v = ⌈log₂ max L_v⌉` qubits per vertex (`c ↦ c - 1`),
  there exists a `(∑_{v ∈ V} ⌈log₂ max L_v⌉ + m + 1)`-qubit circuit making
  `r ≤ (π/4) ∏_{v ∈ V} (max L_v)^{1/2}` oracle queries that returns a valid list coloring with
  probability `≥ max(|S'|/|S|, 1 - |S'|/|S|) ≥ 1/2` and zero probability outside `∏_{v ∈ V} L_v`.
* `thm_qListColoring_unknown_count`: unknown-count BBHT companion without knowledge of `|S'|`.
* `thm_qListColoring_unshifted` and `unshifted_clog_max_insufficient`: `0`-indexed / unshifted
  binary encoding using `⌈log₂(max L_v + 1)⌉` qubits per vertex, plus concrete witness showing why
  `⌈log₂ max L_v⌉` is insufficient when `0 ∈ L_v` (`L_v = {0, 1, 2, 3, 4}`) or under unshifted
  binary at powers of `2` (`L_v = {1, 2, 3, 4}`).
* `hasListColoring_iff_erase_singleton` and `hasListColoring_map_iff`: Section 5 classical
  reductions (`main.tex:509`).
-/

public section

namespace Papers.arxiv_2108_09061

open Cslib.Quantum Finset Matrix Real

/-! ### List coloring definitions -/

/-- A function `c : V → ℕ` is a valid `L`-list coloring of `G` if `c v ∈ L v` for all `v` and
adjacent vertices receive distinct colors (`main.tex:76`). -/
def IsValidListColoring {V : Type*} (G : SimpleGraph V) (L : V → Finset ℕ) (c : V → ℕ) : Prop :=
  (∀ v : V, c v ∈ L v) ∧ ∀ {u v : V}, G.Adj u v → c u ≠ c v

theorem exists_isValidListColoring_iff {V : Type*} (G : SimpleGraph V) (L : V → Finset ℕ) :
    (∃ c : V → ℕ, IsValidListColoring G L c) ↔ ∃ c : G.Coloring ℕ, ∀ v : V, c v ∈ L v := by
  constructor
  · rintro ⟨c, hmem, hadj⟩
    exact ⟨SimpleGraph.Coloring.mk c (fun h => hadj h), hmem⟩
  · rintro ⟨c, hmem⟩
    exact ⟨c, hmem, fun {_ _} h => c.valid h⟩

/-! ### Prefix-sum qubit allocation and disjoint vertex wire blocks (Section 3.1) -/

/-- Prefix sum `∑_{i < k} j i` giving the starting wire index of vertex `k`. -/
def prefixSum {n : ℕ} (j : Fin n → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if hk : k < n then prefixSum j k + j ⟨k, hk⟩ else prefixSum j k

@[simp]
theorem prefixSum_zero {n : ℕ} (j : Fin n → ℕ) : prefixSum j 0 = 0 := by
  rfl

theorem prefixSum_succ_of_lt {n : ℕ} (j : Fin n → ℕ) {k : ℕ} (hk : k < n) :
    prefixSum j (k + 1) = prefixSum j k + j ⟨k, hk⟩ := by
  simp [prefixSum, hk]

theorem prefixSum_mono {n : ℕ} (j : Fin n → ℕ) {a b : ℕ} (hab : a ≤ b) :
    prefixSum j a ≤ prefixSum j b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    exact le_rfl
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have hle : a ≤ b := by omega
      have hstep : prefixSum j b ≤ prefixSum j (b + 1) := by
        simp only [prefixSum]
        split_ifs <;> omega
      exact le_trans (ih hle) hstep

theorem prefixSum_eq_sum {n : ℕ} (j : Fin n → ℕ) : prefixSum j n = ∑ i : Fin n, j i := by
  have haux : ∀ k : ℕ, k ≤ n →
      prefixSum j k = ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), j i := by
    intro k hk
    induction k with
    | zero =>
      simp
    | succ k ih =>
      rw [prefixSum_succ_of_lt j (by omega), ih (by omega)]
      have hset :
          (Finset.univ.filter fun i : Fin n => i.val < k + 1) =
            insert ⟨k, by omega⟩ (Finset.univ.filter fun i : Fin n => i.val < k) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      rw [hset, Finset.sum_insert (by simp), add_comm]
  rw [haux n le_rfl]
  congr 1
  ext i
  simp

/-- Embedding of vertex `i`'s `j i` qubits into the `∑_v j_v`-qubit vertex register. -/
def vertexWireEmb {n : ℕ} (j : Fin n → ℕ) (i : Fin n) : Fin (j i) ↪ Fin (prefixSum j n) where
  toFun t :=
    ⟨prefixSum j i.val + t.val, by
      have h1 : prefixSum j (i.val + 1) ≤ prefixSum j n := prefixSum_mono j i.isLt
      rw [prefixSum_succ_of_lt j i.isLt] at h1
      have hji : j ⟨i.val, i.isLt⟩ = j i := rfl
      rw [hji] at h1
      omega⟩
  inj' t₁ t₂ h := Fin.ext (by
    have hv := congrArg Fin.val h
    dsimp at hv
    omega)

@[simp]
theorem vertexWireEmb_val {n : ℕ} (j : Fin n → ℕ) (i : Fin n) (t : Fin (j i)) :
    (vertexWireEmb j i t).val = prefixSum j i.val + t.val := by
  rfl

/-- Distinct vertices occupy pairwise disjoint blocks of wires. -/
theorem vertexWireEmb_disjoint {n : ℕ} (j : Fin n → ℕ) {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂)
    (t₁ : Fin (j i₁)) (t₂ : Fin (j i₂)) :
    vertexWireEmb j i₁ t₁ ≠ vertexWireEmb j i₂ t₂ := by
  intro heq
  have hv := congrArg Fin.val heq
  simp only [vertexWireEmb_val] at hv
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hmono : prefixSum j (i₁.val + 1) ≤ prefixSum j i₂.val := prefixSum_mono j hlt
    rw [prefixSum_succ_of_lt j i₁.isLt] at hmono
    have hji : j ⟨i₁.val, i₁.isLt⟩ = j i₁ := rfl
    rw [hji] at hmono
    omega
  · have hmono : prefixSum j (i₂.val + 1) ≤ prefixSum j i₁.val := prefixSum_mono j hgt
    rw [prefixSum_succ_of_lt j i₂.isLt] at hmono
    have hji : j ⟨i₂.val, i₂.isLt⟩ = j i₂ := rfl
    rw [hji] at hmono
    omega

private theorem locateVertex_exists {n : ℕ} (j : Fin n → ℕ) (k : Fin (prefixSum j n)) :
    ∃ m : ℕ, k.val < prefixSum j (m + 1) := by
  have hk := k.isLt
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hk
  · refine ⟨n - 1, ?_⟩
    rwa [Nat.sub_add_cancel hn]

/-- Locate the unique vertex index `i` and local offset `t : Fin (j i)` owning wire `k`. -/
private def locateVertex {n : ℕ} (j : Fin n → ℕ) (k : Fin (prefixSum j n)) :
    Σ i : Fin n, Fin (j i) :=
  let hex := locateVertex_exists j k
  let m := Nat.find hex
  have hm_lt : k.val < prefixSum j (m + 1) := Nat.find_spec hex
  have hm_ge : prefixSum j m ≤ k.val := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · simp [h0]
    · have hmin := Nat.find_min hex (show m - 1 < m by omega)
      rw [Nat.sub_add_cancel hpos] at hmin
      omega
  have hm_n : m < n := by
    by_contra hge
    have h1 : prefixSum j (m + 1) = prefixSum j m := by
      simp [prefixSum, hge]
    omega
  have hm_eq : prefixSum j (m + 1) = prefixSum j m + j ⟨m, hm_n⟩ :=
    prefixSum_succ_of_lt j hm_n
  ⟨⟨m, hm_n⟩, ⟨k.val - prefixSum j m, by omega⟩⟩

private theorem vertexWireEmb_locateVertex {n : ℕ} (j : Fin n → ℕ) (k : Fin (prefixSum j n)) :
    vertexWireEmb j (locateVertex j k).1 (locateVertex j k).2 = k := by
  ext
  rw [vertexWireEmb_val]
  dsimp only [locateVertex]
  have hm_ge : prefixSum j (Nat.find (locateVertex_exists j k)) ≤ k.val := by
    set m := Nat.find (locateVertex_exists j k)
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · simp [h0]
    · have hmin := Nat.find_min (locateVertex_exists j k) (show m - 1 < m by omega)
      rw [Nat.sub_add_cancel hpos] at hmin
      omega
  omega

/-- Canonical equivalence splitting the `∑_v j_v`-qubit vertex register into per-vertex bit
strings `∀ i : Fin n, Fin (j i) → Bool`. -/
def vertexBitsEquiv {n : ℕ} (j : Fin n → ℕ) :
    (Fin (prefixSum j n) → Bool) ≃ (∀ i : Fin n, Fin (j i) → Bool) where
  toFun x i t := x (vertexWireEmb j i t)
  invFun f k := f (locateVertex j k).1 (locateVertex j k).2
  left_inv x := by
    funext k
    simp only [vertexWireEmb_locateVertex]
  right_inv f := by
    funext i t
    dsimp only
    have hloc := vertexWireEmb_locateVertex j (vertexWireEmb j i t)
    generalize locateVertex j (vertexWireEmb j i t) = loc at hloc ⊢
    rcases loc with ⟨i', t'⟩
    dsimp only at hloc ⊢
    have hi : i' = i := by
      by_contra hne
      exact vertexWireEmb_disjoint j hne t' t hloc
    subst hi
    have ht : t' = t := (vertexWireEmb j i').injective hloc
    subst ht
    rfl

theorem vertexBitsEquiv_apply {n : ℕ} (j : Fin n → ℕ) (x : Fin (prefixSum j n) → Bool)
    (i : Fin n) (t : Fin (j i)) :
    vertexBitsEquiv j x i t = x (vertexWireEmb j i t) := by
  rfl

/-- The encoded search subspace `S ⊆ {0, 1}^{∑ j_v}` consisting of bit strings whose per-vertex
slice lies in `enc i` for every vertex `i`. -/
def encodedListSpace {n : ℕ} (j : Fin n → ℕ) (enc : ∀ i : Fin n, Finset (Fin (j i) → Bool)) :
    Finset (Fin (prefixSum j n) → Bool) :=
  Finset.univ.filter fun x => ∀ i : Fin n, vertexBitsEquiv j x i ∈ enc i

theorem mem_encodedListSpace_iff {n : ℕ} {j : Fin n → ℕ}
    {enc : ∀ i : Fin n, Finset (Fin (j i) → Bool)} {x : Fin (prefixSum j n) → Bool} :
    x ∈ encodedListSpace j enc ↔ ∀ i : Fin n, vertexBitsEquiv j x i ∈ enc i := by
  simp [encodedListSpace]

/-- The cardinality of the encoded search subspace is `∏_i |enc i|`. -/
theorem card_encodedListSpace {n : ℕ} (j : Fin n → ℕ)
    (enc : ∀ i : Fin n, Finset (Fin (j i) → Bool)) :
    (encodedListSpace j enc).card = ∏ i : Fin n, (enc i).card := by
  have hbij :
      (encodedListSpace j enc).card = (Fintype.piFinset enc).card := by
    refine Finset.card_bij (fun x _ => vertexBitsEquiv j x) ?_ ?_ ?_
    · intro x hx
      exact Fintype.mem_piFinset.mpr (mem_encodedListSpace_iff.mp hx)
    · intro x₁ _ x₂ _ h
      exact (vertexBitsEquiv j).injective h
    · intro f hf
      refine ⟨(vertexBitsEquiv j).symm f, ?_, (vertexBitsEquiv j).apply_symm_apply f⟩
      rw [mem_encodedListSpace_iff, (vertexBitsEquiv j).apply_symm_apply]
      exact Fintype.mem_piFinset.mp hf
  rw [hbij, Fintype.card_piFinset]

/-! ### Tensor-product initialization operator `A = ⊗_v U_v` (`eq:init-A`, `main.tex:204-212`) -/

/-- The circuit placing each vertex's Gram-Schmidt unitary `U i` on its disjoint qubit block
`vertexWireEmb j i`. -/
noncomputable def vertexInitCircuit {n : ℕ} (j : Fin n → ℕ) (U : ∀ i : Fin n, Gate (j i)) :
    Circuit (prefixSum j n) :=
  (List.finRange n).map fun i => PlacedGate.mk (j i) (U i) (vertexWireEmb j i)

/-- The product initialization unitary `A = ⊗_{v ∈ V} U_v` on the `∑_v j_v`-qubit vertex
register (`main.tex:204`). -/
noncomputable def vertexInitUnitary {n : ℕ} (j : Fin n → ℕ) (U : ∀ i : Fin n, Gate (j i)) :
    Gate (prefixSum j n) :=
  Circuit.matrix (vertexInitCircuit j U)

/-- **Product-register state preparation (`eq:init-A`, `main.tex:204-212`)**: if each `U i`
prepares `uniformSuperposition (enc i)`, then `vertexInitUnitary j U` prepares
`uniformSuperposition (encodedListSpace j enc)`. -/
theorem preparesUniformOn_vertexInitUnitary {n : ℕ} (j : Fin n → ℕ)
    (enc : ∀ i : Fin n, Finset (Fin (j i) → Bool))
    (U : ∀ i : Fin n, Gate (j i))
    (hU : ∀ i : Fin n, PreparesUniformOn (enc i) (U i)) :
    PreparesUniformOn (encodedListSpace j enc) (vertexInitUnitary j U) := by
  -- Prove by induction on `k ≤ n` that applying the first `k` gates to `|0⟩` produces the
  -- product state with `(U i)_{x_i, 0}` on `i < k` and `[x_i = 0]` on `i ≥ k`.
  have hprefix (k : ℕ) (hk : k ≤ n) :
      Circuit.eval ((vertexInitCircuit j U).take k) (ket (zeroBits (prefixSum j n))) =
        ∑ x : Fin (prefixSum j n) → Bool,
          (∏ i : Fin n,
            if i.val < k then (U i : Matrix _ _ ℂ) (vertexBitsEquiv j x i) (zeroBits (j i))
            else if vertexBitsEquiv j x i = zeroBits (j i) then 1 else 0) • ket x := by
    induction k with
    | zero =>
      simp only [List.take_zero, Circuit.eval_nil, Nat.not_lt_zero, ↓reduceIte]
      ext w
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, ket_apply,
        smul_eq_mul]
      rw [Finset.sum_eq_single w]
      · simp only [↓reduceIte, mul_one]
        have hall0 (i : Fin n) :
            vertexBitsEquiv j (zeroBits (prefixSum j n)) i = zeroBits (j i) := rfl
        by_cases hw : w = zeroBits (prefixSum j n)
        · subst hw
          simp [hall0]
        · have hex : ∃ i : Fin n, vertexBitsEquiv j w i ≠ zeroBits (j i) := by
            by_contra hall
            push Not at hall
            apply hw
            apply (vertexBitsEquiv j).injective
            funext i
            rw [hall0 i]
            exact hall i
          obtain ⟨i₀, hi₀⟩ := hex
          simp only [hw, ↓reduceIte]
          symm
          exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
      · intro x _ hx
        simp [Ne.symm hx]
      · simp
    | succ k ih =>
      have hklt : k < n := by omega
      have htake : (vertexInitCircuit j U).take (k + 1) =
          (vertexInitCircuit j U).take k ++
            [PlacedGate.mk (j ⟨k, hklt⟩) (U ⟨k, hklt⟩) (vertexWireEmb j ⟨k, hklt⟩)] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp [vertexInitCircuit, hklt])]
        simp only [vertexInitCircuit, Option.toList_some, List.getElem_map]
        have hfr : (List.finRange n)[k]'(by simp [hklt]) = ⟨k, hklt⟩ := List.getElem_finRange _
        rw [hfr]
      rw [htake, Circuit.eval_append, ih (by omega), Circuit.eval_cons, Circuit.eval_nil]
      set idx : Fin n := ⟨k, hklt⟩
      -- Apply the single placed gate `U idx` to the sum over `x`.
      ext w
      simp only [map_sum, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
        Pi.smul_apply, PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, ket_apply,
        smul_eq_mul]
      have hagree (x : Fin (prefixSum j n) → Bool) :
          (∀ r, (¬∃ t : Fin (j idx), vertexWireEmb j idx t = r) → w r = x r) ↔
            ∀ i : Fin n, i ≠ idx → vertexBitsEquiv j w i = vertexBitsEquiv j x i := by
        constructor
        · intro h i hi
          funext t
          have hne : ¬∃ t' : Fin (j idx), vertexWireEmb j idx t' = vertexWireEmb j i t := by
            rintro ⟨t', ht'⟩
            exact vertexWireEmb_disjoint j hi.symm t' t ht'
          exact h (vertexWireEmb j i t) hne
        · intro h r hr
          have hloc := vertexWireEmb_locateVertex j r
          set loc := locateVertex j r
          have hne : loc.1 ≠ idx := by
            intro heq
            rcases loc with ⟨a, b⟩
            dsimp only at heq hloc
            subst heq
            exact hr ⟨b, hloc⟩
          have hbit := congrFun (h loc.1 hne) loc.2
          simpa only [vertexBitsEquiv_apply, hloc] using hbit
      -- Define `w₀` agreeing with `w` off `idx` and `0` on `idx`.
      let w₀ : Fin (prefixSum j n) → Bool :=
        (vertexBitsEquiv j).symm fun i =>
          if hi : i = idx then hi ▸ zeroBits (j idx) else vertexBitsEquiv j w i
      have hw₀_eq (i : Fin n) :
          vertexBitsEquiv j w₀ i =
            if hi : i = idx then hi ▸ zeroBits (j idx) else vertexBitsEquiv j w i := by
        have := congrFun ((vertexBitsEquiv j).apply_symm_apply
          (fun i => if hi : i = idx then hi ▸ zeroBits (j idx) else vertexBitsEquiv j w i)) i
        exact this
      -- On the LHS, only `x = w₀` can give a nonzero term!
      rw [Finset.sum_eq_single w₀]
      · have hagree0 : ∀ i : Fin n, i ≠ idx → vertexBitsEquiv j w i = vertexBitsEquiv j w₀ i := by
          intro i hi
          rw [hw₀_eq i, dite_eq_right hi]
        have hcomp_w : w ∘ vertexWireEmb j idx = vertexBitsEquiv j w idx := rfl
        have hcomp_w0 : w₀ ∘ vertexWireEmb j idx = zeroBits (j idx) := by
          funext t
          change vertexBitsEquiv j w₀ idx t = zeroBits (j idx) t
          rw [hw₀_eq idx, dite_eq_left rfl]
        rw [if_congr (hagree w₀) rfl rfl, ite_eq_left hagree0, hcomp_w, hcomp_w0]
        -- On the RHS, only `x = w` contributes.
        rw [Finset.sum_eq_single w]
        · simp only [↓reduceIte, mul_one]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx)]
          have hidx_lt : idx.val < k + 1 := by simp [idx]
          have hidx_nlt : ¬ (idx.val < k) := by simp [idx]
          have hw0_idx : vertexBitsEquiv j w₀ idx = zeroBits (j idx) := by
            rw [hw₀_eq idx, dite_eq_left rfl]
          simp only [hidx_lt, hidx_nlt, hw0_idx, ↓reduceIte, one_mul]
          rw [mul_comm]
          congr 1
          refine Finset.prod_congr rfl fun i hi => ?_
          have hne : i ≠ idx := (Finset.mem_erase.mp hi).1
          have hval_ne : i.val ≠ k := fun hv => hne (Fin.ext hv)
          have hlt_iff : i.val < k ↔ i.val < k + 1 := by omega
          rw [hw₀_eq i, dite_eq_right hne, if_congr hlt_iff rfl rfl]
        · intro x _ hx
          simp [Ne.symm hx]
        · simp
      · intro x _ hxne
        rw [if_congr (hagree x) rfl rfl]
        by_cases hag : ∀ i : Fin n, i ≠ idx → vertexBitsEquiv j w i = vertexBitsEquiv j x i
        · have hx_idx_ne : vertexBitsEquiv j x idx ≠ zeroBits (j idx) := by
            intro heq
            apply hxne
            apply (vertexBitsEquiv j).injective
            funext i
            by_cases hi : i = idx
            · subst hi
              rw [heq, hw₀_eq idx, dite_eq_left rfl]
            · rw [← hag i hi, hw₀_eq i, dite_eq_right hi]
          have hprod0 :
              (∏ i : Fin n,
                if i.val < k then (U i : Matrix _ _ ℂ) (vertexBitsEquiv j x i) (zeroBits (j i))
                else if vertexBitsEquiv j x i = zeroBits (j i) then 1 else 0) = 0 := by
            refine Finset.prod_eq_zero (Finset.mem_univ idx) ?_
            have hidx_nlt : ¬ (idx.val < k) := by simp [idx]
            simp [hidx_nlt, hx_idx_ne]
          rw [hprod0, zero_mul]
        · simp [hag]
      · simp
  -- Specialize to `k = n`!
  have hfull := hprefix n le_rfl
  have htake_all : (vertexInitCircuit j U).take n = vertexInitCircuit j U :=
    List.take_of_length_le (by simp [vertexInitCircuit])
  rw [htake_all] at hfull
  change Circuit.eval (vertexInitCircuit j U) (ket (zeroBits (prefixSum j n))) =
    uniformSuperposition (encodedListSpace j enc)
  rw [hfull]
  ext x
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, ket_apply,
    smul_eq_mul, uniformSuperposition_apply, mem_encodedListSpace_iff]
  rw [Finset.sum_eq_single x]
  · simp only [↓reduceIte, mul_one]
    have hprod_entry :
        (∏ i : Fin n,
          if i.val < n then (U i : Matrix _ _ ℂ) (vertexBitsEquiv j x i) (zeroBits (j i))
          else if vertexBitsEquiv j x i = zeroBits (j i) then 1 else 0) =
        ∏ i : Fin n,
          if vertexBitsEquiv j x i ∈ enc i then (((Real.sqrt (enc i).card)⁻¹ : ℝ) : ℂ) else 0 := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [ite_eq_left i.isLt, (hU i).matrix_col_zero, uniformSuperposition_apply]
    rw [hprod_entry]
    by_cases hx : ∀ i : Fin n, vertexBitsEquiv j x i ∈ enc i
    · simp only [hx, ↓reduceIte]
      rw [ite_eq_left (fun _ => trivial), card_encodedListSpace, Nat.cast_prod,
        Real.sqrt_prod Finset.univ (fun i _ => Nat.cast_nonneg _),
        ← Complex.ofReal_prod, Finset.prod_inv_distrib]
    · simp only [hx, ↓reduceIte]
      push Not at hx
      obtain ⟨i₀, hi₀⟩ := hx
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

/-! ### Algorithm 2 (`algo:oraclefull`, `main.tex:304-318`) -/

/-- Wire embedding for edge `e`'s oracle `O_{u, v}` inside the `(∑ j_v + m + 1)`-qubit register:
first `j u` vertex wires for `u`, then `j v` vertex wires for `v`, and target on edge qubit `e`. -/
def edgeOracleEmb {n m : ℕ} (j : Fin n → ℕ) {u v : Fin n} (huv : u ≠ v) (e : Fin m) :
    Fin (j u + j v + 1) ↪ Fin (prefixSum j n + m + 1) where
  toFun :=
    Fin.lastCases (ancillaEmb (prefixSum j n) m e)
      (Fin.addCases (fun t => searchEmb (prefixSum j n) m (vertexWireEmb j u t))
        (fun t => searchEmb (prefixSum j n) m (vertexWireEmb j v t)))
  inj' := by
    intro a b hab
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => rfl
      | cast b' =>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hab
        have hv := congrArg Fin.val hab
        induction b' using Fin.addCases with
        | left t =>
          simp only [Fin.addCases_left, ancillaEmb_val, searchEmb_val] at hv
          have := (vertexWireEmb j u t).isLt
          omega
        | right t =>
          simp only [Fin.addCases_right, ancillaEmb_val, searchEmb_val] at hv
          have := (vertexWireEmb j v t).isLt
          omega
    | cast a' =>
      induction b using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hab
        have hv := congrArg Fin.val hab
        induction a' using Fin.addCases with
        | left t =>
          simp only [Fin.addCases_left, ancillaEmb_val, searchEmb_val] at hv
          have := (vertexWireEmb j u t).isLt
          omega
        | right t =>
          simp only [Fin.addCases_right, ancillaEmb_val, searchEmb_val] at hv
          have := (vertexWireEmb j v t).isLt
          omega
      | cast b' =>
        simp only [Fin.lastCases_castSucc] at hab
        apply congrArg Fin.castSucc
        induction a' using Fin.addCases with
        | left t₁ =>
          induction b' using Fin.addCases with
          | left t₂ =>
            simp only [Fin.addCases_left] at hab
            exact congrArg (Fin.castAdd (j v))
              ((vertexWireEmb j u).injective ((searchEmb _ m).injective hab))
          | right t₂ =>
            simp only [Fin.addCases_left, Fin.addCases_right] at hab
            exact absurd ((searchEmb _ m).injective hab) (vertexWireEmb_disjoint j huv t₁ t₂)
        | right t₁ =>
          induction b' using Fin.addCases with
          | left t₂ =>
            simp only [Fin.addCases_left, Fin.addCases_right] at hab
            exact absurd ((searchEmb _ m).injective hab) (vertexWireEmb_disjoint j huv.symm t₁ t₂)
          | right t₂ =>
            simp only [Fin.addCases_right] at hab
            exact congrArg (Fin.natAdd (j u))
              ((vertexWireEmb j v).injective ((searchEmb _ m).injective hab))

theorem edgeOracleEmb_last {n m : ℕ} (j : Fin n → ℕ) {u v : Fin n} (huv : u ≠ v) (e : Fin m) :
    edgeOracleEmb j huv e (Fin.last (j u + j v)) = ancillaEmb (prefixSum j n) m e := by
  exact Fin.lastCases_last (motive := fun _ => Fin (prefixSum j n + m + 1))

theorem edgeOracleEmb_castSucc_left {n m : ℕ} (j : Fin n → ℕ) {u v : Fin n} (huv : u ≠ v)
    (e : Fin m) (t : Fin (j u)) :
    edgeOracleEmb j huv e (Fin.castAdd (j v) t).castSucc =
      searchEmb (prefixSum j n) m (vertexWireEmb j u t) := by
  refine (Fin.lastCases_castSucc (motive := fun _ => Fin (prefixSum j n + m + 1)) _).trans ?_
  exact Fin.addCases_left (motive := fun _ => Fin (prefixSum j n + m + 1)) _

theorem edgeOracleEmb_castSucc_right {n m : ℕ} (j : Fin n → ℕ) {u v : Fin n} (huv : u ≠ v)
    (e : Fin m) (t : Fin (j v)) :
    edgeOracleEmb j huv e (Fin.natAdd (j u) t).castSucc =
      searchEmb (prefixSum j n) m (vertexWireEmb j v t) := by
  refine (Fin.lastCases_castSucc (motive := fun _ => Fin (prefixSum j n + m + 1)) _).trans ?_
  exact Fin.addCases_right (motive := fun _ => Fin (prefixSum j n + m + 1)) _

/-- Action of a placed edge oracle `ctrlNotCircuit (edgeOracleEmb j huv e) ps` on `|x, y, b⟩`:
it flips edge ancilla bit `e` by `patternParity ps (concatBits x_u x_v)` and leaves all other
qubits unchanged. -/
theorem eval_edgeOracle_placed_ket {n m : ℕ} (j : Fin n → ℕ) {u v : Fin n} (huv : u ≠ v)
    (e : Fin m) (ps : List (CtrlPattern (j u + j v)))
    (x : Fin (prefixSum j n) → Bool) (y : Fin m → Bool) (b : Bool) :
    Circuit.eval (ctrlNotCircuit (edgeOracleEmb j huv e) ps) (ket (regBits x y b)) =
      ket (regBits x
        (Function.update y e
          (Bool.xor (y e) (patternParity ps
            (concatBits (vertexBitsEquiv j x u) (vertexBitsEquiv j x v))))) b) := by
  rw [eval_ctrlNotCircuit_ket, edgeOracleEmb_last, regBits_ancillaEmb]
  congr 1
  have hctrl :
      (fun i : Fin (j u + j v) => regBits x y b (edgeOracleEmb j huv e i.castSucc)) =
        concatBits (vertexBitsEquiv j x u) (vertexBitsEquiv j x v) := by
    funext i
    induction i using Fin.addCases with
    | left t =>
      rw [edgeOracleEmb_castSucc_left, regBits_searchEmb, concatBits_castAdd]
      rfl
    | right t =>
      rw [edgeOracleEmb_castSucc_right, regBits_searchEmb, concatBits_natAdd]
      rfl
  rw [hctrl]
  rw [← regBits_of_split (Function.update (regBits x y b) (ancillaEmb (prefixSum j n) m e) _)]
  rw [regBits_eq_iff]
  refine ⟨?_, ?_, ?_⟩
  · funext i
    have hne : searchEmb (prefixSum j n) m i ≠ ancillaEmb (prefixSum j n) m e := by
      intro h
      have hv := congrArg Fin.val h
      simp only [searchEmb_val, ancillaEmb_val] at hv
      omega
    simp only [Function.comp_apply, Function.update_of_ne hne, regBits_searchEmb]
  · funext e'
    simp only [Function.comp_apply]
    by_cases he : e' = e
    · subst he
      simp
    · have hne : ancillaEmb (prefixSum j n) m e' ≠ ancillaEmb (prefixSum j n) m e :=
        fun h => he ((ancillaEmb _ m).injective h)
      rw [Function.update_of_ne hne, Function.update_of_ne he, regBits_ancillaEmb]
  · have hne : phaseWire (prefixSum j n) m ≠ ancillaEmb (prefixSum j n) m e := by
      intro h
      have hv := congrArg Fin.val h
      simp only [phaseWire_val, ancillaEmb_val] at hv
      omega
    rw [Function.update_of_ne hne, regBits_phaseWire]

/-- Specification of a concrete encoding of lists `L` on `Fin n` vertices. -/
structure EncodedListInstance {V : Type*} [Fintype V] (G : SimpleGraph V) (L : V → Finset ℕ) where
  /-- Vertex bijection `V ≃ Fin (Fintype.card V)`. -/
  eV : V ≃ Fin (Fintype.card V)
  /-- Number of qubits allocated to each vertex. -/
  qubits : Fin (Fintype.card V) → ℕ
  /-- Encoded bit-string set for each vertex's color list. -/
  enc : ∀ i : Fin (Fintype.card V), Finset (Fin (qubits i) → Bool)
  /-- Decoding a vertex's bit string back to a natural-number color. -/
  decode : ∀ i : Fin (Fintype.card V), (Fin (qubits i) → Bool) → ℕ
  /-- Every encoded list is nonempty. -/
  enc_nonempty : ∀ i, (enc i).Nonempty
  /-- Decoding maps `enc (eV v)` bijectively onto `L v`. -/
  decode_mem : ∀ v b, b ∈ enc (eV v) → decode (eV v) b ∈ L v
  /-- Injectivity of `decode` on `enc i`. -/
  decode_inj : ∀ i, Set.InjOn (decode i) (enc i)
  /-- Surjectivity of `decode` onto `L v`. -/
  decode_surj : ∀ v c, c ∈ L v → ∃ b ∈ enc (eV v), decode (eV v) b = c
  /-- Compatibility at `j u + j v = 0`: equal zero-bit encodings represent equal colors. -/
  zero_width_eq : ∀ u v, qubits u + qubits v = 0 →
    ∀ a ∈ enc u, ∀ b ∈ enc v, decode u a = decode v b

namespace EncodedListInstance

section Basic

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {L : V → Finset ℕ}
  (inst : EncodedListInstance G L)

/-- Decode a full vertex-register bit string `x : Fin (prefixSum inst.qubits n) → Bool` to a
vertex coloring `V → ℕ`. -/
def decodeColoring (x : Fin (prefixSum inst.qubits (Fintype.card V)) → Bool) (v : V) : ℕ :=
  inst.decode (inst.eV v) (vertexBitsEquiv inst.qubits x (inst.eV v))

/-- The set of encoded search-space states `S ⊆ {0, 1}^{∑ j_v}` representing `∏_{v ∈ V} L_v`. -/
def searchSpace : Finset (Fin (prefixSum inst.qubits (Fintype.card V)) → Bool) :=
  encodedListSpace inst.qubits inst.enc

theorem card_enc_eq (v : V) : (inst.enc (inst.eV v)).card = (L v).card := by
  refine Finset.card_bij (fun b _ => inst.decode (inst.eV v) b) ?_ ?_ ?_
  · intro b hb
    exact inst.decode_mem v b hb
  · intro b₁ hb₁ b₂ hb₂ h
    exact inst.decode_inj (inst.eV v) hb₁ hb₂ h
  · intro c hc
    obtain ⟨b, hb, hdec⟩ := inst.decode_surj v c hc
    exact ⟨b, hb, hdec⟩

theorem card_searchSpace : inst.searchSpace.card = ∏ v : V, (L v).card := by
  rw [searchSpace, card_encodedListSpace]
  calc
    ∏ i : Fin (Fintype.card V), (inst.enc i).card
        = ∏ v : V, (inst.enc (inst.eV v)).card :=
          Fintype.prod_equiv inst.eV.symm _ _ (fun i => by rw [Equiv.apply_symm_apply])
    _ = ∏ v : V, (L v).card := Finset.prod_congr rfl fun v _ => inst.card_enc_eq v

theorem searchSpace_nonempty : inst.searchSpace.Nonempty := by
  refine ⟨(vertexBitsEquiv inst.qubits).symm fun i => (inst.enc_nonempty i).choose, ?_⟩
  rw [searchSpace, mem_encodedListSpace_iff, (vertexBitsEquiv inst.qubits).apply_symm_apply]
  intro i
  exact (inst.enc_nonempty i).choose_spec

/-- Product initialization unitary `A = ⊗_{v ∈ V} U_v` built from Gram-Schmidt unitaries `U_v`. -/
noncomputable def initUnitaryProd : Gate (prefixSum inst.qubits (Fintype.card V)) :=
  vertexInitUnitary inst.qubits fun i => initUnitary (inst.enc i) (inst.enc_nonempty i)

theorem preparesUniformOn_initUnitaryProd :
    PreparesUniformOn inst.searchSpace inst.initUnitaryProd :=
  preparesUniformOn_vertexInitUnitary inst.qubits inst.enc _ fun i =>
    preparesUniformOn_initUnitary (inst.enc i) (inst.enc_nonempty i)

end Basic

/-- Canonical edge enumeration `Fin m ≃ G.edgeFinset` where `m = G.edgeFinset.card`. -/
noncomputable def edgeEquiv {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fin G.edgeFinset.card ≃ G.edgeFinset :=
  G.edgeFinset.equivFin.symm

theorem edge_adj {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : Fin G.edgeFinset.card) :
    G.Adj (edgeEquiv G e).1.out.1 (edgeEquiv G e).1.out.2 := by
  have hmem : (edgeEquiv G e).1 ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp (edgeEquiv G e).2
  have hout : s((edgeEquiv G e).1.out.1, (edgeEquiv G e).1.out.2) = (edgeEquiv G e).1 :=
    Quot.out_eq (edgeEquiv G e).1
  rw [← hout] at hmem
  exact G.mem_edgeSet.mp hmem

section Oracle

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {L : V → Finset ℕ} (inst : EncodedListInstance G L)

/-- The marked subset `S' ⊆ S` of bit strings decoding to valid `L`-list colorings of `G`. -/
def validStates : Finset (Fin (prefixSum inst.qubits (Fintype.card V)) → Bool) :=
  inst.searchSpace.filter fun x =>
    ∀ u v : V, G.Adj u v → inst.decodeColoring x u ≠ inst.decodeColoring x v

theorem validStates_subset_searchSpace : inst.validStates ⊆ inst.searchSpace :=
  Finset.filter_subset _ _

theorem mem_validStates_iff (x : Fin (prefixSum inst.qubits (Fintype.card V)) → Bool) :
    x ∈ inst.validStates ↔
      x ∈ inst.searchSpace ∧ IsValidListColoring G L (inst.decodeColoring x) := by
  simp only [validStates, Finset.mem_filter, IsValidListColoring]
  constructor
  · rintro ⟨hx, hadj⟩
    refine ⟨hx, ⟨fun v => inst.decode_mem v _ (mem_encodedListSpace_iff.mp hx (inst.eV v)),
      fun {u v} h => hadj u v h⟩⟩
  · rintro ⟨hx, _, hadj⟩
    exact ⟨hx, fun u v h => @hadj u v h⟩

theorem validStates_nonempty_of_exists (hcol : ∃ c : G.Coloring ℕ, ∀ v : V, c v ∈ L v) :
    inst.validStates.Nonempty := by
  obtain ⟨c, hc⟩ := hcol
  have hsurj (i : Fin (Fintype.card V)) :
      ∃ b ∈ inst.enc i, inst.decode i b = c (inst.eV.symm i) := by
    have h := inst.decode_surj (inst.eV.symm i) (c (inst.eV.symm i)) (hc (inst.eV.symm i))
    have heq : inst.eV (inst.eV.symm i) = i := Equiv.apply_symm_apply inst.eV i
    generalize c (inst.eV.symm i) = k at h ⊢
    exact heq ▸ h
  let f : ∀ i : Fin (Fintype.card V), Fin (inst.qubits i) → Bool := fun i => (hsurj i).choose
  have hf_mem (i : Fin (Fintype.card V)) : f i ∈ inst.enc i := (hsurj i).choose_spec.1
  have hf_dec (v : V) : inst.decode (inst.eV v) (f (inst.eV v)) = c v := by
    change inst.decode (inst.eV v) (hsurj (inst.eV v)).choose = c v
    rw [(hsurj (inst.eV v)).choose_spec.2, Equiv.symm_apply_apply]
  let x := (vertexBitsEquiv inst.qubits).symm f
  refine ⟨x, ?_⟩
  rw [mem_validStates_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [searchSpace, mem_encodedListSpace_iff, (vertexBitsEquiv inst.qubits).apply_symm_apply]
    exact hf_mem
  · intro v
    change inst.decode (inst.eV v) (vertexBitsEquiv inst.qubits x (inst.eV v)) ∈ L v
    rw [(vertexBitsEquiv inst.qubits).apply_symm_apply, hf_dec]
    exact hc v
  · intro u v huv
    change inst.decode (inst.eV u) (vertexBitsEquiv inst.qubits x (inst.eV u)) ≠
      inst.decode (inst.eV v) (vertexBitsEquiv inst.qubits x (inst.eV v))
    rw [(vertexBitsEquiv inst.qubits).apply_symm_apply, hf_dec, hf_dec]
    exact c.valid huv

/-- First endpoint index of edge `e : Fin m`. -/
noncomputable def edgeU (e : Fin G.edgeFinset.card) : Fin (Fintype.card V) :=
  inst.eV (edgeEquiv G e).1.out.1

/-- Second endpoint index of edge `e : Fin m`. -/
noncomputable def edgeV (e : Fin G.edgeFinset.card) : Fin (Fintype.card V) :=
  inst.eV (edgeEquiv G e).1.out.2

theorem edgeU_ne_edgeV (e : Fin G.edgeFinset.card) : inst.edgeU e ≠ inst.edgeV e :=
  fun h => G.ne_of_adj (edge_adj G e) (inst.eV.injective h)

/-- Edge-oracle patterns produced by `oracleReduction` for edge `e`. -/
noncomputable def edgePatterns (e : Fin G.edgeFinset.card) :
    List (CtrlPattern (inst.qubits (inst.edgeU e) + inst.qubits (inst.edgeV e))) :=
  oracleReductionPatterns
    (pairDomain (inst.enc (inst.edgeU e)) (inst.enc (inst.edgeV e)))
    (pairMarked (inst.enc (inst.edgeU e)) (inst.enc (inst.edgeV e))
      (fun a b => decide (inst.decode (inst.edgeU e) a ≠ inst.decode (inst.edgeV e) b)))

/-- Forward pass of Algorithm 2 (`main.tex:310-312`): apply `O_{u, v}` for each edge `uv ∈ E`. -/
noncomputable def forwardEdgeOracles :
    Circuit (prefixSum inst.qubits (Fintype.card V) + G.edgeFinset.card + 1) :=
  (List.finRange G.edgeFinset.card).flatMap fun e =>
    ctrlNotCircuit (edgeOracleEmb inst.qubits (inst.edgeU_ne_edgeV e) e) (inst.edgePatterns e)

/-- **Algorithm 2 (`algo:oraclefull`, `main.tex:304-318`)**: compute every edge validity qubit
via `O_{u, v}`, kick back phase `-1` via the `m`-controlled NOT onto `q*`, and uncompute all `m`
edge qubits. -/
noncomputable def fullColoringOracle :
    Circuit (prefixSum inst.qubits (Fintype.card V) + G.edgeFinset.card + 1) :=
  inst.forwardEdgeOracles ++
    [(CtrlPattern.allOne G.edgeFinset.card).placedGate
      (ancillaPhaseEmb (prefixSum inst.qubits (Fintype.card V)) G.edgeFinset.card)] ++
    inst.forwardEdgeOracles

/-- Indicator bits of edge validity for a vertex-register state `x`. -/
noncomputable def edgeValidBits (x : Fin (prefixSum inst.qubits (Fintype.card V)) → Bool) :
    Fin G.edgeFinset.card → Bool :=
  fun e => decide (inst.decode (inst.edgeU e) (vertexBitsEquiv inst.qubits x (inst.edgeU e)) ≠
    inst.decode (inst.edgeV e) (vertexBitsEquiv inst.qubits x (inst.edgeV e)))

/-- Helper: running `forwardEdgeOracles` on `|x, y, b⟩` for `x ∈ searchSpace` XORs `y` with
`edgeValidBits x`. -/
theorem eval_forwardEdgeOracles_ket
    {x : Fin (prefixSum inst.qubits (Fintype.card V)) → Bool} (hx : x ∈ inst.searchSpace)
    (y : Fin G.edgeFinset.card → Bool) (b : Bool) :
    Circuit.eval inst.forwardEdgeOracles (ket (regBits x y b)) =
      ket (regBits x (fun e => Bool.xor (y e) (inst.edgeValidBits x e)) b) := by
  -- Induct on prefix `k ≤ G.edgeFinset.card` of `List.finRange G.edgeFinset.card`.
  have hpref (k : ℕ) (hk : k ≤ G.edgeFinset.card) :
      Circuit.eval (((List.finRange G.edgeFinset.card).take k).flatMap fun e =>
          ctrlNotCircuit (edgeOracleEmb inst.qubits (inst.edgeU_ne_edgeV e) e)
            (inst.edgePatterns e)) (ket (regBits x y b)) =
        ket (regBits x
          (fun e => if e.val < k then Bool.xor (y e) (inst.edgeValidBits x e) else y e) b) := by
    induction k with
    | zero =>
      simp
    | succ k ih =>
      have hklt : k < G.edgeFinset.card := by omega
      have htake : (List.finRange G.edgeFinset.card).take (k + 1) =
          (List.finRange G.edgeFinset.card).take k ++ [⟨k, hklt⟩] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hklt])]
        simp
      rw [htake, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        Circuit.eval_append, ih (by omega), eval_edgeOracle_placed_ket]
      congr 1
      have hpar :
          patternParity (inst.edgePatterns ⟨k, hklt⟩)
              (concatBits (vertexBitsEquiv inst.qubits x (inst.edgeU ⟨k, hklt⟩))
                (vertexBitsEquiv inst.qubits x (inst.edgeV ⟨k, hklt⟩))) =
            inst.edgeValidBits x ⟨k, hklt⟩ := by
        have hu : vertexBitsEquiv inst.qubits x (inst.edgeU ⟨k, hklt⟩) ∈
            inst.enc (inst.edgeU ⟨k, hklt⟩) :=
          mem_encodedListSpace_iff.mp hx _
        have hv : vertexBitsEquiv inst.qubits x (inst.edgeV ⟨k, hklt⟩) ∈
            inst.enc (inst.edgeV ⟨k, hklt⟩) :=
          mem_encodedListSpace_iff.mp hx _
        refine patternParity_oracleReductionPatterns _ ?_ hu hv
        intro h0 a ha b' hb'
        simp [inst.zero_width_eq _ _ h0 a ha b' hb']
      rw [hpar]
      congr 1
      funext e
      by_cases he : e = ⟨k, hklt⟩
      · subst he
        simp
      · rw [Function.update_of_ne he]
        have hne : e.val ≠ k := fun h => he (Fin.ext h)
        have hiff : e.val < k ↔ e.val < k + 1 := by omega
        rw [if_congr hiff rfl rfl]
  have hfull := hpref G.edgeFinset.card le_rfl
  rw [List.take_of_length_le (by simp)] at hfull
  have hfun :
      (fun e : Fin G.edgeFinset.card =>
          if e.val < G.edgeFinset.card then Bool.xor (y e) (inst.edgeValidBits x e) else y e) =
        (fun e : Fin G.edgeFinset.card => Bool.xor (y e) (inst.edgeValidBits x e)) := by
    funext e
    exact ite_eq_left e.isLt
  rw [hfun] at hfull
  exact hfull

/-- **Correctness of Algorithm 2 (`algo:oraclefull`, `main.tex:304-318`)**:
`fullColoringOracle` satisfies `IsPhaseOracleOn inst.searchSpace inst.validStates`, marking every
valid `L`-list coloring of `G` with phase `-1` and uncomputing all `m` edge qubits back to
`|0⟩_m`. -/
theorem fullColoringOracle_isPhaseOracleOn :
    IsPhaseOracleOn inst.searchSpace inst.validStates inst.fullColoringOracle := by
  intro x hx
  have hkm (y : Fin G.edgeFinset.card → Bool) :
      ketMinusState x y =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (regBits x y false) - ket (regBits x y true)) := by
    ext z
    rw [ketMinusState_apply]
    simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.smul_apply, Pi.sub_apply, ket_apply,
      smul_eq_mul]
    have hinv : regBits (z ∘ searchEmb _ _) (z ∘ ancillaEmb _ _) (z (phaseWire _ _)) = z :=
      regBits_of_split z
    conv_rhs => rw [← hinv]
    simp only [regBits_eq_iff]
    by_cases hxz : z ∘ searchEmb _ _ = x <;> by_cases hyz : z ∘ ancillaEmb _ _ = y
    · cases z (phaseWire _ _) <;> simp [hxz, hyz]
    · simp [hxz, hyz]
    · simp [hxz, hyz]
    · simp [hxz, hyz]
  have hf_minus (y : Fin G.edgeFinset.card → Bool) :
      Circuit.eval inst.forwardEdgeOracles (ketMinusState x y) =
        ketMinusState x (fun e => Bool.xor (y e) (inst.edgeValidBits x e)) := by
    rw [hkm y, hkm, map_smul, map_sub, inst.eval_forwardEdgeOracles_ket hx,
      inst.eval_forwardEdgeOracles_ket hx]
  rw [fullColoringOracle, Circuit.eval_append, Circuit.eval_append, hf_minus]
  have hzero_xor :
      (fun e => Bool.xor (zeroBits G.edgeFinset.card e) (inst.edgeValidBits x e)) =
        inst.edgeValidBits x := by
    funext e
    simp [zeroBits_apply]
  rw [hzero_xor, Circuit.eval_cons, Circuit.eval_nil,
    eval_placedGate_ctrlPattern_ketMinusState _ _ (ancillaPhaseEmb_last _ _)]
  have hctrl :
      (fun e : Fin G.edgeFinset.card =>
          regBits x (inst.edgeValidBits x) false
            (ancillaPhaseEmb (prefixSum inst.qubits (Fintype.card V)) G.edgeFinset.card
              e.castSucc)) = inst.edgeValidBits x := by
    funext e
    rw [ancillaPhaseEmb_castSucc, regBits_ancillaEmb]
  rw [hctrl, map_smul, hf_minus]
  have huncomp :
      (fun e => Bool.xor (inst.edgeValidBits x e) (inst.edgeValidBits x e)) =
        zeroBits G.edgeFinset.card := by
    funext e
    cases inst.edgeValidBits x e <;> rfl
  rw [huncomp]
  have hmatch_iff :
      (CtrlPattern.allOne G.edgeFinset.card).matchesBits (inst.edgeValidBits x) = true ↔
        x ∈ inst.validStates := by
    rw [CtrlPattern.matchesBits_allOne_iff, inst.mem_validStates_iff]
    constructor
    · intro hall
      refine ⟨hx, fun v => inst.decode_mem v _ (mem_encodedListSpace_iff.mp hx (inst.eV v)), ?_⟩
      intro u v huv
      have he_mem : s(u, v) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huv
      let e : Fin G.edgeFinset.card := (edgeEquiv G).symm ⟨s(u, v), he_mem⟩
      have he_val := congrFun hall e
      have hne_end : inst.decode (inst.edgeU e) (vertexBitsEquiv inst.qubits x (inst.edgeU e)) ≠
          inst.decode (inst.edgeV e) (vertexBitsEquiv inst.qubits x (inst.edgeV e)) := by
        simpa [edgeValidBits] using he_val
      have hout1 : s((edgeEquiv G e).1.out.1, (edgeEquiv G e).1.out.2) = (edgeEquiv G e).1 :=
        Quot.out_eq (edgeEquiv G e).1
      have hout2 : (edgeEquiv G e).1 = s(u, v) :=
        congrArg Subtype.val ((edgeEquiv G).apply_symm_apply ⟨s(u, v), he_mem⟩)
      have hout : s((edgeEquiv G e).1.out.1, (edgeEquiv G e).1.out.2) = s(u, v) :=
        hout1.trans hout2
      rw [Sym2.eq_iff] at hout
      simp only [decodeColoring, edgeU, edgeV] at hne_end ⊢
      rcases hout with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · rw [hu, hv] at hne_end
        exact hne_end
      · rw [hu, hv] at hne_end
        exact hne_end.symm
    · rintro ⟨_, _, hadj⟩
      funext e
      simp only [edgeValidBits, decide_eq_true_eq]
      exact hadj (edge_adj G e)
  rw [if_congr hmatch_iff rfl rfl]

/-- The complete `(∑_{v ∈ V} j_v + m + 1)`-qubit list coloring Grover circuit making `r` oracle
queries (`main.tex:319-342`). -/
noncomputable def listColoringCircuit (r : ℕ) :
    Circuit (prefixSum inst.qubits (Fintype.card V) + G.edgeFinset.card + 1) :=
  restrictedGroverCircuit inst.initUnitaryProd inst.fullColoringOracle r

/-- Exact measurement probability of a valid list coloring after `r` iterations of
`listColoringCircuit`. -/
theorem measureProb_listColoringCircuit (r : ℕ) :
    measureProb
        (Circuit.run (inst.listColoringCircuit r)
          (zeroBits (prefixSum inst.qubits (Fintype.card V) + G.edgeFinset.card + 1)))
        (searchOutcomeSet inst.validStates) =
      Real.sin ((2 * r + 1) * searchAngle inst.searchSpace.card inst.validStates.card) ^ 2 :=
  restrictedGrover_measureProb_marked inst.searchSpace_nonempty inst.validStates_subset_searchSpace
    inst.preparesUniformOn_initUnitaryProd inst.fullColoringOracle_isPhaseOracleOn r

end Oracle

end EncodedListInstance

private theorem real_prod_le_prod {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : 0 ≤ g a := le_trans hfa (hfg a (Finset.mem_insert_self a s))
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)) hga

/-! ### Theorem 2 (`thm:qListColoring`) for positive-integer color lists (`main.tex:95-98`) -/

/-- Canonical positive-color encoding instance using `j_v = ⌈log₂ max L_v⌉` qubits per vertex
(`c ↦ c - 1`) for nonempty positive-integer color lists `L_v ⊆ ℕ_{>0}`. -/
noncomputable def positiveColorInstance {V : Type*} [Fintype V] (G : SimpleGraph V)
    (L : V → Finset ℕ) (hne : ∀ v, (L v).Nonempty) (hpos : ∀ v, ∀ c ∈ L v, 0 < c) :
    EncodedListInstance G L :=
  let eV := Fintype.equivFin V
  let j : Fin (Fintype.card V) → ℕ := fun i => Nat.clog 2 ((L (eV.symm i)).max' (hne (eV.symm i)))
  have hle_pow (v : V) (c : ℕ) (hc : c ∈ L v) : c ≤ 2 ^ j (eV v) := by
    have hmax : c ≤ (L v).max' (hne v) := Finset.le_max' (L v) c hc
    have hclog : (L v).max' (hne v) ≤ 2 ^ Nat.clog 2 ((L v).max' (hne v)) :=
      Nat.le_pow_clog (by omega) _
    have hj : j (eV v) = Nat.clog 2 ((L v).max' (hne v)) := by simp [j]
    rw [hj]
    omega
  { eV := eV
    qubits := j
    enc := fun i => (L (eV.symm i)).image (posColorToBits (j i))
    decode := fun i b => bitsToPosColor b
    enc_nonempty := fun i => (hne (eV.symm i)).image _
    decode_mem := fun v b hb => by
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hb
      have hc' : c ∈ L v := by simpa using hc
      rw [bitsToPosColor_posColorToBits (hpos v c hc') (hle_pow v c hc')]
      exact hc'
    decode_inj := fun i b₁ _ b₂ _ h => by
      have := congrArg (posColorToBits (j i)) h
      simpa only [posColorToBits_bitsToPosColor] using this
    decode_surj := fun v c hc => by
      refine ⟨posColorToBits (j (eV v)) c, ?_,
        bitsToPosColor_posColorToBits (hpos v c hc) (hle_pow v c hc)⟩
      exact Finset.mem_image.mpr ⟨c, by simpa using hc, rfl⟩
    zero_width_eq := fun u v h0 a ha b hb => by
      have hu : j u = 0 := by omega
      have hv : j v = 0 := by omega
      obtain ⟨ca, hca, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨cb, hcb, rfl⟩ := Finset.mem_image.mp hb
      have hca_pos : 0 < ca := hpos (eV.symm u) ca hca
      have hcb_pos : 0 < cb := hpos (eV.symm v) cb hcb
      have hca_le : ca ≤ 2 ^ j u := by simpa only [Equiv.apply_symm_apply] using hle_pow _ ca hca
      have hcb_le : cb ≤ 2 ^ j v := by simpa only [Equiv.apply_symm_apply] using hle_pow _ cb hcb
      rw [bitsToPosColor_posColorToBits hca_pos hca_le,
        bitsToPosColor_posColorToBits hcb_pos hcb_le]
      have hpow_u : 2 ^ j u = 1 := by rw [hu, pow_zero]
      have hpow_v : 2 ^ j v = 1 := by rw [hv, pow_zero]
      omega }

/-- **Theorem 2 (`thm:qListColoring`, Quantum list coloring algorithm, `main.tex:95-98`)**:
Given a finite graph `G = (V, E)` on `n` vertices and `m = |E|` edges and positive-integer color
lists `L_v ⊆ ℕ_{>0}` admitting at least one valid list coloring, let
`N_v = ∑_{v ∈ V} ⌈log₂ max L_v⌉`. Then there is a concrete `(N_v + m + 1)`-qubit quantum circuit
making `r` oracle queries such that:
1. `N_v = ∑_{v ∈ V} ⌈log₂ max L_v⌉` (exact qubit count `∑_{v ∈ V} ⌈log₂ max L_v⌉ + m + 1`);
2. `r ≤ (π / 4) ∏_{v ∈ V} (max L_v)^{1/2}`;
3. measuring the vertex register returns a valid `L`-list coloring of `G` with probability
   `≥ max(|S'| / |S|, 1 - |S'| / |S|) ≥ 1 / 2`;
4. every state outside the encoded list product `∏_{v ∈ V} L_v` has measurement probability `0`. -/
theorem thm_qListColoring {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (hpos : ∀ v : V, ∀ c ∈ L v, 0 < c)
    (hcol : ∃ c : G.Coloring ℕ, ∀ v : V, c v ∈ L v) :
    have hne : ∀ v, (L v).Nonempty := by
      obtain ⟨c, hc⟩ := hcol
      exact fun v => ⟨c v, hc v⟩
    let inst := positiveColorInstance G L hne hpos
    let r := ⌊Real.pi / (4 * searchAngle inst.searchSpace.card inst.validStates.card)⌋₊
    let ψ := Circuit.run (inst.listColoringCircuit r)
      (zeroBits (prefixSum inst.qubits (Fintype.card V) + G.edgeFinset.card + 1))
    prefixSum inst.qubits (Fintype.card V) =
        ∑ v : V, Nat.clog 2 ((L v).max' (hne v)) ∧
      (r : ℝ) ≤ (Real.pi / 4) * ∏ v : V, Real.sqrt ((L v).max' (hne v)) ∧
      max ((inst.validStates.card : ℝ) / inst.searchSpace.card)
          (1 - (inst.validStates.card : ℝ) / inst.searchSpace.card) ≤
        measureProb ψ (searchOutcomeSet inst.validStates) ∧
      (1 / 2 : ℝ) ≤ measureProb ψ (searchOutcomeSet inst.validStates) ∧
      measureProb ψ (searchOutcomeSet inst.searchSpaceᶜ) = 0 := by
  intro hne inst r ψ
  have hS' : inst.validStates.Nonempty := inst.validStates_nonempty_of_exists hcol
  have hsub := inst.validStates_subset_searchSpace
  have hqubits :
      prefixSum inst.qubits (Fintype.card V) = ∑ v : V, Nat.clog 2 ((L v).max' (hne v)) := by
    rw [prefixSum_eq_sum]
    exact Fintype.sum_equiv (Fintype.equivFin V).symm _ _
      (fun i => by simp [inst, positiveColorInstance])
  obtain ⟨hq1, _, hmax, hhalf, _⟩ :=
    prop_subspaceGrover inst.searchSpace_nonempty hS' hsub inst.fullColoringOracle_isPhaseOracleOn
  have hprob_eq :
      measureProb ψ (searchOutcomeSet inst.validStates) =
        Real.sin ((2 * r + 1) * searchAngle inst.searchSpace.card inst.validStates.card) ^ 2 :=
    inst.measureProb_listColoringCircuit r
  have hprob_grover :
      measureProb
        (Circuit.run
          (restrictedGroverCircuit (initUnitary inst.searchSpace inst.searchSpace_nonempty)
            inst.fullColoringOracle r)
          (zeroBits (prefixSum inst.qubits (Fintype.card V) + G.edgeFinset.card + 1)))
        (searchOutcomeSet inst.validStates) =
        Real.sin ((2 * r + 1) * searchAngle inst.searchSpace.card inst.validStates.card) ^ 2 :=
    restrictedGrover_measureProb_marked inst.searchSpace_nonempty hsub
      (preparesUniformOn_initUnitary inst.searchSpace inst.searchSpace_nonempty)
      inst.fullColoringOracle_isPhaseOracleOn r
  have hzero' : measureProb ψ (searchOutcomeSet inst.searchSpaceᶜ) = 0 :=
    restrictedGrover_measureProb_outside_eq_zero inst.searchSpace_nonempty hsub
      inst.preparesUniformOn_initUnitaryProd inst.fullColoringOracle_isPhaseOracleOn r
      disjoint_compl_left
  -- Bound `√(|S| / |S'|) ≤ √|S| = ∏ √|L_v| ≤ ∏ √(max L_v)`:
  have hcard_le_max (v : V) : (L v).card ≤ (L v).max' (hne v) := by
    have hsub_icc : L v ⊆ Finset.Icc 1 ((L v).max' (hne v)) := fun c hc =>
      Finset.mem_Icc.mpr ⟨hpos v c hc, Finset.le_max' (L v) c hc⟩
    calc
      (L v).card ≤ (Finset.Icc 1 ((L v).max' (hne v))).card := Finset.card_le_card hsub_icc
      _ = (L v).max' (hne v) := by simp
  have hsqrt_bound :
      Real.sqrt ((inst.searchSpace.card : ℝ) / inst.validStates.card) ≤
        ∏ v : V, Real.sqrt ((L v).max' (hne v)) := by
    have h1 : (1 : ℝ) ≤ inst.validStates.card := by exact_mod_cast hS'.card_pos
    have hdiv : (inst.searchSpace.card : ℝ) / inst.validStates.card ≤ inst.searchSpace.card :=
      div_le_self (Nat.cast_nonneg _) h1
    calc
      Real.sqrt ((inst.searchSpace.card : ℝ) / inst.validStates.card)
          ≤ Real.sqrt inst.searchSpace.card := Real.sqrt_le_sqrt hdiv
      _ = Real.sqrt (∏ v : V, ((L v).card : ℝ)) := by rw [inst.card_searchSpace, Nat.cast_prod]
      _ = ∏ v : V, Real.sqrt ((L v).card : ℝ) :=
            Real.sqrt_prod Finset.univ (fun v _ => Nat.cast_nonneg _)
      _ ≤ ∏ v : V, Real.sqrt ((L v).max' (hne v)) :=
            real_prod_le_prod Finset.univ (fun v _ => Real.sqrt_nonneg _)
              (fun v _ => Real.sqrt_le_sqrt (Nat.cast_le.mpr (hcard_le_max v)))
  have hq_bound : (r : ℝ) ≤ (Real.pi / 4) * ∏ v : V, Real.sqrt ((L v).max' (hne v)) :=
    le_trans hq1 (mul_le_mul_of_nonneg_left hsqrt_bound (by positivity))
  exact ⟨hqubits, hq_bound, hprob_eq ▸ hprob_grover ▸ hmax, hprob_eq ▸ hprob_grover ▸ hhalf, hzero'⟩

/-- **Unknown-count BBHT companion to Theorem 2 (`main.tex:95-98, 132`)**: without knowing the
number of valid list colorings `|S'|`, sampling `r` uniformly below `M` where
`c · ∏_{v ∈ V} (max L_v)^{1/2} ≤ M` (`c ≥ 1`) achieves average success probability at least
`1/2 - 1/(4c)` using `< M` queries and zero probability outside `∏_{v ∈ V} L_v`. -/
theorem thm_qListColoring_unknown_count {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (hpos : ∀ v : V, ∀ c ∈ L v, 0 < c)
    (hcol : ∃ c : G.Coloring ℕ, ∀ v : V, c v ∈ L v)
    {c : ℝ} (hc : 1 ≤ c) {M : ℕ}
    (hM : c * (∏ v : V, Real.sqrt ((L v).max'
      (by obtain ⟨col, h⟩ := hcol; exact ⟨col v, h v⟩))) ≤ M) :
    have hne : ∀ v, (L v).Nonempty := by
      obtain ⟨col, h⟩ := hcol
      exact fun v => ⟨col v, h v⟩
    let inst := positiveColorInstance G L hne hpos
    0 < M ∧
      1 / 2 - 1 / (4 * c) ≤
        (∑ r ∈ Finset.range M,
          measureProb
            (Circuit.run (inst.listColoringCircuit r)
              (zeroBits (prefixSum inst.qubits (Fintype.card V) + G.edgeFinset.card + 1)))
            (searchOutcomeSet inst.validStates)) / M ∧
      ∀ r ∈ Finset.range M,
        measureProb
          (Circuit.run (inst.listColoringCircuit r)
            (zeroBits (prefixSum inst.qubits (Fintype.card V) + G.edgeFinset.card + 1)))
          (searchOutcomeSet inst.searchSpaceᶜ) = 0 := by
  intro hne inst
  have hcard_le_max (v : V) : (L v).card ≤ (L v).max' (hne v) := by
    have hsub_icc : L v ⊆ Finset.Icc 1 ((L v).max' (hne v)) := fun x hx =>
      Finset.mem_Icc.mpr ⟨hpos v x hx, Finset.le_max' (L v) x hx⟩
    calc
      (L v).card ≤ (Finset.Icc 1 ((L v).max' (hne v))).card := Finset.card_le_card hsub_icc
      _ = (L v).max' (hne v) := by simp
  have hMsq : c ^ 2 * inst.searchSpace.card ≤ (M : ℝ) ^ 2 := by
    have hprod_nonneg : 0 ≤ ∏ v : V, Real.sqrt ((L v).max' (hne v)) :=
      Finset.prod_nonneg fun v _ => Real.sqrt_nonneg _
    have hsq_prod :
        (∏ v : V, Real.sqrt ((L v).max' (hne v))) ^ 2 = ∏ v : V, ((L v).max' (hne v) : ℝ) := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun v _ => Real.sq_sqrt (Nat.cast_nonneg _)
    have hcard_prod : (inst.searchSpace.card : ℝ) ≤ ∏ v : V, ((L v).max' (hne v) : ℝ) := by
      rw [inst.card_searchSpace, Nat.cast_prod]
      exact real_prod_le_prod Finset.univ (fun v _ => Nat.cast_nonneg _)
        (fun v _ => Nat.cast_le.mpr (hcard_le_max v))
    have hcM : (c * ∏ v : V, Real.sqrt ((L v).max' (hne v))) ^ 2 ≤ (M : ℝ) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) hprod_nonneg) hM 2
    rw [mul_pow, hsq_prod] at hcM
    exact le_trans (mul_le_mul_of_nonneg_left hcard_prod (sq_nonneg c)) hcM
  exact prop_subspaceGrover_unknown_count inst.searchSpace_nonempty
    (inst.validStates_nonempty_of_exists hcol) inst.validStates_subset_searchSpace
    inst.preparesUniformOn_initUnitaryProd inst.fullColoringOracle_isPhaseOracleOn hc hMsq

/-! ### Unshifted (`0`-indexed) binary encoding and power-of-2 boundary witness -/

/-- Unshifted big-endian binary encoding instance allowing `0 ∈ L_v` (as in Section 4.2),
using `j_v = ⌈log₂(max L_v + 1)⌉` qubits per vertex (`c ↦ natToBits j_v c`). -/
noncomputable def unshiftedColorInstance {V : Type*} [Fintype V] (G : SimpleGraph V)
    (L : V → Finset ℕ) (hne : ∀ v, (L v).Nonempty) : EncodedListInstance G L :=
  let eV := Fintype.equivFin V
  let j : Fin (Fintype.card V) → ℕ :=
    fun i => Nat.clog 2 ((L (eV.symm i)).max' (hne (eV.symm i)) + 1)
  have hlt_pow (v : V) (c : ℕ) (hc : c ∈ L v) : c < 2 ^ j (eV v) := by
    have hmax : c ≤ (L v).max' (hne v) := Finset.le_max' (L v) c hc
    have hclog : (L v).max' (hne v) + 1 ≤ 2 ^ Nat.clog 2 ((L v).max' (hne v) + 1) :=
      Nat.le_pow_clog (by omega) _
    have hj : j (eV v) = Nat.clog 2 ((L v).max' (hne v) + 1) := by simp [j]
    rw [hj]
    omega
  { eV := eV
    qubits := j
    enc := fun i => (L (eV.symm i)).image (natToBits (j i))
    decode := fun _ b => bitsToNat b
    enc_nonempty := fun i => (hne (eV.symm i)).image _
    decode_mem := fun v b hb => by
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hb
      have hc' : c ∈ L v := by simpa using hc
      rw [bitsToNat_natToBits (hlt_pow v c hc')]
      exact hc'
    decode_inj := fun i b₁ _ b₂ _ h => by
      have := congrArg (natToBits (j i)) h
      simpa only [natToBits_bitsToNat] using this
    decode_surj := fun v c hc => by
      refine ⟨natToBits (j (eV v)) c, ?_, bitsToNat_natToBits (hlt_pow v c hc)⟩
      exact Finset.mem_image.mpr ⟨c, by simpa using hc, rfl⟩
    zero_width_eq := fun u v h0 a _ b _ => by
      have hu : j u = 0 := by omega
      have hv : j v = 0 := by omega
      have hpow_u : 2 ^ j u = 1 := by rw [hu, pow_zero]
      have hpow_v : 2 ^ j v = 1 := by rw [hv, pow_zero]
      have ha : bitsToNat a = 0 := by
        have := bitsToNat_lt a
        omega
      have hb : bitsToNat b = 0 := by
        have := bitsToNat_lt b
        omega
      rw [ha, hb] }

/-- **Unshifted / `0`-indexed companion to Theorem 2**: for arbitrary nonempty `L_v ⊆ ℕ`
(including `0 ∈ L_v`), unshifted binary encoding uses `∑_{v ∈ V} ⌈log₂(max L_v + 1)⌉ + m + 1`
qubits and `r ≤ (π / 4) ∏_{v ∈ V} (max L_v + 1)^{1/2}` queries. -/
theorem thm_qListColoring_unshifted {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (hcol : ∃ c : G.Coloring ℕ, ∀ v : V, c v ∈ L v) :
    have hne : ∀ v, (L v).Nonempty := by
      obtain ⟨c, hc⟩ := hcol
      exact fun v => ⟨c v, hc v⟩
    let inst := unshiftedColorInstance G L hne
    let r := ⌊Real.pi / (4 * searchAngle inst.searchSpace.card inst.validStates.card)⌋₊
    let ψ := Circuit.run (inst.listColoringCircuit r)
      (zeroBits (prefixSum inst.qubits (Fintype.card V) + G.edgeFinset.card + 1))
    prefixSum inst.qubits (Fintype.card V) =
        ∑ v : V, Nat.clog 2 ((L v).max' (hne v) + 1) ∧
      (r : ℝ) ≤ (Real.pi / 4) * ∏ v : V, Real.sqrt (((L v).max' (hne v) + 1 : ℕ) : ℝ) ∧
      (1 / 2 : ℝ) ≤ measureProb ψ (searchOutcomeSet inst.validStates) ∧
      measureProb ψ (searchOutcomeSet inst.searchSpaceᶜ) = 0 := by
  intro hne inst r ψ
  have hS' : inst.validStates.Nonempty := inst.validStates_nonempty_of_exists hcol
  have hsub := inst.validStates_subset_searchSpace
  have hqubits :
      prefixSum inst.qubits (Fintype.card V) = ∑ v : V, Nat.clog 2 ((L v).max' (hne v) + 1) := by
    rw [prefixSum_eq_sum]
    exact Fintype.sum_equiv (Fintype.equivFin V).symm _ _
      (fun i => by simp [inst, unshiftedColorInstance])
  obtain ⟨hq1, _, _, hhalf, _⟩ :=
    prop_subspaceGrover inst.searchSpace_nonempty hS' hsub inst.fullColoringOracle_isPhaseOracleOn
  have hprob_eq :
      measureProb ψ (searchOutcomeSet inst.validStates) =
        Real.sin ((2 * r + 1) * searchAngle inst.searchSpace.card inst.validStates.card) ^ 2 :=
    inst.measureProb_listColoringCircuit r
  have hprob_grover :
      measureProb
        (Circuit.run
          (restrictedGroverCircuit (initUnitary inst.searchSpace inst.searchSpace_nonempty)
            inst.fullColoringOracle r)
          (zeroBits (prefixSum inst.qubits (Fintype.card V) + G.edgeFinset.card + 1)))
        (searchOutcomeSet inst.validStates) =
        Real.sin ((2 * r + 1) * searchAngle inst.searchSpace.card inst.validStates.card) ^ 2 :=
    restrictedGrover_measureProb_marked inst.searchSpace_nonempty hsub
      (preparesUniformOn_initUnitary inst.searchSpace inst.searchSpace_nonempty)
      inst.fullColoringOracle_isPhaseOracleOn r
  have hzero' : measureProb ψ (searchOutcomeSet inst.searchSpaceᶜ) = 0 :=
    restrictedGrover_measureProb_outside_eq_zero inst.searchSpace_nonempty hsub
      inst.preparesUniformOn_initUnitaryProd inst.fullColoringOracle_isPhaseOracleOn r
      disjoint_compl_left
  have hcard_le (v : V) : (L v).card ≤ (L v).max' (hne v) + 1 := by
    have hsub_range : L v ⊆ Finset.range ((L v).max' (hne v) + 1) := fun c hc =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' (L v) c hc))
    calc
      (L v).card ≤ (Finset.range ((L v).max' (hne v) + 1)).card := Finset.card_le_card hsub_range
      _ = (L v).max' (hne v) + 1 := Finset.card_range _
  have hsqrt_bound :
      Real.sqrt ((inst.searchSpace.card : ℝ) / inst.validStates.card) ≤
        ∏ v : V, Real.sqrt (((L v).max' (hne v) + 1 : ℕ) : ℝ) := by
    have h1 : (1 : ℝ) ≤ inst.validStates.card := by exact_mod_cast hS'.card_pos
    have hdiv : (inst.searchSpace.card : ℝ) / inst.validStates.card ≤ inst.searchSpace.card :=
      div_le_self (Nat.cast_nonneg _) h1
    calc
      Real.sqrt ((inst.searchSpace.card : ℝ) / inst.validStates.card)
          ≤ Real.sqrt inst.searchSpace.card := Real.sqrt_le_sqrt hdiv
      _ = Real.sqrt (∏ v : V, ((L v).card : ℝ)) := by rw [inst.card_searchSpace, Nat.cast_prod]
      _ = ∏ v : V, Real.sqrt ((L v).card : ℝ) :=
            Real.sqrt_prod Finset.univ (fun v _ => Nat.cast_nonneg _)
      _ ≤ ∏ v : V, Real.sqrt (((L v).max' (hne v) + 1 : ℕ) : ℝ) :=
            real_prod_le_prod Finset.univ (fun v _ => Real.sqrt_nonneg _)
              (fun v _ => Real.sqrt_le_sqrt (Nat.cast_le.mpr (hcard_le v)))
  exact ⟨hqubits, le_trans hq1 (mul_le_mul_of_nonneg_left hsqrt_bound (by positivity)),
    hprob_eq ▸ hprob_grover ▸ hhalf, hzero'⟩

/-- **Boundary discrepancy witness (`main.tex:97, 178-179, 193`)**:
When `0 ∈ L_v` is permitted (e.g., `L_v = {0, 1, 2, 3, 4}`), `⌈log₂ max L_v⌉ = 2` qubits provide
only `2² = 4 < 5 = |L_v|` basis states (so no injective encoding exists); and even for positive
colors `L_v = {1, 2, 3, 4}`, unshifted binary representation (`c ∈ {0, …, 2^{j_v} - 1}`) fails at
`4 = 2²`, necessitating either the `1`-based shift `c ↦ c - 1` (used in `thm_qListColoring`) or
`⌈log₂(max L_v + 1)⌉ = 3` qubits. -/
theorem unshifted_clog_max_insufficient :
    let L0 : Finset ℕ := {0, 1, 2, 3, 4}
    let L1 : Finset ℕ := {1, 2, 3, 4}
    2 ^ Nat.clog 2 (L0.max' (by decide)) < L0.card ∧
      ¬ (∀ c ∈ L1, c < 2 ^ Nat.clog 2 (L1.max' (by decide))) := by
  decide

/-! ### Classical preprocessing reductions (Section 5, `main.tex:509`) -/

/-- **Singleton-list vertex elimination (`main.tex:509`)**: if vertex `v₀` has a singleton color
list `L v₀ = {c₀}`, then `G` admits an `L`-list coloring iff `G - v₀` admits an `L'`-list
coloring where `c₀` is removed from the list of every neighbor of `v₀`. -/
theorem hasListColoring_iff_erase_singleton {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ) (v₀ : V) (c₀ : ℕ)
    (hv₀ : L v₀ = {c₀}) :
    (∃ c : V → ℕ, IsValidListColoring G L c) ↔
      ∃ c' : {v : V // v ≠ v₀} → ℕ,
        IsValidListColoring (G.induce {v : V | v ≠ v₀})
          (fun u => if G.Adj v₀ u.1 then (L u.1).erase c₀ else L u.1) c' := by
  classical
  constructor
  · rintro ⟨c, hmem, hadj⟩
    have hc₀ : c v₀ = c₀ := Finset.mem_singleton.mp (hv₀ ▸ hmem v₀)
    refine ⟨fun u => c u.1, ?_, fun {_ _} huw => hadj huw⟩
    intro u
    by_cases h : G.Adj v₀ u.1
    · simp only [h, ↓reduceIte, Finset.mem_erase]
      exact ⟨fun heq => hadj h (hc₀.trans heq.symm), hmem u.1⟩
    · simp [h, hmem u.1]
  · rintro ⟨c', hmem', hadj'⟩
    refine ⟨fun v => if hv : v = v₀ then c₀ else c' ⟨v, hv⟩, ?_, ?_⟩
    · intro v
      by_cases hv : v = v₀
      · subst hv
        simp [hv₀]
      · simp only [hv, ↓reduceDIte]
        have hu := hmem' ⟨v, hv⟩
        by_cases h : G.Adj v₀ v
        · simp only [h, ↓reduceIte, Finset.mem_erase] at hu
          exact hu.2
        · simpa [h] using hu
    · intro u w huw
      by_cases hu : u = v₀
      · subst hu
        have hw : w ≠ u := (G.ne_of_adj huw).symm
        simp only [↓reduceDIte, hw]
        have hmemw := hmem' ⟨w, hw⟩
        simp only [huw, ↓reduceIte, Finset.mem_erase] at hmemw
        exact hmemw.1.symm
      · by_cases hw : w = v₀
        · subst hw
          simp only [hu, ↓reduceDIte]
          have hmemu := hmem' ⟨u, hu⟩
          simp only [huw.symm, ↓reduceIte, Finset.mem_erase] at hmemu
          exact hmemu.1
        · simp only [hu, hw, ↓reduceDIte]
          exact hadj' (u := ⟨u, hu⟩) (v := ⟨w, hw⟩) huw

/-- **Injective color remapping invariance (`main.tex:509`)**: applying an injective relabeling
`σ : ℕ ↪ ℕ` to every vertex's list preserves list colorability. -/
theorem hasListColoring_map_iff {V : Type*} (G : SimpleGraph V) (L : V → Finset ℕ) (σ : ℕ ↪ ℕ) :
    (∃ c : V → ℕ, IsValidListColoring G L c) ↔
      ∃ c' : V → ℕ, IsValidListColoring G (fun v => (L v).map σ) c' := by
  constructor
  · rintro ⟨c, hmem, hadj⟩
    refine ⟨fun v => σ (c v), fun v => Finset.mem_map_of_mem σ (hmem v),
      fun {_ _} huv hEq => hadj huv (σ.injective hEq)⟩
  · rintro ⟨c', hmem', hadj'⟩
    have hex (v : V) : ∃ a ∈ L v, σ a = c' v := Finset.mem_map.mp (hmem' v)
    refine ⟨fun v => (hex v).choose, fun v => (hex v).choose_spec.1, fun {u v} huv hEq => ?_⟩
    apply hadj' huv
    rw [← (hex u).choose_spec.2, ← (hex v).choose_spec.2]
    exact congrArg σ hEq

end Papers.arxiv_2108_09061
