module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kei Uchizawa, Haruki Abe, "Exponential
   Lower Bounds for Threshold Circuits of Sub-Linear Depth and Energy", arXiv:2107.00223,
   https://arxiv.org/abs/2107.00223. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_00223.Defs

import CslibFrontier.Computability.Circuit.Depth
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Selective Neural Sets, Layered Circuits, and Piecewise Upper Bounds

This module formalizes Section 4.1–4.2 and Appendix 7.3 of `arXiv:2107.00223` (`disj.tex:580-632`,
`763-814`), including:

* `GateSpec`, `SelectiveNeuralSet`, `PairThresholdGate`, `PairSelectiveNeuralSet`, and `IsPiecewise`
  (`disj.tex:595-611`).
* Theorem 5 (`thm:neuralset`, `disj.tex:613-615`): every `m`-variable Boolean function is
  computable by a selective neural set of size `2 ^ m` and weight `1`.
* Balanced block partition `balancedBlock` of `Fin n` into `z` blocks.
* Unified layered threshold-circuit construction (`exists_layeredCircuit_of_neuralSets`) realizing
  Claim 3 (`clm:g^B_kl=F^B_kl`, `disj.tex:784-794`) and Lemma 1 (`lem:UB`, `disj.tex:621-630`).

## Main results

* `Papers.arxiv_2107_00223.exists_selectiveNeuralSet`: Theorem 5 (`thm:neuralset`).
* `Papers.arxiv_2107_00223.exists_layeredCircuit_of_neuralSets`: Claim 3 (`clm:g^B_kl=F^B_kl`).
* `Papers.arxiv_2107_00223.lem_UB_ceil`, `lem_UB`: Lemma 1 (`lem:UB`).
-/

public section

namespace Papers.arxiv_2107_00223

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

/-! ### Section 4.1: Selective Neural Sets and Piecewise Functions -/

/-- A single integer-weight threshold gate on `m` Boolean variables. -/
@[ext]
structure GateSpec (m : ℕ) where
  /-- Integer weight for each Boolean input variable. -/
  weight : Fin m → ℤ
  /-- Integer threshold. -/
  threshold : ℤ

/-- Integer potential of a gate specification on an input `x : Fin m → Bool`. -/
def GateSpec.potential {m : ℕ} (g : GateSpec m) (x : Fin m → Bool) : ℤ :=
  ∑ i : Fin m, g.weight i * ((x i).toNat : ℤ)

/-- Boolean output of a gate specification on `x`. -/
def GateSpec.eval {m : ℕ} (g : GateSpec m) (x : Fin m → Bool) : Bool :=
  decide (g.threshold ≤ g.potential x)

/-- Weight bound `|weight i| ≤ w` for all coordinates `i`. -/
def GateSpec.HasWeightLe {m : ℕ} (g : GateSpec m) (w : ℕ) : Prop :=
  ∀ i : Fin m, |g.weight i| ≤ (w : ℤ)

/-- A selective neural set on `m` Boolean variables (`disj.tex:610`): a finite collection of
threshold gates such that at most one gate outputs `true` on any input assignment. -/
@[ext]
structure SelectiveNeuralSet (m : ℕ) where
  /-- Number of threshold gates in the neural set. -/
  size : ℕ
  /-- Indexed family of threshold gates. -/
  gates : Fin size → GateSpec m
  /-- Selectivity: at most one gate outputs `true` on every input assignment. -/
  selective : ∀ x : Fin m → Bool,
    (Finset.univ.filter fun k : Fin size => (gates k).eval x = true).card ≤ 1

/-- A selective neural set computes `f` if no gate fires on `f⁻¹(0)` and (by selectivity)
uniquely one gate fires on `f⁻¹(1)` (`disj.tex:610`). -/
def SelectiveNeuralSet.Computes {m : ℕ} (S : SelectiveNeuralSet m)
    (f : (Fin m → Bool) → Bool) : Prop :=
  ∀ x : Fin m → Bool, f x = true ↔ ∃ k : Fin S.size, (S.gates k).eval x = true

/-- Weight bound for a selective neural set: every gate has weight at most `w`. -/
def SelectiveNeuralSet.HasWeightLe {m : ℕ} (S : SelectiveNeuralSet m) (w : ℕ) : Prop :=
  ∀ k : Fin S.size, (S.gates k).HasWeightLe w

/-- Equivalence between `SelectiveNeuralSet.Computes` and the firing-count formulation at
`disj.tex:610`: `0` active gates when `f x = false` and `1` active gate when `f x = true`. -/
theorem SelectiveNeuralSet.computes_iff_card_eq {m : ℕ} (S : SelectiveNeuralSet m)
    (f : (Fin m → Bool) → Bool) :
    S.Computes f ↔
      ∀ x : Fin m → Bool,
        (Finset.univ.filter fun k : Fin S.size => (S.gates k).eval x = true).card =
          (f x).toNat := by
  constructor
  · intro hcomp x
    have hle := S.selective x
    cases hfx : f x
    · have h0 : (Finset.univ.filter fun k : Fin S.size => (S.gates k).eval x = true) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro k _ hk
        have ht : f x = true := (hcomp x).mpr ⟨k, hk⟩
        rw [hfx] at ht
        exact Bool.false_ne_true ht
      simp [h0]
    · obtain ⟨k, hk⟩ := (hcomp x).mp hfx
      have hpos : 0 < (Finset.univ.filter fun j : Fin S.size => (S.gates j).eval x = true).card :=
        Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
      simp only [Bool.toNat_true]
      omega
  · intro hcard x
    have hc := hcard x
    constructor
    · intro hfx
      rw [hfx, Bool.toNat_true] at hc
      have hpos :
          0 < (Finset.univ.filter fun j : Fin S.size => (S.gates j).eval x = true).card := by
        rw [hc]; omega
      obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos
      exact ⟨k, (Finset.mem_filter.mp hk).2⟩
    · rintro ⟨k, hk⟩
      have hpos : 0 < (Finset.univ.filter fun j : Fin S.size => (S.gates j).eval x = true).card :=
        Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
      cases hfx : f x
      · rw [hfx, Bool.toNat_false] at hc
        omega
      · rfl

/-- The DNF indicator threshold gate for a single Boolean point `a : Fin m → Bool`, with weights
`±1` and threshold `BitString.weight a`. -/
def pointGate {m : ℕ} (a : Fin m → Bool) : GateSpec m where
  weight i := if a i then 1 else -1
  threshold := (BitString.weight a : ℤ)

/-- `pointGate a` outputs `true` if and only if `x = a`, and its potential never exceeds its
threshold. -/
theorem pointGate_potential_le {m : ℕ} (a x : Fin m → Bool) :
    (pointGate a).potential x ≤ (pointGate a).threshold := by
  simp only [GateSpec.potential, pointGate, BitString.weight_eq_sum_toNat, Nat.cast_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  cases a i <;> cases x i <;> simp

/-- `pointGate a` evaluates to `decide (x = a)`. -/
theorem pointGate_eval {m : ℕ} (a x : Fin m → Bool) :
    (pointGate a).eval x = decide (x = a) := by
  rw [GateSpec.eval, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  constructor
  · intro hle
    funext i
    by_contra hne
    have hlt : (pointGate a).potential x < (pointGate a).threshold := by
      simp only [GateSpec.potential, pointGate, BitString.weight_eq_sum_toNat, Nat.cast_sum]
      refine Finset.sum_lt_sum (fun j _ => by cases a j <;> cases x j <;> simp)
        ⟨i, Finset.mem_univ i, ?_⟩
      cases ha : a i <;> cases hx : x i <;> simp_all
    omega
  · rintro rfl
    simp only [GateSpec.potential, pointGate, BitString.weight_eq_sum_toNat, Nat.cast_sum]
    refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
    cases x i <;> simp

/-- **Theorem 5 (`thm:neuralset`, `disj.tex:613-615`)**: for any Boolean function `f` of `m`
variables, there exists a selective neural set of size `2 ^ m` and weight at most `1` that
computes `f`. -/
theorem exists_selectiveNeuralSet (m : ℕ) (f : (Fin m → Bool) → Bool) :
    ∃ S : SelectiveNeuralSet m, S.size = 2 ^ m ∧ S.HasWeightLe 1 ∧ S.Computes f := by
  let e : Fin (2 ^ m) ≃ (Fin m → Bool) := (BitString.equivFin m).symm
  let gates : Fin (2 ^ m) → GateSpec m := fun k =>
    if f (e k) = true then pointGate (e k) else ⟨fun _ => 0, 1⟩
  have heval : ∀ (k : Fin (2 ^ m)) (x : Fin m → Bool),
      (gates k).eval x = true ↔ f (e k) = true ∧ x = e k := by
    intro k x
    simp only [gates]
    by_cases hf : f (e k) = true
    · simp [hf, pointGate_eval]
    · simp [hf, GateSpec.eval, GateSpec.potential]
  refine ⟨⟨2 ^ m, gates, fun x => ?_⟩, rfl, ?_, ?_⟩
  · refine Finset.card_le_one.mpr fun k₁ hk₁ k₂ hk₂ => ?_
    have h1 := (heval k₁ x).mp (Finset.mem_filter.mp hk₁).2
    have h2 := (heval k₂ x).mp (Finset.mem_filter.mp hk₂).2
    exact e.injective (h1.2.symm.trans h2.2)
  · intro k i
    simp only [gates]
    by_cases hf : f (e k) = true
    · simp only [hf, ↓reduceIte, pointGate]
      cases e k i <;> decide
    · simp [hf]
  · intro x
    constructor
    · intro hfx
      refine ⟨e.symm x, (heval (e.symm x) x).mpr ?_⟩
      simp [hfx]
    · rintro ⟨k, hk⟩
      obtain ⟨hfk, rfl⟩ := (heval k x).mp hk
      exact hfk

/-! ### Two-Party Threshold Gates, Blocks, and Layered Circuit Construction -/

/-- A single integer-weight threshold gate taking two `n`-bit input vectors `(x, y)`. -/
@[ext]
structure PairThresholdGate (n : ℕ) where
  /-- Integer weights on `x`. -/
  wx : Fin n → ℤ
  /-- Integer weights on `y`. -/
  wy : Fin n → ℤ
  /-- Integer threshold. -/
  threshold : ℤ

/-- Integer potential of a two-party threshold gate on `(a, b)`. -/
@[expose] def PairThresholdGate.potential {n : ℕ} (g : PairThresholdGate n) (a b : Fin n → Bool) :
    ℤ :=
  (∑ i : Fin n, g.wx i * ((a i).toNat : ℤ)) + ∑ i : Fin n, g.wy i * ((b i).toNat : ℤ)

/-- Boolean output of a two-party threshold gate on `(a, b)`. -/
@[expose] def PairThresholdGate.eval {n : ℕ} (g : PairThresholdGate n) (a b : Fin n → Bool) :
    Bool :=
  decide (g.threshold ≤ g.potential a b)

/-- Expansion of `PairThresholdGate.potential` as the sum of `x`- and `y`-weighted terms. -/
theorem PairThresholdGate.potential_eq_sum {n : ℕ} (g : PairThresholdGate n) (a b : Fin n → Bool) :
    g.potential a b =
      (∑ i : Fin n, g.wx i * ((a i).toNat : ℤ)) + ∑ i : Fin n, g.wy i * ((b i).toNat : ℤ) :=
  rfl

/-- `PairThresholdGate.eval` returns `true` iff the potential reaches `g.threshold`. -/
theorem PairThresholdGate.eval_eq_true_iff {n : ℕ} (g : PairThresholdGate n) (a b : Fin n → Bool) :
    g.eval a b = true ↔ g.threshold ≤ g.potential a b := by
  rw [PairThresholdGate.eval, decide_eq_true_eq]

/-- A two-party threshold gate is supported on a block `B ⊆ Fin n` if all weights outside `B`
vanish. -/
@[expose] def PairThresholdGate.SupportedOn {n : ℕ} (g : PairThresholdGate n)
    (B : Finset (Fin n)) : Prop :=
  (∀ i ∉ B, g.wx i = 0) ∧ (∀ i ∉ B, g.wy i = 0)

/-- Weight bound `|wx i|, |wy i| ≤ w` for a two-party threshold gate. -/
@[expose] def PairThresholdGate.HasWeightLe {n : ℕ} (g : PairThresholdGate n) (w : ℕ) : Prop :=
  (∀ i : Fin n, |g.wx i| ≤ (w : ℤ)) ∧ (∀ i : Fin n, |g.wy i| ≤ (w : ℤ))

/-- Inhibition margin `M`: subtracting `M` from `g.potential a b` forces it strictly below
`g.threshold` on every input pair `(a, b)`. -/
@[expose] def PairThresholdGate.InhibitMargin {n : ℕ} (g : PairThresholdGate n) (M : ℕ) : Prop :=
  ∀ a b : Fin n → Bool, g.potential a b - (M : ℤ) < g.threshold

/-- Any non-constant-`true` gate supported on `B` with weight at most `w'` has inhibition margin
`2 * B.card * w'` (`disj.tex:796`). -/
theorem PairThresholdGate.inhibitMargin_of_supportedOn {n w' : ℕ} {B : Finset (Fin n)}
    {g : PairThresholdGate n} (hsupp : g.SupportedOn B) (hw : g.HasWeightLe w')
    (hnot1 : ∃ a₀ b₀, g.eval a₀ b₀ = false) :
    g.InhibitMargin (2 * B.card * w') := by
  obtain ⟨a₀, b₀, h0⟩ := hnot1
  have hlt0 : g.potential a₀ b₀ < g.threshold := by
    simp only [PairThresholdGate.eval, decide_eq_false_iff_not, not_le] at h0
    exact h0
  intro a b
  have hdiff : g.potential a b - g.potential a₀ b₀ ≤ (2 * B.card * w' : ℕ) := by
    have hsumx :
        (∑ i : Fin n, g.wx i * ((a i).toNat : ℤ)) -
          (∑ i : Fin n, g.wx i * ((a₀ i).toNat : ℤ)) ≤ (B.card * w' : ℤ) := by
      rw [← Finset.sum_sub_distrib]
      calc
        ∑ i : Fin n, (g.wx i * ((a i).toNat : ℤ) - g.wx i * ((a₀ i).toNat : ℤ))
            = ∑ i ∈ B, (g.wx i * ((a i).toNat : ℤ) - g.wx i * ((a₀ i).toNat : ℤ)) := by
              symm
              refine Finset.sum_subset (Finset.subset_univ B) fun i _ hi => ?_
              simp [hsupp.1 i hi]
        _ ≤ ∑ _i ∈ B, (w' : ℤ) := by
              refine Finset.sum_le_sum fun i _ => ?_
              have hwi := hw.1 i
              cases a i <;> cases a₀ i <;> simp only [Bool.toNat_false, Bool.toNat_true,
                Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, sub_zero, zero_sub, sub_self]
              · positivity
              · linarith [neg_le_abs (g.wx i)]
              · linarith [le_abs_self (g.wx i)]
              · positivity
        _ = (B.card * w' : ℤ) := by simp
    have hsumy :
        (∑ i : Fin n, g.wy i * ((b i).toNat : ℤ)) -
          (∑ i : Fin n, g.wy i * ((b₀ i).toNat : ℤ)) ≤ (B.card * w' : ℤ) := by
      rw [← Finset.sum_sub_distrib]
      calc
        ∑ i : Fin n, (g.wy i * ((b i).toNat : ℤ) - g.wy i * ((b₀ i).toNat : ℤ))
            = ∑ i ∈ B, (g.wy i * ((b i).toNat : ℤ) - g.wy i * ((b₀ i).toNat : ℤ)) := by
              symm
              refine Finset.sum_subset (Finset.subset_univ B) fun i _ hi => ?_
              simp [hsupp.2 i hi]
        _ ≤ ∑ _i ∈ B, (w' : ℤ) := by
              refine Finset.sum_le_sum fun i _ => ?_
              have hwi := hw.2 i
              cases b i <;> cases b₀ i <;> simp only [Bool.toNat_false, Bool.toNat_true,
                Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, sub_zero, zero_sub, sub_self]
              · positivity
              · linarith [neg_le_abs (g.wy i)]
              · linarith [le_abs_self (g.wy i)]
              · positivity
        _ = (B.card * w' : ℤ) := by simp
    simp only [PairThresholdGate.potential, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  linarith

/-- A selective neural set of two-party threshold gates on `{0, 1}^n × {0, 1}^n`. -/
@[ext]
structure PairSelectiveNeuralSet (n : ℕ) where
  /-- Number of gates in the neural set. -/
  size : ℕ
  /-- Indexed family of two-party threshold gates. -/
  gates : Fin size → PairThresholdGate n
  /-- Selectivity: at most one gate outputs `true` on every input pair `(a, b)`. -/
  selective : ∀ a b : Fin n → Bool,
    (Finset.univ.filter fun k : Fin size => (gates k).eval a b = true).card ≤ 1

/-- A two-party selective neural set computes `f` if
`f a b = true ↔ ∃ k, (gates k).eval a b = true`. -/
@[expose] def PairSelectiveNeuralSet.Computes {n : ℕ} (S : PairSelectiveNeuralSet n)
    (f : (Fin n → Bool) → (Fin n → Bool) → Bool) : Prop :=
  ∀ a b : Fin n → Bool, f a b = true ↔ ∃ k : Fin S.size, (S.gates k).eval a b = true

/-- All gates in `S` are supported on block `B`. -/
@[expose] def PairSelectiveNeuralSet.SupportedOn {n : ℕ} (S : PairSelectiveNeuralSet n)
    (B : Finset (Fin n)) : Prop :=
  ∀ k : Fin S.size, (S.gates k).SupportedOn B

/-- All gates in `S` have weight at most `w`. -/
@[expose] def PairSelectiveNeuralSet.HasWeightLe {n : ℕ} (S : PairSelectiveNeuralSet n)
    (w : ℕ) : Prop :=
  ∀ k : Fin S.size, (S.gates k).HasWeightLe w

/-- All gates in `S` have inhibition margin `M`. -/
@[expose] def PairSelectiveNeuralSet.HasInhibitMargin {n : ℕ} (S : PairSelectiveNeuralSet n)
    (M : ℕ) : Prop :=
  ∀ k : Fin S.size, (S.gates k).InhibitMargin M

/-- A two-party function `f` depends only on coordinates in `B ⊆ Fin n`. -/
def DependsOnBlock {n : ℕ} (B : Finset (Fin n))
    (f : (Fin n → Bool) → (Fin n → Bool) → Bool) : Prop :=
  ∀ a a' b b' : Fin n → Bool,
    (∀ i ∈ B, a i = a' i ∧ b i = b' i) → f a b = f a' b'

/-- A Boolean function `f : {0, 1}^{2n} → {0, 1}` is `z`-piecewise with pieces `f_1, ..., f_z`
on blocks `B_1, ..., B_z` (`disj.tex:595-608`). -/
def IsPiecewise {n : ℕ} (z : ℕ) (f : (Fin n → Bool) → (Fin n → Bool) → Bool)
    (B : Fin z → Finset (Fin n))
    (fs : Fin z → (Fin n → Bool) → (Fin n → Bool) → Bool) : Prop :=
  Pairwise (fun j₁ j₂ => Disjoint (B j₁) (B j₂)) ∧
  (Finset.univ.biUnion B = Finset.univ) ∧
  (∀ j : Fin z, (B j).card ≤ (n + z - 1) / z) ∧
  (∀ j : Fin z, DependsOnBlock (B j) (fs j)) ∧
  ((∀ a b, f a b = decide (∃ j : Fin z, fs j a b = true)) ∨
   (∀ a b, f a b = !decide (∃ j : Fin z, fs j a b = true)))

/-! ### Balanced Partition of `Fin n` into `z` Blocks -/

/-- Residue-class partition of `Fin n` into `z` blocks `B_j = {i : Fin n | i % z = j}`. -/
def balancedBlock (n z : ℕ) (j : Fin z) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => i.1 % z = j.1

/-- The residue-class blocks are pairwise disjoint. -/
theorem balancedBlock_pairwise_disjoint (n z : ℕ) :
    Pairwise fun j₁ j₂ : Fin z => Disjoint (balancedBlock n z j₁) (balancedBlock n z j₂) := by
  intro j₁ j₂ hne
  refine Finset.disjoint_left.mpr fun i h1 h2 => ?_
  have e1 : i.1 % z = j₁.1 := (Finset.mem_filter.mp h1).2
  have e2 : i.1 % z = j₂.1 := (Finset.mem_filter.mp h2).2
  exact hne (Fin.ext (e1.symm.trans e2))

/-- The residue-class blocks cover `Fin n` whenever `1 ≤ z`. -/
theorem balancedBlock_biUnion (n z : ℕ) (hz : 1 ≤ z) :
    Finset.univ.biUnion (balancedBlock n z) = Finset.univ := by
  ext i
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, balancedBlock, Finset.mem_filter,
    iff_true]
  exact ⟨⟨i.1 % z, Nat.mod_lt i.1 (by omega)⟩, rfl⟩

/-- Every residue-class block has cardinality at most `⌈n / z⌉ = (n + z - 1) / z`. -/
theorem card_balancedBlock_le (n z : ℕ) (hz : 1 ≤ z) (j : Fin z) :
    (balancedBlock n z j).card ≤ (n + z - 1) / z := by
  let q := (n + z - 1) / z
  have hsub : (balancedBlock n z j).image (fun i : Fin n => i.1 / z) ⊆ Finset.range q := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
    rw [Finset.mem_range]
    have hmod : i.1 % z = j.1 := (Finset.mem_filter.mp hi).2
    have hlt : i.1 < n := i.isLt
    have hdiv : i.1 / z * z ≤ i.1 := Nat.div_mul_le_self i.1 z
    have hq_mul : n + z - 1 < (q + 1) * z := by
      have h1 : z * q + (n + z - 1) % z = n + z - 1 := Nat.div_add_mod (n + z - 1) z
      have h2 := Nat.mod_lt (n + z - 1) (by omega : 0 < z)
      nlinarith
    by_contra hge
    have hge' : q ≤ i.1 / z := Nat.le_of_not_lt hge
    have : q * z ≤ i.1 := (Nat.mul_le_mul_right z hge').trans hdiv
    have hnq : n ≤ q * z := by
      cases n with
      | zero => exact Nat.zero_le _
      | succ n' =>
        have h1 : z * q + (n' + 1 + z - 1) % z = n' + 1 + z - 1 :=
          Nat.div_add_mod (n' + 1 + z - 1) z
        have h2 := Nat.mod_lt (n' + 1 + z - 1) (by omega : 0 < z)
        have h3 : n' + 1 + z - 1 = n' + z := by omega
        nlinarith
    omega
  have hinj : Set.InjOn (fun i : Fin n => i.1 / z) (balancedBlock n z j : Set (Fin n)) := by
    intro i₁ h₁ i₂ h₂ heq
    have hm₁ : i₁.1 % z = j.1 := (Finset.mem_filter.mp h₁).2
    have hm₂ : i₂.1 % z = j.1 := (Finset.mem_filter.mp h₂).2
    apply Fin.ext
    have d₁ := Nat.div_add_mod i₁.1 z
    have d₂ := Nat.div_add_mod i₂.1 z
    dsimp only at heq
    rw [heq, hm₁] at d₁
    rw [hm₂] at d₂
    omega
  calc
    (balancedBlock n z j).card
        = ((balancedBlock n z j).image (fun i : Fin n => i.1 / z)).card :=
          (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range q).card := Finset.card_le_card hsub
    _ = q := Finset.card_range q

/-- When `z ≤ n`, every residue-class block is nonempty. -/
theorem balancedBlock_nonempty (n z : ℕ) (hzn : z ≤ n) (j : Fin z) :
    (balancedBlock n z j).Nonempty := by
  refine ⟨⟨j.1, lt_of_lt_of_le j.isLt hzn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  exact Nat.mod_eq_of_lt j.isLt

/-- When `z ∣ n` and `1 ≤ z`, `(n + z - 1) / z = n / z`. -/
theorem ceil_div_eq_div_of_dvd {n z : ℕ} (hz : 1 ≤ z) (hdvd : z ∣ n) :
    (n + z - 1) / z = n / z := by
  rcases hdvd with ⟨k, rfl⟩
  cases k with
  | zero =>
    simp only [mul_zero, zero_add, Nat.zero_div]
    exact Nat.div_eq_of_lt (by omega)
  | succ k =>
    have h1 : z * (k + 1) + z - 1 = z * (k + 1) + (z - 1) := by omega
    rw [h1, Nat.mul_add_div (by omega : 0 < z), Nat.div_eq_of_lt (by omega : z - 1 < z),
      add_zero, Nat.mul_div_right _ (by omega : 0 < z)]

/-! ### Layered Threshold Circuit Builder (Claim 3 & Lemma 1 Engine) -/

/-- A single gate line in a layered circuit: reads all `2 * n` inputs with integer weights from
`gate` and all `priorCount` gates from strictly lower layers with inhibition weight `-M`. -/
private def layerGateLine {n : ℕ} (priorCount offset M : ℕ) (gate : PairThresholdGate n) :
    Line WeightedThreshold.signature (2 * n) (priorCount + offset) where
  op :=
    { arity := 2 * n + priorCount
      weight := Fin.addCases
        (fun i => match splitInputs n i with
          | .inl j => (gate.wx j : ℝ)
          | .inr j => (gate.wy j : ℝ))
        (fun _ => -(M : ℝ))
      threshold := (gate.threshold : ℝ) }
  wires := Fin.addCases Wire.input (fun j : Fin priorCount => Wire.gate (j.castAdd offset))

/-- Wires of `layerGateLine` are injective (simple DAG, no repeated edges). -/
private theorem layerGateLine_wires_injective {n : ℕ} (priorCount offset M : ℕ)
    (gate : PairThresholdGate n) :
    Function.Injective (layerGateLine priorCount offset M gate).wires := by
  intro a b hab
  revert hab
  refine Fin.addCases (fun i => ?_) (fun j => ?_) a
  · refine Fin.addCases (fun i' => ?_) (fun j' => ?_) b
    · intro h
      simp only [layerGateLine, Fin.addCases_left, Wire.input.injEq] at h
      exact congrArg (Fin.castAdd priorCount) h
    · intro h
      simp [layerGateLine] at h
  · refine Fin.addCases (fun i' => ?_) (fun j' => ?_) b
    · intro h
      simp [layerGateLine] at h
    · intro h
      simp only [layerGateLine, Fin.addCases_right, Wire.gate.injEq, Fin.castAdd_inj] at h
      exact congrArg (Fin.natAdd (2 * n)) h

/-- Every slot weight of `layerGateLine` is an integer bounded in absolute value by `max w M`. -/
private theorem layerGateLine_weights {n w M : ℕ} (priorCount offset : ℕ)
    (gate : PairThresholdGate n) (hw : gate.HasWeightLe w) :
    ∀ a, ∃ k : ℤ, (layerGateLine priorCount offset M gate).op.weight a = (k : ℝ) ∧
      |k| ≤ ((max w M : ℕ) : ℤ) := by
  intro a
  refine Fin.addCases (fun i => ?_) (fun j => ?_) a
  · simp only [layerGateLine, Fin.addCases_left]
    cases splitInputs n i with
    | inl idx =>
      exact ⟨gate.wx idx, rfl, (hw.1 idx).trans (by exact_mod_cast le_max_left w M)⟩
    | inr idx =>
      exact ⟨gate.wy idx, rfl, (hw.2 idx).trans (by exact_mod_cast le_max_left w M)⟩
  · simp only [layerGateLine, Fin.addCases_right]
    refine ⟨-(M : ℤ), by simp, ?_⟩
    rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg M)]
    exact_mod_cast le_max_right w M

/-- Evaluating `layerGateLine` on input pair `(a, b)` and prior gate valuation `z`: if all
`priorCount` lower-layer gates output `false`, it equals `gate.eval a b`; if at least one outputs
`true` and `gate.InhibitMargin M`, it outputs `false` (**Claim 3**, `clm:g^B_kl=F^B_kl`). -/
private theorem layerGateLine_eval {n : ℕ} (priorCount offset M : ℕ) (gate : PairThresholdGate n)
    (a b : Fin n → Bool) (z : Fin (priorCount + offset) → Bool) :
    (layerGateLine priorCount offset M gate).eval WeightedThreshold.interpretation
      (WeightedThreshold.inputOfSplit (splitInputs n) a b) z =
      decide ((gate.threshold : ℤ) ≤
        gate.potential a b - (M : ℤ) *
          ∑ j : Fin priorCount, ((z (j.castAdd offset)).toNat : ℤ)) := by
  change decide ((gate.threshold : ℝ) ≤
    ∑ t : Fin (2 * n + priorCount),
      (layerGateLine priorCount offset M gate).op.weight t *
        ((Wire.elim (WeightedThreshold.inputOfSplit (splitInputs n) a b) z
          ((layerGateLine priorCount offset M gate).wires t)).toNat : ℝ)) = _
  rw [Fin.sum_univ_add]
  simp only [layerGateLine, Fin.addCases_left, Fin.addCases_right, Wire.elim_input, Wire.elim_gate]
  have hinput :
      (∑ i : Fin (2 * n),
        (match splitInputs n i with | .inl j => (gate.wx j : ℝ) | .inr j => (gate.wy j : ℝ)) *
          ((WeightedThreshold.inputOfSplit (splitInputs n) a b i).toNat : ℝ)) =
      (gate.potential a b : ℝ) := by
    rw [← (splitInputs n).symm.sum_comp, Fintype.sum_sum_type]
    simp only [Equiv.apply_symm_apply, inputOfSplit_splitInputs_left,
      inputOfSplit_splitInputs_right, PairThresholdGate.potential, Int.cast_add, Int.cast_sum,
      Int.cast_mul, Int.cast_natCast]
  have hprior :
      (∑ j : Fin priorCount, -(M : ℝ) * ((z (j.castAdd offset)).toNat : ℝ)) =
      -((M : ℝ) * ((∑ j : Fin priorCount, ((z (j.castAdd offset)).toNat : ℤ) : ℤ) : ℝ)) := by
    rw [← Finset.mul_sum, neg_mul]
    push_cast
    rfl
  rw [hinput, hprior, ← sub_eq_add_neg, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  have hrhs : (gate.potential a b : ℝ) -
      (M : ℝ) * ((∑ j : Fin priorCount, ((z (j.castAdd offset)).toNat : ℤ) : ℤ) : ℝ) =
      ((gate.potential a b - (M : ℤ) *
        ∑ j : Fin priorCount, ((z (j.castAdd offset)).toNat : ℤ) : ℤ) : ℝ) := by
    push_cast
    rfl
  rw [hrhs, Int.cast_le]

/-- Append one layer of `m` parallel gates onto a program `p` of `priorCount` gates. Every gate in
the new layer reads only the original `2 * n` inputs and the `priorCount` prior gates. -/
private def appendGateLayer {n : ℕ} {priorCount : ℕ}
    (p : Program WeightedThreshold.signature (2 * n) priorCount) (M : ℕ) :
    (m : ℕ) → (Fin m → PairThresholdGate n) →
      Program WeightedThreshold.signature (2 * n) (priorCount + m)
  | 0, _ => p
  | m + 1, gs =>
      (appendGateLayer p M m (fun i => gs i.castSucc)).gate
        (layerGateLine priorCount m M (gs (Fin.last m)))

/-- Appending a layer preserves all earlier gate evaluations. -/
private theorem appendGateLayer_eval_castAdd {n priorCount m : ℕ}
    (p : Program WeightedThreshold.signature (2 * n) priorCount) (M : ℕ)
    (gs : Fin m → PairThresholdGate n) (x : Fin (2 * n) → Bool) (j : Fin priorCount) :
    (appendGateLayer p M m gs).eval WeightedThreshold.interpretation x (j.castAdd m) =
      p.eval WeightedThreshold.interpretation x j := by
  induction m with
  | zero => rfl
  | succ m ih => exact (Program.eval_gate_castSucc _ _ _ _ (j.castAdd m)).trans (ih _)

/-- Appending a layer preserves all earlier gate depths. -/
private theorem appendGateLayer_depths_castAdd {n priorCount m : ℕ}
    (p : Program WeightedThreshold.signature (2 * n) priorCount) (M : ℕ)
    (gs : Fin m → PairThresholdGate n) (j : Fin priorCount) :
    (appendGateLayer p M m gs).depths (j.castAdd m) = p.depths j := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h := Program.depthsWith_gate_castSucc 1
      (appendGateLayer p M m (fun i => gs i.castSucc))
      (layerGateLine priorCount m M (gs (Fin.last m))) (j.castAdd m)
    simp only [Program.depthsWith_one] at h
    exact h.trans (ih _)

/-- Evaluation of each newly appended gate `Fin.natAdd priorCount i` in `appendGateLayer`. -/
private theorem appendGateLayer_eval_natAdd {n priorCount m : ℕ}
    (p : Program WeightedThreshold.signature (2 * n) priorCount) (M : ℕ)
    (gs : Fin m → PairThresholdGate n) (a b : Fin n → Bool) (i : Fin m) :
    (appendGateLayer p M m gs).eval WeightedThreshold.interpretation
      (WeightedThreshold.inputOfSplit (splitInputs n) a b) (Fin.natAdd priorCount i) =
      decide (((gs i).threshold : ℤ) ≤
        (gs i).potential a b - (M : ℤ) *
          ∑ j : Fin priorCount,
            ((p.eval WeightedThreshold.interpretation
              (WeightedThreshold.inputOfSplit (splitInputs n) a b) j).toNat : ℤ)) := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · change ((appendGateLayer p M m _).gate _).eval WeightedThreshold.interpretation
        (WeightedThreshold.inputOfSplit (splitInputs n) a b) (Fin.last (priorCount + m)) = _
      rw [Program.eval_gate_last, layerGateLine_eval]
      have hsum : (∑ j : Fin priorCount,
          (((appendGateLayer p M m fun i => gs i.castSucc).eval WeightedThreshold.interpretation
            (WeightedThreshold.inputOfSplit (splitInputs n) a b) (j.castAdd m)).toNat : ℤ)) =
          ∑ j : Fin priorCount,
            ((p.eval WeightedThreshold.interpretation
              (WeightedThreshold.inputOfSplit (splitInputs n) a b) j).toNat : ℤ) :=
        Finset.sum_congr rfl fun j _ => by rw [appendGateLayer_eval_castAdd]
      rw [hsum]
    · exact (Program.eval_gate_castSucc _ _ _ _ (Fin.natAdd priorCount i')).trans (ih _ i')

/-- Depth of each newly appended gate in `appendGateLayer`: equals `1 + sup_{j} p.depths j`. -/
private theorem appendGateLayer_depths_natAdd {n priorCount m : ℕ}
    (p : Program WeightedThreshold.signature (2 * n) priorCount) (M : ℕ)
    (gs : Fin m → PairThresholdGate n) (i : Fin m) :
    (appendGateLayer p M m gs).depths (Fin.natAdd priorCount i) =
      (Finset.univ.sup fun j : Fin priorCount => p.depths j) + 1 := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · change ((appendGateLayer p M m _).gate _).depths (Fin.last (priorCount + m)) = _
      have h := Program.depthsWith_gate_last 1
        (appendGateLayer p M m (fun i => gs i.castSucc))
        (layerGateLine priorCount m M (gs (Fin.last m)))
      simp only [Program.depthsWith_one, Program.wireDepthsWith_one] at h
      rw [h, Line.depthWith_eq_sup, Pi.one_apply]
      congr 1
      apply le_antisymm
      · refine Finset.sup_le fun a _ => ?_
        refine Fin.addCases (fun _ => ?_) (fun j => ?_) a
        · simp [layerGateLine, Program.wireDepths]
        · simp only [layerGateLine, Fin.addCases_right, Program.wireDepths, Wire.elim_gate,
            appendGateLayer_depths_castAdd]
          exact Finset.le_sup (f := fun j : Fin priorCount => p.depths j) (Finset.mem_univ j)
      · refine Finset.sup_le fun j _ => ?_
        let idx : Fin (layerGateLine priorCount m M (gs (Fin.last m))).op.arity :=
          Fin.natAdd (2 * n) j
        have hle := Finset.le_sup
          (f := fun a : Fin (layerGateLine priorCount m M (gs (Fin.last m))).op.arity =>
            (appendGateLayer p M m (fun i => gs i.castSucc)).wireDepths
              ((layerGateLine priorCount m M (gs (Fin.last m))).wires a))
          (Finset.mem_univ idx)
        have hval : (appendGateLayer p M m (fun i => gs i.castSucc)).wireDepths
            ((layerGateLine priorCount m M (gs (Fin.last m))).wires idx) = p.depths j := by
          simp [idx, layerGateLine, Program.wireDepths, appendGateLayer_depths_castAdd]
        exact hval ▸ hle
    · have h := Program.depthsWith_gate_castSucc 1
        (appendGateLayer p M m (fun i => gs i.castSucc))
        (layerGateLine priorCount m M (gs (Fin.last m))) (Fin.natAdd priorCount i')
      simp only [Program.depthsWith_one] at h
      exact h.trans (ih _ i')

/-- Appending a layer preserves `HasSimpleIntWeightsLe` with bound `max w M`. -/
private theorem appendGateLayer_hasSimpleIntWeightsLe {n priorCount m w M : ℕ}
    (p : Program WeightedThreshold.signature (2 * n) priorCount)
    (hp : HasSimpleIntWeightsLe p (max w M))
    (gs : Fin m → PairThresholdGate n) (hgs : ∀ i, (gs i).HasWeightLe w) :
    HasSimpleIntWeightsLe (appendGateLayer p M m gs) (max w M) := by
  induction m with
  | zero => exact hp
  | succ m ih =>
    exact hasSimpleIntWeightsLe_gate (ih (fun i => gs i.castSucc) (fun i => hgs _))
      (layerGateLine priorCount m M (gs (Fin.last m)))
      (layerGateLine_wires_injective priorCount m M (gs (Fin.last m)))
      (layerGateLine_weights (M := M) priorCount m (gs (Fin.last m)) (hgs _))

/-- Output gate reading all `N` lower-level gates with weight `+1` / threshold `1` (OR,
`negated = false`) or weight `-1` / threshold `0` (NOR, `negated = true`) (`disj.tex:780,812`). -/
private def topGateLine (n N : ℕ) (negated : Bool) :
    Line WeightedThreshold.signature (2 * n) N where
  op :=
    { arity := N
      weight := fun _ => if negated then -1 else 1
      threshold := if negated then 0 else 1 }
  wires := Wire.gate

/-- Evaluation of `topGateLine`: tests whether any lower-level gate outputs `true` (negated if
`negated = true`). -/
private theorem topGateLine_eval (n N : ℕ) (negated : Bool)
    (x : Fin (2 * n) → Bool) (z : Fin N → Bool) :
    (topGateLine n N negated).eval WeightedThreshold.interpretation x z =
      if negated then !decide (∃ j : Fin N, z j = true) else decide (∃ j : Fin N, z j = true) := by
  change decide ((if negated then (0 : ℝ) else 1) ≤
    ∑ j : Fin N, (if negated then (-1 : ℝ) else 1) * ((z j).toNat : ℝ)) = _
  have hsum_pos : (0 : ℝ) < ∑ j : Fin N, ((z j).toNat : ℝ) ↔ ∃ j : Fin N, z j = true := by
    constructor
    · intro h
      by_contra hnone
      push Not at hnone
      have hz0 : ∀ j : Fin N, z j = false := fun j => Bool.eq_false_iff.mpr (hnone j)
      simp [hz0] at h
    · rintro ⟨j, hj⟩
      have h1 : (1 : ℝ) ≤ ∑ i : Fin N, ((z i).toNat : ℝ) := by
        calc (1 : ℝ) = ((z j).toNat : ℝ) := by simp [hj]
          _ ≤ ∑ i : Fin N, ((z i).toNat : ℝ) :=
            Finset.single_le_sum (f := fun i : Fin N => ((z i).toNat : ℝ))
              (fun i _ => Nat.cast_nonneg _) (Finset.mem_univ j)
      linarith
  have hsum_ge1 : (1 : ℝ) ≤ ∑ j : Fin N, ((z j).toNat : ℝ) ↔ ∃ j : Fin N, z j = true := by
    constructor
    · intro h
      exact hsum_pos.mp (by linarith)
    · rintro ⟨j, hj⟩
      calc (1 : ℝ) = ((z j).toNat : ℝ) := by simp [hj]
        _ ≤ ∑ i : Fin N, ((z i).toNat : ℝ) :=
          Finset.single_le_sum (f := fun i : Fin N => ((z i).toNat : ℝ))
            (fun i _ => Nat.cast_nonneg _) (Finset.mem_univ j)
  cases negated
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    exact hsum_ge1
  · simp only [↓reduceIte, neg_one_mul, Finset.sum_neg_distrib, Left.nonneg_neg_iff]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    have hnn : (0 : ℝ) ≤ ∑ j : Fin N, ((z j).toNat : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    rw [← hsum_pos]
    constructor <;> intro h <;> linarith

/-- Layered multi-level program built from `L` layers of selective neural sets (each layer having
`e1` parallel blocks). -/
private structure LayeredBuild (n L e1 : ℕ) (S : Fin L → Fin e1 → PairSelectiveNeuralSet n) where
  total : ℕ
  prog : Program WeightedThreshold.signature (2 * n) total
  total_eq : total = ∑ l : Fin L, ∑ k : Fin e1, (S l k).size
  -- Map each `(l, k, i)` to its gate index in `Fin total`.
  gateIdx : (l : Fin L) → (k : Fin e1) → Fin (S l k).size → Fin total
  gateIdx_injective : ∀ {l₁ l₂ k₁ k₂ i₁ i₂},
    gateIdx l₁ k₁ i₁ = gateIdx l₂ k₂ i₂ → l₁ = l₂ ∧ HEq k₁ k₂ ∧ HEq i₁ i₂
  gateIdx_surjective : ∀ j : Fin total, ∃ l k i, gateIdx l k i = j
  -- Claim 3 (`clm:g^B_kl=F^B_kl`): exact gate evaluation by layer.
  eval_gate : ∀ (a b : Fin n → Bool) (l : Fin L) (k : Fin e1) (i : Fin (S l k).size),
    prog.eval WeightedThreshold.interpretation
      (WeightedThreshold.inputOfSplit (splitInputs n) a b) (gateIdx l k i) =
      if ∀ (l' : Fin L), l' < l → ∀ (k' : Fin e1) (i' : Fin (S l' k').size),
          prog.eval WeightedThreshold.interpretation
            (WeightedThreshold.inputOfSplit (splitInputs n) a b) (gateIdx l' k' i') = false
      then ((S l k).gates i).eval a b else false
  depth_le : ∀ j : Fin total, prog.depths j ≤ L
  depth_eq_of_nonempty : (∀ l : Fin L, 0 < ∑ k : Fin e1, (S l k).size) →
    ∀ l k i, prog.depths (gateIdx l k i) = l.1 + 1

/-- Construct a `LayeredBuild` inductively over the number of layers `L`, given weight bound `w`
and inhibition margin `M`. -/
private noncomputable def mkLayeredBuild {n e1 w M : ℕ} :
    (L : ℕ) → (S : Fin L → Fin e1 → PairSelectiveNeuralSet n) →
    (∀ l k, (S l k).HasWeightLe w) →
    (∀ l k, (S l k).HasInhibitMargin M) →
    { B : LayeredBuild n L e1 S // HasSimpleIntWeightsLe B.prog (max w M) }
  | 0, _, _, _ =>
      ⟨{ total := 0
         prog := Program.empty
         total_eq := by simp
         gateIdx := fun l => l.elim0
         gateIdx_injective := fun {l₁} => l₁.elim0
         gateIdx_surjective := fun j => j.elim0
         eval_gate := fun _ _ l => l.elim0
         depth_le := fun j => j.elim0
         depth_eq_of_nonempty := fun _ l => l.elim0 },
        by rw [hasSimpleIntWeightsLe_iff]; intro g; exact g.elim0⟩
  | L + 1, S, hw, hM => by
      let Sprev : Fin L → Fin e1 → PairSelectiveNeuralSet n := fun l => S l.castSucc
      obtain ⟨prev, hprevW⟩ := mkLayeredBuild L Sprev (fun l k => hw l.castSucc k)
        (fun l k => hM l.castSucc k)
      -- Flatten the last layer `S (Fin.last L)` over `k : Fin e1` via `Fintype.equivFin`.
      let LastIdx := Σ k : Fin e1, Fin (S (Fin.last L) k).size
      let m : ℕ := ∑ k : Fin e1, (S (Fin.last L) k).size
      have hcard : Fintype.card LastIdx = m := by
        simp [LastIdx, m, Fintype.card_sigma, Fintype.card_fin]
      let eLast : Fin m ≃ LastIdx := (Fintype.equivFinOfCardEq hcard).symm
      let lastGates : Fin m → PairThresholdGate n :=
        fun t => (S (Fin.last L) (eLast t).1).gates (eLast t).2
      let progNew := appendGateLayer prev.prog M m lastGates
      have hnewW : HasSimpleIntWeightsLe progNew (max w M) :=
        appendGateLayer_hasSimpleIntWeightsLe prev.prog hprevW lastGates
          (fun t => hw (Fin.last L) (eLast t).1 (eLast t).2)
      let gIdx : (l : Fin (L + 1)) → (k : Fin e1) → Fin (S l k).size → Fin (prev.total + m) :=
        Fin.lastCases
          (fun k i => Fin.natAdd prev.total (eLast.symm ⟨k, i⟩))
          (fun l k i => (prev.gateIdx l k i).castAdd m)
      refine ⟨{
        total := prev.total + m
        prog := progNew
        total_eq := by
          rw [Fin.sum_univ_castSucc, prev.total_eq]
        gateIdx := gIdx
        gateIdx_injective := by
          have hmain :
              ∀ (l₁ : Fin (L + 1)) (k₁ : Fin e1) (i₁ : Fin (S l₁ k₁).size)
                (l₂ : Fin (L + 1)) (k₂ : Fin e1) (i₂ : Fin (S l₂ k₂).size),
                gIdx l₁ k₁ i₁ = gIdx l₂ k₂ i₂ → l₁ = l₂ ∧ HEq k₁ k₂ ∧ HEq i₁ i₂ := by
            intro l₁
            refine Fin.lastCases (motive := fun x =>
              ∀ (k₁ : Fin e1) (i₁ : Fin (S x k₁).size)
                (l₂ : Fin (L + 1)) (k₂ : Fin e1) (i₂ : Fin (S l₂ k₂).size),
                gIdx x k₁ i₁ = gIdx l₂ k₂ i₂ → x = l₂ ∧ HEq k₁ k₂ ∧ HEq i₁ i₂)
              (fun k₁ i₁ l₂ => ?_) (fun l₁' k₁ i₁ l₂ => ?_) l₁
            · refine Fin.lastCases (motive := fun y =>
                ∀ (k₂ : Fin e1) (i₂ : Fin (S y k₂).size),
                  gIdx (Fin.last L) k₁ i₁ = gIdx y k₂ i₂ →
                    Fin.last L = y ∧ HEq k₁ k₂ ∧ HEq i₁ i₂)
                (fun k₂ i₂ h => ?_) (fun l₂' k₂ i₂ h => ?_) l₂
              · simp only [gIdx, Fin.lastCases_last, Fin.natAdd_inj] at h
                have hsig := eLast.symm.injective h
                cases hsig
                exact ⟨rfl, HEq.rfl, HEq.rfl⟩
              · simp only [gIdx, Fin.lastCases_last, Fin.lastCases_castSucc] at h
                have hval := congrArg Fin.val h
                simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
                omega
            · refine Fin.lastCases (motive := fun y =>
                ∀ (k₂ : Fin e1) (i₂ : Fin (S y k₂).size),
                  gIdx l₁'.castSucc k₁ i₁ = gIdx y k₂ i₂ →
                    l₁'.castSucc = y ∧ HEq k₁ k₂ ∧ HEq i₁ i₂)
                (fun k₂ i₂ h => ?_) (fun l₂' k₂ i₂ h => ?_) l₂
              · simp only [gIdx, Fin.lastCases_last, Fin.lastCases_castSucc] at h
                have hval := congrArg Fin.val h
                simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
                omega
              · simp only [gIdx, Fin.lastCases_castSucc, Fin.castAdd_inj] at h
                obtain ⟨rfl, hk, hi⟩ := prev.gateIdx_injective h
                exact ⟨rfl, hk, hi⟩
          intro l₁ l₂ k₁ k₂ i₁ i₂ heq
          exact hmain l₁ k₁ i₁ l₂ k₂ i₂ heq
        gateIdx_surjective := by
          intro j
          refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
          · obtain ⟨l, k, i, hl⟩ := prev.gateIdx_surjective j₁
            exact ⟨l.castSucc, k, i, by simp [gIdx, hl]⟩
          · exact ⟨Fin.last L, (eLast j₂).1, (eLast j₂).2, by simp [gIdx]⟩
        eval_gate := by
          intro a b l k i
          revert k i
          refine Fin.lastCases (fun k i => ?_) (fun l' k i => ?_) l
          · have hlast_eq : lastGates (eLast.symm ⟨k, i⟩) = (S (Fin.last L) k).gates i := by
              dsimp only [lastGates]
              rw [Equiv.apply_symm_apply]
            have hg_last : gIdx (Fin.last L) k i = Fin.natAdd prev.total (eLast.symm ⟨k, i⟩) := by
              simp [gIdx]
            rw [hg_last, appendGateLayer_eval_natAdd, hlast_eq]
            have hcond :
                (∀ (l' : Fin (L + 1)), l' < Fin.last L → ∀ k' i',
                  progNew.eval WeightedThreshold.interpretation
                    (WeightedThreshold.inputOfSplit (splitInputs n) a b)
                    (gIdx l' k' i') = false) ↔
                (∀ j : Fin prev.total,
                  prev.prog.eval WeightedThreshold.interpretation
                    (WeightedThreshold.inputOfSplit (splitInputs n) a b) j = false) := by
              constructor
              · intro hall j
                obtain ⟨l', k', i', rfl⟩ := prev.gateIdx_surjective j
                have h := hall l'.castSucc (Fin.castSucc_lt_last l') k' i'
                simpa [gIdx, progNew, appendGateLayer_eval_castAdd] using h
              · intro hall l' hl' k' i'
                obtain ⟨l₀, rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt hl')
                simpa [gIdx, progNew, appendGateLayer_eval_castAdd] using
                  hall (prev.gateIdx l₀ k' i')
            by_cases hall : ∀ j : Fin prev.total,
                prev.prog.eval WeightedThreshold.interpretation
                  (WeightedThreshold.inputOfSplit (splitInputs n) a b) j = false
            · have hall' := hcond.mpr hall
              have hite : (if ∀ l' < Fin.last L, ∀ k' i',
                  progNew.eval WeightedThreshold.interpretation
                    (WeightedThreshold.inputOfSplit (splitInputs n) a b) (gIdx l' k' i') = false
                  then ((S (Fin.last L) k).gates i).eval a b else false) =
                  ((S (Fin.last L) k).gates i).eval a b := by
                split_ifs; rfl
              rw [hite]
              simp only [hall, Bool.toNat_false, Nat.cast_zero, Finset.sum_const_zero, mul_zero,
                sub_zero]
              rfl
            · have hall' : ¬ ∀ (l' : Fin (L + 1)), l' < Fin.last L → ∀ k' i',
                  progNew.eval WeightedThreshold.interpretation
                    (WeightedThreshold.inputOfSplit (splitInputs n) a b)
                    (gIdx l' k' i') = false :=
                fun h => hall (hcond.mp h)
              have hite : (if ∀ l' < Fin.last L, ∀ k' i',
                  progNew.eval WeightedThreshold.interpretation
                    (WeightedThreshold.inputOfSplit (splitInputs n) a b) (gIdx l' k' i') = false
                  then ((S (Fin.last L) k).gates i).eval a b else false) = false := by
                split_ifs; rfl
              rw [hite, decide_eq_false_iff_not, not_le]
              push Not at hall
              obtain ⟨j₀, hj₀⟩ := hall
              have hj₀t : prev.prog.eval WeightedThreshold.interpretation
                  (WeightedThreshold.inputOfSplit (splitInputs n) a b) j₀ = true :=
                Bool.eq_true_of_not_eq_false hj₀
              have hsum_ge1 : (1 : ℤ) ≤ ∑ j : Fin prev.total,
                  ((prev.prog.eval WeightedThreshold.interpretation
                    (WeightedThreshold.inputOfSplit (splitInputs n) a b) j).toNat : ℤ) := by
                calc (1 : ℤ) = ((prev.prog.eval WeightedThreshold.interpretation
                      (WeightedThreshold.inputOfSplit (splitInputs n) a b) j₀).toNat : ℤ) := by
                        simp [hj₀t]
                  _ ≤ _ := Finset.single_le_sum
                    (f := fun j : Fin prev.total =>
                      ((prev.prog.eval WeightedThreshold.interpretation
                        (WeightedThreshold.inputOfSplit (splitInputs n) a b) j).toNat : ℤ))
                    (fun _ _ => Int.natCast_nonneg _) (Finset.mem_univ j₀)
              have hM_mul : (M : ℤ) ≤ (M : ℤ) * ∑ j : Fin prev.total,
                  ((prev.prog.eval WeightedThreshold.interpretation
                    (WeightedThreshold.inputOfSplit (splitInputs n) a b) j).toNat : ℤ) :=
                le_mul_of_one_le_right (Int.natCast_nonneg M) hsum_ge1
              have hmarg := hM (Fin.last L) k i a b
              omega
          · have hg_cast : gIdx l'.castSucc k i = (prev.gateIdx l' k i).castAdd m := by
              simp [gIdx]
            rw [hg_cast, appendGateLayer_eval_castAdd, prev.eval_gate a b l' k i]
            have hcond :
                (∀ l'' : Fin L, l'' < l' → ∀ k' i',
                  prev.prog.eval WeightedThreshold.interpretation
                    (WeightedThreshold.inputOfSplit (splitInputs n) a b)
                    (prev.gateIdx l'' k' i') = false) ↔
                (∀ l'' : Fin (L + 1), l'' < l'.castSucc → ∀ k' i',
                  progNew.eval WeightedThreshold.interpretation
                    (WeightedThreshold.inputOfSplit (splitInputs n) a b)
                    (gIdx l'' k' i') = false) := by
              constructor
              · intro h l'' hl'' k' i'
                have hlt_last : l'' ≠ Fin.last L :=
                  ne_of_lt (lt_trans hl'' (Fin.castSucc_lt_last l'))
                obtain ⟨l₀, rfl⟩ := Fin.exists_castSucc_eq.mpr hlt_last
                simpa [gIdx, progNew, appendGateLayer_eval_castAdd] using
                  h l₀ (Fin.castSucc_lt_castSucc_iff.mp hl'') k' i'
              · intro h l'' hl'' k' i'
                simpa [gIdx, progNew, appendGateLayer_eval_castAdd] using
                  h l''.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hl'') k' i'
            by_cases hc : ∀ l'' : Fin L, l'' < l' → ∀ k' i',
                prev.prog.eval WeightedThreshold.interpretation
                  (WeightedThreshold.inputOfSplit (splitInputs n) a b)
                  (prev.gateIdx l'' k' i') = false
            · have hc' := hcond.mp hc
              have hL : (if ∀ l'' < l', ∀ k' i',
                  prev.prog.eval WeightedThreshold.interpretation
                    (WeightedThreshold.inputOfSplit (splitInputs n) a b)
                    (prev.gateIdx l'' k' i') = false
                  then ((Sprev l' k).gates i).eval a b else false) =
                  ((S l'.castSucc k).gates i).eval a b := by
                split_ifs; rfl
              have hR : (if ∀ l'' < l'.castSucc, ∀ k' i',
                  progNew.eval WeightedThreshold.interpretation
                    (WeightedThreshold.inputOfSplit (splitInputs n) a b) (gIdx l'' k' i') = false
                  then ((S l'.castSucc k).gates i).eval a b else false) =
                  ((S l'.castSucc k).gates i).eval a b := by
                split_ifs; rfl
              rw [hL, hR]
            · have hc' := mt hcond.mpr hc
              have hL : (if ∀ l'' < l', ∀ k' i',
                  prev.prog.eval WeightedThreshold.interpretation
                    (WeightedThreshold.inputOfSplit (splitInputs n) a b)
                    (prev.gateIdx l'' k' i') = false
                  then ((Sprev l' k).gates i).eval a b else false) = false := by
                split_ifs; rfl
              have hR : (if ∀ l'' < l'.castSucc, ∀ k' i',
                  progNew.eval WeightedThreshold.interpretation
                    (WeightedThreshold.inputOfSplit (splitInputs n) a b) (gIdx l'' k' i') = false
                  then ((S l'.castSucc k).gates i).eval a b else false) = false := by
                split_ifs; rfl
              rw [hL, hR]
        depth_le := by
          intro j
          refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
          · rw [appendGateLayer_depths_castAdd]
            exact (prev.depth_le j₁).trans (Nat.le_succ L)
          · rw [appendGateLayer_depths_natAdd]
            exact Nat.add_le_add_right (Finset.sup_le fun r _ => prev.depth_le r) 1
        depth_eq_of_nonempty := by
          intro hne l k i
          have hne_prev : ∀ l₀ : Fin L, 0 < ∑ k : Fin e1, (Sprev l₀ k).size :=
            fun l₀ => hne l₀.castSucc
          revert k i
          refine Fin.lastCases (fun k i => ?_) (fun l' k i => ?_) l
          · simp only [gIdx, Fin.lastCases_last, Fin.val_last]
            rw [appendGateLayer_depths_natAdd]
            congr 1
            cases L with
            | zero =>
              have h0 : prev.total = 0 := by rw [prev.total_eq]; simp
              have hempty : (Finset.univ : Finset (Fin prev.total)) = ∅ := by
                ext x; exact absurd x.isLt (by omega)
              simp [hempty]
            | succ L' =>
              apply le_antisymm
              · exact Finset.sup_le fun r _ => prev.depth_le r
              · have hpos := hne_prev (Fin.last L')
                obtain ⟨k₀, _, hk₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hpos)
                let i₀ : Fin (Sprev (Fin.last L') k₀).size := ⟨0, Nat.pos_of_ne_zero hk₀⟩
                have hdep := prev.depth_eq_of_nonempty hne_prev (Fin.last L') k₀ i₀
                have hle := Finset.le_sup (f := fun r : Fin prev.total => prev.prog.depths r)
                  (Finset.mem_univ (prev.gateIdx (Fin.last L') k₀ i₀))
                simpa [hdep] using hle
          · simp only [gIdx, Fin.lastCases_castSucc, Fin.val_castSucc]
            rw [appendGateLayer_depths_castAdd]
            exact prev.depth_eq_of_nonempty hne_prev l' k i
      }, hnewW⟩

/-- Unified layered threshold circuit builder: given `2 ≤ e`, `2 ≤ d`, selective neural sets
`S : Fin (d - 1) → Fin (e - 1) → PairSelectiveNeuralSet n` computing `fs` with weight `≤ w'` and
inhibition margin `M`, produces a single-output threshold circuit computing `⋁ fs` (or `¬ ⋁ fs`
when `negated = true`) with size `(∑ l k, (S l k).size) + 1`, depth `≤ d` (and `= d` if every
layer is nonempty), energy `≤ e`, and simple-DAG integer weights bounded by `max (max w' M) 1`. -/
theorem exists_layeredCircuit_of_neuralSets {n e d w' M : ℕ}
    (he : 2 ≤ e) (hd : 2 ≤ d) (negated : Bool)
    (fs : Fin (d - 1) → Fin (e - 1) → (Fin n → Bool) → (Fin n → Bool) → Bool)
    (S : Fin (d - 1) → Fin (e - 1) → PairSelectiveNeuralSet n)
    (hcomp : ∀ l k, (S l k).Computes (fs l k))
    (hw : ∀ l k, (S l k).HasWeightLe w')
    (hM : ∀ l k, (S l k).HasInhibitMargin M) :
    ∃ c : ThresholdCircuit n,
      HasGateOutput c ∧
      c.size = (∑ l : Fin (d - 1), ∑ k : Fin (e - 1), (S l k).size) + 1 ∧
      c.depth ≤ d ∧
      ((∀ l : Fin (d - 1), 0 < ∑ k : Fin (e - 1), (S l k).size) → c.depth = d) ∧
      energy c ≤ e ∧
      HasSimpleIntWeightsLe c.program (max (max w' M) 1) ∧
      Computes c (fun a b =>
        if negated then !decide (∃ l k, fs l k a b = true)
        else decide (∃ l k, fs l k a b = true)) := by
  classical
  obtain ⟨B, hBW⟩ := mkLayeredBuild (d - 1) S hw hM
  let progTop := B.prog.gate (topGateLine n B.total negated)
  let c : ThresholdCircuit n := ⟨progTop, fun _ => .gate (Fin.last B.total)⟩
  have hcast_eval : ∀ x (j : Fin B.total),
      c.program.eval WeightedThreshold.interpretation x j.castSucc =
        B.prog.eval WeightedThreshold.interpretation x j :=
    fun x j => Program.eval_gate_castSucc B.prog (topGateLine n B.total negated) _ x j
  have hlast_eval : ∀ a b : Fin n → Bool,
      evalPair c a b =
        if negated then
          !decide (∃ j : Fin B.total,
            B.prog.eval WeightedThreshold.interpretation
              (WeightedThreshold.inputOfSplit (splitInputs n) a b) j = true)
        else
          decide (∃ j : Fin B.total,
            B.prog.eval WeightedThreshold.interpretation
              (WeightedThreshold.inputOfSplit (splitInputs n) a b) j = true) := by
    intro a b
    rw [evalPair_of_output_eq_gate (rfl : c.outputs 0 = .gate (Fin.last B.total))]
    exact (Program.eval_gate_last B.prog (topGateLine n B.total negated) _ _).trans
      (topGateLine_eval n B.total negated _ _)
  -- Key equivalence: some gate in `B.prog` fires iff some `fs l k a b = true`.
  have hsome_iff : ∀ a b : Fin n → Bool,
      (∃ j : Fin B.total,
        B.prog.eval WeightedThreshold.interpretation
          (WeightedThreshold.inputOfSplit (splitInputs n) a b) j = true) ↔
      (∃ l k, fs l k a b = true) := by
    intro a b
    constructor
    · rintro ⟨j, hj⟩
      obtain ⟨l, k, i, rfl⟩ := B.gateIdx_surjective j
      rw [B.eval_gate] at hj
      split_ifs at hj with hlower
      exact ⟨l, k, (hcomp l k a b).mpr ⟨i, hj⟩⟩
    · rintro ⟨l₀, k₀, hlk₀⟩
      let activeLs : Finset (Fin (d - 1)) :=
        Finset.univ.filter fun l => ∃ k, fs l k a b = true
      have hne : activeLs.Nonempty := ⟨l₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k₀, hlk₀⟩⟩
      let lmin := activeLs.min' hne
      have hlmin_mem : lmin ∈ activeLs := Finset.min'_mem activeLs hne
      obtain ⟨kmin, hkmin⟩ := (Finset.mem_filter.mp hlmin_mem).2
      obtain ⟨imin, himin⟩ := (hcomp lmin kmin a b).mp hkmin
      have hlower_zero : ∀ l' : Fin (d - 1), l' < lmin → ∀ k' i',
          B.prog.eval WeightedThreshold.interpretation
            (WeightedThreshold.inputOfSplit (splitInputs n) a b) (B.gateIdx l' k' i') = false := by
        intro l' hl' k' i'
        rw [B.eval_gate]
        split_ifs with h
        · by_contra hne_f
          have ht : ((S l' k').gates i').eval a b = true := Bool.eq_true_of_not_eq_false hne_f
          have hf : fs l' k' a b = true := (hcomp l' k' a b).mpr ⟨i', ht⟩
          have hmem : l' ∈ activeLs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, k', hf⟩
          exact absurd (Finset.min'_le activeLs l' hmem) (not_le_of_gt hl')
        · rfl
      refine ⟨B.gateIdx lmin kmin imin, ?_⟩
      rw [B.eval_gate]
      have h1 : (if ∀ l' : Fin (d - 1), l' < lmin → ∀ k' i',
          B.prog.eval WeightedThreshold.interpretation
            (WeightedThreshold.inputOfSplit (splitInputs n) a b) (B.gateIdx l' k' i') = false
          then ((S lmin kmin).gates imin).eval a b else false) =
          ((S lmin kmin).gates imin).eval a b := by
        split_ifs; rfl
      rw [h1]
      exact himin
  -- Energy bound `energy c ≤ e`.
  have henergy : energy c ≤ e := by
    rw [energy_le_iff]
    intro x
    let a : Fin n → Bool := fun i => x ((splitInputs n).symm (.inl i))
    let b : Fin n → Bool := fun i => x ((splitInputs n).symm (.inr i))
    have hx : WeightedThreshold.inputOfSplit (splitInputs n) a b = x := by
      funext i
      cases hsp : splitInputs n i with
      | inl j =>
        simp only [WeightedThreshold.inputOfSplit, Function.comp_apply, hsp, Sum.elim_inl, a]
        rw [← hsp, Equiv.symm_apply_apply]
      | inr j =>
        simp only [WeightedThreshold.inputOfSplit, Function.comp_apply, hsp, Sum.elim_inr, b]
        rw [← hsp, Equiv.symm_apply_apply]
    rw [← hx, BitString.weight_eq_sum_toNat, Fin.sum_univ_castSucc]
    simp only [hcast_eval]
    have htop_le1 : (c.program.eval WeightedThreshold.interpretation
        (WeightedThreshold.inputOfSplit (splitInputs n) a b) (Fin.last B.total)).toNat ≤ 1 := by
      cases c.program.eval WeightedThreshold.interpretation
        (WeightedThreshold.inputOfSplit (splitInputs n) a b) (Fin.last B.total) <;> decide
    -- Bound active gates in `B.prog` by `e - 1`.
    have hbody_le : ∑ j : Fin B.total,
        (B.prog.eval WeightedThreshold.interpretation
          (WeightedThreshold.inputOfSplit (splitInputs n) a b) j).toNat ≤ e - 1 := by
      by_cases hany : ∃ j : Fin B.total,
          B.prog.eval WeightedThreshold.interpretation
            (WeightedThreshold.inputOfSplit (splitInputs n) a b) j = true
      · let activeLayers : Finset (Fin (d - 1)) := Finset.univ.filter fun l =>
          ∃ k i, B.prog.eval WeightedThreshold.interpretation
            (WeightedThreshold.inputOfSplit (splitInputs n) a b) (B.gateIdx l k i) = true
        have hne : activeLayers.Nonempty := by
          obtain ⟨j, hj⟩ := hany
          obtain ⟨l, k, i, rfl⟩ := B.gateIdx_surjective j
          exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, i, hj⟩⟩
        let lstar := activeLayers.min' hne
        -- Every active gate in `B.prog` lies in layer `lstar`.
        have honly_lstar : ∀ j : Fin B.total,
            B.prog.eval WeightedThreshold.interpretation
              (WeightedThreshold.inputOfSplit (splitInputs n) a b) j = true →
            ∃ k i, B.gateIdx lstar k i = j ∧ ((S lstar k).gates i).eval a b = true := by
          intro j hj
          obtain ⟨l, k, i, rfl⟩ := B.gateIdx_surjective j
          have hmem : l ∈ activeLayers := Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, i, hj⟩
          have hge : lstar ≤ l := Finset.min'_le activeLayers l hmem
          have heql : l = lstar := by
            by_contra hne_l
            have hlt : lstar < l := lt_of_le_of_ne hge (Ne.symm hne_l)
            obtain ⟨k₀, i₀, hki₀⟩ := (Finset.mem_filter.mp (Finset.min'_mem activeLayers hne)).2
            rw [B.eval_gate] at hj
            have hnot : ¬ ∀ l' : Fin (d - 1), l' < l → ∀ k' i',
                B.prog.eval WeightedThreshold.interpretation
                  (WeightedThreshold.inputOfSplit (splitInputs n) a b)
                  (B.gateIdx l' k' i') = false := by
              intro hall
              have := hall lstar hlt k₀ i₀
              rw [hki₀] at this
              exact Bool.noConfusion this
            have hf : (if ∀ l' : Fin (d - 1), l' < l → ∀ k' i',
                B.prog.eval WeightedThreshold.interpretation
                  (WeightedThreshold.inputOfSplit (splitInputs n) a b)
                  (B.gateIdx l' k' i') = false
                then ((S l k).gates i).eval a b else false) = false := by
              split_ifs; rfl
            rw [hf] at hj
            exact Bool.noConfusion hj
          subst heql
          rw [B.eval_gate] at hj
          by_cases hc : ∀ l' : Fin (d - 1), l' < lstar → ∀ k' i',
              B.prog.eval WeightedThreshold.interpretation
                (WeightedThreshold.inputOfSplit (splitInputs n) a b) (B.gateIdx l' k' i') = false
          · have ht : (if ∀ l' : Fin (d - 1), l' < lstar → ∀ k' i',
                B.prog.eval WeightedThreshold.interpretation
                  (WeightedThreshold.inputOfSplit (splitInputs n) a b)
                  (B.gateIdx l' k' i') = false
                then ((S lstar k).gates i).eval a b else false) =
                ((S lstar k).gates i).eval a b := by
              split_ifs; rfl
            rw [ht] at hj
            exact ⟨k, i, rfl, hj⟩
          · have hf : (if ∀ l' : Fin (d - 1), l' < lstar → ∀ k' i',
                B.prog.eval WeightedThreshold.interpretation
                  (WeightedThreshold.inputOfSplit (splitInputs n) a b)
                  (B.gateIdx l' k' i') = false
                then ((S lstar k).gates i).eval a b else false) = false := by
              split_ifs; rfl
            rw [hf] at hj
            exact Bool.noConfusion hj
        -- Map active gates injectively into `Fin (e - 1)` using selectivity of `S lstar k`.
        let activeGates := Finset.univ.filter fun j : Fin B.total =>
          B.prog.eval WeightedThreshold.interpretation
            (WeightedThreshold.inputOfSplit (splitInputs n) a b) j = true
        have hsum_eq : ∑ j : Fin B.total,
            (B.prog.eval WeightedThreshold.interpretation
              (WeightedThreshold.inputOfSplit (splitInputs n) a b) j).toNat =
            activeGates.card := by
          rw [Finset.card_filter]
          refine Finset.sum_congr rfl fun j _ => ?_
          cases B.prog.eval WeightedThreshold.interpretation
            (WeightedThreshold.inputOfSplit (splitInputs n) a b) j <;> rfl
        rw [hsum_eq]
        have hsub : activeGates ⊆ Finset.univ.biUnion fun k : Fin (e - 1) =>
            (Finset.univ.filter fun i : Fin (S lstar k).size =>
              ((S lstar k).gates i).eval a b = true).image (B.gateIdx lstar k) := by
          intro j hj
          obtain ⟨k, i, rfl, hi⟩ := honly_lstar j (Finset.mem_filter.mp hj).2
          exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _,
            Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩⟩
        calc
          activeGates.card
              ≤ (Finset.univ.biUnion fun k : Fin (e - 1) =>
                  (Finset.univ.filter fun i : Fin (S lstar k).size =>
                    ((S lstar k).gates i).eval a b = true).image (B.gateIdx lstar k)).card :=
                Finset.card_le_card hsub
          _ ≤ ∑ k : Fin (e - 1),
                ((Finset.univ.filter fun i : Fin (S lstar k).size =>
                  ((S lstar k).gates i).eval a b = true).image (B.gateIdx lstar k)).card :=
                Finset.card_biUnion_le
          _ ≤ ∑ k : Fin (e - 1),
                (Finset.univ.filter fun i : Fin (S lstar k).size =>
                  ((S lstar k).gates i).eval a b = true).card :=
                Finset.sum_le_sum fun _ _ => Finset.card_image_le
          _ ≤ ∑ _k : Fin (e - 1), 1 :=
                Finset.sum_le_sum fun k _ => (S lstar k).selective a b
          _ = e - 1 := by simp
      · push Not at hany
        have hz : ∀ j : Fin B.total,
            B.prog.eval WeightedThreshold.interpretation
              (WeightedThreshold.inputOfSplit (splitInputs n) a b) j = false :=
          fun j => Bool.eq_false_iff.mpr (hany j)
        simp [hz]
    omega
  -- Depth bounds.
  have hdepth_top : c.depth = (Finset.univ.sup fun j : Fin B.total => B.prog.depths j) + 1 := by
    have h1 := c.depthWith_eq_sup 1
    rw [Circuit.depthWith_one] at h1
    rw [h1]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sup_singleton, c,
      Program.wireDepthsWith_one, Program.wireDepths, Wire.elim_gate]
    have h2 := Program.depthsWith_gate_last 1 B.prog (topGateLine n B.total negated)
    simp only [Program.depthsWith_one, Program.wireDepthsWith_one] at h2
    rw [h2, Line.depthWith_eq_sup, Pi.one_apply]
    rfl
  have hdepth_le : c.depth ≤ d := by
    rw [hdepth_top]
    have hsup : (Finset.univ.sup fun j : Fin B.total => B.prog.depths j) ≤ d - 1 :=
      Finset.sup_le fun j _ => B.depth_le j
    omega
  have hdepth_eq : (∀ l : Fin (d - 1), 0 < ∑ k : Fin (e - 1), (S l k).size) → c.depth = d := by
    intro hne
    rw [hdepth_top]
    have hdm1 : 0 < d - 1 := by omega
    let lLast : Fin (d - 1) := ⟨d - 2, by omega⟩
    have hpos := hne lLast
    obtain ⟨k₀, _, hk₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hpos)
    let i₀ : Fin (S lLast k₀).size := ⟨0, Nat.pos_of_ne_zero hk₀⟩
    have hsup_ge : d - 1 ≤ Finset.univ.sup fun j : Fin B.total => B.prog.depths j := by
      have hdep := B.depth_eq_of_nonempty hne lLast k₀ i₀
      have hle := Finset.le_sup (f := fun j : Fin B.total => B.prog.depths j)
        (Finset.mem_univ (B.gateIdx lLast k₀ i₀))
      have hv : lLast.1 + 1 = d - 1 := by simp [lLast]; omega
      omega
    have hsup_le : (Finset.univ.sup fun j : Fin B.total => B.prog.depths j) ≤ d - 1 :=
      Finset.sup_le fun j _ => B.depth_le j
    omega
  -- Weight bound.
  have hweight : HasSimpleIntWeightsLe c.program (max (max w' M) 1) := by
    refine hasSimpleIntWeightsLe_gate (hBW.mono (le_max_left (max w' M) 1))
      (topGateLine n B.total negated) (fun _ _ h => Wire.gate.inj h) (fun _ => ?_)
    dsimp only [topGateLine]
    cases negated
    · exact ⟨1, by simp, by exact_mod_cast le_max_right (max w' M) 1⟩
    · refine ⟨-1, by simp, ?_⟩
      rw [abs_neg, abs_one]
      exact_mod_cast le_max_right (max w' M) 1
  refine ⟨c, hasGateOutput_iff.mpr ⟨Fin.last B.total, rfl⟩, by simp [c, B.total_eq], hdepth_le,
    hdepth_eq, henergy, hweight, computes_iff.mpr fun a b => ?_⟩
  rw [hlast_eval]
  cases negated <;> simp [hsome_iff a b]

/-- A 1-gate constant threshold circuit computing `fun _ _ => val` with size `1`, depth `1`,
energy `≤ 1`, and weight `0`. -/
private theorem exists_const_thresholdCircuit (n : ℕ) (val : Bool) :
    ∃ c : ThresholdCircuit n,
      HasGateOutput c ∧ c.size = 1 ∧ c.depth = 1 ∧ energy c ≤ 1 ∧
      HasSimpleIntWeightsLe c.program 0 ∧ Computes c (fun _ _ => val) := by
  let line : Line WeightedThreshold.signature (2 * n) 0 :=
    ⟨⟨0, Fin.elim0, if val then 0 else 1⟩, Fin.elim0⟩
  let c : ThresholdCircuit n := ⟨Program.empty.gate line, fun _ => .gate 0⟩
  have hev : ∀ x, c.program.eval WeightedThreshold.interpretation x 0 = val := by
    intro x
    change decide ((if val then (0 : ℝ) else 1) ≤ ∑ a : Fin 0, _) = val
    cases val <;> simp
  refine ⟨c, hasGateOutput_iff.mpr ⟨0, rfl⟩, rfl, rfl, ?_, ?_, computes_iff.mpr fun a b => ?_⟩
  · rw [energy_le_iff]
    intro x
    rw [BitString.weight_eq_sum_toNat, Fin.sum_univ_one, hev]
    cases val <;> decide
  · exact hasSimpleIntWeightsLe_gate (hasSimpleIntWeightsLe_iff.mpr fun g => g.elim0) line
      (fun a => a.elim0) (fun a => a.elim0)
  · rw [evalPair_of_output_eq_gate (rfl : c.outputs 0 = .gate 0)]
    exact hev _

/-! ### Lemma 1 (`lem:UB`): Piecewise Threshold Circuit Upper Bound -/

/-- **Lemma 1 (`lem:UB`, general ceiling version, `disj.tex:621-630`, proof `disj.tex:763-814`)**:
for any `2 ≤ e`, `2 ≤ d`, `1 ≤ n`, and `z = (e - 1) * (d - 1)`, if `f` is `z`-piecewise with pieces
`fs` on blocks `B`, and each `fs j` is computed by a selective neural set supported on `B j` of
size `≤ s'` and weight `≤ w'`, then `f` is computable by a threshold circuit of size `≤ z * s' + 1`,
depth `≤ d`, energy `≤ e`, and weight `≤ 2 * ⌈n / z⌉ * w'` (using `q = (n + z - 1) / z`). -/
theorem lem_UB_ceil {n e d s' w' : ℕ} (hn : 1 ≤ n) (he : 2 ≤ e) (hd : 2 ≤ d)
    (f : (Fin n → Bool) → (Fin n → Bool) → Bool)
    (B : Fin ((e - 1) * (d - 1)) → Finset (Fin n))
    (fs : Fin ((e - 1) * (d - 1)) → (Fin n → Bool) → (Fin n → Bool) → Bool)
    (hpiece : IsPiecewise ((e - 1) * (d - 1)) f B fs)
    (S : Fin ((e - 1) * (d - 1)) → PairSelectiveNeuralSet n)
    (hcomp : ∀ j, (S j).Computes (fs j))
    (hsupp : ∀ j, (S j).SupportedOn (B j))
    (hsize : ∀ j, (S j).size ≤ s')
    (hweight : ∀ j, (S j).HasWeightLe w') :
    ∃ c : ThresholdCircuit n,
      HasGateOutput c ∧
      c.size ≤ (e - 1) * (d - 1) * s' + 1 ∧
      c.depth ≤ d ∧
      energy c ≤ e ∧
      HasSimpleIntWeightsLe c.program
        (2 * ((n + (e - 1) * (d - 1) - 1) / ((e - 1) * (d - 1))) * w') ∧
      Computes c f := by
  classical
  let z := (e - 1) * (d - 1)
  have hz : 1 ≤ z := Nat.mul_pos (by omega) (by omega)
  let q := (n + z - 1) / z
  have hq_pos : 1 ≤ q := Nat.div_pos (by omega) hz
  -- Handle degenerate cases where `w' = 0` or some piece `fs j` is constantly `true`.
  by_cases hconst : w' = 0 ∨ ∃ j : Fin z, ∀ a b, fs j a b = true
  · rcases hconst with rfl | ⟨j₀, hj₀⟩
    · -- Every gate has weight 0, so every `fs j` is constant, hence `f` is constant.
      have hconst_f : ∀ a b, f a b = f (fun _ => false) (fun _ => false) := by
        have hconst_fs : ∀ j a b, fs j a b = fs j (fun _ => false) (fun _ => false) := by
          intro j a b
          rw [Bool.eq_iff_iff, hcomp j, hcomp j]
          have hpot0 : ∀ (k : Fin (S j).size) a₁ b₁, ((S j).gates k).potential a₁ b₁ = 0 := by
            intro k a₁ b₁
            have hwk := hweight j k
            have hx0 : ∀ i, ((S j).gates k).wx i = 0 := fun i =>
              abs_nonpos_iff.mp (hwk.1 i)
            have hy0 : ∀ i, ((S j).gates k).wy i = 0 := fun i =>
              abs_nonpos_iff.mp (hwk.2 i)
            simp [PairThresholdGate.potential, hx0, hy0]
          simp [PairThresholdGate.eval, hpot0]
        rcases hpiece.2.2.2.2 with hor | hnor
        · intro a b
          rw [hor, hor]
          simp only [hconst_fs]
        · intro a b
          rw [hnor, hnor]
          simp only [hconst_fs]
      obtain ⟨c, hout, hcs, hcd, hce, hcw, hcc⟩ :=
        exists_const_thresholdCircuit n (f (fun _ => false) (fun _ => false))
      refine ⟨c, hout, by omega, by omega, by omega, by simpa using hcw,
        computes_iff.mpr fun a b => ?_⟩
      rw [computes_iff.mp hcc a b]
      exact (hconst_f a b).symm
    · -- Some `fs j₀` is identically `true`, so `f` is identically `true` (OR) or `false` (NOR).
      rcases hpiece.2.2.2.2 with hor | hnor
      · obtain ⟨c, hout, hcs, hcd, hce, hcw, hcc⟩ := exists_const_thresholdCircuit n true
        refine ⟨c, hout, by omega, by omega, by omega, hcw.mono (Nat.zero_le _),
          computes_iff.mpr fun a b => ?_⟩
        rw [computes_iff.mp hcc a b, hor]
        symm
        rw [decide_eq_true_eq]
        exact ⟨j₀, hj₀ a b⟩
      · obtain ⟨c, hout, hcs, hcd, hce, hcw, hcc⟩ := exists_const_thresholdCircuit n false
        refine ⟨c, hout, by omega, by omega, by omega, hcw.mono (Nat.zero_le _),
          computes_iff.mpr fun a b => ?_⟩
        rw [computes_iff.mp hcc a b, hnor]
        symm
        rw [Bool.not_eq_false', decide_eq_true_eq]
        exact ⟨j₀, hj₀ a b⟩
  · push Not at hconst
    obtain ⟨hw'0, hnot1⟩ := hconst
    have hw'_pos : 1 ≤ w' := Nat.pos_of_ne_zero hw'0
    let M : ℕ := 2 * q * w'
    have hM_ge_w' : w' ≤ M := by dsimp only [M]; nlinarith
    have hM_ge_1 : 1 ≤ M := by dsimp only [M]; nlinarith
    have hmax : max (max w' M) 1 = M := by omega
    -- Re-index `Fin z` as `Fin (d - 1) × Fin (e - 1)` via `finProdFinEquiv`.
    let idxEquiv : Fin (d - 1) × Fin (e - 1) ≃ Fin z :=
      (Equiv.prodComm (Fin (d - 1)) (Fin (e - 1))).trans finProdFinEquiv
    let fs2 : Fin (d - 1) → Fin (e - 1) → (Fin n → Bool) → (Fin n → Bool) → Bool :=
      fun l k => fs (idxEquiv (l, k))
    let S2 : Fin (d - 1) → Fin (e - 1) → PairSelectiveNeuralSet n :=
      fun l k => S (idxEquiv (l, k))
    have hM2 : ∀ l k, (S2 l k).HasInhibitMargin M := by
      intro l k t
      have hnot1_gate : ∃ a₀ b₀, ((S2 l k).gates t).eval a₀ b₀ = false := by
        obtain ⟨a₀, b₀, hne⟩ := hnot1 (idxEquiv (l, k))
        refine ⟨a₀, b₀, Bool.eq_false_iff.mpr fun ht => hne ?_⟩
        exact (hcomp (idxEquiv (l, k)) a₀ b₀).mpr ⟨t, ht⟩
      have hm := PairThresholdGate.inhibitMargin_of_supportedOn
        (hsupp (idxEquiv (l, k)) t) (hweight (idxEquiv (l, k)) t) hnot1_gate
      have hBcard : (B (idxEquiv (l, k))).card ≤ q := hpiece.2.2.1 (idxEquiv (l, k))
      intro a b
      have hle : (2 * (B (idxEquiv (l, k))).card * w' : ℤ) ≤ (M : ℤ) := by
        exact_mod_cast Nat.mul_le_mul_right w' (Nat.mul_le_mul_left 2 hBcard)
      have h1 := hm a b
      push_cast at h1
      dsimp only [S2]
      linarith
    have hsum_size : ∑ l : Fin (d - 1), ∑ k : Fin (e - 1), (S2 l k).size ≤
        (e - 1) * (d - 1) * s' := by
      calc
        ∑ l : Fin (d - 1), ∑ k : Fin (e - 1), (S2 l k).size
            ≤ ∑ _l : Fin (d - 1), ∑ _k : Fin (e - 1), s' :=
              Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun k _ => hsize (idxEquiv (l, k))
        _ = (d - 1) * ((e - 1) * s') := by simp
        _ = (e - 1) * (d - 1) * s' := by ring
    have hex_iff : ∀ a b, (∃ l k, fs2 l k a b = true) ↔ ∃ j : Fin z, fs j a b = true := by
      intro a b
      constructor
      · rintro ⟨l, k, h⟩; exact ⟨idxEquiv (l, k), h⟩
      · rintro ⟨j, h⟩
        refine ⟨(idxEquiv.symm j).1, (idxEquiv.symm j).2, ?_⟩
        simpa [fs2] using h
    rcases hpiece.2.2.2.2 with hor | hnor
    · obtain ⟨c, hout, hcs, hcd, _, hce, hcw, hcc⟩ :=
        exists_layeredCircuit_of_neuralSets he hd false fs2 S2
          (fun l k => hcomp (idxEquiv (l, k)))
          (fun l k => hweight (idxEquiv (l, k))) hM2
      rw [hmax] at hcw
      refine ⟨c, hout, by omega, hcd, hce, hcw, computes_iff.mpr fun a b => ?_⟩
      rw [computes_iff.mp hcc a b, hor a b]
      simp only [Bool.false_eq_true, ↓reduceIte, hex_iff a b]
      rfl
    · obtain ⟨c, hout, hcs, hcd, _, hce, hcw, hcc⟩ :=
        exists_layeredCircuit_of_neuralSets he hd true fs2 S2
          (fun l k => hcomp (idxEquiv (l, k)))
          (fun l k => hweight (idxEquiv (l, k))) hM2
      rw [hmax] at hcw
      refine ⟨c, hout, by omega, hcd, hce, hcw, computes_iff.mpr fun a b => ?_⟩
      rw [computes_iff.mp hcc a b, hnor a b]
      simp only [↓reduceIte, hex_iff a b]
      rfl

/-- **Lemma 1 (`lem:UB`, exact divisibility form, `disj.tex:621-630`, `765`)**: when
`z = (e - 1) * (d - 1)` divides `n` (with `1 ≤ n`), `f` is computable by a threshold circuit of
size `≤ z * s' + 1`, depth `≤ d`, energy `≤ e`, and weight `≤ 2 * (n / z) * w'`. -/
theorem lem_UB {n e d s' w' : ℕ} (hn : 1 ≤ n) (he : 2 ≤ e) (hd : 2 ≤ d)
    (hdvd : (e - 1) * (d - 1) ∣ n)
    (f : (Fin n → Bool) → (Fin n → Bool) → Bool)
    (B : Fin ((e - 1) * (d - 1)) → Finset (Fin n))
    (fs : Fin ((e - 1) * (d - 1)) → (Fin n → Bool) → (Fin n → Bool) → Bool)
    (hpiece : IsPiecewise ((e - 1) * (d - 1)) f B fs)
    (S : Fin ((e - 1) * (d - 1)) → PairSelectiveNeuralSet n)
    (hcomp : ∀ j, (S j).Computes (fs j))
    (hsupp : ∀ j, (S j).SupportedOn (B j))
    (hsize : ∀ j, (S j).size ≤ s')
    (hweight : ∀ j, (S j).HasWeightLe w') :
    ∃ c : ThresholdCircuit n,
      HasGateOutput c ∧
      c.size ≤ (e - 1) * (d - 1) * s' + 1 ∧
      c.depth ≤ d ∧
      energy c ≤ e ∧
      HasSimpleIntWeightsLe c.program (2 * (n / ((e - 1) * (d - 1))) * w') ∧
      Computes c f := by
  have hz : 1 ≤ (e - 1) * (d - 1) := Nat.mul_pos (by omega) (by omega)
  have hceil := ceil_div_eq_div_of_dvd hz hdvd
  simpa only [hceil] using lem_UB_ceil hn he hd f B fs hpiece S hcomp hsupp hsize hweight


end Papers.arxiv_2107_00223
