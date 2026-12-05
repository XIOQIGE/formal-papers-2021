module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Lu, Qi Wu, "Inertia indices of a
   complex unit gain graph in terms of matching number", arXiv:2108.01443 (v1),
   https://arxiv.org/abs/2108.01443. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_01443.Defs

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Preliminary Inertia Index Lemmas for Complex Unit Gain Graphs

This module proves the foundational inertia index lemmas from Section 2 of Lu and Wu (*Inertia
indices of a complex unit gain graph in terms of matching number*, `arXiv:2108.01443v1`):

1. **Cycle inertia (`lemma_2_8`)**: Exact positive and negative inertia indices of every complex
   unit gain cycle of order `n ≥ 3` across all five classification types (Types A–E), proved via
   potential switching to a uniform edge gain `ω` (`ω ^ n = φ(C_n)`) and discrete Fourier
   diagonalization (`cycleDftMatrix`).
2. **Induced subgraphs, connected components, and edgelessness (`lemma_2_9_a`, `lemma_2_9_b`,
   `lemma_2_9_c`)**: Cauchy interlacing monotonicity under vertex deletion, additivity over
   connected components, and vanishing inertia iff the graph has no edges.
3. **Acyclic unit gain graphs (`lemma_2_10`)**: `p(T^φ) = n(T^φ) = m(T)` for every finite
   acyclic graph `T` and unit gain `φ`, using balance and bipartiteness switching together with
   forest adjacency matching rank.
4. **Pendant pruning (`lemma_2_11`)**: `p(G^φ) = p(G^φ - v) + 1 = p(G^φ - u - v) + 1` and
   likewise for `n(G^φ)` when `u` is pendant with unique neighbor `v`.
5. **Vertex-deletion interlacing (`lemma_2_12`)**: `p(G^φ) - 1 ≤ p(G^φ - u) ≤ p(G^φ)` and
   `n(G^φ) - 1 ≤ n(G^φ - u) ≤ n(G^φ)`.

## Main declarations

* `Papers.arxiv_2108_01443.lemma_2_8_typeA`, `Papers.arxiv_2108_01443.lemma_2_8_typeB`,
  `Papers.arxiv_2108_01443.lemma_2_8_typeC`, `Papers.arxiv_2108_01443.lemma_2_8_typeD`,
  `Papers.arxiv_2108_01443.lemma_2_8_typeE`, `Papers.arxiv_2108_01443.lemma_2_8`.
* `Papers.arxiv_2108_01443.posInertiaIndex_pullback_embedding_le`,
  `Papers.arxiv_2108_01443.negInertiaIndex_pullback_embedding_le`,
  `Papers.arxiv_2108_01443.posInertiaIndex_induce_le`,
  `Papers.arxiv_2108_01443.negInertiaIndex_induce_le`,
  `Papers.arxiv_2108_01443.lemma_2_9_a`.
* `Papers.arxiv_2108_01443.posInertiaIndex_eq_sum_connectedComponents`,
  `Papers.arxiv_2108_01443.negInertiaIndex_eq_sum_connectedComponents`,
  `Papers.arxiv_2108_01443.lemma_2_9_b`.
* `Papers.arxiv_2108_01443.posInertiaIndex_eq_zero_iff`,
  `Papers.arxiv_2108_01443.negInertiaIndex_eq_zero_iff`,
  `Papers.arxiv_2108_01443.lemma_2_9_c`.
* `Papers.arxiv_2108_01443.lemma_2_10`.
* `Papers.arxiv_2108_01443.lemma_2_11`.
* `Papers.arxiv_2108_01443.posInertiaIndex_le_induce_compl_add_one`,
  `Papers.arxiv_2108_01443.negInertiaIndex_le_induce_compl_add_one`,
  `Papers.arxiv_2108_01443.lemma_2_12`.

## Source correspondence

Corresponds to Section 2 (`main.tex:151-184`) of `main.tex`:
* `\label{le:2.8}` (`main.tex:151-165`): `lemma_2_8_typeA`–`lemma_2_8_typeE`, `lemma_2_8`.
* `\label{le:2.9}` (`main.tex:167-174`): `lemma_2_9_a`, `lemma_2_9_b`, `lemma_2_9_c`.
* `\label{le:2.10}` (`main.tex:176-178`): `lemma_2_10`.
* `\label{le:2.11}` (`main.tex:179-181`): `lemma_2_11`.
* `\label{le:2.12}` (`main.tex:182-184`): `lemma_2_12`.

## Formalization notes

None.
-/

public section

open SimpleGraph
open scoped ComplexConjugate Finset Matrix

namespace Papers.arxiv_2108_01443

/-! ### 1. Cycle Inertia Indices (`le:2.8`) -/

section CycleInertia

private lemma cycleGraph_isUnicyclic {n : ℕ} (hn : 3 ≤ n) : (cycleGraph n).IsUnicyclic := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  refine isUnicyclic_iff.mpr ⟨connected_cycleGraph_add_one, ?_⟩
  have hhand := (cycleGraph (m + 3)).sum_degrees_eq_twice_card_edges
  have hdeg :
      ∑ v : Fin (m + 3), (cycleGraph (m + 3)).degree v = 2 * Fintype.card (Fin (m + 3)) :=
    (Finset.sum_congr rfl fun _ _ ↦ cycleGraph_degree_three_le).trans (by simp [mul_comm])
  omega

private lemma ofNat_succ (n : ℕ) [NeZero n] (k : ℕ) :
    Fin.ofNat n (k + 1) = Fin.ofNat n k + 1 := by ext; simp [Fin.val_add, Nat.add_mod]

private lemma ofNat_sub_one_add_one (n : ℕ) [NeZero n] (hn : 1 ≤ n) :
    Fin.ofNat n (n - 1) + 1 = 0 := by
  rw [← ofNat_succ, Nat.sub_add_cancel hn]; ext; simp

private def cyclePrefixWalk (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    ∀ k : ℕ, (cycleGraph n).Walk 0 (Fin.ofNat n k)
  | 0 => Walk.nil
  | k + 1 =>
    ((cyclePrefixWalk n hn k).concat
      (TauCeti.cycleGraph_adj_add_one hn (Fin.ofNat n k))).copy rfl (ofNat_succ n k).symm

private lemma cyclePrefixWalk_length (n : ℕ) [NeZero n] (hn : 3 ≤ n) (k : ℕ) :
    (cyclePrefixWalk n hn k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [cyclePrefixWalk, Walk.length_copy, Walk.length_concat, ih]

private lemma cyclePrefixWalk_gain (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (φ : (cycleGraph n).UnitGain) (k : ℕ) :
    (cyclePrefixWalk n hn k).gain φ =
      ∏ i ∈ Finset.range k,
        φ.toFun (Fin.ofNat n i) (Fin.ofNat n i + 1)
          (TauCeti.cycleGraph_adj_add_one hn (Fin.ofNat n i)) := by
  induction k with
  | zero => simp [cyclePrefixWalk]
  | succ k ih => rw [cyclePrefixWalk, Walk.gain_copy, Walk.gain_concat, ih, Finset.prod_range_succ]

private lemma mem_support_cyclePrefixWalk_le (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    ∀ k : ℕ, k < n → ∀ x ∈ (cyclePrefixWalk n hn k).support, x.val ≤ k
  | 0, _, x, hx => by
    simp only [cyclePrefixWalk, Walk.support_nil, List.mem_singleton] at hx; subst hx; simp
  | k + 1, hk, x, hx => by
    rw [cyclePrefixWalk, Walk.support_copy, Walk.support_concat, List.mem_append,
      List.mem_singleton] at hx
    rcases hx with hx' | rfl
    · exact (mem_support_cyclePrefixWalk_le n hn k (by omega) x hx').trans (Nat.le_succ k)
    · rw [← ofNat_succ, Fin.val_ofNat, Nat.mod_eq_of_lt hk]

private lemma isPath_cyclePrefixWalk (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    ∀ k : ℕ, k < n → (cyclePrefixWalk n hn k).IsPath
  | 0, _ => by simp [cyclePrefixWalk]
  | k + 1, hk => by
    rw [cyclePrefixWalk, Walk.isPath_copy]
    refine (isPath_cyclePrefixWalk n hn k (by omega)).concat (fun hmem ↦ ?_) _
    have hle := mem_support_cyclePrefixWalk_le n hn k (by omega) _ hmem
    have hval : (Fin.ofNat n k + 1).val = k + 1 := by
      rw [← ofNat_succ, Fin.val_ofNat, Nat.mod_eq_of_lt hk]
    omega

private lemma mem_edges_cyclePrefixWalk (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    ∀ (k : ℕ) {e : Sym2 (Fin n)}, e ∈ (cyclePrefixWalk n hn k).edges →
      ∃ j < k, e = s(Fin.ofNat n j, Fin.ofNat n (j + 1))
  | 0, _, he => by simp [cyclePrefixWalk] at he
  | k + 1, _, he => by
    rw [cyclePrefixWalk, Walk.edges_copy, Walk.edges_concat, List.concat_eq_append,
      List.mem_append, List.mem_singleton] at he
    rcases he with he' | rfl
    · obtain ⟨j, hj, rfl⟩ := mem_edges_cyclePrefixWalk n hn k he'
      exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
    · exact ⟨k, Nat.lt_succ_self k, by rw [ofNat_succ]⟩

private noncomputable def cycleForwardWalk (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    (cycleGraph n).Walk 0 0 :=
  ((cyclePrefixWalk n hn (n - 1)).concat
    (ofNat_sub_one_add_one n (by omega) ▸
      TauCeti.cycleGraph_adj_add_one hn (Fin.ofNat n (n - 1)))).copy rfl rfl

private lemma cycleForwardWalk_length (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    (cycleForwardWalk n hn).length = n := by
  rw [cycleForwardWalk, Walk.length_copy, Walk.length_concat, cyclePrefixWalk_length]; omega

private lemma cycleForwardWalk_isCycle (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    (cycleForwardWalk n hn).IsCycle := by
  have hp := isPath_cyclePrefixWalk n hn (n - 1) (by omega)
  have hadj : (cycleGraph n).Adj (Fin.ofNat n (n - 1)) 0 :=
    ofNat_sub_one_add_one n (by omega) ▸ TauCeti.cycleGraph_adj_add_one hn (Fin.ofNat n (n - 1))
  let q : (cycleGraph n).Walk 0 0 := Walk.cons hadj.symm (cyclePrefixWalk n hn (n - 1)).reverse
  have hnot : s(0, Fin.ofNat n (n - 1)) ∉ (cyclePrefixWalk n hn (n - 1)).reverse.edges := by
    intro hmem; rw [Walk.edges_reverse, List.mem_reverse] at hmem
    obtain ⟨j, hj, hsym⟩ := mem_edges_cyclePrefixWalk n hn (n - 1) hmem
    rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h1' := congrArg Fin.val h1; have h2' := congrArg Fin.val h2
      rw [Fin.val_zero, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : j < n)] at h1'
      subst h1'
      rw [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : 0 + 1 < n),
        Nat.mod_eq_of_lt (by omega : n - 1 < n)] at h2'; omega
    · have h1' := congrArg Fin.val h1
      simp only [Fin.val_zero, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : j + 1 < n)] at h1'
      omega
  have hq : q.IsCycle := (Walk.cons_isCycle_iff _ hadj.symm).mpr ⟨hp.reverse, hnot⟩
  have hrev : cycleForwardWalk n hn = q.reverse := by
    simp [cycleForwardWalk, q, Walk.reverse_cons, Walk.reverse_reverse, Walk.concat_eq_append]
  rw [hrev]; exact hq.reverse

private lemma cycleForwardWalk_gain (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (φ : (cycleGraph n).UnitGain) :
    (cycleForwardWalk n hn).gain φ =
      ∏ i : Fin n, φ.toFun i (i + 1) (TauCeti.cycleGraph_adj_add_one hn i) := by
  have heq :
      φ.toFun (Fin.ofNat n (n - 1)) 0
          (ofNat_sub_one_add_one n (by omega) ▸
            TauCeti.cycleGraph_adj_add_one hn (Fin.ofNat n (n - 1))) =
        φ.toFun (Fin.ofNat n (n - 1)) (Fin.ofNat n (n - 1) + 1)
          (TauCeti.cycleGraph_adj_add_one hn (Fin.ofNat n (n - 1))) := by
    congr 1; exact (ofNat_sub_one_add_one n (by omega)).symm
  rw [cycleForwardWalk, Walk.gain_copy, Walk.gain_concat, cyclePrefixWalk_gain, heq,
    ← Finset.prod_range_succ _ (n - 1), Nat.sub_add_cancel (by omega)]
  let f : ℕ → Circle := fun i ↦
    φ.toFun (Fin.ofNat n i) (Fin.ofNat n i + 1) (TauCeti.cycleGraph_adj_add_one hn (Fin.ofNat n i))
  refine (Fin.prod_univ_eq_prod_range f n).symm.trans (Finset.prod_congr rfl fun i _ ↦ ?_)
  dsimp only [f]; congr 1
  · exact Fin.ofNat_val_eq_self i
  · exact congrArg (· + 1) (Fin.ofNat_val_eq_self i)

private lemma cycleType_cycleGraph_eq (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (φ : (cycleGraph n).UnitGain) (γ : SimpleCycle (cycleGraph n)) :
    cycleType φ γ = walkCycleType φ (cycleForwardWalk n hn) := by
  obtain ⟨γ₀, _, huniq⟩ := (cycleGraph_isUnicyclic hn).existsUnique_simpleCycle
  have h1 : γ = γ₀ := huniq γ trivial
  have h2 : SimpleCycle.ofWalk (cycleForwardWalk n hn) (cycleForwardWalk_isCycle n hn) = γ₀ :=
    huniq _ trivial
  rw [h1, ← h2, cycleType_ofWalk]

private noncomputable def cyclePotAux (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (φ : (cycleGraph n).UnitGain) (ω : Circle) : ℕ → Circle
  | 0 => 1
  | k + 1 =>
    cyclePotAux n hn φ ω k *
      (φ.toFun (Fin.ofNat n k) (Fin.ofNat n k + 1)
        (TauCeti.cycleGraph_adj_add_one hn (Fin.ofNat n k)))⁻¹ * ω

private lemma cyclePotAux_eq (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (φ : (cycleGraph n).UnitGain) (ω : Circle) (k : ℕ) :
    cyclePotAux n hn φ ω k = ((cyclePrefixWalk n hn k).gain φ)⁻¹ * ω ^ k := by
  induction k with
  | zero => simp [cyclePotAux, cyclePrefixWalk]
  | succ k ih =>
    rw [cyclePotAux, ih, cyclePrefixWalk, Walk.gain_copy, Walk.gain_concat, pow_succ, mul_inv]
    simp only [mul_assoc, mul_left_comm]

private lemma exists_switch_const_of_pow_eq (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (φ : (cycleGraph n).UnitGain) {ω : Circle} (hω : ω ^ n = (cycleForwardWalk n hn).gain φ) :
    ∃ ζ : Fin n → Circle,
      ∀ i : Fin n, (φ.switch ζ).toFun i (i + 1) (TauCeti.cycleGraph_adj_add_one hn i) = ω := by
  let ζ : Fin n → Circle := fun i ↦ cyclePotAux n hn φ ω i.val
  refine ⟨ζ, fun i ↦ ?_⟩
  have hn_pot : cyclePotAux n hn φ ω n = 1 := by
    rw [cyclePotAux_eq, cyclePrefixWalk_gain]
    let f : ℕ → Circle := fun j ↦
      φ.toFun (Fin.ofNat n j) (Fin.ofNat n j + 1)
        (TauCeti.cycleGraph_adj_add_one hn (Fin.ofNat n j))
    have hprod : ∏ j ∈ Finset.range n, f j = (cycleForwardWalk n hn).gain φ := by
      rw [← Fin.prod_univ_eq_prod_range f n, cycleForwardWalk_gain n hn φ]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      dsimp only [f]; congr 1
      · exact Fin.ofNat_val_eq_self j
      · exact congrArg (· + 1) (Fin.ofNat_val_eq_self j)
    change (∏ j ∈ Finset.range n, f j)⁻¹ * ω ^ n = 1
    rw [hprod, hω, inv_mul_cancel]
  have hstep : ζ (i + 1) =
      ζ i * (φ.toFun i (i + 1) (TauCeti.cycleGraph_adj_add_one hn i))⁻¹ * ω := by
    have hnext : cyclePotAux n hn φ ω (i.val + 1) =
        ζ i * (φ.toFun i (i + 1) (TauCeti.cycleGraph_adj_add_one hn i))⁻¹ * ω := by
      have hk : ∀ (x : Fin n) (hx : x = i),
          φ.toFun x (x + 1) (TauCeti.cycleGraph_adj_add_one hn x) =
            φ.toFun i (i + 1) (TauCeti.cycleGraph_adj_add_one hn i) := by rintro _ rfl; rfl
      rw [cyclePotAux, hk _ (Fin.ofNat_val_eq_self i)]
    have h1 : 1 % n = 1 := Nat.mod_eq_of_lt (by omega : 1 < n)
    by_cases hlt : i.val + 1 < n
    · have hval : (i + 1).val = i.val + 1 := by
        rw [Fin.val_add, Fin.val_one' n, h1, Nat.mod_eq_of_lt hlt]
      simpa [ζ, hval] using hnext
    · have heq : i.val + 1 = n := by omega
      have hval : (i + 1).val = 0 := by rw [Fin.val_add, Fin.val_one' n, h1, heq, Nat.mod_self]
      have h0 : ζ (i + 1) = 1 := by simp [ζ, hval, cyclePotAux]
      have hcyc : cyclePotAux n hn φ ω (i.val + 1) = 1 := by rw [heq, hn_pot]
      rw [h0, ← hcyc]; exact hnext
  rw [UnitGain.switch_apply, hstep]
  apply Circle.ext; simp only [Circle.coe_mul, Circle.coe_inv]; field_simp [Circle.coe_ne_zero]

private noncomputable def cycleDftMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun k j ↦
    ((Real.sqrt n : ℂ)⁻¹) *
      Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (j.val : ℂ) / (n : ℂ))

private lemma cycleDftMatrix_mul_conjTranspose (n : ℕ) [NeZero n] :
    cycleDftMatrix n * (cycleDftMatrix n)ᴴ = 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hsqrt_sq : (Real.sqrt n : ℂ)⁻¹ * (Real.sqrt n : ℂ)⁻¹ = (n : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hn_pos.le, Complex.ofReal_natCast]
  ext k l
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ j : Fin n,
      cycleDftMatrix n k j * ((cycleDftMatrix n)ᴴ j l) =
        (n : ℂ)⁻¹ *
          (Complex.exp (2 * Real.pi * Complex.I *
            ((l.val : ℂ) - (k.val : ℂ)) / (n : ℂ))) ^ j.val := by
    intro j
    rw [Matrix.conjTranspose_apply, cycleDftMatrix, Matrix.of_apply, Matrix.of_apply,
      Complex.star_def, map_mul, map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj]
    have hconj : (starRingEnd ℂ)
        (-2 * Real.pi * Complex.I * (l.val : ℂ) * (j.val : ℂ) / (n : ℂ)) =
        2 * Real.pi * Complex.I * (l.val : ℂ) * (j.val : ℂ) / (n : ℂ) := by
      simp [Complex.conj_ofReal, map_ofNat]
    rw [hconj, ← Complex.exp_nat_mul, mul_mul_mul_comm, hsqrt_sq, ← Complex.exp_add]
    congr 2; ring
  simp_rw [hterm, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
  let r : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((l.val : ℂ) - (k.val : ℂ)) / (n : ℂ))
  change (n : ℂ)⁻¹ * ∑ j ∈ Finset.range n, r ^ j = if k = l then 1 else 0
  by_cases hkl : k = l
  · subst hkl; simp [r, hn_ne]
  · have hr_pow : r ^ n = 1 := by
      dsimp [r]; rw [← Complex.exp_nat_mul]
      have harg : (n : ℂ) * (2 * Real.pi * Complex.I * ((l.val : ℂ) - (k.val : ℂ)) / (n : ℂ)) =
          (((l.val : ℤ) - (k.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]; field_simp [hn_ne]
      rw [harg]; exact Complex.exp_int_mul_two_pi_mul_I _
    have hr_ne : r ≠ 1 := by
      intro hr1
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hr1
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
      have hdiv : ((l.val : ℂ) - (k.val : ℂ)) / (n : ℂ) = (m : ℂ) := by
        apply mul_right_cancel₀ hpi
        calc (((l.val : ℂ) - (k.val : ℂ)) / (n : ℂ)) * (2 * Real.pi * Complex.I)
            = 2 * Real.pi * Complex.I * ((l.val : ℂ) - (k.val : ℂ)) / (n : ℂ) := by ring
          _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
      have hre := congrArg Complex.re ((div_eq_iff hn_ne).mp hdiv)
      have hm_eq : (l.val : ℤ) - (k.val : ℤ) = m * n := by
        have h' : ((l.val : ℝ) - k.val) = m * n := by simpa using hre
        exact_mod_cast h'
      have hlt : |((l.val : ℤ) - (k.val : ℤ))| < n := by
        rw [abs_lt]; have := l.isLt; have := k.isLt; constructor <;> omega
      rw [hm_eq] at hlt
      have hm0 : m = 0 := by
        by_contra hm_ne
        have : (n : ℤ) ≤ |m * n| := by
          rw [abs_mul, abs_of_pos (by omega : (0 : ℤ) < n)]; nlinarith [abs_pos.mpr hm_ne]
        omega
      rw [hm0, zero_mul] at hm_eq
      exact hkl (Fin.ext (by omega))
    rw [geom_sum_eq hr_ne, hr_pow, sub_self, zero_div, mul_zero, ite_eq_right]
    exact fun h ↦ absurd h hkl

private lemma isUnit_det_cycleDftMatrix (n : ℕ) [NeZero n] :
    IsUnit (cycleDftMatrix n).det := by
  have h1 := congrArg Matrix.det (cycleDftMatrix_mul_conjTranspose n)
  rw [Matrix.det_mul, Matrix.det_one] at h1
  exact ⟨⟨_, _, h1, by rw [mul_comm]; exact h1⟩, rfl⟩

private lemma cycleDftMatrix_shift (n : ℕ) [NeZero n] (k j : Fin n) :
    cycleDftMatrix n k (j + 1) =
      Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) / (n : ℂ)) * cycleDftMatrix n k j := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [cycleDftMatrix, Matrix.of_apply, Matrix.of_apply, mul_left_comm, ← Complex.exp_add]
  congr 1
  by_cases hlt : j.val + 1 < n
  · have h1 : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
    have hval : (j + 1).val = j.val + 1 := by
      rw [Fin.val_add, Fin.val_one' n, h1, Nat.mod_eq_of_lt hlt]
    congr 1; rw [hval]; push_cast; ring
  · have heq : j.val + 1 = n := by have := j.isLt; omega
    have hval : (j + 1).val = 0 := by
      rcases eq_or_ne n 1 with rfl | hn1
      · simp
      · have h1 : 1 % n = 1 := Nat.mod_eq_of_lt (by have := NeZero.pos n; omega)
        rw [Fin.val_add, Fin.val_one' n, h1, heq, Nat.mod_self]
    have hj_val : (j.val : ℂ) + 1 = n := by exact_mod_cast heq
    have hexp :
        -2 * Real.pi * Complex.I * (k.val : ℂ) * ((0 : ℕ) : ℂ) / (n : ℂ) =
          (-2 * Real.pi * Complex.I * (k.val : ℂ) / (n : ℂ) +
            -2 * Real.pi * Complex.I * (k.val : ℂ) * (j.val : ℂ) / (n : ℂ)) +
            (k.val : ℤ) * (2 * Real.pi * Complex.I) := by
      have hsplit : (-2 * Real.pi * Complex.I * (k.val : ℂ) / (n : ℂ) +
            -2 * Real.pi * Complex.I * (k.val : ℂ) * (j.val : ℂ) / (n : ℂ)) =
            -2 * Real.pi * Complex.I * (k.val : ℂ) * ((j.val : ℂ) + 1) / (n : ℂ) := by ring
      rw [hsplit, hj_val]; simp only [Nat.cast_zero, mul_zero, zero_div]
      field_simp [hn_ne]; push_cast; ring
    rw [hval, hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma cycleDftMatrix_sub_one (n : ℕ) [NeZero n] (k j : Fin n) :
    cycleDftMatrix n k (j - 1) =
      Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / (n : ℂ)) * cycleDftMatrix n k j := by
  have h := cycleDftMatrix_shift n k (j - 1)
  rw [sub_add_cancel] at h
  rw [h, ← mul_assoc, ← Complex.exp_add]
  have h0 : 2 * Real.pi * Complex.I * (k.val : ℂ) / (n : ℂ) +
      -2 * Real.pi * Complex.I * (k.val : ℂ) / (n : ℂ) = 0 := by ring
  rw [h0, Complex.exp_zero, one_mul]

private lemma cycleGraph_add_one_ne_sub_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    i + 1 ≠ i - 1 := by
  intro h
  have h2 : (i + 1) - (i - 1) = (2 : Fin n) := by ext; simp [Fin.val_add]
  have hval := congrArg Fin.val (h2.symm.trans (sub_eq_zero.mpr h))
  simp [Nat.mod_eq_of_lt (by omega : 2 < n)] at hval

private lemma cycleGraph_inertia_of_pow_eq (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (φ : (cycleGraph n).UnitGain) {ω : Circle} (hω : ω ^ n = (cycleForwardWalk n hn).gain φ) :
    posInertiaIndex φ =
        #{k : Fin n |
          0 < 2 * ((ω : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / (n : ℂ))).re} ∧
      negInertiaIndex φ =
        #{k : Fin n |
          2 * ((ω : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / (n : ℂ))).re <
            0} := by
  classical
  let d : Fin n → ℝ := fun k ↦
    2 * ((ω : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / (n : ℂ))).re
  obtain ⟨ζ, hζ⟩ := exists_switch_const_of_pow_eq n hn φ hω
  let ψ := φ.switch ζ
  have hadj_entry : ∀ i j : Fin n,
      ψ.adjMatrix i j =
        (if j = i + 1 then (ω : ℂ) else 0) + (if i = j + 1 then ((ω⁻¹ : Circle) : ℂ) else 0) := by
    intro i j; rw [UnitGain.adjMatrix_apply]
    by_cases hij : (cycleGraph n).Adj i j
    · simp only [hij, ↓reduceDIte]
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hij with rfl | rfl
      · have hne : i ≠ (i + 1) + 1 := fun h ↦ cycleGraph_add_one_ne_sub_one hn (i + 1)
          (h.symm.trans (by ext; simp))
        rw [hζ i]; simp [hne]
      · have hne : j ≠ (j + 1) + 1 := fun h ↦ cycleGraph_add_one_ne_sub_one hn (j + 1)
          (h.symm.trans (by ext; simp))
        have heq : ψ.toFun (j + 1) j hij = (ψ.toFun j (j + 1)
            (TauCeti.cycleGraph_adj_add_one hn j))⁻¹ := by
          simpa using ψ.apply_symm (TauCeti.cycleGraph_adj_add_one hn j)
        rw [heq, hζ j]; simp [hne]
    · have h1 : j ≠ i + 1 := fun h ↦ hij (h ▸ TauCeti.cycleGraph_adj_add_one hn i)
      have h2 : i ≠ j + 1 := fun h ↦ hij (h ▸ (TauCeti.cycleGraph_adj_add_one hn j).symm)
      simp [hij, h1, h2]
  let U := cycleDftMatrix n
  have hU_det : IsUnit U.det := isUnit_det_cycleDftMatrix n
  have hdiag_mul : U * ψ.adjMatrix = Matrix.diagonal (fun k : Fin n ↦ (d k : ℂ)) * U := by
    ext k j; rw [Matrix.mul_apply, Matrix.diagonal_mul]
    simp_rw [hadj_entry, mul_add, Finset.sum_add_distrib]
    have hs1 : (∑ i : Fin n, U k i * (if j = i + 1 then (ω : ℂ) else 0)) =
        U k (j - 1) * (ω : ℂ) := by
      rw [Finset.sum_eq_single (j - 1)]
      · simp
      · intro i _ hne; have : j ≠ i + 1 := fun h ↦ hne (eq_sub_of_add_eq h.symm); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hs2 : (∑ i : Fin n, U k i * (if i = j + 1 then ((ω⁻¹ : Circle) : ℂ) else 0)) =
        U k (j + 1) * ((ω⁻¹ : Circle) : ℂ) := by
      rw [Finset.sum_eq_single (j + 1)]
      · simp
      · intro i _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hs1, hs2]; dsimp only [U]; rw [cycleDftMatrix_sub_one, cycleDftMatrix_shift]
    let z : ℂ := (ω : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / (n : ℂ))
    have hconj : star z =
        ((ω⁻¹ : Circle) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) / (n : ℂ)) := by
      dsimp [z]; rw [map_mul, ← Circle.coe_inv_eq_conj, ← Complex.exp_conj]
      have hc : (starRingEnd ℂ) (2 * Real.pi * Complex.I * (k.val : ℂ) / (n : ℂ)) =
          -2 * Real.pi * Complex.I * (k.val : ℂ) / (n : ℂ) := by
        simp [Complex.conj_ofReal, map_ofNat]
      rw [hc, Circle.coe_inv]
    have hd : (d k : ℂ) = z + star z := by dsimp [d, z]; rw [Complex.add_conj]
    rw [hd, hconj]; dsimp [z]; ring
  have hdiag : U * ψ.adjMatrix * Uᴴ = Matrix.diagonal (fun k : Fin n ↦ (d k : ℂ)) := by
    rw [hdiag_mul, Matrix.mul_assoc, cycleDftMatrix_mul_conjTranspose, Matrix.mul_one]
  have hkey_p : ∀ {B : Matrix (Fin n) (Fin n) ℂ} (hB : B.IsHermitian),
      B = Matrix.diagonal (fun k : Fin n ↦ (d k : ℂ)) →
        hB.posInertia = #{k : Fin n | 0 < d k} := by
    rintro B hB rfl; exact Matrix.IsHermitian.posInertia_diagonal
  have hkey_n : ∀ {B : Matrix (Fin n) (Fin n) ℂ} (hB : B.IsHermitian),
      B = Matrix.diagonal (fun k : Fin n ↦ (d k : ℂ)) →
        hB.negInertia = #{k : Fin n | d k < 0} := by
    rintro B hB rfl; exact Matrix.IsHermitian.negInertia_diagonal
  constructor
  · rw [← posInertiaIndex_switch φ ζ, posInertiaIndex_def,
      ← ψ.isHermitian_adjMatrix.posInertia_congr hU_det]
    exact hkey_p _ hdiag
  · rw [← negInertiaIndex_switch φ ζ, negInertiaIndex_def,
      ← ψ.isHermitian_adjMatrix.negInertia_congr hU_det]
    exact hkey_n _ hdiag

private lemma card_fin_filter_Ico (n a b : ℕ) (hb : b ≤ n) :
    (Finset.univ.filter fun k : Fin n ↦ a ≤ k.val ∧ k.val < b).card = b - a := by
  rw [← Nat.card_Ico a b]
  refine Finset.card_bij (fun k _ ↦ k.val) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hk ⊢; exact hk
  · simp only [Finset.mem_Ico] at hm; exact ⟨⟨m, by omega⟩, by simp [hm.1, hm.2], rfl⟩

private lemma card_filter_eq_Ico {n : ℕ} {p : Fin n → Prop} [DecidablePred p]
    {a b : ℕ} (hb : b ≤ n) (hiff : ∀ k : Fin n, p k ↔ a ≤ k.val ∧ k.val < b) :
    (Finset.univ.filter p).card = b - a := by
  rw [← card_fin_filter_Ico n a b hb]; congr 1; ext k; simp [hiff k]

private lemma card_filter_eq_two_Ico {n : ℕ} {p : Fin n → Prop} [DecidablePred p]
    {a₁ b₁ a₂ b₂ : ℕ} (hba : b₁ ≤ a₂) (hb₁ : b₁ ≤ n) (hb₂ : b₂ ≤ n)
    (hiff : ∀ k : Fin n, p k ↔ (a₁ ≤ k.val ∧ k.val < b₁) ∨ (a₂ ≤ k.val ∧ k.val < b₂)) :
    (Finset.univ.filter p).card = (b₁ - a₁) + (b₂ - a₂) := by
  have hset : (Finset.univ.filter p) =
      (Finset.univ.filter fun k : Fin n ↦ a₁ ≤ k.val ∧ k.val < b₁) ∪
        (Finset.univ.filter fun k : Fin n ↦ a₂ ≤ k.val ∧ k.val < b₂) := by
    ext k; simp [hiff k]
  have hdisj : Disjoint (Finset.univ.filter fun k : Fin n ↦ a₁ ≤ k.val ∧ k.val < b₁)
      (Finset.univ.filter fun k : Fin n ↦ a₂ ≤ k.val ∧ k.val < b₂) := by
    rw [Finset.disjoint_filter]; intro k _ h1 h2; omega
  rw [hset, Finset.card_union_of_disjoint hdisj, card_fin_filter_Ico n a₁ b₁ hb₁,
    card_fin_filter_Ico n a₂ b₂ hb₂]

private lemma circle_exp_pi : Circle.exp Real.pi = (-1 : Circle) := by
  apply Circle.ext; simp [Circle.coe_exp, Complex.exp_pi_mul_I]

private lemma circle_exp_pi_div_two_pow_two_mul (m : ℕ) :
    Circle.exp (Real.pi / 2) ^ (2 * m) = (-1 : Circle) ^ m := by
  rw [← Circle.exp_natCast_mul, ← circle_exp_pi, ← Circle.exp_natCast_mul]
  congr 1; push_cast; ring

private lemma d_val_of_circle_exp (n : ℕ) (θ : ℝ) (k : Fin n) :
    2 * (((Circle.exp θ : Circle) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / (n : ℂ))).re =
      2 * Real.cos (θ + 2 * Real.pi * k.val / n) := by
  have heq :
      ((Circle.exp θ : Circle) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / (n : ℂ)) =
        Complex.exp (((θ + 2 * Real.pi * k.val / n : ℝ) : ℂ) * Complex.I) := by
    rw [Circle.coe_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [heq, Complex.exp_ofReal_mul_I_re]

private lemma exists_mem_Ioo_two_pi_circle_exp_eq {w : Circle} (hw : w ≠ 1) :
    ∃ α : ℝ, 0 < α ∧ α < 2 * Real.pi ∧ Circle.exp α = w := by
  let θ := Complex.arg (w : ℂ)
  have hexp : Circle.exp θ = w := by
    apply Circle.ext; rw [Circle.coe_exp]
    simpa [θ] using Complex.norm_mul_exp_arg_mul_I (w : ℂ)
  have hmem := Complex.arg_mem_Ioc (w : ℂ)
  by_cases hpos : 0 < θ
  · exact ⟨θ, hpos, hmem.2.trans_lt (by linarith [Real.pi_pos]), hexp⟩
  · have hne0 : θ ≠ 0 := fun h0 ↦ hw (by rw [← hexp, h0, Circle.exp_zero])
    have hlt0 : θ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hne0
    refine ⟨θ + 2 * Real.pi, by linarith [hmem.1], by linarith, ?_⟩
    rw [Circle.exp_add, hexp]; apply Circle.ext
    rw [Circle.coe_mul, Circle.coe_exp, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.exp_two_pi_mul_I, mul_one]

private lemma arg_mem_Ioo_pi_div_two_of_re_pos {w : Circle} (hre : 0 < (w : ℂ).re) :
    -(Real.pi / 2) < Complex.arg (w : ℂ) ∧ Complex.arg (w : ℂ) < Real.pi / 2 := by
  have hsq : (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 = 1 := by
    have h := Circle.normSq_coe w; rwa [Complex.normSq_apply, ← sq, ← sq] at h
  have him_sq : (w : ℂ).im ^ 2 < 1 := by nlinarith [sq_pos_of_pos hre]
  have him_abs : |(w : ℂ).im| < 1 := by rw [abs_lt]; constructor <;> nlinarith
  rw [Complex.arg_of_re_nonneg hre.le, Circle.norm_coe, div_one]
  exact ⟨Real.neg_pi_div_two_lt_arcsin.mpr (abs_lt.mp him_abs).1,
    Real.arcsin_lt_pi_div_two.mpr (abs_lt.mp him_abs).2⟩

private lemma sin_two_pi_mul_div_pos (n k : ℕ) (hk : 0 < k) (hkn : 2 * k < n) :
    0 < Real.sin (2 * Real.pi * k / n) := by
  have hk_r : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hn_r : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h2k : 2 * (k : ℝ) < n := by exact_mod_cast hkn
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  rw [div_lt_iff₀ hn_r]; nlinarith [Real.pi_pos]

private lemma sin_two_pi_mul_div_neg (n k : ℕ) (hnk : n < 2 * k) (hkn : k < n) :
    Real.sin (2 * Real.pi * k / n) < 0 := by
  have hk_lt : (k : ℝ) < n := by exact_mod_cast hkn
  have hn_lt : (n : ℝ) < 2 * k := by exact_mod_cast hnk
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 : 0 < 2 * Real.pi - 2 * Real.pi * k / n := by
    rw [sub_pos, div_lt_iff₀ hn_pos]; nlinarith [Real.pi_pos]
  have h2 : 2 * Real.pi - 2 * Real.pi * k / n < Real.pi := by
    rw [sub_lt_iff_lt_add', ← sub_lt_iff_lt_add, lt_div_iff₀ hn_pos]; nlinarith [Real.pi_pos]
  have hpos := Real.sin_pos_of_pos_of_lt_pi h1 h2
  rw [Real.sin_two_pi_sub] at hpos; linarith

private lemma cycleGraph_typeA {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (φ : (cycleGraph n).UnitGain) (he : Even n)
    (hg : ((cycleForwardWalk n hn).gain φ : ℂ) = (-1 : ℂ) ^ (n / 2)) :
    posInertiaIndex φ = (n - 2) / 2 ∧ negInertiaIndex φ = (n - 2) / 2 := by
  obtain ⟨m, hm_eq⟩ := he
  have hm_half : n / 2 = m := by omega
  have hn_eq : n = 2 * m := by omega
  have hn_r : (n : ℝ) = 2 * m := by exact_mod_cast hn_eq
  let ω : Circle := Circle.exp (Real.pi / 2)
  have hω : ω ^ n = (cycleForwardWalk n hn).gain φ := by
    apply Circle.ext
    have hpow : ω ^ n = ω ^ (2 * m) := congrArg (ω ^ ·) hn_eq
    rw [hpow, Circle.coe_pow, ← Circle.coe_pow, circle_exp_pi_div_two_pow_two_mul,
      Circle.coe_pow, Circle.coe_neg, Circle.coe_one, ← hm_half, hg]
  have hcomb := cycleGraph_inertia_of_pow_eq n hn φ hω
  have hd_eq : ∀ k : Fin n,
      2 * ((ω : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / (n : ℂ))).re =
        -2 * Real.sin (2 * Real.pi * k.val / n) := fun k ↦ by
    rw [d_val_of_circle_exp, add_comm, Real.cos_add_pi_div_two]; ring
  simp_rw [hd_eq] at hcomb
  have hsin_m : Real.sin (2 * Real.pi * (m : ℝ) / n) = 0 := by
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    rw [show 2 * Real.pi * (m : ℝ) / n = Real.pi by rw [hn_r]; field_simp [hm_ne], Real.sin_pi]
  have hpos_card :
      (Finset.univ.filter fun k : Fin n ↦ 0 < -2 * Real.sin (2 * Real.pi * k.val / n)).card =
        n - (m + 1) := by
    refine card_filter_eq_Ico le_rfl fun k ↦ ⟨fun hlt ↦ ?_, fun ⟨hk1, hk2⟩ ↦ ?_⟩
    · have hsin : Real.sin (2 * Real.pi * k.val / n) < 0 := by linarith
      have hk0 : k.val ≠ 0 := by rintro h0; simp [h0] at hsin
      have hkm : k.val ≠ m := by rintro rfl; exact hsin.ne hsin_m
      refine ⟨?_, k.isLt⟩; by_contra hltm
      exact (sin_two_pi_mul_div_pos n k.val (by omega) (by omega)).not_gt hsin
    · have := sin_two_pi_mul_div_neg n k.val (by omega) hk2; linarith
  have hneg_card :
      (Finset.univ.filter fun k : Fin n ↦ -2 * Real.sin (2 * Real.pi * k.val / n) < 0).card =
        m - 1 := by
    refine card_filter_eq_Ico (by omega) fun k ↦ ⟨fun hgt ↦ ?_, fun ⟨hk1, hk2⟩ ↦ ?_⟩
    · have hsin : 0 < Real.sin (2 * Real.pi * k.val / n) := by linarith
      have hk0 : k.val ≠ 0 := by rintro h0; simp [h0] at hsin
      refine ⟨by omega, ?_⟩; by_contra hgem
      by_cases hkm : k.val = m
      · rw [hkm] at hsin; exact hsin.ne' hsin_m
      · exact (sin_two_pi_mul_div_neg n k.val (by omega) k.isLt).not_gt hsin
    · have := sin_two_pi_mul_div_pos n k.val (by omega) (by omega); linarith
  rw [hcomb.1, hcomb.2, hpos_card, hneg_card]; exact ⟨by omega, by omega⟩

private lemma cycleGraph_typeB {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (φ : (cycleGraph n).UnitGain) (he : Even n)
    (hg : ((cycleForwardWalk n hn).gain φ : ℂ) ≠ (-1 : ℂ) ^ (n / 2)) :
    posInertiaIndex φ = n / 2 ∧ negInertiaIndex φ = n / 2 := by
  obtain ⟨m, hm_eq⟩ := he
  have hm_half : n / 2 = m := by omega
  have hm2 : 2 ≤ m := by omega
  have hn_eq : n = 2 * m := by omega
  let z₀ := (cycleForwardWalk n hn).gain φ
  let w : Circle := z₀ * ((-1 : Circle) ^ m)⁻¹
  have hw : w ≠ 1 := by
    intro hw1; apply hg
    have hz : z₀ = (-1 : Circle) ^ m := mul_inv_eq_one.mp hw1
    simpa [z₀, hm_half] using congrArg (fun x : Circle ↦ (x : ℂ)) hz
  obtain ⟨α, hα0, hα2π, hα_eq⟩ := exists_mem_Ioo_two_pi_circle_exp_eq hw
  let ω : Circle := Circle.exp (Real.pi / 2 + α / n)
  have hn_ne_r : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hω : ω ^ n = z₀ := by
    rw [← Circle.exp_natCast_mul]
    have harg : (n : ℝ) * (Real.pi / 2 + α / n) = m * Real.pi + α := by
      rw [show (n : ℝ) = 2 * m by exact_mod_cast hn_eq]; field_simp [hn_ne_r]
    rw [harg, Circle.exp_add, Circle.exp_natCast_mul, circle_exp_pi, hα_eq]; simp [w]
  have hcomb := cycleGraph_inertia_of_pow_eq n hn φ hω
  have hd_eq : ∀ k : Fin n,
      2 * ((ω : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / (n : ℂ))).re =
        2 * Real.cos (Real.pi / 2 + (α + 2 * Real.pi * k.val) / n) := fun k ↦ by
    rw [d_val_of_circle_exp]; congr 2; ring
  simp_rw [hd_eq] at hcomb
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hn_r : (n : ℝ) = 2 * m := by exact_mod_cast hn_eq
  have hcos_neg : ∀ k : Fin n, k.val < m →
      Real.cos (Real.pi / 2 + (α + 2 * Real.pi * k.val) / n) < 0 := by
    intro k hk
    have h1 : (k.val : ℝ) + 1 ≤ m := by exact_mod_cast hk
    have hk_le : (k.val : ℝ) ≤ m - 1 := by linarith
    have hx_pos : 0 < (α + 2 * Real.pi * k.val) / n := by positivity
    have hx_lt : (α + 2 * Real.pi * k.val) / n < Real.pi := by
      rw [div_lt_iff₀ hn_pos]; nlinarith [Real.pi_pos]
    exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
  have hcos_pos : ∀ k : Fin n, m ≤ k.val →
      0 < Real.cos (Real.pi / 2 + (α + 2 * Real.pi * k.val) / n) := by
    intro k hk
    have hk_ge : (m : ℝ) ≤ k.val := by exact_mod_cast hk
    have h1 : (k.val : ℝ) + 1 ≤ 2 * m := by exact_mod_cast (by omega : k.val + 1 ≤ 2 * m)
    have hk_le : (k.val : ℝ) ≤ 2 * m - 1 := by linarith
    have hx_gt : Real.pi < (α + 2 * Real.pi * k.val) / n := by
      rw [lt_div_iff₀ hn_pos]; nlinarith [Real.pi_pos]
    have hx_lt : (α + 2 * Real.pi * k.val) / n < 2 * Real.pi := by
      rw [div_lt_iff₀ hn_pos]; nlinarith [Real.pi_pos]
    rw [← Real.cos_sub_two_pi]; exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hpos_card :
      (Finset.univ.filter fun k : Fin n ↦
        0 < 2 * Real.cos (Real.pi / 2 + (α + 2 * Real.pi * k.val) / n)).card = n - m := by
    refine card_filter_eq_Ico le_rfl fun k ↦ ⟨fun hgt ↦ ?_, fun ⟨hk, _⟩ ↦ ?_⟩
    · refine ⟨?_, k.isLt⟩; by_contra hlt; exact absurd (hcos_neg k (not_le.mp hlt)) (by linarith)
    · have := hcos_pos k hk; linarith
  have hneg_card :
      (Finset.univ.filter fun k : Fin n ↦
        2 * Real.cos (Real.pi / 2 + (α + 2 * Real.pi * k.val) / n) < 0).card = m - 0 := by
    refine card_filter_eq_Ico (by omega) fun k ↦ ⟨fun hlt ↦ ?_, fun ⟨_, hk⟩ ↦ ?_⟩
    · refine ⟨Nat.zero_le _, ?_⟩; by_contra hge
      exact absurd (hcos_pos k (not_lt.mp hge)) (by linarith)
    · have := hcos_neg k hk; linarith
  rw [hcomb.1, hcomb.2, hpos_card, hneg_card]; exact ⟨by omega, by omega⟩

private lemma neg_one_circle_pow_mul_odd (m n : ℕ) (hn : Odd n) :
    ((-1 : Circle) ^ m) ^ n = (-1 : Circle) ^ m := by
  rw [← pow_mul]
  rcases Nat.even_or_odd m with hm | hm
  · simp [hm.neg_one_pow, (hm.mul_right n).neg_one_pow]
  · simp [hm.neg_one_pow, (hm.mul hn).neg_one_pow]

private lemma cycleGraph_typeC {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (φ : (cycleGraph n).UnitGain) (ho : Odd n)
    (hg : 0 < ((-1 : ℂ) ^ ((n - 1) / 2) * ((cycleForwardWalk n hn).gain φ : ℂ)).re) :
    posInertiaIndex φ = (n + 1) / 2 ∧ negInertiaIndex φ = (n - 1) / 2 := by
  have ⟨m, hm_eq⟩ := ho
  have hm_half : (n - 1) / 2 = m := by omega
  have hm1 : 1 ≤ m := by omega
  have hn_eq : n = 2 * m + 1 := by omega
  let z₀ := (cycleForwardWalk n hn).gain φ
  let w : Circle := (-1 : Circle) ^ m * z₀
  have hw_re : 0 < (w : ℂ).re := by simpa [w, hm_half] using hg
  obtain ⟨hα_gt, hα_lt⟩ := arg_mem_Ioo_pi_div_two_of_re_pos hw_re
  let α := Complex.arg (w : ℂ)
  have hα_exp : Circle.exp α = w := by
    apply Circle.ext; rw [Circle.coe_exp]
    simpa [α] using Complex.norm_mul_exp_arg_mul_I (w : ℂ)
  let ω : Circle := (-1 : Circle) ^ m * Circle.exp (α / n)
  have hn_ne_r : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hω : ω ^ n = z₀ := by
    rw [mul_pow, neg_one_circle_pow_mul_odd m n ho, ← Circle.exp_natCast_mul,
      mul_div_cancel₀ α hn_ne_r, hα_exp]
    dsimp [w]; rw [← mul_assoc, ← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul m), one_mul]
  have hcomb := cycleGraph_inertia_of_pow_eq n hn φ hω
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hn_r : (n : ℝ) = 2 * m + 1 := by exact_mod_cast hn_eq
  have hcos_pos_low : ∀ k : Fin n, 2 * k.val ≤ m →
      0 < Real.cos ((α + 2 * Real.pi * k.val) / n) := by
    intro k hk
    have hk_r : 2 * (k.val : ℝ) ≤ m := by exact_mod_cast hk
    have hk0 : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
    have hx_gt : -(Real.pi / 2) < (α + 2 * Real.pi * k.val) / n := by
      rw [lt_div_iff₀ hn_pos]; nlinarith [Real.pi_pos]
    have hx_lt : (α + 2 * Real.pi * k.val) / n < Real.pi / 2 := by
      rw [div_lt_iff₀ hn_pos]; nlinarith [Real.pi_pos]
    exact Real.cos_pos_of_mem_Ioo ⟨hx_gt, hx_lt⟩
  have hcos_neg_mid : ∀ k : Fin n, m < 2 * k.val → 4 * k.val ≤ 3 * n - 1 →
      Real.cos ((α + 2 * Real.pi * k.val) / n) < 0 := by
    intro k hk1 hk2
    have h1 : (m : ℝ) + 1 ≤ 2 * k.val := by exact_mod_cast hk1
    have h2 : 4 * (k.val : ℝ) + 1 ≤ 3 * n := by exact_mod_cast (by omega : 4 * k.val + 1 ≤ 3 * n)
    have hx_gt : Real.pi / 2 < (α + 2 * Real.pi * k.val) / n := by
      rw [lt_div_iff₀ hn_pos]; nlinarith [Real.pi_pos]
    have hx_lt : (α + 2 * Real.pi * k.val) / n < Real.pi + Real.pi / 2 := by
      rw [div_lt_iff₀ hn_pos]; nlinarith [Real.pi_pos]
    exact Real.cos_neg_of_pi_div_two_lt_of_lt hx_gt hx_lt
  have hcos_pos_high : ∀ k : Fin n, 3 * n + 1 ≤ 4 * k.val →
      0 < Real.cos ((α + 2 * Real.pi * k.val) / n) := by
    intro k hk
    have h1 : 3 * (n : ℝ) + 1 ≤ 4 * k.val := by exact_mod_cast hk
    have hk_le : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
    have hx_gt : -(Real.pi / 2) < (α + 2 * Real.pi * k.val) / n - 2 * Real.pi := by
      rw [lt_sub_iff_add_lt, lt_div_iff₀ hn_pos]; nlinarith [Real.pi_pos]
    have hx_lt : (α + 2 * Real.pi * k.val) / n - 2 * Real.pi < Real.pi / 2 := by
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hn_pos]; nlinarith [Real.pi_pos]
    rw [← Real.cos_sub_two_pi]; exact Real.cos_pos_of_mem_Ioo ⟨hx_gt, hx_lt⟩
  have hpos_cos :
      (Finset.univ.filter fun k : Fin n ↦ 0 < Real.cos ((α + 2 * Real.pi * k.val) / n)).card =
        (m / 2 + 1 - 0) + (n - (n - m / 2)) := by
    refine card_filter_eq_two_Ico (by omega) (by omega) le_rfl fun k ↦ ⟨fun hgt ↦ ?_, ?_⟩
    · by_cases h1 : k.val < m / 2 + 1
      · exact Or.inl ⟨Nat.zero_le _, h1⟩
      · by_cases h2 : n - m / 2 ≤ k.val
        · exact Or.inr ⟨h2, k.isLt⟩
        · exact absurd (hcos_neg_mid k (by omega) (by omega)) (not_lt.mpr hgt.le)
    · rintro (⟨_, hk⟩ | ⟨hk, _⟩)
      · exact hcos_pos_low k (by omega)
      · exact hcos_pos_high k (by omega)
  have hneg_cos :
      (Finset.univ.filter fun k : Fin n ↦ Real.cos ((α + 2 * Real.pi * k.val) / n) < 0).card =
        (n - m / 2) - (m / 2 + 1) := by
    refine card_filter_eq_Ico (by omega) fun k ↦ ⟨fun hlt ↦ ⟨?_, ?_⟩, ?_⟩
    · by_contra h1; exact absurd (hcos_pos_low k (by omega)) (not_lt.mpr hlt.le)
    · by_contra h2; exact absurd (hcos_pos_high k (by omega)) (not_lt.mpr hlt.le)
    · rintro ⟨h1, h2⟩; exact hcos_neg_mid k (by omega) (by omega)
  rcases Nat.even_or_odd m with hm_ev | hm_od
  · obtain ⟨r, hr⟩ := hm_ev
    have hω_exp : ω = Circle.exp (α / n) := by simp [ω, hr]
    have hd_eq : ∀ k : Fin n,
        2 * ((ω : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / (n : ℂ))).re =
          2 * Real.cos ((α + 2 * Real.pi * k.val) / n) := fun k ↦ by
      rw [hω_exp, d_val_of_circle_exp]; congr 2; ring
    have h2p : ∀ x : ℝ, (0 < 2 * x ↔ 0 < x) := fun x ↦ by constructor <;> intro h <;> linarith
    have h2n : ∀ x : ℝ, (2 * x < 0 ↔ x < 0) := fun x ↦ by constructor <;> intro h <;> linarith
    simp_rw [hd_eq, h2p, h2n] at hcomb
    rw [hcomb.1, hcomb.2, hpos_cos, hneg_cos]; exact ⟨by omega, by omega⟩
  · obtain ⟨r, hr⟩ := hm_od
    have hω_exp : ω = Circle.exp (Real.pi + α / n) := by
      have hneg1 : (-1 : Circle) ^ m = -1 := by
        rw [hr, pow_add, pow_one, Even.neg_one_pow (even_two_mul r), one_mul]
      rw [show ω = (-1 : Circle) ^ m * Circle.exp (α / n) from rfl, hneg1]
      apply Circle.ext; rw [Circle.coe_mul, Circle.coe_neg, Circle.coe_one, Circle.coe_exp,
        Circle.coe_exp, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
    have hd_eq : ∀ k : Fin n,
        2 * ((ω : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / (n : ℂ))).re =
          -2 * Real.cos ((α + 2 * Real.pi * k.val) / n) := fun k ↦ by
      rw [hω_exp, d_val_of_circle_exp]
      rw [show Real.pi + α / (n : ℝ) + 2 * Real.pi * k.val / n =
        (α + 2 * Real.pi * k.val) / n + Real.pi by ring, Real.cos_add_pi]; ring
    have hm2p : ∀ x : ℝ, (0 < -2 * x ↔ x < 0) := fun x ↦ by constructor <;> intro h <;> linarith
    have hm2n : ∀ x : ℝ, (-2 * x < 0 ↔ 0 < x) := fun x ↦ by constructor <;> intro h <;> linarith
    simp_rw [hd_eq, hm2p, hm2n] at hcomb
    rw [hcomb.1, hcomb.2, hneg_cos, hpos_cos]; exact ⟨by omega, by omega⟩

private lemma cycleGraph_typeE_aux {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (φ : (cycleGraph n).UnitGain) (ho : Odd n)
    (hg : (-1 : Circle) ^ ((n - 1) / 2) * (cycleForwardWalk n hn).gain φ =
      Circle.exp (Real.pi / 2)) :
    posInertiaIndex φ = (n - 1) / 2 ∧ negInertiaIndex φ = (n - 1) / 2 := by
  obtain ⟨m, hm_eq⟩ := ho
  have hm_half : (n - 1) / 2 = m := by omega
  have hn_eq : n = 2 * m + 1 := by omega
  let ω : Circle := Circle.exp (Real.pi / 2)
  have hω : ω ^ n = (cycleForwardWalk n hn).gain φ := by
    calc ω ^ n = ω ^ (2 * m) * ω := by rw [hn_eq, pow_succ]
      _ = (-1 : Circle) ^ m * ((-1 : Circle) ^ ((n - 1) / 2) * (cycleForwardWalk n hn).gain φ) :=
          by rw [circle_exp_pi_div_two_pow_two_mul, hg]
      _ = (cycleForwardWalk n hn).gain φ := by
          rw [hm_half, ← mul_assoc, ← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul m),
            one_mul]
  have hcomb := cycleGraph_inertia_of_pow_eq n hn φ hω
  have hd_eq : ∀ k : Fin n,
      2 * ((ω : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / (n : ℂ))).re =
        -2 * Real.sin (2 * Real.pi * k.val / n) := fun k ↦ by
    rw [d_val_of_circle_exp, add_comm, Real.cos_add_pi_div_two]; ring
  simp_rw [hd_eq] at hcomb
  have hpos_card :
      (Finset.univ.filter fun k : Fin n ↦ 0 < -2 * Real.sin (2 * Real.pi * k.val / n)).card =
        n - (m + 1) := by
    refine card_filter_eq_Ico (by omega) fun k ↦ ⟨fun hgt ↦ ?_, fun ⟨hk1, hk2⟩ ↦ ?_⟩
    · have hsin : Real.sin (2 * Real.pi * k.val / n) < 0 := by linarith
      have hk0 : k.val ≠ 0 := by rintro h0; simp [h0] at hsin
      refine ⟨?_, k.isLt⟩; by_contra hlem
      exact (sin_two_pi_mul_div_pos n k.val (by omega) (by omega)).not_gt hsin
    · have := sin_two_pi_mul_div_neg n k.val (by omega) hk2; linarith
  have hneg_card :
      (Finset.univ.filter fun k : Fin n ↦ -2 * Real.sin (2 * Real.pi * k.val / n) < 0).card =
        (m + 1) - 1 := by
    refine card_filter_eq_Ico (by omega) fun k ↦ ⟨fun hlt ↦ ?_, fun ⟨hk1, hk2⟩ ↦ ?_⟩
    · have hsin : 0 < Real.sin (2 * Real.pi * k.val / n) := by linarith
      have hk0 : k.val ≠ 0 := by rintro h0; simp [h0] at hsin
      refine ⟨by omega, ?_⟩; by_contra hge
      exact (sin_two_pi_mul_div_neg n k.val (by omega) k.isLt).not_gt hsin
    · have := sin_two_pi_mul_div_pos n k.val (by omega) (by omega); linarith
  rw [hcomb.1, hcomb.2, hpos_card, hneg_card]; exact ⟨by omega, by omega⟩

private lemma cycleGraph_typeE {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (φ : (cycleGraph n).UnitGain) (ho : Odd n)
    (hg : ((-1 : ℂ) ^ ((n - 1) / 2) * ((cycleForwardWalk n hn).gain φ : ℂ)).re = 0) :
    posInertiaIndex φ = (n - 1) / 2 ∧ negInertiaIndex φ = (n - 1) / 2 := by
  let w : Circle := (-1 : Circle) ^ ((n - 1) / 2) * (cycleForwardWalk n hn).gain φ
  have hsq : (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 = 1 := by
    have h := Circle.normSq_coe w; rwa [Complex.normSq_apply, ← sq, ← sq] at h
  have hre : (w : ℂ).re = 0 := by simpa [w] using hg
  rw [hre, zero_pow two_ne_zero, zero_add, sq_eq_one_iff] at hsq
  have hpi2 : (Circle.exp (Real.pi / 2) : ℂ) = Complex.I := by
    rw [Circle.coe_exp, Complex.exp_mul_I]; push_cast
    rw [Complex.cos_pi_div_two, Complex.sin_pi_div_two]; ring
  rcases hsq with him | him
  · have hw : w = Circle.exp (Real.pi / 2) :=
      Circle.ext (Complex.ext (by simp [hre, hpi2]) (by simp [him, hpi2]))
    exact cycleGraph_typeE_aux hn φ ho hw
  · have hneg : (-1 : Circle) ^ ((n - 1) / 2) * (cycleForwardWalk n hn).gain (-φ) =
        Circle.exp (Real.pi / 2) := by
      rw [Walk.gain_neg, cycleForwardWalk_length, ho.neg_one_pow]
      have hneg_w : -w = Circle.exp (Real.pi / 2) :=
        Circle.ext (Complex.ext (by simp [hre, hpi2]) (by simp [him, hpi2]))
      simpa [w, mul_assoc] using hneg_w
    have h := cycleGraph_typeE_aux hn (-φ) ho hneg
    rw [posInertiaIndex_neg, negInertiaIndex_neg] at h; exact ⟨h.2, h.1⟩

private lemma transport_cycleType_of_iso {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} [NeZero n] (hn : 3 ≤ n) (e : G ≃g cycleGraph n)
    (φ : G.UnitGain) (γ : SimpleCycle G) :
    let ψ : (cycleGraph n).UnitGain := φ.pullback e.symm.toHom
    posInertiaIndex φ = posInertiaIndex ψ ∧
      negInertiaIndex φ = negInertiaIndex ψ ∧
      cycleType φ γ = walkCycleType ψ (cycleForwardWalk n hn) := by
  classical
  let ψ : (cycleGraph n).UnitGain := φ.pullback e.symm.toHom
  have hpb : ψ.pullback e.toHom = φ := by ext u v hadj; simp [ψ]
  have hp : posInertiaIndex φ = posInertiaIndex ψ := by
    rw [← hpb]; exact posInertiaIndex_pullback_iso e ψ
  have hneg : negInertiaIndex φ = negInertiaIndex ψ := by
    rw [← hpb]; exact negInertiaIndex_pullback_iso e ψ
  obtain ⟨u, c, hc, rfl⟩ := γ.exists_ofWalk_eq
  have hct : cycleType φ (SimpleCycle.ofWalk c hc) = walkCycleType ψ (cycleForwardWalk n hn) := by
    rw [← hpb, cycleType_pullback_embedding e.toEmbedding ψ c hc, cycleType_cycleGraph_eq n hn ψ]
  exact ⟨hp, hneg, hct⟩

/-- Positive and negative inertia indices of a Type A complex unit gain cycle of order `n ≥ 3`. -/
theorem lemma_2_8_typeA {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n : ℕ} (hn : 3 ≤ n) (e : G ≃g cycleGraph n) (φ : G.UnitGain)
    {γ : SimpleCycle G} (hA : cycleType φ γ = .typeA) :
    posInertiaIndex φ = (n - 2) / 2 ∧ negInertiaIndex φ = (n - 2) / 2 := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨hp, hneg, hct⟩ := transport_cycleType_of_iso hn e φ γ
  rw [hA, walkCycleType_def, cycleForwardWalk_length] at hct
  by_cases he : Even n
  · simp only [he, ↓reduceIte] at hct; split_ifs at hct with hg
    have h := cycleGraph_typeA hn _ he hg; exact ⟨hp.trans h.1, hneg.trans h.2⟩
  · simp only [he, ↓reduceIte] at hct; split_ifs at hct

/-- Positive and negative inertia indices of a Type B complex unit gain cycle of order `n ≥ 3`. -/
theorem lemma_2_8_typeB {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n : ℕ} (hn : 3 ≤ n) (e : G ≃g cycleGraph n) (φ : G.UnitGain)
    {γ : SimpleCycle G} (hB : cycleType φ γ = .typeB) :
    posInertiaIndex φ = n / 2 ∧ negInertiaIndex φ = n / 2 := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨hp, hneg, hct⟩ := transport_cycleType_of_iso hn e φ γ
  rw [hB, walkCycleType_def, cycleForwardWalk_length] at hct
  by_cases he : Even n
  · simp only [he, ↓reduceIte] at hct; split_ifs at hct with hg
    have h := cycleGraph_typeB hn _ he hg; exact ⟨hp.trans h.1, hneg.trans h.2⟩
  · simp only [he, ↓reduceIte] at hct; split_ifs at hct

/-- Positive and negative inertia indices of a Type C complex unit gain cycle of order `n ≥ 3`. -/
theorem lemma_2_8_typeC {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n : ℕ} (hn : 3 ≤ n) (e : G ≃g cycleGraph n) (φ : G.UnitGain)
    {γ : SimpleCycle G} (hC : cycleType φ γ = .typeC) :
    posInertiaIndex φ = (n + 1) / 2 ∧ negInertiaIndex φ = (n - 1) / 2 := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨hp, hneg, hct⟩ := transport_cycleType_of_iso hn e φ γ
  rw [hC, walkCycleType_def, cycleForwardWalk_length] at hct
  by_cases he : Even n
  · simp only [he, ↓reduceIte] at hct; split_ifs at hct
  · have ho : Odd n := Nat.not_even_iff_odd.mp he
    simp only [he, ↓reduceIte] at hct; split_ifs at hct with hgt
    have h := cycleGraph_typeC hn _ ho hgt; exact ⟨hp.trans h.1, hneg.trans h.2⟩

/-- Positive and negative inertia indices of a Type D complex unit gain cycle of order `n ≥ 3`. -/
theorem lemma_2_8_typeD {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n : ℕ} (hn : 3 ≤ n) (e : G ≃g cycleGraph n) (φ : G.UnitGain)
    {γ : SimpleCycle G} (hD : cycleType φ γ = .typeD) :
    posInertiaIndex φ = (n - 1) / 2 ∧ negInertiaIndex φ = (n + 1) / 2 := by
  have h := lemma_2_8_typeC hn e (-φ) ((cycleType_neg_eq_typeC_iff φ γ).mpr hD)
  rw [posInertiaIndex_neg, negInertiaIndex_neg] at h
  exact ⟨h.2, h.1⟩

/-- Positive and negative inertia indices of a Type E complex unit gain cycle of order `n ≥ 3`. -/
theorem lemma_2_8_typeE {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n : ℕ} (hn : 3 ≤ n) (e : G ≃g cycleGraph n) (φ : G.UnitGain)
    {γ : SimpleCycle G} (hE : cycleType φ γ = .typeE) :
    posInertiaIndex φ = (n - 1) / 2 ∧ negInertiaIndex φ = (n - 1) / 2 := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨hp, hneg, hct⟩ := transport_cycleType_of_iso hn e φ γ
  rw [hE, walkCycleType_def, cycleForwardWalk_length] at hct
  by_cases he : Even n
  · simp only [he, ↓reduceIte] at hct; split_ifs at hct
  · have ho : Odd n := Nat.not_even_iff_odd.mp he
    simp only [he, ↓reduceIte] at hct; split_ifs at hct with hgt hlt
    have h := cycleGraph_typeE hn _ ho (by linarith)
    exact ⟨hp.trans h.1, hneg.trans h.2⟩

/-- Exact positive and negative inertia indices of a complex unit gain cycle `G^φ` of order `n ≥ 3`
classified by `cycleType φ γ` across Types A–E. -/
theorem lemma_2_8 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n : ℕ} (hn : 3 ≤ n) (e : G ≃g cycleGraph n) (φ : G.UnitGain) (γ : SimpleCycle G) :
    (posInertiaIndex φ, negInertiaIndex φ) =
      match cycleType φ γ with
      | .typeA => ((n - 2) / 2, (n - 2) / 2)
      | .typeB => (n / 2, n / 2)
      | .typeC => ((n + 1) / 2, (n - 1) / 2)
      | .typeD => ((n - 1) / 2, (n + 1) / 2)
      | .typeE => ((n - 1) / 2, (n - 1) / 2) := by
  cases ht : cycleType φ γ with
  | typeA => have h := lemma_2_8_typeA hn e φ ht; simp [h.1, h.2]
  | typeB => have h := lemma_2_8_typeB hn e φ ht; simp [h.1, h.2]
  | typeC => have h := lemma_2_8_typeC hn e φ ht; simp [h.1, h.2]
  | typeD => have h := lemma_2_8_typeD hn e φ ht; simp [h.1, h.2]
  | typeE => have h := lemma_2_8_typeE hn e φ ht; simp [h.1, h.2]

end CycleInertia

/-! ### 2. Subgraphs, Connected Components, and Edgelessness (`le:2.9`) -/

section SubgraphAndComponents

private lemma posInertiaIndex_congr_fintype {V : Type*} (f₁ f₂ : Fintype V)
    {G : SimpleGraph V} [DecidableRel G.Adj] (φ : G.UnitGain) :
    @posInertiaIndex V G f₁ _ φ = @posInertiaIndex V G f₂ _ φ := by
  obtain rfl : f₁ = f₂ := Subsingleton.elim f₁ f₂; rfl

/-- Pulling back a unit gain along a graph embedding cannot increase `posInertiaIndex`. -/
theorem posInertiaIndex_pullback_embedding_le {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (f : G ↪g H) (φ : H.UnitGain) :
    posInertiaIndex (φ.pullback f.toHom) ≤ posInertiaIndex φ := by
  rw [posInertiaIndex_def, posInertiaIndex_def]
  have heq : (φ.pullback f.toHom).adjMatrix = φ.adjMatrix.submatrix f f := by
    ext i j; simp [UnitGain.adjMatrix_apply, f.map_rel_iff]
  have key : ∀ {A : Matrix V V ℂ} (hA : A.IsHermitian),
      A = φ.adjMatrix.submatrix f f → hA.posInertia ≤ φ.isHermitian_adjMatrix.posInertia := by
    rintro A hA rfl; exact φ.isHermitian_adjMatrix.posInertia_submatrix_le f.toEmbedding
  exact key (φ.pullback f.toHom).isHermitian_adjMatrix heq

/-- Pulling back a unit gain along a graph embedding cannot increase `negInertiaIndex`. -/
theorem negInertiaIndex_pullback_embedding_le {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (f : G ↪g H) (φ : H.UnitGain) :
    negInertiaIndex (φ.pullback f.toHom) ≤ negInertiaIndex φ := by
  have h := posInertiaIndex_pullback_embedding_le f (-φ)
  rwa [UnitGain.pullback_neg, posInertiaIndex_neg, posInertiaIndex_neg] at h

/-- Restricting a unit gain graph to an induced subgraph cannot increase `posInertiaIndex`. -/
theorem posInertiaIndex_induce_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (φ : G.UnitGain) (s : Set V) [Fintype s] :
    posInertiaIndex (unitGainInduce φ s) ≤ posInertiaIndex φ := by
  rw [unitGainInduce_def]
  exact posInertiaIndex_pullback_embedding_le (Embedding.induce s) φ

/-- Restricting a unit gain graph to an induced subgraph cannot increase `negInertiaIndex`. -/
theorem negInertiaIndex_induce_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (φ : G.UnitGain) (s : Set V) [Fintype s] :
    negInertiaIndex (unitGainInduce φ s) ≤ negInertiaIndex φ := by
  rw [unitGainInduce_def]
  exact negInertiaIndex_pullback_embedding_le (Embedding.induce s) φ

/-- Monotonicity of positive and negative inertia indices under taking an induced subgraph. -/
theorem lemma_2_9_a {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (φ : G.UnitGain) (s : Set V) [Fintype s] :
    posInertiaIndex (unitGainInduce φ s) ≤ posInertiaIndex φ ∧
      negInertiaIndex (unitGainInduce φ s) ≤ negInertiaIndex φ :=
  ⟨posInertiaIndex_induce_le φ s, negInertiaIndex_induce_le φ s⟩

/-- `posInertiaIndex` equals the sum of `posInertiaIndex` over all connected components. -/
theorem posInertiaIndex_eq_sum_connectedComponents {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (φ : G.UnitGain)
    [Fintype G.ConnectedComponent] [∀ c : G.ConnectedComponent, Fintype c.supp] :
    posInertiaIndex φ = ∑ c : G.ConnectedComponent, posInertiaIndex (unitGainInduce φ c.supp) := by
  classical
  let setOf : Finset G.ConnectedComponent → Set V := fun S ↦ {v : V | G.connectedComponentMk v ∈ S}
  have hsum : ∀ S : Finset G.ConnectedComponent,
      @posInertiaIndex _ (G.induce (setOf S)) (Subtype.fintype _) _
          (unitGainInduce φ (setOf S)) =
        ∑ c ∈ S, posInertiaIndex (unitGainInduce φ c.supp) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have : IsEmpty (setOf ∅) := ⟨fun v ↦ Finset.notMem_empty _ v.2⟩
      exact posInertiaIndex_of_isEmpty _
    | @insert c S hc ih =>
      let eqv : c.supp ⊕ setOf S ≃ setOf (insert c S) :=
        { toFun := fun
            | .inl u => ⟨u.1, by simp [setOf, (ConnectedComponent.mem_supp_iff c u.1).mp u.2]⟩
            | .inr u => ⟨u.1, Finset.mem_insert_of_mem u.2⟩
          invFun := fun u ↦
            if h : G.connectedComponentMk u.1 = c then .inl ⟨u.1, h⟩
            else .inr ⟨u.1, by
              have hu := u.2
              simp only [setOf, Set.mem_ofPred_eq, Finset.mem_insert] at hu
              exact hu.resolve_left h⟩
          left_inv := fun
            | .inl u => by
              have hu := (ConnectedComponent.mem_supp_iff c u.1).mp u.2; simp [hu]
            | .inr u => by
              have hne : G.connectedComponentMk u.1 ≠ c := fun h ↦ hc (h ▸ u.2); simp [hne]
          right_inv := fun u ↦ by by_cases h : G.connectedComponentMk u.1 = c <;> simp [h] }
      let iso : G.induce c.supp ⊕g G.induce (setOf S) ≃g G.induce (setOf (insert c S)) :=
        { toEquiv := eqv
          map_rel_iff' := by
            rintro (a | a) (b | b)
            · rfl
            · simp only [sum_adj, induce_adj, Equiv.coe_fn_mk, eqv, iff_false]
              intro hadj
              have ha := (ConnectedComponent.mem_supp_iff c a.1).mp a.2
              have hb : G.connectedComponentMk b.1 ∈ S := b.2
              rw [← ConnectedComponent.connectedComponentMk_eq_of_adj hadj, ha] at hb
              exact hc hb
            · simp only [sum_adj, induce_adj, Equiv.coe_fn_mk, eqv, iff_false]
              intro hadj
              have ha : G.connectedComponentMk a.1 ∈ S := a.2
              have hb := (ConnectedComponent.mem_supp_iff c b.1).mp b.2
              rw [ConnectedComponent.connectedComponentMk_eq_of_adj hadj, hb] at ha
              exact hc ha
            · rfl }
      have hpb :
          (unitGainInduce φ (setOf (insert c S))).pullback iso.toHom =
            unitGainSum (unitGainInduce φ c.supp) (unitGainInduce φ (setOf S)) := by
        refine UnitGain.ext_apply_iff.mpr fun a b hadj ↦ ?_
        rcases a with a | a <;> rcases b with b | b
        · have h' : (G.induce c.supp).Adj a b := hadj
          rw [UnitGain.pullback_apply, unitGainInduce_apply, unitGainSum_apply_inl]
          exact (unitGainInduce_apply φ c.supp h').symm
        · cases hadj
        · cases hadj
        · have h' : (G.induce (setOf S)).Adj a b := hadj
          rw [UnitGain.pullback_apply, unitGainInduce_apply, unitGainSum_apply_inr]
          exact (unitGainInduce_apply φ (setOf S) h').symm
      have h1 := (posInertiaIndex_pullback_iso iso (unitGainInduce φ (setOf (insert c S)))).symm
      rw [hpb, posInertiaIndex_unitGainSum] at h1
      have hc_eq := posInertiaIndex_congr_fintype
        (G := G.induce (setOf (insert c S))) inferInstance (Subtype.fintype _)
        (unitGainInduce φ (setOf (insert c S)))
      have hs_eq := posInertiaIndex_congr_fintype
        (G := G.induce (setOf S)) inferInstance (Subtype.fintype _) (unitGainInduce φ (setOf S))
      rw [← hc_eq, h1, hs_eq, ih, Finset.sum_insert hc]
  let isoUniv : G.induce (setOf Finset.univ) ≃g G :=
    { toFun := fun v ↦ v.1, invFun := fun v ↦ ⟨v, Finset.mem_univ _⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  have h1 := (posInertiaIndex_pullback_iso isoUniv φ).symm
  have hpb : φ.pullback isoUniv.toHom = unitGainInduce φ (setOf Finset.univ) :=
    UnitGain.ext_apply_iff.mpr fun a b hadj ↦ by simp [isoUniv, unitGainInduce_apply]
  have heq_f := posInertiaIndex_congr_fintype
    (G := G.induce (setOf Finset.univ)) inferInstance (Subtype.fintype _)
    (unitGainInduce φ (setOf Finset.univ))
  rw [hpb, heq_f, hsum Finset.univ] at h1
  exact h1

/-- `negInertiaIndex` equals the sum of `negInertiaIndex` over all connected components. -/
theorem negInertiaIndex_eq_sum_connectedComponents {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (φ : G.UnitGain)
    [Fintype G.ConnectedComponent] [∀ c : G.ConnectedComponent, Fintype c.supp] :
    negInertiaIndex φ = ∑ c : G.ConnectedComponent, negInertiaIndex (unitGainInduce φ c.supp) := by
  have h := posInertiaIndex_eq_sum_connectedComponents (-φ)
  simpa [posInertiaIndex_neg, unitGainInduce_neg] using h

/-- Additivity of positive and negative inertia indices over the connected components of `G`. -/
theorem lemma_2_9_b {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (φ : G.UnitGain) [Fintype G.ConnectedComponent]
    [∀ c : G.ConnectedComponent, Fintype c.supp] :
    posInertiaIndex φ = ∑ c : G.ConnectedComponent, posInertiaIndex (unitGainInduce φ c.supp) ∧
      negInertiaIndex φ =
        ∑ c : G.ConnectedComponent, negInertiaIndex (unitGainInduce φ c.supp) :=
  ⟨posInertiaIndex_eq_sum_connectedComponents φ, negInertiaIndex_eq_sum_connectedComponents φ⟩

private def j2Matrix : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1

private lemma isHermitian_j2Matrix : j2Matrix.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [j2Matrix]

private lemma posInertia_and_negInertia_j2Matrix :
    isHermitian_j2Matrix.posInertia = 1 ∧ isHermitian_j2Matrix.negInertia = 1 := by
  let P : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then (-1 : ℂ) else 1
  let d : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else -2
  have hP_det : P.det = -2 := by rw [Matrix.det_fin_two]; simp [P]; norm_num
  have hP : IsUnit P.det := isUnit_iff_ne_zero.mpr (by rw [hP_det]; norm_num)
  have hdiag : P * j2Matrix * Pᴴ = Matrix.diagonal (fun i ↦ (d i : ℂ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, j2Matrix, d, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hdp : ∀ {B : Matrix (Fin 2) (Fin 2) ℂ} (hB : B.IsHermitian),
      B = Matrix.diagonal (fun i ↦ (d i : ℂ)) → hB.posInertia = 1 := by
    rintro B hB rfl; rw [Matrix.IsHermitian.posInertia_diagonal]
    change (Finset.univ.filter fun i : Fin 2 ↦ 0 < (if i = 0 then (2 : ℝ) else -2)).card = 1
    exact Finset.card_eq_one.mpr ⟨0, by ext i; fin_cases i <;> simp⟩
  have hdn : ∀ {B : Matrix (Fin 2) (Fin 2) ℂ} (hB : B.IsHermitian),
      B = Matrix.diagonal (fun i ↦ (d i : ℂ)) → hB.negInertia = 1 := by
    rintro B hB rfl; rw [Matrix.IsHermitian.negInertia_diagonal]
    change (Finset.univ.filter fun i : Fin 2 ↦ (if i = 0 then (2 : ℝ) else -2) < 0).card = 1
    exact Finset.card_eq_one.mpr ⟨1, by ext i; fin_cases i <;> simp⟩
  exact ⟨(isHermitian_j2Matrix.posInertia_congr hP).symm.trans (hdp _ hdiag),
    (isHermitian_j2Matrix.negInertia_congr hP).symm.trans (hdn _ hdiag)⟩

/-- `posInertiaIndex φ = 0` if and only if `G` has no edges (`G = ⊥`). -/
theorem posInertiaIndex_eq_zero_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (φ : G.UnitGain) :
    posInertiaIndex φ = 0 ↔ G = ⊥ := by
  constructor
  · intro hp
    classical
    by_contra hne
    have hadj : ∃ u v : V, G.Adj u v := by
      by_contra! hno
      exact hne (SimpleGraph.ext (funext fun u ↦ funext fun v ↦ propext ⟨hno u v, False.elim⟩))
    obtain ⟨u, v, huv⟩ := hadj
    let f : (⊤ : SimpleGraph (Fin 2)) ↪g G :=
      { toFun := fun i ↦ if i = 0 then u else v
        inj' := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [huv.ne, huv.ne.symm]
        map_rel_iff' := fun {i j} ↦ by
          fin_cases i <;> fin_cases j
          · change G.Adj u u ↔ (0 : Fin 2) ≠ 0; simp
          · change G.Adj u v ↔ (0 : Fin 2) ≠ 1; simp [huv]
          · change G.Adj v u ↔ (1 : Fin 2) ≠ 0; simp [huv.symm]
          · change G.Adj v v ↔ (1 : Fin 2) ≠ 1; simp }
    let ψ : (⊤ : SimpleGraph (Fin 2)).UnitGain := φ.pullback f.toHom
    have hadj01 : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
    let ζ : Fin 2 → Circle := fun i ↦ if i = 0 then 1 else (ψ.toFun 0 1 hadj01)⁻¹
    let ψ' := ψ.switch ζ
    have h01 : ψ'.toFun 0 1 hadj01 = 1 := by
      rw [UnitGain.switch_apply]; apply Circle.ext; simp [ζ]
    have h10 : ψ'.toFun 1 0 hadj01.symm = 1 := by
      rw [ψ'.apply_symm hadj01, h01, inv_one]
    have hadj_j2 : ψ'.adjMatrix = j2Matrix := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [UnitGain.adjMatrix_apply, j2Matrix, h01, h10]
    have hp1 : posInertiaIndex (ψ.switch ζ) = 1 := by
      change posInertiaIndex ψ' = 1
      rw [posInertiaIndex_def]
      have key : ∀ {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian),
          A = j2Matrix → hA.posInertia = 1 := by
        rintro A hA rfl; exact posInertia_and_negInertia_j2Matrix.1
      exact key ψ'.isHermitian_adjMatrix hadj_j2
    have hle := posInertiaIndex_pullback_embedding_le f φ
    change posInertiaIndex ψ ≤ posInertiaIndex φ at hle
    rw [← posInertiaIndex_switch ψ ζ] at hle; omega
  · rintro rfl; exact (posInertiaIndex_congr_decidable _ _ φ).trans (posInertiaIndex_bot φ)

/-- `negInertiaIndex φ = 0` if and only if `G` has no edges (`G = ⊥`). -/
theorem negInertiaIndex_eq_zero_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (φ : G.UnitGain) :
    negInertiaIndex φ = 0 ↔ G = ⊥ := by
  have h := posInertiaIndex_eq_zero_iff (-φ); rwa [posInertiaIndex_neg] at h

/-- A complex unit gain graph has zero positive (or negative) inertia iff it has no edges. -/
theorem lemma_2_9_c {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (φ : G.UnitGain) :
    (posInertiaIndex φ = 0 ↔ G = ⊥) ∧ (negInertiaIndex φ = 0 ↔ G = ⊥) :=
  ⟨posInertiaIndex_eq_zero_iff φ, negInertiaIndex_eq_zero_iff φ⟩

end SubgraphAndComponents

/-! ### 3. Acyclic Complex Unit Gain Graphs (`le:2.10`) -/

section AcyclicGraphs

/-- For any finite acyclic complex unit gain graph `G^φ`, `p(G^φ) = n(G^φ) = m(G)`. -/
theorem lemma_2_10 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsAcyclic) (φ : G.UnitGain) :
    posInertiaIndex φ = G.maxMatchingSize ∧ negInertiaIndex φ = G.maxMatchingSize := by
  have hbal : φ.IsBalanced := fun _ c hc ↦ absurd hc (hG c)
  obtain ⟨ζ, hζ⟩ := (UnitGain.isBalanced_iff_isSwitchingEquiv_one φ).mp hbal
  have hp_one : posInertiaIndex φ = posInertiaIndex (1 : G.UnitGain) := by
    rw [← hζ, posInertiaIndex_switch]
  have hn_one : negInertiaIndex φ = negInertiaIndex (1 : G.UnitGain) := by
    rw [← hζ, negInertiaIndex_switch]
  obtain ⟨col⟩ := hG.isBipartite
  let η : V → Circle := fun v ↦ if col v = 0 then 1 else -1
  have h2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
  have hneg_sw : (1 : G.UnitGain).switch η = -1 := by
    refine UnitGain.ext_apply_iff.mpr fun u v hadj ↦ ?_
    have hne : col u ≠ col v := col.valid hadj
    rcases h2 (col u) with hu | hu <;> rcases h2 (col v) with hv | hv
    · exact absurd (hu.trans hv.symm) hne
    · apply Circle.ext; simp [η, hu, hv]
    · apply Circle.ext; simp [η, hu, hv]
    · exact absurd (hu.trans hv.symm) hne
  have hp_eq_n : posInertiaIndex (1 : G.UnitGain) = negInertiaIndex (1 : G.UnitGain) := by
    calc posInertiaIndex (1 : G.UnitGain)
        = posInertiaIndex ((1 : G.UnitGain).switch η) := (posInertiaIndex_switch _ η).symm
      _ = posInertiaIndex (-1 : G.UnitGain) := by rw [hneg_sw]
      _ = negInertiaIndex (1 : G.UnitGain) := posInertiaIndex_neg 1
  have hrk : posInertiaIndex (1 : G.UnitGain) + negInertiaIndex (1 : G.UnitGain) =
      2 * G.maxMatchingSize := by
    rw [posInertiaIndex_def, negInertiaIndex_def,
      (1 : G.UnitGain).isHermitian_adjMatrix.posInertia_add_negInertia_eq_rank,
      UnitGain.adjMatrix_one, hG.rank_adjMatrix_eq_two_mul_maxMatchingSize]
  omega

end AcyclicGraphs

/-! ### 4. Pendant Pruning Inertia Identity (`le:2.11`) -/

section PendantPruningInertia

private lemma posInertiaIndex_induce_compl_singleton_eq_compl_pair {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (φ : G.UnitGain) {u v : V}
    (hu : G.IsPendant u) (huv : G.Adj u v) :
    posInertiaIndex (unitGainInduce φ ({v}ᶜ : Set V)) =
      posInertiaIndex (unitGainInduce φ ({u, v}ᶜ : Set V)) := by
  classical
  have huniq : ∀ {z : V}, G.Adj u z → z = v := fun hz ↦ hu.existsUnique_adj.unique hz huv
  let eqv : Unit ⊕ ({u, v}ᶜ : Set V) ≃ ({v}ᶜ : Set V) :=
    { toFun := fun
        | .inl () => ⟨u, huv.ne⟩
        | .inr w => ⟨w.1, fun hw ↦ w.2 (Or.inr hw)⟩
      invFun := fun x ↦
        if hx : x.1 = u then .inl () else .inr ⟨x.1, fun h ↦ Or.elim h hx x.2⟩
      left_inv := fun
        | .inl () => by simp
        | .inr w => by have hne : w.1 ≠ u := fun h ↦ w.2 (Or.inl h); simp [hne]
      right_inv := fun x ↦ by
        by_cases hx : x.1 = u <;> [exact Subtype.ext (by simp [hx]); simp [hx]] }
  let iso : (⊥ : SimpleGraph Unit) ⊕g G.induce ({u, v}ᶜ : Set V) ≃g G.induce ({v}ᶜ : Set V) :=
    { toEquiv := eqv
      map_rel_iff' := by
        rintro (a | a) (b | b)
        · simp [eqv]
        · simp only [sum_adj, induce_adj, Equiv.coe_fn_mk, eqv, iff_false]
          intro hadj; exact b.2 (Or.inr (huniq hadj))
        · simp only [sum_adj, induce_adj, Equiv.coe_fn_mk, eqv, iff_false]
          intro hadj; exact a.2 (Or.inr (huniq hadj.symm))
        · rfl }
  have hpb :
      (unitGainInduce φ ({v}ᶜ : Set V)).pullback iso.toHom =
        unitGainSum (1 : (⊥ : SimpleGraph Unit).UnitGain)
          (unitGainInduce φ ({u, v}ᶜ : Set V)) := by
    refine UnitGain.ext_apply_iff.mpr fun a b hadj ↦ ?_
    rcases a with a | a <;> rcases b with b | b
    · cases hadj
    · cases hadj
    · cases hadj
    · have h' : (G.induce ({u, v}ᶜ : Set V)).Adj a b := hadj
      rw [UnitGain.pullback_apply, unitGainInduce_apply, unitGainSum_apply_inr]
      exact (unitGainInduce_apply φ ({u, v}ᶜ : Set V) h').symm
  have h1 := (posInertiaIndex_pullback_iso iso (unitGainInduce φ ({v}ᶜ : Set V))).symm
  rw [hpb, posInertiaIndex_unitGainSum, posInertiaIndex_bot, zero_add] at h1
  exact h1

private lemma posInertiaIndex_eq_induce_compl_pair_add_one {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (φ : G.UnitGain) {u v : V}
    (hu : G.IsPendant u) (huv : G.Adj u v) :
    posInertiaIndex φ = posInertiaIndex (unitGainInduce φ ({u, v}ᶜ : Set V)) + 1 := by
  have huniq : ∀ {z : V}, G.Adj u z → z = v := fun hz ↦ hu.existsUnique_adj.unique hz huv
  let ζ : V → Circle := fun x ↦ if x = u then φ.toFun u v huv else 1
  let ψ := φ.switch ζ
  have hψ_uv : ψ.adjMatrix u v = 1 := by
    rw [UnitGain.adjMatrix_apply_of_adj ψ huv, UnitGain.switch_apply]; simp [ζ, huv.ne.symm]
  have hψ_vu : ψ.adjMatrix v u = 1 := by
    rw [← (ψ.isHermitian_adjMatrix.apply v u), hψ_uv, star_one]
  have hψ_uw : ∀ w : ({u, v}ᶜ : Set V), ψ.adjMatrix u w.1 = 0 := fun w ↦
    UnitGain.adjMatrix_apply_of_not_adj ψ fun hadj ↦ w.2 (Or.inr (huniq hadj))
  have hψ_wu : ∀ w : ({u, v}ᶜ : Set V), ψ.adjMatrix w.1 u = 0 := fun w ↦
    UnitGain.adjMatrix_apply_of_not_adj ψ fun hadj ↦ w.2 (Or.inr (huniq hadj.symm))
  let B : Matrix ({u, v}ᶜ : Set V) ({u, v}ᶜ : Set V) ℂ :=
    (unitGainInduce φ ({u, v}ᶜ : Set V)).adjMatrix
  have hψ_B : ∀ w₁ w₂ : ({u, v}ᶜ : Set V), ψ.adjMatrix w₁.1 w₂.1 = B w₁ w₂ := by
    intro w₁ w₂
    have hw₁ : w₁.1 ≠ u := fun h ↦ w₁.2 (Or.inl h)
    have hw₂ : w₂.1 ≠ u := fun h ↦ w₂.2 (Or.inl h)
    by_cases hadj : G.Adj w₁.1 w₂.1
    · have hadj' : (G.induce ({u, v}ᶜ : Set V)).Adj w₁ w₂ := hadj
      have hζ1 : ζ w₁.1 = 1 := by simp [ζ, hw₁]
      have hζ2 : ζ w₂.1 = 1 := by simp [ζ, hw₂]
      rw [UnitGain.adjMatrix_apply_of_adj ψ hadj, UnitGain.switch_apply φ ζ hadj,
        hζ1, hζ2, inv_one, one_mul, mul_one]
      dsimp only [B]
      rw [UnitGain.adjMatrix_apply_of_adj _ hadj', unitGainInduce_apply]
    · have hadj' : ¬ (G.induce ({u, v}ᶜ : Set V)).Adj w₁ w₂ := hadj
      dsimp only [B]
      rw [UnitGain.adjMatrix_apply_of_not_adj ψ hadj,
        UnitGain.adjMatrix_apply_of_not_adj _ hadj']
  let e : Fin 2 ⊕ ({u, v}ᶜ : Set V) ≃ V :=
    { toFun := fun
        | .inl 0 => u
        | .inl 1 => v
        | .inr w => w.1
      invFun := fun x ↦
        if hx : x = u then .inl 0
        else if hy : x = v then .inl 1
        else .inr ⟨x, fun h ↦ Or.elim h hx hy⟩
      left_inv := fun
        | .inl 0 => by simp
        | .inl 1 => by simp [huv.ne.symm]
        | .inr w => by
          have hw1 : w.1 ≠ u := fun h ↦ w.2 (Or.inl h)
          have hw2 : w.1 ≠ v := fun h ↦ w.2 (Or.inr h)
          simp [hw1, hw2]
      right_inv := fun x ↦ by
        by_cases hx : x = u
        · simp [hx]
        · by_cases hy : x = v
          · subst hy; simp [hx]
          · simp [hx, hy] }
  let M : Matrix (Fin 2 ⊕ ({u, v}ᶜ : Set V)) (Fin 2 ⊕ ({u, v}ᶜ : Set V)) ℂ :=
    ψ.adjMatrix.submatrix e e
  let b : Matrix ({u, v}ᶜ : Set V) (Fin 2) ℂ :=
    Matrix.of fun w i ↦ if i = 1 then ψ.adjMatrix w.1 v else 0
  have hM_eq : M = Matrix.fromBlocks j2Matrix bᴴ b B := by
    ext a c; rcases a with i | w₁ <;> rcases c with j | w₂
    · fin_cases i <;> fin_cases j
      · change ψ.adjMatrix u u = 0
        exact UnitGain.adjMatrix_apply_of_not_adj ψ (G.loopless.irrefl u)
      · change ψ.adjMatrix u v = 1; exact hψ_uv
      · change ψ.adjMatrix v u = 1; exact hψ_vu
      · change ψ.adjMatrix v v = 0
        exact UnitGain.adjMatrix_apply_of_not_adj ψ (G.loopless.irrefl v)
    · fin_cases i
      · change ψ.adjMatrix u w₂.1 = star (0 : ℂ); rw [star_zero]; exact hψ_uw w₂
      · change ψ.adjMatrix v w₂.1 = star (ψ.adjMatrix w₂.1 v)
        exact (ψ.isHermitian_adjMatrix.apply v w₂.1).symm
    · fin_cases j
      · change ψ.adjMatrix w₁.1 u = 0; exact hψ_wu w₁
      · change ψ.adjMatrix w₁.1 v = ψ.adjMatrix w₁.1 v; rfl
    · exact hψ_B w₁ w₂
  let R : Matrix ({u, v}ᶜ : Set V) (Fin 2) ℂ :=
    Matrix.of fun w i ↦ if i = 0 then -(ψ.adjMatrix w.1 v) else 0
  let P : Matrix (Fin 2 ⊕ ({u, v}ᶜ : Set V)) (Fin 2 ⊕ ({u, v}ᶜ : Set V)) ℂ :=
    Matrix.fromBlocks 1 0 R 1
  let Q : Matrix (Fin 2 ⊕ ({u, v}ᶜ : Set V)) (Fin 2 ⊕ ({u, v}ᶜ : Set V)) ℂ :=
    Matrix.fromBlocks 1 0 (-R) 1
  have hPQ : P * Q = 1 := by
    dsimp only [P, Q]; rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
  have hQP : Q * P = 1 := by
    dsimp only [P, Q]; rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
  have hdet1 := congrArg Matrix.det hPQ
  have hdet2 := congrArg Matrix.det hQP
  rw [Matrix.det_mul, Matrix.det_one] at hdet1 hdet2
  have hP : IsUnit P.det := ⟨⟨P.det, Q.det, hdet1, hdet2⟩, rfl⟩
  have hRj : R * j2Matrix = -b := by
    ext w i; fin_cases i <;> simp [R, j2Matrix, b, Matrix.mul_apply, Fin.sum_univ_two]
  have hRb : R * bᴴ = 0 := by ext w₁ w₂; simp [R, b, Matrix.mul_apply]
  have hjR : j2Matrix * Rᴴ = -bᴴ := by
    have h := congrArg Matrix.conjTranspose hRj
    rwa [Matrix.conjTranspose_mul, isHermitian_j2Matrix.eq, Matrix.conjTranspose_neg] at h
  have hconj : P * M * Pᴴ = Matrix.fromBlocks j2Matrix 0 0 B := by
    rw [hM_eq]; dsimp only [P]
    simp only [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_one,
      Matrix.conjTranspose_zero, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, hRj, hRb, hjR, neg_add_cancel]
  have hsub_eq := ψ.isHermitian_adjMatrix.posInertia_submatrix_equiv_self e.symm
  have hcongr := (ψ.isHermitian_adjMatrix.submatrix e).posInertia_congr hP
  have hfb : ∀ {C : Matrix (Fin 2 ⊕ ({u, v}ᶜ : Set V)) (Fin 2 ⊕ ({u, v}ᶜ : Set V)) ℂ}
      (hC : C.IsHermitian), C = Matrix.fromBlocks j2Matrix 0 0 B →
        hC.posInertia = isHermitian_j2Matrix.posInertia +
          (unitGainInduce φ ({u, v}ᶜ : Set V)).isHermitian_adjMatrix.posInertia := by
    rintro C hC rfl; exact isHermitian_j2Matrix.posInertia_fromBlocks_zero _
  rw [← posInertiaIndex_switch φ ζ, posInertiaIndex_def, ← hsub_eq, ← hcongr,
    hfb _ hconj, posInertia_and_negInertia_j2Matrix.1, ← posInertiaIndex_def]
  omega

/-- Deleting the unique neighbor `v` of a pendant vertex `u`, or deleting both `u` and `v`,
decreases both `posInertiaIndex` and `negInertiaIndex` by exactly `1`. -/
theorem lemma_2_11 {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (φ : G.UnitGain) {u v : V} (hu : G.IsPendant u) (huv : G.Adj u v) :
    (posInertiaIndex φ = posInertiaIndex (unitGainInduce φ ({v}ᶜ : Set V)) + 1 ∧
        posInertiaIndex φ = posInertiaIndex (unitGainInduce φ ({u, v}ᶜ : Set V)) + 1) ∧
      (negInertiaIndex φ = negInertiaIndex (unitGainInduce φ ({v}ᶜ : Set V)) + 1 ∧
        negInertiaIndex φ = negInertiaIndex (unitGainInduce φ ({u, v}ᶜ : Set V)) + 1) := by
  have hp1 := posInertiaIndex_induce_compl_singleton_eq_compl_pair φ hu huv
  have hp2 := posInertiaIndex_eq_induce_compl_pair_add_one φ hu huv
  have hn1 := posInertiaIndex_induce_compl_singleton_eq_compl_pair (-φ) hu huv
  have hn2 := posInertiaIndex_eq_induce_compl_pair_add_one (-φ) hu huv
  simp only [unitGainInduce_neg, posInertiaIndex_neg] at hn1 hn2
  exact ⟨⟨hp1 ▸ hp2, hp2⟩, ⟨hn1 ▸ hn2, hn2⟩⟩

end PendantPruningInertia

/-! ### 5. Vertex-Deletion Inertia Interlacing (`le:2.12`) -/

section VertexDeletionInterlacing

/-- Deleting one vertex decreases `posInertiaIndex` by at most `1`. -/
theorem posInertiaIndex_le_induce_compl_add_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (φ : G.UnitGain) (u : V) [Fintype ({u}ᶜ : Set V)] :
    posInertiaIndex φ ≤ posInertiaIndex (unitGainInduce φ ({u}ᶜ : Set V)) + 1 := by
  classical
  rw [posInertiaIndex_def, posInertiaIndex_def]
  have hcard : Fintype.card V - Fintype.card ({u}ᶜ : Set V) = 1 := by
    have hcongr : Fintype.card (Unit ⊕ ({u}ᶜ : Set V)) = Fintype.card V :=
      Fintype.card_congr
        { toFun := fun | .inl () => u | .inr w => w.1
          invFun := fun x ↦ if hx : x = u then .inl () else .inr ⟨x, hx⟩
          left_inv := fun | .inl () => by simp | .inr w => by simp [show w.1 ≠ u from w.2]
          right_inv := fun x ↦ by by_cases hx : x = u <;> simp [hx] }
    rw [Fintype.card_sum, Fintype.card_unit] at hcongr; omega
  have heq : (unitGainInduce φ ({u}ᶜ : Set V)).adjMatrix =
      φ.adjMatrix.submatrix Subtype.val Subtype.val := adjMatrix_unitGainInduce φ ({u}ᶜ : Set V)
  have hle := φ.isHermitian_adjMatrix.posInertia_le_submatrix_add_card_sub
    (Function.Embedding.subtype (· ∈ ({u}ᶜ : Set V)))
  rw [hcard] at hle
  have key : ∀ {A : Matrix ({u}ᶜ : Set V) ({u}ᶜ : Set V) ℂ} (hA : A.IsHermitian),
      A = φ.adjMatrix.submatrix Subtype.val Subtype.val →
        hA.posInertia = (φ.isHermitian_adjMatrix.submatrix
          (Function.Embedding.subtype (· ∈ ({u}ᶜ : Set V)))).posInertia := by
    rintro A hA rfl; rfl
  rw [key (unitGainInduce φ ({u}ᶜ : Set V)).isHermitian_adjMatrix heq]
  exact hle

/-- Deleting one vertex decreases `negInertiaIndex` by at most `1`. -/
theorem negInertiaIndex_le_induce_compl_add_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (φ : G.UnitGain) (u : V) [Fintype ({u}ᶜ : Set V)] :
    negInertiaIndex φ ≤ negInertiaIndex (unitGainInduce φ ({u}ᶜ : Set V)) + 1 := by
  have h := posInertiaIndex_le_induce_compl_add_one (-φ) u
  simpa [posInertiaIndex_neg, unitGainInduce_neg] using h

/-- Vertex-deletion interlacing inequalities for positive and negative inertia indices. -/
theorem lemma_2_12 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (φ : G.UnitGain) (u : V) [Fintype ({u}ᶜ : Set V)] :
    ((posInertiaIndex φ : ℤ) - 1 ≤ (posInertiaIndex (unitGainInduce φ ({u}ᶜ : Set V)) : ℤ) ∧
        posInertiaIndex (unitGainInduce φ ({u}ᶜ : Set V)) ≤ posInertiaIndex φ) ∧
      ((negInertiaIndex φ : ℤ) - 1 ≤ (negInertiaIndex (unitGainInduce φ ({u}ᶜ : Set V)) : ℤ) ∧
        negInertiaIndex (unitGainInduce φ ({u}ᶜ : Set V)) ≤ negInertiaIndex φ) := by
  have hp1 := posInertiaIndex_le_induce_compl_add_one φ u
  have hp2 := posInertiaIndex_induce_le φ ({u}ᶜ : Set V)
  have hn1 := negInertiaIndex_le_induce_compl_add_one φ u
  have hn2 := negInertiaIndex_induce_le φ ({u}ᶜ : Set V)
  exact ⟨⟨by omega, hp2⟩, ⟨by omega, hn2⟩⟩

end VertexDeletionInterlacing

end Papers.arxiv_2108_01443
