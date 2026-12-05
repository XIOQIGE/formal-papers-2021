module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei Yu. Uteshev and Elizaveta A. Semenova,
   "Length of a Full Steiner Tree as a Function of Terminal Coordinates", arXiv:2102.03303 (v1),
   https://arxiv.org/abs/2102.03303 (2021). Original paper copyright (c) 2021 Alexei Yu. Uteshev
   and Elizaveta A. Semenova, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2102_03303.FullSteinerTree

/-!
# Length of a Full Steiner Tree as a Function of Terminal Coordinates

This module proves the complex $6$th-root formula for the Euclidean length of a planar full
Steiner tree, its corollaries, the real inner-product coordinate formula, a four-terminal
counterexample for the real-part set omission, and the balanced $6$th-root knapsack lower bound
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Three-terminal base case (`n = 3`)**: uniqueness of the Steiner vertex, explicit length sum,
   orientation dichotomy via `torricelliAuxPoint`, and the $6$th-root norm formula.
2. **Main Steiner length theorem and Maxwell force balance**: inductive proof of
   `steinerTreeLength_eq_norm_sum` (`3 ≤ n`) via `exists_melzak_reduction` and
   `terminalRoot_change_base`, plus `steinerComplexSum_eq_length_mul_terminalDir`.
3. **Zero-sum roots, affine invariance, and rotation**: `sum_terminalRoot_eq_zero`,
   `steinerComplexSum_affine_invariant`, and `exists_rotation_steinerComplexSum_real`.
4. **Real inner-product formula and real-part erratum**: `steinerTreeLength_eq_sqrt_inner`,
   `steinerTreeLength_eq_sqrt_real_coords`, component bounds, and `symmetricFourSteinerGraph`.
5. **Balanced $6$th-root knapsack relaxation**: `IsBalancedSixthRootTuple`,
   `isBalancedSixthRootTuple_terminalRoot`, and
   `sInf_balancedSixthRootTuple_le_steinerTreeLength`.

## Source correspondence & errata

* Section 3 (`\label{Th St Length}`, `\label{Fdistance}`, `\label{Cor1}`, `\label{Cor2}`):
  `steinerTreeLength_eq_norm_sum`, `sum_terminalRoot_eq_zero`,
  `steinerComplexSum_affine_invariant`, `exists_rotation_steinerComplexSum_real`,
  `steinerTreeLength_eq_sqrt_inner`, `steinerTreeLength_eq_sqrt_real_coords`.
* Section 6, item 2: `IsBalancedSixthRootTuple` and
  `sInf_balancedSixthRootTuple_le_steinerTreeLength`.
* Erratum (`arXiv:2102.03303v1`, line 334): `{U_{jx}} ⊂ {1, ±1/2}` omits `-1 = Re(υ₃)`, witnessed
  on `symmetricFourSteinerGraph` by `terminalRoot_symmetricFourSteiner_re_notMem`.
-/

public section

open scoped EuclideanGeometry RealInnerProductSpace
open EuclideanGeometry SimpleGraph

namespace Papers.arxiv_2102_03303

/-! ### Section 1: Strict Positivity and the Three-Terminal Base Case (`n = 3`) -/

/-- Every full Steiner tree has strictly positive total Euclidean length. -/
theorem steinerTreeLength_pos {n : ℕ} {ι : Type*} [Fintype ι]
    {T : SimpleGraph (Fin n ⊕ ι)} {pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsFullSteinerTree T pos) : 0 < steinerTreeLength T pos := by
  classical
  let j₀ : Fin n := ⟨0, by linarith [hT.two_le_terminals]⟩
  have hadj : T.Adj (Sum.inl j₀) (terminalNeighbor T j₀) := adj_terminalNeighbor hT j₀
  rw [steinerTreeLength_def]
  exact Finset.sum_pos'
    (fun e _ ↦ Sym2.ind (fun u v ↦ (dist_nonneg : 0 ≤ dist (pos u) (pos v))) e)
    ⟨s(Sum.inl j₀, terminalNeighbor T j₀), T.mem_edgeFinset.mpr hadj,
      dist_pos.mpr (hT.pos_ne hadj)⟩

/-- In a three-terminal full Steiner tree, there is a unique Steiner vertex and it is adjacent to
all three terminals. -/
theorem exists_unique_steiner_of_three {ι : Type*} [Finite ι]
    {T : SimpleGraph (Fin 3 ⊕ ι)} {pos : (Fin 3 ⊕ ι) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsFullSteinerTree T pos) : ∃! s : ι, ∀ j : Fin 3, T.Adj (Sum.inr s) (Sum.inl j) := by
  let _ := Fintype.ofFinite ι
  have hcard : Fintype.card ι = 1 := by simpa using hT.card_steiner_eq
  obtain ⟨s⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
  have huniq : ∀ s' : ι, s' = s := fun s' ↦ Fintype.card_le_one_iff.mp (by omega) s' s
  refine ⟨s, fun j ↦ ?_, fun s' _ ↦ huniq s'⟩
  obtain ⟨s_j, hs_j⟩ := terminalNeighbor_mem_inr hT (by decide) j
  have hadj := adj_terminalNeighbor hT j; rw [hs_j, huniq s_j] at hadj; exact hadj.symm

/-- For a three-terminal full Steiner tree, the Euclidean tree length equals the sum of distances
from the unique Steiner vertex `s` to the three terminals. -/
theorem steinerTreeLength_three_eq {ι : Type*} [Fintype ι]
    {T : SimpleGraph (Fin 3 ⊕ ι)} {pos : (Fin 3 ⊕ ι) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsFullSteinerTree T pos) (s : ι) :
    steinerTreeLength T pos = dist (pos (Sum.inr s)) (pos (Sum.inl 0)) +
      dist (pos (Sum.inr s)) (pos (Sum.inl 1)) + dist (pos (Sum.inr s)) (pos (Sum.inl 2)) := by
  classical
  have hcard : Fintype.card ι = 1 := by simpa using hT.card_steiner_eq
  have huniq : ∀ s' : ι, s' = s := fun s' ↦ Fintype.card_le_one_iff.mp (by omega) s' s
  have hterm : ∀ j : Fin 3, terminalNeighbor T j = Sum.inr s := fun j ↦ by
    obtain ⟨s', hs'⟩ := terminalNeighbor_mem_inr hT (by decide) j
    exact hs'.trans (congrArg Sum.inr (huniq s'))
  have hN_inl : ∀ j : Fin 3, T.neighborFinset (Sum.inl j) = {Sum.inr s} := fun j ↦ by
    ext v; rw [T.mem_neighborFinset, ← T.mem_neighborSet, neighborSet_terminal_eq_singleton hT j,
      hterm j, Set.mem_singleton_iff, Finset.mem_singleton]
  have hN_inr : T.neighborFinset (Sum.inr s) = Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext v; simp only [T.mem_neighborFinset, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    cases v with
    | inl j => exact ⟨fun _ ↦ ⟨j, rfl⟩, fun _ ↦ (hterm j ▸ adj_terminalNeighbor hT j).symm⟩
    | inr s' =>
      rw [huniq s']; exact ⟨fun h ↦ (T.loopless.irrefl _ h).elim, fun ⟨_, hj⟩ ↦ by cases hj⟩
  have huniv_ι : (Finset.univ : Finset ι) = {s} := by ext s'; simp [huniq s']
  have h2 := two_mul_steinerTreeLength_eq_sum_neighborFinset T pos
  rw [Fintype.sum_sum_type] at h2
  have hsum_l : ∑ j : Fin 3, ∑ v ∈ T.neighborFinset (Sum.inl j), dist (pos (Sum.inl j)) (pos v) =
      ∑ j : Fin 3, dist (pos (Sum.inr s)) (pos (Sum.inl j)) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hN_inl j, Finset.sum_singleton, _root_.dist_comm]
  have hsum_r : ∑ s' : ι, ∑ v ∈ T.neighborFinset (Sum.inr s'), dist (pos (Sum.inr s')) (pos v) =
      ∑ j : Fin 3, dist (pos (Sum.inr s)) (pos (Sum.inl j)) := by
    rw [huniv_ι, Finset.sum_singleton, hN_inr, Finset.sum_map]; rfl
  rw [hsum_l, hsum_r, Fin.sum_univ_three] at h2; linarith

private lemma conj_thirdRoot_one : starRingEnd ℂ (thirdRoot 1) = thirdRoot 2 := by
  rw [thirdRoot_eq_sixthRoot, ← sixthRoot_neg, thirdRoot_eq_sixthRoot]; rfl

private lemma conj_thirdRoot_two : starRingEnd ℂ (thirdRoot 2) = thirdRoot 1 := by
  rw [thirdRoot_eq_sixthRoot, ← sixthRoot_neg, thirdRoot_eq_sixthRoot]; rfl

private lemma thirdRoot_one_sq : thirdRoot 1 * thirdRoot 1 = thirdRoot 2 := by
  rw [thirdRoot_eq_sixthRoot 1, ← sixthRoot_add_mod, thirdRoot_eq_sixthRoot 2]; rfl

private lemma thirdRoot_two_sq : thirdRoot 2 * thirdRoot 2 = thirdRoot 1 := by
  rw [thirdRoot_eq_sixthRoot 2, ← sixthRoot_add_mod, thirdRoot_eq_sixthRoot 1]; rfl

private lemma scale_terminalRoot_sums {n : ℕ} {ι : Type*}
    {T : SimpleGraph (Fin n ⊕ ι)} {pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsFullSteinerTree T pos) (j₀ k₀ : Fin n) :
    ∑ j : Fin n, terminalRoot T pos j₀ j =
      terminalRoot T pos j₀ k₀ * ∑ j : Fin n, terminalRoot T pos k₀ j ∧
    ∑ j : Fin n, planarToComplex (pos (Sum.inl j)) * terminalRoot T pos j₀ j =
      terminalRoot T pos j₀ k₀ *
        ∑ j : Fin n, planarToComplex (pos (Sum.inl j)) * terminalRoot T pos k₀ j := by
  refine ⟨by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦
    terminalRoot_change_base hT j₀ k₀ j, ?_⟩
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [terminalRoot_change_base hT j₀ k₀ j]; ring

/-- **Three-terminal orientation dichotomy**: in any full Steiner tree on `3` terminals, the
terminal directions around the unique Steiner vertex follow either the counterclockwise or the
clockwise cyclic cube-root ordering, matching the two Torricelli auxiliary-point placements. -/
theorem steinerTreeLength_three_orientation {ι : Type*} [Fintype ι]
    {T : SimpleGraph (Fin 3 ⊕ ι)} {pos : (Fin 3 ⊕ ι) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsFullSteinerTree T pos) :
    (planarToComplex (terminalDir T pos 1) =
        thirdRoot 1 * planarToComplex (terminalDir T pos 0) ∧
      planarToComplex (terminalDir T pos 2) =
        thirdRoot 2 * planarToComplex (terminalDir T pos 0) ∧
      terminalRoot T pos 0 0 = 1 ∧ terminalRoot T pos 0 1 = thirdRoot 2 ∧
      terminalRoot T pos 0 2 = thirdRoot 1 ∧ steinerTreeLength T pos =
        dist (torricelliAuxPoint (pos (Sum.inl 0)) (pos (Sum.inl 1))) (pos (Sum.inl 2))) ∨
    (planarToComplex (terminalDir T pos 1) =
        thirdRoot 2 * planarToComplex (terminalDir T pos 0) ∧
      planarToComplex (terminalDir T pos 2) =
        thirdRoot 1 * planarToComplex (terminalDir T pos 0) ∧
      terminalRoot T pos 0 0 = 1 ∧ terminalRoot T pos 0 1 = thirdRoot 1 ∧
      terminalRoot T pos 0 2 = thirdRoot 2 ∧ steinerTreeLength T pos =
        dist (torricelliAuxPoint (pos (Sum.inl 1)) (pos (Sum.inl 0))) (pos (Sum.inl 2))) := by
  obtain ⟨s, hs_adj, _⟩ := exists_unique_steiner_of_three hT
  have hdir : ∀ j : Fin 3, terminalDir T pos j = edgeUnitDir pos (Sum.inr s) (Sum.inl j) :=
    fun j ↦ by rw [terminalDir_apply, terminalNeighbor_eq_of_adj hT (hs_adj j).symm]
  have hsum_u : terminalDir T pos 0 + terminalDir T pos 1 + terminalDir T pos 2 = 0 := by
    rw [hdir 0, hdir 1, hdir 2]
    exact steiner_neighbor_edgeUnitDir_sum_eq_zero hT s (hs_adj 0) (hs_adj 1) (hs_adj 2)
      (by simp) (by simp) (by simp)
  set ζ₀ := planarToComplex (terminalDir T pos 0)
  set ζ₁ := planarToComplex (terminalDir T pos 1)
  set ζ₂ := planarToComplex (terminalDir T pos 2)
  have hsum_ζ : ζ₀ + ζ₁ + ζ₂ = 0 := by
    dsimp [ζ₀, ζ₁, ζ₂]; rw [← map_add, ← map_add, hsum_u, map_zero]
  have hζ₀_norm : ‖ζ₀‖ = 1 := by dsimp [ζ₀]; rw [norm_planarToComplex, norm_terminalDir hT 0]
  have hζ₀_mul : ζ₀ * starRingEnd ℂ ζ₀ = 1 := by
    rw [Complex.mul_conj', hζ₀_norm, Complex.ofReal_one, one_pow]
  have hζ₀_sq : ζ₀.re ^ 2 + ζ₀.im ^ 2 = 1 := by
    have h := hζ₀_norm
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply] at h
    linear_combination h
  have hroot_of : ∀ (j : Fin 3) {ω : ℂ},
      planarToComplex (terminalDir T pos j) = ω * ζ₀ →
      terminalRoot T pos 0 j = starRingEnd ℂ ω := fun j ω hω ↦ by
    rw [terminalRoot_eq_mul_conj hT 0 j, hω, map_mul]
    linear_combination (starRingEnd ℂ ω) * hζ₀_mul
  have hsum_e : 1 + thirdRoot 1 + thirdRoot 2 = 0 := by simpa using sum_thirdRoot_eq_zero
  have hd_cherry := (melzakAuxPoint_cherry_spec
    (hT.pos_ne (hs_adj 0).symm) (hT.pos_ne (hs_adj 1).symm) (hT.pos_ne (hs_adj 2).symm)
    (hT.steiner_angle s (hs_adj 0) (hs_adj 1) (by simp))
    (hT.steiner_angle s (hs_adj 1) (hs_adj 2) (by simp))
    (hT.steiner_angle s (hs_adj 2) (hs_adj 0) (by simp))).2.2.1
  have hlen_melzak : steinerTreeLength T pos =
      dist (melzakAuxPoint (pos (Sum.inl 0)) (pos (Sum.inl 1)) (pos (Sum.inr s)))
        (pos (Sum.inl 2)) := by
    rw [steinerTreeLength_three_eq hT s, _root_.dist_comm (melzakAuxPoint _ _ _), hd_cherry,
      _root_.dist_comm (pos (Sum.inl 2)) (pos (Sum.inr s))]; ring
  set r₀ := dist (pos (Sum.inr s)) (pos (Sum.inl 0))
  set r₁ := dist (pos (Sum.inr s)) (pos (Sum.inl 1))
  have hr₀ : 0 < r₀ := dist_pos.mpr (hT.pos_ne (hs_adj 0))
  have hr₁ : 0 < r₁ := dist_pos.mpr (hT.pos_ne (hs_adj 1))
  have hz₀_sub : planarToComplex (pos (Sum.inl 0)) - planarToComplex (pos (Sum.inr s)) =
      (r₀ : ℂ) * ζ₀ := by
    rw [← map_sub, pos_sub_eq_dist_smul_edgeUnitDir (hT.pos_ne (hs_adj 0)), ← hdir 0,
      map_smul, Complex.real_smul]
  have hz₁_sub : planarToComplex (pos (Sum.inl 1)) - planarToComplex (pos (Sum.inr s)) =
      (r₁ : ℂ) * ζ₁ := by
    rw [← map_sub, pos_sub_eq_dist_smul_edgeUnitDir (hT.pos_ne (hs_adj 1)), ← hdir 1,
      map_smul, Complex.real_smul]
  set area : ℝ := (starRingEnd ℂ
      (planarToComplex (pos (Sum.inl 1)) - planarToComplex (pos (Sum.inl 0))) *
    (planarToComplex (pos (Sum.inr s)) - planarToComplex (pos (Sum.inl 0)))).im
  have him_area : area = r₀ * r₁ * (starRingEnd ℂ ζ₀ * ζ₁).im := by
    have hcyc : area =
        (starRingEnd ℂ (planarToComplex (pos (Sum.inl 0)) - planarToComplex (pos (Sum.inr s))) *
          (planarToComplex (pos (Sum.inl 1)) - planarToComplex (pos (Sum.inr s)))).im := by
      dsimp [area]; simp [Complex.mul_im, Complex.sub_re, Complex.sub_im]; ring
    rw [hcyc, hz₀_sub, hz₁_sub]; simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hchoice : ζ₁ = thirdRoot 1 * ζ₀ ∨ ζ₁ = thirdRoot 2 * ζ₀ := by
    dsimp [ζ₀, ζ₁]; rw [hdir 0, hdir 1]
    exact steiner_edgeUnitDir_planarToComplex_eq_thirdRoot_mul hT s
      (hs_adj 0) (hs_adj 1) (by simp)
  rcases hchoice with h1 | h2
  · left
    have hζ₂ : ζ₂ = thirdRoot 2 * ζ₀ := by linear_combination hsum_ζ - h1 - ζ₀ * hsum_e
    have him_pos : 0 < area := by
      rw [him_area, show (starRingEnd ℂ ζ₀ * ζ₁).im =
          (Real.sqrt 3 / 2) * (ζ₀.re ^ 2 + ζ₀.im ^ 2) by
        rw [h1, thirdRoot_one]; simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring,
        hζ₀_sq, mul_one]; positivity
    rw [hlen_melzak, melzakAuxPoint_def, ite_eq_left_iff.mpr fun h ↦ (h him_pos).elim]
    exact ⟨h1, hζ₂, terminalRoot_self T pos 0,
      (hroot_of 1 h1).trans conj_thirdRoot_one, (hroot_of 2 hζ₂).trans conj_thirdRoot_two, rfl⟩
  · right
    have hζ₂ : ζ₂ = thirdRoot 1 * ζ₀ := by linear_combination hsum_ζ - h2 - ζ₀ * hsum_e
    have him_neg : ¬ 0 < area := by
      rw [him_area, show (starRingEnd ℂ ζ₀ * ζ₁).im =
          -(Real.sqrt 3 / 2) * (ζ₀.re ^ 2 + ζ₀.im ^ 2) by
        rw [h2, thirdRoot_two]; simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring,
        hζ₀_sq, mul_one]
      exact not_lt.mpr (mul_neg_of_pos_of_neg (mul_pos hr₀ hr₁) (by linarith)).le
    rw [hlen_melzak, melzakAuxPoint_def, ite_eq_right_iff.mpr fun h ↦ (him_neg h).elim]
    exact ⟨h2, hζ₂, terminalRoot_self T pos 0,
      (hroot_of 1 h2).trans conj_thirdRoot_two, (hroot_of 2 hζ₂).trans conj_thirdRoot_one, rfl⟩

/-- **Base case (`n = 3`) of the Steiner length theorem**: for any three-terminal full Steiner
tree and any base terminal `j₀ : Fin 3`, the $6$th roots sum to `0` and the Euclidean tree length
equals `‖∑ j, z_j * U_j‖`. -/
theorem steinerTreeLength_eq_norm_sum_three {ι : Type*} [Fintype ι]
    {T : SimpleGraph (Fin 3 ⊕ ι)} {pos : (Fin 3 ⊕ ι) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsFullSteinerTree T pos) (j₀ : Fin 3) :
    ∑ j : Fin 3, terminalRoot T pos j₀ j = 0 ∧
      steinerTreeLength T pos =
        ‖∑ j : Fin 3, planarToComplex (pos (Sum.inl j)) * terminalRoot T pos j₀ j‖ := by
  set z₀ := planarToComplex (pos (Sum.inl 0))
  set z₁ := planarToComplex (pos (Sum.inl 1))
  set z₂ := planarToComplex (pos (Sum.inl 2))
  have he12 : thirdRoot 1 * thirdRoot 2 = 1 := thirdRoot_one_mul_thirdRoot_two
  have hsum_e : 1 + thirdRoot 1 + thirdRoot 2 = 0 := by simpa using sum_thirdRoot_eq_zero
  have hbase0 : ∑ j : Fin 3, terminalRoot T pos 0 j = 0 ∧
      steinerTreeLength T pos =
        ‖∑ j : Fin 3, planarToComplex (pos (Sum.inl j)) * terminalRoot T pos 0 j‖ := by
    rcases steinerTreeLength_three_orientation hT with
        ⟨_, _, hr0, hr1, hr2, hlen⟩ | ⟨_, _, hr0, hr1, hr2, hlen⟩
    · refine ⟨by rw [Fin.sum_univ_three, hr0, hr1, hr2]; linear_combination hsum_e, ?_⟩
      rw [hlen, dist_torricelliAuxPoint_eq_norm_thirdRoot, Fin.sum_univ_three, hr0, hr1, hr2]
      have hmul : thirdRoot 1 * (z₂ + thirdRoot 2 * z₀ + thirdRoot 1 * z₁) =
          z₀ * 1 + z₁ * thirdRoot 2 + z₂ * thirdRoot 1 := by
        linear_combination z₀ * he12 + z₁ * thirdRoot_one_sq
      rw [← hmul, norm_mul, norm_thirdRoot, one_mul]
    · refine ⟨by rw [Fin.sum_univ_three, hr0, hr1, hr2]; linear_combination hsum_e, ?_⟩
      rw [hlen, dist_torricelliAuxPoint_eq_norm_thirdRoot, Fin.sum_univ_three, hr0, hr1, hr2]
      have hmul : thirdRoot 2 * (z₂ + thirdRoot 2 * z₁ + thirdRoot 1 * z₀) =
          z₀ * 1 + z₁ * thirdRoot 1 + z₂ * thirdRoot 2 := by
        linear_combination z₀ * he12 + z₁ * thirdRoot_two_sq
      rw [← hmul, norm_mul, norm_thirdRoot, one_mul]
  obtain ⟨hscale_r, hscale_w⟩ := scale_terminalRoot_sums hT j₀ 0
  exact ⟨by rw [hscale_r, hbase0.1, mul_zero],
    by rw [hscale_w, norm_mul, norm_terminalRoot, one_mul, hbase0.2]⟩

/-! ### Section 2: Main Steiner Length Theorem and Complex Force-Balance Identity -/

section MelzakInduction
universe u

private theorem steinerTreeLength_and_sum_melzak_ind :
    ∀ (n : ℕ), 3 ≤ n → ∀ {ι : Type u} [Fintype ι]
      (T : SimpleGraph (Fin n ⊕ ι)) (pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)),
      IsFullSteinerTree T pos → ∀ j₀ : Fin n,
        ∑ j : Fin n, terminalRoot T pos j₀ j = 0 ∧
          steinerTreeLength T pos =
            ‖∑ j : Fin n, planarToComplex (pos (Sum.inl j)) * terminalRoot T pos j₀ j‖ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn ι _ T pos hT j₀
    by_cases hn4 : 4 ≤ n
    · obtain ⟨ι', hfin', T', pos', k₀, j₀', hT', hlen, hsum_r, hsum_w⟩ :=
        exists_melzak_reduction hT hn4
      obtain ⟨hih_r, hih_w⟩ := ih (n - 1) (by omega) (by omega) T' pos' hT' j₀'
      obtain ⟨hscale_r, hscale_w⟩ := scale_terminalRoot_sums hT j₀ k₀
      exact ⟨by rw [hscale_r, ← hsum_r, hih_r, mul_zero],
        by rw [hscale_w, norm_mul, norm_terminalRoot, one_mul, ← hsum_w, ← hih_w, hlen]⟩
    · obtain rfl : n = 3 := by omega
      exact steinerTreeLength_eq_norm_sum_three hT j₀

end MelzakInduction

/-- **Steiner tree length theorem**: for any planar full Steiner tree `T` on `n ≥ 3` terminals and
any base terminal `j₀ : Fin n`, the Euclidean length of `T` equals the modulus of
`∑ j, planarToComplex (pos (Sum.inl j)) * terminalRoot T pos j₀ j`. -/
theorem steinerTreeLength_eq_norm_sum {n : ℕ} {ι : Type*} [Fintype ι]
    {T : SimpleGraph (Fin n ⊕ ι)} {pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsFullSteinerTree T pos) (hn : 3 ≤ n) (j₀ : Fin n) :
    steinerTreeLength T pos =
      ‖∑ j : Fin n, planarToComplex (pos (Sum.inl j)) * terminalRoot T pos j₀ j‖ :=
  (steinerTreeLength_and_sum_melzak_ind n hn T pos hT j₀).2

/-- Specialization of `steinerTreeLength_eq_norm_sum` to the first terminal `⟨0, _⟩`, assigning
`1 = sixthRoot 0` to terminal `0` and `sixthRoot k` according to clockwise angle multiples of
`π / 3` from `terminalDir T pos ⟨0, _⟩`. -/
theorem steinerTreeLength_eq_norm_sum_first {n : ℕ} {ι : Type*} [Fintype ι]
    {T : SimpleGraph (Fin n ⊕ ι)} {pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsFullSteinerTree T pos) (hn : 3 ≤ n) :
    steinerTreeLength T pos =
      ‖∑ j : Fin n, planarToComplex (pos (Sum.inl j)) * terminalRoot T pos ⟨0, by omega⟩ j‖ :=
  steinerTreeLength_eq_norm_sum hT hn ⟨0, by omega⟩

private lemma steiner_neighborFinset_edgeUnitDir_sum_eq_zero {n : ℕ} {ι : Type*}
    {T : SimpleGraph (Fin n ⊕ ι)} {pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsFullSteinerTree T pos) (s : ι) [Fintype (T.neighborSet (Sum.inr s))] :
    ∑ v ∈ T.neighborFinset (Sum.inr s), edgeUnitDir pos (Sum.inr s) v = 0 := by
  classical
  have hcard : (T.neighborFinset (Sum.inr s)).card = 3 := by
    rw [T.card_neighborFinset_eq_degree, ← T.ncard_neighborSet, hT.steiner_deg s]
  obtain ⟨u, v, w, huv, huw, hvw, hset⟩ := Finset.card_eq_three.mp hcard
  have hu : T.Adj (Sum.inr s) u := (T.mem_neighborFinset _ _).mp (hset ▸ by simp)
  have hv : T.Adj (Sum.inr s) v := (T.mem_neighborFinset _ _).mp (hset ▸ by simp)
  have hw : T.Adj (Sum.inr s) w := (T.mem_neighborFinset _ _).mp (hset ▸ by simp)
  rw [hset, Finset.sum_insert (by simp [huv, huw]), Finset.sum_pair hvw, ← add_assoc]
  exact steiner_neighbor_edgeUnitDir_sum_eq_zero hT s hu hv hw huv hvw huw.symm

private def dartSymmEquiv {V : Type*} (T : SimpleGraph V) : T.Dart ≃ T.Dart :=
  ⟨Dart.symm, Dart.symm, Dart.symm_involutive, Dart.symm_involutive⟩

private noncomputable def dartSigmaEquiv {V : Type*} (T : SimpleGraph V)
    [∀ u, Fintype (T.neighborSet u)] : T.Dart ≃ Σ u : V, T.neighborFinset u :=
  ⟨fun d ↦ ⟨d.fst, ⟨d.snd, (T.mem_neighborFinset _ _).mpr d.adj⟩⟩,
   fun ⟨u, v, hv⟩ ↦ ⟨(u, v), (T.mem_neighborFinset _ _).mp hv⟩,
   fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩

private lemma sum_dart_eq_neg_sum_terminal {n : ℕ} {ι M : Type*} [Finite ι] [AddCommGroup M]
    {T : SimpleGraph (Fin n ⊕ ι)} {pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsFullSteinerTree T pos) [Fintype T.Dart]
    (φ : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2) →+ M) :
    (∑ d : T.Dart, φ d.fst (edgeUnitDir pos d.fst d.snd)) =
      -∑ j : Fin n, φ (Sum.inl j) (terminalDir T pos j) := by
  classical
  let _ := Fintype.ofFinite ι
  rw [Fintype.sum_equiv (dartSigmaEquiv T)
      (fun d : T.Dart ↦ φ d.fst (edgeUnitDir pos d.fst d.snd))
      (fun p ↦ φ p.1 (edgeUnitDir pos p.1 p.2.1)) fun _ ↦ rfl,
    Fintype.sum_sigma, Fintype.sum_sum_type]
  have hstein : ∑ s : ι, ∑ v : T.neighborFinset (Sum.inr s),
      φ (Sum.inr s) (edgeUnitDir pos (Sum.inr s) v.1) = 0 :=
    Finset.sum_eq_zero fun s _ ↦ by
      rw [Finset.sum_coe_sort (T.neighborFinset (Sum.inr s))
        (fun v ↦ φ (Sum.inr s) (edgeUnitDir pos (Sum.inr s) v)), ← map_sum,
        steiner_neighborFinset_edgeUnitDir_sum_eq_zero hT s, map_zero]
  rw [hstein, add_zero, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_coe_sort (T.neighborFinset (Sum.inl j))
    (fun v ↦ φ (Sum.inl j) (edgeUnitDir pos (Sum.inl j) v))]
  have hN : T.neighborFinset (Sum.inl j) = {terminalNeighbor T j} := by
    ext v; rw [T.mem_neighborFinset, ← T.mem_neighborSet, neighborSet_terminal_eq_singleton hT j,
      Set.mem_singleton_iff, Finset.mem_singleton]
  rw [hN, Finset.sum_singleton, edgeUnitDir_symm, terminalDir_apply, map_neg]

/-- **External force balance**: in any full Steiner tree, the outward unit terminal directions sum
to `0`. -/
theorem sum_terminalDir_eq_zero {n : ℕ} {ι : Type*} [Finite ι]
    {T : SimpleGraph (Fin n ⊕ ι)} {pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsFullSteinerTree T pos) : ∑ j : Fin n, terminalDir T pos j = 0 := by
  classical
  let _ := Fintype.ofFinite ι
  let g : T.Dart → EuclideanSpace ℝ (Fin 2) := fun d ↦ edgeUnitDir pos d.fst d.snd
  have hinv : ∑ d : T.Dart, g d = ∑ d : T.Dart, g (dartSymmEquiv T d) :=
    (Equiv.sum_comp (dartSymmEquiv T) g).symm
  have hdart_zero : (2 : ℝ) • ∑ d : T.Dart, g d = 0 := calc
    (2 : ℝ) • ∑ d : T.Dart, g d = ∑ d : T.Dart, g d + ∑ d : T.Dart, g (dartSymmEquiv T d) := by
      rw [two_smul]; exact congrArg (∑ d : T.Dart, g d + ·) hinv
    _ = ∑ d : T.Dart, (g d + g (dartSymmEquiv T d)) := Finset.sum_add_distrib.symm
    _ = 0 := Finset.sum_eq_zero fun d _ ↦ by
      change edgeUnitDir pos d.fst d.snd + edgeUnitDir pos d.snd d.fst = 0
      rw [edgeUnitDir_symm, neg_add_cancel]
  have hsum_dart := sum_dart_eq_neg_sum_terminal hT (fun _ ↦ AddMonoidHom.id _)
  exact neg_eq_zero.mp
    (hsum_dart.symm.trans ((smul_eq_zero.mp hdart_zero).resolve_left two_ne_zero))

/-- **Maxwell complex force-balance formula**: for any full Steiner tree `T` and base terminal
`j₀ : Fin n`, the weighted terminal sum equals `(steinerTreeLength T pos : ℂ)` times the complex
unit direction `planarToComplex (terminalDir T pos j₀)`. -/
theorem steinerComplexSum_eq_length_mul_terminalDir {n : ℕ} {ι : Type*} [Fintype ι]
    {T : SimpleGraph (Fin n ⊕ ι)} {pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsFullSteinerTree T pos) (j₀ : Fin n) :
    ∑ j : Fin n, planarToComplex (pos (Sum.inl j)) * terminalRoot T pos j₀ j =
      (steinerTreeLength T pos : ℂ) * planarToComplex (terminalDir T pos j₀) := by
  classical
  let φ : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2) →+ ℂ := fun u ↦
    (AddMonoidHom.mulLeft (planarToComplex (pos u))).comp
      ((starRingEnd ℂ).toAddMonoidHom.comp planarToComplex.toAddMonoidHom)
  let g : T.Dart → ℂ := fun d ↦ φ d.fst (edgeUnitDir pos d.fst d.snd)
  have hpair : ∀ d : T.Dart, g d + g (dartSymmEquiv T d) = -(dist (pos d.fst) (pos d.snd) : ℂ) :=
    fun d ↦ by
      change planarToComplex (pos d.fst) *
          starRingEnd ℂ (planarToComplex (edgeUnitDir pos d.fst d.snd)) +
        planarToComplex (pos d.snd) *
          starRingEnd ℂ (planarToComplex (edgeUnitDir pos d.snd d.fst)) = _
      rw [edgeUnitDir_symm pos d.fst d.snd, map_neg, map_neg,
        show planarToComplex (pos d.fst) *
            starRingEnd ℂ (planarToComplex (edgeUnitDir pos d.fst d.snd)) +
          planarToComplex (pos d.snd) *
            -starRingEnd ℂ (planarToComplex (edgeUnitDir pos d.fst d.snd)) =
          -(planarToComplex (pos d.snd - pos d.fst) *
            starRingEnd ℂ (planarToComplex (edgeUnitDir pos d.fst d.snd))) by rw [map_sub]; ring,
        pos_sub_eq_dist_smul_edgeUnitDir (hT.pos_ne d.adj), map_smul, Complex.real_smul,
        mul_assoc, Complex.mul_conj', norm_planarToComplex, norm_edgeUnitDir (hT.pos_ne d.adj),
        Complex.ofReal_one, one_pow, mul_one]
  have hdart_len : (2 : ℂ) * ∑ d : T.Dart, g d = -(2 * (steinerTreeLength T pos : ℂ)) := by
    have hinv : ∑ d : T.Dart, g d = ∑ d : T.Dart, g (dartSymmEquiv T d) :=
      (Equiv.sum_comp (dartSymmEquiv T) g).symm
    have hsum_d : ∑ d : T.Dart, (dist (pos d.fst) (pos d.snd) : ℂ) =
        ((2 * steinerTreeLength T pos : ℝ) : ℂ) := by
      rw [two_mul_steinerTreeLength_eq_sum_neighborFinset T pos,
        Fintype.sum_equiv (dartSigmaEquiv T)
          (fun d : T.Dart ↦ (dist (pos d.fst) (pos d.snd) : ℂ))
          (fun p ↦ (dist (pos p.1) (pos p.2.1) : ℂ)) fun _ ↦ rfl,
        Fintype.sum_sigma, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun u _ ↦ (Finset.sum_coe_sort (T.neighborFinset u)
        (fun v ↦ (dist (pos u) (pos v) : ℂ))).trans (Complex.ofReal_sum _ _).symm
    calc
      (2 : ℂ) * ∑ d : T.Dart, g d = ∑ d : T.Dart, g d + ∑ d : T.Dart, g (dartSymmEquiv T d) := by
        rw [two_mul]; exact congrArg (∑ d : T.Dart, g d + ·) hinv
      _ = -∑ d : T.Dart, (dist (pos d.fst) (pos d.snd) : ℂ) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun d _ ↦ hpair d
      _ = -(2 * (steinerTreeLength T pos : ℂ)) := by rw [hsum_d]; push_cast; rfl
  have hconj_sum : ∑ j : Fin n, planarToComplex (pos (Sum.inl j)) *
      starRingEnd ℂ (planarToComplex (terminalDir T pos j)) = (steinerTreeLength T pos : ℂ) := by
    have hdt : ∑ d : T.Dart, g d = -∑ j : Fin n, planarToComplex (pos (Sum.inl j)) *
        starRingEnd ℂ (planarToComplex (terminalDir T pos j)) := sum_dart_eq_neg_sum_terminal hT φ
    rw [hdt] at hdart_len
    exact mul_left_cancel₀ (neg_ne_zero.mpr (two_ne_zero : (2 : ℂ) ≠ 0))
      (by linear_combination hdart_len)
  calc
    ∑ j : Fin n, planarToComplex (pos (Sum.inl j)) * terminalRoot T pos j₀ j
        = planarToComplex (terminalDir T pos j₀) *
            ∑ j : Fin n, planarToComplex (pos (Sum.inl j)) *
              starRingEnd ℂ (planarToComplex (terminalDir T pos j)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [terminalRoot_eq_mul_conj hT j₀ j]; ring
    _ = (steinerTreeLength T pos : ℂ) * planarToComplex (terminalDir T pos j₀) := by
          rw [hconj_sum, mul_comm]

/-! ### Section 3: Zero-Sum Roots, Affine Invariance, and Good Rotation -/

/-- **Zero-sum property of terminal $6$th roots** (extracted from the Melzak induction for
`3 ≤ n`, and extending to all full Steiner trees): `∑ j, terminalRoot T pos j₀ j = 0`. -/
theorem sum_terminalRoot_eq_zero {n : ℕ} {ι : Type*} [Finite ι]
    {T : SimpleGraph (Fin n ⊕ ι)} {pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsFullSteinerTree T pos) (j₀ : Fin n) :
    ∑ j : Fin n, terminalRoot T pos j₀ j = 0 := by
  let _ := Fintype.ofFinite ι
  by_cases hn : 3 ≤ n
  · exact (steinerTreeLength_and_sum_melzak_ind n hn T pos hT j₀).1
  · calc
      ∑ j : Fin n, terminalRoot T pos j₀ j
          = planarToComplex (terminalDir T pos j₀) *
              starRingEnd ℂ (planarToComplex (∑ j : Fin n, terminalDir T pos j)) := by
            rw [map_sum, map_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ terminalRoot_eq_mul_conj hT j₀ j
      _ = 0 := by rw [sum_terminalDir_eq_zero hT, map_zero, map_zero, mul_zero]

/-- **Affine invariance of the Steiner complex sum**: for any unit complex rotation `w₀`
(`‖w₀‖ = 1`) and translation `z₀ : ℂ`, replacing each terminal `z_j` by `w₀ * z_j + z₀` leaves
`‖∑ j, z_j * U_j‖` unchanged. -/
theorem steinerComplexSum_affine_invariant {n : ℕ} {ι : Type*} [Finite ι]
    {T : SimpleGraph (Fin n ⊕ ι)} {pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsFullSteinerTree T pos) (j₀ : Fin n) {w₀ : ℂ} (hw₀ : ‖w₀‖ = 1) (z₀ : ℂ) :
    ‖∑ j : Fin n,
        (w₀ * planarToComplex (pos (Sum.inl j)) + z₀) * terminalRoot T pos j₀ j‖ =
      ‖∑ j : Fin n, planarToComplex (pos (Sum.inl j)) * terminalRoot T pos j₀ j‖ := by
  have hlin : ∑ j : Fin n,
        (w₀ * planarToComplex (pos (Sum.inl j)) + z₀) * terminalRoot T pos j₀ j =
      w₀ * (∑ j : Fin n, planarToComplex (pos (Sum.inl j)) * terminalRoot T pos j₀ j) +
        z₀ * (∑ j : Fin n, terminalRoot T pos j₀ j) := by
    simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hlin, sum_terminalRoot_eq_zero hT j₀, mul_zero, add_zero, norm_mul, hw₀, one_mul]

/-- **Affine-invariant Steiner tree length formula**: for `3 ≤ n`, `‖w₀‖ = 1`, and any `z₀ : ℂ`,
`steinerTreeLength T pos` equals `‖∑ j, (w₀ * z_j + z₀) * terminalRoot T pos j₀ j‖`. -/
theorem steinerTreeLength_eq_norm_affine_sum {n : ℕ} {ι : Type*} [Fintype ι]
    {T : SimpleGraph (Fin n ⊕ ι)} {pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsFullSteinerTree T pos) (hn : 3 ≤ n) (j₀ : Fin n) {w₀ : ℂ} (hw₀ : ‖w₀‖ = 1)
    (z₀ : ℂ) :
    steinerTreeLength T pos =
      ‖∑ j : Fin n,
        (w₀ * planarToComplex (pos (Sum.inl j)) + z₀) * terminalRoot T pos j₀ j‖ := by
  rw [steinerComplexSum_affine_invariant hT j₀ hw₀ z₀, steinerTreeLength_eq_norm_sum hT hn j₀]

/-- Explicit rotation by `conj (planarToComplex (terminalDir T pos j₀))` turns the Steiner complex
sum into the positive real scalar `(steinerTreeLength T pos : ℂ)`. -/
theorem conj_terminalDir_steinerComplexSum_eq_length {n : ℕ} {ι : Type*} [Fintype ι]
    {T : SimpleGraph (Fin n ⊕ ι)} {pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsFullSteinerTree T pos) (j₀ : Fin n) :
    let w₀ : ℂ := starRingEnd ℂ (planarToComplex (terminalDir T pos j₀))
    ‖w₀‖ = 1 ∧
      ∑ j : Fin n, (w₀ * planarToComplex (pos (Sum.inl j))) * terminalRoot T pos j₀ j =
        (steinerTreeLength T pos : ℂ) := by
  intro w₀
  have hw₀ : ‖w₀‖ = 1 := by
    dsimp [w₀]; rw [Complex.norm_conj, norm_planarToComplex, norm_terminalDir hT j₀]
  refine ⟨hw₀, ?_⟩
  have hfactor : ∑ j : Fin n, (w₀ * planarToComplex (pos (Sum.inl j))) * terminalRoot T pos j₀ j =
      w₀ * ∑ j : Fin n, planarToComplex (pos (Sum.inl j)) * terminalRoot T pos j₀ j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  rw [hfactor, steinerComplexSum_eq_length_mul_terminalDir hT j₀]
  dsimp [w₀]
  rw [mul_left_comm, mul_comm (starRingEnd ℂ _) _, Complex.mul_conj', norm_planarToComplex,
    norm_terminalDir hT j₀, Complex.ofReal_one, one_pow, mul_one]

/-- **Existence of a real-positivizing rotation**: for any full Steiner tree on `n ≥ 3` terminals
and base terminal `j₀`, there exists a unit complex number `w₀` (`‖w₀‖ = 1`) such that the rotated
sum `∑ j, (w₀ * z_j) * U_j` equals `(steinerTreeLength T pos : ℂ)` and has strictly positive real
part and zero imaginary part. -/
theorem exists_rotation_steinerComplexSum_real {n : ℕ} {ι : Type*} [Fintype ι]
    {T : SimpleGraph (Fin n ⊕ ι)} {pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsFullSteinerTree T pos) (hn : 3 ≤ n) (j₀ : Fin n) :
    ∃ w₀ : ℂ, ‖w₀‖ = 1 ∧
      ∑ j : Fin n, (w₀ * planarToComplex (pos (Sum.inl j))) * terminalRoot T pos j₀ j =
        (steinerTreeLength T pos : ℂ) ∧
      (∑ j : Fin n, (w₀ * planarToComplex (pos (Sum.inl j))) * terminalRoot T pos j₀ j).im = 0 ∧
      0 < (∑ j : Fin n,
        (w₀ * planarToComplex (pos (Sum.inl j))) * terminalRoot T pos j₀ j).re := by
  set S : ℂ := ∑ j : Fin n, planarToComplex (pos (Sum.inl j)) * terminalRoot T pos j₀ j
  have hS_norm : ‖S‖ = steinerTreeLength T pos := (steinerTreeLength_eq_norm_sum hT hn j₀).symm
  have hlen_pos : 0 < steinerTreeLength T pos := steinerTreeLength_pos hT
  have hS_pos : 0 < ‖S‖ := hS_norm.symm ▸ hlen_pos
  set w₀ : ℂ := starRingEnd ℂ S / (‖S‖ : ℂ)
  have hw₀ : ‖w₀‖ = 1 := by
    dsimp [w₀]; rw [norm_div, Complex.norm_conj, Complex.norm_of_nonneg hS_pos.le,
      div_self hS_pos.ne']
  have heq : ∑ j : Fin n, (w₀ * planarToComplex (pos (Sum.inl j))) * terminalRoot T pos j₀ j =
      (steinerTreeLength T pos : ℂ) := by
    have hmul : ∑ j : Fin n, (w₀ * planarToComplex (pos (Sum.inl j))) * terminalRoot T pos j₀ j =
        w₀ * S := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
    rw [hmul]; dsimp [w₀]
    rw [div_mul_eq_mul_div, mul_comm (starRingEnd ℂ S) S, Complex.mul_conj', sq,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hS_pos.ne'), hS_norm]
  exact ⟨w₀, hw₀, heq, by rw [heq, Complex.ofReal_im],
    by rw [heq, Complex.ofReal_re]; exact hlen_pos⟩

/-! ### Section 4: Real Inner-Product Length Formula and Real-Part Erratum -/

/-- The real part of every `terminalRoot T pos j₀ j` belongs to `{1, -1, 1/2, -1/2}`. -/
theorem terminalRoot_re_mem {n : ℕ} {ι : Type*}
    (T : SimpleGraph (Fin n ⊕ ι)) (pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)) (j₀ j : Fin n) :
    (terminalRoot T pos j₀ j).re ∈ ({1, -1, (1 : ℝ) / 2, -(1 : ℝ) / 2} : Set ℝ) := by
  rw [terminalRoot_apply]; exact sixthRoot_re_mem _

/-- The imaginary part of every `terminalRoot T pos j₀ j` belongs to `{0, √3/2, -√3/2}`. -/
theorem terminalRoot_im_mem {n : ℕ} {ι : Type*}
    (T : SimpleGraph (Fin n ⊕ ι)) (pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)) (j₀ j : Fin n) :
    (terminalRoot T pos j₀ j).im ∈ ({0, Real.sqrt 3 / 2, -Real.sqrt 3 / 2} : Set ℝ) := by
  rw [terminalRoot_apply]; exact sixthRoot_im_mem _

/-- The real and imaginary parts of `terminalRoot T pos j₀ j` lie on the unit circle. -/
theorem terminalRoot_re_sq_add_im_sq {n : ℕ} {ι : Type*}
    (T : SimpleGraph (Fin n ⊕ ι)) (pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)) (j₀ j : Fin n) :
    (terminalRoot T pos j₀ j).re ^ 2 + (terminalRoot T pos j₀ j).im ^ 2 = 1 := by
  rw [terminalRoot_apply]; exact sixthRoot_re_sq_add_im_sq _

/-- Vector `X = (x₁, …, xₙ)` of terminal `x`-coordinates in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def terminalCoordX {n : ℕ} {ι : Type*}
    (pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j ↦ pos (Sum.inl j) 0

theorem terminalCoordX_def {n : ℕ} {ι : Type*} (pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)) :
    terminalCoordX pos = WithLp.toLp 2 fun j ↦ pos (Sum.inl j) 0 := (rfl)

@[simp, grind =] theorem terminalCoordX_apply {n : ℕ} {ι : Type*}
    (pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)) (j : Fin n) :
    terminalCoordX pos j = pos (Sum.inl j) 0 := (rfl)

/-- Vector `Y = (y₁, …, yₙ)` of terminal `y`-coordinates in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def terminalCoordY {n : ℕ} {ι : Type*}
    (pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j ↦ pos (Sum.inl j) 1

theorem terminalCoordY_def {n : ℕ} {ι : Type*} (pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)) :
    terminalCoordY pos = WithLp.toLp 2 fun j ↦ pos (Sum.inl j) 1 := (rfl)

@[simp, grind =] theorem terminalCoordY_apply {n : ℕ} {ι : Type*}
    (pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)) (j : Fin n) :
    terminalCoordY pos j = pos (Sum.inl j) 1 := (rfl)

/-- Vector `U_X = (Re U₁, …, Re Uₙ)` of real parts of `terminalRoot` in
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def terminalRootReVec {n : ℕ} {ι : Type*} (T : SimpleGraph (Fin n ⊕ ι))
    (pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)) (j₀ : Fin n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j ↦ (terminalRoot T pos j₀ j).re

theorem terminalRootReVec_def {n : ℕ} {ι : Type*} (T : SimpleGraph (Fin n ⊕ ι))
    (pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)) (j₀ : Fin n) :
    terminalRootReVec T pos j₀ = WithLp.toLp 2 fun j ↦ (terminalRoot T pos j₀ j).re := (rfl)

@[simp, grind =] theorem terminalRootReVec_apply {n : ℕ} {ι : Type*} (T : SimpleGraph (Fin n ⊕ ι))
    (pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)) (j₀ j : Fin n) :
    terminalRootReVec T pos j₀ j = (terminalRoot T pos j₀ j).re := (rfl)

/-- Vector `U_Y = (Im U₁, …, Im Uₙ)` of imaginary parts of `terminalRoot` in
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def terminalRootImVec {n : ℕ} {ι : Type*} (T : SimpleGraph (Fin n ⊕ ι))
    (pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)) (j₀ : Fin n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j ↦ (terminalRoot T pos j₀ j).im

theorem terminalRootImVec_def {n : ℕ} {ι : Type*} (T : SimpleGraph (Fin n ⊕ ι))
    (pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)) (j₀ : Fin n) :
    terminalRootImVec T pos j₀ = WithLp.toLp 2 fun j ↦ (terminalRoot T pos j₀ j).im := (rfl)

@[simp, grind =] theorem terminalRootImVec_apply {n : ℕ} {ι : Type*} (T : SimpleGraph (Fin n ⊕ ι))
    (pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)) (j₀ j : Fin n) :
    terminalRootImVec T pos j₀ j = (terminalRoot T pos j₀ j).im := (rfl)

/-- **Real coordinate formula for Steiner tree length**: expresses `steinerTreeLength T pos`
solely in terms of the real Cartesian coordinates `pos (Sum.inl j) 0`, `pos (Sum.inl j) 1` and the
real and imaginary parts of `terminalRoot T pos j₀ j`. -/
theorem steinerTreeLength_eq_sqrt_real_coords {n : ℕ} {ι : Type*} [Fintype ι]
    {T : SimpleGraph (Fin n ⊕ ι)} {pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsFullSteinerTree T pos) (hn : 3 ≤ n) (j₀ : Fin n) :
    steinerTreeLength T pos = Real.sqrt
      (((∑ j : Fin n, (terminalRoot T pos j₀ j).re * pos (Sum.inl j) 0) -
          (∑ j : Fin n, (terminalRoot T pos j₀ j).im * pos (Sum.inl j) 1)) ^ 2 +
        ((∑ j : Fin n, (terminalRoot T pos j₀ j).im * pos (Sum.inl j) 0) +
          (∑ j : Fin n, (terminalRoot T pos j₀ j).re * pos (Sum.inl j) 1)) ^ 2) := by
  rw [steinerTreeLength_eq_norm_sum hT hn j₀]
  set S : ℂ := ∑ j : Fin n, planarToComplex (pos (Sum.inl j)) * terminalRoot T pos j₀ j
  have hnorm : ‖S‖ = Real.sqrt (S.re ^ 2 + S.im ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg S), Complex.sq_norm, Complex.normSq_apply]; ring_nf
  have hre : S.re = (∑ j : Fin n, (terminalRoot T pos j₀ j).re * pos (Sum.inl j) 0) -
      (∑ j : Fin n, (terminalRoot T pos j₀ j).im * pos (Sum.inl j) 1) := by
    dsimp [S]; rw [Complex.re_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Complex.mul_re]; ring
  have him : S.im = (∑ j : Fin n, (terminalRoot T pos j₀ j).im * pos (Sum.inl j) 0) +
      (∑ j : Fin n, (terminalRoot T pos j₀ j).re * pos (Sum.inl j) 1) := by
    dsimp [S]; rw [Complex.im_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Complex.mul_im]; ring
  rw [hnorm, hre, him]

/-- **Euclidean inner-product formula for Steiner tree length** in `EuclideanSpace ℝ (Fin n)`:
`steinerTreeLength T pos = √((⟪U_X, X⟫ - ⟪U_Y, Y⟫)² + (⟪U_Y, X⟫ + ⟪U_X, Y⟫)²)`. -/
theorem steinerTreeLength_eq_sqrt_inner {n : ℕ} {ι : Type*} [Fintype ι]
    {T : SimpleGraph (Fin n ⊕ ι)} {pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsFullSteinerTree T pos) (hn : 3 ≤ n) (j₀ : Fin n) :
    steinerTreeLength T pos = Real.sqrt
      ((⟪terminalRootReVec T pos j₀, terminalCoordX pos⟫ -
          ⟪terminalRootImVec T pos j₀, terminalCoordY pos⟫) ^ 2 +
        (⟪terminalRootImVec T pos j₀, terminalCoordX pos⟫ +
          ⟪terminalRootReVec T pos j₀, terminalCoordY pos⟫) ^ 2) := by
  rw [steinerTreeLength_eq_sqrt_real_coords hT hn j₀]
  congr 3 <;> simp [PiLp.inner_apply, mul_comm]

/-! #### Explicit Four-Terminal Full Steiner Tree Attaining `Re(U_j) = -1` -/

private def symmetricFourSteinerAdj : (Fin 4 ⊕ Fin 2) → (Fin 4 ⊕ Fin 2) → Prop
  | Sum.inl j, Sum.inr s => (j = 0 ∧ s = 0) ∨ (j = 1 ∧ s = 0) ∨ (j = 2 ∧ s = 1) ∨ (j = 3 ∧ s = 1)
  | Sum.inr s, Sum.inl j => (j = 0 ∧ s = 0) ∨ (j = 1 ∧ s = 0) ∨ (j = 2 ∧ s = 1) ∨ (j = 3 ∧ s = 1)
  | Sum.inr s₁, Sum.inr s₂ => s₁ ≠ s₂
  | Sum.inl _, Sum.inl _ => False

private instance instDecidableSymmetricFourSteinerAdj :
    DecidableRel symmetricFourSteinerAdj := fun u v ↦ by
  cases u <;> cases v <;> dsimp [symmetricFourSteinerAdj] <;> infer_instance

/-- Canonical four-terminal Steiner topology on `Fin 4 ⊕ Fin 2` pairing terminals `(0, 1)` at
Steiner vertex `0`, terminals `(2, 3)` at Steiner vertex `1`, and joining Steiner vertices `0`
and `1`. -/
def symmetricFourSteinerGraph : SimpleGraph (Fin 4 ⊕ Fin 2) where
  Adj := symmetricFourSteinerAdj
  symm := ⟨fun u v h ↦ by rcases u with _ | _ <;> rcases v with _ | _ <;>
    simp_all [symmetricFourSteinerAdj, ne_comm]⟩
  loopless := ⟨fun v h ↦ by cases v <;> simp [symmetricFourSteinerAdj] at h⟩

/-- Adjacency characterization for `symmetricFourSteinerGraph`. -/
theorem symmetricFourSteinerGraph_adj_iff (u v : Fin 4 ⊕ Fin 2) :
    symmetricFourSteinerGraph.Adj u v ↔
      (∃ j s, ((u = Sum.inl j ∧ v = Sum.inr s) ∨ (u = Sum.inr s ∧ v = Sum.inl j)) ∧
        ((j = 0 ∧ s = 0) ∨ (j = 1 ∧ s = 0) ∨ (j = 2 ∧ s = 1) ∨ (j = 3 ∧ s = 1))) ∨
      (∃ s₁ s₂, u = Sum.inr s₁ ∧ v = Sum.inr s₂ ∧ s₁ ≠ s₂) := by
  let _ : DecidableRel symmetricFourSteinerGraph.Adj := instDecidableSymmetricFourSteinerAdj
  fin_cases u <;> fin_cases v <;> decide

/-- Unit-edge planar embedding of `symmetricFourSteinerGraph` placing Steiner vertices at
`(-1/2, 0)` and `(1/2, 0)` and the four terminals at `(±1, ±√3/2)`. -/
noncomputable def symmetricFourSteinerPos : (Fin 4 ⊕ Fin 2) → EuclideanSpace ℝ (Fin 2)
  | Sum.inl 0 => planarCoord (-1) (Real.sqrt 3 / 2)
  | Sum.inl 1 => planarCoord (-1) (-Real.sqrt 3 / 2)
  | Sum.inl 2 => planarCoord 1 (-Real.sqrt 3 / 2)
  | Sum.inl 3 => planarCoord 1 (Real.sqrt 3 / 2)
  | Sum.inr 0 => planarCoord (-1 / 2) 0
  | Sum.inr 1 => planarCoord (1 / 2) 0

/-- Explicit coordinate table for `symmetricFourSteinerPos`. -/
theorem symmetricFourSteinerPos_def :
    symmetricFourSteinerPos (Sum.inl 0) = planarCoord (-1) (Real.sqrt 3 / 2) ∧
      symmetricFourSteinerPos (Sum.inl 1) = planarCoord (-1) (-Real.sqrt 3 / 2) ∧
      symmetricFourSteinerPos (Sum.inl 2) = planarCoord 1 (-Real.sqrt 3 / 2) ∧
      symmetricFourSteinerPos (Sum.inl 3) = planarCoord 1 (Real.sqrt 3 / 2) ∧
      symmetricFourSteinerPos (Sum.inr 0) = planarCoord (-1 / 2) 0 ∧
      symmetricFourSteinerPos (Sum.inr 1) = planarCoord (1 / 2) 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma inner_sub_planarCoord (x₁ y₁ x₂ y₂ x₀ y₀ : ℝ) :
    ⟪planarCoord x₁ y₁ - planarCoord x₀ y₀, planarCoord x₂ y₂ - planarCoord x₀ y₀⟫ =
      (x₁ - x₀) * (x₂ - x₀) + (y₁ - y₀) * (y₂ - y₀) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp; ring

private lemma angle_eq_two_pi_div_three_of_unit_inner {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : ⟪u, u⟫ = 1) (hv : ⟪v, v⟫ = 1) (huv : ⟪u, v⟫ = -(1 / 2 : ℝ)) :
    InnerProductGeometry.angle u v = 2 * Real.pi / 3 := by
  have hnu : ‖u‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, hu, one_pow]
  have hnv : ‖v‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, hv, one_pow]
  have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  rw [InnerProductGeometry.angle, huv, hnu, hnv, mul_one, div_one, ← hcos,
    Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

/-- `symmetricFourSteinerGraph` with `symmetricFourSteinerPos` is a genuine four-terminal planar
full Steiner tree. -/
theorem isFullSteinerTree_symmetricFourSteiner :
    IsFullSteinerTree symmetricFourSteinerGraph symmetricFourSteinerPos := by
  let _ : DecidableRel symmetricFourSteinerGraph.Adj := instDecidableSymmetricFourSteinerAdj
  have hs3_sq : (Real.sqrt 3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h01 : symmetricFourSteinerGraph.Adj (Sum.inr 0) (Sum.inr 1) := by decide
  have hconn : symmetricFourSteinerGraph.Connected := by
    rw [connected_iff_exists_forall_reachable]; refine ⟨Sum.inr 0, fun v ↦ ?_⟩
    rcases v with j | s
    · fin_cases j <;> [exact Adj.reachable (by decide); exact Adj.reachable (by decide);
        exact h01.reachable.trans (Adj.reachable (by decide));
        exact h01.reachable.trans (Adj.reachable (by decide))]
    · fin_cases s <;> [exact Reachable.refl _; exact h01.reachable]
  have hcard_edges : Nat.card symmetricFourSteinerGraph.edgeSet + 1 =
      Nat.card (Fin 4 ⊕ Fin 2) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; decide
  rw [isFullSteinerTree_iff]
  refine ⟨isTree_iff_connected_and_card.mpr ⟨hconn, hcard_edges⟩, ?_, ?_, ?_, ?_⟩
  · intro j
    rw [symmetricFourSteinerGraph.ncard_neighborSet,
      ← symmetricFourSteinerGraph.card_neighborFinset_eq_degree]; fin_cases j <;> decide
  · intro s
    rw [symmetricFourSteinerGraph.ncard_neighborSet,
      ← symmetricFourSteinerGraph.card_neighborFinset_eq_degree]; fin_cases s <;> decide
  · intro u v huv hpos
    have hx := congr_arg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hpos
    fin_cases u <;> fin_cases v <;>
      simp [symmetricFourSteinerGraph, symmetricFourSteinerAdj, symmetricFourSteinerPos] at huv hx
      <;> norm_num at hx
  · intro s u v hu hv huv
    change InnerProductGeometry.angle
      (symmetricFourSteinerPos u - symmetricFourSteinerPos (Sum.inr s))
      (symmetricFourSteinerPos v - symmetricFourSteinerPos (Sum.inr s)) = 2 * Real.pi / 3
    fin_cases s <;> fin_cases u <;> fin_cases v <;>
      simp [symmetricFourSteinerGraph, symmetricFourSteinerAdj] at hu hv huv <;>
      refine angle_eq_two_pi_div_three_of_unit_inner ?_ ?_ ?_ <;>
      dsimp [symmetricFourSteinerPos] <;> rw [inner_sub_planarCoord] <;> nlinarith [hs3_sq]

/-- **Counterexample for the real-part set omission**: in the four-terminal full Steiner tree
`symmetricFourSteinerGraph`, terminal `2` is directed opposite to base terminal `0`, so
`terminalRoot = sixthRoot 3 = -1` and its real part `-1` does not belong to `{1, 1/2, -1/2}`. -/
theorem terminalRoot_symmetricFourSteiner_re_notMem :
    terminalRoot symmetricFourSteinerGraph symmetricFourSteinerPos 0 2 = sixthRoot 3 ∧
      (terminalRoot symmetricFourSteinerGraph symmetricFourSteinerPos 0 2).re = -1 ∧
      (terminalRoot symmetricFourSteinerGraph symmetricFourSteinerPos 0 2).re ∉
        ({1, (1 : ℝ) / 2, -(1 : ℝ) / 2} : Set ℝ) := by
  have hT := isFullSteinerTree_symmetricFourSteiner
  have hadj0 : symmetricFourSteinerGraph.Adj (Sum.inl 0) (Sum.inr 0) := by
    simp [symmetricFourSteinerGraph, symmetricFourSteinerAdj]
  have hadj2 : symmetricFourSteinerGraph.Adj (Sum.inl 2) (Sum.inr 1) := by
    simp [symmetricFourSteinerGraph, symmetricFourSteinerAdj]
  have hsub : symmetricFourSteinerPos (Sum.inl 2) - symmetricFourSteinerPos (Sum.inr 1) =
      -(symmetricFourSteinerPos (Sum.inl 0) - symmetricFourSteinerPos (Sum.inr 0)) := by
    ext i; fin_cases i <;> simp [symmetricFourSteinerPos] <;> ring
  have hdist : dist (symmetricFourSteinerPos (Sum.inr 1)) (symmetricFourSteinerPos (Sum.inl 2)) =
      dist (symmetricFourSteinerPos (Sum.inr 0)) (symmetricFourSteinerPos (Sum.inl 0)) := by
    rw [dist_eq_norm', dist_eq_norm', hsub, norm_neg]
  have hdir2 : terminalDir symmetricFourSteinerGraph symmetricFourSteinerPos 2 =
      -terminalDir symmetricFourSteinerGraph symmetricFourSteinerPos 0 := by
    rw [terminalDir_apply, terminalDir_apply, terminalNeighbor_eq_of_adj hT hadj2,
      terminalNeighbor_eq_of_adj hT hadj0, edgeUnitDir_apply, edgeUnitDir_apply, hdist, hsub,
      smul_neg]
  have hroot : terminalRoot symmetricFourSteinerGraph symmetricFourSteinerPos 0 2 =
      sixthRoot 3 := by
    rw [terminalRoot_eq_mul_conj hT 0 2, hdir2, map_neg, map_neg, mul_neg, Complex.mul_conj',
      norm_planarToComplex, norm_terminalDir hT 0, Complex.ofReal_one, one_pow, sixthRoot_three]
  have hre : (terminalRoot symmetricFourSteinerGraph symmetricFourSteinerPos 0 2).re = -1 := by
    rw [hroot, sixthRoot_three]; simp
  exact ⟨hroot, hre, by rw [hre]; norm_num⟩

/-! ### Section 5: Balanced 6th-Root Knapsack Relaxation -/

/-- A tuple `U : Fin n → ℂ` of complex weights is a **balanced $6$th-root tuple** when
`U j ^ 6 = 1` for every `j` and `∑ j, U j = 0`. -/
def IsBalancedSixthRootTuple {n : ℕ} (U : Fin n → ℂ) : Prop :=
  (∀ j : Fin n, U j ^ 6 = 1) ∧ ∑ j : Fin n, U j = 0

theorem isBalancedSixthRootTuple_def {n : ℕ} (U : Fin n → ℂ) :
    IsBalancedSixthRootTuple U ↔ (∀ j : Fin n, U j ^ 6 = 1) ∧ ∑ j : Fin n, U j = 0 := Iff.rfl

@[simp, grind =] theorem isBalancedSixthRootTuple_iff {n : ℕ} (U : Fin n → ℂ) :
    IsBalancedSixthRootTuple U ↔ (∀ j : Fin n, U j ^ 6 = 1) ∧ ∑ j : Fin n, U j = 0 := Iff.rfl

/-- For every full Steiner tree `T` and base terminal `j₀`, `terminalRoot T pos j₀` is a balanced
$6$th-root tuple. -/
theorem isBalancedSixthRootTuple_terminalRoot {n : ℕ} {ι : Type*} [Finite ι]
    {T : SimpleGraph (Fin n ⊕ ι)} {pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsFullSteinerTree T pos) (j₀ : Fin n) :
    IsBalancedSixthRootTuple (terminalRoot T pos j₀) :=
  ⟨terminalRoot_pow_six T pos j₀, sum_terminalRoot_eq_zero hT j₀⟩

/-- Every $6$th root of unity in `ℂ` equals `sixthRoot k` for some `k : Fin 6`. -/
theorem pow_six_eq_one_iff_exists_sixthRoot (z : ℂ) :
    z ^ 6 = 1 ↔ ∃ k : Fin 6, z = sixthRoot k := by
  refine ⟨fun hz ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ sixthRoot_pow_six k⟩
  have hs3_sq : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
    exact_mod_cast (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3))
  have hfac : (z - sixthRoot 0) * (z - sixthRoot 3) * ((z - sixthRoot 1) * (z - sixthRoot 5)) *
      ((z - sixthRoot 2) * (z - sixthRoot 4)) = z ^ 6 - 1 := by
    rw [sixthRoot_zero, sixthRoot_one, sixthRoot_two, sixthRoot_three, sixthRoot_four,
      sixthRoot_five]
    have hp1 : (z - (1 / 2 + Complex.I * (Real.sqrt 3 / 2))) *
        (z - (1 / 2 - Complex.I * (Real.sqrt 3 / 2))) = z ^ 2 - z + 1 := by
      ring_nf; rw [hs3_sq, Complex.I_sq]; ring
    have hp2 : (z - (-1 / 2 + Complex.I * (Real.sqrt 3 / 2))) *
        (z - (-1 / 2 - Complex.I * (Real.sqrt 3 / 2))) = z ^ 2 + z + 1 := by
      ring_nf; rw [hs3_sq, Complex.I_sq]; ring
    rw [hp1, hp2]; ring
  rw [hz, sub_self] at hfac; simp only [mul_eq_zero, sub_eq_zero] at hfac
  rcases hfac with (((rfl | rfl) | (rfl | rfl)) | (rfl | rfl)) <;>
    [exact ⟨0, rfl⟩; exact ⟨3, rfl⟩; exact ⟨1, rfl⟩;
     exact ⟨5, rfl⟩; exact ⟨2, rfl⟩; exact ⟨4, rfl⟩]

/-- The set of balanced $6$th-root tuples in `Fin n → ℂ` is finite. -/
theorem finite_isBalancedSixthRootTuple (n : ℕ) :
    {U : Fin n → ℂ | IsBalancedSixthRootTuple U}.Finite := by
  refine (Set.finite_univ.image
    fun (idx : Fin n → Fin 6) (j : Fin n) ↦ sixthRoot (idx j)).subset ?_
  intro U hU
  choose idx hidx using fun j ↦ (pow_six_eq_one_iff_exists_sixthRoot (U j)).mp (hU.1 j)
  exact ⟨idx, Set.mem_univ _, funext fun j ↦ (hidx j).symm⟩

/-- For any planar configuration `pos`, the set of knapsack norms over balanced $6$th-root tuples
is bounded below by `0`. -/
theorem bddBelow_balancedSixthRootNorms {n : ℕ} {ι : Type*}
    (pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)) :
    BddBelow {r : ℝ | ∃ U : Fin n → ℂ, IsBalancedSixthRootTuple U ∧
      r = ‖∑ j : Fin n, planarToComplex (pos (Sum.inl j)) * U j‖} :=
  ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _⟩

/-- **Knapsack lower bound on Steiner tree length**: for any full Steiner tree `T` on `n ≥ 3`
terminals, the infimum of `‖∑ j, z_j * U_j‖` over all balanced $6$th-root tuples `U` is bounded
above by `steinerTreeLength T pos`. -/
theorem sInf_balancedSixthRootTuple_le_steinerTreeLength {n : ℕ} {ι : Type*} [Fintype ι]
    {T : SimpleGraph (Fin n ⊕ ι)} {pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsFullSteinerTree T pos) (hn : 3 ≤ n) :
    sInf {r : ℝ | ∃ U : Fin n → ℂ, IsBalancedSixthRootTuple U ∧
      r = ‖∑ j : Fin n, planarToComplex (pos (Sum.inl j)) * U j‖} ≤ steinerTreeLength T pos :=
  csInf_le (bddBelow_balancedSixthRootNorms pos) ⟨terminalRoot T pos ⟨0, by omega⟩,
    isBalancedSixthRootTuple_terminalRoot hT ⟨0, by omega⟩,
    steinerTreeLength_eq_norm_sum_first hT hn⟩

/-- Nonnegativity of the balanced $6$th-root knapsack infimum. -/
theorem sInf_balancedSixthRootTuple_nonneg {n : ℕ} {ι : Type*}
    (pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ sInf {r : ℝ | ∃ U : Fin n → ℂ, IsBalancedSixthRootTuple U ∧
      r = ‖∑ j : Fin n, planarToComplex (pos (Sum.inl j)) * U j‖} := by
  set S := {r : ℝ | ∃ U : Fin n → ℂ, IsBalancedSixthRootTuple U ∧
    r = ‖∑ j : Fin n, planarToComplex (pos (Sum.inl j)) * U j‖}
  rcases S.eq_empty_or_nonempty with hEmpty | hNe
  · rw [hEmpty, Real.sInf_empty]
  · exact le_csInf hNe fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _

end Papers.arxiv_2102_03303
