module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David A. Levin, Chandan Tankala, "Fast
   mixing of a randomized shift-register Markov chain", arXiv:2109.05387,
   https://arxiv.org/abs/2109.05387. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.GroupActionMixing
public import TauCeti.InformationTheory.Hamming

/-!
# Randomized Shift-Register Markov Chain on the Hypercube: Core Definitions

Foundational carriers, linear algebra over $\mathbb{Z}/2\mathbb{Z}$, transition matrices, strict
mixing-time and window-cutoff predicates, and driving-sequence product-measure representations for
the randomized linear shift-register Markov chain on $(\mathbb{Z}/2\mathbb{Z})^n$
(`Fin n → ZMod 2`).

## Main declarations

* `Papers.arxiv_2109_05387.hammingNorm_zmod2_eq_sum_ite`,
  `Papers.arxiv_2109_05387.abs_hammingNorm_zmod2_sub_le`,
  `Papers.arxiv_2109_05387.uniformDist_hypercube_apply`, `Papers.arxiv_2109_05387.cyclicShiftSucc`,
  `Papers.arxiv_2109_05387.hammingNorm_cyclicShiftSucc`,
  `Papers.arxiv_2109_05387.hammingNorm_cyclicShiftSucc_iterate`,
  `Papers.arxiv_2109_05387.zeroSumEmbed`, `Papers.arxiv_2109_05387.zeroSumEmbed_single_one_apply`,
  `Papers.arxiv_2109_05387.hammingNorm_zeroSumEmbed_single_one`,
  `Papers.arxiv_2109_05387.hammingNorm_zeroSumEmbed_single`,
  `Papers.arxiv_2109_05387.hammingNorm_zeroSumEmbed_single_add_single`,
  `Papers.arxiv_2109_05387.shiftRegisterMatrix`, `Papers.arxiv_2109_05387.shiftRegisterMap`,
  `Papers.arxiv_2109_05387.zeroSumEmbed_shiftRegisterMap`,
  `Papers.arxiv_2109_05387.zeroSumEmbed_pow_mulVec`,
  `Papers.arxiv_2109_05387.shiftRegisterMatrix_pow_succ_eq_one`,
  `shiftRegisterMap_iterate_succ`, `shiftRegisterEquiv`,
  `Papers.arxiv_2109_05387.hammingNorm_pow_mulVec_le`.
* `shiftRegisterPermMatrix`, `simpleHypercubeMatrix`,
  `Papers.arxiv_2109_05387.lazyHypercubeMatrix`, `Papers.arxiv_2109_05387.shiftRegisterChain`,
  `Papers.arxiv_2109_05387.isStochasticMatrix_shiftRegisterChain`,
  `Papers.arxiv_2109_05387.isStationaryMeasure_shiftRegisterChain`,
  `Papers.arxiv_2109_05387.isReversibleMeasure_lazyHypercubeMatrix`,
  `Papers.arxiv_2109_05387.not_isReversibleMeasure_shiftRegisterChain`,
  `Papers.arxiv_2109_05387.shiftRegisterTvProfile`, `Papers.arxiv_2109_05387.strictMixingTime`,
  `stdStrictMixingTime`, `mixingTime_le_strictMixingTime`,
  `strictMixingTime_le_mixingTime_of_lt`, `HasWindowCutoff`,
  `hasWindowCutoff_iff_tendsto`, `shiftRegisterStep`,
  `Papers.arxiv_2109_05387.shiftRegisterTrajectory`,
  `Papers.arxiv_2109_05387.shiftRegisterTrajectory_eq_add_sum`,
  `sum_shiftRegisterChain_pow_mul_of_pos`, `DrivingCoord`,
  `Papers.arxiv_2109_05387.drivingMeasure`, `Papers.arxiv_2109_05387.drivingTrajectory`,
  `Papers.arxiv_2109_05387.integral_drivingMeasure`.

## Source correspondence

`hypercube_revised.tex`:
* `\label{section:1}`, `\label{eq:P}`, `\label{eq:5.1}`: `Papers.arxiv_2109_05387.strictMixingTime`,
  `Papers.arxiv_2109_05387.stdStrictMixingTime`, `Papers.arxiv_2109_05387.shiftRegisterTvProfile`,
  `Papers.arxiv_2109_05387.HasWindowCutoff`, `Papers.arxiv_2109_05387.hasWindowCutoff_iff_tendsto`,
  `Papers.arxiv_2109_05387.simpleHypercubeMatrix`, `Papers.arxiv_2109_05387.lazyHypercubeMatrix`,
  `Papers.arxiv_2109_05387.lazyHypercubeMatrix_self_of_pos`,
  `Papers.arxiv_2109_05387.lazyHypercubeMatrix_add_single_one_of_pos`,
  `Papers.arxiv_2109_05387.sum_lazyHypercubeMatrix_mul_of_pos`,
  `Papers.arxiv_2109_05387.sum_lazyHypercubeMatrix_mul_eq_sum_bit_of_pos`.
* `\label{eq:fdef}`, `\label{section:2}`, `\label{eq:Adefn}`, `\label{lemma:5.1}`:
  `Papers.arxiv_2109_05387.shiftRegisterMatrix`, `Papers.arxiv_2109_05387.shiftRegisterMap`,
  `Papers.arxiv_2109_05387.shiftRegisterPermMatrix`, `Papers.arxiv_2109_05387.shiftRegisterChain`,
  `Papers.arxiv_2109_05387.not_isReversibleMeasure_shiftRegisterChain`,
  `Papers.arxiv_2109_05387.cyclicShiftSucc`, `Papers.arxiv_2109_05387.zeroSumEmbed`,
  `Papers.arxiv_2109_05387.zeroSumEmbed_single_one_apply`,
  `Papers.arxiv_2109_05387.zeroSumEmbed_shiftRegisterMap`,
  `Papers.arxiv_2109_05387.shiftRegisterMatrix_pow_succ_eq_one`,
  `shiftRegisterMap_iterate_succ`, `shiftRegisterEquiv`.
* `\label{eq:5.2}`, `\label{section:4}`: `Papers.arxiv_2109_05387.hammingNorm_zmod2_eq_sum_ite`,
  `Papers.arxiv_2109_05387.abs_hammingNorm_zmod2_sub_le`,
  `Papers.arxiv_2109_05387.hammingNorm_pow_mulVec_le`,
  `Papers.arxiv_2109_05387.shiftRegisterStep`, `Papers.arxiv_2109_05387.shiftRegisterTrajectory`,
  `Papers.arxiv_2109_05387.shiftRegisterTrajectory_eq_add_sum`,
  `sum_shiftRegisterChain_pow_mul_of_pos`, `DrivingCoord`,
  `Papers.arxiv_2109_05387.drivingMeasure`, `Papers.arxiv_2109_05387.drivingTrajectory`,
  `Papers.arxiv_2109_05387.integral_drivingMeasure`.

## Formalization notes

In Equation (3) (lines 145–146), $f(x) = (x_2, \ldots, x_{n-1}, \oplus_{i=1}^n x_i)$ omits
$x_n$; the intended map is $(x_2, \ldots, x_n, \oplus_{i=1}^n x_i)$, matching $A$ in
Equation (4) (lines 284–289).
-/
@[expose] public section
open scoped BigOperators Matrix ENNReal Topology
open Filter Finset MeasureTheory ProbabilityTheory
namespace Papers.arxiv_2109_05387
/-! ### 1. `ZMod 2` arithmetic and hypercube Hamming weight -/
section HammingNorm
private lemma hammingNorm_zmod2_eq_sum_ite_nat {n : ℕ} (x : Fin n → ZMod 2) :
    hammingNorm x = ∑ i : Fin n, if x i = 1 then 1 else 0 := by
  rw [hammingNorm, card_filter]
  exact sum_congr rfl fun i _ ↦ by generalize x i = a; revert a; decide
/-- Real indicator sum representation of `hammingNorm` on `Fin n → ZMod 2`. -/
theorem hammingNorm_zmod2_eq_sum_ite {n : ℕ} (x : Fin n → ZMod 2) :
    (hammingNorm x : ℝ) = ∑ i : Fin n, if x i = 1 then 1 else 0 := by
  rw [hammingNorm_zmod2_eq_sum_ite_nat]; push_cast
  exact sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
private lemma hammingNorm_zmod2_single_one {n : ℕ} (i : Fin n) :
    hammingNorm (Pi.single i 1 : Fin n → ZMod 2) = 1 := by
  rw [hammingNorm_zmod2_eq_sum_ite_nat, Fintype.sum_eq_single i (fun _ hj ↦ by
    simp [Pi.single_eq_of_ne hj])]; simp
/-- Reverse triangle inequality for `hammingNorm` over `ℝ` on `Fin n → ZMod 2`. -/
theorem abs_hammingNorm_zmod2_sub_le {n : ℕ} (x y : Fin n → ZMod 2) :
    |(hammingNorm x : ℝ) - (hammingNorm y : ℝ)| ≤ (hammingNorm (x + y) : ℝ) := by
  have h1n : hammingNorm x ≤ hammingNorm y + hammingNorm (x + y) := by
    have hx : x = y + (x + y) := funext fun i ↦ by
      simp only [Pi.add_apply]
      rw [← add_assoc, add_comm (y i), add_assoc, CharTwo.add_self_eq_zero, add_zero]
    conv_lhs => rw [hx]
    exact TauCeti.hammingNorm_add_le y (x + y)
  have h2n : hammingNorm y ≤ hammingNorm x + hammingNorm (x + y) := by
    have hy : y = x + (x + y) := funext fun i ↦ by
      simp only [Pi.add_apply]; rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    conv_lhs => rw [hy]
    exact TauCeti.hammingNorm_add_le x (x + y)
  rw [abs_sub_le_iff]; constructor
  · linarith [show (hammingNorm x : ℝ) ≤ hammingNorm y + hammingNorm (x + y) by
      exact_mod_cast h1n]
  · linarith [show (hammingNorm y : ℝ) ≤ hammingNorm x + hammingNorm (x + y) by
      exact_mod_cast h2n]
private lemma card_hypercube (n : ℕ) : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by simp
/-- The uniform distribution on `Fin n → ZMod 2` assigns probability `(2 ^ n)⁻¹` to each state. -/
lemma uniformDist_hypercube_apply (n : ℕ) (x : Fin n → ZMod 2) :
    uniformDist (Fin n → ZMod 2) x = ((2 : ℝ) ^ n)⁻¹ := by
  rw [uniformDist_apply, card_hypercube, Nat.cast_pow, Nat.cast_ofNat]
end HammingNorm
/-! ### 2. Zero-sum cyclic shift embedding and shift-register operator -/
section ShiftRegisterOperator
/-- Left cyclic shift on `Fin (n + 1) → ZMod 2` sending coordinate `k` to `(k + 1) mod (n + 1)`. -/
def cyclicShiftSucc {n : ℕ} (w : Fin (n + 1) → ZMod 2) : Fin (n + 1) → ZMod 2 :=
  fun k ↦ w ⟨(k.val + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
lemma cyclicShiftSucc_def {n : ℕ} (w : Fin (n + 1) → ZMod 2) :
    cyclicShiftSucc w = fun k ↦ w ⟨(k.val + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := rfl
@[simp, grind =] lemma cyclicShiftSucc_apply {n : ℕ} (w : Fin (n + 1) → ZMod 2) (k : Fin (n + 1)) :
    cyclicShiftSucc w k = w ⟨(k.val + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := rfl
/-- Coordinatewise formula for the `m`-th iterate of `cyclicShiftSucc`. -/
theorem cyclicShiftSucc_iterate_apply {n : ℕ} (m : ℕ) (w : Fin (n + 1) → ZMod 2) (k : Fin (n + 1)) :
    (cyclicShiftSucc^[m] w) k = w ⟨(k.val + m) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := by
  induction m generalizing k with
  | zero => simp [Nat.mod_eq_of_lt k.isLt]
  | succ m ih =>
    rw [Function.iterate_succ_apply', cyclicShiftSucc_apply, ih]
    congr 1; ext; simp [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 m]
@[simp] lemma cyclicShiftSucc_iterate_succ {n : ℕ} (w : Fin (n + 1) → ZMod 2) :
    cyclicShiftSucc^[n + 1] w = w := by
  ext k; rw [cyclicShiftSucc_iterate_apply]; congr 1; ext; simp [Nat.mod_eq_of_lt k.isLt]
/-- `cyclicShiftSucc` preserves Hamming weight on `Fin (n + 1) → ZMod 2`. -/
theorem hammingNorm_cyclicShiftSucc {n : ℕ} (w : Fin (n + 1) → ZMod 2) :
    hammingNorm (cyclicShiftSucc w) = hammingNorm w := by
  let e : Fin (n + 1) ≃ Fin (n + 1) :=
    { toFun := fun k ↦ ⟨(k.val + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
      invFun := fun k ↦ ⟨(k.val + n) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
      left_inv := fun k ↦ Fin.ext (by
        dsimp; rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 n, Nat.add_mod_right,
          Nat.mod_eq_of_lt k.isLt])
      right_inv := fun k ↦ Fin.ext (by
        dsimp; rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]) }
  exact Equiv.hammingNorm_comp e w
/-- Iterates of `cyclicShiftSucc` preserve Hamming weight on `Fin (n + 1) → ZMod 2`. -/
theorem hammingNorm_cyclicShiftSucc_iterate {n : ℕ} (m : ℕ) (w : Fin (n + 1) → ZMod 2) :
    hammingNorm (cyclicShiftSucc^[m] w) = hammingNorm w := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', hammingNorm_cyclicShiftSucc, ih]
/-- Parity-check zero-sum embedding `x ↦ Fin.snoc x (∑ j, x j)` into `Fin (n + 1) → ZMod 2`. -/
def zeroSumEmbed {n : ℕ} (x : Fin n → ZMod 2) : Fin (n + 1) → ZMod 2 := Fin.snoc x (∑ j, x j)
lemma zeroSumEmbed_def {n : ℕ} (x : Fin n → ZMod 2) :
    zeroSumEmbed x = Fin.snoc x (∑ j : Fin n, x j) := rfl
@[simp, grind =] lemma zeroSumEmbed_castSucc {n : ℕ} (x : Fin n → ZMod 2) (i : Fin n) :
    zeroSumEmbed x i.castSucc = x i := by simp [zeroSumEmbed_def]
@[simp, grind =] lemma zeroSumEmbed_last {n : ℕ} (x : Fin n → ZMod 2) :
    zeroSumEmbed x (Fin.last n) = ∑ j : Fin n, x j := by simp [zeroSumEmbed_def]
@[simp] lemma init_zeroSumEmbed {n : ℕ} (x : Fin n → ZMod 2) :
    Fin.init (zeroSumEmbed x) = x := by simp [zeroSumEmbed_def]
/-- `zeroSumEmbed` is injective on `Fin n → ZMod 2`. -/
theorem zeroSumEmbed_injective {n : ℕ} : Function.Injective (zeroSumEmbed (n := n)) :=
  fun _ _ h ↦ by simpa only [init_zeroSumEmbed] using congrArg Fin.init h
@[simp] lemma zeroSumEmbed_zero {n : ℕ} : zeroSumEmbed (0 : Fin n → ZMod 2) = 0 := by
  ext k; refine Fin.lastCases ?_ ?_ k <;> simp
lemma zeroSumEmbed_add {n : ℕ} (x y : Fin n → ZMod 2) :
    zeroSumEmbed (x + y) = zeroSumEmbed x + zeroSumEmbed y := by
  ext k; refine Fin.lastCases (by simp [sum_add_distrib]) (fun _ ↦ by simp) k
/-- Every vector in the image of `zeroSumEmbed` has zero coordinate sum in `ZMod 2`. -/
theorem sum_zeroSumEmbed {n : ℕ} (x : Fin n → ZMod 2) :
    ∑ k : Fin (n + 1), zeroSumEmbed x k = 0 := by
  rw [Fin.sum_univ_castSucc]; simp [CharTwo.add_self_eq_zero]
/-- Coordinatewise evaluation of `zeroSumEmbed (Pi.single i 1)` on `Fin (n + 1)`. -/
theorem zeroSumEmbed_single_one_apply {n : ℕ} (i : Fin n) (u : Fin (n + 1)) :
    zeroSumEmbed (Pi.single i (1 : ZMod 2)) u =
      if u.val = i.val ∨ u.val = n then 1 else 0 := by
  refine Fin.lastCases ?_ ?_ u
  · rw [zeroSumEmbed_last, Fintype.sum_pi_single']
    simp [Fin.val_last]
  · intro k
    rw [zeroSumEmbed_castSucc, Pi.single_apply]
    simp only [Fin.val_castSucc, Fin.ext_iff, k.isLt.ne, or_false]
private lemma hammingNorm_le_hammingNorm_zeroSumEmbed {n : ℕ} (x : Fin n → ZMod 2) :
    hammingNorm x ≤ hammingNorm (zeroSumEmbed x) := by
  rw [hammingNorm_zmod2_eq_sum_ite_nat, hammingNorm_zmod2_eq_sum_ite_nat, Fin.sum_univ_castSucc]
  simp
/-- The zero-sum embedding of `Pi.single i 1` has Hamming weight `2`. -/
theorem hammingNorm_zeroSumEmbed_single_one {n : ℕ} (i : Fin n) :
    hammingNorm (zeroSumEmbed (Pi.single i (1 : ZMod 2))) = 2 := by
  rw [hammingNorm_zmod2_eq_sum_ite_nat, Fin.sum_univ_castSucc, zeroSumEmbed_last,
    Fintype.sum_pi_single']
  simp only [zeroSumEmbed_castSucc, ↓reduceIte, ← hammingNorm_zmod2_eq_sum_ite_nat,
    hammingNorm_zmod2_single_one]
/-- The zero-sum embedding of `Pi.single i r` has Hamming weight at most `2`. -/
theorem hammingNorm_zeroSumEmbed_single {n : ℕ} (i : Fin n) (r : ZMod 2) :
    hammingNorm (zeroSumEmbed (Pi.single i r)) ≤ 2 := by
  rcases (by revert r; decide : r = 0 ∨ r = 1) with rfl | rfl
  · simp
  · exact (hammingNorm_zeroSumEmbed_single_one i).le
/-- The zero-sum embedding of `Pi.single i r + Pi.single j r` has Hamming weight at most `2`. -/
theorem hammingNorm_zeroSumEmbed_single_add_single {n : ℕ} (i j : Fin n) (r : ZMod 2) :
    hammingNorm (zeroSumEmbed (Pi.single i r + Pi.single j r)) ≤ 2 := by
  rcases (by revert r; decide : r = 0 ∨ r = 1) with rfl | rfl
  · simp
  · have hlast : ∑ k : Fin n,
        ((Pi.single i 1 : Fin n → ZMod 2) + (Pi.single j 1 : Fin n → ZMod 2)) k = 0 := by
      simp only [Pi.add_apply, sum_add_distrib, Fintype.sum_pi_single', CharTwo.add_self_eq_zero]
    rw [hammingNorm_zmod2_eq_sum_ite_nat, Fin.sum_univ_castSucc, zeroSumEmbed_last, hlast]
    simp only [zeroSumEmbed_castSucc, zero_ne_one, ↓reduceIte, add_zero,
      ← hammingNorm_zmod2_eq_sum_ite_nat]
    exact (TauCeti.hammingNorm_add_le _ _).trans
      (by rw [hammingNorm_zmod2_single_one, hammingNorm_zmod2_single_one])
/-- The $n \times n$ shift-register matrix $A$ over `ZMod 2`. -/
def shiftRegisterMatrix (n : ℕ) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  fun i j ↦ if i.val + 1 < n then (if j.val = i.val + 1 then 1 else 0) else 1
lemma shiftRegisterMatrix_def (n : ℕ) : shiftRegisterMatrix n =
    fun i j ↦ if i.val + 1 < n then (if j.val = i.val + 1 then 1 else 0) else 1 := rfl
@[simp, grind =] lemma shiftRegisterMatrix_apply (n : ℕ) (i j : Fin n) : shiftRegisterMatrix n i j =
    if i.val + 1 < n then (if j.val = i.val + 1 then 1 else 0) else 1 := rfl
/-- The linear shift-register operator `x ↦ shiftRegisterMatrix n *ᵥ x` on `Fin n → ZMod 2`. -/
def shiftRegisterMap {n : ℕ} (x : Fin n → ZMod 2) : Fin n → ZMod 2 := shiftRegisterMatrix n *ᵥ x
lemma shiftRegisterMap_def {n : ℕ} (x : Fin n → ZMod 2) :
    shiftRegisterMap x = shiftRegisterMatrix n *ᵥ x := rfl
lemma shiftRegisterMap_apply_of_lt {n : ℕ} (x : Fin n → ZMod 2) (i : Fin n) (hi : i.val + 1 < n) :
    shiftRegisterMap x i = x ⟨i.val + 1, hi⟩ := by
  rw [shiftRegisterMap_def, Matrix.mulVec, dotProduct, Fintype.sum_eq_single ⟨i.val + 1, hi⟩]
  · simp [hi]
  · intro j hj; simp [hi, show j.val ≠ i.val + 1 from fun h ↦ hj (Fin.ext h)]
lemma shiftRegisterMap_apply_of_eq {n : ℕ} (x : Fin n → ZMod 2) (i : Fin n) (hi : i.val + 1 = n) :
    shiftRegisterMap x i = ∑ j : Fin n, x j := by
  simp [shiftRegisterMap_def, Matrix.mulVec, dotProduct, show ¬ i.val + 1 < n by omega]
@[simp, grind =] lemma shiftRegisterMap_zero {n : ℕ} : shiftRegisterMap (0 : Fin n → ZMod 2) = 0 :=
  by simp [shiftRegisterMap_def]
lemma shiftRegisterMap_add {n : ℕ} (x y : Fin n → ZMod 2) :
    shiftRegisterMap (x + y) = shiftRegisterMap x + shiftRegisterMap y := by
  simp [shiftRegisterMap_def, Matrix.mulVec_add]
/-- Iterating `shiftRegisterMap` `t` times equals multiplication by `shiftRegisterMatrix n ^ t`. -/
theorem shiftRegisterMap_iterate_eq_pow_mulVec {n : ℕ} (t : ℕ) (x : Fin n → ZMod 2) :
    shiftRegisterMap^[t] x = (shiftRegisterMatrix n ^ t) *ᵥ x := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, shiftRegisterMap_def, Matrix.mulVec_mulVec, ← pow_succ']
/-- `zeroSumEmbed` intertwines `shiftRegisterMap` with `cyclicShiftSucc`. -/
theorem zeroSumEmbed_shiftRegisterMap {n : ℕ} (x : Fin n → ZMod 2) :
    zeroSumEmbed (shiftRegisterMap x) = cyclicShiftSucc (zeroSumEmbed x) := by
  ext k; refine Fin.lastCases ?_ ?_ k
  · rw [zeroSumEmbed_last, cyclicShiftSucc_apply]; rcases n with _ | m
    · rw [Subsingleton.elim (⟨((Fin.last 0).val + 1) % 1, Nat.mod_lt _ (Nat.succ_pos 0)⟩ : Fin 1)
        (Fin.last 0), zeroSumEmbed_last]; simp
    · have hidx : (⟨((Fin.last (m + 1)).val + 1) % (m + 1 + 1),
          Nat.mod_lt _ (Nat.succ_pos (m + 1))⟩ : Fin (m + 1 + 1)) = (0 : Fin (m + 1)).castSucc := by
        ext; simp [Fin.last]
      have hinit : ∑ j : Fin m, shiftRegisterMap x j.castSucc = ∑ j : Fin m, x j.succ :=
        sum_congr rfl fun j _ ↦ shiftRegisterMap_apply_of_lt x j.castSucc (by simp [j.isLt])
      rw [hidx, zeroSumEmbed_castSucc, Fin.sum_univ_castSucc,
        shiftRegisterMap_apply_of_eq x (Fin.last m) rfl, hinit, Fin.sum_univ_succ x, ← add_assoc,
        add_comm (∑ j : Fin m, x j.succ) (x 0), add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · intro i; rw [zeroSumEmbed_castSucc, cyclicShiftSucc_apply]
    by_cases hi : i.val + 1 < n
    · rw [shiftRegisterMap_apply_of_lt x i hi, show (⟨(i.castSucc.val + 1) % (n + 1),
          Nat.mod_lt _ (Nat.succ_pos n)⟩ : Fin (n + 1)) = (⟨i.val + 1, hi⟩ : Fin n).castSucc from
        Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : i.val + 1 < n + 1)]), zeroSumEmbed_castSucc]
    · have heq : i.val + 1 = n := by omega
      rw [shiftRegisterMap_apply_of_eq x i heq, show (⟨(i.castSucc.val + 1) % (n + 1),
          Nat.mod_lt _ (Nat.succ_pos n)⟩ : Fin (n + 1)) = Fin.last n from
        Fin.ext (by simp [heq, Nat.mod_eq_of_lt (Nat.lt_succ_self n)]), zeroSumEmbed_last]
/-- `zeroSumEmbed` intertwines `shiftRegisterMatrix n ^ t` with `cyclicShiftSucc^[t]`. -/
theorem zeroSumEmbed_pow_mulVec {n : ℕ} (t : ℕ) (x : Fin n → ZMod 2) :
    zeroSumEmbed ((shiftRegisterMatrix n ^ t) *ᵥ x) = cyclicShiftSucc^[t] (zeroSumEmbed x) := by
  rw [← shiftRegisterMap_iterate_eq_pow_mulVec]; induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      zeroSumEmbed_shiftRegisterMap, ih]
/-- Iterating `shiftRegisterMap` `n + 1` times fixes every `x : Fin n → ZMod 2`. -/
@[simp] theorem shiftRegisterMap_iterate_succ {n : ℕ} (x : Fin n → ZMod 2) :
    shiftRegisterMap^[n + 1] x = x := zeroSumEmbed_injective <| by
  rw [shiftRegisterMap_iterate_eq_pow_mulVec, zeroSumEmbed_pow_mulVec, cyclicShiftSucc_iterate_succ]
/-- The `(n + 1)`-st power of `shiftRegisterMatrix n` is the identity matrix over `ZMod 2`. -/
@[simp] theorem shiftRegisterMatrix_pow_succ_eq_one (n : ℕ) :
    shiftRegisterMatrix n ^ (n + 1) = 1 := by
  ext i j; have h := congrFun (shiftRegisterMap_iterate_succ (Pi.single j (1 : ZMod 2))) i
  rw [shiftRegisterMap_iterate_eq_pow_mulVec] at h
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply, eq_comm] using h
/-- Permutation equivalence on `Fin n → ZMod 2` induced by `shiftRegisterMap`. -/
def shiftRegisterEquiv (n : ℕ) : Equiv.Perm (Fin n → ZMod 2) :=
  ⟨shiftRegisterMap, shiftRegisterMap^[n],
    fun x ↦ by simpa only [Function.iterate_succ_apply] using shiftRegisterMap_iterate_succ x,
    fun x ↦ by simpa only [Function.iterate_succ_apply'] using shiftRegisterMap_iterate_succ x⟩
lemma shiftRegisterEquiv_def (n : ℕ) :
    (shiftRegisterEquiv n : (Fin n → ZMod 2) → (Fin n → ZMod 2)) = shiftRegisterMap := rfl
@[simp, grind =] lemma shiftRegisterEquiv_apply (n : ℕ) (x : Fin n → ZMod 2) :
    shiftRegisterEquiv n x = shiftRegisterMap x := rfl
@[simp, grind =] lemma shiftRegisterEquiv_symm_apply (n : ℕ) (x : Fin n → ZMod 2) :
    (shiftRegisterEquiv n).symm x = shiftRegisterMap^[n] x := rfl
/-- `hammingNorm ((shiftRegisterMatrix n ^ t) *ᵥ v) ≤ hammingNorm (zeroSumEmbed v)`. -/
theorem hammingNorm_pow_mulVec_le {n : ℕ} (t : ℕ) (v : Fin n → ZMod 2) :
    hammingNorm ((shiftRegisterMatrix n ^ t) *ᵥ v) ≤ hammingNorm (zeroSumEmbed v) :=
  (hammingNorm_le_hammingNorm_zeroSumEmbed _).trans_eq <|
    (congrArg hammingNorm (zeroSumEmbed_pow_mulVec t v)).trans
      (hammingNorm_cyclicShiftSucc_iterate t _)
end ShiftRegisterOperator
/-! ### 3. Transition matrices `P`, `Π`, and `Q₁ = P Π` -/
section TransitionMatrices
/-- Deterministic permutation transition matrix `Π` of `shiftRegisterMap` on `Fin n → ZMod 2`. -/
def shiftRegisterPermMatrix (n : ℕ) : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℝ :=
  fun x y ↦ if y = shiftRegisterMap x then 1 else 0
lemma shiftRegisterPermMatrix_def (n : ℕ) :
    shiftRegisterPermMatrix n = fun x y ↦ if y = shiftRegisterMap x then 1 else 0 := rfl
@[simp, grind =] lemma shiftRegisterPermMatrix_apply (n : ℕ) (x y : Fin n → ZMod 2) :
    shiftRegisterPermMatrix n x y = if y = shiftRegisterMap x then 1 else 0 := rfl
/-- Right-multiplying `M` by `shiftRegisterPermMatrix n` permutes columns via
`(shiftRegisterEquiv n).symm`. -/
theorem mul_shiftRegisterPermMatrix_apply {n : ℕ}
    (M : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℝ) (x y : Fin n → ZMod 2) :
    (M * shiftRegisterPermMatrix n) x y = M x ((shiftRegisterEquiv n).symm y) := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single ((shiftRegisterEquiv n).symm y)]
  · have hy : shiftRegisterMap ((shiftRegisterEquiv n).symm y) = y := by
      simpa only [shiftRegisterEquiv_apply] using (shiftRegisterEquiv n).apply_symm_apply y
    rw [shiftRegisterPermMatrix_apply, hy]; simp
  · intro z hz
    simp [show y ≠ shiftRegisterMap z from fun h ↦ hz <| by
      simpa only [shiftRegisterEquiv_apply] using
        ((shiftRegisterEquiv n).symm_apply_eq.mpr h).symm]
lemma mul_shiftRegisterPermMatrix_shiftRegisterMap {n : ℕ}
    (M : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℝ) (x y : Fin n → ZMod 2) :
    (M * shiftRegisterPermMatrix n) x (shiftRegisterMap y) = M x y := by
  rw [mul_shiftRegisterPermMatrix_apply]
  exact congrArg (M x) ((shiftRegisterEquiv n).symm_apply_apply y)
/-- Simple nearest-neighbor random walk transition matrix on `Fin n → ZMod 2`. -/
noncomputable def simpleHypercubeMatrix (n : ℕ) : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℝ :=
  fun x y ↦ if 0 < n then (n : ℝ)⁻¹ * ∑ i : Fin n, (if y = x + Pi.single i 1 then 1 else 0)
    else if y = x then 1 else 0
lemma simpleHypercubeMatrix_def (n : ℕ) : simpleHypercubeMatrix n = fun x y ↦
    if 0 < n then (n : ℝ)⁻¹ * ∑ i : Fin n, (if y = x + Pi.single i 1 then 1 else 0)
    else if y = x then 1 else 0 := rfl
@[simp, grind =] lemma simpleHypercubeMatrix_apply (n : ℕ) (x y : Fin n → ZMod 2) :
    simpleHypercubeMatrix n x y =
      if 0 < n then (n : ℝ)⁻¹ * ∑ i : Fin n, (if y = x + Pi.single i 1 then 1 else 0)
      else if y = x then 1 else 0 := rfl
/-- Standard `(1 / 2)`-lazy random walk `P = (simpleHypercubeMatrix n).lazyChain`. -/
noncomputable def lazyHypercubeMatrix (n : ℕ) : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℝ :=
  (simpleHypercubeMatrix n).lazyChain
lemma lazyHypercubeMatrix_def (n : ℕ) :
    lazyHypercubeMatrix n = (simpleHypercubeMatrix n).lazyChain := rfl
@[simp, grind =] lemma lazyHypercubeMatrix_apply (n : ℕ) (x y : Fin n → ZMod 2) :
    lazyHypercubeMatrix n x y =
      (1 / 2 : ℝ) * ((if x = y then 1 else 0) + simpleHypercubeMatrix n x y) := by
  rw [lazyHypercubeMatrix_def, Matrix.lazyChain_apply]
private lemma self_ne_add_single_one {n : ℕ} (x : Fin n → ZMod 2) (i : Fin n) :
    x ≠ x + Pi.single i 1 := fun h ↦ by have hi := congrFun h i; simp at hi
private lemma add_single_one_inj {n : ℕ} (x : Fin n → ZMod 2) {i j : Fin n}
    (h : x + Pi.single i 1 = x + Pi.single j 1) : i = j := by
  have hsingle : (Pi.single i 1 : Fin n → ZMod 2) = Pi.single j 1 := add_left_cancel h
  by_contra hij; have hi := congrFun hsingle i; simp [hij] at hi
/-- For `0 < n`, `lazyHypercubeMatrix n` stays at `x` with probability `1 / 2`. -/
theorem lazyHypercubeMatrix_self_of_pos {n : ℕ} (hn : 0 < n) (x : Fin n → ZMod 2) :
    lazyHypercubeMatrix n x x = 1 / 2 := by
  rw [lazyHypercubeMatrix_apply, simpleHypercubeMatrix_apply]; simp [hn, self_ne_add_single_one x]
/-- For `0 < n`, `lazyHypercubeMatrix n` flips coordinate `i` with probability `(2 * n)⁻¹`. -/
theorem lazyHypercubeMatrix_add_single_one_of_pos {n : ℕ} (hn : 0 < n) (x : Fin n → ZMod 2)
    (i : Fin n) : lazyHypercubeMatrix n x (x + Pi.single i 1) = (2 * (n : ℝ))⁻¹ := by
  rw [lazyHypercubeMatrix_apply, simpleHypercubeMatrix_apply]
  have hne : x ≠ x + Pi.single i 1 := self_ne_add_single_one x i
  have hsum : ∑ j : Fin n, (if x + Pi.single i 1 = x + Pi.single j 1 then (1 : ℝ) else 0) = 1 := by
    rw [Fintype.sum_eq_single i]; · simp
    · intro j hj
      simp [show x + Pi.single i 1 ≠ x + Pi.single j 1 from
        fun h ↦ hj (add_single_one_inj x h).symm]
  simp only [hne, hn, ↓reduceIte, zero_add, hsum, mul_one, mul_inv]; ring
private lemma sum_simpleHypercubeMatrix_mul_of_pos {n : ℕ} (hn : 0 < n) (x : Fin n → ZMod 2)
    (g : (Fin n → ZMod 2) → ℝ) :
    ∑ y, simpleHypercubeMatrix n x y * g y = (n : ℝ)⁻¹ * ∑ i : Fin n, g (x + Pi.single i 1) := by
  simp only [simpleHypercubeMatrix_apply, hn, ↓reduceIte, mul_assoc, ← mul_sum]; congr 1
  rw [sum_congr rfl fun _ _ ↦ sum_mul _ _ _, sum_comm]
  exact sum_congr rfl fun i _ ↦ by
    rw [Fintype.sum_eq_single (x + Pi.single i 1) (fun y hy ↦ by simp [hy])]; simp
/-- One-step expectation under `lazyHypercubeMatrix n` (`0 < n`) decomposed into stay and flip. -/
theorem sum_lazyHypercubeMatrix_mul_of_pos {n : ℕ} (hn : 0 < n) (x : Fin n → ZMod 2)
    (g : (Fin n → ZMod 2) → ℝ) : ∑ y, lazyHypercubeMatrix n x y * g y =
      (1 / 2 : ℝ) * g x + (2 * (n : ℝ))⁻¹ * ∑ i : Fin n, g (x + Pi.single i 1) := by
  have hstay : ∑ y : Fin n → ZMod 2, (1 / 2 : ℝ) * (if x = y then 1 else 0) * g y =
      (1 / 2 : ℝ) * g x := by
    rw [Fintype.sum_eq_single x (fun y hy ↦ by simp [hy.symm])]; simp
  calc ∑ y, lazyHypercubeMatrix n x y * g y
      = (∑ y, (1 / 2 : ℝ) * (if x = y then 1 else 0) * g y) +
          (1 / 2 : ℝ) * ∑ y, simpleHypercubeMatrix n x y * g y := by
        rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun y _ ↦ by
          rw [lazyHypercubeMatrix_apply]; ring
    _ = (1 / 2 : ℝ) * g x + (2 * (n : ℝ))⁻¹ * ∑ i : Fin n, g (x + Pi.single i 1) := by
        rw [hstay, sum_simpleHypercubeMatrix_mul_of_pos hn, mul_inv]; ring
/-- Coordinate-and-bit update expectation formula for `lazyHypercubeMatrix n` (`0 < n`). -/
theorem sum_lazyHypercubeMatrix_mul_eq_sum_bit_of_pos {n : ℕ} (hn : 0 < n) (x : Fin n → ZMod 2)
    (g : (Fin n → ZMod 2) → ℝ) : ∑ y, lazyHypercubeMatrix n x y * g y =
      (2 * (n : ℝ))⁻¹ * ∑ i : Fin n, ∑ r : ZMod 2, g (x + Pi.single i r) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have huniv : (univ : Finset (ZMod 2)) = {0, 1} := by decide
  have hbit (i : Fin n) : ∑ r : ZMod 2, g (x + Pi.single i r) = g x + g (x + Pi.single i 1) := by
    rw [huniv, sum_pair (by decide : (0 : ZMod 2) ≠ 1), Pi.single_zero, add_zero]
  simp_rw [hbit, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [sum_lazyHypercubeMatrix_mul_of_pos hn, mul_add, mul_inv]; congr 1; field_simp [hn0]
/-- Transition matrix `Q₁ = P * Π` of the randomized shift-register Markov chain. -/
noncomputable def shiftRegisterChain (n : ℕ) : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℝ :=
  lazyHypercubeMatrix n * shiftRegisterPermMatrix n
lemma shiftRegisterChain_def (n : ℕ) :
    shiftRegisterChain n = lazyHypercubeMatrix n * shiftRegisterPermMatrix n := rfl
@[simp, grind =] lemma shiftRegisterChain_apply (n : ℕ) (x y : Fin n → ZMod 2) :
    shiftRegisterChain n x y = lazyHypercubeMatrix n x ((shiftRegisterEquiv n).symm y) := by
  rw [shiftRegisterChain_def, mul_shiftRegisterPermMatrix_apply]
lemma shiftRegisterChain_shiftRegisterMap {n : ℕ} (x y : Fin n → ZMod 2) :
    shiftRegisterChain n x (shiftRegisterMap y) = lazyHypercubeMatrix n x y := by
  rw [shiftRegisterChain_def, mul_shiftRegisterPermMatrix_shiftRegisterMap]
private lemma sum_shiftRegisterChain_mul {n : ℕ} (x : Fin n → ZMod 2)
    (g : (Fin n → ZMod 2) → ℝ) : ∑ y, shiftRegisterChain n x y * g y =
      ∑ z, lazyHypercubeMatrix n x z * g (shiftRegisterMap z) :=
  (Fintype.sum_equiv (shiftRegisterEquiv n)
    (fun z ↦ lazyHypercubeMatrix n x z * g (shiftRegisterMap z))
    (fun y ↦ shiftRegisterChain n x y * g y) fun z ↦ by
      rw [shiftRegisterEquiv_apply, shiftRegisterChain_shiftRegisterMap]).symm
/-- Coordinate-and-bit update expectation formula for `shiftRegisterChain n` (`0 < n`). -/
theorem sum_shiftRegisterChain_mul_of_pos {n : ℕ} (hn : 0 < n) (x : Fin n → ZMod 2)
    (g : (Fin n → ZMod 2) → ℝ) : ∑ y, shiftRegisterChain n x y * g y =
      (2 * (n : ℝ))⁻¹ * ∑ i : Fin n, ∑ r : ZMod 2, g (shiftRegisterMap (x + Pi.single i r)) := by
  rw [sum_shiftRegisterChain_mul, sum_lazyHypercubeMatrix_mul_eq_sum_bit_of_pos hn]
/-- Stay-plus-flip expectation formula for `shiftRegisterChain n` (`0 < n`). -/
theorem sum_shiftRegisterChain_mul_eq_add_of_pos {n : ℕ} (hn : 0 < n) (x : Fin n → ZMod 2)
    (g : (Fin n → ZMod 2) → ℝ) : ∑ y, shiftRegisterChain n x y * g y =
      (1 / 2 : ℝ) * g (shiftRegisterMap x) +
        (2 * (n : ℝ))⁻¹ * ∑ i : Fin n, g (shiftRegisterMap (x + Pi.single i 1)) := by
  rw [sum_shiftRegisterChain_mul, sum_lazyHypercubeMatrix_mul_of_pos hn]
private lemma isSymm_simpleHypercubeMatrix (n : ℕ) : (simpleHypercubeMatrix n).IsSymm := by
  ext x y; simp only [Matrix.transpose_apply, simpleHypercubeMatrix_apply]
  by_cases hn : 0 < n
  · simp only [hn, ↓reduceIte]; congr 1; refine sum_congr rfl fun i _ ↦ ?_
    have hiff : x = y + Pi.single i 1 ↔ y = x + Pi.single i 1 := by
      constructor <;> intro h <;> subst h <;> ext j <;>
        simp [Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero]
    simp [hiff]
  · simp [hn, eq_comm]
/-- `simpleHypercubeMatrix n` is row-stochastic for every `n : ℕ`. -/
theorem isStochasticMatrix_simpleHypercubeMatrix (n : ℕ) :
    IsStochasticMatrix (simpleHypercubeMatrix n) := by
  rw [isStochasticMatrix_iff]; refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [simpleHypercubeMatrix_apply]; split_ifs
    · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
        (sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
    all_goals norm_num
  · by_cases hn : 0 < n
    · have h := sum_simpleHypercubeMatrix_mul_of_pos hn x (fun _ ↦ 1)
      simp only [mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
      rw [h]; exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')
    · simp [simpleHypercubeMatrix_apply, hn]
/-- `simpleHypercubeMatrix n` is reversible with respect to `uniformDist (Fin n → ZMod 2)`. -/
theorem isReversibleMeasure_simpleHypercubeMatrix (n : ℕ) :
    IsReversibleMeasure (simpleHypercubeMatrix n) (uniformDist (Fin n → ZMod 2)) :=
  (isReversibleMeasure_iff _ _).mpr fun x y ↦ by
    rw [uniformDist_apply, uniformDist_apply, (isSymm_simpleHypercubeMatrix n).apply x y]
/-- `uniformDist (Fin n → ZMod 2)` is stationary for `simpleHypercubeMatrix n`. -/
theorem isStationaryMeasure_simpleHypercubeMatrix (n : ℕ) :
    IsStationaryMeasure (simpleHypercubeMatrix n) (uniformDist (Fin n → ZMod 2)) :=
  (isReversibleMeasure_simpleHypercubeMatrix n).isStationaryMeasure
    (isStochasticMatrix_simpleHypercubeMatrix n)
/-- `lazyHypercubeMatrix n` is row-stochastic for every `n : ℕ`. -/
theorem isStochasticMatrix_lazyHypercubeMatrix (n : ℕ) :
    IsStochasticMatrix (lazyHypercubeMatrix n) :=
  lazyHypercubeMatrix_def n ▸ Matrix.isStochasticMatrix_lazyChain
    (isStochasticMatrix_simpleHypercubeMatrix n)
/-- `lazyHypercubeMatrix n` is reversible with respect to `uniformDist (Fin n → ZMod 2)`. -/
theorem isReversibleMeasure_lazyHypercubeMatrix (n : ℕ) :
    IsReversibleMeasure (lazyHypercubeMatrix n) (uniformDist (Fin n → ZMod 2)) :=
  lazyHypercubeMatrix_def n ▸ Matrix.isReversibleMeasure_lazyChain
    (isReversibleMeasure_simpleHypercubeMatrix n)
/-- `uniformDist (Fin n → ZMod 2)` is stationary for `lazyHypercubeMatrix n`. -/
theorem isStationaryMeasure_lazyHypercubeMatrix (n : ℕ) :
    IsStationaryMeasure (lazyHypercubeMatrix n) (uniformDist (Fin n → ZMod 2)) :=
  (isReversibleMeasure_lazyHypercubeMatrix n).isStationaryMeasure
    (isStochasticMatrix_lazyHypercubeMatrix n)
/-- `shiftRegisterPermMatrix n` is row-stochastic for every `n : ℕ`. -/
theorem isStochasticMatrix_shiftRegisterPermMatrix (n : ℕ) :
    IsStochasticMatrix (shiftRegisterPermMatrix n) := by
  rw [isStochasticMatrix_iff]
  exact ⟨fun x y ↦ by rw [shiftRegisterPermMatrix_apply]; split_ifs <;> norm_num,
    fun x ↦ by simp [shiftRegisterPermMatrix_apply]⟩
/-- `uniformDist (Fin n → ZMod 2)` is stationary for `shiftRegisterPermMatrix n`. -/
theorem isStationaryMeasure_shiftRegisterPermMatrix (n : ℕ) :
    IsStationaryMeasure (shiftRegisterPermMatrix n) (uniformDist (Fin n → ZMod 2)) := by
  rw [isStationaryMeasure_iff]; ext y; simp only [Matrix.vecMul, dotProduct, uniformDist_apply]
  rw [Fintype.sum_eq_single ((shiftRegisterEquiv n).symm y)]
  · have hy : shiftRegisterMap ((shiftRegisterEquiv n).symm y) = y := by
      simpa only [shiftRegisterEquiv_apply] using (shiftRegisterEquiv n).apply_symm_apply y
    rw [shiftRegisterPermMatrix_apply, hy]; simp
  · intro x hx
    simp [show y ≠ shiftRegisterMap x from fun h ↦ hx <| by
      simpa only [shiftRegisterEquiv_apply] using
        ((shiftRegisterEquiv n).symm_apply_eq.mpr h).symm]
/-- `shiftRegisterChain n` is row-stochastic for every `n : ℕ`. -/
theorem isStochasticMatrix_shiftRegisterChain (n : ℕ) : IsStochasticMatrix (shiftRegisterChain n) :=
  shiftRegisterChain_def n ▸ (isStochasticMatrix_lazyHypercubeMatrix n).mul
    (isStochasticMatrix_shiftRegisterPermMatrix n)
/-- `uniformDist (Fin n → ZMod 2)` is stationary for `shiftRegisterChain n`. -/
theorem isStationaryMeasure_shiftRegisterChain (n : ℕ) :
    IsStationaryMeasure (shiftRegisterChain n) (uniformDist (Fin n → ZMod 2)) := by
  rw [isStationaryMeasure_iff, shiftRegisterChain_def, ← Matrix.vecMul_vecMul,
    (isStationaryMeasure_iff _ _).mp (isStationaryMeasure_lazyHypercubeMatrix n),
    (isStationaryMeasure_iff _ _).mp (isStationaryMeasure_shiftRegisterPermMatrix n)]
/-- For `n ≥ 2`, `shiftRegisterChain n` is non-reversible with respect to `uniformDist`. -/
theorem not_isReversibleMeasure_shiftRegisterChain {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsReversibleMeasure (shiftRegisterChain n) (uniformDist (Fin n → ZMod 2)) := by
  rw [isReversibleMeasure_iff]; intro hrev
  have hn0 : 0 < n := by omega
  let i₀ : Fin n := ⟨0, hn0⟩; let iₙ : Fin n := ⟨n - 1, by omega⟩
  let x : Fin n → ZMod 2 := Pi.single i₀ 1; let y : Fin n → ZMod 2 := shiftRegisterMap x
  let z : Fin n → ZMod 2 := (shiftRegisterEquiv n).symm x
  have hyz : y ≠ z := fun h ↦ by
    have hmap : shiftRegisterMap^[2] x = x := by
      change shiftRegisterMap y = x; rw [← shiftRegisterEquiv_apply, h]
      exact (shiftRegisterEquiv n).apply_symm_apply x
    have hcyc := congrFun (congrArg zeroSumEmbed hmap) iₙ.castSucc
    rw [shiftRegisterMap_iterate_eq_pow_mulVec, zeroSumEmbed_pow_mulVec,
      cyclicShiftSucc_iterate_apply, zeroSumEmbed_castSucc,
      show (⟨(iₙ.castSucc.val + 2) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ : Fin (n + 1)) =
        i₀.castSucc from Fin.ext (by dsimp [i₀, iₙ]; rw [show n - 1 + 2 = n + 1 by omega,
          Nat.mod_self]), zeroSumEmbed_castSucc] at hcyc
    have hne : iₙ ≠ i₀ := fun h0 ↦ by have hv := congrArg Fin.val h0; dsimp [i₀, iₙ] at hv; omega
    simp [x, Pi.single_eq_same, Pi.single_eq_of_ne hne] at hcyc
  have hxy : shiftRegisterChain n x y = 1 / 2 := by
    dsimp [y]; rw [shiftRegisterChain_shiftRegisterMap, lazyHypercubeMatrix_self_of_pos hn0]
  have hyx_le : shiftRegisterChain n y x ≤ (2 * (n : ℝ))⁻¹ := by
    rw [shiftRegisterChain_apply]; change lazyHypercubeMatrix n y z ≤ (2 * (n : ℝ))⁻¹
    simp only [lazyHypercubeMatrix_apply, hyz, ↓reduceIte, zero_add, simpleHypercubeMatrix_apply,
      hn0]
    have hcard : ∑ j : Fin n, (if z = y + Pi.single j 1 then (1 : ℝ) else 0) ≤ 1 := by
      by_cases hex : ∃ j : Fin n, z = y + Pi.single j 1
      · obtain ⟨j₀, hj₀⟩ := hex
        rw [Fintype.sum_eq_single j₀ (fun j hj ↦ by simp [show z ≠ y + Pi.single j 1 from
          fun h ↦ hj (add_single_one_inj y (hj₀.symm.trans h)).symm])]; simp [hj₀]
      · push Not at hex; simp [hex]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcard
      (inv_nonneg.mpr (Nat.cast_nonneg n))) (by norm_num)).trans_eq (by rw [mul_inv]; ring)
  have hbal := hrev x y; rw [uniformDist_hypercube_apply, uniformDist_hypercube_apply, hxy] at hbal
  have heq : (1 / 2 : ℝ) = shiftRegisterChain n y x :=
    mul_left_cancel₀ (by positivity : ((2 : ℝ) ^ n)⁻¹ ≠ 0) hbal
  linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 4)
    (show (4 : ℝ) ≤ 2 * (n : ℝ) by exact_mod_cast (by omega : 4 ≤ 2 * n))]
end TransitionMatrices
/-! ### 4. Worst-case TV distance, strict mixing time, and window cutoff -/
section StrictMixingTime
variable {S : Type*} [Fintype S] [DecidableEq S]
/-- Strict-inequality total-variation mixing time `min {t : ℕ | P.maxTvDist π t < ε}`. -/
noncomputable def strictMixingTime (P : Matrix S S ℝ) (π : S → ℝ) (ε : ℝ) : ℕ :=
  sInf {t : ℕ | P.maxTvDist π t < ε}
lemma strictMixingTime_def (P : Matrix S S ℝ) (π : S → ℝ) (ε : ℝ) :
    strictMixingTime P π ε = sInf {t : ℕ | P.maxTvDist π t < ε} := rfl
/-- Standard `1 / 4`-threshold strict total-variation mixing time `strictMixingTime P π (1 / 4)`. -/
noncomputable def stdStrictMixingTime (P : Matrix S S ℝ) (π : S → ℝ) : ℕ :=
  strictMixingTime P π (1 / 4)
lemma stdStrictMixingTime_def (P : Matrix S S ℝ) (π : S → ℝ) :
    stdStrictMixingTime P π = strictMixingTime P π (1 / 4) := rfl
lemma strictMixingTime_le_of_lt {P : Matrix S S ℝ} {π : S → ℝ} {ε : ℝ} {t : ℕ}
    (ht : P.maxTvDist π t < ε) : strictMixingTime P π ε ≤ t := Nat.sInf_le ht
/-- Guarded attainment for `strictMixingTime` when `{t | P.maxTvDist π t < ε}` is nonempty. -/
theorem apply_strictMixingTime_lt {P : Matrix S S ℝ} {π : S → ℝ} {ε : ℝ}
    (h : ∃ t : ℕ, P.maxTvDist π t < ε) : P.maxTvDist π (strictMixingTime P π ε) < ε :=
  Nat.sInf_mem (show {t : ℕ | P.maxTvDist π t < ε}.Nonempty from h)
lemma le_of_lt_strictMixingTime {P : Matrix S S ℝ} {π : S → ℝ} {ε : ℝ} {t : ℕ}
    (ht : t < strictMixingTime P π ε) : ε ≤ P.maxTvDist π t :=
  not_lt.mp fun hlt ↦ (strictMixingTime_le_of_lt hlt).not_gt ht
/-- Under antitonicity and attainment, `strictMixingTime P π ε ≤ t ↔ P.maxTvDist π t < ε`. -/
theorem strictMixingTime_le_iff {P : Matrix S S ℝ} {π : S → ℝ} {ε : ℝ}
    (hant : Antitone (P.maxTvDist π)) (hex : ∃ s : ℕ, P.maxTvDist π s < ε) {t : ℕ} :
    strictMixingTime P π ε ≤ t ↔ P.maxTvDist π t < ε :=
  ⟨fun hle ↦ (hant hle).trans_lt (apply_strictMixingTime_lt hex), strictMixingTime_le_of_lt⟩
/-- Under attainment `< ε`, `P.mixingTime π ε ≤ strictMixingTime P π ε`. -/
theorem mixingTime_le_strictMixingTime {P : Matrix S S ℝ} {π : S → ℝ} {ε : ℝ}
    (hex : ∃ t : ℕ, P.maxTvDist π t < ε) : P.mixingTime π ε ≤ strictMixingTime P π ε :=
  P.mixingTime_le_of_le (apply_strictMixingTime_lt hex).le
/-- For `ε' < ε` and attainment `≤ ε'`, `strictMixingTime P π ε ≤ P.mixingTime π ε'`. -/
theorem strictMixingTime_le_mixingTime_of_lt {P : Matrix S S ℝ} {π : S → ℝ} {ε' ε : ℝ}
    (hε : ε' < ε) (hex : ∃ t : ℕ, P.maxTvDist π t ≤ ε') :
    strictMixingTime P π ε ≤ P.mixingTime π ε' :=
  strictMixingTime_le_of_lt ((P.maxTvDist_mixingTime_le hex).trans_lt hε)
end StrictMixingTime
section TvProfileAndCutoff
/-- Worst-case total-variation distance `d_n(t)` of `shiftRegisterChain n` to `uniformDist`. -/
noncomputable def shiftRegisterTvProfile (n t : ℕ) : ℝ :=
  (shiftRegisterChain n).maxTvDist (uniformDist (Fin n → ZMod 2)) t
lemma shiftRegisterTvProfile_def (n t : ℕ) : shiftRegisterTvProfile n t =
    (shiftRegisterChain n).maxTvDist (uniformDist (Fin n → ZMod 2)) t := rfl
/-- Point-mass maximum representation of `shiftRegisterTvProfile n t`. -/
theorem shiftRegisterTvProfile_eq_sup' (n t : ℕ) :
    shiftRegisterTvProfile n t = univ.sup' univ_nonempty fun x : Fin n → ZMod 2 ↦
      tvDistVec ((shiftRegisterChain n ^ t) x) (uniformDist (Fin n → ZMod 2)) := by
  rw [shiftRegisterTvProfile_def, Matrix.maxTvDist_eq_sup']
lemma shiftRegisterTvProfile_nonneg (n t : ℕ) : 0 ≤ shiftRegisterTvProfile n t :=
  Matrix.maxTvDist_nonneg _ _ _
lemma tvDistVec_pow_le_shiftRegisterTvProfile {n : ℕ} (t : ℕ) (x : Fin n → ZMod 2) :
    tvDistVec ((shiftRegisterChain n ^ t) x) (uniformDist (Fin n → ZMod 2)) ≤
      shiftRegisterTvProfile n t :=
  (shiftRegisterTvProfile_eq_sup' n t).symm ▸ le_sup' (f := fun y : Fin n → ZMod 2 ↦
    tvDistVec ((shiftRegisterChain n ^ t) y) (uniformDist (Fin n → ZMod 2))) (mem_univ x)
/-- For all `n, t : ℕ`, `shiftRegisterTvProfile n t ≤ 1`. -/
theorem shiftRegisterTvProfile_le_one (n t : ℕ) : shiftRegisterTvProfile n t ≤ 1 := by
  rw [shiftRegisterTvProfile_eq_sup', sup'_le_iff]; intro x _
  have hpow := (isStochasticMatrix_shiftRegisterChain n).pow t
  exact tvDistVec_le_one ⟨fun y ↦ hpow.nonneg x y, hpow.row_sum x⟩ (isProbDist_uniformDist _)
/-- For each dimension `n`, `t ↦ shiftRegisterTvProfile n t` is antitone. -/
theorem antitone_shiftRegisterTvProfile (n : ℕ) : Antitone (shiftRegisterTvProfile n) :=
  fun _ _ hst ↦ Matrix.maxTvDist_antitone (isStochasticMatrix_shiftRegisterChain n)
    (isStationaryMeasure_shiftRegisterChain n) hst
/-- At step `t = 0`, `shiftRegisterTvProfile n 0 = 1 - (2 ^ n)⁻¹`. -/
@[simp] theorem shiftRegisterTvProfile_zero (n : ℕ) :
    shiftRegisterTvProfile n 0 = 1 - ((2 : ℝ) ^ n)⁻¹ := by
  have hrow (x : Fin n → ZMod 2) : tvDistVec ((shiftRegisterChain n ^ 0) x)
      (uniformDist (Fin n → ZMod 2)) = 1 - ((2 : ℝ) ^ n)⁻¹ := by
    set p : ℝ := ((2 : ℝ) ^ n)⁻¹
    have hp1 : p ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    rw [pow_zero, tvDistVec_apply, ← add_sum_erase _ _ (mem_univ x), Matrix.one_apply_eq,
      uniformDist_hypercube_apply, abs_of_nonneg (sub_nonneg.mpr hp1),
      show ∑ y ∈ univ.erase x, |(1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℝ) x y -
        uniformDist (Fin n → ZMod 2) y| = ∑ _y ∈ univ.erase x, p from sum_congr rfl fun y hy ↦ by
        rw [Matrix.one_apply_ne (mem_erase.mp hy).1.symm, uniformDist_hypercube_apply, zero_sub,
          abs_neg, abs_of_nonneg (by positivity)],
      sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ x), card_univ, card_hypercube,
      Nat.cast_sub (Nat.one_le_pow n 2 (by decide)), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
      sub_mul, one_mul, mul_inv_cancel₀ (pow_ne_zero n (by norm_num : (2 : ℝ) ≠ 0))]; ring
  rw [shiftRegisterTvProfile_eq_sup']; simp_rw [hrow]; exact sup'_const univ_nonempty _
/-- Window-cutoff predicate for a sequence of total-variation profiles `d n : ℕ → ℝ`. -/
def HasWindowCutoff (d : ℕ → ℕ → ℝ) (t w : ℕ → ℕ) : Prop :=
  Tendsto (fun n ↦ (t n : ℝ)) atTop atTop ∧ Tendsto (fun n ↦ (w n : ℝ) / (t n : ℝ)) atTop (𝓝 0) ∧
    Filter.limsup (fun n ↦ (d n (t n + w n) : EReal)) atTop = 0 ∧
    Filter.liminf (fun n ↦ (d n (t n - w n) : EReal)) atTop = 1
lemma hasWindowCutoff_def (d : ℕ → ℕ → ℝ) (t w : ℕ → ℕ) : HasWindowCutoff d t w =
    (Tendsto (fun n ↦ (t n : ℝ)) atTop atTop ∧
      Tendsto (fun n ↦ (w n : ℝ) / (t n : ℝ)) atTop (𝓝 0) ∧
      Filter.limsup (fun n ↦ (d n (t n + w n) : EReal)) atTop = 0 ∧
      Filter.liminf (fun n ↦ (d n (t n - w n) : EReal)) atTop = 1) := rfl
@[simp, grind =] lemma hasWindowCutoff_iff (d : ℕ → ℕ → ℝ) (t w : ℕ → ℕ) :
    HasWindowCutoff d t w ↔ Tendsto (fun n ↦ (t n : ℝ)) atTop atTop ∧
      Tendsto (fun n ↦ (w n : ℝ) / (t n : ℝ)) atTop (𝓝 0) ∧
      Filter.limsup (fun n ↦ (d n (t n + w n) : EReal)) atTop = 0 ∧
      Filter.liminf (fun n ↦ (d n (t n - w n) : EReal)) atTop = 1 := Iff.rfl
private lemma ereal_limsup_eq_zero_iff_tendsto {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) :
    Filter.limsup (fun n ↦ (u n : EReal)) atTop = 0 ↔ Tendsto u atTop (𝓝 0) :=
  ⟨fun hsup ↦ EReal.tendsto_coe.mp <| tendsto_of_le_liminf_of_limsup_le
    (le_liminf_of_le (by isBoundedDefault) <|
      Eventually.of_forall fun n ↦ EReal.coe_nonneg.mpr (hu n))
    hsup.le, fun ht ↦ (EReal.tendsto_coe.mpr ht).limsup_eq⟩
private lemma ereal_liminf_eq_one_iff_tendsto {u : ℕ → ℝ} (hu : ∀ n, u n ≤ 1) :
    Filter.liminf (fun n ↦ (u n : EReal)) atTop = 1 ↔ Tendsto u atTop (𝓝 1) := by
  refine ⟨fun hinf ↦ EReal.tendsto_coe.mp ?_, fun ht ↦ ?_⟩
  · simpa using tendsto_of_le_liminf_of_limsup_le hinf.ge
      (limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n ↦ by exact_mod_cast hu n))
  · simpa using (EReal.tendsto_coe.mpr ht :
      Tendsto (fun n ↦ (u n : EReal)) atTop (𝓝 ((1 : ℝ) : EReal))).liminf_eq
/-- For `[0, 1]`-valued profiles, `HasWindowCutoff` is equivalent to real `Tendsto` limits. -/
theorem hasWindowCutoff_iff_tendsto {d : ℕ → ℕ → ℝ} (hd : ∀ n k, 0 ≤ d n k ∧ d n k ≤ 1)
    (t w : ℕ → ℕ) : HasWindowCutoff d t w ↔
      Tendsto (fun n ↦ (t n : ℝ)) atTop atTop ∧
        Tendsto (fun n ↦ (w n : ℝ) / (t n : ℝ)) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ d n (t n + w n)) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ d n (t n - w n)) atTop (𝓝 1) := by
  rw [hasWindowCutoff_iff, ereal_limsup_eq_zero_iff_tendsto (fun n ↦ (hd n (t n + w n)).1),
    ereal_liminf_eq_one_iff_tendsto (fun n ↦ (hd n (t n - w n)).2)]
lemma hasWindowCutoff_ite_le :
    HasWindowCutoff (fun n k ↦ if k ≤ n then (1 : ℝ) else 0) (fun n ↦ n) (fun _ ↦ 1) := by
  rw [hasWindowCutoff_iff_tendsto (fun n k ↦ by split_ifs <;> norm_num)]
  refine ⟨tendsto_natCast_atTop_atTop, ?_,
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨0, fun n _ ↦ by simp⟩),
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n _ ↦ by simp [Nat.sub_le n 1]⟩)⟩
  simpa only [Nat.cast_one, one_div, Function.comp_def] using
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
lemma not_hasWindowCutoff_zero (t w : ℕ → ℕ) : ¬ HasWindowCutoff (fun _ _ ↦ (0 : ℝ)) t w := by
  rw [hasWindowCutoff_iff_tendsto (fun _ _ ↦ ⟨le_rfl, zero_le_one⟩)]
  rintro ⟨_, _, _, h1⟩; exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h1)
end TvProfileAndCutoff
/-! ### 5. Driving-sequence trajectory and heterogeneous `Measure.pi` representation -/
section DrivingTrajectory
/-- Single driving step `x ↦ shiftRegisterMap (x + Pi.single u r)`. -/
def shiftRegisterStep {n : ℕ} (x : Fin n → ZMod 2) (r : ZMod 2) (u : Fin n) : Fin n → ZMod 2 :=
  shiftRegisterMap (x + Pi.single u r)
lemma shiftRegisterStep_def {n : ℕ} (x : Fin n → ZMod 2) (r : ZMod 2) (u : Fin n) :
    shiftRegisterStep x r u = shiftRegisterMap (x + Pi.single u r) := rfl
@[simp, grind =] lemma shiftRegisterStep_eq {n : ℕ} (x : Fin n → ZMod 2) (r : ZMod 2)
    (u : Fin n) : shiftRegisterStep x r u = shiftRegisterMap (x + Pi.single u r) := rfl
/-- Trajectory state in `Fin n → ZMod 2` after `t` driving steps from `x₀`. -/
def shiftRegisterTrajectory {n : ℕ} (x₀ : Fin n → ZMod 2) :
    ∀ {t : ℕ}, (Fin t → ZMod 2) → (Fin t → Fin n) → (Fin n → ZMod 2)
  | 0, _, _ => x₀
  | t + 1, r, u => shiftRegisterStep (shiftRegisterTrajectory x₀ (Fin.init r) (Fin.init u))
      (r (Fin.last t)) (u (Fin.last t))
lemma shiftRegisterTrajectory_def {n : ℕ} (x₀ : Fin n → ZMod 2) :
    shiftRegisterTrajectory (t := 0) x₀ = fun _ _ ↦ x₀ := rfl
@[simp, grind =] lemma shiftRegisterTrajectory_zero {n : ℕ} (x₀ : Fin n → ZMod 2)
    (r : Fin 0 → ZMod 2) (u : Fin 0 → Fin n) : shiftRegisterTrajectory x₀ r u = x₀ := rfl
lemma shiftRegisterTrajectory_succ {n t : ℕ} (x₀ : Fin n → ZMod 2)
    (r : Fin (t + 1) → ZMod 2) (u : Fin (t + 1) → Fin n) : shiftRegisterTrajectory x₀ r u =
    shiftRegisterStep (shiftRegisterTrajectory x₀ (Fin.init r) (Fin.init u))
      (r (Fin.last t)) (u (Fin.last t)) := rfl
@[simp] lemma shiftRegisterTrajectory_snoc {n t : ℕ} (x₀ : Fin n → ZMod 2) (r : Fin t → ZMod 2)
    (b : ZMod 2) (u : Fin t → Fin n) (i : Fin n) :
    shiftRegisterTrajectory x₀ (Fin.snoc r b) (Fin.snoc u i) =
      shiftRegisterStep (shiftRegisterTrajectory x₀ r u) b i := by
  rw [shiftRegisterTrajectory_succ, Fin.init_snoc, Fin.init_snoc, Fin.snoc_last, Fin.snoc_last]
/-- Closed-form linear expansion of `shiftRegisterTrajectory x₀ r u` over `ZMod 2`. -/
theorem shiftRegisterTrajectory_eq_add_sum {n t : ℕ} (x₀ : Fin n → ZMod 2)
    (r : Fin t → ZMod 2) (u : Fin t → Fin n) :
    shiftRegisterTrajectory x₀ r u = (shiftRegisterMatrix n ^ t) *ᵥ x₀ +
      ∑ j : Fin t, (shiftRegisterMatrix n ^ (t - j.val)) *ᵥ Pi.single (u j) (r j) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [shiftRegisterTrajectory_succ, shiftRegisterStep_def, shiftRegisterMap_def,
      ih (Fin.init r) (Fin.init u), Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      ← pow_succ', Matrix.mulVec_sum, Fin.sum_univ_castSucc, add_assoc]
    congr 2
    · refine sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mulVec_mulVec, ← pow_succ',
        show t - j.val + 1 = t + 1 - j.castSucc.val by simp only [Fin.val_castSucc]; omega]; rfl
    · simp [Fin.last]
private def snocFunEquiv (α : Type*) (t : ℕ) : ((Fin t → α) × α) ≃ (Fin (t + 1) → α) :=
  ⟨fun p ↦ Fin.snoc p.1 p.2, fun f ↦ (Fin.init f, f (Fin.last t)),
    fun p ↦ by ext <;> simp, Fin.snoc_init_self⟩
/-- Exact `t`-step expectation identity (`0 < n`) over driving sequences `(r, u)`. -/
theorem sum_shiftRegisterChain_pow_mul_of_pos {n : ℕ} (hn : 0 < n) (t : ℕ)
    (x₀ : Fin n → ZMod 2) (g : (Fin n → ZMod 2) → ℝ) :
    ∑ y : Fin n → ZMod 2, (shiftRegisterChain n ^ t) x₀ y * g y = ((2 * (n : ℝ)) ^ t)⁻¹ *
      ∑ r : Fin t → ZMod 2, ∑ u : Fin t → Fin n, g (shiftRegisterTrajectory x₀ r u) := by
  induction t generalizing g with
  | zero => simp [Matrix.one_apply]
  | succ t ih =>
    have hmul : ∑ y, (shiftRegisterChain n ^ (t + 1)) x₀ y * g y =
        ∑ z, (shiftRegisterChain n ^ t) x₀ z * ∑ y, shiftRegisterChain n z y * g y := by
      simp_rw [pow_succ, Matrix.mul_apply, sum_mul]; rw [sum_comm]
      exact sum_congr rfl fun _ _ ↦ by rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
    rw [hmul, ih (fun z ↦ ∑ y, shiftRegisterChain n z y * g y)]
    simp_rw [sum_shiftRegisterChain_mul_of_pos hn, ← mul_sum]
    rw [← mul_assoc, ← mul_inv, ← pow_succ]; congr 1
    have hswap (r₀ : Fin t → ZMod 2) : ∑ u₀ : Fin t → Fin n, ∑ i : Fin n, ∑ b : ZMod 2,
          g (shiftRegisterMap (shiftRegisterTrajectory x₀ r₀ u₀ + Pi.single i b)) =
        ∑ b : ZMod 2, ∑ u : Fin (t + 1) → Fin n,
          g (shiftRegisterTrajectory x₀ (Fin.snoc r₀ b) u) := by
      rw [sum_congr rfl fun u₀ (_ : u₀ ∈ univ) ↦ sum_comm, sum_comm]
      refine sum_congr rfl fun b _ ↦ ?_; rw [← sum_product']
      exact Fintype.sum_equiv (snocFunEquiv (Fin n) t) _ _ fun p ↦ by
        change _ = g (shiftRegisterTrajectory x₀ (Fin.snoc r₀ b) (Fin.snoc p.1 p.2))
        rw [shiftRegisterTrajectory_snoc, shiftRegisterStep_def]
    simp_rw [hswap]; rw [← sum_product']
    exact Fintype.sum_equiv (snocFunEquiv (ZMod 2) t) _ _ fun _ ↦ rfl
/-- Heterogeneous coordinate family over `Fin t ⊕ Fin t` indexing update bits and locations. -/
def DrivingCoord (n t : ℕ) : Fin t ⊕ Fin t → Type
  | Sum.inl _ => ZMod 2 | Sum.inr _ => Fin n
lemma drivingCoord_def (n t : ℕ) :
    DrivingCoord n t = fun | Sum.inl _ => ZMod 2 | Sum.inr _ => Fin n := rfl
@[simp, grind =] lemma drivingCoord_inl (n t : ℕ) (j : Fin t) :
    DrivingCoord n t (Sum.inl j) = ZMod 2 := rfl
@[simp, grind =] lemma drivingCoord_inr (n t : ℕ) (j : Fin t) :
    DrivingCoord n t (Sum.inr j) = Fin n := rfl
/-- Finite-type instance on each coordinate of `DrivingCoord n t`. -/
instance instFintypeDrivingCoord (n t : ℕ) : ∀ k : Fin t ⊕ Fin t, Fintype (DrivingCoord n t k)
  | Sum.inl _ => inferInstanceAs (Fintype (ZMod 2)) | Sum.inr _ => inferInstanceAs (Fintype (Fin n))
/-- Decidable equality on each coordinate of `DrivingCoord n t`. -/
instance instDecidableEqDrivingCoord (n t : ℕ) :
    ∀ k : Fin t ⊕ Fin t, DecidableEq (DrivingCoord n t k)
  | Sum.inl _ => inferInstanceAs (DecidableEq (ZMod 2))
  | Sum.inr _ => inferInstanceAs (DecidableEq (Fin n))
/-- Discrete measurable space (`⊤`) on each coordinate of `DrivingCoord n t`. -/
instance instMeasurableSpaceDrivingCoord (n t : ℕ) (k : Fin t ⊕ Fin t) :
    MeasurableSpace (DrivingCoord n t k) := ⊤
/-- Discrete measurable-set instance on each coordinate of `DrivingCoord n t`. -/
instance instDiscreteMeasurableSpaceDrivingCoord (n t : ℕ) (k : Fin t ⊕ Fin t) :
    DiscreteMeasurableSpace (DrivingCoord n t k) := ⟨fun _ ↦ trivial⟩
/-- Nonemptiness of `DrivingCoord n t k` when `n ≠ 0`. -/
instance instNonemptyDrivingCoord (n t : ℕ) [NeZero n] :
    ∀ k : Fin t ⊕ Fin t, Nonempty (DrivingCoord n t k)
  | Sum.inl _ => inferInstanceAs (Nonempty (ZMod 2))
  | Sum.inr _ => inferInstanceAs (Nonempty (Fin n))
lemma measurable_of_drivingCoord {n t : ℕ} {β : Type*} [MeasurableSpace β]
    (f : (∀ k : Fin t ⊕ Fin t, DrivingCoord n t k) → β) : Measurable f := measurable_of_finite f
/-- Uniform coordinate probability measure on `DrivingCoord n t k` (`[NeZero n]`). -/
noncomputable def drivingMeasure (n t : ℕ) [NeZero n] (k : Fin t ⊕ Fin t) :
    MeasureTheory.Measure (DrivingCoord n t k) :=
  (isProbDist_uniformDist (DrivingCoord n t k)).toPMF.toMeasure
lemma drivingMeasure_def (n t : ℕ) [NeZero n] (k : Fin t ⊕ Fin t) :
    drivingMeasure n t k = (isProbDist_uniformDist (DrivingCoord n t k)).toPMF.toMeasure := rfl
@[simp, grind =] lemma drivingMeasure_apply_singleton (n t : ℕ) [NeZero n] (k : Fin t ⊕ Fin t)
    (a : DrivingCoord n t k) :
    drivingMeasure n t k {a} = (Fintype.card (DrivingCoord n t k) : ℝ≥0∞)⁻¹ := by
  rw [drivingMeasure_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a),
    IsProbDist.toPMF_apply, uniformDist_apply,
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Fintype.card_pos), ENNReal.ofReal_natCast]
/-- Each coordinate measure `drivingMeasure n t k` is a probability measure. -/
instance instIsProbabilityMeasureDrivingMeasure (n t : ℕ) [NeZero n] (k : Fin t ⊕ Fin t) :
    MeasureTheory.IsProbabilityMeasure (drivingMeasure n t k) := by
  rw [drivingMeasure_def]; infer_instance
/-- Trajectory endpoint map on the heterogeneous product space `∀ k, DrivingCoord n t k`. -/
def drivingTrajectory {n t : ℕ} (x₀ : Fin n → ZMod 2)
    (ω : ∀ k : Fin t ⊕ Fin t, DrivingCoord n t k) : Fin n → ZMod 2 :=
  shiftRegisterTrajectory x₀ (fun j ↦ ω (Sum.inl j)) (fun j ↦ ω (Sum.inr j))
lemma drivingTrajectory_def {n t : ℕ} (x₀ : Fin n → ZMod 2)
    (ω : ∀ k : Fin t ⊕ Fin t, DrivingCoord n t k) : drivingTrajectory x₀ ω =
    shiftRegisterTrajectory x₀ (fun j ↦ ω (Sum.inl j)) (fun j ↦ ω (Sum.inr j)) := rfl
@[simp, grind =] lemma drivingTrajectory_zero {n : ℕ} (x₀ : Fin n → ZMod 2)
    (ω : ∀ k : Fin 0 ⊕ Fin 0, DrivingCoord n 0 k) : drivingTrajectory x₀ ω = x₀ := rfl
/-- Bochner integral against `Measure.pi (drivingMeasure n t)` equals the `t`-step expectation. -/
theorem integral_drivingMeasure {n t : ℕ} [NeZero n] (x₀ : Fin n → ZMod 2)
    (g : (Fin n → ZMod 2) → ℝ) :
    ∫ ω, g (drivingTrajectory x₀ ω) ∂MeasureTheory.Measure.pi (drivingMeasure n t) =
      ∑ y : Fin n → ZMod 2, (shiftRegisterChain n ^ t) x₀ y * g y := by
  have hmass (ω : ∀ k : Fin t ⊕ Fin t, DrivingCoord n t k) :
      ((MeasureTheory.Measure.pi (drivingMeasure n t)) {ω}).toReal = ((2 * (n : ℝ)) ^ t)⁻¹ := by
    rw [show ({ω} : Set (∀ k : Fin t ⊕ Fin t, DrivingCoord n t k)) = Set.pi Set.univ fun k ↦ {ω k}
      by ext; simp [funext_iff], Measure.pi_pi]
    simp_rw [drivingMeasure_apply_singleton]; rw [ENNReal.toReal_prod, Fintype.prod_sum_type]
    simp_rw [show ∀ j, Fintype.card (DrivingCoord n t (Sum.inl j)) = 2 from fun _ ↦ ZMod.card 2,
      show ∀ j, Fintype.card (DrivingCoord n t (Sum.inr j)) = n from fun _ ↦ Fintype.card_fin n,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_ofNat, prod_const, card_univ,
      Fintype.card_fin]
    rw [inv_pow, inv_pow, ← mul_inv, ← mul_pow]
  rw [integral_fintype Integrable.of_finite, sum_shiftRegisterChain_pow_mul_of_pos (NeZero.pos n)]
  simp_rw [Measure.real, hmass, smul_eq_mul]; rw [← mul_sum]; congr 1
  let e : (∀ k : Fin t ⊕ Fin t, DrivingCoord n t k) ≃ ((Fin t → ZMod 2) × (Fin t → Fin n)) :=
    ⟨fun ω ↦ (fun j ↦ ω (Sum.inl j), fun j ↦ ω (Sum.inr j)),
      fun p k ↦ match k with | Sum.inl j => p.1 j | Sum.inr j => p.2 j,
      fun ω ↦ by ext (j | j) <;> rfl, fun ⟨_, _⟩ ↦ rfl⟩
  rw [← sum_product']; exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
end DrivingTrajectory
end Papers.arxiv_2109_05387
