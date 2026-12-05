module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Lance Tan, Virgilio Sison,
   "Quaternions over Galois rings and their codes", arXiv:2109.00735 (v1),
   https://arxiv.org/abs/2109.00735. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2109_00735.QuaternionCodes
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Explicit Rate-$2/6$ $3$-Quasi-Cyclic Quaternion Codes (Examples 2 and 3)

This module formalizes Section 3.3, Examples 2 and 3 (Eqs. (23)–(24)) of
Pierre Lance A. Tan and Virgilio P. Sison, *Quaternions over Galois rings and their codes*
(`arXiv:2109.00735v1`), under standard Lean axioms.

## Main declarations
* `example2GeneratorMatrix`, `example2Code`, `example2_codeRate`, `example2Code_isTwoSided`,
  `example2Code_hammingMinDist`, `hammingMinDist_le_minCodeDist_f2QuaternionNormalizedWeight`,
  `example2Code_minCodeDist_normalized`, `example2Code_tauImage_hammingMinDist`,
  `example2Code_tauImage_minCodeDist_homogeneous`, `example2Code_tauImage_isTypeAlpha`:
  Example 2 over $\mathcal{H}(\mathbb{F}_2)$ (Eq. (23)).
* `example3GeneratorMatrix`, `example3LeftCode`, `example3RightCode`, `example3_codeRate`,
  `example3RightCode_isRightGeneratorMatrix`, `example3_one_add_four_quatI_eq_one`,
  `example3LeftCode_eq_example3RightCode`, `example3LeftCode_hammingMinDist`,
  `example3LeftCode_minCodeDist_normalized`,
  `zmod4HomogeneousWeight_eq_galoisRingHomogeneousWeight`,
  `isHomogeneousWeight_zmod4HomogeneousWeight`, `example3_tauImage_hammingMinDist`,
  `example3_tauImage_minCodeDist_homogeneous`, `example3_tauRightImage_hammingMinDist`,
  `example3_tauRightImage_minCodeDist_homogeneous`, `example3_tauImage_not_isTypeAlpha`,
  `counterexample_example3_compiled_claims`: Example 3 over $\mathcal{H}(\mathbb{Z}_4)$ (Eq. (24)).

## Formalization notes
* Section 3.3, Examples 2 and 3 (lines 345–367 of `main.tex`, `arXiv:2109.00735v1`).
* In Example 3 (Eq. (24)), $1 + 4i = 1$ in $\mathcal{H}(\mathbb{Z}_4)$ since
  $\mathrm{char}(\mathbb{Z}_4) = 4$ (`example3_one_add_four_quatI_eq_one`), so all entries of the
  compiled generator matrix lie in the center $\mathbb{Z}_4 \subseteq \mathcal{H}(\mathbb{Z}_4)$.
  Consequently $B = B'$ (`example3LeftCode_eq_example3RightCode`), $\tau(B) = \tau(B')$
  (`example3_tauLeftImageCode_eq_tauRightImageCode`), and $\tau(B) \le \mathbb{Z}_4^{24}$ has
  $d_{\tau(B)} = \delta = 4$ (`example3_tauImage_hammingMinDist`,
  `example3_tauImage_minCodeDist_homogeneous`, `counterexample_example3_compiled_claims`), so
  $\tau(B)$ is not Type $\alpha$ (`example3_tauImage_not_isTypeAlpha`).
-/

public section
open scoped Matrix Quaternion
open Finset
namespace Papers.arxiv_2109_00735

/-! ### Section 3.3, Example 2: Rate-$2/6$ $3$-quasi-cyclic two-sided quaternion code over
$\mathcal{H}(\mathbb{F}_2)$ -/

section Example2
/-- Multiplication in $\mathcal{H}(\mathbb{F}_2)$ is commutative because $\mathbb{F}_2$ has
characteristic $2$. -/
theorem hamilton_zmod_two_mul_comm :
    ∀ x y : HamiltonQuaternionRing (ZMod 2), x * y = y * x := by decide
/-- The $2 \times 6$ generator matrix of Example 2 over $\mathcal{H}(\mathbb{F}_2)$:
$\begin{pmatrix} 1 & 1 & i & i & 1+j & 1+j \\ i & 1+j & 1+j & 1 & 1 & i \end{pmatrix}$. -/
def example2GeneratorMatrix : Matrix (Fin 2) (Fin 6) (HamiltonQuaternionRing (ZMod 2)) :=
  !![⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1, 0, 1, 0⟩, ⟨1, 0, 1, 0⟩;
     ⟨0, 1, 0, 0⟩, ⟨1, 0, 1, 0⟩, ⟨1, 0, 1, 0⟩, ⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩]
/-- Symbolic basis-unit representation of `example2GeneratorMatrix`. -/
theorem example2GeneratorMatrix_eq : example2GeneratorMatrix =
      !![1, 1, quatI, quatI, 1 + quatJ, 1 + quatJ; quatI, 1 + quatJ, 1 + quatJ, 1, 1, quatI] := by
  rw [quatI_def, quatJ_def]; decide
/-- The left $\mathcal{H}(\mathbb{F}_2)$-linear block code $B$ of Example 2. -/
def example2Code : LeftLinearBlockCode (HamiltonQuaternionRing (ZMod 2)) 6 :=
  leftCodeOfGeneratorMatrix example2GeneratorMatrix
/-- The right $\mathcal{H}(\mathbb{F}_2)$-linear block code $B'$ of Example 2. -/
def example2RightCode : RightLinearBlockCode (HamiltonQuaternionRing (ZMod 2)) 6 :=
  rightCodeOfGeneratorMatrix example2GeneratorMatrix
/-- Because $\mathcal{H}(\mathbb{F}_2)$ is commutative, `example2Code` and `example2RightCode` have
the same underlying set of codewords. -/
theorem example2Code_eq_example2RightCode :
    (example2Code : Set (Fin 6 → HamiltonQuaternionRing (ZMod 2))) =
      (example2RightCode : Set (Fin 6 → HamiltonQuaternionRing (ZMod 2))) := by
  ext c; simp only [SetLike.mem_coe, example2Code, example2RightCode, mem_leftCodeOfGeneratorMatrix,
    mem_rightCodeOfGeneratorMatrix]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨u, ?_⟩, fun ⟨u, hu⟩ ↦ ⟨u, ?_⟩⟩
  · rw [hu]; funext j; exact Finset.sum_congr rfl fun i _ ↦ hamilton_zmod_two_mul_comm _ _
  · rw [hu]; funext j; exact Finset.sum_congr rfl fun i _ ↦ hamilton_zmod_two_mul_comm _ _
/-- `example2Code` is a two-sided linear block code over $\mathcal{H}(\mathbb{F}_2)$. -/
theorem example2Code_isTwoSided : IsTwoSidedLinearBlockCode
      (example2Code : Set (Fin 6 → HamiltonQuaternionRing (ZMod 2))) :=
  isTwoSidedLinearBlockCode_iff _ |>.mpr
    ⟨⟨example2Code, rfl⟩, ⟨example2RightCode, example2Code_eq_example2RightCode.symm⟩⟩
/-- `example2Code` is $3$-quasi-cyclic. -/
theorem example2Code_isQuasiCyclic :
    IsQuasiCyclicCode 3 (example2Code : Set (Fin 6 → HamiltonQuaternionRing (ZMod 2))) :=
  isQuasiCyclicCode_left_of_row_swap example2GeneratorMatrix (by decide) (by decide)
private theorem example2_kernel_trivial : ∀ u₀ u₁ : HamiltonQuaternionRing (ZMod 2),
      (∀ j : Fin 6, u₀ * example2GeneratorMatrix 0 j + u₁ * example2GeneratorMatrix 1 j = 0) →
      u₀ = 0 ∧ u₁ = 0 := by decide
/-- The encoding map of `example2GeneratorMatrix` is injective. -/
theorem example2_encoding_injective : Function.Injective
      (fun u : Fin 2 → HamiltonQuaternionRing (ZMod 2) ↦
        fun j : Fin 6 ↦ ∑ i : Fin 2, u i * example2GeneratorMatrix i j) := by
  intro u v huv
  have hdiff : ∀ j : Fin 6, (u 0 - v 0) * example2GeneratorMatrix 0 j +
        (u 1 - v 1) * example2GeneratorMatrix 1 j = 0 := fun j ↦ by
    have hj := congrFun huv j; simp only [Fin.sum_univ_two] at hj
    rw [sub_mul, sub_mul, sub_add_sub_comm, hj, sub_self]
  obtain ⟨h0, h1⟩ := example2_kernel_trivial (u 0 - v 0) (u 1 - v 1) hdiff; funext i; fin_cases i
  · exact sub_eq_zero.mp h0
  · exact sub_eq_zero.mp h1
/-- `example2Code` is a free left code of rank $2$ over $\mathcal{H}(\mathbb{F}_2)$. -/
theorem example2Code_isFree : IsFreeLeftCodeOfRank example2Code 2 :=
  ⟨example2GeneratorMatrix, rfl, example2_encoding_injective⟩
/-- `example2GeneratorMatrix` is a minimal left generator matrix for `example2Code`. -/
theorem example2Code_isLeftGeneratorMatrix :
    IsLeftGeneratorMatrix example2Code example2GeneratorMatrix :=
  isLeftGeneratorMatrix_of_injective rfl example2_encoding_injective
/-- `example2Code` has $16^2 = 256$ codewords. -/
theorem example2Code_natCard : Nat.card example2Code = 256 := by
  rw [example2Code, natCard_leftCode_of_injective example2_encoding_injective,
    fintype_card_quaternionRing, ZMod.card]; norm_num
/-- `(example2Code : Set _).ncard = 256`. -/
theorem example2Code_ncard :
    (example2Code : Set (Fin 6 → HamiltonQuaternionRing (ZMod 2))).ncard = 256 := by
  rw [← Nat.card_coe_set_eq]; exact example2Code_natCard
private theorem example2_hammingNorm_ge_four :
    ∀ u₀ u₁ : HamiltonQuaternionRing (ZMod 2), ¬ (u₀ = 0 ∧ u₁ = 0) → 4 ≤ hammingNorm
        (fun j : Fin 6 ↦ u₀ * example2GeneratorMatrix 0 j + u₁ * example2GeneratorMatrix 1 j) :=
  by decide
/-- Every nonzero codeword of `example2Code` has Hamming weight at least $4$. -/
theorem four_le_hammingNorm_of_mem_example2Code
    {c : Fin 6 → HamiltonQuaternionRing (ZMod 2)} (hc : c ∈ example2Code) (hne : c ≠ 0) :
    4 ≤ hammingNorm c := by
  rw [example2Code, mem_leftCodeOfGeneratorMatrix] at hc; rcases hc with ⟨u, rfl⟩
  have hnot : ¬ (u 0 = 0 ∧ u 1 = 0) := by
    rintro ⟨h0, h1⟩; apply hne; funext j; simp [Fin.sum_univ_two, h0, h1]
  simpa [Fin.sum_univ_two] using example2_hammingNorm_ge_four (u 0) (u 1) hnot
/-- Explicit weight-$4$ codeword of `example2Code` generated by $u = (1, i)$. -/
def example2WeightFourWord : Fin 6 → HamiltonQuaternionRing (ZMod 2) :=
  fun j ↦ example2GeneratorMatrix 0 j + ⟨0, 1, 0, 0⟩ * example2GeneratorMatrix 1 j
/-- `example2WeightFourWord` belongs to `example2Code`. -/
theorem example2WeightFourWord_mem : example2WeightFourWord ∈ example2Code := by
  rw [example2Code, mem_leftCodeOfGeneratorMatrix]
  exact ⟨![1, ⟨0, 1, 0, 0⟩], by funext j; simp [example2WeightFourWord, Fin.sum_univ_two]⟩
/-- `example2Code` has minimum Hamming distance $d = 4$. -/
theorem example2Code_hammingMinDist :
    (example2Code : Set (Fin 6 → HamiltonQuaternionRing (ZMod 2))).hammingMinDist = 4 :=
  hammingMinDist_eq_of_sub_mem example2Code.zero_mem (fun _ hx _ hy ↦ example2Code.sub_mem hx hy)
    (fun _ hc hne ↦ four_le_hammingNorm_of_mem_example2Code hc hne)
    example2WeightFourWord_mem (by decide) (by decide)
/-- For `example2Code`, the Singleton upper bound $6 - \log_{16}(256) + 1$ equals $5$, so $d = 4$
is one below the Singleton bound (nearly optimal). -/
theorem example2Code_singleton_bound_rhs :
    (6 : ℝ) - Real.logb (Fintype.card (HamiltonQuaternionRing (ZMod 2)) : ℝ)
      ((example2Code : Set (Fin 6 → HamiltonQuaternionRing (ZMod 2))).ncard : ℝ) + 1 = 5 := by
  rw [example2Code_ncard, fintype_card_quaternionRing, ZMod.card]
  push_cast
  have hpow : (256 : ℝ) = (16 : ℝ) ^ (2 : ℕ) := by norm_num
  have hgt : (1 : ℝ) < 16 := by norm_num
  rw [hpow, Real.logb, Real.log_pow, mul_div_cancel_right₀ _ (Real.log_pos hgt).ne']; norm_num
/-- Lower bound on `f2QuaternionNormalizedWeight` by `hammingSymbolWeight`. -/
theorem f2QuaternionNormalizedWeight_ge_hamming (x : HamiltonQuaternionRing (ZMod 2)) :
    (1 : ℝ) * hammingSymbolWeight x ≤ f2QuaternionNormalizedWeight x := by
  rw [hammingSymbolWeight_eq_ite, f2QuaternionNormalizedWeight_def]
  split_ifs <;> linarith
private theorem wordWeight_f2_example2WeightFourWord :
    wordWeight f2QuaternionNormalizedWeight example2WeightFourWord = (1 : ℝ) * (4 : ℕ) := by
  have hno : ∀ j : Fin 6, example2WeightFourWord j ≠ allOnesQuat := by
    rw [allOnesQuat_def]; decide
  have heq : wordWeight f2QuaternionNormalizedWeight example2WeightFourWord =
      (hammingNorm example2WeightFourWord : ℝ) := by
    rw [wordWeight_def, hammingNorm, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj := hno j; rw [f2QuaternionNormalizedWeight_def]; split_ifs <;> simp_all
  have hnorm : hammingNorm example2WeightFourWord = 4 := by decide
  rw [heq, hnorm]; norm_num
/-- The minimum normalized homogeneous distance of `example2Code` is $4$. -/
theorem example2Code_minCodeDist_normalized : minCodeDist f2QuaternionNormalizedWeight
      (example2Code : Set (Fin 6 → HamiltonQuaternionRing (ZMod 2))) = 4 := by
  rw [minCodeDist_eq_minCodeWeight_leftLinear,
    minCodeWeight_eq_of_ge_hamming (by norm_num) f2QuaternionNormalizedWeight_ge_hamming
      (fun _ hc hne ↦ four_le_hammingNorm_of_mem_example2Code hc hne)
      example2WeightFourWord_mem (by decide) wordWeight_f2_example2WeightFourWord]
  norm_num
private theorem example2_tauImage_hammingNorm_ge_eight :
    ∀ u₀ u₁ : HamiltonQuaternionRing (ZMod 2), ¬ (u₀ = 0 ∧ u₁ = 0) →
      8 ≤ hammingNorm (tauWordEquiv (-1) (-1) 6
        (fun j : Fin 6 ↦ u₀ * example2GeneratorMatrix 0 j + u₁ * example2GeneratorMatrix 1 j)) :=
  by decide
/-- The image code $\tau(B) \le \mathbb{F}_2^{24}$ of `example2Code` has minimum Hamming distance
$d_{\tau(B)} = 8$. -/
theorem example2Code_tauImage_hammingMinDist :
    (tauLeftImageCode example2Code : Set (Fin 24 → ZMod 2)).hammingMinDist = 8 :=
  hammingMinDist_eq_of_sub_mem (tauLeftImageCode example2Code).zero_mem
    (fun _ hx _ hy ↦ (tauLeftImageCode example2Code).sub_mem hx hy) (fun w hw hne ↦ by
      rw [coe_tauLeftImageCode] at hw; rcases hw with ⟨c, hc, rfl⟩
      rw [SetLike.mem_coe, example2Code, mem_leftCodeOfGeneratorMatrix] at hc
      rcases hc with ⟨u, rfl⟩
      have hnot : ¬ (u 0 = 0 ∧ u 1 = 0) := by
        rintro ⟨h0, h1⟩; apply hne
        have hc0 : (fun j ↦ ∑ i : Fin 2, u i * example2GeneratorMatrix i j) = 0 := by
          funext j; simp [Fin.sum_univ_two, h0, h1]
        rw [hc0, map_zero]
      simpa [Fin.sum_univ_two] using example2_tauImage_hammingNorm_ge_eight (u 0) (u 1) hnot)
    (by rw [coe_tauLeftImageCode]; exact ⟨example2WeightFourWord, example2WeightFourWord_mem, rfl⟩)
    (by decide) (by decide)
/-- The code rate of `example2Code` is $2/6 = 1/3$. -/
theorem example2_codeRate : codeRate 2 6 = 1 / 3 := by rw [codeRate_def]; norm_num
/-- Over $\mathcal{H}(\mathbb{F}_2)$, the minimum normalized homogeneous distance of any code $C$ is
at least its minimum Hamming distance because the two weights differ only at $1 + i + j + k$. -/
theorem hammingMinDist_le_minCodeDist_f2QuaternionNormalizedWeight {n : ℕ}
    (C : Set (Fin n → HamiltonQuaternionRing (ZMod 2))) :
    (C.hammingMinDist : ℝ) ≤ minCodeDist f2QuaternionNormalizedWeight C := by
  rcases C.subsingleton_or_nontrivial with hs | hC
  · have hemp : {d : ℝ | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧
        wordDist f2QuaternionNormalizedWeight x y = d} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨x, hx, y, hy, hxy, _⟩ ↦ hxy (hs hx hy)
    rw [Set.hammingMinDist_eq_zero_of_subsingleton hs, Nat.cast_zero, minCodeDist_def, hemp,
      Real.sInf_empty]
  · obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩ := hC
    rw [minCodeDist_def]
    refine le_csInf ⟨wordDist f2QuaternionNormalizedWeight x₀ y₀, x₀, hx₀, y₀, hy₀, hxy₀, rfl⟩ ?_
    rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
    have hle : (C.hammingMinDist : ℝ) ≤ (hammingDist x y : ℝ) :=
      Nat.cast_le.mpr (Set.hammingMinDist_le hx hy hxy)
    have hdist_eq : hammingNorm (x - y) = hammingDist x y := by
      simp only [hammingNorm, hammingDist, Pi.sub_apply, sub_ne_zero]
    have hwt : (hammingDist x y : ℝ) ≤ wordDist f2QuaternionNormalizedWeight x y := by
      rw [wordDist_def, ← hdist_eq, ← wordWeight_hammingSymbolWeight, wordWeight_def,
        wordWeight_def]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simpa only [one_mul] using f2QuaternionNormalizedWeight_ge_hamming ((x - y) i)
    exact le_trans hle hwt
/-- The image code $\tau(B) \le \mathbb{F}_2^{24}$ of `example2Code` has minimum homogeneous
distance $\delta = 8$ (matching its minimum Hamming distance $d_{\tau(B)} = 8$). -/
theorem example2Code_tauImage_minCodeDist_homogeneous {h : Polynomial (ZMod (2 ^ 1))}
    (hh : IsBasicIrreducible 1 h) :
    minCodeDist
      (fun x : ZMod 2 ↦ galoisRingHomogeneousWeight hh ((galoisRingEquivZMod hh).symm x))
      (tauLeftImageCode example2Code : Set (Fin 24 → ZMod 2)) = 8 := by
  have hw : (fun x : ZMod 2 ↦
      galoisRingHomogeneousWeight hh ((galoisRingEquivZMod hh).symm x)) =
      hammingSymbolWeight := by
    funext x
    rw [galoisRingHomogeneousWeight_r_eq_one hh rfl, hammingSymbolWeight_eq_ite]
    have hz : (galoisRingEquivZMod hh).symm x = 0 ↔ x = 0 :=
      map_eq_zero_iff _ (galoisRingEquivZMod hh).symm.injective
    split_ifs with h1 h2 h2
    · rfl
    · exact (h2 (hz.mp h1)).elim
    · exact (h1 (hz.mpr h2)).elim
    · rfl
  rw [hw, minCodeDist_hammingSymbolWeight, example2Code_tauImage_hammingMinDist]
  norm_num
/-- Transported to $GR(2, 1)^{24}$, the image code $\tau(B)$ of `example2Code` is Type $\alpha$. -/
theorem example2Code_tauImage_isTypeAlpha {h : Polynomial (ZMod (2 ^ 1))}
    (hh : IsBasicIrreducible 1 h) [DecidableEq (GaloisRing h)] :
    IsTypeAlphaImageCode (n := 6) hh
      ((fun w i ↦ (galoisRingEquivZMod hh).symm (w i)) ''
        (tauLeftImageCode example2Code : Set (Fin 24 → ZMod 2))) :=
  isTypeAlphaImageCode_of_r_eq_one hh rfl _
end Example2

/-! ### Section 3.3, Example 3: Rate-$2/6$ $3$-quasi-cyclic quaternion code over
$\mathcal{H}(\mathbb{Z}_4)$ -/

section Example3
/-- In $\mathcal{H}(\mathbb{Z}_4)$, $1 + 4i = 1$ since $4 = 0$ in $\mathbb{Z}_4$. -/
theorem example3_one_add_four_quatI_eq_one :
    (1 + 4 * quatI : HamiltonQuaternionRing (ZMod 4)) = 1 := by rw [quatI_def]; decide
/-- The $2 \times 6$ generator matrix of Example 3 over $\mathcal{H}(\mathbb{Z}_4)$:
$\begin{pmatrix} 1 & 1 & 2 & 2 & 1+4i & 1+4i \\ 2 & 1+4i & 1+4i & 1 & 1 & 2 \end{pmatrix}$. -/
def example3GeneratorMatrix : Matrix (Fin 2) (Fin 6) (HamiltonQuaternionRing (ZMod 4)) :=
  !![⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨2, 0, 0, 0⟩, ⟨2, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩;
     ⟨2, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨2, 0, 0, 0⟩]
/-- Symbolic representation of `example3GeneratorMatrix` with entry $1 + 4i$. -/
theorem example3GeneratorMatrix_eq : example3GeneratorMatrix =
      !![1, 1, 2, 2, 1 + 4 * quatI, 1 + 4 * quatI; 2, 1 + 4 * quatI, 1 + 4 * quatI, 1, 1, 2] := by
  rw [example3_one_add_four_quatI_eq_one]; decide
/-- The scalar $2 \times 6$ matrix over $\mathbb{Z}_4$ whose image under
`algebraMap (ZMod 4) (HamiltonQuaternionRing (ZMod 4))` equals `example3GeneratorMatrix`. -/
def example3ScalarMatrix : Matrix (Fin 2) (Fin 6) (ZMod 4) := !![1, 1, 2, 2, 1, 1; 2, 1, 1, 1, 1, 2]
/-- Every entry of `example3GeneratorMatrix` is the scalar image of `example3ScalarMatrix` in the
center $\mathbb{Z}_4 \subseteq \mathcal{H}(\mathbb{Z}_4)$. -/
theorem example3GeneratorMatrix_eq_algebraMap (i : Fin 2) (j : Fin 6) :
    example3GeneratorMatrix i j =
      algebraMap (ZMod 4) (HamiltonQuaternionRing (ZMod 4)) (example3ScalarMatrix i j) := by
  fin_cases i <;> fin_cases j <;> decide
/-- The left $\mathcal{H}(\mathbb{Z}_4)$-linear block code $B$ of Example 3. -/
def example3LeftCode : LeftLinearBlockCode (HamiltonQuaternionRing (ZMod 4)) 6 :=
  leftCodeOfGeneratorMatrix example3GeneratorMatrix
/-- The right $\mathcal{H}(\mathbb{Z}_4)$-linear block code $B'$ of Example 3. -/
def example3RightCode : RightLinearBlockCode (HamiltonQuaternionRing (ZMod 4)) 6 :=
  rightCodeOfGeneratorMatrix example3GeneratorMatrix
/-- Because all entries of `example3GeneratorMatrix` lie in the center
$\mathbb{Z}_4 \subseteq \mathcal{H}(\mathbb{Z}_4)$, `example3LeftCode` and `example3RightCode`
coincide. -/
theorem example3LeftCode_eq_example3RightCode :
    (example3LeftCode : Set (Fin 6 → HamiltonQuaternionRing (ZMod 4))) =
      (example3RightCode : Set (Fin 6 → HamiltonQuaternionRing (ZMod 4))) := by
  ext c
  simp only [SetLike.mem_coe, example3LeftCode, example3RightCode, mem_leftCodeOfGeneratorMatrix,
    mem_rightCodeOfGeneratorMatrix]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨u, ?_⟩, fun ⟨u, hu⟩ ↦ ⟨u, ?_⟩⟩
  · rw [hu]; funext j; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [example3GeneratorMatrix_eq_algebraMap, Algebra.commutes]
  · rw [hu]; funext j; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [example3GeneratorMatrix_eq_algebraMap, Algebra.commutes]
/-- The image codes $\tau(B)$ and $\tau(B')$ of Example 3 over $\mathbb{Z}_4$ coincide. -/
theorem example3_tauLeftImageCode_eq_tauRightImageCode :
    tauLeftImageCode example3LeftCode = tauRightImageCode example3RightCode := by
  ext w; change w ∈ (tauLeftImageCode example3LeftCode : Set (Fin 24 → ZMod 4)) ↔
    w ∈ (tauRightImageCode example3RightCode : Set (Fin 24 → ZMod 4))
  rw [coe_tauLeftImageCode, coe_tauRightImageCode, example3LeftCode_eq_example3RightCode]
/-- `example3LeftCode` is $3$-quasi-cyclic. -/
theorem example3LeftCode_isQuasiCyclic :
    IsQuasiCyclicCode 3 (example3LeftCode : Set (Fin 6 → HamiltonQuaternionRing (ZMod 4))) :=
  isQuasiCyclicCode_left_of_row_swap example3GeneratorMatrix (by decide) (by decide)
/-- `example3RightCode` is $3$-quasi-cyclic. -/
theorem example3RightCode_isQuasiCyclic :
    IsQuasiCyclicCode 3 (example3RightCode : Set (Fin 6 → HamiltonQuaternionRing (ZMod 4))) :=
  isQuasiCyclicCode_right_of_row_swap example3GeneratorMatrix (by decide) (by decide)
private theorem example3_scalar_kernel_trivial : ∀ a₀ a₁ : ZMod 4,
      (∀ t : Fin 6, a₀ * example3ScalarMatrix 0 t + a₁ * example3ScalarMatrix 1 t = 0) →
      a₀ = 0 ∧ a₁ = 0 := by decide
private theorem example3_scalar_component (u : Fin 2 → HamiltonQuaternionRing (ZMod 4))
    (t : Fin 6) (k : Fin 4) :
    tauEquiv (-1) (-1) (∑ i : Fin 2, u i * example3GeneratorMatrix i t) k =
      tauEquiv (-1) (-1) (u 0) k * example3ScalarMatrix 0 t +
        tauEquiv (-1) (-1) (u 1) k * example3ScalarMatrix 1 t := by
  rw [Fin.sum_univ_two, example3GeneratorMatrix_eq_algebraMap,
    example3GeneratorMatrix_eq_algebraMap, ← Algebra.commutes, ← Algebra.commutes,
    ← Algebra.smul_def, ← Algebra.smul_def, map_add, map_smul, map_smul,
    Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    mul_comm _ (example3ScalarMatrix 0 t), mul_comm _ (example3ScalarMatrix 1 t)]
/-- The left encoding map of `example3GeneratorMatrix` is injective. -/
theorem example3_leftEncoding_injective : Function.Injective
      (fun u : Fin 2 → HamiltonQuaternionRing (ZMod 4) ↦
        fun j : Fin 6 ↦ ∑ i : Fin 2, u i * example3GeneratorMatrix i j) := by
  intro u v huv; funext i; apply (tauEquiv (-1) (-1)).injective; funext k
  have hdiff : ∀ t : Fin 6, (tauEquiv (-1) (-1) (u 0 - v 0) k) * example3ScalarMatrix 0 t +
        (tauEquiv (-1) (-1) (u 1 - v 1) k) * example3ScalarMatrix 1 t = 0 := fun t ↦ by
    have ht := congrArg (fun q ↦ tauEquiv (-1) (-1) q k) (congrFun huv t)
    have h1 := example3_scalar_component u t k; have h2 := example3_scalar_component v t k
    simp only [map_sub, Pi.sub_apply]; linear_combination ht - h1 + h2
  obtain ⟨h0, h1⟩ := example3_scalar_kernel_trivial _ _ hdiff
  simp only [map_sub, Pi.sub_apply] at h0 h1; fin_cases i
  · exact sub_eq_zero.mp h0
  · exact sub_eq_zero.mp h1
/-- The right encoding map of `example3GeneratorMatrix` is injective. -/
theorem example3_rightEncoding_injective : Function.Injective
      (fun u : Fin 2 → HamiltonQuaternionRing (ZMod 4) ↦
        fun j : Fin 6 ↦ ∑ i : Fin 2, example3GeneratorMatrix i j * u i) := by
  have heq : (fun u : Fin 2 → HamiltonQuaternionRing (ZMod 4) ↦
        fun j : Fin 6 ↦ ∑ i : Fin 2, example3GeneratorMatrix i j * u i) =
      (fun u : Fin 2 → HamiltonQuaternionRing (ZMod 4) ↦
        fun j : Fin 6 ↦ ∑ i : Fin 2, u i * example3GeneratorMatrix i j) := by
    funext u j; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [example3GeneratorMatrix_eq_algebraMap, Algebra.commutes]
  rw [heq]; exact example3_leftEncoding_injective
/-- `example3LeftCode` is a free left code of rank $2$ over $\mathcal{H}(\mathbb{Z}_4)$. -/
theorem example3LeftCode_isFree : IsFreeLeftCodeOfRank example3LeftCode 2 :=
  ⟨example3GeneratorMatrix, rfl, example3_leftEncoding_injective⟩
/-- `example3RightCode` is a free right code of rank $2$ over $\mathcal{H}(\mathbb{Z}_4)$. -/
theorem example3RightCode_isFree : IsFreeRightCodeOfRank example3RightCode 2 :=
  ⟨example3GeneratorMatrix, rfl, example3_rightEncoding_injective⟩
/-- `example3GeneratorMatrix` is a minimal left generator matrix for `example3LeftCode`. -/
theorem example3LeftCode_isLeftGeneratorMatrix :
    IsLeftGeneratorMatrix example3LeftCode example3GeneratorMatrix := by
  have : Fact (1 < 4) := ⟨by decide⟩
  exact isLeftGeneratorMatrix_of_injective rfl example3_leftEncoding_injective
/-- `example3LeftCode` has $256^2 = 65536$ codewords. -/
theorem example3LeftCode_natCard : Nat.card example3LeftCode = 65536 := by
  rw [example3LeftCode, natCard_leftCode_of_injective example3_leftEncoding_injective,
    fintype_card_quaternionRing, ZMod.card]; norm_num
/-- `(example3LeftCode : Set _).ncard = 65536`. -/
theorem example3LeftCode_ncard :
    (example3LeftCode : Set (Fin 6 → HamiltonQuaternionRing (ZMod 4))).ncard = 65536 := by
  rw [← Nat.card_coe_set_eq]; exact example3LeftCode_natCard
/-- `example3RightCode` has $256^2 = 65536$ codewords. -/
theorem example3RightCode_natCard : Nat.card example3RightCode = 65536 := by
  rw [example3RightCode, natCard_rightCode_of_injective example3_rightEncoding_injective,
    fintype_card_quaternionRing, ZMod.card]; norm_num
/-- For `example3LeftCode`, the Singleton upper bound $6 - \log_{256}(65536) + 1$ equals $5$, so
$d = 4$ is one below the Singleton bound (nearly optimal). -/
theorem example3LeftCode_singleton_bound_rhs :
    (6 : ℝ) - Real.logb (Fintype.card (HamiltonQuaternionRing (ZMod 4)) : ℝ)
      ((example3LeftCode : Set (Fin 6 → HamiltonQuaternionRing (ZMod 4))).ncard : ℝ) + 1 = 5 := by
  rw [example3LeftCode_ncard, fintype_card_quaternionRing, ZMod.card]
  push_cast
  have hpow : (65536 : ℝ) = (256 : ℝ) ^ (2 : ℕ) := by norm_num
  have hgt : (1 : ℝ) < 256 := by norm_num
  rw [hpow, Real.logb, Real.log_pow, mul_div_cancel_right₀ _ (Real.log_pos hgt).ne']; norm_num
private theorem example3_scalar_weight_ge_four : ∀ a₀ a₁ : ZMod 4, ¬ (a₀ = 0 ∧ a₁ = 0) →
      4 ≤ ∑ t : Fin 6,
        if a₀ * example3ScalarMatrix 0 t + a₁ * example3ScalarMatrix 1 t ≠ 0 then 1 else 0 :=
  by decide
/-- Every nonzero codeword of `example3LeftCode` has Hamming weight at least $4$. -/
theorem four_le_hammingNorm_of_mem_example3LeftCode
    {c : Fin 6 → HamiltonQuaternionRing (ZMod 4)} (hc : c ∈ example3LeftCode) (hne : c ≠ 0) :
    4 ≤ hammingNorm c := by
  rw [example3LeftCode, mem_leftCodeOfGeneratorMatrix] at hc; rcases hc with ⟨u, rfl⟩
  have hex : ∃ k : Fin 4, ¬ (tauEquiv (-1) (-1) (u 0) k = 0 ∧ tauEquiv (-1) (-1) (u 1) k = 0) := by
    by_contra hall; push Not at hall; apply hne
    have hu0 : u 0 = 0 := (tauEquiv (-1) (-1)).map_eq_zero_iff.mp (by funext k; exact (hall k).1)
    have hu1 : u 1 = 0 := (tauEquiv (-1) (-1)).map_eq_zero_iff.mp (by funext k; exact (hall k).2)
    funext j; simp [Fin.sum_univ_two, hu0, hu1]
  rcases hex with ⟨k, hk⟩
  calc 4 ≤ ∑ t : Fin 6, if tauEquiv (-1) (-1) (u 0) k * example3ScalarMatrix 0 t +
           tauEquiv (-1) (-1) (u 1) k * example3ScalarMatrix 1 t ≠ 0 then 1 else 0 :=
      example3_scalar_weight_ge_four _ _ hk
    _ ≤ ∑ t : Fin 6, if (∑ i : Fin 2, u i * example3GeneratorMatrix i t) ≠ 0 then 1 else 0 := by
      refine Finset.sum_le_sum fun t _ ↦ ?_
      by_cases hsum : ∑ i : Fin 2, u i * example3GeneratorMatrix i t = 0
      · have hcomp : tauEquiv (-1) (-1) (u 0) k * example3ScalarMatrix 0 t +
            tauEquiv (-1) (-1) (u 1) k * example3ScalarMatrix 1 t = 0 := by
          rw [← example3_scalar_component u t k, hsum, map_zero, Pi.zero_apply]
        simp [hsum, hcomp]
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hsum).elim]; split_ifs <;> omega
    _ = hammingNorm (fun j ↦ ∑ i : Fin 2, u i * example3GeneratorMatrix i j) := by
      rw [hammingNorm, Finset.card_filter]
/-- Explicit weight-$4$ codeword $(3, 0, 1, 1, 0, 3) \in \mathcal{H}(\mathbb{Z}_4)^6$ of
`example3LeftCode` and `example3RightCode` generated by $u = (1, 3)$. -/
def example3WeightFourWord : Fin 6 → HamiltonQuaternionRing (ZMod 4) :=
  fun j ↦ example3GeneratorMatrix 0 j + ⟨3, 0, 0, 0⟩ * example3GeneratorMatrix 1 j
/-- `example3WeightFourWord` belongs to `example3LeftCode`. -/
theorem example3WeightFourWord_mem_left : example3WeightFourWord ∈ example3LeftCode := by
  rw [example3LeftCode, mem_leftCodeOfGeneratorMatrix]
  exact ⟨![1, ⟨3, 0, 0, 0⟩], by funext j; simp [example3WeightFourWord, Fin.sum_univ_two]⟩
/-- `example3WeightFourWord` belongs to `example3RightCode`. -/
theorem example3WeightFourWord_mem_right : example3WeightFourWord ∈ example3RightCode := by
  change example3WeightFourWord ∈ (example3RightCode : Set _)
  rw [← example3LeftCode_eq_example3RightCode]; exact example3WeightFourWord_mem_left
/-- The Hamming weight of `example3WeightFourWord` is $4$. -/
theorem hammingNorm_example3WeightFourWord : hammingNorm example3WeightFourWord = 4 := by decide
/-- `example3LeftCode` has minimum Hamming distance $d = 4$. -/
theorem example3LeftCode_hammingMinDist :
    (example3LeftCode : Set (Fin 6 → HamiltonQuaternionRing (ZMod 4))).hammingMinDist = 4 :=
  hammingMinDist_eq_of_sub_mem example3LeftCode.zero_mem
    (fun _ hx _ hy ↦ example3LeftCode.sub_mem hx hy)
    (fun _ hc hne ↦ four_le_hammingNorm_of_mem_example3LeftCode hc hne)
    example3WeightFourWord_mem_left (by decide) hammingNorm_example3WeightFourWord
/-- `example3RightCode` has minimum Hamming distance $d = 4$. -/
theorem example3RightCode_hammingMinDist :
    (example3RightCode : Set (Fin 6 → HamiltonQuaternionRing (ZMod 4))).hammingMinDist = 4 := by
  rw [← example3LeftCode_eq_example3RightCode, example3LeftCode_hammingMinDist]
/-- The normalized homogeneous weight on $\mathcal{H}(\mathbb{Z}_4)$, taking value $0$ at $0$,
$2$ at $2 + 2i + 2j + 2k = \langle 2, 2, 2, 2 \rangle$, and $1$ at all other nonzero elements. -/
noncomputable def zmod4QuaternionNormalizedWeight (x : HamiltonQuaternionRing (ZMod 4)) : ℝ :=
  if x = 0 then 0 else if x = ⟨2, 2, 2, 2⟩ then 2 else 1
/-- `zmod4QuaternionNormalizedWeight` coincides with `zmodTwoPowQuaternionNormalizedWeight 2`
from Theorem 3.10 / Corollary 3.12. -/
theorem zmod4QuaternionNormalizedWeight_eq :
    zmod4QuaternionNormalizedWeight = zmodTwoPowQuaternionNormalizedWeight 2 := by
  ext x
  rw [zmodTwoPowQuaternionNormalizedWeight_def]
  dsimp [zmod4QuaternionNormalizedWeight]
  have hmin : zmodTwoPowMinQuat 2 = ⟨2, 2, 2, 2⟩ := by decide
  rw [hmin]
  split_ifs <;> rfl
/-- Lower bound on `zmod4QuaternionNormalizedWeight` by `hammingSymbolWeight`. -/
theorem zmod4QuaternionNormalizedWeight_ge_hamming (x : HamiltonQuaternionRing (ZMod 4)) :
    (1 : ℝ) * hammingSymbolWeight x ≤ zmod4QuaternionNormalizedWeight x := by
  rw [hammingSymbolWeight_eq_ite]; dsimp [zmod4QuaternionNormalizedWeight]; split_ifs <;> linarith
private theorem wordWeight_zmod4_example3WeightFourWord :
    wordWeight zmod4QuaternionNormalizedWeight example3WeightFourWord = (1 : ℝ) * (4 : ℕ) := by
  have hno : ∀ j : Fin 6, example3WeightFourWord j ≠ ⟨2, 2, 2, 2⟩ := by decide
  have heq : wordWeight zmod4QuaternionNormalizedWeight example3WeightFourWord =
      (hammingNorm example3WeightFourWord : ℝ) := by
    rw [wordWeight_def, hammingNorm, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj := hno j; dsimp [zmod4QuaternionNormalizedWeight]; split_ifs <;> simp_all
  have hnorm : hammingNorm example3WeightFourWord = 4 := by decide
  rw [heq, hnorm]; norm_num
/-- The minimum normalized homogeneous distance of `example3LeftCode` is $4$. -/
theorem example3LeftCode_minCodeDist_normalized : minCodeDist zmod4QuaternionNormalizedWeight
      (example3LeftCode : Set (Fin 6 → HamiltonQuaternionRing (ZMod 4))) = 4 := by
  rw [minCodeDist_eq_minCodeWeight_leftLinear,
    minCodeWeight_eq_of_ge_hamming (by norm_num) zmod4QuaternionNormalizedWeight_ge_hamming
      (fun _ hc hne ↦ four_le_hammingNorm_of_mem_example3LeftCode hc hne)
      example3WeightFourWord_mem_left (by decide) wordWeight_zmod4_example3WeightFourWord]
  norm_num
/-- The minimum normalized homogeneous distance of `example3RightCode` is $4$. -/
theorem example3RightCode_minCodeDist_normalized : minCodeDist zmod4QuaternionNormalizedWeight
      (example3RightCode : Set (Fin 6 → HamiltonQuaternionRing (ZMod 4))) = 4 := by
  rw [← example3LeftCode_eq_example3RightCode, example3LeftCode_minCodeDist_normalized]
private theorem four_le_hammingNorm_tauImage_example3 {w : Fin 24 → ZMod 4}
    (hw : w ∈ (tauLeftImageCode example3LeftCode : Set (Fin 24 → ZMod 4))) (hne : w ≠ 0) :
    4 ≤ hammingNorm w := by
  rw [coe_tauLeftImageCode] at hw; rcases hw with ⟨c, hc, rfl⟩
  have hc_ne : c ≠ 0 := by rintro rfl; exact hne (map_zero _)
  have hle : hammingNorm c ≤ hammingNorm (tauWordEquiv (-1) (-1) 6 c) := by
    rw [hammingNorm, Finset.card_filter, hammingNorm_tauWordEquiv]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    by_cases hct : c t = 0
    · simp [hct]
    · have hne_c : (c t).re ≠ 0 ∨ (c t).imI ≠ 0 ∨ (c t).imJ ≠ 0 ∨ (c t).imK ≠ 0 := by
        by_contra hall; push Not at hall; apply hct
        ext <;> simp [hall.1, hall.2.1, hall.2.2.1, hall.2.2.2]
      rcases hne_c with h1 | h2 | h3 | h4
      · simp [hct, h1]; omega
      · simp [hct, h2]; omega
      · simp [hct, h3]; omega
      · simp [hct, h4]
  exact le_trans (four_le_hammingNorm_of_mem_example3LeftCode hc hc_ne) hle
/-- The image code $\tau(B) \le \mathbb{Z}_4^{24}$ of `example3LeftCode` has minimum Hamming
distance $d_{\tau(B)} = 4$ (attained by $\tau(\text{example3WeightFourWord})$). -/
theorem example3_tauImage_hammingMinDist :
    (tauLeftImageCode example3LeftCode : Set (Fin 24 → ZMod 4)).hammingMinDist = 4 :=
  hammingMinDist_eq_of_sub_mem (tauLeftImageCode example3LeftCode).zero_mem
    (fun _ hx _ hy ↦ (tauLeftImageCode example3LeftCode).sub_mem hx hy)
    (fun _ hw hne ↦ four_le_hammingNorm_tauImage_example3 hw hne) (by
      rw [coe_tauLeftImageCode]
      exact ⟨example3WeightFourWord, example3WeightFourWord_mem_left, rfl⟩) (by decide) (by decide)
/-- The Lee / homogeneous weight on $\mathbb{Z}_4$, taking value $0$ at $0$, $2$ at $2$, and $1$ at
the units $1$ and $3$. -/
noncomputable def zmod4HomogeneousWeight (x : ZMod 4) : ℝ :=
  if x = 0 then 0 else if x = 2 then 2 else 1
/-- Lower bound on `zmod4HomogeneousWeight` by `hammingSymbolWeight`. -/
theorem zmod4HomogeneousWeight_ge_hamming (x : ZMod 4) :
    (1 : ℝ) * hammingSymbolWeight x ≤ zmod4HomogeneousWeight x := by
  rw [hammingSymbolWeight_eq_ite]; dsimp [zmod4HomogeneousWeight]; split_ifs <;> linarith
private theorem wordWeight_zmod4_tauImage_example3WeightFourWord :
    wordWeight zmod4HomogeneousWeight (tauWordEquiv (-1) (-1) 6 example3WeightFourWord) =
      (1 : ℝ) * (4 : ℕ) := by
  let w4 := tauWordEquiv (-1) (-1) 6 example3WeightFourWord
  have hno2 : ∀ i : Fin 24, w4 i ≠ 2 := by decide
  have heq : wordWeight zmod4HomogeneousWeight w4 = (hammingNorm w4 : ℝ) := by
    rw [wordWeight_def, hammingNorm, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi2 := hno2 i; dsimp [zmod4HomogeneousWeight]; split_ifs <;> simp_all
  have hnorm4 : hammingNorm w4 = 4 := by decide
  rw [heq, hnorm4]; norm_num
/-- The image code $\tau(B) \le \mathbb{Z}_4^{24}$ of `example3LeftCode` has minimum homogeneous
distance $\delta = 4$ (attained by $\tau(\text{example3WeightFourWord})$, whose four nonzero
coordinates in $\mathbb{Z}_4^{24}$ are $3, 1, 1, 3$, each of homogeneous weight $1$). -/
theorem example3_tauImage_minCodeDist_homogeneous : minCodeDist zmod4HomogeneousWeight
      (tauLeftImageCode example3LeftCode : Set (Fin 24 → ZMod 4)) = 4 := by
  rw [minCodeDist_eq_minCodeWeight_leftLinear,
    minCodeWeight_eq_of_ge_hamming (by norm_num) zmod4HomogeneousWeight_ge_hamming
      (fun _ hw hne ↦ four_le_hammingNorm_tauImage_example3 hw hne) (by
        rw [coe_tauLeftImageCode]
        exact ⟨example3WeightFourWord, example3WeightFourWord_mem_left, rfl⟩)
      (by decide) wordWeight_zmod4_tauImage_example3WeightFourWord]
  norm_num
/-- The code rate of `example3LeftCode` and `example3RightCode` is $2/6 = 1/3$. -/
theorem example3_codeRate : codeRate 2 6 = 1 / 3 := by rw [codeRate_def]; norm_num
/-- `example3GeneratorMatrix` is a minimal right generator matrix for `example3RightCode`. -/
theorem example3RightCode_isRightGeneratorMatrix :
    IsRightGeneratorMatrix example3RightCode example3GeneratorMatrix := by
  have : Fact (1 < 4) := ⟨by decide⟩
  exact isRightGeneratorMatrix_of_injective rfl example3_rightEncoding_injective
/-- Under `galoisRingEquivZMod`, `zmod4HomogeneousWeight` agrees with `galoisRingHomogeneousWeight`
on $GR(2^2, 1) \cong \mathbb{Z}_4$. -/
theorem zmod4HomogeneousWeight_eq_galoisRingHomogeneousWeight {h : Polynomial (ZMod (2 ^ 2))}
    (hh : IsBasicIrreducible 1 h) (x : ZMod 4) :
    zmod4HomogeneousWeight x =
      galoisRingHomogeneousWeight hh ((galoisRingEquivZMod hh).symm x) := by
  let e := galoisRingEquivZMod hh
  have h2 : e (2 : GaloisRing h) = (2 : ZMod 4) := map_ofNat e 2
  have h2s : e.symm (2 : ZMod 4) = (2 : GaloisRing h) := map_ofNat e.symm 2
  have h2dvd : ∀ y : ZMod 4, (∃ r : ZMod 4, y = 2 * r) ↔ y = 0 ∨ y = 2 := by decide
  have hz4 : ∀ y : ZMod 4, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by decide
  have hmem : ∀ y : ZMod 4,
      e.symm y ∈ Ideal.span {((2 : GaloisRing h) ^ (2 - 1))} ↔ y = 0 ∨ y = 2 := fun y ↦ by
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨q, hq⟩
      have hy : y = 2 * e q := by
        calc y = e (e.symm y) := (e.apply_symm_apply y).symm
          _ = e ((2 : GaloisRing h) * q) := by rw [hq]
          _ = 2 * e q := by rw [map_mul, h2]
      exact (h2dvd y).mp ⟨e q, hy⟩
    · intro hy
      rcases (h2dvd y).mpr hy with ⟨r, hr⟩
      exact ⟨e.symm r, by rw [hr, map_mul, h2s]⟩
  have hgam : galoisRingGamma 2 2 1 = 1 := by rw [galoisRingGamma_m_eq_one]; norm_num
  have hne2 : e.symm (2 : ZMod 4) ≠ 0 := by
    intro h0
    have h20 : (2 : ZMod 4) = 0 := (map_eq_zero_iff e.symm e.symm.injective).mp h0
    exact (by decide : (2 : ZMod 4) ≠ 0) h20
  rcases hz4 x with rfl | rfl | rfl | rfl
  · simp [zmod4HomogeneousWeight, map_zero]
  · have hnot : e.symm (1 : ZMod 4) ∉ Ideal.span {((2 : GaloisRing h) ^ (2 - 1))} := by
      rw [hmem]; decide
    change zmod4HomogeneousWeight 1 = galoisRingHomogeneousWeight hh (e.symm 1)
    rw [galoisRingHomogeneousWeight_of_not_mem hh hnot, hgam]
    dsimp [zmod4HomogeneousWeight]
    split_ifs with h0 h2'
    · exact absurd h0 (by decide)
    · exact absurd h2' (by decide)
    · rfl
  · have hmem2 : e.symm (2 : ZMod 4) ∈ Ideal.span {((2 : GaloisRing h) ^ (2 - 1))} :=
      (hmem 2).mpr (Or.inr rfl)
    change zmod4HomogeneousWeight 2 = galoisRingHomogeneousWeight hh (e.symm 2)
    rw [galoisRingHomogeneousWeight_of_mem_not_zero hh hmem2 hne2]
    dsimp [zmod4HomogeneousWeight]
    split_ifs with h0
    · exact absurd h0 (by decide)
    · norm_num
  · have hnot : e.symm (3 : ZMod 4) ∉ Ideal.span {((2 : GaloisRing h) ^ (2 - 1))} := by
      rw [hmem]; decide
    change zmod4HomogeneousWeight 3 = galoisRingHomogeneousWeight hh (e.symm 3)
    rw [galoisRingHomogeneousWeight_of_not_mem hh hnot, hgam]
    dsimp [zmod4HomogeneousWeight]
    split_ifs with h0 h2'
    · exact absurd h0 (by decide)
    · exact absurd h2' (by decide)
    · rfl
/-- `zmod4HomogeneousWeight` is a homogeneous weight on $\mathbb{Z}_4$ with average value $1$. -/
theorem isHomogeneousWeight_zmod4HomogeneousWeight :
    IsHomogeneousWeight zmod4HomogeneousWeight 1 := by
  rw [isHomogeneousWeight_iff_isLeftHomogeneousWeight]
  let I : Ideal (ZMod 4) := Ideal.span {(2 : ZMod 4)}
  have h2dvd : ∀ y : ZMod 4, (∃ r : ZMod 4, y = 2 * r) ↔ y = 0 ∨ y = 2 := by decide
  have hz4 : ∀ y : ZMod 4, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by decide
  have hnot02 : ∀ y : ZMod 4, ¬ (y = 0 ∨ y = 2) → y = 1 ∨ y = 3 := by decide
  have hI_mem : ∀ x : ZMod 4, x ∈ I ↔ x = 0 ∨ x = 2 := fun x ↦ by
    rw [Ideal.mem_span_singleton]; exact h2dvd x
  have hI_ne : (I : Submodule (ZMod 4) (ZMod 4)) ≠ ⊥ := by
    intro hbot
    have h2 : (2 : ZMod 4) ∈ I := (hI_mem 2).mpr (Or.inr rfl)
    rw [hbot, Submodule.mem_bot] at h2
    exact (by decide : (2 : ZMod 4) ≠ 0) h2
  have hI_min : ∀ x : ZMod 4, principalLeftIdeal x ≠ ⊥ →
      (I : Submodule (ZMod 4) (ZMod 4)) ≤ principalLeftIdeal x := fun x hx ↦ by
    rw [Ideal.span_singleton_le_iff_mem, mem_principalLeftIdeal_iff]
    rcases hz4 x with rfl | rfl | rfl | rfl
    · exfalso; exact hx (principalLeftIdeal_zero (ZMod 4))
    · exact ⟨2, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
  have hI_card : Nat.card (I : Submodule (ZMod 4) (ZMod 4)) = 2 := by
    classical
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hfilt : Finset.univ.filter (fun x : ZMod 4 ↦ x ∈ I) =
        Finset.univ.filter (fun x : ZMod 4 ↦ x = 0 ∨ x = 2) := by
      ext x; simp [hI_mem]
    rw [hfilt]; decide
  refine isLeftHomogeneousWeight_of_unique_minimal_leftIdeal I hI_ne hI_min (by norm_num)
    zmod4HomogeneousWeight (by simp [zmod4HomogeneousWeight]) ?_ ?_
  · intro x hxI hx0
    have hx2 : x = 2 := ((hI_mem x).mp hxI).resolve_left hx0
    rw [hx2, hI_card]
    dsimp [zmod4HomogeneousWeight]
    split_ifs with h0
    · exact absurd h0 (by decide)
    · norm_num
  · intro x hxNotI
    have hx : x = 1 ∨ x = 3 := hnot02 x ((hI_mem x).not.mp hxNotI)
    dsimp [zmod4HomogeneousWeight]
    rcases hx with rfl | rfl
    · split_ifs with h0 h2'
      · exact absurd h0 (by decide)
      · exact absurd h2' (by decide)
      · rfl
    · split_ifs with h0 h2'
      · exact absurd h0 (by decide)
      · exact absurd h2' (by decide)
      · rfl
/-- The right image code $\tau(B') \le \mathbb{Z}_4^{24}$ of `example3RightCode` has minimum
Hamming distance $d_{\tau(B')} = 4$. -/
theorem example3_tauRightImage_hammingMinDist :
    (tauRightImageCode example3RightCode : Set (Fin 24 → ZMod 4)).hammingMinDist = 4 := by
  rw [← example3_tauLeftImageCode_eq_tauRightImageCode, example3_tauImage_hammingMinDist]
/-- The right image code $\tau(B') \le \mathbb{Z}_4^{24}$ of `example3RightCode` has minimum
homogeneous distance $\delta = 4$. -/
theorem example3_tauRightImage_minCodeDist_homogeneous : minCodeDist zmod4HomogeneousWeight
      (tauRightImageCode example3RightCode : Set (Fin 24 → ZMod 4)) = 4 := by
  rw [← example3_tauLeftImageCode_eq_tauRightImageCode, example3_tauImage_minCodeDist_homogeneous]
/-- Transported to $GR(2^2, 1)^{24}$, the image code $\tau(B)$ of `example3LeftCode` is not
Type $\alpha$, since $\delta = 4 \ne 8 = 2 d_{\tau(B)}$. -/
theorem example3_tauImage_not_isTypeAlpha {h : Polynomial (ZMod (2 ^ 2))}
    (hh : IsBasicIrreducible 1 h) [DecidableEq (GaloisRing h)] :
    ¬ IsTypeAlphaImageCode (n := 6) hh
      ((fun w i ↦ (galoisRingEquivZMod hh).symm (w i)) ''
        (tauLeftImageCode example3LeftCode : Set (Fin 24 → ZMod 4))) := by
  let e := galoisRingEquivZMod hh
  let f : (Fin 24 → ZMod 4) → (Fin 24 → GaloisRing h) := fun w i ↦ e.symm (w i)
  let C : Set (Fin 24 → ZMod 4) := (tauLeftImageCode example3LeftCode : Set (Fin 24 → ZMod 4))
  have hf_inj : Function.Injective f := fun u v huv ↦ by
    funext i; exact e.symm.injective (congrFun huv i)
  have hhamm_dist : ∀ u v : Fin 24 → ZMod 4, hammingDist (f u) (f v) = hammingDist u v := by
    intro u v
    simp only [hammingDist, f, ne_eq, e.symm.injective.eq_iff]
  have hC_nt : C.Nontrivial :=
    ⟨tauWordEquiv (-1) (-1) 6 example3WeightFourWord,
      by dsimp only [C]; rw [coe_tauLeftImageCode]
         exact ⟨example3WeightFourWord, example3WeightFourWord_mem_left, rfl⟩,
      0, (tauLeftImageCode example3LeftCode).zero_mem, by decide⟩
  have hfC_nt : (f '' C).Nontrivial := hC_nt.image hf_inj
  have hhamm_eq : (f '' C).hammingMinDist = C.hammingMinDist := by
    apply le_antisymm
    · obtain ⟨x, hx, y, hy, hxy, hd⟩ := Set.exists_hammingDist_eq_hammingMinDist hC_nt
      calc (f '' C).hammingMinDist ≤ hammingDist (f x) (f y) :=
            Set.hammingMinDist_le ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ (fun h ↦ hxy (hf_inj h))
        _ = C.hammingMinDist := by rw [hhamm_dist, hd]
    · rw [Set.le_hammingMinDist_iff hfC_nt]
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
      rw [hhamm_dist]
      exact Set.hammingMinDist_le hx hy (fun h ↦ hxy (congrArg f h))
  have hword_dist : ∀ u v : Fin 24 → ZMod 4,
      wordDist (galoisRingHomogeneousWeight hh) (f u) (f v) =
        wordDist zmod4HomogeneousWeight u v := fun u v ↦ by
    simp only [wordDist_def, wordWeight_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change galoisRingHomogeneousWeight hh (e.symm (u i) - e.symm (v i)) =
      zmod4HomogeneousWeight (u i - v i)
    rw [← map_sub, zmod4HomogeneousWeight_eq_galoisRingHomogeneousWeight hh]
  have hmin_eq : minCodeDist (galoisRingHomogeneousWeight hh) (f '' C) =
      minCodeDist zmod4HomogeneousWeight C := by
    rw [minCodeDist_def, minCodeDist_def]; congr 1; ext d
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hne, rfl⟩
      exact ⟨x, hx, y, hy, fun h ↦ hne (congrArg f h), (hword_dist x y).symm⟩
    · rintro ⟨x, hx, y, hy, hne, rfl⟩
      exact ⟨f x, ⟨x, hx, rfl⟩, f y, ⟨y, hy, rfl⟩, fun h ↦ hne (hf_inj h), hword_dist x y⟩
  rw [isTypeAlphaImageCode_iff_zmod_four hh]
  change minCodeDist (galoisRingHomogeneousWeight hh) (f '' C) ≠
    2 * ((f '' C).hammingMinDist : ℝ)
  rw [hmin_eq, hhamm_eq, example3_tauImage_minCodeDist_homogeneous,
    example3_tauImage_hammingMinDist]
  norm_num
/-- Refutation of the compiled claims for `example3LeftCode` and `example3RightCode`: the image
code $\tau(B)$ has minimum Hamming and homogeneous distances equal to $4$ rather than $8$, and the
left and right codes (as well as their $\tau$-images) coincide. -/
theorem counterexample_example3_compiled_claims :
    (tauLeftImageCode example3LeftCode : Set (Fin 24 → ZMod 4)).hammingMinDist ≠ 8 ∧
    minCodeDist zmod4HomogeneousWeight
      (tauLeftImageCode example3LeftCode : Set (Fin 24 → ZMod 4)) ≠ 8 ∧
    (example3LeftCode : Set (Fin 6 → HamiltonQuaternionRing (ZMod 4))) =
      (example3RightCode : Set (Fin 6 → HamiltonQuaternionRing (ZMod 4))) ∧
    tauLeftImageCode example3LeftCode = tauRightImageCode example3RightCode :=
  ⟨by rw [example3_tauImage_hammingMinDist]; decide,
   by rw [example3_tauImage_minCodeDist_homogeneous]; norm_num,
   example3LeftCode_eq_example3RightCode,
   example3_tauLeftImageCode_eq_tauRightImageCode⟩
end Example3
end Papers.arxiv_2109_00735
