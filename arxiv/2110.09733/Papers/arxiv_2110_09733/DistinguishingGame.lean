module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhaskar Roberts, Mark Zhandry, "Franchised
   Quantum Money", arXiv:2110.09733, https://arxiv.org/abs/2110.09733. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Negligible
public import CslibFrontier.Computability.QueryComplexity.Quantum.ValueQuery
public import CslibFrontier.Foundations.Quantum.Measurement
public import Papers.arxiv_2110_09733.GoodKeys
public import Papers.arxiv_2110_09733.LemmaF
import CslibFrontier.Computability.QueryComplexity.Quantum.ValueAdversary
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Quantum.Measurement.Overlap
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6: Distinguishing Game, Ambainis Adversary Method, and Theorem `dist_adv`

This module formalizes the Distinguishing Game and the quantum adversary bounds from Section 6 of
Roberts–Zhandry ("Franchised Quantum Money", arXiv:2110.09733):

* `DistQuery`, `oFran` (`O_Fran[msk]`), and `oFull` (`O_Full[A]`) (`main.tex:693-707`), together
  with the one-sided error property `oFull_true_imp_oFran_true` (`main.tex:849-855`).
* `algAcceptProb`, `distProbFull`, `distProbFran`, `distAdv`, and `distWinProb` for the
  Distinguishing Game (`main.tex:710-724`), parameterized over any unitary Boolean-oracle query
  operator `step` (covering both phase and XOR oracles).
* `OraclePartition`, `ApproxComputes`, `DiffUpperBounds`, and an unconditional proof of
  **Ambainis's adversary bound** (`thm_adv_method`, [Amb00, Thm. 2], `main.tex:739-762`) via
  `Cslib.Quantum.one_sub_mul_sum_le_of_sq_le_value`.
* **Lemma `query_bound`** (`lemma_query_bound`, `main.tex:842-860`), **Lemma `worst_case_adv`**
  (`lemma_worst_case_adv`, `main.tex:862-890`), **Lemma `avg_case_adv`** (`lemma_avg_case_adv`,
  `main.tex:892-897`), and **Theorem `dist_adv`** (`thm_dist_adv_good`, `thm_dist_adv_avg_msk`,
  `thm_dist_adv`, `main.tex:719-724`), derived sharply via `valueWeightedProgress_zero_sub_le`
  and `norm_inner_sq_add_sq_measureProb_sub_le_one`.
-/

public section

namespace Papers.arxiv_2110_09733

open Finset Cslib.Quantum Cslib.Crypto Cslib.Probability.PMF
open scoped BigOperators NNReal ENNReal

/-! ### Distinguishing-game oracles `O_Fran` and `O_Full` (`main.tex:693-707`) -/

/-- Query input `(id, s, x)` to the distinguishing-game oracles (`main.tex:694, 702`): an honest
verifier index `id ∈ [N - C]`, a selection bit `s ∈ {0, 1}`, and a vector `x ∈ ℤ₂ⁿ`. -/
abbrev DistQuery (N C n : ℕ) : Type := Fin (N - C) × Bool × Vec n

/-- The **franchised verification oracle** `O_Fran[msk]` (`main.tex:693-699`): on `(id, false, x)`
returns membership in `W_id⊥`, and on `(id, true, x)` returns membership in `V_id⊥`. -/
noncomputable def oFran {N n t : ℕ} (C : ℕ) (msk : SimpleMSK N n t) : DistQuery N C n → Bool :=
  fun ⟨id, s, x⟩ =>
    let idN : Fin N := ⟨id.1, by omega⟩
    match s with
    | false => @decide (x ∈ orthComplement (userSubspaceW msk idN)) (Classical.propDecidable _)
    | true => @decide (x ∈ orthComplement (userSubspaceV msk idN)) (Classical.propDecidable _)

/-- The **full verification oracle** `O_Full[A]` (`main.tex:701-707`): on `(id, false, x)`
returns membership in `A`, and on `(id, true, x)` returns membership in `A⊥`. -/
noncomputable def oFull {N C n : ℕ} (A : SubspaceZ2 n) : DistQuery N C n → Bool :=
  fun ⟨_, s, x⟩ =>
    match s with
    | false => @decide (x ∈ A) (Classical.propDecidable _)
    | true => @decide (x ∈ orthComplement A) (Classical.propDecidable _)

theorem oFran_false_eq_true_iff {N n t C : ℕ} (msk : SimpleMSK N n t)
    (id : Fin (N - C)) (x : Vec n) :
    oFran C msk (id, false, x) = true ↔
      x ∈ orthComplement (userSubspaceW msk ⟨id.1, by omega⟩) := by
  classical
  simp [oFran]

theorem oFran_true_eq_true_iff {N n t C : ℕ} (msk : SimpleMSK N n t)
    (id : Fin (N - C)) (x : Vec n) :
    oFran C msk (id, true, x) = true ↔
      x ∈ orthComplement (userSubspaceV msk ⟨id.1, by omega⟩) := by
  classical
  simp [oFran]

theorem oFull_false_eq_true_iff {N C n : ℕ} (A : SubspaceZ2 n)
    (id : Fin (N - C)) (x : Vec n) :
    oFull (N := N) (C := C) A (id, false, x) = true ↔ x ∈ A := by
  classical
  simp [oFull]

theorem oFull_true_eq_true_iff {N C n : ℕ} (A : SubspaceZ2 n)
    (id : Fin (N - C)) (x : Vec n) :
    oFull (N := N) (C := C) A (id, true, x) = true ↔ x ∈ orthComplement A := by
  classical
  simp [oFull]

/-- One-sided error (`main.tex:849-855`): whenever `O_Full[A](q) = 1`, we also have
`O_Fran[M(msk)](q) = 1` for every `M ∈ ℳ(A)`. -/
theorem oFull_true_imp_oFran_true {N n t C : ℕ} (msk : SimpleMSK N n t)
    (M : stabilizerGroup msk.A) (q : DistQuery N C n)
    (h : oFull (N := N) (C := C) msk.A q = true) :
    oFran C (applyMatrix C msk M) q = true := by
  rcases q with ⟨id, s, x⟩
  cases s with
  | false =>
    rw [oFull_false_eq_true_iff] at h
    rw [oFran_false_eq_true_iff]
    have hW : userSubspaceW (applyMatrix C msk M) ⟨id.1, by omega⟩ ≤ orthComplement msk.A := by
      simpa [applyMatrix_A] using userSubspaceW_le (applyMatrix C msk M) ⟨id.1, by omega⟩
    have hle : msk.A ≤ orthComplement (userSubspaceW (applyMatrix C msk M) ⟨id.1, by omega⟩) := by
      rw [← orthComplement_orthComplement msk.A]
      exact orthComplement_antitone hW
    exact hle h
  | true =>
    rw [oFull_true_eq_true_iff] at h
    rw [oFran_true_eq_true_iff]
    have hV : userSubspaceV (applyMatrix C msk M) ⟨id.1, by omega⟩ ≤ msk.A := by
      simpa [applyMatrix_A] using userSubspaceV_le (applyMatrix C msk M) ⟨id.1, by omega⟩
    exact orthComplement_antitone hV h

/-- Pointwise oracle-disagreement probability bound from repaired Lemma `f`: for a good key `msk`
and ANY query `q : DistQuery N C (2 * m)`, `O_Full[A](q) ≠ O_Fran[M(msk)](q)` with probability at
most `2 * 2^(-(t / 8))` over `M ∈_R ℳ(A)`. -/
theorem prob_oFull_ne_oFran {N m t C : ℕ} {msk : SimpleMSK N (2 * m) t}
    (hgood : IsGood C msk) (q : DistQuery N C (2 * m)) :
    ((uniformStabilizerPMF msk.A).toOuterMeasure
      {M : stabilizerGroup msk.A |
        oFull (N := N) (C := C) msk.A q ≠ oFran C (applyMatrix C msk M) q}).toReal ≤
      2 * (2 : ℝ)⁻¹ ^ (t / 8) := by
  rcases q with ⟨id, s, x⟩
  by_cases hfull : oFull (N := N) (C := C) msk.A (id, s, x) = true
  · have hempty : {M : stabilizerGroup msk.A |
        oFull (N := N) (C := C) msk.A (id, s, x) ≠ oFran C (applyMatrix C msk M) (id, s, x)} =
        ∅ := by
      ext M
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      rw [hfull, oFull_true_imp_oFran_true msk M (id, s, x) hfull]
    rw [hempty, PMF.toOuterMeasure_apply]
    simp only [Set.indicator_empty, tsum_zero, ENNReal.toReal_zero]
    positivity
  · have hfalse : oFull (N := N) (C := C) msk.A (id, s, x) = false :=
      Bool.eq_false_iff.mpr hfull
    have hid : (⟨id.1, by omega⟩ : Fin N).1 < N - C := id.2
    cases s with
    | false =>
      have hx : x ∉ msk.A := fun h => hfull ((oFull_false_eq_true_iff msk.A id x).mpr h)
      have heq : {M : stabilizerGroup msk.A |
          oFull (N := N) (C := C) msk.A (id, false, x) ≠
            oFran C (applyMatrix C msk M) (id, false, x)} =
          {M : stabilizerGroup msk.A |
            x ∈ orthComplement (userSubspaceW (applyMatrix C msk M) ⟨id.1, by omega⟩)} := by
        ext M
        simp only [Set.mem_ofPred_eq, hfalse, ne_eq, Bool.false_eq, Bool.not_eq_false,
          oFran_false_eq_true_iff]
      rw [heq]
      exact lemma_f_W hgood hid hx
    | true =>
      have hx : x ∉ orthComplement msk.A :=
        fun h => hfull ((oFull_true_eq_true_iff msk.A id x).mpr h)
      have heq : {M : stabilizerGroup msk.A |
          oFull (N := N) (C := C) msk.A (id, true, x) ≠
            oFran C (applyMatrix C msk M) (id, true, x)} =
          {M : stabilizerGroup msk.A |
            x ∈ orthComplement (userSubspaceV (applyMatrix C msk M) ⟨id.1, by omega⟩)} := by
        ext M
        simp only [Set.mem_ofPred_eq, hfalse, ne_eq, Bool.false_eq, Bool.not_eq_false,
          oFran_true_eq_true_iff]
      rw [heq]
      exact lemma_f_V hgood hid hx

/-! ### Quantum query algorithms and the Distinguishing Game (`main.tex:710-724`) -/

/-- Acceptance probability `P[𝒜^O = 1]` of a `T`-query quantum algorithm `(step, U, ψ₀, out)`
interacting with Boolean oracle `O : ι → Bool`. -/
noncomputable def algAcceptProb {ι V W : Type*} [Fintype ι] [Fintype V] [Fintype W]
    (step : Bool → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
    (ψ₀ : ValueState ι V W) (out : ι × V × W → Bool)
    (O : ι → Bool) (T : ℕ) : ℝ :=
  measureProb (runValue step U ψ₀ O T) (Finset.univ.filter fun q => out q = true)

theorem algAcceptProb_eq {ι V W : Type*} [Fintype ι] [Fintype V] [Fintype W]
    (step : Bool → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
    (ψ₀ : ValueState ι V W) (out : ι × V × W → Bool)
    (O : ι → Bool) (T : ℕ) :
    algAcceptProb step U ψ₀ out O T =
      ∑ q ∈ Finset.univ.filter (fun q => out q = true),
        ‖(runValue step U ψ₀ O T).ofLp q‖ ^ 2 := by
  rfl

theorem algAcceptProb_nonneg {ι V W : Type*} [Fintype ι] [Fintype V] [Fintype W]
    (step : Bool → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
    (ψ₀ : ValueState ι V W) (out : ι × V × W → Bool)
    (O : ι → Bool) (T : ℕ) :
    0 ≤ algAcceptProb step U ψ₀ out O T := by
  unfold algAcceptProb measureProb
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem algAcceptProb_le_one {ι V W : Type*} [Fintype ι] [Fintype V] [Fintype W]
    (step : Bool → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
    {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1) (out : ι × V × W → Bool)
    (O : ι → Bool) (T : ℕ) :
    algAcceptProb step U ψ₀ out O T ≤ 1 := by
  have hnorm : ‖runValue step U ψ₀ O T‖ = 1 := by rw [norm_runValue, hψ₀]
  unfold algAcceptProb measureProb
  have hsq : ∑ x : ι × V × W, ‖(runValue step U ψ₀ O T).ofLp x‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hnorm, one_pow]
  rw [← hsq]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

/-- Probability `P[𝒜 = 1 | b = 0]` in the Distinguishing Game (`main.tex:714`). -/
noncomputable def distProbFull {N C n : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    (step : Bool → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState (DistQuery N C n) V W →ₗᵢ[ℂ] ValueState (DistQuery N C n) V W)
    (ψ₀ : ValueState (DistQuery N C n) V W)
    (out : DistQuery N C n × V × W → Bool)
    (A : SubspaceZ2 n) (T : ℕ) : ℝ :=
  algAcceptProb step U ψ₀ out (oFull (N := N) (C := C) A) T

/-- Probability `P[𝒜 = 1 | b = 1]` in the Distinguishing Game (`main.tex:713-714`), averaged over
a uniformly random matrix `M ∈_R ℳ(A)`. -/
noncomputable def distProbFran {N n t : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    (C : ℕ) (step : Bool → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState (DistQuery N C n) V W →ₗᵢ[ℂ] ValueState (DistQuery N C n) V W)
    (ψ₀ : ValueState (DistQuery N C n) V W)
    (out : DistQuery N C n × V × W → Bool)
    (msk : SimpleMSK N n t) (T : ℕ) : ℝ :=
  let : Fintype (stabilizerGroup msk.A) := Fintype.ofFinite _
  ∑ M : stabilizerGroup msk.A,
    (uniformStabilizerPMF msk.A M).toReal *
      algAcceptProb step U ψ₀ out (oFran C (applyMatrix C msk M)) T

/-- Distinguishing advantage `|P[𝒜 = 1 | b = 0] - P[𝒜 = 1 | b = 1]|` (`main.tex:722`). -/
noncomputable def distAdv {N n t : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    (C : ℕ) (step : Bool → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState (DistQuery N C n) V W →ₗᵢ[ℂ] ValueState (DistQuery N C n) V W)
    (ψ₀ : ValueState (DistQuery N C n) V W)
    (out : DistQuery N C n × V × W → Bool)
    (msk : SimpleMSK N n t) (T : ℕ) : ℝ :=
  |distProbFull step U ψ₀ out msk.A T - distProbFran C step U ψ₀ out msk T|

theorem distProbFull_eq {N C n : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    (step : Bool → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState (DistQuery N C n) V W →ₗᵢ[ℂ] ValueState (DistQuery N C n) V W)
    (ψ₀ : ValueState (DistQuery N C n) V W) (out : DistQuery N C n × V × W → Bool)
    (A : SubspaceZ2 n) (T : ℕ) :
    distProbFull step U ψ₀ out A T =
      algAcceptProb step U ψ₀ out (oFull (N := N) (C := C) A) T := by rfl

theorem distProbFran_eq {N n t : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    (C : ℕ) (step : Bool → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState (DistQuery N C n) V W →ₗᵢ[ℂ] ValueState (DistQuery N C n) V W)
    (ψ₀ : ValueState (DistQuery N C n) V W) (out : DistQuery N C n × V × W → Bool)
    (msk : SimpleMSK N n t) (T : ℕ) :
    distProbFran C step U ψ₀ out msk T =
      let : Fintype (stabilizerGroup msk.A) := Fintype.ofFinite _
      ∑ M : stabilizerGroup msk.A,
        (uniformStabilizerPMF msk.A M).toReal *
          algAcceptProb step U ψ₀ out (oFran C (applyMatrix C msk M)) T := by rfl

theorem distAdv_eq {N n t : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    (C : ℕ) (step : Bool → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState (DistQuery N C n) V W →ₗᵢ[ℂ] ValueState (DistQuery N C n) V W)
    (ψ₀ : ValueState (DistQuery N C n) V W) (out : DistQuery N C n × V × W → Bool)
    (msk : SimpleMSK N n t) (T : ℕ) :
    distAdv C step U ψ₀ out msk T =
      |distProbFull step U ψ₀ out msk.A T - distProbFran C step U ψ₀ out msk T| := by rfl

/-- Win probability `P[b' = b]` in the Distinguishing Game (`main.tex:713-716`) when `b ∈_R {0, 1}`:
`(1 - P[𝒜 = 1 | b = 0]) / 2 + P[𝒜 = 1 | b = 1] / 2`. -/
noncomputable def distWinProb {N n t : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    (C : ℕ) (step : Bool → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState (DistQuery N C n) V W →ₗᵢ[ℂ] ValueState (DistQuery N C n) V W)
    (ψ₀ : ValueState (DistQuery N C n) V W)
    (out : DistQuery N C n × V × W → Bool)
    (msk : SimpleMSK N n t) (T : ℕ) : ℝ :=
  ((1 - distProbFull step U ψ₀ out msk.A T) + distProbFran C step U ψ₀ out msk T) / 2

theorem abs_distWinProb_sub_half {N n t C : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    (step : Bool → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState (DistQuery N C n) V W →ₗᵢ[ℂ] ValueState (DistQuery N C n) V W)
    (ψ₀ : ValueState (DistQuery N C n) V W)
    (out : DistQuery N C n × V × W → Bool)
    (msk : SimpleMSK N n t) (T : ℕ) :
    |distWinProb C step U ψ₀ out msk T - 1 / 2| =
      distAdv C step U ψ₀ out msk T / 2 := by
  unfold distWinProb distAdv
  have heq : ((1 - distProbFull step U ψ₀ out msk.A T) +
      distProbFran C step U ψ₀ out msk T) / 2 - 1 / 2 =
      -(distProbFull step U ψ₀ out msk.A T - distProbFran C step U ψ₀ out msk T) / 2 := by ring
  rw [heq, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-! ### Abstract Adversary Method ([Amb00, Thm. 2], `main.tex:739-762`) -/

/-- Partition `(X, Y)` of a set of Boolean oracles `𝒪 = X ∪ Y` with `f(O_x) = 0` on `X` and
`f(O_y) = 1` on `Y` (Definition `def:adversary_method`, `main.tex:739-742`). -/
@[ext] structure OraclePartition (ι : Type*) [Fintype ι] where
  /-- Oracles on which `f(O) = 0`. -/
  X : Finset (ι → Bool)
  /-- Oracles on which `f(O) = 1`. -/
  Y : Finset (ι → Bool)
  /-- `X` is nonempty. -/
  X_nonempty : X.Nonempty
  /-- `Y` is nonempty. -/
  Y_nonempty : Y.Nonempty
  /-- `X` and `Y` are disjoint. -/
  disjoint : Disjoint X Y

/-- A quantum query algorithm **approximately computes** `f` on `P = (X, Y)`
(Definition `def:approx_compute`, `main.tex:746-749`) if it outputs `0` with probability `≥ 2/3`
on every `O_x ∈ X` and `1` with probability `≥ 2/3` on every `O_y ∈ Y`. -/
def ApproxComputes {ι V W : Type*} [Fintype ι] [Fintype V] [Fintype W]
    (P : OraclePartition ι)
    (step : Bool → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
    (ψ₀ : ValueState ι V W) (out : ι × V × W → Bool) (T : ℕ) : Prop :=
  (∀ O_x ∈ P.X, algAcceptProb step U ψ₀ out O_x T ≤ 1 / 3) ∧
  (∀ O_y ∈ P.Y, 2 / 3 ≤ algAcceptProb step U ψ₀ out O_y T)

/-- Pairwise disagreement upper bounds `u, u'` for an `OraclePartition` (`main.tex:751-757`):
for every `O_x ∈ X` and input `i`, `Pr_{O_y ∈ Y}[O_x(i) ≠ O_y(i)] ≤ u`; and for every `O_y ∈ Y`
and input `i`, `Pr_{O_x ∈ X}[O_x(i) ≠ O_y(i)] ≤ u'`. -/
def DiffUpperBounds {ι : Type*} [Fintype ι]
    (P : OraclePartition ι) (u u' : ℝ) : Prop :=
  (∀ O_x ∈ P.X, ∀ i : ι,
    (#(P.Y.filter fun O_y => O_x i ≠ O_y i) : ℝ) / (#P.Y : ℝ) ≤ u) ∧
  (∀ O_y ∈ P.Y, ∀ i : ι,
    (#(P.X.filter fun O_x => O_x i ≠ O_y i) : ℝ) / (#P.X : ℝ) ≤ u')

/-- **Theorem `thm:adv_method` ([Amb00, Thm. 2], `main.tex:759-762`)**:
any `T`-query quantum algorithm that approximately computes `f` on `P` with disagreement upper
bounds `u, u' > 0` satisfies `T ≥ (1 - 2√(2/9)) / (2 √(u * u')) = Ω(1 / √(u * u'))`. -/
theorem thm_adv_method {ι V W : Type*} [Fintype ι] [Fintype V] [Fintype W]
    (P : OraclePartition ι) {u u' : ℝ} (hu : 0 < u) (hu' : 0 < u')
    (hdiff : DiffUpperBounds P u u')
    (step : Bool → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
    {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1) (out : ι × V × W → Bool) (T : ℕ)
    (hcomp : ApproxComputes P step U ψ₀ out T) :
    (1 - 2 * √((1 / 3 : ℝ) * (2 / 3))) / (2 * √(u * u')) ≤ (T : ℝ) := by
  classical
  set R : Finset ((ι → Bool) × (ι → Bool)) := P.X ×ˢ P.Y
  set S : Finset (ι × V × W) := Finset.univ.filter fun q => out q = true
  have hXpos : (0 : ℝ) < #P.X := Nat.cast_pos.mpr P.X_nonempty.card_pos
  have hYpos : (0 : ℝ) < #P.Y := Nat.cast_pos.mpr P.Y_nonempty.card_pos
  set δ : ℝ := 2 * √((1 / 3 : ℝ) * (2 / 3))
  have hδ : ∀ p ∈ R, ‖inner ℂ (runValue step U ψ₀ p.1 T) (runValue step U ψ₀ p.2 T)‖ ≤ δ := by
    intro p hp
    rcases mem_product.mp hp with ⟨hx, hy⟩
    have h1 : 1 - (1 / 3 : ℝ) ≤ measureProb (runValue step U ψ₀ p.2 T) S := by
      have := hcomp.2 p.2 hy; dsimp only [algAcceptProb] at this; linarith
    have h2 : measureProb (runValue step U ψ₀ p.1 T) S ≤ 1 / 3 := hcomp.1 p.1 hx
    have hsym := norm_inner_le_two_mul_sqrt_of_measureProb
      (by rw [norm_runValue, hψ₀]) (by rw [norm_runValue, hψ₀]) h1 h2 (by norm_num)
    rw [norm_inner_symm] at hsym
    have heq : (1 / 3 : ℝ) * (1 - 1 / 3) = (1 / 3 : ℝ) * (2 / 3) := by norm_num
    simpa only [δ, heq] using hsym
  have htel := one_sub_mul_sum_le_of_sq_le_value step U hψ₀ T R (fun _ => (1 : ℝ)) hδ
    (fun _ _ => √(u' / u)) (fun _ _ => √(u / u'))
    (fun _ => (#P.Y : ℝ) * √(u * u')) (fun _ => (#P.X : ℝ) * √(u * u'))
    (fun _ _ => zero_le_one)
    (fun _ _ _ _ => Real.sqrt_nonneg _) (fun _ _ _ _ => Real.sqrt_nonneg _)
    (fun _ _ _ _ => by
      rw [one_pow, ← Real.sqrt_mul (by positivity)]
      have : u' / u * (u / u') = 1 := by field_simp
      rw [this, Real.sqrt_one])
    (fun x hx i => by
      have hxX : x ∈ P.X := by
        rcases mem_image.mp hx with ⟨p, hp, rfl⟩; exact (mem_product.mp hp).1
      have hcard_eq : #{p ∈ R | p.1 i ≠ p.2 i ∧ p.1 = x} =
          #(P.Y.filter fun y => x i ≠ y i) := by
        refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
        · intro p hp
          rcases mem_filter.mp hp with ⟨hpR, hne, hp1⟩
          exact mem_filter.mpr ⟨(mem_product.mp hpR).2, hp1 ▸ hne⟩
        · intro p₁ hp₁ p₂ hp₂ h2
          have h1₁ := (mem_filter.mp hp₁).2.2
          have h1₂ := (mem_filter.mp hp₂).2.2
          exact Prod.ext (h1₁.trans h1₂.symm) h2
        · intro y hy
          rcases mem_filter.mp hy with ⟨hyY, hne⟩
          exact ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hxX, hyY⟩, hne, rfl⟩, rfl⟩
      rw [sum_const, nsmul_eq_mul, hcard_eq]
      have hdu := (div_le_iff₀ hYpos).mp (hdiff.1 x hxX i)
      calc (#(P.Y.filter fun y => x i ≠ y i) : ℝ) * √(u' / u)
          ≤ (u * #P.Y) * √(u' / u) := mul_le_mul_of_nonneg_right hdu (Real.sqrt_nonneg _)
        _ = (#P.Y : ℝ) * (u * √(u' / u)) := by ring
        _ = (#P.Y : ℝ) * √(u * u') := by
            congr 1
            rw [Real.sqrt_div hu'.le, Real.sqrt_mul hu.le]
            have hsu : √u ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
            field_simp [hsu]
            exact (Real.sq_sqrt hu.le).symm)
    (fun y hy i => by
      have hyY : y ∈ P.Y := by
        rcases mem_image.mp hy with ⟨p, hp, rfl⟩; exact (mem_product.mp hp).2
      have hcard_eq : #{p ∈ R | p.1 i ≠ p.2 i ∧ p.2 = y} =
          #(P.X.filter fun x => x i ≠ y i) := by
        refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
        · intro p hp
          rcases mem_filter.mp hp with ⟨hpR, hne, rfl⟩
          exact mem_filter.mpr ⟨(mem_product.mp hpR).1, hne⟩
        · intro p₁ hp₁ p₂ hp₂ h1
          have h2₁ := (mem_filter.mp hp₁).2.2
          have h2₂ := (mem_filter.mp hp₂).2.2
          exact Prod.ext h1 (h2₁.trans h2₂.symm)
        · intro x hx
          rcases mem_filter.mp hx with ⟨hxX, hne⟩
          exact ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hxX, hyY⟩, hne, rfl⟩, rfl⟩
      rw [sum_const, nsmul_eq_mul, hcard_eq]
      have hdu' := (div_le_iff₀ hXpos).mp (hdiff.2 y hyY i)
      calc (#(P.X.filter fun x => x i ≠ y i) : ℝ) * √(u / u')
          ≤ (u' * #P.X) * √(u / u') := mul_le_mul_of_nonneg_right hdu' (Real.sqrt_nonneg _)
        _ = (#P.X : ℝ) * (u' * √(u / u')) := by ring
        _ = (#P.X : ℝ) * √(u * u') := by
            congr 1
            rw [Real.sqrt_div hu.le, Real.sqrt_mul hu.le]
            have hsu' : √u' ≠ 0 := (Real.sqrt_pos.mpr hu').ne'
            field_simp [hsu']
            exact (Real.sq_sqrt hu'.le).symm)
  have hfst : R.image Prod.fst = P.X := by
    ext x
    simp only [R, mem_image, mem_product, Prod.exists]
    exact ⟨fun ⟨_, _, ⟨h1, _⟩, h2⟩ => h2 ▸ h1,
      fun hx => let ⟨y, hy⟩ := P.Y_nonempty; ⟨x, y, ⟨hx, hy⟩, rfl⟩⟩
  have hsnd : R.image Prod.snd = P.Y := by
    ext y
    simp only [R, mem_image, mem_product, Prod.exists]
    exact ⟨fun ⟨_, _, ⟨_, h1⟩, h2⟩ => h2 ▸ h1,
      fun hy => let ⟨x, hx⟩ := P.X_nonempty; ⟨x, y, ⟨hx, hy⟩, rfl⟩⟩
  rw [hfst, hsnd] at htel
  simp only [sum_const, nsmul_eq_mul, mul_one, R, card_product, Nat.cast_mul] at htel
  have hXY : (0 : ℝ) < (#P.X : ℝ) * (#P.Y : ℝ) := mul_pos hXpos hYpos
  have h1 : 1 - δ ≤ 2 * (T : ℝ) * √(u * u') := by
    have hmul : (1 - δ) * ((#P.X : ℝ) * (#P.Y : ℝ)) ≤
        (2 * (T : ℝ) * √(u * u')) * ((#P.X : ℝ) * (#P.Y : ℝ)) := by linarith
    exact le_of_mul_le_mul_right hmul hXY
  rw [div_le_iff₀ (by positivity)]
  linarith

/-! ### Weighted adversary progress bound on `O_Full[A]` vs. `O_Fran[M(msk)]` -/

private theorem sum_uniformStabilizerPMF_toReal {n : ℕ} (A : SubspaceZ2 n) :
    let : Fintype (stabilizerGroup A) := Fintype.ofFinite _
    ∑ M : stabilizerGroup A, (uniformStabilizerPMF A M).toReal = 1 := by
  let : Fintype (stabilizerGroup A) := Fintype.ofFinite _
  have hcard_pos : (0 : ℝ) < (Fintype.card (stabilizerGroup A) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨1⟩)
  have hpt : ∀ M : stabilizerGroup A,
      (uniformStabilizerPMF A M).toReal = (Fintype.card (stabilizerGroup A) : ℝ)⁻¹ := fun M => by
    rw [uniformStabilizerPMF_apply_card, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp_rw [hpt]
  rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']

/-- Core weighted-progress inequality for a good key `msk`: averaging the quantum state overlap
`|⟨ψ_{O_Full}^T, ψ_{O_Fran[M(msk)]}^T⟩|` over `M ∈_R ℳ(A)` satisfies
`1 - 𝔼_M[|⟨ψ_Full^T, ψ_M^T⟩|] ≤ 2 * T * √(2 * 2^(-(t / 8)))`. -/
theorem dist_expected_one_sub_inner_le {N m t C : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    {msk : SimpleMSK N (2 * m) t} (hgood : IsGood C msk)
    (step : Bool → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState (DistQuery N C (2 * m)) V W →ₗᵢ[ℂ]
      ValueState (DistQuery N C (2 * m)) V W)
    {ψ₀ : ValueState (DistQuery N C (2 * m)) V W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ) :
    let : Fintype (stabilizerGroup msk.A) := Fintype.ofFinite _
    1 - ∑ M : stabilizerGroup msk.A,
        (uniformStabilizerPMF msk.A M).toReal *
          ‖inner ℂ (runValue step U ψ₀ (oFull (N := N) (C := C) msk.A) T)
            (runValue step U ψ₀ (oFran C (applyMatrix C msk M)) T)‖ ≤
      2 * (T : ℝ) * √(2 * (2 : ℝ)⁻¹ ^ (t / 8)) := by
  classical
  let : Fintype (stabilizerGroup msk.A) := Fintype.ofFinite _
  set x₀ : DistQuery N C (2 * m) → Bool := oFull (N := N) (C := C) msk.A
  set fM : stabilizerGroup msk.A → (DistQuery N C (2 * m) → Bool) :=
    fun M => oFran C (applyMatrix C msk M)
  set Ys : Finset (DistQuery N C (2 * m) → Bool) := Finset.univ.image fM
  set R : Finset ((DistQuery N C (2 * m) → Bool) × (DistQuery N C (2 * m) → Bool)) :=
    ({x₀} : Finset _) ×ˢ Ys
  let μ : (DistQuery N C (2 * m) → Bool) → ℝ := fun y =>
    ∑ M ∈ Finset.univ.filter (fun M => fM M = y), (uniformStabilizerPMF msk.A M).toReal
  have hμ_nonneg : ∀ y, 0 ≤ μ y := fun _ => sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hμ_sum : ∑ y ∈ Ys, μ y = 1 := by
    have hfib : ∑ y ∈ Ys, ∑ M ∈ Finset.univ.filter (fun M => fM M = y),
        (uniformStabilizerPMF msk.A M).toReal =
        ∑ M : stabilizerGroup msk.A, (uniformStabilizerPMF msk.A M).toReal :=
      Finset.sum_fiberwise_of_maps_to (fun M _ => mem_image_of_mem fM (mem_univ M)) _
    change ∑ y ∈ Ys, ∑ M ∈ Finset.univ.filter (fun M => fM M = y),
        (uniformStabilizerPMF msk.A M).toReal = 1
    rw [hfib]
    exact sum_uniformStabilizerPMF_toReal msk.A
  set u : ℝ := 2 * (2 : ℝ)⁻¹ ^ (t / 8)
  have hu : 0 < u := by positivity
  -- Key Lemma `f` bound: for every query `q`, `∑_{y ∈ Ys, x₀ q ≠ y q} μ y ≤ u`
  have hdiff_μ : ∀ q : DistQuery N C (2 * m),
      ∑ y ∈ Ys with x₀ q ≠ y q, μ y ≤ u := by
    intro q
    have hfib : ∑ y ∈ Ys with x₀ q ≠ y q, μ y =
        ∑ M ∈ Finset.univ.filter (fun M => x₀ q ≠ fM M q),
          (uniformStabilizerPMF msk.A M).toReal := by
      have hmaps : ∀ M ∈ Finset.univ.filter (fun M => x₀ q ≠ fM M q),
          fM M ∈ Ys.filter (fun y => x₀ q ≠ y q) := fun M hM =>
        mem_filter.mpr ⟨mem_image_of_mem fM (mem_univ M), (mem_filter.mp hM).2⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine sum_congr rfl fun y hy => ?_
      have hy_ne : x₀ q ≠ y q := (mem_filter.mp hy).2
      refine sum_congr ?_ (fun _ _ => rfl)
      ext M
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => ⟨h.symm ▸ hy_ne, h⟩, fun h => h.2⟩
    rw [hfib]
    have htoReal : ∑ M ∈ Finset.univ.filter (fun M => x₀ q ≠ fM M q),
        (uniformStabilizerPMF msk.A M).toReal =
        ((uniformStabilizerPMF msk.A).toOuterMeasure
          {M : stabilizerGroup msk.A | x₀ q ≠ fM M q}).toReal := by
      have hset : ({M : stabilizerGroup msk.A | x₀ q ≠ fM M q} : Set _) =
          ((Finset.univ.filter (fun M => x₀ q ≠ fM M q) : Finset _) : Set _) := by
        ext M; simp
      rw [hset, PMF.toOuterMeasure_apply_finset, ENNReal.toReal_sum]
      intro M _
      exact PMF.apply_ne_top _ _
    rw [htoReal]
    exact prob_oFull_ne_oFran hgood q
  have htel := valueWeightedProgress_zero_sub_le step U hψ₀ R (fun p => μ p.2)
    (fun p _ => μ p.2 / √u) (fun p _ => μ p.2 * √u)
    (fun _ => √u) (fun y => μ y * √u)
    (fun p _ => hμ_nonneg p.2)
    (fun p _ _ _ => div_nonneg (hμ_nonneg p.2) (Real.sqrt_nonneg u))
    (fun p _ _ _ => mul_nonneg (hμ_nonneg p.2) (Real.sqrt_nonneg u))
    (fun p _ _ _ => by
      have hsu : √u ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
      field_simp [hsu]
      exact le_rfl)
    (fun x hx q => by
      have hx0 : x = x₀ := by
        rcases mem_image.mp hx with ⟨p, hp, rfl⟩
        exact mem_singleton.mp (mem_product.mp hp).1
      subst hx0
      have hsum_eq : ∑ p ∈ R with p.1 q ≠ p.2 q ∧ p.1 = x₀, μ p.2 / √u =
          (∑ y ∈ Ys with x₀ q ≠ y q, μ y) / √u := by
        rw [sum_div]
        refine Finset.sum_bij (fun p _ => p.2) ?_ ?_ ?_ ?_
        · intro p hp
          rcases mem_filter.mp hp with ⟨hpR, hne, hp1⟩
          exact mem_filter.mpr ⟨(mem_product.mp hpR).2, hp1 ▸ hne⟩
        · intro p₁ hp₁ p₂ hp₂ h2
          exact Prod.ext ((mem_filter.mp hp₁).2.2.trans (mem_filter.mp hp₂).2.2.symm) h2
        · intro y hy
          rcases mem_filter.mp hy with ⟨hyY, hne⟩
          exact ⟨(x₀, y), mem_filter.mpr ⟨mem_product.mpr ⟨mem_singleton_self _, hyY⟩, hne, rfl⟩,
            rfl⟩
        · intro _ _; rfl
      rw [hsum_eq]
      have hsu : 0 < √u := Real.sqrt_pos.mpr hu
      rw [div_le_iff₀ hsu, Real.mul_self_sqrt hu.le]
      exact hdiff_μ q)
    (fun y hy q => by
      have hsub : R.filter (fun p => p.1 q ≠ p.2 q ∧ p.2 = y) ⊆ {(x₀, y)} := by
        intro p hp
        rcases mem_filter.mp hp with ⟨hpR, _, hp2⟩
        exact mem_singleton.mpr (Prod.ext (mem_singleton.mp (mem_product.mp hpR).1) hp2)
      calc ∑ p ∈ R with p.1 q ≠ p.2 q ∧ p.2 = y, μ p.2 * √u
          ≤ ∑ p ∈ ({(x₀, y)} : Finset _), μ p.2 * √u :=
            sum_le_sum_of_subset_of_nonneg hsub fun p _ _ =>
              mul_nonneg (hμ_nonneg p.2) (Real.sqrt_nonneg u)
        _ = μ y * √u := by simp)
    T
  have hR_sum_one : ∑ p ∈ R, μ p.2 = 1 := by
    rw [sum_product, sum_singleton]
    exact hμ_sum
  have hYs_ne : Ys.Nonempty := ⟨fM 1, mem_image_of_mem fM (mem_univ 1)⟩
  have hfst_eq : R.image Prod.fst = {x₀} := by
    ext x
    simp only [R, mem_image, mem_product, mem_singleton, Prod.exists]
    exact ⟨fun ⟨_, _, ⟨h1, _⟩, h2⟩ => h2 ▸ h1,
      fun hx => let ⟨y, hy⟩ := hYs_ne; ⟨x₀, y, ⟨rfl, hy⟩, hx.symm⟩⟩
  have hsnd_eq : R.image Prod.snd = Ys := by
    ext y; simp [R]
  rw [valueWeightedProgress_zero step U hψ₀ R (fun p => μ p.2), hR_sum_one, hfst_eq, hsnd_eq,
    sum_singleton, ← sum_mul, hμ_sum, one_mul] at htel
  have hprog_eq : valueWeightedProgress step U ψ₀ R (fun p => μ p.2) T =
      ∑ M : stabilizerGroup msk.A,
        (uniformStabilizerPMF msk.A M).toReal *
          ‖inner ℂ (runValue step U ψ₀ x₀ T) (runValue step U ψ₀ (fM M) T)‖ := by
    unfold valueWeightedProgress
    rw [sum_product, sum_singleton]
    simp_rw [μ, sum_mul]
    have hcongr : ∀ x ∈ Ys,
        ∑ i ∈ Finset.univ.filter (fun M => fM M = x),
          (uniformStabilizerPMF msk.A i).toReal *
            ‖inner ℂ (runValue step U ψ₀ x₀ T) (runValue step U ψ₀ x T)‖ =
        ∑ i ∈ Finset.univ.filter (fun M => fM M = x),
          (uniformStabilizerPMF msk.A i).toReal *
            ‖inner ℂ (runValue step U ψ₀ x₀ T) (runValue step U ψ₀ (fM i) T)‖ :=
      fun x _ => sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
    rw [sum_congr rfl hcongr]
    exact Finset.sum_fiberwise_of_maps_to
      (fun M _ => mem_image_of_mem fM (mem_univ M)) _
  rw [hprog_eq] at htel
  linarith

/-- Sharper average-absolute-difference bound: for any good key `msk` and any `T`-query algorithm,
`𝔼_{M ∈_R ℳ(A)}[|P[𝒜^{O_Full[A]} = 1] - P[𝒜^{O_Fran[M(msk)]} =
  1]|] ≤ 2 √(T · √(2 · 2^{-(t/8)}))`. -/
theorem dist_expected_abs_diff_le {N m t C : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    {msk : SimpleMSK N (2 * m) t} (hgood : IsGood C msk)
    (step : Bool → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState (DistQuery N C (2 * m)) V W →ₗᵢ[ℂ]
      ValueState (DistQuery N C (2 * m)) V W)
    {ψ₀ : ValueState (DistQuery N C (2 * m)) V W} (hψ₀ : ‖ψ₀‖ = 1)
    (out : DistQuery N C (2 * m) × V × W → Bool) (T : ℕ) :
    let : Fintype (stabilizerGroup msk.A) := Fintype.ofFinite _
    ∑ M : stabilizerGroup msk.A,
        (uniformStabilizerPMF msk.A M).toReal *
          |algAcceptProb step U ψ₀ out (oFull (N := N) (C := C) msk.A) T -
            algAcceptProb step U ψ₀ out (oFran C (applyMatrix C msk M)) T| ≤
      2 * √((T : ℝ) * √(2 * (2 : ℝ)⁻¹ ^ (t / 8))) := by
  let : Fintype (stabilizerGroup msk.A) := Fintype.ofFinite _
  set S : Finset (DistQuery N C (2 * m) × V × W) := Finset.univ.filter fun q => out q = true
  set w : stabilizerGroup msk.A → ℝ := fun M => (uniformStabilizerPMF msk.A M).toReal
  set d : stabilizerGroup msk.A → ℝ := fun M =>
    |algAcceptProb step U ψ₀ out (oFull (N := N) (C := C) msk.A) T -
      algAcceptProb step U ψ₀ out (oFran C (applyMatrix C msk M)) T|
  have hw0 : ∀ M, 0 ≤ w M := fun _ => ENNReal.toReal_nonneg
  have hw_sum : ∑ M : stabilizerGroup msk.A, w M = 1 := by
    have hcard_pos : (0 : ℝ) < (Fintype.card (stabilizerGroup msk.A) : ℝ) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨1⟩)
    have hpt : ∀ M : stabilizerGroup msk.A,
        w M = (Fintype.card (stabilizerGroup msk.A) : ℝ)⁻¹ := fun M => by
      dsimp only [w]
      rw [uniformStabilizerPMF_apply_card, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    simp_rw [hpt]
    rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
  -- Pointwise: `d(M)^2 ≤ 2 * (1 - |⟨ψ_Full^T, ψ_M^T⟩|)`
  have hsq_pt : ∀ M : stabilizerGroup msk.A,
      d M ^ 2 ≤ 2 * (1 - ‖inner ℂ (runValue step U ψ₀ (oFull (N := N) (C := C) msk.A) T)
        (runValue step U ψ₀ (oFran C (applyMatrix C msk M)) T)‖) := by
    intro M
    have h1 : ‖runValue step U ψ₀ (oFull (N := N) (C := C) msk.A) T‖ = 1 := by
      rw [norm_runValue, hψ₀]
    have h2 : ‖runValue step U ψ₀ (oFran C (applyMatrix C msk M)) T‖ = 1 := by
      rw [norm_runValue, hψ₀]
    have hov := norm_inner_sq_add_sq_measureProb_sub_le_one h1 h2 S
    have hcs : ‖inner ℂ (runValue step U ψ₀ (oFull (N := N) (C := C) msk.A) T)
        (runValue step U ψ₀ (oFran C (applyMatrix C msk M)) T)‖ ≤ 1 := by
      calc _ ≤ ‖runValue step U ψ₀ (oFull (N := N) (C := C) msk.A) T‖ *
              ‖runValue step U ψ₀ (oFran C (applyMatrix C msk M)) T‖ := norm_inner_le_norm _ _
        _ = 1 := by rw [h1, h2, mul_one]
    have hd_sq : d M ^ 2 = (measureProb (runValue step U ψ₀ (oFull (N := N) (C := C) msk.A) T) S -
        measureProb (runValue step U ψ₀ (oFran C (applyMatrix C msk M)) T) S) ^ 2 := by
      dsimp only [d, algAcceptProb, S]
      exact sq_abs _
    rw [hd_sq]
    nlinarith [norm_nonneg (inner ℂ (runValue step U ψ₀ (oFull (N := N) (C := C) msk.A) T)
      (runValue step U ψ₀ (oFran C (applyMatrix C msk M)) T))]
  -- Weighted Cauchy–Schwarz: `(∑ w M * d M)^2 ≤ (∑ w M) * (∑ w M * d M ^ 2) = ∑ w M * d M ^ 2`
  have hcs_sum : (∑ M : stabilizerGroup msk.A, w M * d M) ^ 2 ≤
      ∑ M : stabilizerGroup msk.A, w M * d M ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (stabilizerGroup msk.A))
      (fun M => √(w M)) (fun M => √(w M) * d M)
    have hlhs : ∑ M : stabilizerGroup msk.A, √(w M) * (√(w M) * d M) =
        ∑ M : stabilizerGroup msk.A, w M * d M :=
      sum_congr rfl fun M _ => by rw [← mul_assoc, Real.mul_self_sqrt (hw0 M)]
    have hrhs1 : ∑ M : stabilizerGroup msk.A, √(w M) ^ 2 = 1 := by
      simp_rw [Real.sq_sqrt (hw0 _)]
      exact hw_sum
    have hrhs2 : ∑ M : stabilizerGroup msk.A, (√(w M) * d M) ^ 2 =
        ∑ M : stabilizerGroup msk.A, w M * d M ^ 2 :=
      sum_congr rfl fun M _ => by rw [mul_pow, Real.sq_sqrt (hw0 M)]
    rw [hlhs, hrhs1, hrhs2, one_mul] at h
    exact h
  have hsq_bound : ∑ M : stabilizerGroup msk.A, w M * d M ^ 2 ≤
      4 * ((T : ℝ) * √(2 * (2 : ℝ)⁻¹ ^ (t / 8))) := by
    calc ∑ M : stabilizerGroup msk.A, w M * d M ^ 2
        ≤ ∑ M : stabilizerGroup msk.A, w M * (2 * (1 -
            ‖inner ℂ (runValue step U ψ₀ (oFull (N := N) (C := C) msk.A) T)
              (runValue step U ψ₀ (oFran C (applyMatrix C msk M)) T)‖)) :=
          sum_le_sum fun M _ => mul_le_mul_of_nonneg_left (hsq_pt M) (hw0 M)
      _ = 2 * (1 - ∑ M : stabilizerGroup msk.A, w M *
            ‖inner ℂ (runValue step U ψ₀ (oFull (N := N) (C := C) msk.A) T)
              (runValue step U ψ₀ (oFran C (applyMatrix C msk M)) T)‖) := by
          have : ∑ M : stabilizerGroup msk.A, w M * (2 * (1 -
              ‖inner ℂ (runValue step U ψ₀ (oFull (N := N) (C := C) msk.A) T)
                (runValue step U ψ₀ (oFran C (applyMatrix C msk M)) T)‖)) =
              2 * ((∑ M : stabilizerGroup msk.A, w M) -
                ∑ M : stabilizerGroup msk.A, w M *
                  ‖inner ℂ (runValue step U ψ₀ (oFull (N := N) (C := C) msk.A) T)
                    (runValue step U ψ₀ (oFran C (applyMatrix C msk M)) T)‖) := by
            rw [mul_sub, mul_sum, mul_sum, ← sum_sub_distrib]
            refine sum_congr rfl fun M _ => by ring
          rw [this, hw_sum]
      _ ≤ 2 * (2 * (T : ℝ) * √(2 * (2 : ℝ)⁻¹ ^ (t / 8))) :=
          mul_le_mul_of_nonneg_left
            (dist_expected_one_sub_inner_le hgood step U hψ₀ T) (by norm_num)
      _ = 4 * ((T : ℝ) * √(2 * (2 : ℝ)⁻¹ ^ (t / 8))) := by ring
  have hsum_nonneg : 0 ≤ ∑ M : stabilizerGroup msk.A, w M * d M :=
    sum_nonneg fun M _ => mul_nonneg (hw0 M) (abs_nonneg _)
  have hsq_le : (∑ M : stabilizerGroup msk.A, w M * d M) ^ 2 ≤
      (2 * √((T : ℝ) * √(2 * (2 : ℝ)⁻¹ ^ (t / 8)))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have : (2 : ℝ) ^ 2 = 4 := by norm_num
    rw [this]
    exact hcs_sum.trans hsq_bound
  exact le_of_sq_le_sq hsq_le (by positivity)

/-! ### Lemma `query_bound`, Lemma `worst_case_adv`, Lemma `avg_case_adv`, Theorem `dist_adv` -/

/-- **Lemma `thm:query_bound` (`main.tex:842-860`)**:
for any good key `msk` (`IsGood C msk`), any `T`-query quantum algorithm that distinguishes
`O_Full[A]` (`accept ≤ 1/3`) from EVERY `O_Fran[M(msk)]` (`accept ≥ 2/3`) requires at least
`(1 - 2√(2/9)) / (2 √(2 · 2^{-(t/8)})) = 2^{Ω(t)}` queries. -/
theorem lemma_query_bound {N m t C : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    {msk : SimpleMSK N (2 * m) t} (hgood : IsGood C msk)
    (step : Bool → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState (DistQuery N C (2 * m)) V W →ₗᵢ[ℂ]
      ValueState (DistQuery N C (2 * m)) V W)
    {ψ₀ : ValueState (DistQuery N C (2 * m)) V W} (hψ₀ : ‖ψ₀‖ = 1)
    (out : DistQuery N C (2 * m) × V × W → Bool) (T : ℕ)
    (hfull : algAcceptProb step U ψ₀ out (oFull (N := N) (C := C) msk.A) T ≤ 1 / 3)
    (hfran : ∀ M : stabilizerGroup msk.A,
      2 / 3 ≤ algAcceptProb step U ψ₀ out (oFran C (applyMatrix C msk M)) T) :
    (1 - 2 * √((1 / 3 : ℝ) * (2 / 3))) / (2 * √(2 * (2 : ℝ)⁻¹ ^ (t / 8))) ≤ (T : ℝ) := by
  let : Fintype (stabilizerGroup msk.A) := Fintype.ofFinite _
  set S : Finset (DistQuery N C (2 * m) × V × W) := Finset.univ.filter fun q => out q = true
  set δ : ℝ := 2 * √((1 / 3 : ℝ) * (2 / 3))
  have hδ : ∀ M : stabilizerGroup msk.A,
      ‖inner ℂ (runValue step U ψ₀ (oFull (N := N) (C := C) msk.A) T)
        (runValue step U ψ₀ (oFran C (applyMatrix C msk M)) T)‖ ≤ δ := by
    intro M
    have h1 : 1 - (1 / 3 : ℝ) ≤
        measureProb (runValue step U ψ₀ (oFran C (applyMatrix C msk M)) T) S := by
      have := hfran M; dsimp only [algAcceptProb] at this; linarith
    have hsym := norm_inner_le_two_mul_sqrt_of_measureProb
      (by rw [norm_runValue, hψ₀]) (by rw [norm_runValue, hψ₀]) h1 hfull (by norm_num)
    rw [norm_inner_symm] at hsym
    have heq : (1 / 3 : ℝ) * (1 - 1 / 3) = (1 / 3 : ℝ) * (2 / 3) := by norm_num
    simpa only [δ, heq] using hsym
  have hw_sum : ∑ M : stabilizerGroup msk.A, (uniformStabilizerPMF msk.A M).toReal = 1 :=
    sum_uniformStabilizerPMF_toReal msk.A
  have havg_le : ∑ M : stabilizerGroup msk.A,
      (uniformStabilizerPMF msk.A M).toReal *
        ‖inner ℂ (runValue step U ψ₀ (oFull (N := N) (C := C) msk.A) T)
          (runValue step U ψ₀ (oFran C (applyMatrix C msk M)) T)‖ ≤ δ := by
    calc _ ≤ ∑ M : stabilizerGroup msk.A, (uniformStabilizerPMF msk.A M).toReal * δ :=
          sum_le_sum fun M _ => mul_le_mul_of_nonneg_left (hδ M) ENNReal.toReal_nonneg
      _ = δ := by rw [← sum_mul, hw_sum, one_mul]
  have htel := dist_expected_one_sub_inner_le hgood step U hψ₀ T
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- **Lemma `thm:worst_case_adv` (`main.tex:862-890`)**:
for any good key `msk` and any `T`-query quantum algorithm, there exists `M ∈ ℳ(A)` such that
`|P[𝒜^{O_Full[A]} = 1] - P[𝒜^{O_Fran[M(msk)]} = 1]| ≤ 2 √(T · √(2 · 2^{-(t/8)}))`. -/
theorem lemma_worst_case_adv {N m t C : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    {msk : SimpleMSK N (2 * m) t} (hgood : IsGood C msk)
    (step : Bool → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState (DistQuery N C (2 * m)) V W →ₗᵢ[ℂ]
      ValueState (DistQuery N C (2 * m)) V W)
    {ψ₀ : ValueState (DistQuery N C (2 * m)) V W} (hψ₀ : ‖ψ₀‖ = 1)
    (out : DistQuery N C (2 * m) × V × W → Bool) (T : ℕ) :
    ∃ M : stabilizerGroup msk.A,
      |algAcceptProb step U ψ₀ out (oFull (N := N) (C := C) msk.A) T -
        algAcceptProb step U ψ₀ out (oFran C (applyMatrix C msk M)) T| ≤
        2 * √((T : ℝ) * √(2 * (2 : ℝ)⁻¹ ^ (t / 8))) := by
  let : Fintype (stabilizerGroup msk.A) := Fintype.ofFinite _
  set B : ℝ := 2 * √((T : ℝ) * √(2 * (2 : ℝ)⁻¹ ^ (t / 8)))
  by_contra h
  push Not at h
  have hcard_pos : (0 : ℝ) < (Fintype.card (stabilizerGroup msk.A) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨1⟩)
  have hpt : ∀ M : stabilizerGroup msk.A,
      (uniformStabilizerPMF msk.A M).toReal =
        (Fintype.card (stabilizerGroup msk.A) : ℝ)⁻¹ := fun M => by
    rw [uniformStabilizerPMF_apply_card, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hgt : B < ∑ M : stabilizerGroup msk.A,
      (uniformStabilizerPMF msk.A M).toReal *
        |algAcceptProb step U ψ₀ out (oFull (N := N) (C := C) msk.A) T -
          algAcceptProb step U ψ₀ out (oFran C (applyMatrix C msk M)) T| := by
    calc B = ∑ M : stabilizerGroup msk.A, (uniformStabilizerPMF msk.A M).toReal * B := by
          simp_rw [hpt]
          rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hcard_pos.ne',
            one_mul]
      _ < _ := Finset.sum_lt_sum_of_nonempty (s := Finset.univ) ⟨1, mem_univ 1⟩ fun M _ => by
          rw [hpt M]
          exact mul_lt_mul_of_pos_left (h M) (inv_pos.mpr hcard_pos)
  dsimp only [B] at hgt
  linarith [dist_expected_abs_diff_le hgood step U hψ₀ out T]

/-- **Lemma `thm:avg_case_adv` (`main.tex:892-897`)** and quantitative **Theorem `thm:dist_adv`**
for any fixed good key `msk`:
`|P[𝒜^{O_Full[A]} = 1] - P_{M ∈_R ℳ(A)}[𝒜^{O_Fran[M(msk)]} = 1]| ≤ 2 √(T · √(2 · 2^{-(t/8)}))`. -/
theorem lemma_avg_case_adv {N m t C : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    {msk : SimpleMSK N (2 * m) t} (hgood : IsGood C msk)
    (step : Bool → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState (DistQuery N C (2 * m)) V W →ₗᵢ[ℂ]
      ValueState (DistQuery N C (2 * m)) V W)
    {ψ₀ : ValueState (DistQuery N C (2 * m)) V W} (hψ₀ : ‖ψ₀‖ = 1)
    (out : DistQuery N C (2 * m) × V × W → Bool) (T : ℕ) :
    distAdv C step U ψ₀ out msk T ≤
      2 * √((T : ℝ) * √(2 * (2 : ℝ)⁻¹ ^ (t / 8))) := by
  let : Fintype (stabilizerGroup msk.A) := Fintype.ofFinite _
  have hw_sum : ∑ M : stabilizerGroup msk.A, (uniformStabilizerPMF msk.A M).toReal = 1 :=
    sum_uniformStabilizerPMF_toReal msk.A
  unfold distAdv distProbFull distProbFran
  have hrewrite :
      algAcceptProb step U ψ₀ out (oFull (N := N) (C := C) msk.A) T -
        ∑ M : stabilizerGroup msk.A,
          (uniformStabilizerPMF msk.A M).toReal *
            algAcceptProb step U ψ₀ out (oFran C (applyMatrix C msk M)) T =
      ∑ M : stabilizerGroup msk.A,
        (uniformStabilizerPMF msk.A M).toReal *
          (algAcceptProb step U ψ₀ out (oFull (N := N) (C := C) msk.A) T -
            algAcceptProb step U ψ₀ out (oFran C (applyMatrix C msk M)) T) := by
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hw_sum, one_mul]
  rw [hrewrite]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have habs_eq :
      ∑ M : stabilizerGroup msk.A,
        |(uniformStabilizerPMF msk.A M).toReal *
          (algAcceptProb step U ψ₀ out (oFull (N := N) (C := C) msk.A) T -
            algAcceptProb step U ψ₀ out (oFran C (applyMatrix C msk M)) T)| =
      ∑ M : stabilizerGroup msk.A,
        (uniformStabilizerPMF msk.A M).toReal *
          |algAcceptProb step U ψ₀ out (oFull (N := N) (C := C) msk.A) T -
            algAcceptProb step U ψ₀ out (oFran C (applyMatrix C msk M)) T| :=
    sum_congr rfl fun M _ => by rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  rw [habs_eq]
  exact dist_expected_abs_diff_le hgood step U hψ₀ out T

/-- **Theorem `thm:dist_adv` (quantitative, averaged over `msk ← simpleSetupPMF`)**:
for any family of `T`-query adversaries indexed by `msk`, the expected distinguishing advantage over
`msk ← simpleSetupPMF` is bounded by `Pr[¬ IsGood C msk] + 2 √(T · √(2 · 2^{-(t/8)}))`. -/
theorem thm_dist_adv_expected_msk {N m t C : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    (hm : 0 < m) (hCt : 2 * (C * t) ≤ m) (ht : 8 * t ≤ m)
    (step : Bool → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : SimpleMSK N (2 * m) t → ℕ →
      ValueState (DistQuery N C (2 * m)) V W →ₗᵢ[ℂ] ValueState (DistQuery N C (2 * m)) V W)
    (ψ₀ : SimpleMSK N (2 * m) t → ValueState (DistQuery N C (2 * m)) V W)
    (hψ₀ : ∀ msk, ‖ψ₀ msk‖ = 1)
    (out : SimpleMSK N (2 * m) t → DistQuery N C (2 * m) × V × W → Bool) (T : ℕ) :
    (∑' msk : SimpleMSK N (2 * m) t,
      (simpleSetupPMF N (2 * m) t (by omega) msk).toReal *
        distAdv C step (U msk) (ψ₀ msk) (out msk) msk T) ≤
      2 * ((N - C : ℕ) : ℝ) * ((125 / 144 : ℝ) ^ (t / 4) +
        (((t + 3) / 4 : ℕ) : ℝ) * (2 : ℝ) ^ (C * t + (t + 3) / 4) / (2 : ℝ) ^ m) +
      64 * (2 : ℝ)⁻¹ ^ ((t / 8 + 1) * (t / 8) / 2) +
      2 * √((T : ℝ) * √(2 * (2 : ℝ)⁻¹ ^ (t / 8))) := by
  classical
  set p := simpleSetupPMF N (2 * m) t (by omega)
  set B : ℝ := 2 * √((T : ℝ) * √(2 * (2 : ℝ)⁻¹ ^ (t / 8)))
  have hB : 0 ≤ B := by positivity
  -- Note `SimpleMSK N (2 * m) t` is finite, so `tsum` is a finite sum!
  have : Finite (SimpleMSK N (2 * m) t) := finite_simpleMSK N (2 * m) t
  let : Fintype (SimpleMSK N (2 * m) t) := Fintype.ofFinite _
  rw [tsum_fintype]
  have hadv_le_one : ∀ msk : SimpleMSK N (2 * m) t,
      distAdv C step (U msk) (ψ₀ msk) (out msk) msk T ≤ 1 := by
    intro msk
    let : Fintype (stabilizerGroup msk.A) := Fintype.ofFinite _
    have h0 : 0 ≤ distProbFull step (U msk) (ψ₀ msk) (out msk) msk.A T :=
      algAcceptProb_nonneg _ _ _ _ _ _
    have h1 : distProbFull step (U msk) (ψ₀ msk) (out msk) msk.A T ≤ 1 :=
      algAcceptProb_le_one _ _ (hψ₀ msk) _ _ _
    have hw_sum : ∑ M : stabilizerGroup msk.A, (uniformStabilizerPMF msk.A M).toReal = 1 :=
      sum_uniformStabilizerPMF_toReal msk.A
    have hf0 : 0 ≤ distProbFran C step (U msk) (ψ₀ msk) (out msk) msk T :=
      sum_nonneg fun M _ =>
        mul_nonneg ENNReal.toReal_nonneg (algAcceptProb_nonneg _ _ _ _ _ _)
    have hf1 : distProbFran C step (U msk) (ψ₀ msk) (out msk) msk T ≤ 1 := by
      calc distProbFran C step (U msk) (ψ₀ msk) (out msk) msk T
          ≤ ∑ M : stabilizerGroup msk.A, (uniformStabilizerPMF msk.A M).toReal * 1 :=
            sum_le_sum fun M _ => mul_le_mul_of_nonneg_left
              (algAcceptProb_le_one _ _ (hψ₀ msk) _ _ _) ENNReal.toReal_nonneg
        _ = 1 := by simp [hw_sum]
    unfold distAdv
    rw [abs_le]
    constructor <;> linarith
  have hsplit : ∑ msk : SimpleMSK N (2 * m) t,
        (p msk).toReal * distAdv C step (U msk) (ψ₀ msk) (out msk) msk T ≤
      ∑ msk : SimpleMSK N (2 * m) t,
        (p msk).toReal * ((if IsGood C msk then (0 : ℝ) else 1) + B) := by
    refine sum_le_sum fun msk _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    by_cases hg : IsGood C msk
    · simp only [hg, ↓reduceIte, zero_add]
      exact lemma_avg_case_adv hg step (U msk) (hψ₀ msk) (out msk) T
    · simp only [hg, ↓reduceIte]
      linarith [hadv_le_one msk]
  have hp_sum : ∑ msk : SimpleMSK N (2 * m) t, (p msk).toReal = 1 := by
    have h1 : ∑ msk : SimpleMSK N (2 * m) t, p msk = 1 := by
      simpa [tsum_fintype] using PMF.tsum_coe p
    rw [← ENNReal.toReal_sum (fun msk _ => PMF.apply_ne_top p msk), h1, ENNReal.toReal_one]
  have hbad_eq : ∑ msk : SimpleMSK N (2 * m) t,
      (p msk).toReal * (if IsGood C msk then (0 : ℝ) else 1) =
      (p.toOuterMeasure {msk | ¬ IsGood C msk}).toReal := by
    rw [PMF.toOuterMeasure_apply, tsum_fintype, ENNReal.toReal_sum]
    · refine sum_congr rfl fun msk _ => ?_
      by_cases hg : IsGood C msk <;> simp [Set.indicator, hg]
    · intro msk _
      by_cases hg : IsGood C msk <;> simp [Set.indicator, hg, PMF.apply_ne_top]
  refine hsplit.trans ?_
  have hexpand : ∑ msk : SimpleMSK N (2 * m) t,
      (p msk).toReal * ((if IsGood C msk then (0 : ℝ) else 1) + B) =
      (p.toOuterMeasure {msk | ¬ IsGood C msk}).toReal + B := by
    simp_rw [mul_add, sum_add_distrib, ← sum_mul, hp_sum, one_mul, hbad_eq]
  rw [hexpand]
  linarith [lemma_good_prob_bound (N := N) (C := C) hm hCt ht]

/-- **Theorem `thm:dist_adv` (asymptotic form, `main.tex:719-724`)**:
for any `SimpleParams` and any polynomial-query family of quantum adversaries `𝒜_λ` making at most
`T(λ)` queries (`PolynomiallyBounded T`), the distinguishing advantage (averaged over
`msk ← simpleSetupPMF` and `M ∈_R ℳ(A)`) is negligible in `λ`. -/
theorem thm_dist_adv (P : SimpleParams)
    (V W : ℕ → Type*) [∀ l, Fintype (V l)] [∀ l, Fintype (W l)]
    (step : ∀ l, Bool → (EuclideanSpace ℂ (V l) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (V l)))
    (U : ∀ l, SimpleMSK (P.N l) (2 * P.m l) (P.t l) → ℕ →
      ValueState (DistQuery (P.N l) (P.C l) (2 * P.m l)) (V l) (W l) →ₗᵢ[ℂ]
      ValueState (DistQuery (P.N l) (P.C l) (2 * P.m l)) (V l) (W l))
    (ψ₀ : ∀ l, SimpleMSK (P.N l) (2 * P.m l) (P.t l) →
      ValueState (DistQuery (P.N l) (P.C l) (2 * P.m l)) (V l) (W l))
    (hψ₀ : ∀ l msk, ‖ψ₀ l msk‖ = 1)
    (out : ∀ l, SimpleMSK (P.N l) (2 * P.m l) (P.t l) →
      DistQuery (P.N l) (P.C l) (2 * P.m l) × V l × W l → Bool)
    (T : ℕ → ℕ) (hT : Cslib.PolynomiallyBounded T) :
    Negligible (fun l =>
      Real.toNNReal (∑' msk : SimpleMSK (P.N l) (2 * P.m l) (P.t l),
        (simpleSetupPMF (P.N l) (2 * P.m l) (P.t l) (by have := P.m_pos l; omega) msk).toReal *
          distAdv (P.C l) (step l) (U l msk) (ψ₀ l msk) (out l msk) msk (T l))) := by
  -- Bound `2 * √(T(l) * √(2 * 2^(-(t(l)/8))))` by a negligible geometric term
  have hgeom : Negligible (fun l : ℕ => ((2 : ℝ≥0)⁻¹) ^ (l / 8)) :=
    (negligible_geometric (ratio := (2 : ℝ≥0)⁻¹) (by norm_num)).div_const (by omega)
  have hsqrt4 : Negligible (fun l : ℕ => NNReal.sqrt (NNReal.sqrt (((2 : ℝ≥0)⁻¹) ^ (l / 8)))) :=
    hgeom.sqrt.sqrt
  have hp_T : Cslib.PolynomiallyBounded (fun l => 4 * (T l + 1)) :=
    Cslib.PolynomiallyBounded.mul (Cslib.PolynomiallyBounded.const 4)
      (Cslib.PolynomiallyBounded.add hT (Cslib.PolynomiallyBounded.const 1))
  have hq_neg : Negligible (fun l =>
      ((4 * (T l + 1) : ℕ) : ℝ≥0) * NNReal.sqrt (NNReal.sqrt (((2 : ℝ≥0)⁻¹) ^ (l / 8)))) :=
    hsqrt4.polynomiallyBounded_mul hp_T
  have hdom : Negligible (fun l =>
      Real.toNNReal (((simpleSetupPMF (P.N l) (2 * P.m l) (P.t l) (by
        have := P.m_pos l; omega)).toOuterMeasure
        {msk | ¬ IsGood (P.C l) msk}).toReal) +
      ((4 * (T l + 1) : ℕ) : ℝ≥0) * NNReal.sqrt (NNReal.sqrt (((2 : ℝ≥0)⁻¹) ^ (l / 8)))) :=
    (lemma_good_overwhelming P).add hq_neg
  refine negligible_of_le hdom fun l => ?_
  rw [Real.toNNReal_le_iff_le_coe]
  push_cast
  -- Bound via `dist_expected_abs_diff_le` + `IsGood` split
  classical
  have : Finite (SimpleMSK (P.N l) (2 * P.m l) (P.t l)) :=
    finite_simpleMSK (P.N l) (2 * P.m l) (P.t l)
  let : Fintype (SimpleMSK (P.N l) (2 * P.m l) (P.t l)) := Fintype.ofFinite _
  set p := simpleSetupPMF (P.N l) (2 * P.m l) (P.t l) (by have := P.m_pos l; omega)
  set B : ℝ := 2 * √((T l : ℝ) * √(2 * (2 : ℝ)⁻¹ ^ (P.t l / 8)))
  have hsplit : (∑' msk : SimpleMSK (P.N l) (2 * P.m l) (P.t l),
        (p msk).toReal * distAdv (P.C l) (step l) (U l msk) (ψ₀ l msk) (out l msk) msk (T l)) ≤
      (p.toOuterMeasure {msk | ¬ IsGood (P.C l) msk}).toReal + B := by
    rw [tsum_fintype]
    have hadv1 : ∀ msk, distAdv (P.C l) (step l) (U l msk) (ψ₀ l msk) (out l msk) msk (T l) ≤
      1 := by
      intro msk
      let : Fintype (stabilizerGroup msk.A) := Fintype.ofFinite _
      have h0 := algAcceptProb_nonneg (step l) (U l msk) (ψ₀ l msk) (out l msk)
        (oFull (N := P.N l) (C := P.C l) msk.A) (T l)
      have h1 := algAcceptProb_le_one (step l) (U l msk) (hψ₀ l msk) (out l msk)
        (oFull (N := P.N l) (C := P.C l) msk.A) (T l)
      have hcard_pos : (0 : ℝ) < (Fintype.card (stabilizerGroup msk.A) : ℝ) :=
        Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨1⟩)
      have hw_sum : ∑ M : stabilizerGroup msk.A, (uniformStabilizerPMF msk.A M).toReal = 1 := by
        have hpt : ∀ M : stabilizerGroup msk.A,
            (uniformStabilizerPMF msk.A M).toReal =
              (Fintype.card (stabilizerGroup msk.A) : ℝ)⁻¹ := fun M => by
          rw [uniformStabilizerPMF_apply_card, ENNReal.toReal_inv, ENNReal.toReal_natCast]
        simp_rw [hpt]
        rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
      have hf0 : 0 ≤ distProbFran (P.C l) (step l) (U l msk) (ψ₀ l msk) (out l msk) msk (T l) :=
        sum_nonneg fun M _ =>
          mul_nonneg ENNReal.toReal_nonneg (algAcceptProb_nonneg _ _ _ _ _ _)
      have hf1 : distProbFran (P.C l) (step l) (U l msk) (ψ₀ l msk) (out l msk) msk (T l) ≤ 1 := by
        calc _ ≤ ∑ M : stabilizerGroup msk.A, (uniformStabilizerPMF msk.A M).toReal * 1 :=
              sum_le_sum fun M _ => mul_le_mul_of_nonneg_left
                (algAcceptProb_le_one _ _ (hψ₀ l msk) _ _ _) ENNReal.toReal_nonneg
          _ = 1 := by simp [hw_sum]
      unfold distAdv distProbFull
      rw [abs_le]
      constructor <;> linarith
    have hp_sum : ∑ msk : SimpleMSK (P.N l) (2 * P.m l) (P.t l), (p msk).toReal = 1 := by
      have h1 : ∑ msk : SimpleMSK (P.N l) (2 * P.m l) (P.t l), p msk = 1 := by
        simpa [tsum_fintype] using PMF.tsum_coe p
      rw [← ENNReal.toReal_sum (fun msk _ => PMF.apply_ne_top p msk), h1, ENNReal.toReal_one]
    have hbad_eq : ∑ msk : SimpleMSK (P.N l) (2 * P.m l) (P.t l),
        (p msk).toReal * (if IsGood (P.C l) msk then (0 : ℝ) else 1) =
        (p.toOuterMeasure {msk | ¬ IsGood (P.C l) msk}).toReal := by
      rw [PMF.toOuterMeasure_apply, tsum_fintype, ENNReal.toReal_sum]
      · refine sum_congr rfl fun msk _ => ?_
        by_cases hg : IsGood (P.C l) msk <;> simp [Set.indicator, hg]
      · intro msk _
        by_cases hg : IsGood (P.C l) msk <;> simp [Set.indicator, hg, PMF.apply_ne_top]
    calc ∑ msk : SimpleMSK (P.N l) (2 * P.m l) (P.t l),
            (p msk).toReal * distAdv (P.C l) (step l) (U l msk) (ψ₀ l msk) (out l msk) msk (T l)
        ≤ ∑ msk : SimpleMSK (P.N l) (2 * P.m l) (P.t l),
            (p msk).toReal * ((if IsGood (P.C l) msk then (0 : ℝ) else 1) + B) := by
          refine sum_le_sum fun msk _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          by_cases hg : IsGood (P.C l) msk
          · simp only [hg, ↓reduceIte, zero_add]
            exact lemma_avg_case_adv hg (step l) (U l msk) (hψ₀ l msk) (out l msk) (T l)
          · simp only [hg, ↓reduceIte]
            linarith [hadv1 msk, show 0 ≤ B by positivity]
      _ = (p.toOuterMeasure {msk | ¬ IsGood (P.C l) msk}).toReal + B := by
          simp_rw [mul_add, sum_add_distrib, ← sum_mul, hp_sum, one_mul, hbad_eq]
  refine hsplit.trans (add_le_add ?_ ?_)
  · exact Real.le_coe_toNNReal _
  · -- Show `B ≤ 4 * (T l + 1) * √(√((2 : ℝ)⁻¹ ^ (l / 8)))`
    have hpow_le : (2 : ℝ)⁻¹ ^ (P.t l / 8) ≤ (2 : ℝ)⁻¹ ^ (l / 8) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.div_le_div_right (P.ht_ge l))
    have h2_le : √(2 * (2 : ℝ)⁻¹ ^ (P.t l / 8)) ≤ 2 * √((2 : ℝ)⁻¹ ^ (l / 8)) := by
      rw [Real.sqrt_mul (by norm_num)]
      have hsqrt2 : √(2 : ℝ) ≤ 2 := by
        rw [Real.sqrt_le_iff]; norm_num
      exact mul_le_mul hsqrt2 (Real.sqrt_le_sqrt hpow_le) (Real.sqrt_nonneg _) (by norm_num)
    have hT_le : √((T l : ℝ) * 2) ≤ 2 * ((T l : ℝ) + 1) := by
      rw [Real.sqrt_le_iff]
      constructor
      · positivity
      · nlinarith
    calc B = 2 * √((T l : ℝ) * √(2 * (2 : ℝ)⁻¹ ^ (P.t l / 8))) := rfl
      _ ≤ 2 * √((T l : ℝ) * (2 * √((2 : ℝ)⁻¹ ^ (l / 8)))) := by
          gcongr
      _ = 2 * (√((T l : ℝ) * 2) * √(√((2 : ℝ)⁻¹ ^ (l / 8)))) := by
          rw [← mul_assoc, Real.sqrt_mul (by positivity)]
      _ ≤ 2 * (2 * ((T l : ℝ) + 1) * √(√((2 : ℝ)⁻¹ ^ (l / 8)))) := by
          gcongr
      _ = 4 * ((T l : ℝ) + 1) * √(√((2 : ℝ)⁻¹ ^ (l / 8))) := by ring

end Papers.arxiv_2110_09733
