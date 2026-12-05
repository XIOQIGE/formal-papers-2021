module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jannis Kurtz, Bubacarr Bah, "Efficient and
   Robust Mixed-Integer Optimization Methods for Training Binarized Deep Neural Networks",
   arXiv:2110.11382v2, https://arxiv.org/abs/2110.11382v2. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_11382.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binarized Deep Neural Networks: MINLP, McCormick MILP, and Discrete Activations

Formalization of Section 2.1 of Kurtz and Bah (`arXiv:2110.11382v2`), covering:
- Positive per-layer rescaling into `(-1, 1)` and `[-1, 1]`.
- Mixed-Integer Nonlinear Programming (MINLP) reformulation (Lemma 1, Equations (5)–(11)) and
  exact equivalence with empirical risk minimization.
- McCormick bilinear-binary linearization (`IsMcCormickCell` and `IsMILPLinearizedFeasible`).
- General discrete multi-interval activation functions (`discreteIntervalAct`) and Big-M
  binary-indicator formulations.

## Main declarations

- `Papers.arxiv_2110_11382.IsStrictUnitBoxParams` / `exists_strictUnitBox_rescaling` /
  `exists_unitBox_rescaling`: layer-wise positive rescaling preserving `bdnnLayerOut`.
- `Papers.arxiv_2110_11382.IsMINLPFeasible` / `minlp_feasible_layerOut_eq` /
  `minlp_formulation_equiv` / `minlp_formulation_strictBox_equiv`: MINLP feasibility and exact
  equivalence with BDNN empirical risk minimization.
- `Papers.arxiv_2110_11382.IsMcCormickCell` / `isMcCormickCell_iff_eq_mul` /
  `IsMILPLinearizedFeasible` / `isMINLPFeasible_iff_exists_milpLinearized`: McCormick MILP
  linearization of bilinear weight-activation products.
- `Papers.arxiv_2110_11382.discreteIntervalAct` / `IsDiscreteIntervalBigM` /
  `discreteIntervalAct_iff_exists_bigM` / `IsDiscreteIntervalMINLPFeasible`: discrete
  multi-interval activation functions and their multi-layer Big-M formulation.

## Source correspondence

- `main_paper.tex`, Section 2.1, Lemma 1, Equations (5)–(11), McCormick linearization, and
  discrete multi-interval activations.
- See `README.md#formalization-notes` for details on the strict-inequality Big-M boundary analysis
  in Lemma 1 and the Big-M constraints for discrete multi-interval activations.
-/

namespace Papers.arxiv_2110_11382

open scoped Matrix

public section

/-! ### Per-layer rescaling into the unit box -/

/-- Parameter constraint requiring all weights and thresholds to lie strictly in `(-1, 1)`. -/
def IsStrictUnitBoxParams {K : ℕ} {d : Fin (K + 1) → ℕ} (P : BDNNParams K d) : Prop :=
  (∀ (k : Fin K) (j : Fin (d k.succ)) (l : Fin (d k.castSucc)),
    P.W k j l ∈ Set.Ioo (-1 : ℝ) 1) ∧
  (∀ k : Fin K, P.lam k ∈ Set.Ioo (-1 : ℝ) 1)

lemma isStrictUnitBoxParams_def {K : ℕ} {d : Fin (K + 1) → ℕ} (P : BDNNParams K d) :
    IsStrictUnitBoxParams P ↔
      (∀ (k : Fin K) (j : Fin (d k.succ)) (l : Fin (d k.castSucc)),
        P.W k j l ∈ Set.Ioo (-1 : ℝ) 1) ∧
      (∀ k : Fin K, P.lam k ∈ Set.Ioo (-1 : ℝ) 1) :=
  Iff.rfl

lemma IsStrictUnitBoxParams.isUnitBoxParams {K : ℕ} {d : Fin (K + 1) → ℕ} {P : BDNNParams K d}
    (hP : IsStrictUnitBoxParams P) : IsUnitBoxParams P := by
  rw [isUnitBoxParams_def]
  exact ⟨fun k j l ↦ Set.Ioo_subset_Icc_self (hP.1 k j l), fun k ↦ Set.Ioo_subset_Icc_self (hP.2 k)⟩

/-- Any BDNN parameter set can be rescaled layer-by-layer by positive scalars into `(-1, 1)`
without changing any layer activation output. -/
theorem exists_strictUnitBox_rescaling {K : ℕ} {d : Fin (K + 1) → ℕ} (P : BDNNParams K d) :
    ∃ P' : BDNNParams K d, IsStrictUnitBoxParams P' ∧
      ∀ (x : Fin (d 0) → ℝ) (k : Fin K), bdnnLayerOut P' x k = bdnnLayerOut P x k := by
  let β : Fin K → ℝ := fun k ↦
    1 + |P.lam k| + ∑ j : Fin (d k.succ), ∑ l : Fin (d k.castSucc), |P.W k j l|
  have hW_nonneg : ∀ k : Fin K,
      0 ≤ ∑ j : Fin (d k.succ), ∑ l : Fin (d k.castSucc), |P.W k j l| := fun _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hβ_pos : ∀ k : Fin K, 0 < β k := fun k ↦ by
    have h1 : 0 ≤ |P.lam k| := abs_nonneg _; have h2 := hW_nonneg k; dsimp [β]; linarith
  let P' : BDNNParams K d :=
    { W := fun k ↦ (β k)⁻¹ • P.W k, lam := fun k ↦ (β k)⁻¹ * P.lam k }
  refine ⟨P', ⟨?_, ?_⟩, ?_⟩
  · intro k j l
    have hsum_j : |P.W k j l| ≤ ∑ l' : Fin (d k.castSucc), |P.W k j l'| :=
      Finset.single_le_sum (f := fun l' ↦ |P.W k j l'|)
        (fun l' _ ↦ abs_nonneg _) (Finset.mem_univ l)
    have hsum_all : ∑ l' : Fin (d k.castSucc), |P.W k j l'| ≤
        ∑ j' : Fin (d k.succ), ∑ l' : Fin (d k.castSucc), |P.W k j' l'| :=
      Finset.single_le_sum (f := fun j' ↦ ∑ l' : Fin (d k.castSucc), |P.W k j' l'|)
        (fun j' _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
    have hlt : |P.W k j l| < β k := by
      have h0 : 0 ≤ |P.lam k| := abs_nonneg _; dsimp [β]; linarith
    refine abs_lt.mp ?_
    rw [show P'.W k j l = (β k)⁻¹ * P.W k j l by simp [P'],
      abs_mul, abs_of_pos (inv_pos.mpr (hβ_pos k)), inv_mul_lt_iff₀ (hβ_pos k)]
    simpa using hlt
  · intro k
    have h2 := hW_nonneg k
    have hlt : |P.lam k| < β k := by dsimp [β]; linarith
    refine abs_lt.mp ?_
    rw [show P'.lam k = (β k)⁻¹ * P.lam k by simp [P'],
      abs_mul, abs_of_pos (inv_pos.mpr (hβ_pos k)), inv_mul_lt_iff₀ (hβ_pos k)]
    simpa using hlt
  · intro x k
    rcases k with ⟨k, hk⟩
    induction k with
    | zero =>
        rw [bdnnLayerOut_zero, bdnnLayerOut_zero]
        exact bdnnLayerStep_smul (inv_pos.mpr (hβ_pos ⟨0, hk⟩)) _ _ _
    | succ k ih =>
        rw [bdnnLayerOut_succ, bdnnLayerOut_succ, ih (Nat.lt_of_succ_lt hk)]
        exact bdnnLayerStep_smul (inv_pos.mpr (hβ_pos ⟨k + 1, hk⟩)) _ _ _

/-- Any BDNN parameter set can be rescaled layer-by-layer into the unit box `[-1, 1]` without
changing any layer activation output (Lemma 1, first step). -/
theorem exists_unitBox_rescaling {K : ℕ} {d : Fin (K + 1) → ℕ} (P : BDNNParams K d) :
    ∃ P' : BDNNParams K d, IsUnitBoxParams P' ∧
      ∀ (x : Fin (d 0) → ℝ) (k : Fin K), bdnnLayerOut P' x k = bdnnLayerOut P x k := by
  rcases exists_strictUnitBox_rescaling P with ⟨P', hP', heq⟩
  exact ⟨P', hP'.isUnitBoxParams, heq⟩

/-! ### MINLP formulation and exact equivalence (Lemma 1) -/

/-- Feasibility predicate for the Mixed-Integer Nonlinear Programming formulation in Lemma 1
(Equations (6)–(11)). -/
def IsMINLPFeasible {K m : ℕ} {d : Fin (K + 1) → ℕ} (M₁ : ℝ) (M_hidden : Fin K → ℝ)
    (x : Fin m → Fin (d 0) → ℝ) (P : BDNNParams K d)
    (u : Fin m → (k : Fin K) → Fin (d k.succ) → ℝ) : Prop :=
  IsUnitBoxParams P ∧
  (∀ (i : Fin m) (k : Fin K), IsBinaryVec (u i k)) ∧
  (∀ (hK : 0 < K) (i : Fin m) (j : Fin (d (⟨0, hK⟩ : Fin K).succ)),
    (P.W ⟨0, hK⟩ *ᵥ x i) j < M₁ * u i ⟨0, hK⟩ j + P.lam ⟨0, hK⟩ ∧
    M₁ * (u i ⟨0, hK⟩ j - 1) + P.lam ⟨0, hK⟩ ≤ (P.W ⟨0, hK⟩ *ᵥ x i) j) ∧
  (∀ (k' : ℕ) (hk : k' + 1 < K) (i : Fin m) (j : Fin (d (⟨k' + 1, hk⟩ : Fin K).succ)),
    (P.W ⟨k' + 1, hk⟩ *ᵥ u i ⟨k', Nat.lt_of_succ_lt hk⟩) j <
      M_hidden ⟨k' + 1, hk⟩ * u i ⟨k' + 1, hk⟩ j + P.lam ⟨k' + 1, hk⟩ ∧
    M_hidden ⟨k' + 1, hk⟩ * (u i ⟨k' + 1, hk⟩ j - 1) + P.lam ⟨k' + 1, hk⟩ ≤
      (P.W ⟨k' + 1, hk⟩ *ᵥ u i ⟨k', Nat.lt_of_succ_lt hk⟩) j)

lemma isMINLPFeasible_def {K m : ℕ} {d : Fin (K + 1) → ℕ} (M₁ : ℝ) (M_hidden : Fin K → ℝ)
    (x : Fin m → Fin (d 0) → ℝ) (P : BDNNParams K d)
    (u : Fin m → (k : Fin K) → Fin (d k.succ) → ℝ) :
    IsMINLPFeasible M₁ M_hidden x P u ↔
      IsUnitBoxParams P ∧
      (∀ (i : Fin m) (k : Fin K), IsBinaryVec (u i k)) ∧
      (∀ (hK : 0 < K) (i : Fin m) (j : Fin (d (⟨0, hK⟩ : Fin K).succ)),
        (P.W ⟨0, hK⟩ *ᵥ x i) j < M₁ * u i ⟨0, hK⟩ j + P.lam ⟨0, hK⟩ ∧
        M₁ * (u i ⟨0, hK⟩ j - 1) + P.lam ⟨0, hK⟩ ≤ (P.W ⟨0, hK⟩ *ᵥ x i) j) ∧
      (∀ (k' : ℕ) (hk : k' + 1 < K) (i : Fin m) (j : Fin (d (⟨k' + 1, hk⟩ : Fin K).succ)),
        (P.W ⟨k' + 1, hk⟩ *ᵥ u i ⟨k', Nat.lt_of_succ_lt hk⟩) j <
          M_hidden ⟨k' + 1, hk⟩ * u i ⟨k' + 1, hk⟩ j + P.lam ⟨k' + 1, hk⟩ ∧
        M_hidden ⟨k' + 1, hk⟩ * (u i ⟨k' + 1, hk⟩ j - 1) + P.lam ⟨k' + 1, hk⟩ ≤
          (P.W ⟨k' + 1, hk⟩ *ᵥ u i ⟨k', Nat.lt_of_succ_lt hk⟩) j) :=
  Iff.rfl

/-- Extract the final-layer output vector `u^{i, K} ∈ ℝ^{d_K}` from MINLP activation variables. -/
def minlpOutput {K m : ℕ} [NeZero K] {d : Fin (K + 1) → ℕ}
    (u : Fin m → (k : Fin K) → Fin (d k.succ) → ℝ) (i : Fin m) :
    Fin (d (Fin.last K)) → ℝ :=
  have hK : 0 < K := Nat.pos_of_ne_zero (NeZero.ne K)
  have hlast : (⟨K - 1, Nat.sub_lt hK Nat.zero_lt_one⟩ : Fin K).succ = Fin.last K := by
    ext; simp [Nat.sub_add_cancel hK]
  hlast ▸ u i ⟨K - 1, Nat.sub_lt hK Nat.zero_lt_one⟩

lemma minlpOutput_def {K m : ℕ} [NeZero K] {d : Fin (K + 1) → ℕ}
    (u : Fin m → (k : Fin K) → Fin (d k.succ) → ℝ) (i : Fin m) :
    minlpOutput u i =
      (by
        have hK : 0 < K := Nat.pos_of_ne_zero (NeZero.ne K)
        ext; simp [Nat.sub_add_cancel hK] :
        (⟨K - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne K)) Nat.zero_lt_one⟩ :
          Fin K).succ = Fin.last K) ▸
      u i ⟨K - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne K)) Nat.zero_lt_one⟩ := by
  simp [minlpOutput]

private lemma bigM_stepAct_of_bounds {M lam α u : ℝ} (_hM : 0 < M) (hu : IsBinary u)
    (hlt : α < M * u + lam) (hle : M * (u - 1) + lam ≤ α) : u = stepAct lam α := by
  rcases (isBinary_def u).mp hu with rfl | rfl
  · simp [show α < lam by linarith]
  · simp [show lam ≤ α by linarith]

/-- For any positive Big-M constants `M₁ > 0` and `M_hidden k > 0`, every MINLP-feasible vector
`u i k` equals the forward-propagated BDNN activation `bdnnLayerOut P (x i) k`. -/
theorem minlp_feasible_layerOut_eq {K m : ℕ} {d : Fin (K + 1) → ℕ} {M₁ : ℝ}
    {M_hidden : Fin K → ℝ} {x : Fin m → Fin (d 0) → ℝ} {P : BDNNParams K d}
    {u : Fin m → (k : Fin K) → Fin (d k.succ) → ℝ}
    (hM₁ : 0 < M₁) (hMh : ∀ k : Fin K, 0 < M_hidden k)
    (hfeas : IsMINLPFeasible M₁ M_hidden x P u) (i : Fin m) (k : Fin K) :
    u i k = bdnnLayerOut P (x i) k := by
  rcases hfeas with ⟨_, hbin, hfirst, hhidden⟩
  rcases k with ⟨k, hk⟩
  induction k with
  | zero =>
      ext j
      rw [bdnnLayerOut_zero, bdnnLayerStep_apply (P.W ⟨0, hk⟩) (P.lam ⟨0, hk⟩) (x i) j]
      rcases hfirst hk i j with ⟨hlt, hle⟩
      exact bigM_stepAct_of_bounds hM₁ ((isBinaryVec_def _).mp (hbin i ⟨0, hk⟩) j) hlt hle
  | succ k' ih =>
      ext j
      rw [bdnnLayerOut_succ, bdnnLayerStep_apply _ _ _ j, ← ih (Nat.lt_of_succ_lt hk)]
      rcases hhidden k' hk i j with ⟨hlt, hle⟩
      exact bigM_stepAct_of_bounds (hMh ⟨k' + 1, hk⟩)
        ((isBinaryVec_def _).mp (hbin i ⟨k' + 1, hk⟩) j) hlt hle

/-- Under `IsMINLPFeasible`, the MINLP objective equals `bdnnEmpiricalRisk ℓ x y P`. -/
theorem minlp_feasible_empiricalRisk_eq {K m : ℕ} [NeZero K] {d : Fin (K + 1) → ℕ} {M₁ : ℝ}
    {M_hidden : Fin K → ℝ} {x : Fin m → Fin (d 0) → ℝ} {P : BDNNParams K d}
    {u : Fin m → (k : Fin K) → Fin (d k.succ) → ℝ}
    (hM₁ : 0 < M₁) (hMh : ∀ k : Fin K, 0 < M_hidden k)
    (hfeas : IsMINLPFeasible M₁ M_hidden x P u)
    (ℓ : Bool → (Fin (d (Fin.last K)) → ℝ) → ℝ) (y : Fin m → Bool) :
    ∑ i : Fin m, ℓ (y i) (minlpOutput u i) = bdnnEmpiricalRisk ℓ x y P := by
  rw [bdnnEmpiricalRisk_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hout : minlpOutput u i = bdnnEval P (x i) := by
    rw [minlpOutput_def, bdnnEval_def, minlp_feasible_layerOut_eq hM₁ hMh hfeas]
  rw [hout]

private lemma abs_mulVec_le_of_entry_bound {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    (hW : ∀ j l, W j l ∈ Set.Icc (-1 : ℝ) 1) {v : Fin n → ℝ} {B : ℝ}
    (hv : ∀ l : Fin n, |v l| ≤ B) (j : Fin m) : |(W *ᵥ v) j| ≤ (n : ℝ) * B := by
  rw [Matrix.mulVec, dotProduct]
  calc |∑ l : Fin n, W j l * v l|
      ≤ ∑ l : Fin n, |W j l * v l| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ l : Fin n, |W j l| * |v l| := Finset.sum_congr rfl fun l _ ↦ abs_mul _ _
    _ ≤ ∑ _l : Fin n, 1 * B := Finset.sum_le_sum fun l _ ↦
        mul_le_mul (abs_le.mpr (hW j l)) (hv l) (abs_nonneg _) zero_le_one
    _ = (n : ℝ) * B := by simp

private lemma stepAct_bigM_bounds_of_slack {B M lam α : ℝ} (hα : |α| ≤ B)
    (hslack : B - M < lam ∧ lam < M - B) :
    α < M * stepAct lam α + lam ∧ M * (stepAct lam α - 1) + lam ≤ α := by
  rcases abs_le.mp hα with ⟨hα1, hα2⟩; rcases hslack with ⟨hs1, hs2⟩
  by_cases hlt : α < lam
  · simp only [stepAct_of_lt hlt, mul_zero, zero_add, zero_sub]; exact ⟨hlt, by linarith⟩
  · have hle : lam ≤ α := not_lt.mp hlt
    simp only [stepAct_of_le hle, mul_one, sub_self, mul_zero, zero_add]
    exact ⟨by linarith, hle⟩

private lemma bdnnLayerOut_isMINLPFeasible {K m : ℕ} {d : Fin (K + 1) → ℕ} {M₁ : ℝ}
    {M_hidden : Fin K → ℝ} {x : Fin m → Fin (d 0) → ℝ} {r : ℝ}
    (hx : ∀ i : Fin m, euclidNorm (x i) ≤ r) {P' : BDNNParams K d} (hP' : IsUnitBoxParams P')
    (hslack₁ : ∀ hK : 0 < K,
      (d 0 : ℝ) * r - M₁ < P'.lam ⟨0, hK⟩ ∧ P'.lam ⟨0, hK⟩ < M₁ - (d 0 : ℝ) * r)
    (hslackh : ∀ (k' : ℕ) (hk : k' + 1 < K),
      (d (⟨k' + 1, hk⟩ : Fin K).castSucc : ℝ) - M_hidden ⟨k' + 1, hk⟩ < P'.lam ⟨k' + 1, hk⟩ ∧
      P'.lam ⟨k' + 1, hk⟩ < M_hidden ⟨k' + 1, hk⟩ - (d (⟨k' + 1, hk⟩ : Fin K).castSucc : ℝ)) :
    IsMINLPFeasible M₁ M_hidden x P' (fun i k ↦ bdnnLayerOut P' (x i) k) := by
  rcases (isUnitBoxParams_def P').mp hP' with ⟨hW', _⟩
  refine ⟨hP', fun i k ↦ isBinaryVec_bdnnLayerOut P' (x i) k, ?_, ?_⟩
  · intro hK i j
    dsimp only
    have hα : |(P'.W ⟨0, hK⟩ *ᵥ x i) j| ≤ (d 0 : ℝ) * r :=
      abs_mulVec_le_of_entry_bound (P'.W ⟨0, hK⟩) (hW' ⟨0, hK⟩)
        (fun l ↦ (abs_apply_le_euclidNorm (x i) l).trans (hx i)) j
    rw [bdnnLayerOut_zero, bdnnLayerStep_apply (P'.W ⟨0, hK⟩) (P'.lam ⟨0, hK⟩) (x i) j]
    exact stepAct_bigM_bounds_of_slack hα (hslack₁ hK)
  · intro k' hk i j
    dsimp only
    have hα : |(P'.W ⟨k' + 1, hk⟩ *ᵥ bdnnLayerOut P' (x i) ⟨k', Nat.lt_of_succ_lt hk⟩) j| ≤
        (d (⟨k' + 1, hk⟩ : Fin K).castSucc : ℝ) := by
      simpa only [mul_one] using abs_mulVec_le_of_entry_bound (B := 1)
        (P'.W ⟨k' + 1, hk⟩) (hW' ⟨k' + 1, hk⟩)
        (fun l ↦ by
          rcases (isBinary_def _).mp ((isBinaryVec_def _).mp
            (isBinaryVec_bdnnLayerOut P' (x i) ⟨k', Nat.lt_of_succ_lt hk⟩) l) with h | h <;>
            simp [h]) j
    rw [bdnnLayerOut_succ, bdnnLayerStep_apply _ _ _ j]
    exact stepAct_bigM_bounds_of_slack hα (hslackh k' hk)

/-- Forward direction of Lemma 1: any BDNN parameter set `P` admits a rescaled
unit-box parameter set `P'` and binary activations `u` satisfying `IsMINLPFeasible`. -/
theorem bdnn_to_minlp_feasible {K m : ℕ} {d : Fin (K + 1) → ℕ} {M₁ : ℝ}
    {M_hidden : Fin K → ℝ} {x : Fin m → Fin (d 0) → ℝ} {r : ℝ} (_hr : 0 ≤ r)
    (hx : ∀ i : Fin m, euclidNorm (x i) ≤ r)
    (hM₁ : (d 0 : ℝ) * r + 1 < M₁)
    (hMh : ∀ k : Fin K, (d k.castSucc : ℝ) + 1 < M_hidden k)
    (P : BDNNParams K d) :
    ∃ (P' : BDNNParams K d) (u : Fin m → (k : Fin K) → Fin (d k.succ) → ℝ),
      IsMINLPFeasible M₁ M_hidden x P' u ∧
      ∀ (i : Fin m) (k : Fin K), u i k = bdnnLayerOut P (x i) k := by
  rcases exists_unitBox_rescaling P with ⟨P', hP', heq⟩
  rcases (isUnitBoxParams_def P').mp hP' with ⟨_, hlam'⟩
  refine ⟨P', fun i k ↦ bdnnLayerOut P' (x i) k,
    bdnnLayerOut_isMINLPFeasible hx hP' ?_ ?_, fun i k ↦ heq (x i) k⟩
  · intro hK; rcases hlam' ⟨0, hK⟩ with ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · intro k' hk; rcases hlam' ⟨k' + 1, hk⟩ with ⟨h1, h2⟩
    have hm := hMh ⟨k' + 1, hk⟩; exact ⟨by linarith, by linarith⟩

/-- Exact equivalence (Lemma 1) between BDNN empirical risk minimization (Equation (3)) and the
MINLP (Equations (5)–(11)). -/
theorem minlp_formulation_equiv {K m : ℕ} [NeZero K] {d : Fin (K + 1) → ℕ}
    {M₁ : ℝ} {M_hidden : Fin K → ℝ} {x : Fin m → Fin (d 0) → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hx : ∀ i : Fin m, euclidNorm (x i) ≤ r)
    (hM₁ : (d 0 : ℝ) * r + 1 < M₁)
    (hMh : ∀ k : Fin K, (d k.castSucc : ℝ) + 1 < M_hidden k)
    (ℓ : Bool → (Fin (d (Fin.last K)) → ℝ) → ℝ) (y : Fin m → Bool) (obj : ℝ) :
    (∃ (P : BDNNParams K d) (z : Fin m → Fin (d (Fin.last K)) → ℝ),
      (∀ i, z i = bdnnEval P (x i)) ∧ ∑ i, ℓ (y i) (z i) = obj) ↔
    (∃ (P' : BDNNParams K d) (u : Fin m → (k : Fin K) → Fin (d k.succ) → ℝ),
      IsMINLPFeasible M₁ M_hidden x P' u ∧ ∑ i, ℓ (y i) (minlpOutput u i) = obj) := by
  constructor
  · rintro ⟨P, z, hz, hobj⟩
    rcases bdnn_to_minlp_feasible hr hx hM₁ hMh P with ⟨P', u, hfeas, hu⟩
    refine ⟨P', u, hfeas, ?_⟩
    rw [← hobj]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hout : minlpOutput u i = z i := by rw [minlpOutput_def, hz i, bdnnEval_def]; simp only [hu]
    rw [hout]
  · rintro ⟨P', u, hfeas, hobj⟩
    have hM₁_pos : 0 < M₁ := by
      have : 0 ≤ (d 0 : ℝ) * r := mul_nonneg (Nat.cast_nonneg _) hr; linarith
    have hMh_pos : ∀ k : Fin K, 0 < M_hidden k := fun k ↦ by
      have : 0 ≤ (d k.castSucc : ℝ) := Nat.cast_nonneg _; linarith [hMh k]
    refine ⟨P', fun i ↦ minlpOutput u i, fun i ↦ ?_, hobj⟩
    dsimp only; rw [minlpOutput_def, bdnnEval_def, minlp_feasible_layerOut_eq hM₁_pos hMh_pos hfeas]

/-- Exact MINLP equivalence using the paper's exact constants `M₁ = d_0 r + 1` and
`M_k = d_{k-1} + 1` (Lemma 1), realized via strict-interior rescaling into `(-1, 1)`. -/
theorem minlp_formulation_strictBox_equiv {K m : ℕ} [NeZero K] {d : Fin (K + 1) → ℕ}
    {x : Fin m → Fin (d 0) → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hx : ∀ i : Fin m, euclidNorm (x i) ≤ r)
    (ℓ : Bool → (Fin (d (Fin.last K)) → ℝ) → ℝ) (y : Fin m → Bool) (obj : ℝ) :
    (∃ (P : BDNNParams K d) (z : Fin m → Fin (d (Fin.last K)) → ℝ),
      (∀ i, z i = bdnnEval P (x i)) ∧ ∑ i, ℓ (y i) (z i) = obj) ↔
    (∃ (P' : BDNNParams K d) (u : Fin m → (k : Fin K) → Fin (d k.succ) → ℝ),
      IsMINLPFeasible ((d 0 : ℝ) * r + 1) (fun k ↦ (d k.castSucc : ℝ) + 1) x P' u ∧
      ∑ i, ℓ (y i) (minlpOutput u i) = obj) := by
  let M₁ : ℝ := (d 0 : ℝ) * r + 1
  let M_hidden : Fin K → ℝ := fun k ↦ (d k.castSucc : ℝ) + 1
  constructor
  · rintro ⟨P, z, hz, hobj⟩
    rcases exists_strictUnitBox_rescaling P with ⟨P', hP', heq⟩
    have hfeas : IsMINLPFeasible M₁ M_hidden x P' (fun i k ↦ bdnnLayerOut P' (x i) k) :=
      bdnnLayerOut_isMINLPFeasible hx hP'.isUnitBoxParams
        (fun hK ↦ by
          rcases hP'.2 ⟨0, hK⟩ with ⟨h1, h2⟩
          have h0 : (⟨0, hK⟩ : Fin K) = 0 := rfl
          rw [h0] at h1 h2; dsimp [M₁]; exact ⟨by linarith, by linarith⟩)
        (fun k' hk ↦ by
          rcases hP'.2 ⟨k' + 1, hk⟩ with ⟨h1, h2⟩; dsimp [M_hidden]
          exact ⟨by linarith, by linarith⟩)
    refine ⟨P', fun i k ↦ bdnnLayerOut P' (x i) k, hfeas, ?_⟩
    rw [← hobj]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hout : minlpOutput (fun i k ↦ bdnnLayerOut P' (x i) k) i = z i := by
      rw [minlpOutput_def, hz i, bdnnEval_def]; simp only [heq]
    rw [hout]
  · rintro ⟨P', u, hfeas, hobj⟩
    have hM₁_pos : 0 < M₁ := by
      have : 0 ≤ (d 0 : ℝ) * r := mul_nonneg (Nat.cast_nonneg _) hr; dsimp [M₁]; linarith
    have hMh_pos : ∀ k : Fin K, 0 < M_hidden k := fun k ↦ by
      have : 0 ≤ (d k.castSucc : ℝ) := Nat.cast_nonneg _; dsimp [M_hidden]; linarith
    refine ⟨P', fun i ↦ minlpOutput u i, fun i ↦ ?_, hobj⟩
    dsimp only; rw [minlpOutput_def, bdnnEval_def, minlp_feasible_layerOut_eq hM₁_pos hMh_pos hfeas]

/-! ### McCormick bilinear-binary linearization (`main_paper.tex`, lines 228–239) -/

/-- Four McCormick envelope inequalities linearizing a bilinear product `w * u` where
`w ∈ [-1, 1]` and `u ∈ {0, 1}` (`main_paper.tex`, lines 234–237). -/
def IsMcCormickCell (w u s : ℝ) : Prop :=
  s ≤ u ∧ -u ≤ s ∧ s ≤ w + (1 - u) ∧ w - (1 - u) ≤ s

lemma isMcCormickCell_def (w u s : ℝ) :
    IsMcCormickCell w u s ↔ s ≤ u ∧ -u ≤ s ∧ s ≤ w + (1 - u) ∧ w - (1 - u) ≤ s :=
  Iff.rfl

/-- For `w ∈ [-1, 1]` and `u ∈ {0, 1}`, the McCormick cell inequalities hold iff `s = w * u`. -/
theorem isMcCormickCell_iff_eq_mul {w u s : ℝ} (hw : w ∈ Set.Icc (-1 : ℝ) 1) (hu : IsBinary u) :
    IsMcCormickCell w u s ↔ s = w * u := by
  rcases hw with ⟨hw1, hw2⟩
  rcases (isBinary_def u).mp hu with rfl | rfl
  · constructor
    · rintro ⟨h1, h2, _, _⟩; linarith
    · rintro rfl; refine ⟨by norm_num, by norm_num, by linarith, by linarith⟩
  · constructor
    · rintro ⟨_, _, h3, h4⟩; linarith
    · rintro rfl; refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Feasibility predicate for the McCormick-linearized MILP formulation replacing each hidden-layer
product `W^k_{jl} u^{i,k-1}_l` with an auxiliary variable `s^{i,k}_{jl} ∈ [-1, 1]`. -/
def IsMILPLinearizedFeasible {K m : ℕ} {d : Fin (K + 1) → ℕ} (M₁ : ℝ) (M_hidden : Fin K → ℝ)
    (x : Fin m → Fin (d 0) → ℝ) (P : BDNNParams K d)
    (u : Fin m → (k : Fin K) → Fin (d k.succ) → ℝ)
    (s : Fin m → (k' : ℕ) → (hk : k' + 1 < K) →
      Fin (d (⟨k' + 1, hk⟩ : Fin K).succ) →
      Fin (d (⟨k' + 1, hk⟩ : Fin K).castSucc) → ℝ) : Prop :=
  IsUnitBoxParams P ∧ (∀ (i : Fin m) (k : Fin K), IsBinaryVec (u i k)) ∧
  (∀ (hK : 0 < K) (i : Fin m) (j : Fin (d (⟨0, hK⟩ : Fin K).succ)),
    (P.W ⟨0, hK⟩ *ᵥ x i) j < M₁ * u i ⟨0, hK⟩ j + P.lam ⟨0, hK⟩ ∧
    M₁ * (u i ⟨0, hK⟩ j - 1) + P.lam ⟨0, hK⟩ ≤ (P.W ⟨0, hK⟩ *ᵥ x i) j) ∧
  (∀ (k' : ℕ) (hk : k' + 1 < K) (i : Fin m) (j : Fin (d (⟨k' + 1, hk⟩ : Fin K).succ))
    (l : Fin (d (⟨k' + 1, hk⟩ : Fin K).castSucc)),
    s i k' hk j l ∈ Set.Icc (-1 : ℝ) 1 ∧
    IsMcCormickCell (P.W ⟨k' + 1, hk⟩ j l) (u i ⟨k', Nat.lt_of_succ_lt hk⟩ l) (s i k' hk j l)) ∧
  (∀ (k' : ℕ) (hk : k' + 1 < K) (i : Fin m) (j : Fin (d (⟨k' + 1, hk⟩ : Fin K).succ)),
    (∑ l : Fin (d (⟨k' + 1, hk⟩ : Fin K).castSucc), s i k' hk j l) <
      M_hidden ⟨k' + 1, hk⟩ * u i ⟨k' + 1, hk⟩ j + P.lam ⟨k' + 1, hk⟩ ∧
    M_hidden ⟨k' + 1, hk⟩ * (u i ⟨k' + 1, hk⟩ j - 1) + P.lam ⟨k' + 1, hk⟩ ≤
      ∑ l : Fin (d (⟨k' + 1, hk⟩ : Fin K).castSucc), s i k' hk j l)

/-- Exact equivalence between `IsMINLPFeasible` and the existence of McCormick linearization
variables `s` satisfying `IsMILPLinearizedFeasible` (`main_paper.tex`, lines 228–239). -/
theorem isMINLPFeasible_iff_exists_milpLinearized {K m : ℕ} {d : Fin (K + 1) → ℕ}
    (M₁ : ℝ) (M_hidden : Fin K → ℝ) (x : Fin m → Fin (d 0) → ℝ) (P : BDNNParams K d)
    (u : Fin m → (k : Fin K) → Fin (d k.succ) → ℝ) :
    IsMINLPFeasible M₁ M_hidden x P u ↔
      ∃ s, IsMILPLinearizedFeasible M₁ M_hidden x P u s := by
  constructor
  · rintro ⟨hP, hbin, hfirst, hhidden⟩
    rcases (isUnitBoxParams_def P).mp hP with ⟨hW, _⟩
    let s : Fin m → (k' : ℕ) → (hk : k' + 1 < K) →
        Fin (d (⟨k' + 1, hk⟩ : Fin K).succ) →
        Fin (d (⟨k' + 1, hk⟩ : Fin K).castSucc) → ℝ :=
      fun i k' hk j l ↦ P.W ⟨k' + 1, hk⟩ j l * u i ⟨k', Nat.lt_of_succ_lt hk⟩ l
    refine ⟨s, hP, hbin, hfirst, ?_, ?_⟩
    · intro k' hk i j l
      have hbin_l : IsBinary (u i ⟨k', Nat.lt_of_succ_lt hk⟩ l) :=
        (isBinaryVec_def _).mp (hbin i ⟨k', Nat.lt_of_succ_lt hk⟩) l
      have hcell : IsMcCormickCell (P.W ⟨k' + 1, hk⟩ j l)
          (u i ⟨k', Nat.lt_of_succ_lt hk⟩ l) (s i k' hk j l) :=
        (isMcCormickCell_iff_eq_mul (hW ⟨k' + 1, hk⟩ j l) hbin_l).mpr rfl
      refine ⟨⟨?_, ?_⟩, hcell⟩
      · have : -1 ≤ -u i ⟨k', Nat.lt_of_succ_lt hk⟩ l := neg_le_neg hbin_l.le_one
        linarith [hcell.2.1]
      · have : u i ⟨k', Nat.lt_of_succ_lt hk⟩ l ≤ 1 := hbin_l.le_one; linarith [hcell.1]
    · intro k' hk i j
      have hsum : ∑ l : Fin (d (⟨k' + 1, hk⟩ : Fin K).castSucc), s i k' hk j l =
          (P.W ⟨k' + 1, hk⟩ *ᵥ u i ⟨k', Nat.lt_of_succ_lt hk⟩) j := by
        simp [s, Matrix.mulVec, dotProduct]
      rw [hsum]; exact hhidden k' hk i j
  · rintro ⟨s, hP, hbin, hfirst, hcell, hlin⟩
    rcases (isUnitBoxParams_def P).mp hP with ⟨hW, _⟩
    refine ⟨hP, hbin, hfirst, ?_⟩
    intro k' hk i j
    have hsum : ∑ l : Fin (d (⟨k' + 1, hk⟩ : Fin K).castSucc), s i k' hk j l =
        (P.W ⟨k' + 1, hk⟩ *ᵥ u i ⟨k', Nat.lt_of_succ_lt hk⟩) j := by
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hbin_l : IsBinary (u i ⟨k', Nat.lt_of_succ_lt hk⟩ l) :=
        (isBinaryVec_def _).mp (hbin i ⟨k', Nat.lt_of_succ_lt hk⟩) l
      exact (isMcCormickCell_iff_eq_mul (hW ⟨k' + 1, hk⟩ j l) hbin_l).mp (hcell k' hk i j l).2
    rw [← hsum]; exact hlin k' hk i j

/-! ### General discrete multi-interval activation functions (`main_paper.tex`, lines 311–321) -/

/-- Piecewise-constant discrete activation returning `val v` when `α ∈ [lo v, hi v]` for a
finite family of pairwise disjoint intervals indexed by `v : ι`, and `0` otherwise. -/
noncomputable def discreteIntervalAct {ι : Type*} [Fintype ι]
    (lo hi val : ι → ℝ) (α : ℝ) : ℝ :=
  if h : ∃ v : ι, α ∈ Set.Icc (lo v) (hi v) then val (Classical.choose h) else 0

lemma discreteIntervalAct_def {ι : Type*} [Fintype ι] (lo hi val : ι → ℝ) (α : ℝ) :
    discreteIntervalAct lo hi val α =
      if h : ∃ v : ι, α ∈ Set.Icc (lo v) (hi v) then val (Classical.choose h) else 0 := by
  simp [discreteIntervalAct]

/-- When the intervals `[lo v, hi v]` are pairwise disjoint and `α ∈ [lo v, hi v]`,
`discreteIntervalAct lo hi val α` equals `val v`. -/
theorem discreteIntervalAct_eq_of_mem {ι : Type*} [Fintype ι] {lo hi val : ι → ℝ}
    (hdisj : ∀ v₁ v₂ : ι, v₁ ≠ v₂ → Disjoint (Set.Icc (lo v₁) (hi v₁)) (Set.Icc (lo v₂) (hi v₂)))
    {v : ι} {α : ℝ} (hv : α ∈ Set.Icc (lo v) (hi v)) :
    discreteIntervalAct lo hi val α = val v := by
  have hex : ∃ v' : ι, α ∈ Set.Icc (lo v') (hi v') := ⟨v, hv⟩
  rw [discreteIntervalAct_def]; split_ifs
  congr 1; by_contra hne
  exact Set.disjoint_left.mp (hdisj _ _ hne) (Classical.choose_spec hex) hv

/-- Binary one-hot Big-M indicator constraints modeling `α ∈ [lo v, hi v]` (`main_paper.tex`,
lines 318–320). -/
def IsDiscreteIntervalBigM {ι : Type*} [Fintype ι] (lo hi : ι → ℝ) (M α : ℝ)
    (u : ι → ℝ) : Prop :=
  (∀ v : ι, IsBinary (u v)) ∧ (∑ v : ι, u v = 1) ∧
  (∀ v : ι, α ≤ M * (1 - u v) + hi v ∧ -M * (1 - u v) + lo v ≤ α)

lemma isDiscreteIntervalBigM_def {ι : Type*} [Fintype ι] (lo hi : ι → ℝ) (M α : ℝ)
    (u : ι → ℝ) :
    IsDiscreteIntervalBigM lo hi M α u ↔
      (∀ v : ι, IsBinary (u v)) ∧ (∑ v : ι, u v = 1) ∧
      (∀ v : ι, α ≤ M * (1 - u v) + hi v ∧ -M * (1 - u v) + lo v ≤ α) :=
  Iff.rfl

private lemma exists_unique_one_of_binary_sum_eq_one {ι : Type*} [Fintype ι] {u : ι → ℝ}
    (hbin : ∀ v : ι, IsBinary (u v)) (hsum : ∑ v : ι, u v = 1) :
    ∃ v₀ : ι, u v₀ = 1 ∧ ∀ v : ι, v ≠ v₀ → u v = 0 := by
  classical
  have hex : ∃ v₀ : ι, u v₀ = 1 := by
    by_contra hall; push Not at hall
    have hzero : ∀ v : ι, u v = 0 := fun v ↦
      ((isBinary_def (u v)).mp (hbin v)).resolve_right (hall v)
    simp [hzero] at hsum
  rcases hex with ⟨v₀, hv₀⟩
  refine ⟨v₀, hv₀, fun v hne ↦ ?_⟩
  rcases (isBinary_def (u v)).mp (hbin v) with h0 | h1
  · exact h0
  · exfalso
    have hge : u v₀ + u v ≤ ∑ w : ι, u w := by
      have h1' := Finset.sum_le_sum_of_subset_of_nonneg (s := {v₀, v}) (t := Finset.univ)
        (Finset.subset_univ _) (fun w _ _ ↦ (hbin w).zero_le)
      rwa [Finset.sum_pair hne.symm] at h1'
    linarith

/-- Any Big-M indicator vector `u` satisfying `IsDiscreteIntervalBigM lo hi M α u` selects the
active interval containing `α` and reconstructs `discreteIntervalAct lo hi val α`. -/
theorem discreteIntervalBigM_eq_discreteIntervalAct {ι : Type*} [Fintype ι]
    {lo hi val : ι → ℝ}
    (hdisj : ∀ v₁ v₂ : ι, v₁ ≠ v₂ → Disjoint (Set.Icc (lo v₁) (hi v₁)) (Set.Icc (lo v₂) (hi v₂)))
    {M α : ℝ} {u : ι → ℝ} (hu : IsDiscreteIntervalBigM lo hi M α u) :
    (∃ v : ι, α ∈ Set.Icc (lo v) (hi v)) ∧
      ∑ v : ι, val v * u v = discreteIntervalAct lo hi val α := by
  rcases hu with ⟨hbin, hsum, hbounds⟩
  rcases exists_unique_one_of_binary_sum_eq_one hbin hsum with ⟨v₀, hv₀, hother⟩
  have hmem : α ∈ Set.Icc (lo v₀) (hi v₀) := by
    rcases hbounds v₀ with ⟨hhi, hlo⟩; rw [hv₀] at hhi hlo; exact ⟨by linarith, by linarith⟩
  refine ⟨⟨v₀, hmem⟩, ?_⟩
  rw [discreteIntervalAct_eq_of_mem hdisj hmem, Finset.sum_eq_single v₀]
  · simp [hv₀]
  · intro v _ hne; simp [hother v hne]
  · intro hv0; exact absurd (Finset.mem_univ v₀) hv0

/-- Exact equivalence between `discreteIntervalAct` evaluation and the Big-M binary-indicator
system (`main_paper.tex`, lines 311–321) when `M` dominates the interval offsets. -/
theorem discreteIntervalAct_iff_exists_bigM {ι : Type*} [Fintype ι]
    {lo hi val : ι → ℝ}
    (hdisj : ∀ v₁ v₂ : ι, v₁ ≠ v₂ → Disjoint (Set.Icc (lo v₁) (hi v₁)) (Set.Icc (lo v₂) (hi v₂)))
    {M α out : ℝ} (hM : ∀ v : ι, α - hi v ≤ M ∧ lo v - α ≤ M) :
    ((∃ v : ι, α ∈ Set.Icc (lo v) (hi v)) ∧ discreteIntervalAct lo hi val α = out) ↔
      ∃ u : ι → ℝ, IsDiscreteIntervalBigM lo hi M α u ∧ ∑ v : ι, val v * u v = out := by
  classical
  constructor
  · rintro ⟨⟨v₀, hv₀⟩, hout⟩
    let u : ι → ℝ := fun v ↦ if v = v₀ then 1 else 0
    refine ⟨u, ⟨fun v ↦ by dsimp [u]; split_ifs <;> simp, by simp [u], fun v ↦ ?_⟩, ?_⟩
    · by_cases hv : v = v₀
      · subst hv; rcases hv₀ with ⟨hlo, hhi⟩; simp only [u, ↓reduceIte]
        exact ⟨by linarith, by linarith⟩
      · rcases hM v with ⟨hhi, hlo⟩; simp only [u, hv, ↓reduceIte]
        exact ⟨by linarith, by linarith⟩
    · rw [← hout, discreteIntervalAct_eq_of_mem hdisj hv₀]; simp [u]
  · rintro ⟨u, hu, hout⟩
    rcases discreteIntervalBigM_eq_discreteIntervalAct hdisj hu with ⟨hex, heq⟩
    exact ⟨hex, heq.symm.trans hout⟩

/-- Multi-layer forward propagation with discrete multi-interval activation functions. -/
noncomputable def discreteIntervalLayerOut {K : ℕ} {d : Fin (K + 1) → ℕ}
    {ι : Fin K → Type*} [∀ k, Fintype (ι k)]
    (W : (k : Fin K) → Matrix (Fin (d k.succ)) (Fin (d k.castSucc)) ℝ)
    (lo hi val : (k : Fin K) → ι k → ℝ) (x : Fin (d 0) → ℝ) :
    (k : Fin K) → Fin (d k.succ) → ℝ
  | ⟨0, hK⟩ => fun j ↦
      discreteIntervalAct (lo ⟨0, hK⟩) (hi ⟨0, hK⟩) (val ⟨0, hK⟩) ((W ⟨0, hK⟩ *ᵥ x) j)
  | ⟨k' + 1, hk⟩ => fun j ↦
      discreteIntervalAct (lo ⟨k' + 1, hk⟩) (hi ⟨k' + 1, hk⟩) (val ⟨k' + 1, hk⟩)
        ((W ⟨k' + 1, hk⟩ *ᵥ
          discreteIntervalLayerOut W lo hi val x ⟨k', Nat.lt_of_succ_lt hk⟩) j)

/-- Multi-layer Big-M feasibility predicate for discrete multi-interval activation functions
(`main_paper.tex`, lines 318–321), coupling layers via `∑ v, val k v * u i k l v`. -/
def IsDiscreteIntervalMINLPFeasible {K m : ℕ} {d : Fin (K + 1) → ℕ}
    {ι : Fin K → Type*} [∀ k, Fintype (ι k)]
    (M₁ : ℝ) (M_hidden : Fin K → ℝ) (x : Fin m → Fin (d 0) → ℝ)
    (W : (k : Fin K) → Matrix (Fin (d k.succ)) (Fin (d k.castSucc)) ℝ)
    (lo hi val : (k : Fin K) → ι k → ℝ)
    (u : Fin m → (k : Fin K) → Fin (d k.succ) → ι k → ℝ) : Prop :=
  (∀ (hK : 0 < K) (i : Fin m) (j : Fin (d (⟨0, hK⟩ : Fin K).succ)),
    IsDiscreteIntervalBigM (lo ⟨0, hK⟩) (hi ⟨0, hK⟩) M₁
      ((W ⟨0, hK⟩ *ᵥ x i) j) (u i ⟨0, hK⟩ j)) ∧
  (∀ (k' : ℕ) (hk : k' + 1 < K) (i : Fin m) (j : Fin (d (⟨k' + 1, hk⟩ : Fin K).succ)),
    let prev : Fin (d (⟨k' + 1, hk⟩ : Fin K).castSucc) → ℝ := fun l ↦
      ∑ v : ι ⟨k', Nat.lt_of_succ_lt hk⟩,
        val ⟨k', Nat.lt_of_succ_lt hk⟩ v * u i ⟨k', Nat.lt_of_succ_lt hk⟩ l v
    IsDiscreteIntervalBigM (lo ⟨k' + 1, hk⟩) (hi ⟨k' + 1, hk⟩) (M_hidden ⟨k' + 1, hk⟩)
      ((W ⟨k' + 1, hk⟩ *ᵥ prev) j) (u i ⟨k' + 1, hk⟩ j))

/-- Every multi-layer discrete-interval Big-M feasible solution reconstructs
`discreteIntervalLayerOut` at every layer. -/
theorem discreteIntervalMINLP_layerOut_eq {K m : ℕ} {d : Fin (K + 1) → ℕ}
    {ι : Fin K → Type*} [∀ k, Fintype (ι k)]
    {lo hi val : (k : Fin K) → ι k → ℝ}
    (hdisj : ∀ (k : Fin K) (v₁ v₂ : ι k), v₁ ≠ v₂ →
      Disjoint (Set.Icc (lo k v₁) (hi k v₁)) (Set.Icc (lo k v₂) (hi k v₂)))
    {M₁ : ℝ} {M_hidden : Fin K → ℝ} {x : Fin m → Fin (d 0) → ℝ}
    {W : (k : Fin K) → Matrix (Fin (d k.succ)) (Fin (d k.castSucc)) ℝ}
    {u : Fin m → (k : Fin K) → Fin (d k.succ) → ι k → ℝ}
    (hfeas : IsDiscreteIntervalMINLPFeasible M₁ M_hidden x W lo hi val u)
    (i : Fin m) (k : Fin K) :
    (fun j ↦ ∑ v : ι k, val k v * u i k j v) = discreteIntervalLayerOut W lo hi val (x i) k := by
  rcases hfeas with ⟨hfirst, hhidden⟩
  rcases k with ⟨k, hk⟩
  induction k with
  | zero =>
      ext j
      simpa [discreteIntervalLayerOut] using (discreteIntervalBigM_eq_discreteIntervalAct
        (val := val ⟨0, hk⟩) (hdisj ⟨0, hk⟩) (hfirst hk i j)).2
  | succ k' ih =>
      ext j
      have hprev : (fun l ↦ ∑ v : ι ⟨k', Nat.lt_of_succ_lt hk⟩,
          val ⟨k', Nat.lt_of_succ_lt hk⟩ v * u i ⟨k', Nat.lt_of_succ_lt hk⟩ l v) =
          discreteIntervalLayerOut W lo hi val (x i) ⟨k', Nat.lt_of_succ_lt hk⟩ :=
        ih (Nat.lt_of_succ_lt hk)
      have heq := (discreteIntervalBigM_eq_discreteIntervalAct
        (val := val ⟨k' + 1, hk⟩) (hdisj ⟨k' + 1, hk⟩) (hhidden k' hk i j)).2
      simp only [discreteIntervalLayerOut]
      rw [← hprev]
      exact heq

end

end Papers.arxiv_2110_11382
