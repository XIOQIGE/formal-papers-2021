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

public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Papers.arxiv_2110_11382.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Robust Binarized Neural Networks under Data Uncertainty

Formalization of Section 3 of Kurtz and Bah (`arXiv:2110.11382v2`): norm-bounded uncertainty sets
`U^i = {δ | ‖δ‖ ≤ r_i}`, dual-norm worst-case reformulations of linear forms over norm balls,
propagation of first-layer activation invariance to full-network output invariance, and the robust
mixed-integer formulation (Equation (13)).

## Main declarations

- `Papers.arxiv_2110_11382.uncertaintyBall`: norm ball `{δ : Fin n → ℝ | p δ ≤ r}`.
- `Papers.arxiv_2110_11382.dualNorm`: dual norm `sup {w ⬝ᵥ δ | p δ ≤ 1}`.
- `Papers.arxiv_2110_11382.sup_dotProduct_uncertaintyBall_eq` /
  `inf_dotProduct_uncertaintyBall_eq`: worst-case linear reformulation over `U^i`.
- `Papers.arxiv_2110_11382.firstLayer_invariant_implies_bdnn_invariant`: first-layer
  perturbation invariance implies full-network invariance.
- `Papers.arxiv_2110_11382.IsRobustMINLPFeasible` / `robustMINLP_certifies_layerOut`:
  robust BDNN formulation (Equation (13)) and certified invariance over `U^1 × ... × U^m`.

## Source correspondence

- `main_paper.tex`, Section 3, Equation (13) (`arXiv:2110.11382v2`).
-/

namespace Papers.arxiv_2110_11382

open scoped Matrix Pointwise

public section

/-- Norm-bounded uncertainty set `U(r) = {δ ∈ ℝ^n | p δ ≤ r}` for a seminorm `p`. -/
def uncertaintyBall {n : ℕ} (p : Seminorm ℝ (Fin n → ℝ)) (r : ℝ) : Set (Fin n → ℝ) :=
  {δ : Fin n → ℝ | p δ ≤ r}

lemma uncertaintyBall_def {n : ℕ} (p : Seminorm ℝ (Fin n → ℝ)) (r : ℝ) :
    uncertaintyBall p r = {δ : Fin n → ℝ | p δ ≤ r} := by
  ext δ
  simp [uncertaintyBall]

@[simp]
lemma mem_uncertaintyBall_iff {n : ℕ} (p : Seminorm ℝ (Fin n → ℝ)) (r : ℝ) (δ : Fin n → ℝ) :
    δ ∈ uncertaintyBall p r ↔ p δ ≤ r := by
  simp [uncertaintyBall]

lemma zero_mem_uncertaintyBall {n : ℕ} (p : Seminorm ℝ (Fin n → ℝ)) {r : ℝ} (hr : 0 ≤ r) :
    (0 : Fin n → ℝ) ∈ uncertaintyBall p r := by
  simp [hr]

lemma uncertaintyBall_nonempty {n : ℕ} (p : Seminorm ℝ (Fin n → ℝ)) {r : ℝ} (hr : 0 ≤ r) :
    (uncertaintyBall p r).Nonempty :=
  ⟨0, zero_mem_uncertaintyBall p hr⟩

lemma neg_mem_uncertaintyBall_iff {n : ℕ} (p : Seminorm ℝ (Fin n → ℝ)) (r : ℝ) (δ : Fin n → ℝ) :
    -δ ∈ uncertaintyBall p r ↔ δ ∈ uncertaintyBall p r := by
  simp

/-- Dual norm `‖w‖_* = sup {w ⬝ᵥ δ | p δ ≤ 1}` associated to a seminorm `p` on `ℝ^n`. -/
noncomputable def dualNorm {n : ℕ} (p : Seminorm ℝ (Fin n → ℝ)) (w : Fin n → ℝ) : ℝ :=
  sSup ((fun δ : Fin n → ℝ ↦ w ⬝ᵥ δ) '' uncertaintyBall p 1)

lemma dualNorm_def {n : ℕ} (p : Seminorm ℝ (Fin n → ℝ)) (w : Fin n → ℝ) :
    dualNorm p w = sSup ((fun δ : Fin n → ℝ ↦ w ⬝ᵥ δ) '' uncertaintyBall p 1) := by
  simp [dualNorm]

/-- Coercivity of `p` against coordinate magnitudes implies boundedness of linear functionals on
the unit `p`-ball. -/
lemma bddAbove_dotProduct_uncertaintyBall {n : ℕ} (p : Seminorm ℝ (Fin n → ℝ))
    {c : ℝ} (hc : 0 < c) (hp : ∀ (δ : Fin n → ℝ) (l : Fin n), c * |δ l| ≤ p δ)
    (w : Fin n → ℝ) (r : ℝ) :
    BddAbove ((fun δ : Fin n → ℝ ↦ w ⬝ᵥ δ) '' uncertaintyBall p r) := by
  refine ⟨(∑ l : Fin n, |w l|) * (max r 0 / c), ?_⟩
  rintro _ ⟨δ, hδ, rfl⟩
  have hr : p δ ≤ max r 0 := le_trans hδ (le_max_left r 0)
  have hcoord : ∀ l : Fin n, |δ l| ≤ max r 0 / c := by
    intro l
    rw [le_div_iff₀ hc]
    calc |δ l| * c = c * |δ l| := mul_comm _ _
      _ ≤ p δ := hp δ l
      _ ≤ max r 0 := hr
  calc w ⬝ᵥ δ = ∑ l : Fin n, w l * δ l := rfl
    _ ≤ ∑ l : Fin n, |w l * δ l| := Finset.sum_le_sum fun l _ ↦ le_abs_self _
    _ = ∑ l : Fin n, |w l| * |δ l| := by simp [abs_mul]
    _ ≤ ∑ l : Fin n, |w l| * (max r 0 / c) :=
        Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (hcoord l) (abs_nonneg _)
    _ = (∑ l : Fin n, |w l|) * (max r 0 / c) := (Finset.sum_mul _ _ _).symm

/-- Nonnegativity of `dualNorm p w` whenever `w ⬝ᵥ ·` is bounded above on the unit `p`-ball. -/
lemma zero_le_dualNorm {n : ℕ} (p : Seminorm ℝ (Fin n → ℝ)) (w : Fin n → ℝ)
    (hbdd : BddAbove ((fun δ : Fin n → ℝ ↦ w ⬝ᵥ δ) '' uncertaintyBall p 1)) :
    0 ≤ dualNorm p w := by
  rw [dualNorm_def]
  have h0 : (0 : ℝ) ∈ (fun δ : Fin n → ℝ ↦ w ⬝ᵥ δ) '' uncertaintyBall p 1 :=
    ⟨0, zero_mem_uncertaintyBall p zero_le_one, by simp⟩
  exact le_csSup hbdd h0

/-- Dual norm pairing inequality `w ⬝ᵥ δ ≤ p δ * dualNorm p w`. -/
theorem dotProduct_le_mul_dualNorm {n : ℕ} (p : Seminorm ℝ (Fin n → ℝ)) (w δ : Fin n → ℝ)
    (hbdd : BddAbove ((fun v : Fin n → ℝ ↦ w ⬝ᵥ v) '' uncertaintyBall p 1)) :
    w ⬝ᵥ δ ≤ p δ * dualNorm p w := by
  have hp0 : 0 ≤ p δ := apply_nonneg p δ
  rcases eq_or_lt_of_le hp0 with hpz | hppos
  · have hle0 : w ⬝ᵥ δ ≤ 0 := by
      by_contra hgt
      push Not at hgt
      set t : ℝ := (dualNorm p w + 1) / (w ⬝ᵥ δ)
      have hdn : 0 ≤ dualNorm p w := zero_le_dualNorm p w hbdd
      have ht : 0 < t := div_pos (by linarith) hgt
      have hmem : t • δ ∈ uncertaintyBall p 1 := by
        rw [mem_uncertaintyBall_iff, map_smul_eq_mul, ← hpz, mul_zero]
        exact zero_le_one
      have hle := le_csSup hbdd ⟨t • δ, hmem, rfl⟩
      dsimp only at hle
      rw [← dualNorm_def, dotProduct_smul, smul_eq_mul] at hle
      have hcalc : t * (w ⬝ᵥ δ) = dualNorm p w + 1 := div_mul_cancel₀ _ (ne_of_gt hgt)
      linarith
    rw [← hpz, zero_mul]
    exact hle0
  · set v : Fin n → ℝ := (p δ)⁻¹ • δ
    have hv : v ∈ uncertaintyBall p 1 := by
      rw [mem_uncertaintyBall_iff, map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hp0),
        inv_mul_cancel₀ (ne_of_gt hppos)]
    have hle : w ⬝ᵥ v ≤ dualNorm p w := by
      rw [dualNorm_def]
      exact le_csSup hbdd ⟨v, hv, rfl⟩
    have hmul := mul_le_mul_of_nonneg_left hle hp0
    have hvec : p δ * (w ⬝ᵥ v) = w ⬝ᵥ δ := by
      simp [v, dotProduct_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hppos)]
    rwa [hvec] at hmul

/-- Symmetry `dualNorm p (-w) = dualNorm p w`. -/
lemma dualNorm_neg {n : ℕ} (p : Seminorm ℝ (Fin n → ℝ)) (w : Fin n → ℝ) :
    dualNorm p (-w) = dualNorm p w := by
  rw [dualNorm_def, dualNorm_def]
  congr 1
  ext y
  simp only [Set.mem_image, mem_uncertaintyBall_iff]
  constructor
  · rintro ⟨δ, hδ, rfl⟩
    refine ⟨-δ, by simpa using hδ, ?_⟩
    simp
  · rintro ⟨δ, hδ, rfl⟩
    refine ⟨-δ, by simpa using hδ, ?_⟩
    simp

/-- Worst-case maximization over `U^i = {δ | p δ ≤ r}`:
`sup_{δ ∈ U^i} w^⊤ (x + δ) = w^⊤ x + r ‖w‖_*`. -/
theorem sup_dotProduct_uncertaintyBall_eq {n : ℕ} (p : Seminorm ℝ (Fin n → ℝ))
    (w x : Fin n → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hbdd1 : BddAbove ((fun v : Fin n → ℝ ↦ w ⬝ᵥ v) '' uncertaintyBall p 1))
    (hbddr : BddAbove ((fun δ : Fin n → ℝ ↦ w ⬝ᵥ (x + δ)) '' uncertaintyBall p r)) :
    sSup ((fun δ : Fin n → ℝ ↦ w ⬝ᵥ (x + δ)) '' uncertaintyBall p r) =
      w ⬝ᵥ x + r * dualNorm p w := by
  apply le_antisymm
  · refine csSup_le ((uncertaintyBall_nonempty p hr).image _) ?_
    rintro _ ⟨δ, hδ, rfl⟩
    dsimp only
    rw [dotProduct_add]
    have h1 := dotProduct_le_mul_dualNorm p w δ hbdd1
    have h2 : p δ * dualNorm p w ≤ r * dualNorm p w :=
      mul_le_mul_of_nonneg_right hδ (zero_le_dualNorm p w hbdd1)
    linarith
  · rcases eq_or_lt_of_le hr with rfl | hrpos
    · have h0 : w ⬝ᵥ (x + 0) ∈ (fun δ ↦ w ⬝ᵥ (x + δ)) '' uncertaintyBall p 0 :=
        ⟨0, zero_mem_uncertaintyBall p le_rfl, rfl⟩
      have hle := le_csSup hbddr h0
      simpa using hle
    · rw [add_comm, ← le_sub_iff_add_le, mul_comm, ← le_div_iff₀ hrpos, dualNorm_def]
      refine csSup_le ((uncertaintyBall_nonempty p zero_le_one).image _) ?_
      rintro _ ⟨v, hv, rfl⟩
      dsimp only
      rw [le_div_iff₀ hrpos, mul_comm, le_sub_iff_add_le]
      have hrv : r • v ∈ uncertaintyBall p r := by
        rw [mem_uncertaintyBall_iff, map_smul_eq_mul, Real.norm_of_nonneg hr]
        exact mul_le_of_le_one_right hr hv
      have hle := le_csSup hbddr ⟨r • v, hrv, rfl⟩
      dsimp only at hle
      have hlin : w ⬝ᵥ (x + r • v) = w ⬝ᵥ x + r * (w ⬝ᵥ v) := by
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
      linarith

/-- Worst-case minimization over `U^i = {δ | p δ ≤ r}`:
`inf_{δ ∈ U^i} w^⊤ (x + δ) = w^⊤ x - r ‖w‖_*`. -/
theorem inf_dotProduct_uncertaintyBall_eq {n : ℕ} (p : Seminorm ℝ (Fin n → ℝ))
    (w x : Fin n → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hbdd1 : BddAbove ((fun v : Fin n → ℝ ↦ (-w) ⬝ᵥ v) '' uncertaintyBall p 1))
    (hbddr : BddAbove ((fun δ : Fin n → ℝ ↦ (-w) ⬝ᵥ (x + δ)) '' uncertaintyBall p r)) :
    sInf ((fun δ : Fin n → ℝ ↦ w ⬝ᵥ (x + δ)) '' uncertaintyBall p r) =
      w ⬝ᵥ x - r * dualNorm p w := by
  have himg : (fun δ : Fin n → ℝ ↦ w ⬝ᵥ (x + δ)) '' uncertaintyBall p r =
      -((fun δ : Fin n → ℝ ↦ (-w) ⬝ᵥ (x + δ)) '' uncertaintyBall p r) := by
    ext y
    simp only [Set.mem_image, Set.mem_neg, mem_uncertaintyBall_iff]
    constructor
    · rintro ⟨δ, hδ, rfl⟩
      refine ⟨δ, hδ, ?_⟩
      simp [add_comm]
    · rintro ⟨δ, hδ, hy⟩
      refine ⟨δ, hδ, ?_⟩
      have hy' : w ⬝ᵥ (x + δ) = -((-w) ⬝ᵥ (x + δ)) := by simp [add_comm]
      linarith
  have hsup := sup_dotProduct_uncertaintyBall_eq p (-w) x hr hbdd1 hbddr
  rw [himg, Real.sInf_neg, hsup, dualNorm_neg, neg_dotProduct]
  linarith

/-- If the first-layer activation pattern is invariant under perturbation `δ`, then every layer
activation `bdnnLayerOut P (x + δ) k` is invariant (Section 3, line 468). -/
theorem firstLayer_invariant_implies_layerOut_invariant {K : ℕ} {d : Fin (K + 1) → ℕ}
    (P : BDNNParams K d) (x δ : Fin (d 0) → ℝ)
    (h0 : ∀ hK : 0 < K, bdnnLayerOut P (x + δ) ⟨0, hK⟩ = bdnnLayerOut P x ⟨0, hK⟩)
    (k : Fin K) : bdnnLayerOut P (x + δ) k = bdnnLayerOut P x k := by
  rcases k with ⟨k, hk⟩
  induction k with
  | zero => exact h0 hk
  | succ k ih =>
      rw [bdnnLayerOut_succ, bdnnLayerOut_succ, ih (Nat.lt_of_succ_lt hk)]

/-- If the first-layer activation is invariant across `U^i`, then the full BDNN evaluation `f`
and predicted class are invariant across all perturbations `δ ∈ U^i`. -/
theorem firstLayer_invariant_implies_bdnn_invariant {K : ℕ} [NeZero K] {d : Fin (K + 1) → ℕ}
    (P : BDNNParams K d) (x : Fin (d 0) → ℝ) (U : Set (Fin (d 0) → ℝ))
    (h0 : ∀ δ ∈ U, ∀ hK : 0 < K, bdnnLayerOut P (x + δ) ⟨0, hK⟩ = bdnnLayerOut P x ⟨0, hK⟩)
    {δ : Fin (d 0) → ℝ} (hδ : δ ∈ U) :
    bdnnEval P (x + δ) = bdnnEval P x := by
  rw [bdnnEval_def, bdnnEval_def]
  have hlayer := firstLayer_invariant_implies_layerOut_invariant P x δ (h0 δ hδ)
    ⟨K - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne K)) Nat.zero_lt_one⟩
  rw [hlayer]

theorem firstLayer_invariant_implies_predictedClass_invariant {K : ℕ} [NeZero K]
    {d : Fin (K + 1) → ℕ} (hd : d (Fin.last K) = 2) (P : BDNNParams K d)
    (x : Fin (d 0) → ℝ) (U : Set (Fin (d 0) → ℝ))
    (h0 : ∀ δ ∈ U, ∀ hK : 0 < K, bdnnLayerOut P (x + δ) ⟨0, hK⟩ = bdnnLayerOut P x ⟨0, hK⟩)
    {δ : Fin (d 0) → ℝ} (hδ : δ ∈ U) :
    predictedClass (hd ▸ bdnnEval P (x + δ)) = predictedClass (hd ▸ bdnnEval P x) := by
  rw [firstLayer_invariant_implies_bdnn_invariant P x U h0 hδ]

/-- Feasibility predicate for the robust BDNN mixed-integer formulation (Equation (13)) with
uncertainty seminorm `p`, radii `r_vec : Fin m → ℝ`, and Big-M constants `M1 : Fin m → ℝ` and
`M_hidden : Fin K → ℝ`. -/
def IsRobustMINLPFeasible {K m : ℕ} {d : Fin (K + 1) → ℕ}
    (p : Seminorm ℝ (Fin (d 0) → ℝ)) (r_vec : Fin m → ℝ)
    (M1 : Fin m → ℝ) (M_hidden : Fin K → ℝ)
    (x : Fin m → Fin (d 0) → ℝ) (P : BDNNParams K d)
    (u : Fin m → (k : Fin K) → Fin (d k.succ) → ℝ) : Prop :=
  IsUnitBoxParams P ∧
  (∀ (i : Fin m) (k : Fin K), IsBinaryVec (u i k)) ∧
  (∀ (hK : 0 < K) (i : Fin m) (j : Fin (d (⟨0, hK⟩ : Fin K).succ)),
    (P.W ⟨0, hK⟩ *ᵥ x i) j + r_vec i * dualNorm p (P.W ⟨0, hK⟩ j) <
      M1 i * u i ⟨0, hK⟩ j + P.lam ⟨0, hK⟩ ∧
    (P.W ⟨0, hK⟩ *ᵥ x i) j - r_vec i * dualNorm p (P.W ⟨0, hK⟩ j) ≥
      M1 i * (u i ⟨0, hK⟩ j - 1) + P.lam ⟨0, hK⟩) ∧
  (∀ (k : ℕ) (hk : k + 1 < K) (i : Fin m) (j : Fin (d (⟨k + 1, hk⟩ : Fin K).succ)),
    (P.W ⟨k + 1, hk⟩ *ᵥ u i ⟨k, Nat.lt_of_succ_lt hk⟩) j <
      M_hidden ⟨k + 1, hk⟩ * u i ⟨k + 1, hk⟩ j + P.lam ⟨k + 1, hk⟩ ∧
    (P.W ⟨k + 1, hk⟩ *ᵥ u i ⟨k, Nat.lt_of_succ_lt hk⟩) j ≥
      M_hidden ⟨k + 1, hk⟩ * (u i ⟨k + 1, hk⟩ j - 1) + P.lam ⟨k + 1, hk⟩)

lemma isRobustMINLPFeasible_def {K m : ℕ} {d : Fin (K + 1) → ℕ}
    (p : Seminorm ℝ (Fin (d 0) → ℝ)) (r_vec : Fin m → ℝ)
    (M1 : Fin m → ℝ) (M_hidden : Fin K → ℝ)
    (x : Fin m → Fin (d 0) → ℝ) (P : BDNNParams K d)
    (u : Fin m → (k : Fin K) → Fin (d k.succ) → ℝ) :
    IsRobustMINLPFeasible p r_vec M1 M_hidden x P u ↔
      IsUnitBoxParams P ∧
      (∀ (i : Fin m) (k : Fin K), IsBinaryVec (u i k)) ∧
      (∀ (hK : 0 < K) (i : Fin m) (j : Fin (d (⟨0, hK⟩ : Fin K).succ)),
        (P.W ⟨0, hK⟩ *ᵥ x i) j + r_vec i * dualNorm p (P.W ⟨0, hK⟩ j) <
          M1 i * u i ⟨0, hK⟩ j + P.lam ⟨0, hK⟩ ∧
        (P.W ⟨0, hK⟩ *ᵥ x i) j - r_vec i * dualNorm p (P.W ⟨0, hK⟩ j) ≥
          M1 i * (u i ⟨0, hK⟩ j - 1) + P.lam ⟨0, hK⟩) ∧
      (∀ (k : ℕ) (hk : k + 1 < K) (i : Fin m) (j : Fin (d (⟨k + 1, hk⟩ : Fin K).succ)),
        (P.W ⟨k + 1, hk⟩ *ᵥ u i ⟨k, Nat.lt_of_succ_lt hk⟩) j <
          M_hidden ⟨k + 1, hk⟩ * u i ⟨k + 1, hk⟩ j + P.lam ⟨k + 1, hk⟩ ∧
        (P.W ⟨k + 1, hk⟩ *ᵥ u i ⟨k, Nat.lt_of_succ_lt hk⟩) j ≥
          M_hidden ⟨k + 1, hk⟩ * (u i ⟨k + 1, hk⟩ j - 1) + P.lam ⟨k + 1, hk⟩) :=
  Iff.rfl

/-- **Certified Robustness Theorem (Equation (13))**: every feasible solution `(P, u)` of the
robust BDNN formulation satisfies `bdnnLayerOut P (x i + δ) k = u i k` for ALL samples `i`, ALL
perturbations `δ ∈ U^i = {δ | p δ ≤ r_vec i}`, and ALL layers `k`, certifying adversarial
invariance of the trained BDNN across `U = U^1 × ... × U^m`. -/
theorem robustMINLP_certifies_layerOut {K m : ℕ} {d : Fin (K + 1) → ℕ}
    {p : Seminorm ℝ (Fin (d 0) → ℝ)} {r_vec : Fin m → ℝ}
    {M1 : Fin m → ℝ} {M_hidden : Fin K → ℝ}
    {x : Fin m → Fin (d 0) → ℝ} {P : BDNNParams K d}
    {u : Fin m → (k : Fin K) → Fin (d k.succ) → ℝ}
    (hbdd : ∀ (hK : 0 < K) (j : Fin (d (⟨0, hK⟩ : Fin K).succ)),
      BddAbove ((fun v : Fin (d 0) → ℝ ↦ (P.W ⟨0, hK⟩ j) ⬝ᵥ v) '' uncertaintyBall p 1))
    (hfeas : IsRobustMINLPFeasible p r_vec M1 M_hidden x P u)
    (i : Fin m) {δ : Fin (d 0) → ℝ} (hδ : δ ∈ uncertaintyBall p (r_vec i))
    (k : Fin K) :
    bdnnLayerOut P (x i + δ) k = u i k := by
  rcases hfeas with ⟨_, hbin, hfirst, hrest⟩
  rcases k with ⟨k, hk⟩
  induction k with
  | zero =>
      ext j
      rw [bdnnLayerOut_zero]
      have h0eq : (⟨0, hk⟩ : Fin K).castSucc = 0 := rfl
      rw [bdnnLayerStep_apply (P.W ⟨0, hk⟩) (P.lam ⟨0, hk⟩)
        (h0eq ▸ (x i + δ)) j]
      obtain ⟨hlt_ub, hge_lb⟩ := hfirst hk i j
      have hdot : (P.W ⟨0, hk⟩ *ᵥ (h0eq ▸ (x i + δ))) j =
          (P.W ⟨0, hk⟩ *ᵥ x i) j + (P.W ⟨0, hk⟩ j) ⬝ᵥ δ := by
        simp only [Matrix.mulVec]
        exact dotProduct_add _ _ _
      have hpert : (P.W ⟨0, hk⟩ j) ⬝ᵥ δ ≤ r_vec i * dualNorm p (P.W ⟨0, hk⟩ j) := by
        have h1 := dotProduct_le_mul_dualNorm p (P.W ⟨0, hk⟩ j) δ (hbdd hk j)
        have h2 : p δ * dualNorm p (P.W ⟨0, hk⟩ j) ≤ r_vec i * dualNorm p (P.W ⟨0, hk⟩ j) :=
          mul_le_mul_of_nonneg_right hδ (zero_le_dualNorm p _ (hbdd hk j))
        exact le_trans h1 h2
      have hpert_neg : -(r_vec i * dualNorm p (P.W ⟨0, hk⟩ j)) ≤ (P.W ⟨0, hk⟩ j) ⬝ᵥ δ := by
        have h1 := dotProduct_le_mul_dualNorm p (P.W ⟨0, hk⟩ j) (-δ) (hbdd hk j)
        have h2 : p (-δ) * dualNorm p (P.W ⟨0, hk⟩ j) ≤ r_vec i * dualNorm p (P.W ⟨0, hk⟩ j) := by
          rw [map_neg_eq_map]
          exact mul_le_mul_of_nonneg_right hδ (zero_le_dualNorm p _ (hbdd hk j))
        have hneg : (P.W ⟨0, hk⟩ j) ⬝ᵥ (-δ) = -((P.W ⟨0, hk⟩ j) ⬝ᵥ δ) := dotProduct_neg _ _
        exact neg_le.mp (le_trans (hneg ▸ h1) h2)
      rcases (isBinary_def _).mp ((isBinaryVec_def _).mp (hbin i ⟨0, hk⟩) j) with hu0 | hu1
      · rw [hu0] at hlt_ub ⊢
        apply stepAct_of_lt
        linarith
      · rw [hu1] at hge_lb ⊢
        apply stepAct_of_le
        linarith
  | succ k ih =>
      ext j
      rw [bdnnLayerOut_succ, bdnnLayerStep_apply, ih (Nat.lt_of_succ_lt hk)]
      obtain ⟨hlt_ub, hge_lb⟩ := hrest k hk i j
      rcases (isBinary_def _).mp ((isBinaryVec_def _).mp (hbin i ⟨k + 1, hk⟩) j) with hu0 | hu1
      · rw [hu0] at hlt_ub ⊢
        apply stepAct_of_lt
        linarith
      · rw [hu1] at hge_lb ⊢
        apply stepAct_of_le
        linarith

theorem robustMINLP_certifies_bdnnEval {K m : ℕ} [NeZero K] {d : Fin (K + 1) → ℕ}
    {p : Seminorm ℝ (Fin (d 0) → ℝ)} {r_vec : Fin m → ℝ}
    {M1 : Fin m → ℝ} {M_hidden : Fin K → ℝ}
    {x : Fin m → Fin (d 0) → ℝ} {P : BDNNParams K d}
    {u : Fin m → (k : Fin K) → Fin (d k.succ) → ℝ}
    (hr : ∀ i : Fin m, 0 ≤ r_vec i)
    (hbdd : ∀ (hK : 0 < K) (j : Fin (d (⟨0, hK⟩ : Fin K).succ)),
      BddAbove ((fun v : Fin (d 0) → ℝ ↦ (P.W ⟨0, hK⟩ j) ⬝ᵥ v) '' uncertaintyBall p 1))
    (hfeas : IsRobustMINLPFeasible p r_vec M1 M_hidden x P u)
    (i : Fin m) {δ : Fin (d 0) → ℝ} (hδ : δ ∈ uncertaintyBall p (r_vec i)) :
    bdnnEval P (x i + δ) = bdnnEval P (x i) := by
  refine firstLayer_invariant_implies_bdnn_invariant P (x i) (uncertaintyBall p (r_vec i))
    (fun δ' hδ' hK ↦ ?_) hδ
  have h1 := robustMINLP_certifies_layerOut hbdd hfeas i hδ' ⟨0, hK⟩
  have h0 := robustMINLP_certifies_layerOut hbdd hfeas i
    (zero_mem_uncertaintyBall p (hr i)) ⟨0, hK⟩
  rw [add_zero] at h0
  rw [h1, h0]

/-- Standard `ℓ_∞` norm on `Fin n → ℝ` as a `Seminorm`, whose dual norm is the `ℓ_1` norm
`∑ l, |w l|` (Section 3, lines 468 and 495). -/
noncomputable def linftySeminorm (n : ℕ) : Seminorm ℝ (Fin n → ℝ) :=
  normSeminorm ℝ (Fin n → ℝ)

lemma linftySeminorm_apply {n : ℕ} (v : Fin n → ℝ) : linftySeminorm n v = ‖v‖ := by
  simp [linftySeminorm]

/-- The dual norm of the `ℓ_∞` norm on `ℝ^n` is the `ℓ_1` norm `‖w‖_1 = ∑ l, |w l|`. -/
theorem dualNorm_linftySeminorm_eq {n : ℕ} (w : Fin n → ℝ) :
    dualNorm (linftySeminorm n) w = ∑ l : Fin n, |w l| := by
  rw [dualNorm_def]
  have hub : ∀ b ∈ (fun δ : Fin n → ℝ ↦ w ⬝ᵥ δ) '' uncertaintyBall (linftySeminorm n) 1,
      b ≤ ∑ l : Fin n, |w l| := by
    rintro _ ⟨δ, hδ, rfl⟩
    rw [mem_uncertaintyBall_iff, linftySeminorm_apply] at hδ
    calc w ⬝ᵥ δ = ∑ l : Fin n, w l * δ l := rfl
      _ ≤ ∑ l : Fin n, |w l * δ l| := Finset.sum_le_sum fun l _ ↦ le_abs_self _
      _ = ∑ l : Fin n, |w l| * |δ l| := by simp [abs_mul]
      _ ≤ ∑ l : Fin n, |w l| * 1 := by
          refine Finset.sum_le_sum fun l _ ↦
            mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hl : ‖δ l‖ ≤ ‖δ‖ := norm_le_pi_norm δ l
          rw [Real.norm_eq_abs] at hl
          exact le_trans hl hδ
      _ = ∑ l : Fin n, |w l| := by simp
  have hbdd : BddAbove ((fun δ : Fin n → ℝ ↦ w ⬝ᵥ δ) '' uncertaintyBall (linftySeminorm n) 1) :=
    ⟨∑ l : Fin n, |w l|, hub⟩
  apply le_antisymm
  · exact csSup_le ((uncertaintyBall_nonempty _ zero_le_one).image _) hub
  · let δStar : Fin n → ℝ := fun l ↦ if 0 ≤ w l then 1 else -1
    have hmem : δStar ∈ uncertaintyBall (linftySeminorm n) 1 := by
      rw [mem_uncertaintyBall_iff, linftySeminorm_apply, pi_norm_le_iff_of_nonneg zero_le_one]
      intro l
      dsimp only [δStar]
      split_ifs <;> simp
    have hdot : w ⬝ᵥ δStar = ∑ l : Fin n, |w l| := by
      change ∑ l : Fin n, w l * δStar l = ∑ l : Fin n, |w l|
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      dsimp only [δStar]
      split_ifs with hl
      · rw [mul_one, abs_of_nonneg hl]
      · push Not at hl
        rw [mul_neg_one, abs_of_neg hl]
    rw [← hdot]
    exact le_csSup hbdd ⟨δStar, hmem, rfl⟩

end

end Papers.arxiv_2110_11382
