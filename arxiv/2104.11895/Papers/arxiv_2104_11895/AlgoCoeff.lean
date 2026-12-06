module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiyu Liang, Ruoyu Sun, R. Srikant,
   "Achieving Small Test Error in Mildly Overparameterized Neural Networks", arXiv:2104.11895
   (v1), https://arxiv.org/abs/2104.11895. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11895.Defs

import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic

/-!
# Regularization Coefficient Update Algorithm

Formalization of Algorithm `algo::coeff` and Problems `problem::1`, `problem::2`, and `problem::3`
from Section 4 and Appendix E of *Achieving Small Test Error in Mildly Overparameterized Neural
Networks* (`arXiv:2104.11895v1`).

## Main declarations

- `Papers.arxiv_2104_11895.blockIndices`: index block `{j : Fin m | j ≡ s (mod d - r + 1)}`
  sharing the `s`-th periodic mask template `φ_s`.
- `Papers.arxiv_2104_11895.card_blockIndices_ge`: each periodic mask block has cardinality at
  least `n + 1` whenever `m ≥ (n + 1)(d - r + 1)`.
- `Papers.arxiv_2104_11895.solve_subspace_problem`: subspace orthogonal-complement construction
  solving `problem::3` in `ℝ^Q` for `Q ≥ n + 1`.
- `Papers.arxiv_2104_11895.solve_block_problem`: blockwise reduction solving `problem::2`.
- `Papers.arxiv_2104_11895.exists_algoCoeffUpdate`,
  `Papers.arxiv_2104_11895.algoCoeffUpdate`,
  `Papers.arxiv_2104_11895.algoCoeffUpdate_spec`: explicit coefficient update `λ(k)` solving
  `problem::1` and Algorithm `algo::coeff`.

## Source correspondence

- Section 4 (`algorithm::coeff` / `algo::coeff`, `text.tex:629-639`): regularizer coefficient
  update conditions.
- Appendix E (`problem::1`, `problem::2`, `problem::3`, `text.tex:1428-1548`): reduction to
  blockwise subspace distance lower bounds and orthogonal-complement sign-split construction.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Real InnerProductSpace BigOperators

namespace Papers.arxiv_2104_11895

/-- Index subset `{j : Fin m | j ≡ s (mod d - r + 1)}` of neurons sharing the `s`-th periodic
mask template `φ_s` (Appendix E, Notation, `text.tex:1446`). -/
@[nolint defsWithUnderscore]
def blockIndices (d r m : ℕ) (s : Fin (d - r + 1)) : Finset (Fin m) :=
  Finset.univ.filter fun j : Fin m ↦ j.1 % (d - r + 1) = s.1

lemma blockIndices_def (d r m : ℕ) (s : Fin (d - r + 1)) :
    blockIndices d r m s = Finset.univ.filter fun j : Fin m ↦ j.1 % (d - r + 1) = s.1 := by
  rw [blockIndices]

@[simp]
lemma mem_blockIndices {d r m : ℕ} (s : Fin (d - r + 1)) (j : Fin m) :
    j ∈ blockIndices d r m s ↔ j.1 % (d - r + 1) = s.1 := by
  simp [blockIndices]

/-- When `m ≥ (n + 1)(d - r + 1)`, each periodic mask block contains at least `n + 1` neuron
indices (`text.tex:1471`). -/
lemma card_blockIndices_ge {n d r m : ℕ} (hm : (n + 1) * (d - r + 1) ≤ m)
    (s : Fin (d - r + 1)) : n + 1 ≤ (blockIndices d r m s).card := by
  let p := d - r + 1
  have hp : 0 < p := Nat.succ_pos _
  have hs_lt : s.1 < p := s.2
  have hlt : ∀ k : Fin (n + 1), k.1 * p + s.1 < m := by
    intro k
    have hk : k.1 + 1 ≤ n + 1 := k.2
    calc k.1 * p + s.1 < k.1 * p + p := Nat.add_lt_add_left hs_lt _
      _ = (k.1 + 1) * p := by ring
      _ ≤ (n + 1) * p := Nat.mul_le_mul_right p hk
      _ ≤ m := hm
  let f : Fin (n + 1) → Fin m := fun k ↦ ⟨k.1 * p + s.1, hlt k⟩
  have hcard : (Finset.univ : Finset (Fin (n + 1))).card ≤ (blockIndices d r m s).card := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro k _
      simp only [Finset.mem_coe, mem_blockIndices, f]
      change (k.1 * p + s.1) % p = s.1
      rw [mul_comm k.1 p, Nat.mul_add_mod, Nat.mod_eq_of_lt hs_lt]
    · intro k₁ _ k₂ _ heq
      have hval : k₁.1 * p + s.1 = k₂.1 * p + s.1 := congrArg Fin.val heq
      have hmul : k₁.1 * p = k₂.1 * p := Nat.add_right_cancel hval
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hp hmul)
  simpa using hcard

/-- Partition of a sum over `Fin m` into the `d - r + 1` periodic mask blocks (`text.tex:1471`). -/
lemma sum_univ_eq_sum_blockIndices (d r m : ℕ) (f : Fin m → ℝ) :
    ∑ j : Fin m, f j = ∑ s : Fin (d - r + 1), ∑ j ∈ blockIndices d r m s, f j := by
  let key : Fin m → Fin (d - r + 1) :=
    fun j ↦ ⟨j.1 % (d - r + 1), Nat.mod_lt j.1 (Nat.succ_pos _)⟩
  rw [← Finset.sum_fiberwise Finset.univ key f]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 1

private def posPart (r : ℝ) : ℝ := if 0 < r then r else 0

private def negPart (r : ℝ) : ℝ := if r < 0 then r else 0

private lemma posPart_nonneg (r : ℝ) : 0 ≤ posPart r := by
  dsimp [posPart]; split_ifs with h <;> linarith

private lemma negPart_nonpos (r : ℝ) : negPart r ≤ 0 := by
  dsimp [negPart]; split_ifs with h <;> linarith

private lemma abs_posPart_le (r : ℝ) : |posPart r| ≤ |r| := by
  dsimp [posPart]
  split_ifs with h
  · exact le_rfl
  · simp [abs_nonneg]

private lemma abs_negPart_le (r : ℝ) : |negPart r| ≤ |r| := by
  dsimp [negPart]
  split_ifs with h
  · exact le_rfl
  · simp [abs_nonneg]

private lemma mul_posPart_eq_sq (r : ℝ) : r * posPart r = posPart r ^ 2 := by
  dsimp [posPart]; split_ifs <;> ring

private lemma mul_negPart_eq_sq (r : ℝ) : r * negPart r = negPart r ^ 2 := by
  dsimp [negPart]; split_ifs <;> ring

private lemma sq_eq_posPart_sq_add_negPart_sq (r : ℝ) :
    r ^ 2 = posPart r ^ 2 + negPart r ^ 2 := by
  rcases lt_trichotomy r 0 with h | rfl | h
  · have hnot : ¬ (0 < r) := not_lt.mpr h.le
    simp [posPart, negPart, h, hnot]
  · simp [posPart, negPart]
  · have hnot : ¬ (r < 0) := not_lt.mpr h.le
    simp [posPart, negPart, h, hnot]

/-- **Subspace Regularizer Selection (`problem::3`, Appendix E, `text.tex:1472-1545`)**:
given `n` vectors `q_1, ..., q_n ∈ ℝ^Q` with `Q ≥ n + 1`, `K > 0`, `lambda0 > 0`, and
`rho_old ∈ ℝ^Q`, there exists `rho ∈ ℝ^Q` at Euclidean distance `≥ lambda0 / (8 K)` from
`span{q_1, ..., q_n}` satisfying `rho ≤ rho_old` and `‖rho - rho_old‖_∞ ≤ lambda0 / (2 K)`. -/
theorem solve_subspace_problem {n Q K : ℕ} (hQ : n + 1 ≤ Q) (hK : 0 < K)
    {lambda0 : ℝ} (hlambda0 : 0 < lambda0)
    (q : Fin n → EuclideanSpace ℝ (Fin Q)) (rho_old : Fin Q → ℝ) :
    ∃ rho : Fin Q → ℝ,
      (∀ p : Fin n → ℝ,
        (lambda0 / (8 * (K : ℝ))) ^ 2 ≤
          ∑ j : Fin Q, (rho j - ∑ i : Fin n, p i * q i j) ^ 2) ∧
      (∀ j : Fin Q, rho j ≤ rho_old j) ∧
      (∀ j : Fin Q, |rho j - rho_old j| ≤ lambda0 / (2 * (K : ℝ))) := by
  let s : Finset (EuclideanSpace ℝ (Fin Q)) := Finset.univ.image q
  have hcard : s.card < Module.finrank ℝ (EuclideanSpace ℝ (Fin Q)) := by
    rw [finrank_euclideanSpace_fin]
    calc s.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n := by simp
      _ < n + 1 := Nat.lt_succ_self n
      _ ≤ Q := hQ
  obtain ⟨v, hv_norm, hv_orth⟩ :=
    TauCeti.exists_norm_eq_one_forall_inner_eq_zero_of_card_lt_finrank s hcard
  have hvq : ∀ i : Fin n, ⟪v, q i⟫_ℝ = 0 := fun i ↦ by
    rw [real_inner_comm]
    exact hv_orth (q i) (Finset.mem_image_of_mem q (Finset.mem_univ i))
  have hdist : ∀ (w : EuclideanSpace ℝ (Fin Q)) (p : Fin n → ℝ),
      ⟪v, w⟫_ℝ ^ 2 ≤ ∑ j : Fin Q, (w.ofLp j - ∑ i : Fin n, p i * q i j) ^ 2 := by
    intro w p
    have hinner_eq : ⟪v, w - ∑ i : Fin n, p i • q i⟫_ℝ = ⟪v, w⟫_ℝ := by
      rw [inner_sub_right, inner_sum]
      have h0 : ∑ i : Fin n, ⟪v, p i • q i⟫_ℝ = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [inner_smul_right, hvq i, mul_zero]
      rw [h0, sub_zero]
    have hcs : |⟪v, w⟫_ℝ| ≤ ‖w - ∑ i : Fin n, p i • q i‖ := by
      rw [← hinner_eq]
      simpa [hv_norm] using abs_real_inner_le_norm v (w - ∑ i : Fin n, p i • q i)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
    rw [sq_abs, EuclideanSpace.norm_sq_eq] at hsq
    refine hsq.trans_eq ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  let rhoVec : EuclideanSpace ℝ (Fin Q) := WithLp.toLp 2 rho_old
  let thresh : ℝ := lambda0 / (8 * (K : ℝ))
  let step : ℝ := lambda0 / (2 * (K : ℝ))
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hthresh_nn : 0 ≤ thresh := by positivity
  have hstep_nn : 0 ≤ step := by positivity
  have hstep_eq : step = 4 * thresh := by
    dsimp [step, thresh]
    field_simp
    norm_num
  by_cases hcase : thresh ≤ |⟪v, rhoVec⟫_ℝ|
  · refine ⟨rho_old, fun p ↦ ?_, fun _ ↦ le_rfl, fun _ ↦ ?_⟩
    · calc thresh ^ 2 ≤ |⟪v, rhoVec⟫_ℝ| ^ 2 := pow_le_pow_left₀ hthresh_nn hcase 2
        _ = ⟪v, rhoVec⟫_ℝ ^ 2 := sq_abs _
        _ ≤ ∑ j : Fin Q, (rho_old j - ∑ i : Fin n, p i * q i j) ^ 2 := hdist rhoVec p
    · simpa [sub_self, abs_zero] using hstep_nn
  · push Not at hcase
    have hv_sq : ∑ j : Fin Q, v.ofLp j ^ 2 = 1 := by
      have h1 := EuclideanSpace.norm_sq_eq v
      rw [hv_norm, one_pow] at h1
      simpa [Real.norm_eq_abs, sq_abs] using h1.symm
    have hv_coord : ∀ j : Fin Q, |v.ofLp j| ≤ 1 := fun j ↦ by
      have hle : v.ofLp j ^ 2 ≤ ∑ k : Fin Q, v.ofLp k ^ 2 :=
        Finset.single_le_sum (fun k _ ↦ sq_nonneg (v.ofLp k)) (Finset.mem_univ j)
      rw [hv_sq] at hle
      nlinarith [sq_abs (v.ofLp j), abs_nonneg (v.ofLp j)]
    have hsplit_one :
        (∑ j : Fin Q, posPart (v.ofLp j) ^ 2) + (∑ j : Fin Q, negPart (v.ofLp j) ^ 2) = 1 := by
      rw [← Finset.sum_add_distrib]
      exact (Finset.sum_congr rfl fun j _ ↦ (sq_eq_posPart_sq_add_negPart_sq (v.ofLp j)).symm).trans
        hv_sq
    by_cases hpos : (1 / 2 : ℝ) ≤ ∑ j : Fin Q, posPart (v.ofLp j) ^ 2
    · let rho : Fin Q → ℝ := fun j ↦ rho_old j - step * posPart (v.ofLp j)
      refine ⟨rho, fun p ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
      · let w : EuclideanSpace ℝ (Fin Q) := WithLp.toLp 2 rho
        have hw_inner : ⟪v, w⟫_ℝ = ⟪v, rhoVec⟫_ℝ - step * ∑ j : Fin Q, posPart (v.ofLp j) ^ 2 := by
          simp only [w, rhoVec, rho, EuclideanSpace.inner_eq_star_dotProduct,
            star_trivial, dotProduct]
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hmul := mul_posPart_eq_sq (v.ofLp j)
          calc (rho_old j - step * posPart (v.ofLp j)) * v.ofLp j
              = rho_old j * v.ofLp j - step * (v.ofLp j * posPart (v.ofLp j)) := by ring
            _ = rho_old j * v.ofLp j - step * posPart (v.ofLp j) ^ 2 := by rw [hmul]
        have hstep_ge : 2 * thresh ≤ step * ∑ j : Fin Q, posPart (v.ofLp j) ^ 2 := by
          calc 2 * thresh = step * (1 / 2 : ℝ) := by rw [hstep_eq]; ring
            _ ≤ step * ∑ j : Fin Q, posPart (v.ofLp j) ^ 2 :=
                mul_le_mul_of_nonneg_left hpos hstep_nn
        have hr_le : ⟪v, rhoVec⟫_ℝ ≤ thresh := (le_abs_self _).trans hcase.le
        have hw_le : ⟪v, w⟫_ℝ ≤ -thresh := by linarith
        have habs_ge : thresh ≤ |⟪v, w⟫_ℝ| := by
          calc thresh ≤ -⟪v, w⟫_ℝ := by linarith
            _ ≤ |⟪v, w⟫_ℝ| := neg_le_abs _
        calc thresh ^ 2 ≤ |⟪v, w⟫_ℝ| ^ 2 := pow_le_pow_left₀ hthresh_nn habs_ge 2
          _ = ⟪v, w⟫_ℝ ^ 2 := sq_abs _
          _ ≤ ∑ j : Fin Q, (rho j - ∑ i : Fin n, p i * q i j) ^ 2 := hdist w p
      · exact sub_le_self _ (mul_nonneg hstep_nn (posPart_nonneg _))
      · dsimp [rho]
        rw [sub_sub_cancel_left, abs_neg, abs_mul, abs_of_nonneg hstep_nn]
        calc step * |posPart (v.ofLp j)| ≤ step * 1 :=
              mul_le_mul_of_nonneg_left ((abs_posPart_le _).trans (hv_coord j)) hstep_nn
          _ = step := mul_one step
    · have hneg : (1 / 2 : ℝ) ≤ ∑ j : Fin Q, negPart (v.ofLp j) ^ 2 := by linarith
      let rho : Fin Q → ℝ := fun j ↦ rho_old j + step * negPart (v.ofLp j)
      refine ⟨rho, fun p ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
      · let w : EuclideanSpace ℝ (Fin Q) := WithLp.toLp 2 rho
        have hw_inner : ⟪v, w⟫_ℝ = ⟪v, rhoVec⟫_ℝ + step * ∑ j : Fin Q, negPart (v.ofLp j) ^ 2 := by
          simp only [w, rhoVec, rho, EuclideanSpace.inner_eq_star_dotProduct,
            star_trivial, dotProduct]
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hmul := mul_negPart_eq_sq (v.ofLp j)
          calc (rho_old j + step * negPart (v.ofLp j)) * v.ofLp j
              = rho_old j * v.ofLp j + step * (v.ofLp j * negPart (v.ofLp j)) := by ring
            _ = rho_old j * v.ofLp j + step * negPart (v.ofLp j) ^ 2 := by rw [hmul]
        have hstep_ge : 2 * thresh ≤ step * ∑ j : Fin Q, negPart (v.ofLp j) ^ 2 := by
          calc 2 * thresh = step * (1 / 2 : ℝ) := by rw [hstep_eq]; ring
            _ ≤ step * ∑ j : Fin Q, negPart (v.ofLp j) ^ 2 :=
                mul_le_mul_of_nonneg_left hneg hstep_nn
        have hr_ge : -thresh ≤ ⟪v, rhoVec⟫_ℝ := by
          linarith [neg_abs_le ⟪v, rhoVec⟫_ℝ]
        have hw_ge : thresh ≤ ⟪v, w⟫_ℝ := by linarith
        have habs_ge : thresh ≤ |⟪v, w⟫_ℝ| := hw_ge.trans (le_abs_self _)
        calc thresh ^ 2 ≤ |⟪v, w⟫_ℝ| ^ 2 := pow_le_pow_left₀ hthresh_nn habs_ge 2
          _ = ⟪v, w⟫_ℝ ^ 2 := sq_abs _
          _ ≤ ∑ j : Fin Q, (rho j - ∑ i : Fin n, p i * q i j) ^ 2 := hdist w p
      · exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hstep_nn (negPart_nonpos _))
      · dsimp [rho]
        rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hstep_nn]
        calc step * |negPart (v.ofLp j)| ≤ step * 1 :=
              mul_le_mul_of_nonneg_left ((abs_negPart_le _).trans (hv_coord j)) hstep_nn
          _ = step := mul_one step

private lemma block_coord_eq {d r m : ℕ}
    (rho : ∀ s : Fin (d - r + 1), Fin (blockIndices d r m s).card → ℝ)
    (s : Fin (d - r + 1)) (j : Fin m) (hj : j ∈ blockIndices d r m s) :
    rho ⟨j.1 % (d - r + 1), Nat.mod_lt j.1 (Nat.succ_pos _)⟩
      ((blockIndices d r m ⟨j.1 % (d - r + 1), Nat.mod_lt j.1 (Nat.succ_pos _)⟩).equivFin
        ⟨j, (mem_blockIndices _ j).mpr rfl⟩) =
      rho s ((blockIndices d r m s).equivFin ⟨j, hj⟩) := by
  have hs : (⟨j.1 % (d - r + 1), Nat.mod_lt j.1 (Nat.succ_pos _)⟩ : Fin (d - r + 1)) = s :=
    Fin.ext ((mem_blockIndices s j).mp hj)
  subst hs
  rfl

/-- **Blockwise Subspace Selection (`problem::2`, Appendix E, `text.tex:1457-1470`)**:
solving `problem::3` independently on each periodic mask block `blockIndices d r m s`
(`s : Fin (d - r + 1)`) when `m ≥ (n + 1)(d - r + 1)`. -/
theorem solve_block_problem {K n d r m : ℕ} (hK : 0 < K)
    (hm : (n + 1) * (d - r + 1) ≤ m)
    (q : Fin n → Fin m → ℝ) (lam_old : Fin m → ℝ)
    {lambda0 : ℝ} (hlambda0 : 0 < lambda0) :
    ∃ lam_new : Fin m → ℝ,
      (∀ (s : Fin (d - r + 1)) (p : Fin n → ℝ),
        (lambda0 / (8 * (K : ℝ))) ^ 2 ≤
          ∑ j ∈ blockIndices d r m s, (lam_new j - ∑ i : Fin n, p i * q i j) ^ 2) ∧
      (∀ j : Fin m, lam_new j ≤ lam_old j) ∧
      (∀ j : Fin m, |lam_new j - lam_old j| ≤ lambda0 / (2 * (K : ℝ))) := by
  have hex : ∀ s : Fin (d - r + 1),
      ∃ rho : Fin (blockIndices d r m s).card → ℝ,
        (∀ p : Fin n → ℝ,
          (lambda0 / (8 * (K : ℝ))) ^ 2 ≤
            ∑ k : Fin (blockIndices d r m s).card,
              (rho k - ∑ i : Fin n,
                p i * q i ((blockIndices d r m s).equivFin.symm k).1) ^ 2) ∧
        (∀ k : Fin (blockIndices d r m s).card,
          rho k ≤ lam_old ((blockIndices d r m s).equivFin.symm k).1) ∧
        (∀ k : Fin (blockIndices d r m s).card,
          |rho k - lam_old ((blockIndices d r m s).equivFin.symm k).1| ≤
            lambda0 / (2 * (K : ℝ))) := by
    intro s
    have hQ : n + 1 ≤ (blockIndices d r m s).card := card_blockIndices_ge hm s
    let qs : Fin n → EuclideanSpace ℝ (Fin (blockIndices d r m s).card) :=
      fun i ↦ WithLp.toLp 2 fun k ↦ q i ((blockIndices d r m s).equivFin.symm k).1
    let rho_old : Fin (blockIndices d r m s).card → ℝ :=
      fun k ↦ lam_old ((blockIndices d r m s).equivFin.symm k).1
    simpa [qs, rho_old] using solve_subspace_problem hQ hK hlambda0 qs rho_old
  let rho : ∀ s : Fin (d - r + 1), Fin (blockIndices d r m s).card → ℝ :=
    fun s ↦ Classical.choose (hex s)
  have hrho : ∀ s : Fin (d - r + 1),
      (∀ p : Fin n → ℝ,
        (lambda0 / (8 * (K : ℝ))) ^ 2 ≤
          ∑ k : Fin (blockIndices d r m s).card,
            (rho s k - ∑ i : Fin n,
              p i * q i ((blockIndices d r m s).equivFin.symm k).1) ^ 2) ∧
      (∀ k : Fin (blockIndices d r m s).card,
        rho s k ≤ lam_old ((blockIndices d r m s).equivFin.symm k).1) ∧
      (∀ k : Fin (blockIndices d r m s).card,
        |rho s k - lam_old ((blockIndices d r m s).equivFin.symm k).1| ≤
          lambda0 / (2 * (K : ℝ))) :=
    fun s ↦ Classical.choose_spec (hex s)
  let s₀ : Fin m → Fin (d - r + 1) :=
    fun j ↦ ⟨j.1 % (d - r + 1), Nat.mod_lt j.1 (Nat.succ_pos _)⟩
  have hj₀ : ∀ j : Fin m, j ∈ blockIndices d r m (s₀ j) :=
    fun j ↦ (mem_blockIndices (s₀ j) j).mpr rfl
  let lam_new : Fin m → ℝ :=
    fun j ↦ rho (s₀ j) ((blockIndices d r m (s₀ j)).equivFin ⟨j, hj₀ j⟩)
  refine ⟨lam_new, fun s p ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · have hsum_eq :
        ∑ j ∈ blockIndices d r m s, (lam_new j - ∑ i : Fin n, p i * q i j) ^ 2 =
          ∑ k : Fin (blockIndices d r m s).card,
            (rho s k - ∑ i : Fin n,
              p i * q i ((blockIndices d r m s).equivFin.symm k).1) ^ 2 := by
      rw [← Finset.sum_coe_sort (blockIndices d r m s)]
      refine Equiv.sum_comp (blockIndices d r m s).equivFin.symm
        (fun j : {j : Fin m // j ∈ blockIndices d r m s} ↦
          (lam_new j.1 - ∑ i : Fin n, p i * q i j.1) ^ 2) |>.symm.trans ?_
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hmem : ((blockIndices d r m s).equivFin.symm k).1 ∈ blockIndices d r m s :=
        ((blockIndices d r m s).equivFin.symm k).2
      have hcoord : lam_new ((blockIndices d r m s).equivFin.symm k).1 = rho s k := by
        dsimp [lam_new]
        rw [block_coord_eq rho s _ hmem]
        simp
      rw [hcoord]
    rw [hsum_eq]
    exact (hrho s).1 p
  · have hback : lam_old ((blockIndices d r m (s₀ j)).equivFin.symm
        ((blockIndices d r m (s₀ j)).equivFin ⟨j, hj₀ j⟩)).1 = lam_old j := by
      simp
    rw [← hback]
    exact (hrho (s₀ j)).2.1 _
  · have hback : lam_old ((blockIndices d r m (s₀ j)).equivFin.symm
        ((blockIndices d r m (s₀ j)).equivFin ⟨j, hj₀ j⟩)).1 = lam_old j := by
      simp
    rw [← hback]
    exact (hrho (s₀ j)).2.2 _

/-- **Regularizer Coefficient Update Existence (`problem::1` and Algorithm `algo::coeff`,
`text.tex:629-639, 1431-1456`)**. -/
theorem exists_algoCoeffUpdate {K n d r m : ℕ} (hK : 0 < K)
    {φ : ℕ → Fin d → ℝ} (hφ : IsPeriodicMaskSeries d r φ)
    (hm : (n + 1) * (d - r + 1) ≤ m)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (a : Fin m → ℝ) (u : Fin m → EuclideanSpace ℝ (Fin d))
    (lam_old : Fin m → ℝ) {lambda0 : ℝ} (hlambda0 : 0 < lambda0) :
    ∃ lam_new : Fin m → ℝ,
      (∀ (s : Fin (d - r + 1)) (p : Fin n → ℝ),
        (lambda0 / (8 * (K : ℝ))) ^ 2 ≤
          ∑ j ∈ blockIndices d r m s,
            (lam_new j - sgn (a j) *
              ∑ i : Fin n, p i * y i *
                relu (sgn (a j) * ⟪u j, maskProd (x i) (φ s.1)⟫_ℝ)) ^ 2) ∧
      (∀ j : Fin m, lam_new j ≤ lam_old j) ∧
      (∀ j : Fin m, |lam_new j - lam_old j| ≤ lambda0 / (2 * (K : ℝ))) := by
  let q : Fin n → Fin m → ℝ :=
    fun i j ↦ y i * sgn (a j) * relu (sgn (a j) * ⟪u j, maskProd (x i) (φ j.1)⟫_ℝ)
  obtain ⟨lam_new, hdist, hle, habs⟩ := solve_block_problem hK hm q lam_old hlambda0
  refine ⟨lam_new, fun s p ↦ ?_, hle, habs⟩
  refine (hdist s p).trans_eq ?_
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hmod : j.1 % (d - r + 1) = s.1 := (mem_blockIndices s j).mp hj
  have hphi_eq : φ j.1 = φ s.1 := by
    rw [isPeriodicMaskSeries_mod hφ j.1, hmod]
  congr 2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp [q]
  rw [hphi_eq]
  ring

/-- Regularizer coefficient update `λ(k)` produced by Algorithm `algo::coeff`
(`text.tex:629-639`, Appendix E). -/
@[nolint defsWithUnderscore]
noncomputable def algoCoeffUpdate {K n d r m : ℕ} (hK : 0 < K)
    {φ : ℕ → Fin d → ℝ} (hφ : IsPeriodicMaskSeries d r φ)
    (hm : (n + 1) * (d - r + 1) ≤ m)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (a : Fin m → ℝ) (u : Fin m → EuclideanSpace ℝ (Fin d))
    (lam_old : Fin m → ℝ) {lambda0 : ℝ} (hlambda0 : 0 < lambda0) : Fin m → ℝ :=
  Classical.choose (exists_algoCoeffUpdate hK hφ hm x y a u lam_old hlambda0)

/-- Specification of `algoCoeffUpdate`: satisfies the blockwise subspace distance lower bound,
coordinatewise monotonicity `λ_new ≤ λ_old`, and `ℓ_∞` step bound
`|λ_new j - λ_old j| ≤ λ₀ / (2K)`. -/
theorem algoCoeffUpdate_spec {K n d r m : ℕ} (hK : 0 < K)
    {φ : ℕ → Fin d → ℝ} (hφ : IsPeriodicMaskSeries d r φ)
    (hm : (n + 1) * (d - r + 1) ≤ m)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (a : Fin m → ℝ) (u : Fin m → EuclideanSpace ℝ (Fin d))
    (lam_old : Fin m → ℝ) {lambda0 : ℝ} (hlambda0 : 0 < lambda0) :
    let lam_new := algoCoeffUpdate hK hφ hm x y a u lam_old hlambda0
    (∀ (s : Fin (d - r + 1)) (p : Fin n → ℝ),
      (lambda0 / (8 * (K : ℝ))) ^ 2 ≤
        ∑ j ∈ blockIndices d r m s,
          (lam_new j - sgn (a j) *
            ∑ i : Fin n, p i * y i *
              relu (sgn (a j) * ⟪u j, maskProd (x i) (φ s.1)⟫_ℝ)) ^ 2) ∧
    (∀ j : Fin m, lam_new j ≤ lam_old j) ∧
    (∀ j : Fin m, |lam_new j - lam_old j| ≤ lambda0 / (2 * (K : ℝ))) :=
  Classical.choose_spec (exists_algoCoeffUpdate hK hφ hm x y a u lam_old hlambda0)

lemma algoCoeffUpdate_dist_sq {K n d r m : ℕ} (hK : 0 < K)
    {φ : ℕ → Fin d → ℝ} (hφ : IsPeriodicMaskSeries d r φ)
    (hm : (n + 1) * (d - r + 1) ≤ m)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (a : Fin m → ℝ) (u : Fin m → EuclideanSpace ℝ (Fin d))
    (lam_old : Fin m → ℝ) {lambda0 : ℝ} (hlambda0 : 0 < lambda0)
    (s : Fin (d - r + 1)) (p : Fin n → ℝ) :
    (lambda0 / (8 * (K : ℝ))) ^ 2 ≤
      ∑ j ∈ blockIndices d r m s,
        (algoCoeffUpdate hK hφ hm x y a u lam_old hlambda0 j - sgn (a j) *
          ∑ i : Fin n, p i * y i *
            relu (sgn (a j) * ⟪u j, maskProd (x i) (φ s.1)⟫_ℝ)) ^ 2 :=
  (algoCoeffUpdate_spec hK hφ hm x y a u lam_old hlambda0).1 s p

lemma algoCoeffUpdate_le {K n d r m : ℕ} (hK : 0 < K)
    {φ : ℕ → Fin d → ℝ} (hφ : IsPeriodicMaskSeries d r φ)
    (hm : (n + 1) * (d - r + 1) ≤ m)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (a : Fin m → ℝ) (u : Fin m → EuclideanSpace ℝ (Fin d))
    (lam_old : Fin m → ℝ) {lambda0 : ℝ} (hlambda0 : 0 < lambda0) (j : Fin m) :
    algoCoeffUpdate hK hφ hm x y a u lam_old hlambda0 j ≤ lam_old j :=
  (algoCoeffUpdate_spec hK hφ hm x y a u lam_old hlambda0).2.1 j

lemma algoCoeffUpdate_abs_sub_le {K n d r m : ℕ} (hK : 0 < K)
    {φ : ℕ → Fin d → ℝ} (hφ : IsPeriodicMaskSeries d r φ)
    (hm : (n + 1) * (d - r + 1) ≤ m)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (a : Fin m → ℝ) (u : Fin m → EuclideanSpace ℝ (Fin d))
    (lam_old : Fin m → ℝ) {lambda0 : ℝ} (hlambda0 : 0 < lambda0) (j : Fin m) :
    |algoCoeffUpdate hK hφ hm x y a u lam_old hlambda0 j - lam_old j| ≤
      lambda0 / (2 * (K : ℝ)) :=
  (algoCoeffUpdate_spec hK hφ hm x y a u lam_old hlambda0).2.2 j

end Papers.arxiv_2104_11895
