module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Hauke, Agamemnon Zafeiropoulos,
   "Weak Poissonian Correlations", arXiv:2112.11813, https://arxiv.org/abs/2112.11813, DOI:
   https://doi.org/10.1007/s10231-024-01463-x. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_11813.Definitions

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Three-Way Equivalence for Higher-Order Weak Poissonian Correlations

Higher-order weak Poissonian $(k, \beta)$-correlations for $k \ge 2$ and $0 \le \beta < 1$:
monotonicity under rectangle inclusion, quantitative comparison between the distinct-tuple
correlation $R_k$ and the unrestricted correlation $R_k^*$, symmetric box-integral lower bounds,
and the three-way equivalence between Poissonian $(k, \beta)$-correlations, convergence of
$R_k^*$ on all closed rectangles, and the cube $\limsup$ upper bound on $R_k^*$.

## Main declarations

- **Distinct vs. unrestricted correlation comparison**:
  `Papers.arxiv_2112_11813.higherCorrStar_mono`,
  `Papers.arxiv_2112_11813.higherCorrStar_sub_higherCorr_mono`,
  `Papers.arxiv_2112_11813.higherCorr_cube_eq_sum_descFactorial`,
  `Papers.arxiv_2112_11813.higherCorrStar_sub_higherCorr_cube_le`.
- **Box-integral lower bound and sharpness witness**:
  `Papers.arxiv_2112_11813.integral_higherCorrStar_symm_ge`,
  `Papers.arxiv_2112_11813.integral_higherCorrStar_symm_lt_witness`.
- **Three-way higher-order equivalence**:
  `Papers.arxiv_2112_11813.equivalent_k_correl_tfae`,
  `Papers.arxiv_2112_11813.equivalent_k_correl_zero_tfae`.

## Source correspondence

Formalized from `main.tex` (`arXiv:2112.11813`):

- Section 9 (Lemma 14 `\label{equivalent_k_correl}`, eqs. `(868)`–`(931)`):
  `Papers.arxiv_2112_11813.higherCorrStar_mono`,
  `Papers.arxiv_2112_11813.higherCorrStar_sub_higherCorr_mono`,
  `Papers.arxiv_2112_11813.higherCorr_cube_eq_sum_descFactorial`,
  `Papers.arxiv_2112_11813.higherCorrStar_sub_higherCorr_cube_le`,
  `Papers.arxiv_2112_11813.integral_higherCorrStar_symm_ge`,
  `Papers.arxiv_2112_11813.integral_higherCorrStar_symm_lt_witness`,
  `Papers.arxiv_2112_11813.equivalent_k_correl_tfae`,
  `Papers.arxiv_2112_11813.equivalent_k_correl_zero_tfae`.

## Formalization Notes

- Section 9 (proof of Lemma 14 `\label{equivalent_k_correl}`, lines 907 and 929) writes
  $-\eta \lambda(\mathcal{C}_0)$ in the final display where $-\frac{\eta}{2} \lambda(\mathcal{C}_0)$
  follows from the preceding bound on $\mathcal{C}_0$, and omits the restriction
  $s / N^\beta \le 1 / 2$ (in particular $s \le 1 / 2$ at $\beta = 0$) needed for the box-integral
  lower bound `\label{prop11}`; the necessity of $s / N^\beta \le 1 / 2$ is witnessed by
  `Papers.arxiv_2112_11813.integral_higherCorrStar_symm_lt_witness`.
-/

public section

namespace Papers.arxiv_2112_11813

/-! ### Monotonicity and distinct-vs-unrestricted correlation comparison -/

/-- Monotonicity of the unrestricted correlation function $R_k^*(\beta; \mathcal{R}, N)$ under
rectangle inclusion. -/
theorem higherCorrStar_mono (x : ℕ → ℝ) (k : ℕ) (β : ℝ) {a₁ b₁ a₂ b₂ : Fin (k - 1) → ℝ}
    (h : ∀ j, a₂ j ≤ a₁ j ∧ b₁ j ≤ b₂ j) (N : ℕ) :
    higherCorrStar x k β a₁ b₁ N ≤ higherCorrStar x k β a₂ b₂ N := by
  rw [higherCorrStar_def, higherCorrStar_def]; split_ifs with hN hk
  · exact le_rfl
  · exact le_rfl
  · refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun idx hidx ↦ ?_))
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)) _).le
    rw [Finset.mem_filter] at hidx ⊢
    exact ⟨hidx.1, fun j ↦ ⟨(h j).1.trans (hidx.2 j).1, (hidx.2 j).2.trans (h j).2⟩⟩

/-- Monotonicity of the diagonal defect $R_k^*(\beta; \mathcal{R}, N) - R_k(\beta; \mathcal{R}, N)$
under rectangle inclusion. -/
theorem higherCorrStar_sub_higherCorr_mono (x : ℕ → ℝ) (k : ℕ) (β : ℝ)
    {a₁ b₁ a₂ b₂ : Fin (k - 1) → ℝ} (h : ∀ j, a₂ j ≤ a₁ j ∧ b₁ j ≤ b₂ j) (N : ℕ) :
    higherCorrStar x k β a₁ b₁ N - higherCorr x k β a₁ b₁ N ≤
      higherCorrStar x k β a₂ b₂ N - higherCorr x k β a₂ b₂ N := by
  classical
  rw [higherCorrStar_def, higherCorrStar_def, higherCorr_def, higherCorr_def]
  split_ifs with hN hk
  · simp
  · simp
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    rw [← sub_div, ← sub_div]
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_pos_of_pos hNpos _).le
    let U : Finset (Fin k → ℕ) := Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 N
    let P (a b : Fin (k - 1) → ℝ) (idx : Fin k → ℕ) : Prop := ∀ j : Fin (k - 1),
      a j ≤ (N : ℝ) ^ β * signedDistModOne
        (x (idx ⟨0, Nat.pos_of_ne_zero hk⟩) - x (idx ⟨j.val + 1, by omega⟩)) ∧
      (N : ℝ) ^ β * signedDistModOne
        (x (idx ⟨0, Nat.pos_of_ne_zero hk⟩) - x (idx ⟨j.val + 1, by omega⟩)) ≤ b j
    have hdiff (a b : Fin (k - 1) → ℝ) :
        (((U.filter (P a b)).card : ℝ) -
          ((U.filter fun idx ↦ Function.Injective idx ∧ P a b idx).card : ℝ)) =
        (((U.filter fun idx ↦ ¬ Function.Injective idx ∧ P a b idx).card : ℝ)) := by
      have hpart := Finset.card_filter_add_card_filter_not (s := U.filter (P a b))
        (p := Function.Injective)
      have h1 : (U.filter (P a b)).filter Function.Injective =
          U.filter fun idx ↦ Function.Injective idx ∧ P a b idx := by
        ext idx; simp only [Finset.mem_filter]; tauto
      have h2 : (U.filter (P a b)).filter (fun idx ↦ ¬ Function.Injective idx) =
          U.filter fun idx ↦ ¬ Function.Injective idx ∧ P a b idx := by
        ext idx; simp only [Finset.mem_filter]; tauto
      rw [h1, h2] at hpart
      have hpartR : (((U.filter fun idx ↦ Function.Injective idx ∧ P a b idx).card : ℝ) +
          ((U.filter fun idx ↦ ¬ Function.Injective idx ∧ P a b idx).card : ℝ)) =
          ((U.filter (P a b)).card : ℝ) := by exact_mod_cast hpart
      linarith
    change ((U.filter (P a₁ b₁)).card : ℝ) -
        ((U.filter fun idx ↦ Function.Injective idx ∧ P a₁ b₁ idx).card : ℝ) ≤
      ((U.filter (P a₂ b₂)).card : ℝ) -
        ((U.filter fun idx ↦ Function.Injective idx ∧ P a₂ b₂ idx).card : ℝ)
    rw [hdiff a₁ b₁, hdiff a₂ b₂]
    refine Nat.cast_le.mpr (Finset.card_le_card fun idx hidx ↦ ?_)
    rw [Finset.mem_filter] at hidx ⊢
    exact ⟨hidx.1, hidx.2.1,
      fun j ↦ ⟨(h j).1.trans (hidx.2.2 j).1, (hidx.2.2 j).2.trans (h j).2⟩⟩

/-- Falling-factorial formula for $R_k(\beta; [a, b]^{k-1}, N)$ when $k \ge 2$ and $N \ge 1$. -/
theorem higherCorr_cube_eq_sum_descFactorial (x : ℕ → ℝ) {k : ℕ} (hk : 2 ≤ k) (β a b : ℝ)
    {N : ℕ} (hN : 1 ≤ N) :
    higherCorr x k β (fun _ ↦ a) (fun _ ↦ b) N =
      (∑ i ∈ Finset.Icc 1 N,
        (Nat.descFactorial
          (((Finset.Icc 1 N).filter fun j ↦
            j ≠ i ∧ a ≤ (N : ℝ) ^ β * signedDistModOne (x i - x j) ∧
            (N : ℝ) ^ β * signedDistModOne (x i - x j) ≤ b).card) (k - 1) : ℝ)) /
        (N : ℝ) ^ ((k : ℝ) - ((k : ℝ) - 1) * β) := by
  classical
  have hN0 : N ≠ 0 := by omega
  have hk0 : k ≠ 0 := by omega
  rw [higherCorr_def]; simp only [hN0, hk0, ↓reduceIte, ↓reduceDIte]; congr 1
  let e : (Fin k → ℕ) ≃ ℕ × (Fin (k - 1) → ℕ) :=
    { toFun := fun idx ↦ (idx ⟨0, by omega⟩, fun j ↦ idx ⟨j.val + 1, by omega⟩)
      invFun := fun p i ↦ if hi : i.val = 0 then p.1 else p.2 ⟨i.val - 1, by omega⟩
      left_inv := fun idx ↦ by
        ext i; dsimp only; split_ifs with hi
        · exact congrArg idx (Fin.ext hi.symm)
        · exact congrArg idx (Fin.ext (by dsimp only; omega))
      right_inv := fun ⟨i, f⟩ ↦ by ext <;> simp }
  let S (i : ℕ) : Finset ℕ := (Finset.Icc 1 N).filter fun r ↦
    r ≠ i ∧ a ≤ (N : ℝ) ^ β * signedDistModOne (x i - x r) ∧
    (N : ℝ) ^ β * signedDistModOne (x i - x r) ≤ b
  let E (i : ℕ) : Finset (Fin (k - 1) → ℕ) :=
    (Fintype.piFinset fun _ : Fin (k - 1) ↦ S i).filter Function.Injective
  have hcardE (i : ℕ) : (E i).card = (S i).card.descFactorial (k - 1) := by
    have h1 : (E i).card = (Finset.univ : Finset (Fin (k - 1) ↪ S i)).card := by
      refine Finset.card_bij
        (fun f hf ↦ (⟨fun j ↦ ⟨f j, (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hf).1) j⟩,
          fun _ _ h ↦ (Finset.mem_filter.mp hf).2 (congrArg Subtype.val h)⟩ : Fin (k - 1) ↪ S i))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun f₁ _ f₂ _ heq ↦ funext fun j ↦
          congrArg Subtype.val (DFunLike.congr_fun heq j))
        (fun emb _ ↦ ⟨fun j ↦ (emb j).val, Finset.mem_filter.mpr
          ⟨Fintype.mem_piFinset.mpr fun j ↦ (emb j).property,
            fun _ _ h ↦ emb.injective (Subtype.ext h)⟩, by ext j; rfl⟩)
    rw [h1, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin]
  have hbij :
      ((Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 N).filter fun idx ↦
        Function.Injective idx ∧ ∀ j : Fin (k - 1),
          a ≤ (N : ℝ) ^ β * signedDistModOne
            (x (idx ⟨0, Nat.pos_of_ne_zero hk0⟩) - x (idx ⟨j.val + 1, by omega⟩)) ∧
          (N : ℝ) ^ β * signedDistModOne
            (x (idx ⟨0, Nat.pos_of_ne_zero hk0⟩) - x (idx ⟨j.val + 1, by omega⟩)) ≤ b).card =
        ((Finset.Icc 1 N).sigma E).card := by
    refine Finset.card_bij (fun idx _ ↦
        (⟨idx ⟨0, by omega⟩, fun j ↦ idx ⟨j.val + 1, by omega⟩⟩ : Σ _ : ℕ, (Fin (k - 1) → ℕ)))
      (fun idx hidx ↦ by
        rw [Finset.mem_filter, Fintype.mem_piFinset] at hidx
        refine Finset.mem_sigma.mpr ⟨hidx.1 ⟨0, by omega⟩, Finset.mem_filter.mpr
          ⟨Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_filter.mpr
            ⟨hidx.1 _, fun heq ↦ by
              have hfin := hidx.2.1 heq
              have hv := congrArg Fin.val hfin; dsimp only at hv; omega,
            hidx.2.2 j⟩,
          fun j₁ j₂ heq ↦ by
            have hfin := hidx.2.1 heq
            have hv := congrArg Fin.val hfin; exact Fin.ext (by dsimp only at hv; omega)⟩⟩)
      (fun _ _ _ _ heq ↦
        e.injective (congrArg (fun q : Σ _ : ℕ, (Fin (k - 1) → ℕ) ↦ (q.1, q.2)) heq))
      (fun p hp ↦ by
        rw [Finset.mem_sigma, Finset.mem_filter, Fintype.mem_piFinset] at hp
        refine ⟨e.symm (p.1, p.2), Finset.mem_filter.mpr
          ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, fun i₁ i₂ heq ↦ ?_, fun j ↦ ?_⟩,
          by ext <;> simp [e]⟩
        · change (if hi : i.val = 0 then p.1 else p.2 ⟨i.val - 1, by omega⟩) ∈ Finset.Icc 1 N
          split_ifs
          · exact hp.1
          · exact (Finset.mem_filter.mp (hp.2.1 _)).1
        · change (if hi : i₁.val = 0 then p.1 else p.2 ⟨i₁.val - 1, by omega⟩) =
            (if hi : i₂.val = 0 then p.1 else p.2 ⟨i₂.val - 1, by omega⟩) at heq
          split_ifs at heq with h1 h2 h2
          · exact Fin.ext (by omega)
          · exact absurd heq.symm (Finset.mem_filter.mp (hp.2.1 ⟨i₂.val - 1, by omega⟩)).2.1
          · exact absurd heq (Finset.mem_filter.mp (hp.2.1 ⟨i₁.val - 1, by omega⟩)).2.1
          · have hsub := hp.2.2 heq
            have hv := congrArg Fin.val hsub; exact Fin.ext (by dsimp only at hv; omega)
        · simpa [e] using (Finset.mem_filter.mp (hp.2.1 j)).2.2)
  rw [hbij, Finset.card_sigma]; push_cast
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hcardE i]

private lemma pow_sub_pow_le_mul {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∀ {K : ℕ}, 1 ≤ K → b ^ K - a ^ K ≤ (b - a) * (K : ℝ) * b ^ (K - 1)
  | 0, hK => by omega
  | 1, _ => by simp
  | m + 2, _ => by
    have ih := pow_sub_pow_le_mul ha hab (K := m + 1) (by omega)
    have hstep : b ^ (m + 2) - a ^ (m + 2) =
        (b - a) * b ^ (m + 1) + a * (b ^ (m + 1) - a ^ (m + 1)) := by ring
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    have hmono : a * (b ^ (m + 1) - a ^ (m + 1)) ≤ b * ((b - a) * ((m + 1 : ℕ) : ℝ) * b ^ m) :=
      mul_le_mul hab ih (sub_nonneg.mpr (pow_le_pow_left₀ ha hab _)) (ha.trans hab)
    have hrhs : (b - a) * b ^ (m + 1) + b * ((b - a) * ((m + 1 : ℕ) : ℝ) * b ^ m) =
        (b - a) * ((m + 2 : ℕ) : ℝ) * b ^ (m + 1) := by push_cast; ring
    rw [show m + 2 - 1 = m + 1 by omega]; linarith

private lemma pow_le_descFactorial_of_ge {z K : ℕ} (hKz : K ≤ z) :
    (z - (K - 1)) ^ K ≤ z.descFactorial K := by
  induction K generalizing z with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ, pow_succ]
    rcases m with _ | m
    · simp
    · have hm : m + 1 ≤ z := by omega
      have h1 : (z - (m + 1)) ^ (m + 1) ≤ (z - m) ^ (m + 1) :=
        Nat.pow_le_pow_left (by omega) _
      have h2 : (z - m) ^ (m + 1) ≤ z.descFactorial (m + 1) := ih hm
      rw [show m + 1 + 1 - 1 = m + 1 by omega]
      exact (Nat.mul_le_mul_right _ (h1.trans h2)).trans_eq (Nat.mul_comm _ _)

private lemma pow_sub_descFactorial_le {z y K : ℕ} (hzy : z ≤ y) (hyz : y ≤ z + 1) (hK : 1 ≤ K) :
    (y : ℝ) ^ K - (z.descFactorial K : ℝ) ≤ (K : ℝ) ^ 2 * (y : ℝ) ^ (K - 1) := by
  by_cases hlt : z < K
  · have hdesc : z.descFactorial K = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hlt
    rw [hdesc, Nat.cast_zero, sub_zero,
      show (y : ℝ) ^ K = (y : ℝ) * (y : ℝ) ^ (K - 1) by
        conv_lhs => rw [show K = (K - 1) + 1 by omega, pow_succ']]
    have hyK : (y : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : y ≤ K)
    have hKK : (K : ℝ) ≤ (K : ℝ) ^ 2 := by
      have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      nlinarith
    exact mul_le_mul_of_nonneg_right (hyK.trans hKK) (by positivity)
  · push Not at hlt
    have hdesc : (((z - (K - 1) : ℕ) : ℝ) ^ K) ≤ (z.descFactorial K : ℝ) := by
      exact_mod_cast pow_le_descFactorial_of_ge hlt
    have ha_le_b : ((z - (K - 1) : ℕ) : ℝ) ≤ (y : ℝ) := by
      exact_mod_cast (by omega : z - (K - 1) ≤ y)
    have hsub_le : (y : ℝ) - ((z - (K - 1) : ℕ) : ℝ) ≤ (K : ℝ) := by
      rw [Nat.cast_sub (by omega : K - 1 ≤ z), Nat.cast_sub hK, Nat.cast_one]
      have hyz' : (y : ℝ) ≤ (z : ℝ) + 1 := by exact_mod_cast hyz
      linarith
    calc (y : ℝ) ^ K - (z.descFactorial K : ℝ)
        ≤ (y : ℝ) ^ K - ((z - (K - 1) : ℕ) : ℝ) ^ K := sub_le_sub_left hdesc _
      _ ≤ ((y : ℝ) - ((z - (K - 1) : ℕ) : ℝ)) * (K : ℝ) * (y : ℝ) ^ (K - 1) :=
          pow_sub_pow_le_mul (Nat.cast_nonneg _) ha_le_b hK
      _ ≤ (K : ℝ) * (K : ℝ) * (y : ℝ) ^ (K - 1) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hsub_le (Nat.cast_nonneg K)) (by positivity)
      _ = (K : ℝ) ^ 2 * (y : ℝ) ^ (K - 1) := by ring

/-- Quantitative comparison between unrestricted and distinct-tuple cube correlations:
for $k \ge 2$ and $N \ge 1$,
$R_k^*(\beta; [a, b]^{k-1}, N) - R_k(\beta; [a, b]^{k-1}, N) \le
k^k N^{-(1 - \beta)} R_k^*(\beta; [a, b]^{k-1}, N)^{(k - 2) / (k - 1)}$. -/
theorem higherCorrStar_sub_higherCorr_cube_le (x : ℕ → ℝ) {k : ℕ} (hk : 2 ≤ k) (β a b : ℝ)
    {N : ℕ} (hN : 1 ≤ N) :
    higherCorrStar x k β (fun _ ↦ a) (fun _ ↦ b) N -
        higherCorr x k β (fun _ ↦ a) (fun _ ↦ b) N ≤
      (k : ℝ) ^ k * (N : ℝ) ^ (-(1 - β)) *
        (higherCorrStar x k β (fun _ ↦ a) (fun _ ↦ b) N) ^ (((k : ℝ) - 2) / ((k : ℝ) - 1)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let D : ℝ := (N : ℝ) ^ ((k : ℝ) - ((k : ℝ) - 1) * β)
  have hDpos : 0 < D := Real.rpow_pos_of_pos hNpos _
  let y (i : ℕ) : ℕ := coordCount x β a b N i
  let z (i : ℕ) : ℕ := ((Finset.Icc 1 N).filter fun j ↦
    j ≠ i ∧ a ≤ (N : ℝ) ^ β * signedDistModOne (x i - x j) ∧
    (N : ℝ) ^ β * signedDistModOne (x i - x j) ≤ b).card
  have hzy (i : ℕ) : z i ≤ y i := by
    rw [show y i = coordCount x β a b N i from rfl, coordCount_def]
    exact Finset.card_le_card fun j hj ↦ by rw [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.2⟩
  have hyz (i : ℕ) : y i ≤ z i + 1 := by
    rw [show y i = coordCount x β a b N i from rfl, coordCount_def]
    refine (Finset.card_le_card (t := insert i ((Finset.Icc 1 N).filter fun j ↦
      j ≠ i ∧ a ≤ (N : ℝ) ^ β * signedDistModOne (x i - x j) ∧
      (N : ℝ) ^ β * signedDistModOne (x i - x j) ≤ b)) fun j hj ↦ ?_).trans
      (Finset.card_insert_le _ _)
    rw [Finset.mem_filter] at hj; rw [Finset.mem_insert, Finset.mem_filter]
    rcases eq_or_ne j i with rfl | hji
    · exact Or.inl rfl
    · exact Or.inr ⟨hj.1, hji, hj.2⟩
  have hstar : higherCorrStar x k β (fun _ ↦ a) (fun _ ↦ b) N =
      (∑ i ∈ Finset.Icc 1 N, (y i : ℝ) ^ (k - 1)) / D := by
    rw [higherCorrStar_eq_sum_prod x hk β _ _ hN]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp [y]
  have hcorr : higherCorr x k β (fun _ ↦ a) (fun _ ↦ b) N =
      (∑ i ∈ Finset.Icc 1 N, ((z i).descFactorial (k - 1) : ℝ)) / D :=
    higherCorr_cube_eq_sum_descFactorial x hk β a b hN
  have hstep1 : higherCorrStar x k β (fun _ ↦ a) (fun _ ↦ b) N -
      higherCorr x k β (fun _ ↦ a) (fun _ ↦ b) N ≤
      (((k - 1 : ℕ) : ℝ) ^ 2 * ∑ i ∈ Finset.Icc 1 N, (y i : ℝ) ^ (k - 2)) / D := by
    rw [hstar, hcorr, ← sub_div, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) hDpos.le
    simpa [show k - 1 - 1 = k - 2 by omega] using
      pow_sub_descFactorial_le (hzy i) (hyz i) (by omega : 1 ≤ k - 1)
  have hkk : (((k - 1 : ℕ) : ℝ) ^ 2) ≤ (k : ℝ) ^ k :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : k - 1 ≤ k)) 2).trans
      (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ k)) hk)
  rcases eq_or_lt_of_le hk with rfl | hk3
  · have hsum0 : ∑ i ∈ Finset.Icc 1 N, (y i : ℝ) ^ (2 - 2) = (N : ℝ) := by simp [Nat.card_Icc]
    have hexp : ((N : ℝ) / D) = (N : ℝ) ^ (-(1 - β)) := by
      dsimp only [D]; conv_lhs => lhs; rw [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_sub hNpos]; congr 1; push_cast; ring
    have hrpow0 : (((2 : ℕ) : ℝ) - 2) / (((2 : ℕ) : ℝ) - 1) = 0 := by norm_num
    rw [hsum0, mul_div_assoc, hexp] at hstep1
    rw [hrpow0, Real.rpow_zero, mul_one]
    exact hstep1.trans (mul_le_mul_of_nonneg_right hkk (Real.rpow_nonneg hNpos.le _))
  · let K : ℕ := k - 1
    have hK2 : 2 ≤ K := by omega
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    have hKm1_pos : (0 : ℝ) < (K : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
      linarith
    let p : ℝ := (K : ℝ) / ((K : ℝ) - 1)
    let q : ℝ := (K : ℝ)
    have hpq : p.HolderConjugate q := by
      rw [Real.holderConjugate_iff]
      refine ⟨(one_lt_div hKm1_pos).mpr (by linarith), ?_⟩
      dsimp only [p, q]; field_simp [hKpos.ne', hKm1_pos.ne']; ring
    have hholder : ∑ i ∈ Finset.Icc 1 N, (y i : ℝ) ^ (k - 2) ≤
        (∑ i ∈ Finset.Icc 1 N, (y i : ℝ) ^ (k - 1)) ^ (((K : ℝ) - 1) / (K : ℝ)) *
          (N : ℝ) ^ (1 / (K : ℝ)) := by
      have hh := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.Icc 1 N)
        (f := fun i ↦ (y i : ℝ) ^ (k - 2)) (g := fun _ ↦ (1 : ℝ)) hpq
        (fun i _ ↦ by positivity) (fun _ _ ↦ zero_le_one)
      have h1 : ∑ i ∈ Finset.Icc 1 N, ((y i : ℝ) ^ (k - 2)) ^ p =
          ∑ i ∈ Finset.Icc 1 N, (y i : ℝ) ^ (k - 1) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Real.rpow_natCast (y i : ℝ) (k - 2), ← Real.rpow_mul (Nat.cast_nonneg _),
          ← Real.rpow_natCast (y i : ℝ) (k - 1)]
        congr 1
        have hkm2 : ((k - 2 : ℕ) : ℝ) = (K : ℝ) - 1 := by
          simp only [K]; rw [Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_sub (by omega : 1 ≤ k)]
          push_cast; ring
        rw [hkm2]; dsimp only [p]; field_simp [hKm1_pos.ne']; rfl
      have h2 : ∑ _i ∈ Finset.Icc 1 N, (1 : ℝ) ^ q = (N : ℝ) := by
        simp [Real.one_rpow, Nat.card_Icc]
      have h1p : 1 / p = ((K : ℝ) - 1) / (K : ℝ) := by
        dsimp only [p]; field_simp [hKpos.ne', hKm1_pos.ne']
      simpa only [mul_one, h1, h2, h1p] using hh
    have hK_eq : (((K : ℝ) - 1) / (K : ℝ)) = (((k : ℝ) - 2) / ((k : ℝ) - 1)) := by
      simp only [K]; rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; ring
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.Icc 1 N, (y i : ℝ) ^ (k - 1) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have halg : ((∑ i ∈ Finset.Icc 1 N, (y i : ℝ) ^ (k - 1)) ^ (((K : ℝ) - 1) / (K : ℝ)) *
          (N : ℝ) ^ (1 / (K : ℝ))) / D =
        (N : ℝ) ^ (-(1 - β)) *
          ((∑ i ∈ Finset.Icc 1 N, (y i : ℝ) ^ (k - 1)) / D) ^ (((K : ℝ) - 1) / (K : ℝ)) := by
      rw [Real.div_rpow hsum_nn hDpos.le, ← mul_div_assoc, mul_comm ((N : ℝ) ^ (-(1 - β)))]
      rw [div_eq_div_iff hDpos.ne' (Real.rpow_pos_of_pos hDpos _).ne', mul_assoc, mul_assoc]
      congr 1; dsimp only [D]
      rw [← Real.rpow_mul hNpos.le, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; congr 1
      have hK_cast : (K : ℝ) = (k : ℝ) - 1 := by
        simp only [K]; rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      rw [hK_cast]; have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith [hK_cast]
      field_simp [hk1]; ring
    calc higherCorrStar x k β (fun _ ↦ a) (fun _ ↦ b) N -
            higherCorr x k β (fun _ ↦ a) (fun _ ↦ b) N
        ≤ (((k - 1 : ℕ) : ℝ) ^ 2 * ∑ i ∈ Finset.Icc 1 N, (y i : ℝ) ^ (k - 2)) / D := hstep1
      _ ≤ (((k - 1 : ℕ) : ℝ) ^ 2 *
            ((∑ i ∈ Finset.Icc 1 N, (y i : ℝ) ^ (k - 1)) ^ (((K : ℝ) - 1) / (K : ℝ)) *
              (N : ℝ) ^ (1 / (K : ℝ)))) / D := by gcongr
      _ = (((k - 1 : ℕ) : ℝ) ^ 2) * ((N : ℝ) ^ (-(1 - β)) *
            ((∑ i ∈ Finset.Icc 1 N, (y i : ℝ) ^ (k - 1)) / D) ^ (((K : ℝ) - 1) / (K : ℝ))) := by
          rw [mul_div_assoc, halg]
      _ ≤ (k : ℝ) ^ k * ((N : ℝ) ^ (-(1 - β)) *
            ((∑ i ∈ Finset.Icc 1 N, (y i : ℝ) ^ (k - 1)) / D) ^ (((K : ℝ) - 1) / (K : ℝ))) :=
          mul_le_mul_of_nonneg_right hkk (by positivity)
      _ = (k : ℝ) ^ k * (N : ℝ) ^ (-(1 - β)) *
            (higherCorrStar x k β (fun _ ↦ a) (fun _ ↦ b) N) ^ (((k : ℝ) - 2) / ((k : ℝ) - 1)) := by
          rw [← hstar, hK_eq, mul_assoc]

/-! ### Box-integral lower bound for symmetric higher-order correlations -/

private lemma coordCount_symm_eq_sum (x : ℕ → ℝ) (β u : ℝ) {N : ℕ} (hN : 1 ≤ N) (i : ℕ) :
    (coordCount x β (-u) u N i : ℝ) =
      ∑ j ∈ Finset.Icc 1 N,
        if Real.distInt (x i - x j) * (N : ℝ) ^ β ≤ u then (1 : ℝ) else 0 := by
  have hNb : 0 < (N : ℝ) ^ β := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) β
  rw [coordCount_def, Finset.card_filter]; push_cast
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hiff : (-u ≤ (N : ℝ) ^ β * signedDistModOne (x i - x j) ∧
      (N : ℝ) ^ β * signedDistModOne (x i - x j) ≤ u) ↔
      Real.distInt (x i - x j) * (N : ℝ) ^ β ≤ u := by
    rw [← abs_le, abs_mul, abs_of_pos hNb, abs_signedDistModOne, mul_comm]
  simp only [hiff]

private lemma integrable_coordCount_symm (x : ℕ → ℝ) (β : ℝ) {s : ℝ} {N : ℕ} (hN : 1 ≤ N) (i : ℕ) :
    MeasureTheory.Integrable (fun u : ℝ ↦ (coordCount x β (-u) u N i : ℝ))
      (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) s)) := by
  have hmeas : Measurable (fun u : ℝ ↦ (coordCount x β (-u) u N i : ℝ)) := by
    rw [show (fun u : ℝ ↦ (coordCount x β (-u) u N i : ℝ)) = fun u ↦
        ∑ j ∈ Finset.Icc 1 N,
          if Real.distInt (x i - x j) * (N : ℝ) ^ β ≤ u then (1 : ℝ) else 0 from
      funext fun u ↦ coordCount_symm_eq_sum x β u hN i]
    exact Finset.measurable_sum _ fun j _ ↦ Measurable.ite
      (measurableSet_le measurable_const measurable_id) measurable_const measurable_const
  refine MeasureTheory.Measure.integrableOn_of_bounded (M := (N : ℝ)) (by simp)
    hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), coordCount_def]
  exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by rw [Nat.card_Icc]; omega)

private lemma integrableOn_higherCorrStar_symm (x : ℕ → ℝ) {k : ℕ} (hk : 2 ≤ k) (β s : ℝ)
    {N : ℕ} (hN : 1 ≤ N) :
    MeasureTheory.IntegrableOn
      (fun t : Fin (k - 1) → ℝ ↦ higherCorrStar x k β (fun j ↦ -t j) t N)
      (Set.pi Set.univ fun _ : Fin (k - 1) ↦ Set.Icc (0 : ℝ) s) := by
  have hfun : (fun t : Fin (k - 1) → ℝ ↦ higherCorrStar x k β (fun j ↦ -t j) t N) =
      fun t ↦ (∑ i ∈ Finset.Icc 1 N, ∏ j : Fin (k - 1), (coordCount x β (-t j) (t j) N i : ℝ)) /
        (N : ℝ) ^ ((k : ℝ) - ((k : ℝ) - 1) * β) :=
    funext fun t ↦ higherCorrStar_eq_sum_prod x hk β (fun j ↦ -t j) t hN
  rw [MeasureTheory.IntegrableOn, MeasureTheory.volume_pi,
    MeasureTheory.Measure.restrict_pi_pi, hfun]
  exact (MeasureTheory.integrable_finsetSum _ fun i _ ↦
    MeasureTheory.Integrable.fintype_prod fun _ ↦ integrable_coordCount_symm x β hN i).div_const _

private lemma intervalIntegral_coordCount_symm (x : ℕ → ℝ) (β : ℝ) {s : ℝ} (hs : 0 ≤ s)
    {N : ℕ} (hN : 1 ≤ N) (i : ℕ) :
    (∫ u in (0 : ℝ)..s, (coordCount x β (-u) u N i : ℝ)) =
      ∑ j ∈ Finset.Icc 1 N, max (s - Real.distInt (x i - x j) * (N : ℝ) ^ β) 0 := by
  have hNb : 0 < (N : ℝ) ^ β := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) β
  simp_rw [coordCount_symm_eq_sum x β _ hN i]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    set c : ℝ := Real.distInt (x i - x j) * (N : ℝ) ^ β
    have hc : 0 ≤ c := mul_nonneg (Real.distInt_nonneg _) hNb.le
    have hae : (fun u : ℝ ↦ if c ≤ u then (1 : ℝ) else 0) =ᵐ[MeasureTheory.volume]
        (Set.Ioi c).indicator (fun _ ↦ (1 : ℝ)) := by
      change ∀ᵐ u ∂MeasureTheory.volume, _
      rw [MeasureTheory.ae_iff]
      refine MeasureTheory.measure_mono_null (fun u hu ↦ ?_) (MeasureTheory.measure_singleton c)
      by_contra hne; apply hu; rcases lt_or_gt_of_ne hne with h | h <;> simp [h.le, h.not_ge, h]
    rw [intervalIntegral.integral_of_le hs,
      MeasureTheory.setIntegral_congr_ae measurableSet_Ioc (hae.mono fun _ h _ ↦ h),
      MeasureTheory.setIntegral_indicator measurableSet_Ioi, MeasureTheory.setIntegral_const,
      smul_eq_mul, mul_one]
    have hinter : Set.Ioc 0 s ∩ Set.Ioi c = Set.Ioc (max 0 c) s := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi, max_lt_iff]; tauto
    rw [hinter, max_eq_right hc, Real.volume_real_Ioc]
  · intro j _; rw [intervalIntegrable_iff]
    exact MeasureTheory.Measure.integrableOn_of_bounded (M := 1) (by simp)
      (Measurable.ite (measurableSet_le measurable_const measurable_id)
        measurable_const measurable_const).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u ↦ by rw [Real.norm_eq_abs]; split_ifs <;> norm_num)

/-- Lower bound on the symmetric box integral of $R_k^*$: for $k \ge 2$, $s \ge 0$, $N \ge 1$,
and $s / N^\beta \le 1/2$,
$s^{2(k-1)} \le \int_{[0, s]^{k-1}} R_k^*(\beta; \prod_j [-t_j, t_j], N)\,dt$. -/
theorem integral_higherCorrStar_symm_ge (x : ℕ → ℝ) {k : ℕ} (hk : 2 ≤ k) (β : ℝ)
    {s : ℝ} (hs : 0 ≤ s) {N : ℕ} (hN : 1 ≤ N) (hsN : s / (N : ℝ) ^ β ≤ 1 / 2) :
    s ^ (2 * (k - 1)) ≤
      ∫ t in Set.pi Set.univ (fun _ : Fin (k - 1) ↦ Set.Icc (0 : ℝ) s),
        higherCorrStar x k β (fun j ↦ -t j) t N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNb : 0 < (N : ℝ) ^ β := Real.rpow_pos_of_pos hNpos β
  have hsN1 : s ≤ (N : ℝ) ^ β := by linarith [(div_le_iff₀ hNb).mp hsN]
  let A (i : ℕ) : ℝ := ∫ u in (0 : ℝ)..s, (coordCount x β (-u) u N i : ℝ)
  have hA_nn (i : ℕ) : 0 ≤ A i :=
    intervalIntegral.integral_nonneg hs fun _ _ ↦ Nat.cast_nonneg _
  have hint_eq : (∫ t in Set.pi Set.univ (fun _ : Fin (k - 1) ↦ Set.Icc (0 : ℝ) s),
        higherCorrStar x k β (fun j ↦ -t j) t N) =
      (∑ i ∈ Finset.Icc 1 N, (A i) ^ (k - 1)) /
        (N : ℝ) ^ ((k : ℝ) - ((k : ℝ) - 1) * β) := by
    have hfun : (fun t : Fin (k - 1) → ℝ ↦ higherCorrStar x k β (fun j ↦ -t j) t N) =
        fun t ↦ (∑ i ∈ Finset.Icc 1 N, ∏ j : Fin (k - 1), (coordCount x β (-t j) (t j) N i : ℝ)) /
          (N : ℝ) ^ ((k : ℝ) - ((k : ℝ) - 1) * β) :=
      funext fun t ↦ higherCorrStar_eq_sum_prod x hk β (fun j ↦ -t j) t hN
    rw [hfun, MeasureTheory.volume_pi, MeasureTheory.Measure.restrict_pi_pi,
      MeasureTheory.integral_div, MeasureTheory.integral_finsetSum _ fun i _ ↦
        MeasureTheory.Integrable.fintype_prod fun _ ↦ integrable_coordCount_symm x β hN i]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MeasureTheory.integral_fintype_prod_eq_pow
      (f := fun u : ℝ ↦ (coordCount x β (-u) u N i : ℝ)), Fintype.card_fin]
    congr 1
    rw [← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le hs]
  have hsumA : ∑ i ∈ Finset.Icc 1 N, A i = (N : ℝ) ^ (2 - β) * localCountSqIntegral x β s N := by
    simp_rw [A, intervalIntegral_coordCount_symm x β hs hN]
    rw [← Finset.sum_product',
      ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N ×ˢ Finset.Icc 1 N) (fun p ↦ p.1 = p.2)]
    have hdiag : ∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p ↦ p.1 = p.2),
        max (s - Real.distInt (x p.1 - x p.2) * (N : ℝ) ^ β) 0 = (N : ℝ) * s := by
      have hcard : ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p ↦ p.1 = p.2)).card =
          (Finset.Icc 1 N).card :=
        Finset.card_bij (fun p _ ↦ p.1)
          (fun _ hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
          (fun _ hp₁ _ hp₂ h12 ↦ Prod.ext h12
            (by rw [← (Finset.mem_filter.mp hp₁).2, h12, (Finset.mem_filter.mp hp₂).2]))
          (fun i hi ↦ ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hi⟩, rfl⟩, rfl⟩)
      have hcongr : ∀ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p ↦ p.1 = p.2),
          max (s - Real.distInt (x p.1 - x p.2) * (N : ℝ) ^ β) 0 = s := fun p hp ↦ by
        rw [(Finset.mem_filter.mp hp).2, sub_self, Real.distInt_zero, zero_mul, sub_zero,
          max_eq_left hs]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, hcard, Nat.card_Icc,
        show N + 1 - 1 = N by omega]
    have hoff : ∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p ↦ ¬ p.1 = p.2),
        max (s - Real.distInt (x p.1 - x p.2) * (N : ℝ) ^ β) 0 =
        (N : ℝ) ^ (2 - β) * ∫ σ in (0 : ℝ)..s, pairCorr x β σ N := by
      rw [intervalIntegral_pairCorr_eq_sum x β hs hN,
        mul_div_cancel₀ _ (Real.rpow_pos_of_pos hNpos _).ne']
    rw [hdiag, hoff, localCountSqIntegral_eq_integral_pairCorr_add x β hs hN hsN, mul_add, add_comm]
    congr 1
    have hpow : (N : ℝ) ^ (2 - β - (1 - β)) = (N : ℝ) := by
      rw [show 2 - β - (1 - β) = (1 : ℝ) by ring, Real.rpow_one]
    rw [mul_div_assoc', show (N : ℝ) ^ (2 - β) * s / (N : ℝ) ^ (1 - β) =
      ((N : ℝ) ^ (2 - β) / (N : ℝ) ^ (1 - β)) * s by ring, ← Real.rpow_sub hNpos, hpow]
  have hsumA_ge : (N : ℝ) ^ (2 - β) * s ^ 2 ≤ ∑ i ∈ Finset.Icc 1 N, A i :=
    hsumA ▸ mul_le_mul_of_nonneg_left (sq_le_localCountSqIntegral x β hs hN hsN1)
      (Real.rpow_pos_of_pos hNpos _).le
  have hjensen : (∑ i ∈ Finset.Icc 1 N, A i) ^ (k - 1) ≤
      (N : ℝ) ^ (k - 2) * ∑ i ∈ Finset.Icc 1 N, (A i) ^ (k - 1) := by
    have h := pow_sum_le_card_mul_sum_pow (s := Finset.Icc 1 N) (f := A)
      (fun i _ ↦ hA_nn i) (k - 2)
    rwa [Nat.card_Icc, show N + 1 - 1 = N by omega, show k - 2 + 1 = k - 1 by omega] at h
  have hpow_lhs : ((N : ℝ) ^ (2 - β) * s ^ 2) ^ (k - 1) ≤
      (N : ℝ) ^ (k - 2) * ∑ i ∈ Finset.Icc 1 N, (A i) ^ (k - 1) :=
    (pow_le_pow_left₀ (by positivity) hsumA_ge (k - 1)).trans hjensen
  have hN_pow : ((N : ℝ) ^ (2 - β)) ^ (k - 1) =
      (N : ℝ) ^ (k - 2) * (N : ℝ) ^ ((k : ℝ) - ((k : ℝ) - 1) * β) := by
    rw [← Real.rpow_natCast ((N : ℝ) ^ (2 - β)) (k - 1), ← Real.rpow_mul hNpos.le,
      ← Real.rpow_natCast (N : ℝ) (k - 2), ← Real.rpow_add hNpos]
    congr 1; rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 2 ≤ k)]
    push_cast; ring
  rw [hint_eq, le_div_iff₀ (Real.rpow_pos_of_pos hNpos _)]
  rw [mul_pow, hN_pow, ← pow_mul] at hpow_lhs
  exact le_of_mul_le_mul_left (by linarith) (by positivity : (0 : ℝ) < (N : ℝ) ^ (k - 2))

/-- Sharpness witness showing that the scale bound $s / N^\beta \le 1/2$ cannot be omitted from
the symmetric box-integral lower bound: for every $\beta \in \mathbb{R}$, taking $k = 2$, $N = 2$,
$s = \frac{3}{4} \cdot 2^\beta$ (so $0 < s < 2^\beta$ and $s / 2^\beta = 3/4 > 1/2$), and the
$[0, 1]$-valued sequence $x_1 = 0$, $x_n = 1/2$ ($n \ne 1$), the symmetric box integral of
$R_2^*(\beta; [-t, t], 2)$ over $[0, s]$ equals $\frac{1}{2} \cdot 2^{2\beta} < s^2$. -/
theorem integral_higherCorrStar_symm_lt_witness (β : ℝ) :
    let x : ℕ → ℝ := fun n ↦ if n = 1 then 0 else 1 / 2
    let s : ℝ := (3 / 4 : ℝ) * (2 : ℝ) ^ β
    (∀ n, x n ∈ Set.Icc (0 : ℝ) 1) ∧
    (0 < s ∧ s < (2 : ℝ) ^ β ∧ 1 / 2 < s / (2 : ℝ) ^ β) ∧
    (∫ t in Set.pi Set.univ (fun _ : Fin (2 - 1) ↦ Set.Icc (0 : ℝ) s),
        higherCorrStar x 2 β (fun j ↦ -t j) t 2) < s ^ (2 * (2 - 1)) := by
  intro x s
  have h2b : (0 : ℝ) < (2 : ℝ) ^ β := Real.rpow_pos_of_pos two_pos β
  have hs0 : 0 ≤ s := by dsimp only [s]; positivity
  refine ⟨fun n ↦ ?_, ⟨by dsimp only [s]; positivity, by dsimp only [s]; linarith, ?_⟩, ?_⟩
  · dsimp only [x]; split_ifs <;> constructor <;> norm_num
  · rw [show s / (2 : ℝ) ^ β = 3 / 4 by dsimp only [s]; field_simp [h2b.ne']]; norm_num
  · have hN : (1 : ℕ) ≤ 2 := by omega
    have hk : (2 : ℕ) ≤ 2 := le_rfl
    have hfun : (fun t : Fin (2 - 1) → ℝ ↦ higherCorrStar x 2 β (fun j ↦ -t j) t 2) =
        fun t ↦ (∑ i ∈ Finset.Icc 1 2, ∏ j : Fin (2 - 1), (coordCount x β (-t j) (t j) 2 i : ℝ)) /
          ((2 : ℕ) : ℝ) ^ (((2 : ℕ) : ℝ) - (((2 : ℕ) : ℝ) - 1) * β) :=
      funext fun t ↦ higherCorrStar_eq_sum_prod x hk β (fun j ↦ -t j) t hN
    have hint_eq : (∫ t in Set.pi Set.univ (fun _ : Fin (2 - 1) ↦ Set.Icc (0 : ℝ) s),
          higherCorrStar x 2 β (fun j ↦ -t j) t 2) =
        (∑ i ∈ Finset.Icc 1 2, (∫ u in (0 : ℝ)..s, (coordCount x β (-u) u 2 i : ℝ)) ^ (2 - 1)) /
          (2 : ℝ) ^ (2 - β) := by
      rw [hfun, MeasureTheory.volume_pi, MeasureTheory.Measure.restrict_pi_pi,
        MeasureTheory.integral_div, MeasureTheory.integral_finsetSum _ fun i _ ↦
          MeasureTheory.Integrable.fintype_prod fun _ ↦ integrable_coordCount_symm x β hN i]
      have hexp : (((2 : ℕ) : ℝ) - (((2 : ℕ) : ℝ) - 1) * β) = 2 - β := by push_cast; ring
      rw [hexp]; push_cast; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [MeasureTheory.integral_fintype_prod_eq_pow
        (f := fun u : ℝ ↦ (coordCount x β (-u) u 2 i : ℝ)), Fintype.card_fin]
      congr 1
      rw [← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc,
        ← intervalIntegral.integral_of_le hs0]
    have hhalf : Real.distInt (1 / 2 : ℝ) = 1 / 2 := by
      rw [← abs_signedDistModOne, signedDistModOne_eq_self_of_mem_Ioc (by constructor <;> norm_num)]
      norm_num
    have hnhalf : Real.distInt (-1 / 2 : ℝ) = 1 / 2 := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.distInt_neg, hhalf]
    have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
    have hsum : ∑ i ∈ Finset.Icc 1 2,
        (∫ u in (0 : ℝ)..s, (coordCount x β (-u) u 2 i : ℝ)) ^ (2 - 1) = 2 * (2 : ℝ) ^ β := by
      simp_rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one,
        intervalIntegral_coordCount_symm x β hs0 hN, hIcc]
      rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
        Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
      simp only [x, ↓reduceIte, show (2 : ℕ) ≠ 1 by decide, sub_self, Real.distInt_zero,
        zero_mul, sub_zero, zero_sub, show -(1 / 2 : ℝ) = -1 / 2 by ring, hhalf, hnhalf]
      have h1 : max s 0 = s := max_eq_left hs0
      have h2 : max (s - 1 / 2 * (2 : ℝ) ^ β) 0 = (1 / 4 : ℝ) * (2 : ℝ) ^ β := by
        have : s - 1 / 2 * (2 : ℝ) ^ β = (1 / 4 : ℝ) * (2 : ℝ) ^ β := by dsimp only [s]; ring
        rw [this, max_eq_left (by positivity)]
      push_cast; rw [h1, h2]; dsimp only [s]; ring
    have hden : (2 : ℝ) ^ (2 - β) = 4 / (2 : ℝ) ^ β := by
      rw [Real.rpow_sub two_pos]; norm_num
    rw [hint_eq, hsum, hden]
    have hlhs : 2 * (2 : ℝ) ^ β / (4 / (2 : ℝ) ^ β) = (1 / 2 : ℝ) * ((2 : ℝ) ^ β) ^ 2 := by
      field_simp [h2b.ne']; ring
    have hrhs : s ^ (2 * (2 - 1)) = (9 / 16 : ℝ) * ((2 : ℝ) ^ β) ^ 2 := by
      dsimp only [s]; ring
    rw [hlhs, hrhs]; nlinarith [sq_pos_of_pos h2b]

/-! ### Three-way equivalence for higher-order weak correlations -/

private lemma ereal_limsup_le_iff_eventually {f : ℕ → ℝ} {L : ℝ} :
    Filter.limsup (fun N ↦ (f N : EReal)) Filter.atTop ≤ (L : EReal) ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in Filter.atTop, f N ≤ L + ε := by
  constructor
  · intro h ε hε
    have hlt : Filter.limsup (fun N ↦ (f N : EReal)) Filter.atTop < ((L + ε : ℝ) : EReal) :=
      h.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))
    exact (Filter.eventually_lt_of_limsup_lt hlt).mono fun N hN ↦ (EReal.coe_lt_coe_iff.mp hN).le
  · intro h
    rw [Filter.limsup_le_iff]; intro y hy
    induction y using EReal.rec with
    | bot => exact absurd hy (not_lt_of_ge bot_le)
    | top => exact Filter.Eventually.of_forall fun _ ↦ EReal.coe_lt_top _
    | coe r =>
      have hr : L < r := EReal.coe_lt_coe_iff.mp hy
      exact (h ((r - L) / 2) (by linarith)).mono fun _ hN ↦ EReal.coe_lt_coe_iff.mpr (by linarith)

private lemma ereal_limsup_le_of_tendsto {f : ℕ → ℝ} {L : ℝ}
    (hf : Filter.Tendsto f Filter.atTop (nhds L)) :
    Filter.limsup (fun N ↦ (f N : EReal)) Filter.atTop ≤ (L : EReal) := by
  rw [ereal_limsup_le_iff_eventually]; intro ε hε
  filter_upwards [Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hf ε hε)] with N hN
  rw [Real.dist_eq] at hN; linarith [(abs_lt.mp hN).2]

private lemma tendsto_rpow_neg_one_sub_zero {β : ℝ} (hβ1 : β < 1) :
    Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(1 - β))) Filter.atTop (nhds 0) := by
  have ht : Filter.Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ (1 - β))⁻¹) Filter.atTop (nhds 0) :=
    ((tendsto_rpow_atTop (sub_pos.mpr hβ1)).comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  refine ht.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N _
  rw [Real.rpow_neg (Nat.cast_nonneg N)]

private lemma tendsto_higherCorrStar_sub_higherCorr_cube_zero_of_star_bdd (x : ℕ → ℝ)
    {k : ℕ} (hk : 2 ≤ k) {β : ℝ} (hβ1 : β < 1) (a b : ℝ)
    (hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in Filter.atTop,
      higherCorrStar x k β (fun _ ↦ a) (fun _ ↦ b) N ≤ C) :
    Filter.Tendsto
      (fun N ↦ higherCorrStar x k β (fun _ ↦ a) (fun _ ↦ b) N -
        higherCorr x k β (fun _ ↦ a) (fun _ ↦ b) N)
      Filter.atTop (nhds 0) := by
  obtain ⟨C, _, hC⟩ := hbdd
  have hexp_nn : 0 ≤ (((k : ℝ) - 2) / ((k : ℝ) - 1)) := by
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    exact div_nonneg (by linarith) (by linarith)
  have hup : Filter.Tendsto
      (fun N : ℕ ↦ (k : ℝ) ^ k * (N : ℝ) ^ (-(1 - β)) * C ^ (((k : ℝ) - 2) / ((k : ℝ) - 1)))
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero, zero_mul] using
      ((tendsto_rpow_neg_one_sub_zero hβ1).const_mul ((k : ℝ) ^ k)).mul_const
        (C ^ (((k : ℝ) - 2) / ((k : ℝ) - 1)))
  refine squeeze_zero' (Filter.Eventually.of_forall fun N ↦
      sub_nonneg.mpr (higherCorr_le_higherCorrStar x k β _ _ N)) ?_ hup
  filter_upwards [Filter.eventually_ge_atTop 1, hC] with N hN1 hCN
  exact (higherCorrStar_sub_higherCorr_cube_le x hk β a b hN1).trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (higherCorrStar_nonneg _ _ _ _ _ _) hCN hexp_nn) (by positivity))

private lemma tendsto_higherCorrStar_sub_higherCorr_cube_zero_of_corr_bdd (x : ℕ → ℝ)
    {k : ℕ} (hk : 2 ≤ k) {β : ℝ} (hβ1 : β < 1) (a b : ℝ)
    (hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in Filter.atTop,
      higherCorr x k β (fun _ ↦ a) (fun _ ↦ b) N ≤ C) :
    Filter.Tendsto
      (fun N ↦ higherCorrStar x k β (fun _ ↦ a) (fun _ ↦ b) N -
        higherCorr x k β (fun _ ↦ a) (fun _ ↦ b) N)
      Filter.atTop (nhds 0) := by
  obtain ⟨C, _, hC⟩ := hbdd
  have hstar_bdd : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ᶠ N : ℕ in Filter.atTop,
      higherCorrStar x k β (fun _ ↦ a) (fun _ ↦ b) N ≤ C' := by
    refine ⟨max 1 (2 * C), by positivity, ?_⟩
    have hlim0 : Filter.Tendsto (fun N : ℕ ↦ (k : ℝ) ^ k * (N : ℝ) ^ (-(1 - β)))
        Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_one_sub_zero hβ1).const_mul ((k : ℝ) ^ k)
    have hev_half : ∀ᶠ N : ℕ in Filter.atTop, (k : ℝ) ^ k * (N : ℝ) ^ (-(1 - β)) ≤ 1 / 2 := by
      filter_upwards [Filter.eventually_atTop.mpr
        (Metric.tendsto_atTop.mp hlim0 (1 / 2) (by norm_num))] with N hN
      rw [Real.dist_eq, sub_zero] at hN; linarith [(abs_lt.mp hN).2]
    filter_upwards [Filter.eventually_ge_atTop 1, hC, hev_half] with N hN1 hCN hhalf
    set S : ℝ := higherCorrStar x k β (fun _ ↦ a) (fun _ ↦ b) N
    have hS0 : 0 ≤ S := higherCorrStar_nonneg _ _ _ _ _ _
    rcases le_or_gt S 1 with hS1 | hS1
    · exact hS1.trans (le_max_left 1 (2 * C))
    · have hexp_le1 : (((k : ℝ) - 2) / ((k : ℝ) - 1)) ≤ 1 := by
        have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        rw [div_le_one (by linarith)]; linarith
      have hSrpow : S ^ (((k : ℝ) - 2) / ((k : ℝ) - 1)) ≤ S :=
        (Real.rpow_le_rpow_of_exponent_le hS1.le hexp_le1).trans_eq (Real.rpow_one S)
      have hdiff := higherCorrStar_sub_higherCorr_cube_le x hk β a b hN1
      have hmul : (k : ℝ) ^ k * (N : ℝ) ^ (-(1 - β)) * S ^ (((k : ℝ) - 2) / ((k : ℝ) - 1)) ≤
          (1 / 2) * S :=
        (mul_le_mul_of_nonneg_right hhalf (Real.rpow_nonneg hS0 _)).trans
          (mul_le_mul_of_nonneg_left hSrpow (by norm_num))
      exact (show S ≤ 2 * C by linarith).trans (le_max_right 1 (2 * C))
  exact tendsto_higherCorrStar_sub_higherCorr_cube_zero_of_star_bdd x hk hβ1 a b hstar_bdd

private lemma tendsto_higherCorr_iff_tendsto_higherCorrStar_of_cube (x : ℕ → ℝ) {k : ℕ} {β : ℝ}
    {a b : Fin (k - 1) → ℝ} {c d : ℝ} (hinc : ∀ j, c ≤ a j ∧ b j ≤ d)
    (hcube_zero : Filter.Tendsto
      (fun N ↦ higherCorrStar x k β (fun _ ↦ c) (fun _ ↦ d) N -
        higherCorr x k β (fun _ ↦ c) (fun _ ↦ d) N) Filter.atTop (nhds 0))
    {L : ℝ} :
    Filter.Tendsto (fun N ↦ higherCorr x k β a b N) Filter.atTop (nhds L) ↔
      Filter.Tendsto (fun N ↦ higherCorrStar x k β a b N) Filter.atTop (nhds L) := by
  have hdiff0 : Filter.Tendsto
      (fun N ↦ higherCorrStar x k β a b N - higherCorr x k β a b N) Filter.atTop (nhds 0) :=
    squeeze_zero (fun N ↦ sub_nonneg.mpr (higherCorr_le_higherCorrStar x k β a b N))
      (fun N ↦ higherCorrStar_sub_higherCorr_mono x k β hinc N) hcube_zero
  exact ⟨fun h ↦ by simpa only [add_zero] using (h.add hdiff0).congr fun N ↦ by ring,
    fun h ↦ by simpa only [sub_zero] using (h.sub hdiff0).congr fun N ↦ by ring⟩

private lemma rect_subset_symm_cube_of_le {m : ℕ} (hm : 1 ≤ m) {a b : Fin m → ℝ}
    (hab : ∀ j, a j ≤ b j) :
    ∃ s : ℝ, 0 ≤ s ∧ (∀ j, -s ≤ a j ∧ b j ≤ s) ∧
      ((∀ j, -(1 / 2 : ℝ) ≤ a j ∧ b j ≤ 1 / 2) → s ≤ 1 / 2) := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let s : ℝ := Finset.univ.sup' hne fun j ↦ max |a j| |b j|
  refine ⟨s, ?_, fun j ↦ ?_, fun hhalf ↦ ?_⟩
  · exact (abs_nonneg (a ⟨0, hm⟩)).trans
      ((le_max_left _ _).trans (Finset.le_sup' (fun j ↦ max |a j| |b j|) (Finset.mem_univ _)))
  · have hj : max |a j| |b j| ≤ s := Finset.le_sup' (fun j ↦ max |a j| |b j|) (Finset.mem_univ j)
    exact ⟨(abs_le.mp ((le_max_left _ _).trans hj)).1, (abs_le.mp ((le_max_right _ _).trans hj)).2⟩
  · refine Finset.sup'_le hne _ fun j _ ↦ max_le ?_ ?_
    · exact abs_le.mpr ⟨(hhalf j).1, (hab j).trans (hhalf j).2⟩
    · exact abs_le.mpr ⟨(hhalf j).1.trans (hab j), (hhalf j).2⟩

private lemma higherCorrStar_le_prod_rpow (x : ℕ → ℝ) {k : ℕ} (hk : 2 ≤ k) (β : ℝ)
    (a b : Fin (k - 1) → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    higherCorrStar x k β a b N ≤
      ∏ j : Fin (k - 1),
        (higherCorrStar x k β (fun _ ↦ a j) (fun _ ↦ b j) N) ^ (1 / ((k : ℝ) - 1)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hKpos : (0 : ℝ) < (k : ℝ) - 1 := by
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hKcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  let D : ℝ := (N : ℝ) ^ ((k : ℝ) - ((k : ℝ) - 1) * β)
  have hDpos : 0 < D := Real.rpow_pos_of_pos hNpos _
  let y (j : Fin (k - 1)) (i : ℕ) : ℝ := (coordCount x β (a j) (b j) N i : ℝ)
  let S (j : Fin (k - 1)) : ℝ := ∑ i ∈ Finset.Icc 1 N, (y j i) ^ (k - 1)
  have hS_nn (j : Fin (k - 1)) : 0 ≤ S j := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hstar_j (j : Fin (k - 1)) :
      higherCorrStar x k β (fun _ ↦ a j) (fun _ ↦ b j) N = S j / D := by
    rw [higherCorrStar_eq_sum_prod x hk β _ _ hN]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp [y]
  have hmain : ∑ i ∈ Finset.Icc 1 N, ∏ j : Fin (k - 1), y j i ≤
      ∏ j : Fin (k - 1), (S j) ^ (1 / ((k : ℝ) - 1)) := by
    by_cases hzero : ∃ j₀ : Fin (k - 1), S j₀ = 0
    · obtain ⟨j₀, hj₀⟩ := hzero
      have hterm0 : ∀ i ∈ Finset.Icc 1 N, y j₀ i = 0 := fun i hi ↦
        eq_zero_of_pow_eq_zero
          ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity).mp hj₀ i hi)
      rw [Finset.sum_eq_zero fun i hi ↦ Finset.prod_eq_zero (Finset.mem_univ j₀) (hterm0 i hi)]
      exact Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (hS_nn _) _
    · push Not at hzero
      have hS_pos (j : Fin (k - 1)) : 0 < S j := lt_of_le_of_ne (hS_nn j) (Ne.symm (hzero j))
      have hprod_pos : 0 < ∏ j : Fin (k - 1), (S j) ^ (1 / ((k : ℝ) - 1)) :=
        Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (hS_pos j) _
      rw [← div_le_one hprod_pos, Finset.sum_div]
      have hw_sum : ∑ _j : Fin (k - 1), (1 / ((k : ℝ) - 1)) = 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hKcast,
          mul_one_div_cancel hKpos.ne']
      have hpoint (i : ℕ) :
          (∏ j : Fin (k - 1), y j i) / (∏ j : Fin (k - 1), (S j) ^ (1 / ((k : ℝ) - 1))) ≤
            ∑ j : Fin (k - 1), (1 / ((k : ℝ) - 1)) * ((y j i) ^ (k - 1) / S j) := by
        have hrew : (∏ j : Fin (k - 1), y j i) /
            (∏ j : Fin (k - 1), (S j) ^ (1 / ((k : ℝ) - 1))) =
            ∏ j : Fin (k - 1), ((y j i) ^ (k - 1) / S j) ^ (1 / ((k : ℝ) - 1)) := by
          rw [← Finset.prod_div_distrib]; refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [Real.div_rpow (by positivity) (hS_pos j).le,
            ← Real.rpow_natCast (y j i) (k - 1), ← Real.rpow_mul (Nat.cast_nonneg _),
            hKcast, mul_one_div_cancel hKpos.ne', Real.rpow_one]
        rw [hrew]
        exact Real.geom_mean_le_arith_mean_weighted Finset.univ
          (fun _ ↦ 1 / ((k : ℝ) - 1)) (fun j ↦ (y j i) ^ (k - 1) / S j)
          (fun _ _ ↦ by positivity) hw_sum (fun j _ ↦ div_nonneg (by positivity) (hS_pos j).le)
      calc ∑ i ∈ Finset.Icc 1 N,
              (∏ j : Fin (k - 1), y j i) / (∏ j : Fin (k - 1), (S j) ^ (1 / ((k : ℝ) - 1)))
          ≤ ∑ i ∈ Finset.Icc 1 N,
              ∑ j : Fin (k - 1), (1 / ((k : ℝ) - 1)) * ((y j i) ^ (k - 1) / S j) :=
            Finset.sum_le_sum fun i _ ↦ hpoint i
        _ = ∑ j : Fin (k - 1),
              (1 / ((k : ℝ) - 1)) * ((∑ i ∈ Finset.Icc 1 N, (y j i) ^ (k - 1)) / S j) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum, ← Finset.sum_div]
        _ = ∑ _j : Fin (k - 1), (1 / ((k : ℝ) - 1)) :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [show (∑ i ∈ Finset.Icc 1 N, (y j i) ^ (k - 1)) = S j from rfl,
                div_self (hS_pos j).ne', mul_one]
        _ = 1 := hw_sum
  have hDprod : ∏ _j : Fin (k - 1), D ^ (1 / ((k : ℝ) - 1)) = D := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.rpow_natCast (D ^ _) (k - 1), ← Real.rpow_mul hDpos.le,
      hKcast, one_div_mul_cancel hKpos.ne', Real.rpow_one]
  rw [higherCorrStar_eq_sum_prod x hk β a b hN]
  simp_rw [hstar_j, Real.div_rpow (hS_nn _) hDpos.le, Finset.prod_div_distrib, hDprod]
  exact div_le_div_of_nonneg_right hmain hDpos.le

private lemma limsup_higherCorrStar_rect_of_cubes (x : ℕ → ℝ) {k : ℕ} (hk : 2 ≤ k) (β : ℝ)
    (a b : Fin (k - 1) → ℝ) (hab : ∀ j, a j ≤ b j)
    (hcubes : ∀ j : Fin (k - 1),
      Filter.limsup (fun N ↦ (higherCorrStar x k β (fun _ ↦ a j) (fun _ ↦ b j) N : EReal))
        Filter.atTop ≤ (((b j - a j) ^ (k - 1) : ℝ) : EReal)) :
    Filter.limsup (fun N ↦ (higherCorrStar x k β a b N : EReal)) Filter.atTop ≤
      ((∏ j : Fin (k - 1), (b j - a j) : ℝ) : EReal) := by
  have hKpos : (0 : ℝ) < (k : ℝ) - 1 := by
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hKcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  rw [ereal_limsup_le_iff_eventually]; intro ε hε
  let F : ℝ → ℝ := fun δ ↦ ∏ j : Fin (k - 1), ((b j - a j) ^ (k - 1) + δ) ^ (1 / ((k : ℝ) - 1))
  have hF_cont : ContinuousAt F 0 := by
    have hcont : Continuous F := continuous_finsetProd Finset.univ fun j _ ↦
      (continuous_const.add continuous_id).rpow_const fun _ ↦ Or.inr (by positivity)
    exact hcont.continuousAt
  have hF0 : F 0 = ∏ j : Fin (k - 1), (b j - a j) := by
    dsimp only [F]; refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [add_zero, ← Real.rpow_natCast (b j - a j) (k - 1),
      ← Real.rpow_mul (sub_nonneg.mpr (hab j)), hKcast, mul_one_div_cancel hKpos.ne', Real.rpow_one]
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hF_cont ε hε
  let δ : ℝ := δ₀ / 2
  have hδ_pos : 0 < δ := half_pos hδ₀_pos
  have hFδ : F δ < (∏ j : Fin (k - 1), (b j - a j)) + ε := by
    have hlt := hδ₀ (show dist δ 0 < δ₀ by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; exact half_lt_self hδ₀_pos)
    rw [Real.dist_eq, hF0] at hlt; linarith [(abs_lt.mp hlt).2]
  have hev_all : ∀ᶠ N : ℕ in Filter.atTop, ∀ j : Fin (k - 1),
      higherCorrStar x k β (fun _ ↦ a j) (fun _ ↦ b j) N ≤ (b j - a j) ^ (k - 1) + δ :=
    Filter.eventually_all.mpr fun j ↦ (ereal_limsup_le_iff_eventually.mp (hcubes j)) δ hδ_pos
  filter_upwards [Filter.eventually_ge_atTop 1, hev_all] with N hN1 hNj
  refine (higherCorrStar_le_prod_rpow x hk β a b hN1).trans ?_
  refine (Finset.prod_le_prod₀ (fun j _ ↦ Real.rpow_nonneg (higherCorrStar_nonneg _ _ _ _ _ _) _)
    fun j _ ↦ Real.rpow_le_rpow (higherCorrStar_nonneg _ _ _ _ _ _) (hNj j) (by positivity)).trans
    hFδ.le

private lemma grid_partition_higherCorrStar_le (x : ℕ → ℝ) {k : ℕ} (hk : 2 ≤ k) (β : ℝ)
    {a b : Fin (k - 1) → ℝ} {s : ℝ} (N : ℕ) :
    higherCorrStar x k β (fun _ ↦ -s) (fun _ ↦ s) N ≤
      ∑ g : Fin (k - 1) → Fin 3,
        higherCorrStar x k β
          (fun j ↦ if g j = 0 then -s else if g j = 1 then a j else b j)
          (fun j ↦ if g j = 0 then a j else if g j = 1 then b j else s) N := by
  let lo : Fin (k - 1) → Fin 3 → ℝ := fun j c ↦ if c = 0 then -s else if c = 1 then a j else b j
  let hi : Fin (k - 1) → Fin 3 → ℝ := fun j c ↦ if c = 0 then a j else if c = 1 then b j else s
  rcases eq_or_ne N 0 with rfl | hN0
  · simp
  · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
    have hDpos : 0 < (N : ℝ) ^ ((k : ℝ) - ((k : ℝ) - 1) * β) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN1) _
    simp_rw [higherCorrStar_eq_sum_prod x hk β _ _ hN1]
    rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ hDpos.le
    rw [Finset.sum_comm]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsplit (j : Fin (k - 1)) :
        (coordCount x β (-s) s N i : ℝ) ≤
          ∑ c : Fin 3, (coordCount x β (lo j c) (hi j c) N i : ℝ) := by
      have hcard : coordCount x β (-s) s N i ≤
          coordCount x β (-s) (a j) N i + coordCount x β (a j) (b j) N i +
            coordCount x β (b j) s N i := by
        simp only [coordCount_def]
        refine (Finset.card_le_card (t :=
          ((Finset.Icc 1 N).filter fun r ↦ -s ≤ (N : ℝ) ^ β * signedDistModOne (x i - x r) ∧
            (N : ℝ) ^ β * signedDistModOne (x i - x r) ≤ a j) ∪
          ((Finset.Icc 1 N).filter fun r ↦ a j ≤ (N : ℝ) ^ β * signedDistModOne (x i - x r) ∧
            (N : ℝ) ^ β * signedDistModOne (x i - x r) ≤ b j) ∪
          ((Finset.Icc 1 N).filter fun r ↦ b j ≤ (N : ℝ) ^ β * signedDistModOne (x i - x r) ∧
            (N : ℝ) ^ β * signedDistModOne (x i - x r) ≤ s)) fun r hr ↦ ?_).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
        rw [Finset.mem_filter] at hr
        rw [Finset.mem_union, Finset.mem_union, Finset.mem_filter, Finset.mem_filter,
          Finset.mem_filter]
        set v : ℝ := (N : ℝ) ^ β * signedDistModOne (x i - x r)
        rcases le_or_gt v (a j) with h1 | h1
        · exact Or.inl (Or.inl ⟨hr.1, hr.2.1, h1⟩)
        · rcases le_or_gt v (b j) with h2 | h2
          · exact Or.inl (Or.inr ⟨hr.1, h1.le, h2⟩)
          · exact Or.inr ⟨hr.1, h2.le, hr.2.2⟩
      have hsum3 : ∑ c : Fin 3, (coordCount x β (lo j c) (hi j c) N i : ℝ) =
          (coordCount x β (-s) (a j) N i : ℝ) + (coordCount x β (a j) (b j) N i : ℝ) +
            (coordCount x β (b j) s N i : ℝ) := by
        rw [Fin.sum_univ_three]; simp [lo, hi, add_assoc]
      rw [hsum3]; exact_mod_cast hcard
    calc ∏ j : Fin (k - 1), (coordCount x β (-s) s N i : ℝ)
        ≤ ∏ j : Fin (k - 1), ∑ c : Fin 3, (coordCount x β (lo j c) (hi j c) N i : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun j _ ↦ hsplit j
      _ = ∑ g : Fin (k - 1) → Fin 3,
            ∏ j : Fin (k - 1), (coordCount x β (lo j (g j)) (hi j (g j)) N i : ℝ) :=
          Fintype.prod_sum (fun j c ↦ (coordCount x β (lo j c) (hi j c) N i : ℝ))

private lemma grid_partition_volume_sum {m : ℕ} (a b : Fin m → ℝ) (s : ℝ) :
    ∑ g : Fin m → Fin 3,
      ∏ j : Fin m,
        ((if g j = 0 then a j else if g j = 1 then b j else s) -
          (if g j = 0 then -s else if g j = 1 then a j else b j)) = (2 * s) ^ m := by
  let f : Fin m → Fin 3 → ℝ := fun j c ↦
    (if c = 0 then a j else if c = 1 then b j else s) -
      (if c = 0 then -s else if c = 1 then a j else b j)
  change ∑ g : Fin m → Fin 3, ∏ j : Fin m, f j (g j) = (2 * s) ^ m
  rw [← Fintype.prod_sum f]
  have h1 (j : Fin m) : ∑ c : Fin 3, f j c = 2 * s := by
    rw [Fin.sum_univ_three]; dsimp only [f]; norm_num; ring
  simp_rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma integral_prod_two_mul {m : ℕ} {s : ℝ} (hs : 0 ≤ s) :
    ∫ t in Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc (0 : ℝ) s),
      (∏ j : Fin m, (2 * t j)) = s ^ (2 * m) := by
  rw [MeasureTheory.volume_pi, MeasureTheory.Measure.restrict_pi_pi,
    MeasureTheory.integral_fintype_prod_eq_pow (f := fun u : ℝ ↦ 2 * u), Fintype.card_fin]
  have h1 : (∫ u : ℝ in Set.Icc (0 : ℝ) s, 2 * u) = s ^ 2 := by
    rw [← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le hs, intervalIntegral.integral_const_mul,
      integral_id]; ring
  rw [h1, ← pow_mul]

private lemma continuous_prod_two_mul (m : ℕ) :
    Continuous (fun t : Fin m → ℝ ↦ ∏ j : Fin m, (2 * t j)) :=
  continuous_finsetProd Finset.univ fun j _ ↦ continuous_const.mul (continuous_apply j)

private lemma higherCorrStar_tendsto_of_limsup_cubes (x : ℕ → ℝ) {k : ℕ} (hk : 2 ≤ k)
    {β : ℝ} (hβ0 : 0 ≤ β)
    (hcubes : ∀ a b : ℝ, a ≤ b → (β = 0 → -(1 / 2 : ℝ) ≤ a ∧ b ≤ 1 / 2) →
      Filter.limsup (fun N ↦ (higherCorrStar x k β (fun _ ↦ a) (fun _ ↦ b) N : EReal))
        Filter.atTop ≤ (((b - a) ^ (k - 1) : ℝ) : EReal)) :
    ∀ a b : Fin (k - 1) → ℝ, (∀ j, a j ≤ b j) →
      (β = 0 → ∀ j, -(1 / 2 : ℝ) ≤ a j ∧ b j ≤ 1 / 2) →
      Filter.Tendsto (fun N ↦ higherCorrStar x k β a b N) Filter.atTop
        (nhds (∏ j, (b j - a j))) := by
  classical
  have hrect_limsup : ∀ a b : Fin (k - 1) → ℝ, (∀ j, a j ≤ b j) →
      (β = 0 → ∀ j, -(1 / 2 : ℝ) ≤ a j ∧ b j ≤ 1 / 2) →
      Filter.limsup (fun N ↦ (higherCorrStar x k β a b N : EReal)) Filter.atTop ≤
        ((∏ j : Fin (k - 1), (b j - a j) : ℝ) : EReal) := fun a b hab h0 ↦
    limsup_higherCorrStar_rect_of_cubes x hk β a b hab fun j ↦
      hcubes (a j) (b j) (hab j) (fun hβ ↦ h0 hβ j)
  intro a b hab h0
  by_contra hnot
  have hup := ereal_limsup_le_iff_eventually.mp (hrect_limsup a b hab h0)
  have hfreq : ∃ η₀ > 0, ∃ᶠ N : ℕ in Filter.atTop,
      higherCorrStar x k β a b N < (∏ j : Fin (k - 1), (b j - a j)) - η₀ := by
    by_contra hno; push Not at hno
    apply hnot; rw [Metric.tendsto_atTop]; intro ε hε
    have hev : ∀ᶠ N : ℕ in Filter.atTop,
        dist (higherCorrStar x k β a b N) (∏ j : Fin (k - 1), (b j - a j)) < ε := by
      filter_upwards [hup (ε / 2) (half_pos hε), hno (ε / 2) (half_pos hε)] with N h1 h2
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
    exact Filter.eventually_atTop.mp hev
  obtain ⟨η₀, hη₀_pos, hfreq_ab⟩ := hfreq
  obtain ⟨s, hs_nn, hs_inc, hs_half⟩ := rect_subset_symm_cube_of_le (by omega : 1 ≤ k - 1) hab
  have hs_pos : 0 < s := by
    rcases eq_or_lt_of_le hs_nn with h0s | hpos
    · exfalso
      have hprod0 : ∏ j : Fin (k - 1), (b j - a j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin (k - 1)))
          (by have := hs_inc ⟨0, by omega⟩; have := hab ⟨0, by omega⟩; linarith)
      obtain ⟨N, _, hlt⟩ := Filter.frequently_atTop.mp hfreq_ab 0
      linarith [higherCorrStar_nonneg x k β a b N]
    · exact hpos
  have hs_beta0 : β = 0 → s ≤ 1 / 2 := fun hβ ↦ hs_half (h0 hβ)
  let lo : Fin (k - 1) → Fin 3 → ℝ := fun j c ↦ if c = 0 then -s else if c = 1 then a j else b j
  let hi : Fin (k - 1) → Fin 3 → ℝ := fun j c ↦ if c = 0 then a j else if c = 1 then b j else s
  let g₁ : Fin (k - 1) → Fin 3 := fun _ ↦ 1
  let others : Finset (Fin (k - 1) → Fin 3) := Finset.univ.erase g₁
  have hcell_le (g : Fin (k - 1) → Fin 3) (j : Fin (k - 1)) : lo j (g j) ≤ hi j (g j) := by
    have h1 := hs_inc j; have h2 := hab j
    dsimp only [lo, hi]; split_ifs <;> linarith
  have hcell_half (hβ : β = 0) (g : Fin (k - 1) → Fin 3) (j : Fin (k - 1)) :
      -(1 / 2 : ℝ) ≤ lo j (g j) ∧ hi j (g j) ≤ 1 / 2 := by
    have h1 := hs_inc j; have h2 := hs_beta0 hβ; have h3 := h0 hβ j; have h4 := hab j
    dsimp only [lo, hi]; split_ifs <;> constructor <;> linarith
  let Kcount : ℝ := (others.card : ℝ) + 1
  have hKcount_pos : 0 < Kcount := by positivity
  have hev_others : ∀ᶠ N : ℕ in Filter.atTop, ∀ g ∈ others,
      higherCorrStar x k β (fun j ↦ lo j (g j)) (fun j ↦ hi j (g j)) N ≤
        (∏ j : Fin (k - 1), (hi j (g j) - lo j (g j))) + η₀ / (2 * Kcount) := by
    have hall : ∀ g : Fin (k - 1) → Fin 3, ∀ᶠ N : ℕ in Filter.atTop,
        higherCorrStar x k β (fun j ↦ lo j (g j)) (fun j ↦ hi j (g j)) N ≤
          (∏ j : Fin (k - 1), (hi j (g j) - lo j (g j))) + η₀ / (2 * Kcount) := fun g ↦
      (ereal_limsup_le_iff_eventually.mp
        (hrect_limsup _ _ (hcell_le g) (fun hβ ↦ hcell_half hβ g)))
        (η₀ / (2 * Kcount)) (by positivity)
    exact (Filter.eventually_all.mpr hall).mono fun N hN g _ ↦ hN g
  have hfreq_cube : ∃ᶠ N : ℕ in Filter.atTop,
      higherCorrStar x k β (fun _ ↦ -s) (fun _ ↦ s) N < (2 * s) ^ (k - 1) - η₀ / 2 := by
    refine (hfreq_ab.and_eventually hev_others).mono fun N ⟨hab_lt, hoth⟩ ↦ ?_
    have hpart : higherCorrStar x k β (fun _ ↦ -s) (fun _ ↦ s) N ≤
        ∑ g : Fin (k - 1) → Fin 3,
          higherCorrStar x k β (fun j ↦ lo j (g j)) (fun j ↦ hi j (g j)) N :=
      grid_partition_higherCorrStar_le x hk β N
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ g₁)] at hpart
    have hg1_eq : higherCorrStar x k β (fun j ↦ lo j (g₁ j)) (fun j ↦ hi j (g₁ j)) N =
        higherCorrStar x k β a b N := rfl
    rw [hg1_eq] at hpart
    have hsum_oth : ∑ g ∈ others,
        higherCorrStar x k β (fun j ↦ lo j (g j)) (fun j ↦ hi j (g j)) N ≤
        (∑ g ∈ others, ∏ j : Fin (k - 1), (hi j (g j) - lo j (g j))) +
          (others.card : ℝ) * (η₀ / (2 * Kcount)) := by
      calc ∑ g ∈ others, higherCorrStar x k β (fun j ↦ lo j (g j)) (fun j ↦ hi j (g j)) N
          ≤ ∑ g ∈ others,
              ((∏ j : Fin (k - 1), (hi j (g j) - lo j (g j))) + η₀ / (2 * Kcount)) :=
            Finset.sum_le_sum fun g hg ↦ hoth g hg
        _ = (∑ g ∈ others, ∏ j : Fin (k - 1), (hi j (g j) - lo j (g j))) +
              (others.card : ℝ) * (η₀ / (2 * Kcount)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hvol_split : (∏ j : Fin (k - 1), (b j - a j)) +
        ∑ g ∈ others, ∏ j : Fin (k - 1), (hi j (g j) - lo j (g j)) = (2 * s) ^ (k - 1) := by
      have hv : ∑ g : Fin (k - 1) → Fin 3,
          ∏ j : Fin (k - 1), (hi j (g j) - lo j (g j)) = (2 * s) ^ (k - 1) :=
        grid_partition_volume_sum a b s
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ g₁)] at hv
      simpa only [lo, hi, g₁, one_ne_zero, ↓reduceIte] using hv
    have herr_lt : (others.card : ℝ) * (η₀ / (2 * Kcount)) < η₀ / 2 := by
      rw [show (others.card : ℝ) * (η₀ / (2 * Kcount)) =
        ((others.card : ℝ) / Kcount) * (η₀ / 2) by ring]
      have hlt1 : (others.card : ℝ) / Kcount < 1 := by
        rw [div_lt_one hKcount_pos]; dsimp only [Kcount]; linarith
      nlinarith
    linarith
  let η : ℝ := η₀ / 2
  have hη_pos : 0 < η := half_pos hη₀_pos
  have hcont_s : ContinuousAt (fun t : Fin (k - 1) → ℝ ↦ ∏ j : Fin (k - 1), (2 * t j))
      (fun _ ↦ s) := (continuous_prod_two_mul (k - 1)).continuousAt
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hcont_s (η / 2) (half_pos hη_pos)
  let δ : ℝ := min (s / 2) (δ₁ / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hs_pos) (half_pos hδ₁_pos)
  have hδ_le_s : δ ≤ s / 2 := min_le_left _ _
  have hδ_lt_δ₁ : δ < δ₁ := (min_le_right _ _).trans_lt (half_lt_self hδ₁_pos)
  let Q : Set (Fin (k - 1) → ℝ) := Set.pi Set.univ fun _ : Fin (k - 1) ↦ Set.Icc (0 : ℝ) s
  let C₀ : Set (Fin (k - 1) → ℝ) := Set.pi Set.univ fun _ : Fin (k - 1) ↦ Set.Icc (s - δ) s
  have hC₀_sub : C₀ ⊆ Q := fun t ht j _ ↦
    ⟨by linarith [(ht j (Set.mem_univ j)).1], (ht j (Set.mem_univ j)).2⟩
  have hC₀_meas : MeasurableSet C₀ := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hQ_meas : MeasurableSet Q := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hC₀_vol : MeasureTheory.volume.real C₀ = δ ^ (k - 1) := by
    rw [MeasureTheory.measureReal_def,
      show C₀ = Set.Icc (fun _ : Fin (k - 1) ↦ s - δ) (fun _ ↦ s) by ext t; simp [C₀, Pi.le_def],
      Real.volume_Icc_pi_toReal (fun _ ↦ by linarith), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]; ring_nf
  have hQ_vol : MeasureTheory.volume.real Q = s ^ (k - 1) := by
    rw [MeasureTheory.measureReal_def,
      show Q = Set.Icc (fun _ : Fin (k - 1) ↦ (0 : ℝ)) (fun _ ↦ s) by ext t; simp [Q, Pi.le_def],
      Real.volume_Icc_pi_toReal (fun _ ↦ hs_nn), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]; simp
  have hC₀_prod : ∀ t ∈ C₀, (2 * s) ^ (k - 1) - η / 2 < ∏ j : Fin (k - 1), (2 * t j) := by
    intro t ht
    have hdist : dist t (fun _ ↦ s) < δ₁ := by
      rw [dist_pi_lt_iff hδ₁_pos]; intro j; rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [(ht j (Set.mem_univ j)).1], by linarith [(ht j (Set.mem_univ j)).2]⟩
    have hlt := hδ₁ hdist
    rw [Real.dist_eq, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hlt
    linarith [(abs_lt.mp hlt).1]
  let ε : ℝ := (η / 4) * (δ / s) ^ (k - 1)
  have hε_pos : 0 < ε := by positivity
  have hε_bound : ε * s ^ (k - 1) < (η / 2) * δ ^ (k - 1) := by
    have h1 : ε * s ^ (k - 1) = (η / 4) * δ ^ (k - 1) := by
      dsimp only [ε]; rw [div_pow]; field_simp [hs_pos.ne']
    rw [h1]; exact mul_lt_mul_of_pos_right (by linarith) (pow_pos hδ_pos _)
  have hQ_comp : IsCompact Q := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have huc := hQ_comp.uniformContinuousOn_of_continuous
    (continuous_prod_two_mul (k - 1)).continuousOn
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε_pos)
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (s / r₀)
  let M : ℕ := max 1 M₀
  have hM1 : 1 ≤ M := le_max_left 1 M₀
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hsM_lt : s / (M : ℝ) < r₀ := by
    have hgt : s / r₀ < (M : ℝ) :=
      hM₀.trans_le (by exact_mod_cast le_max_right 1 M₀ : (M₀ : ℝ) ≤ (M : ℝ))
    rw [div_lt_iff₀ hMpos]; rwa [div_lt_iff₀ hr₀_pos, mul_comm] at hgt
  let corner (idx : Fin (k - 1) → Fin M) : Fin (k - 1) → ℝ :=
    fun j ↦ (((idx j).val + 1 : ℕ) : ℝ) * s / (M : ℝ)
  have hcorner_mem (idx : Fin (k - 1) → Fin M) : corner idx ∈ Q := fun j _ ↦ by
    refine ⟨by positivity, (div_le_iff₀ hMpos).mpr ?_⟩
    have hle : (((idx j).val + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (idx j).isLt
    nlinarith
  have hev_corners : ∀ᶠ N : ℕ in Filter.atTop, ∀ idx : Fin (k - 1) → Fin M,
      higherCorrStar x k β (fun j ↦ -corner idx j) (corner idx) N ≤
        (∏ j : Fin (k - 1), (2 * corner idx j)) + ε / 2 := by
    refine Filter.eventually_all.mpr fun idx ↦ ?_
    have hle : ∀ j, -corner idx j ≤ corner idx j := fun j ↦ by
      have h0c := (hcorner_mem idx j (Set.mem_univ j)).1; linarith
    have h0' : β = 0 → ∀ j, -(1 / 2 : ℝ) ≤ -corner idx j ∧ corner idx j ≤ 1 / 2 := fun hβ j ↦ by
      have hm := hcorner_mem idx j (Set.mem_univ j); have hsh := hs_beta0 hβ
      exact ⟨by linarith [hm.2], by linarith [hm.2]⟩
    have hvol_eq : ∏ j : Fin (k - 1), (corner idx j - (-corner idx j)) =
        ∏ j : Fin (k - 1), (2 * corner idx j) := Finset.prod_congr rfl fun _ _ ↦ by ring
    simpa only [hvol_eq] using
      (ereal_limsup_le_iff_eventually.mp (hrect_limsup _ _ hle h0')) (ε / 2) (half_pos hε_pos)
  have hev_scale : ∀ᶠ N : ℕ in Filter.atTop, 1 ≤ N ∧ s / (N : ℝ) ^ β ≤ 1 / 2 := by
    rcases eq_or_lt_of_le hβ0 with rfl | hβ_pos
    · exact (Filter.eventually_ge_atTop 1).mono fun N hN ↦ ⟨hN, by simpa using hs_beta0 rfl⟩
    · have htend : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ β) Filter.atTop Filter.atTop :=
        (tendsto_rpow_atTop hβ_pos).comp tendsto_natCast_atTop_atTop
      filter_upwards [Filter.eventually_ge_atTop 1, htend.eventually_ge_atTop (2 * s)]
        with N hN hNs
      exact ⟨hN, by
        rw [div_le_div_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) β) two_pos]; linarith⟩
  obtain ⟨N, ⟨hcube_lt, hcorn, ⟨hN1, hsN⟩⟩⟩ :=
    (hfreq_cube.and_eventually (hev_corners.and hev_scale)).exists
  have hpt_Q : ∀ t ∈ Q,
      higherCorrStar x k β (fun j ↦ -t j) t N ≤ (∏ j : Fin (k - 1), (2 * t j)) + ε := by
    intro t ht
    let idx : Fin (k - 1) → Fin M := fun j ↦ ⟨min (M - 1) ⌊t j * (M : ℝ) / s⌋₊, by omega⟩
    have hle_c (j : Fin (k - 1)) : t j ≤ corner idx j := by
      dsimp only [corner, idx]; rw [le_div_iff₀ hMpos]
      by_cases hlt : ⌊t j * (M : ℝ) / s⌋₊ < M - 1
      · rw [min_eq_right hlt.le, Nat.cast_add, Nat.cast_one]
        have := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (t j * (M : ℝ) / s)).le hs_pos.le
        rwa [div_mul_cancel₀ _ hs_pos.ne'] at this
      · rw [min_eq_left (by omega : M - 1 ≤ ⌊t j * (M : ℝ) / s⌋₊), show M - 1 + 1 = M by omega]
        have hts := (ht j (Set.mem_univ j)).2; nlinarith
    have hdist_c : dist t (corner idx) < r₀ := by
      rw [dist_pi_lt_iff hr₀_pos]; intro j
      have hge_c : corner idx j - s / (M : ℝ) ≤ t j := by
        dsimp only [corner, idx]
        have hsub : (((min (M - 1) ⌊t j * (M : ℝ) / s⌋₊ + 1 : ℕ) : ℝ) * s / (M : ℝ)) -
            s / (M : ℝ) = ((min (M - 1) ⌊t j * (M : ℝ) / s⌋₊ : ℕ) : ℝ) * s / (M : ℝ) := by
          push_cast; ring
        rw [hsub, div_le_iff₀ hMpos]
        have hmin_le : ((min (M - 1) ⌊t j * (M : ℝ) / s⌋₊ : ℕ) : ℝ) ≤
            ((⌊t j * (M : ℝ) / s⌋₊ : ℕ) : ℝ) := by exact_mod_cast min_le_right _ _
        have hfl := Nat.floor_le (div_nonneg
          (mul_nonneg (ht j (Set.mem_univ j)).1 hMpos.le) hs_pos.le)
        calc ((min (M - 1) ⌊t j * (M : ℝ) / s⌋₊ : ℕ) : ℝ) * s
            ≤ ((⌊t j * (M : ℝ) / s⌋₊ : ℕ) : ℝ) * s := mul_le_mul_of_nonneg_right hmin_le hs_pos.le
          _ ≤ (t j * (M : ℝ) / s) * s := mul_le_mul_of_nonneg_right hfl hs_pos.le
          _ = t j * (M : ℝ) := div_mul_cancel₀ _ hs_pos.ne'
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hle_c j], by linarith [hle_c j]⟩
    have hprod_close := hr₀ t ht (corner idx) (hcorner_mem idx) hdist_c
    rw [Real.dist_eq] at hprod_close
    have hmono : higherCorrStar x k β (fun j ↦ -t j) t N ≤
        higherCorrStar x k β (fun j ↦ -corner idx j) (corner idx) N :=
      higherCorrStar_mono x k β (fun j ↦ ⟨by linarith [hle_c j], hle_c j⟩) N
    linarith [hcorn idx, (abs_lt.mp hprod_close).1]
  have hpt_C₀ : ∀ t ∈ C₀,
      higherCorrStar x k β (fun j ↦ -t j) t N ≤ (∏ j : Fin (k - 1), (2 * t j)) - η / 2 := by
    intro t ht
    have hmono : higherCorrStar x k β (fun j ↦ -t j) t N ≤
        higherCorrStar x k β (fun _ ↦ -s) (fun _ ↦ s) N :=
      higherCorrStar_mono x k β (fun j ↦
        ⟨by linarith [(ht j (Set.mem_univ j)).2], (ht j (Set.mem_univ j)).2⟩) N
    have hcube' : higherCorrStar x k β (fun _ ↦ -s) (fun _ ↦ s) N < (2 * s) ^ (k - 1) - η :=
      hcube_lt
    linarith [hC₀_prod t ht]
  let f : (Fin (k - 1) → ℝ) → ℝ := fun t ↦ higherCorrStar x k β (fun j ↦ -t j) t N
  let g : (Fin (k - 1) → ℝ) → ℝ := fun t ↦
    (∏ j : Fin (k - 1), (2 * t j)) + (if t ∈ C₀ then -(η / 2) else ε)
  have hf_int : MeasureTheory.IntegrableOn f Q := integrableOn_higherCorrStar_symm x hk β s hN1
  have hQ_fin : MeasureTheory.volume Q ≠ ⊤ := hQ_comp.measure_lt_top.ne
  have hprod_int : MeasureTheory.IntegrableOn (fun t : Fin (k - 1) → ℝ ↦
      ∏ j : Fin (k - 1), (2 * t j)) Q :=
    (continuous_prod_two_mul (k - 1)).continuousOn.integrableOn_compact hQ_comp
  have hind_eq : (fun t : Fin (k - 1) → ℝ ↦ if t ∈ C₀ then -(η / 2) else ε) =
      fun t ↦ ε + C₀.indicator (fun _ ↦ -(η / 2 + ε)) t := by
    ext t; by_cases ht : t ∈ C₀ <;> simp [ht]
  have hind_int : MeasureTheory.IntegrableOn
      (fun t : Fin (k - 1) → ℝ ↦ if t ∈ C₀ then -(η / 2) else ε) Q := by
    rw [hind_eq]
    exact (MeasureTheory.integrableOn_const hQ_fin).add
      ((MeasureTheory.integrableOn_const hQ_fin).indicator hC₀_meas)
  have hg_int : MeasureTheory.IntegrableOn g Q := hprod_int.add hind_int
  have hfg : ∀ t ∈ Q, f t ≤ g t := fun t ht ↦ by
    dsimp only [f, g]; split_ifs with htC
    · linarith [hpt_C₀ t htC]
    · exact hpt_Q t ht
  have hint_le : (∫ t in Q, f t) ≤ ∫ t in Q, g t :=
    MeasureTheory.setIntegral_mono_on hf_int hg_int hQ_meas hfg
  have hint_g : (∫ t in Q, g t) =
      s ^ (2 * (k - 1)) + ε * s ^ (k - 1) - (η / 2 + ε) * δ ^ (k - 1) := by
    dsimp only [g]
    rw [MeasureTheory.integral_add hprod_int hind_int, integral_prod_two_mul hs_nn, hind_eq,
      MeasureTheory.integral_add (MeasureTheory.integrableOn_const hQ_fin)
        ((MeasureTheory.integrableOn_const hQ_fin).indicator hC₀_meas),
      MeasureTheory.setIntegral_const, smul_eq_mul, hQ_vol,
      MeasureTheory.setIntegral_indicator hC₀_meas, Set.inter_eq_right.mpr hC₀_sub,
      MeasureTheory.setIntegral_const, smul_eq_mul, hC₀_vol]
    ring
  have hlo_int : s ^ (2 * (k - 1)) ≤ ∫ t in Q, f t :=
    integral_higherCorrStar_symm_ge x hk β hs_nn hN1 hsN
  have hδε_pos : 0 < ε * δ ^ (k - 1) := mul_pos hε_pos (pow_pos hδ_pos _)
  linarith

/-- Three-way characterization of higher-order weak correlations for $0 < \beta < 1$ and
$k \ge 2$: Poissonian $(k, \beta)$-correlations are equivalent to convergence of
$R_k^*(\beta; \mathcal{R}, N)$ to $\lambda(\mathcal{R})$ on all closed rectangles and to the
cube $\limsup$ bound $\limsup_{N \to \infty} R_k^*(\beta; [a, b]^{k-1}, N) \le (b - a)^{k-1}$. -/
theorem equivalent_k_correl_tfae (x : ℕ → ℝ) {k : ℕ} (hk : 2 ≤ k) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    List.TFAE
      [HasHigherBetaPPC x k β,
       ∀ a b : Fin (k - 1) → ℝ, (∀ j, a j ≤ b j) →
         Filter.Tendsto (fun N ↦ higherCorrStar x k β a b N) Filter.atTop
           (nhds (∏ j, (b j - a j))),
       ∀ a b : ℝ, a ≤ b →
         Filter.limsup (fun N ↦ (higherCorrStar x k β (fun _ ↦ a) (fun _ ↦ b) N : EReal))
           Filter.atTop ≤ (((b - a) ^ (k - 1) : ℝ) : EReal)] := by
  tfae_have 1 → 2 := fun h a b hab ↦ by
    rw [hasHigherBetaPPC_of_ne_zero_iff x k hβ0.ne'] at h
    obtain ⟨s, _, hs_inc, _⟩ := rect_subset_symm_cube_of_le (by omega : 1 ≤ k - 1) hab
    have hcube := h (fun _ ↦ -s) (fun _ ↦ s) (fun _ ↦ by linarith)
    have hcbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in Filter.atTop,
        higherCorr x k β (fun _ ↦ -s) (fun _ ↦ s) N ≤ C := by
      refine ⟨(∏ _j : Fin (k - 1), (s - (-s))) + 1, by
        have : 0 ≤ ∏ _j : Fin (k - 1), (s - (-s)) := Finset.prod_nonneg fun _ _ ↦ by linarith
        linarith, ?_⟩
      filter_upwards [Filter.eventually_atTop.mpr
        (Metric.tendsto_atTop.mp hcube 1 zero_lt_one)] with N hN
      rw [Real.dist_eq] at hN; linarith [(abs_lt.mp hN).2]
    exact (tendsto_higherCorr_iff_tendsto_higherCorrStar_of_cube x hs_inc
      (tendsto_higherCorrStar_sub_higherCorr_cube_zero_of_corr_bdd x hk hβ1 (-s) s hcbdd)).mp
      (h a b hab)
  tfae_have 2 → 1 := fun h ↦ by
    rw [hasHigherBetaPPC_of_ne_zero_iff x k hβ0.ne']; intro a b hab
    obtain ⟨s, _, hs_inc, _⟩ := rect_subset_symm_cube_of_le (by omega : 1 ≤ k - 1) hab
    have hcube := h (fun _ ↦ -s) (fun _ ↦ s) (fun _ ↦ by linarith)
    have hsbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in Filter.atTop,
        higherCorrStar x k β (fun _ ↦ -s) (fun _ ↦ s) N ≤ C := by
      refine ⟨(∏ _j : Fin (k - 1), (s - (-s))) + 1, by
        have : 0 ≤ ∏ _j : Fin (k - 1), (s - (-s)) := Finset.prod_nonneg fun _ _ ↦ by linarith
        linarith, ?_⟩
      filter_upwards [Filter.eventually_atTop.mpr
        (Metric.tendsto_atTop.mp hcube 1 zero_lt_one)] with N hN
      rw [Real.dist_eq] at hN; linarith [(abs_lt.mp hN).2]
    exact (tendsto_higherCorr_iff_tendsto_higherCorrStar_of_cube x hs_inc
      (tendsto_higherCorrStar_sub_higherCorr_cube_zero_of_star_bdd x hk hβ1 (-s) s hsbdd)).mpr
      (h a b hab)
  tfae_have 2 → 3 := fun h a b hab ↦ by
    have ht := h (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ hab)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at ht
    exact ereal_limsup_le_of_tendsto ht
  tfae_have 3 → 2 := fun h a b hab ↦
    higherCorrStar_tendsto_of_limsup_cubes x hk hβ0.le
      (fun c d hcd _ ↦ h c d hcd) a b hab (fun h0 ↦ absurd h0 hβ0.ne')
  tfae_finish

/-- Three-way characterization of higher-order weak correlations at $\beta = 0$ and $k \ge 2$:
Poissonian $(k, 0)$-correlations are equivalent to convergence of $R_k^*(0; \mathcal{R}, N)$ to
$\lambda(\mathcal{R})$ on all closed rectangles in $[-1/2, 1/2]^{k-1}$ and to the cube
$\limsup$ bound $\limsup_{N \to \infty} R_k^*(0; [a, b]^{k-1}, N) \le (b - a)^{k-1}$ for
$-1/2 \le a \le b \le 1/2$. -/
theorem equivalent_k_correl_zero_tfae (x : ℕ → ℝ) {k : ℕ} (hk : 2 ≤ k) :
    List.TFAE
      [HasHigherBetaPPC x k 0,
       ∀ a b : Fin (k - 1) → ℝ, (∀ j, -(1 / 2 : ℝ) ≤ a j ∧ a j ≤ b j ∧ b j ≤ 1 / 2) →
         Filter.Tendsto (fun N ↦ higherCorrStar x k 0 a b N) Filter.atTop
           (nhds (∏ j, (b j - a j))),
       ∀ a b : ℝ, -(1 / 2 : ℝ) ≤ a → a ≤ b → b ≤ 1 / 2 →
         Filter.limsup (fun N ↦ (higherCorrStar x k 0 (fun _ ↦ a) (fun _ ↦ b) N : EReal))
           Filter.atTop ≤ (((b - a) ^ (k - 1) : ℝ) : EReal)] := by
  tfae_have 1 → 2 := fun h a b hab ↦ by
    rw [hasHigherBetaPPC_zero_iff] at h
    have hcube := h (fun _ ↦ -(1 / 2 : ℝ)) (fun _ ↦ (1 / 2 : ℝ))
      (fun _ ↦ ⟨le_rfl, by norm_num, le_rfl⟩)
    have hcbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in Filter.atTop,
        higherCorr x k 0 (fun _ ↦ -(1 / 2 : ℝ)) (fun _ ↦ (1 / 2 : ℝ)) N ≤ C := by
      refine ⟨2, by norm_num, ?_⟩
      filter_upwards [Filter.eventually_atTop.mpr
        (Metric.tendsto_atTop.mp hcube 1 zero_lt_one)] with N hN
      have hprod1 : ∏ _j : Fin (k - 1), ((1 / 2 : ℝ) - -(1 / 2 : ℝ)) = 1 := by norm_num
      rw [Real.dist_eq, hprod1] at hN; linarith [(abs_lt.mp hN).2]
    exact (tendsto_higherCorr_iff_tendsto_higherCorrStar_of_cube x
      (fun j ↦ ⟨(hab j).1, (hab j).2.2⟩)
      (tendsto_higherCorrStar_sub_higherCorr_cube_zero_of_corr_bdd x hk zero_lt_one _ _ hcbdd)).mp
      (h a b hab)
  tfae_have 2 → 1 := fun h ↦ by
    rw [hasHigherBetaPPC_zero_iff]; intro a b hab
    have hcube := h (fun _ ↦ -(1 / 2 : ℝ)) (fun _ ↦ (1 / 2 : ℝ))
      (fun _ ↦ ⟨le_rfl, by norm_num, le_rfl⟩)
    have hsbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in Filter.atTop,
        higherCorrStar x k 0 (fun _ ↦ -(1 / 2 : ℝ)) (fun _ ↦ (1 / 2 : ℝ)) N ≤ C := by
      refine ⟨2, by norm_num, ?_⟩
      filter_upwards [Filter.eventually_atTop.mpr
        (Metric.tendsto_atTop.mp hcube 1 zero_lt_one)] with N hN
      have hprod1 : ∏ _j : Fin (k - 1), ((1 / 2 : ℝ) - -(1 / 2 : ℝ)) = 1 := by norm_num
      rw [Real.dist_eq, hprod1] at hN; linarith [(abs_lt.mp hN).2]
    exact (tendsto_higherCorr_iff_tendsto_higherCorrStar_of_cube x
      (fun j ↦ ⟨(hab j).1, (hab j).2.2⟩)
      (tendsto_higherCorrStar_sub_higherCorr_cube_zero_of_star_bdd x hk zero_lt_one _ _ hsbdd)).mpr
      (h a b hab)
  tfae_have 2 → 3 := fun h a b ha hab hb ↦ by
    have ht := h (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ ⟨ha, hab, hb⟩)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at ht
    exact ereal_limsup_le_of_tendsto ht
  tfae_have 3 → 2 := fun h a b hab ↦
    higherCorrStar_tendsto_of_limsup_cubes x hk le_rfl
      (fun c d hcd hhalf ↦ h c d (hhalf rfl).1 hcd (hhalf rfl).2)
      a b (fun j ↦ (hab j).2.1) (fun _ j ↦ ⟨(hab j).1, (hab j).2.2⟩)
  tfae_finish


end Papers.arxiv_2112_11813
