module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Khosravi, Roy S. Smith,
   "Regularized Identification with Internal Positivity Side-Information", arXiv:2111.00407
   (v1), https://arxiv.org/abs/2111.00407. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_00407.MultipleSimplePolesQP

/-!
# Counterexample to Verbatim Sign Error in `\label{eqn:min_rho_x_finite_dim_SNP}`

Formal counterexample proving `erratum_snpQPObjectiveVerbatim_counterexample` for Section 7.2
(`\label{eqn:min_rho_x_finite_dim_SNP}`, `sec_007_Extentions.tex`, line 289) of M. Khosravi and
R. S. Smith, *Regularized Identification with Internal Positivity Side-Information*,
`arXiv:2111.00407v1`, proved under standard Lean axioms.

Because the verbatim QP data-fit term writes $- B^{\mathrm{i}} a^{\mathrm{i}}$ instead of
$+ B^{\mathrm{i}} a^{\mathrm{i}}$, its global minimizer negates the optimal imaginary weight
vector $a^{\mathrm{i},*}$, failing optimality for `snpQPObjective`, `J_trunc_SNP`, and `J_F_SNP`
across every horizon $m \in \mathbb{N}$ whenever $a^{\mathrm{i},*} \ne 0$.
-/

public section

namespace Papers.arxiv_2111_00407

open scoped BigOperators Matrix

private lemma cos_two_pi_div_three_val : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
  rw [show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]

private lemma cos_four_pi_div_three_val : Real.cos (4 * Real.pi / 3) = -(1 / 2 : ℝ) := by
  rw [show (4 : ℝ) * Real.pi / 3 = Real.pi + Real.pi / 3 by ring, Real.cos_add,
    Real.cos_pi, Real.sin_pi, neg_one_mul, zero_mul, sub_zero, Real.cos_pi_div_three]

private lemma cos_eight_pi_div_three_val : Real.cos (8 * Real.pi / 3) = -(1 / 2 : ℝ) := by
  rw [show (8 : ℝ) * Real.pi / 3 = 2 * Real.pi / 3 + ((1 : ℕ) : ℝ) * (2 * Real.pi) by
      push_cast; ring,
    Real.cos_add_nat_mul_two_pi, cos_two_pi_div_three_val]

private lemma sin_two_pi_div_three_val :
    Real.sin (2 * Real.pi / 3) = Real.sin (Real.pi / 3) := by
  rw [show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub]

private lemma sin_four_pi_div_three_val :
    Real.sin (4 * Real.pi / 3) = -Real.sin (Real.pi / 3) := by
  rw [show (4 : ℝ) * Real.pi / 3 = Real.pi + Real.pi / 3 by ring, Real.sin_add,
    Real.sin_pi, Real.cos_pi, zero_mul, zero_add, neg_one_mul]

private lemma sin_eight_pi_div_three_val :
    Real.sin (8 * Real.pi / 3) = Real.sin (Real.pi / 3) := by
  rw [show (8 : ℝ) * Real.pi / 3 = 2 * Real.pi / 3 + ((1 : ℕ) : ℝ) * (2 * Real.pi) by
      push_cast; ring,
    Real.sin_add_nat_mul_two_pi, sin_two_pi_div_three_val]

private lemma mulVec_dotProduct_mulVec {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (x y : Fin n → ℝ) :
    (A *ᵥ x) ⬝ᵥ (B *ᵥ y) = x ⬝ᵥ ((Aᵀ * B) *ᵥ y) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    dotProduct_comm]

private lemma snpQPObjectiveVerbatim_eq {n_D : ℕ} (K : ℕ → ℕ → ℝ) (D : IdentificationData n_D)
    (ρ : ℝ) (n : ℕ) (lam eps : ℝ) (m : ℕ) (aRe aIm : Fin n → ℝ)
    (x : Fin (n_D + (m + 1)) → ℝ) :
    snpQPObjectiveVerbatim K D ρ n lam eps m aRe aIm x =
      snpQPObjective K D ρ n lam eps m aRe (-aIm) x := by
  rw [snpQPObjectiveVerbatim_def, snpQPObjective_def]
  have hsum_eq :
      (∑ i : Fin n_D,
          (vecY D i - (matBr D ρ n *ᵥ aRe) i - (matBi D ρ n *ᵥ aIm) i -
            (qpPredMatrix K D.u D.t m *ᵥ x) i) ^ 2) =
        ∑ i : Fin n_D,
          (vecY D i - (matBr D ρ n *ᵥ aRe) i + (matBi D ρ n *ᵥ (-aIm)) i -
            (qpPredMatrix K D.u D.t m *ᵥ x) i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.mulVec_neg, Pi.neg_apply]; ring
  have hE_eq :
      (∑ j : Fin n, ((matE n *ᵥ aIm) j) ^ 2) = ∑ j : Fin n, ((matE n *ᵥ (-aIm)) j) ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.mulVec_neg, Pi.neg_apply]; ring
  rw [hsum_eq, hE_eq]

private lemma four_sq_cauchy_schwarz (A B r₁ r₂ : ℝ) :
    8 * ((1 / 2 : ℝ) * A - B + (3 / 4 : ℝ) * r₁ + (3 / 4 : ℝ) * r₂) ^ 2 ≤
      19 * (A ^ 2 + B ^ 2 + r₁ ^ 2 + r₂ ^ 2) := by
  let S : ℝ := (1 / 2 : ℝ) * A - B + (3 / 4 : ℝ) * r₁ + (3 / 4 : ℝ) * r₂
  have h1 : 0 ≤ (19 * A - 4 * S) ^ 2 + (19 * B + 8 * S) ^ 2 +
      (19 * r₁ - 6 * S) ^ 2 + (19 * r₂ - 6 * S) ^ 2 := by positivity
  have hid : (19 * A - 4 * S) ^ 2 + (19 * B + 8 * S) ^ 2 +
      (19 * r₁ - 6 * S) ^ 2 + (19 * r₂ - 6 * S) ^ 2 =
      361 * (A ^ 2 + B ^ 2 + r₁ ^ 2 + r₂ ^ 2) - 152 * S ^ 2 := by
    dsimp only [S]; ring
  change 8 * S ^ 2 ≤ 19 * (A ^ 2 + B ^ 2 + r₁ ^ 2 + r₂ ^ 2)
  linarith

private lemma snp_flip_imag_feasible {K : ℕ → ℕ → ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ] (hKH : RKHS.IsSeqRKHS K H)
    {n_D n : ℕ} (hn : 0 < n) (D : IdentificationData n_D) {t_min : ℤ}
    (hu : VanishesBefore D.u t_min) {ρ a_min : ℝ} (hρ : 0 < ρ) {m : ℕ}
    {aRe aIm : Fin n → ℝ} {x : Fin (n_D + (m + 1)) → ℝ}
    (hfeas : IsSNPQPFeasible K D.u D.t ρ n a_min m aRe aIm x)
    (hh_bd : ∀ s : Fin (m + 1), |reconstructH H D t_min m x s.1| ≤ a_min * ρ ^ s.1) :
    IsSNPQPFeasible K D.u D.t ρ n a_min m aRe (-aIm) x := by
  obtain ⟨_, him_sys, hge_amin⟩ := isSNPQPFeasible_iff.mp hfeas
  have hflip_sys : matVr n n *ᵥ (-aIm) + matVi n n *ᵥ aRe = 0 := by
    have heven : ∀ (v : Fin n → ℝ) (i : Fin n),
        (matVr n n *ᵥ v) ⟨(n - i.1) % n, Nat.mod_lt _ hn⟩ = (matVr n n *ᵥ v) i := fun v i ↦ by
      simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rcases eq_or_lt_of_le (Nat.zero_le i.1) with hi0 | hipos
      · simp [matVr_apply, hi0.symm]
      · have hmod : (n - i.1) % n = n - i.1 := Nat.mod_eq_of_lt (by omega)
        have h2 : 2 * Real.pi * (((n - i.1) % n : ℕ) : ℝ) * (k.1 : ℝ) / (n : ℝ) =
            -(2 * Real.pi * (i.1 : ℝ) * (k.1 : ℝ) / (n : ℝ)) + (k.1 : ℝ) * (2 * Real.pi) := by
          rw [hmod, Nat.cast_sub i.2.le]
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'; field_simp; ring
        simp only [matVr_apply, h2, Real.cos_add_nat_mul_two_pi, Real.cos_neg]
    have hodd : ∀ (v : Fin n → ℝ) (i : Fin n),
        (matVi n n *ᵥ v) ⟨(n - i.1) % n, Nat.mod_lt _ hn⟩ = -(matVi n n *ᵥ v) i := fun v i ↦ by
      simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rcases eq_or_lt_of_le (Nat.zero_le i.1) with hi0 | hipos
      · simp [matVi_apply, hi0.symm]
      · have hmod : (n - i.1) % n = n - i.1 := Nat.mod_eq_of_lt (by omega)
        have h2 : 2 * Real.pi * (((n - i.1) % n : ℕ) : ℝ) * (k.1 : ℝ) / (n : ℝ) =
            -(2 * Real.pi * (i.1 : ℝ) * (k.1 : ℝ) / (n : ℝ)) + (k.1 : ℝ) * (2 * Real.pi) := by
          rw [hmod, Nat.cast_sub i.2.le]
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'; field_simp; ring
        simp only [matVi_apply, h2, Real.sin_add_nat_mul_two_pi, Real.sin_neg]; ring
    ext i
    have hi1 := congr_fun him_sys i
    have hi2 := congr_fun him_sys ⟨(n - i.1) % n, Nat.mod_lt _ hn⟩
    simp only [Pi.add_apply, Pi.zero_apply] at hi1 hi2
    rw [heven, hodd] at hi2
    simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec_neg, Pi.neg_apply]
    linarith
  have hflip_ge : ∀ r : Fin n, a_min ≤ (matVr n n *ᵥ aRe + matVi n n *ᵥ (-aIm)) r := fun r ↦ by
    have ht_ge := (snp_liminf_ge_iff_matVr_add_matVi_ge hρ hn aRe aIm a_min).mpr hge_amin
    have hperm : (matVr n n *ᵥ aRe + matVi n n *ᵥ (-aIm)) r =
        (matVr n n *ᵥ aRe - matVi n n *ᵥ aIm) r := by
      simp only [Pi.add_apply, Pi.sub_apply, Matrix.mulVec_neg, Pi.neg_apply]; ring
    rw [hperm]
    have ht := ht_ge r.1
    rw [snpDominantMode_mulVec hn, mul_div_cancel_left₀ _ (pow_ne_zero r.1 hρ.ne')] at ht
    have hidx : (⟨r.1 % n, Nat.mod_lt r.1 hn⟩ : Fin n) = r := Fin.ext (Nat.mod_eq_of_lt r.2)
    rwa [hidx] at ht
  refine isSNPQPFeasible_iff.mpr ⟨fun s ↦ ?_, hflip_sys, hflip_ge⟩
  rw [Pi.add_apply, ← reconstructH_eval_pos hKH D hu m x s, matD_mulVec_Vr_sub_Vi]
  have hdom_ge : a_min * ρ ^ s.1 ≤ snpDominantMode ρ n aRe (-aIm) s.1 :=
    (le_div_iff₀ (pow_pos hρ s.1)).mp
      ((snp_liminf_ge_iff_matVr_add_matVi_ge hρ hn aRe (-aIm) a_min).mpr hflip_ge s.1)
  linarith [neg_abs_le (reconstructH H D t_min m x s.1), hh_bd s]

private lemma snp_erratum_witness_obj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℕ ℝ]
    (D : IdentificationData 2) (hD_u : D.u = fun k : ℤ ↦ if k = 0 then 1 else 0)
    (hD_t : D.t = ![0, 1]) (hD_y : D.y = ![1, 20]) :
    ∃ aRe₀ aIm₀ : Fin 3 → ℝ,
      (∀ m : ℕ, (aRe₀, aIm₀, (0 : H)) ∈ snpTruncPositivitySet (1 / 2) 3 1 m) ∧
      snpRegObjective D (1 / 2) 3 10000 1 aRe₀ aIm₀ (0 : H) = 277 / 2 := by
  let c : Fin 3 → ℝ := ![5, 26, 31 / 2]
  obtain ⟨⟨aRe₀, aIm₀⟩, ⟨hre, him⟩, _⟩ := snp_dft_existsUnique (by decide : 0 < 3) c
  dsimp only at hre him
  have hu0 : ∀ k : ℤ, k < 0 → D.u k = 0 := fun k hk ↦ by
    rw [hD_u]; exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (ne_of_lt hk)
  have hVr_ge : ∀ r : Fin 3, 1 ≤ (matVr 3 3 *ᵥ aRe₀ + matVi 3 3 *ᵥ aIm₀) r :=
    (snp_liminf_ge_iff_matVr_add_matVi_ge (by norm_num : (0 : ℝ) < 1 / 2)
      (by decide : 0 < 3) aRe₀ aIm₀ 1).mp fun t ↦ by
      rw [snpDominantMode_mulVec (by decide : 0 < 3),
        mul_div_cancel_left₀ _ (pow_ne_zero t (by norm_num))]
      change 1 ≤ (matVr 3 3 *ᵥ aRe₀ - matVi 3 3 *ᵥ aIm₀) ⟨t % 3, Nat.mod_lt t (by decide)⟩
      rw [hre]
      have hc1 : ∀ r : Fin 3, 1 ≤ c r := fun r ↦ by fin_cases r <;> norm_num [c]
      exact hc1 _
  have hfeas : ∀ m : ℕ, (aRe₀, aIm₀, (0 : H)) ∈ snpTruncPositivitySet (1 / 2) 3 1 m := fun m ↦ by
    rw [mem_snpTruncPositivitySet_iff]
    refine ⟨fun t _ ↦ ?_, him, hVr_ge⟩
    have h0 : (0 : H) t = 0 := by rw [← RKHS.inner_seqKerFun (0 : H) t, inner_zero_left]
    rw [h0, zero_add]
    have ht_ge := (snp_liminf_ge_iff_matVr_add_matVi_ge (by norm_num : (0 : ℝ) < 1 / 2)
      (by decide : 0 < 3) aRe₀ aIm₀ 1).mpr hVr_ge t
    have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ t := pow_pos (by norm_num) t
    have h1 := (le_div_iff₀ hpow).mp ht_ge
    linarith [hpow]
  have haIm0 : aIm₀ 0 = 0 := snpImagConstraint_zero_first (by decide : 0 < 3) him
  have haRe0 : aRe₀ 0 = 31 / 2 := by
    have hsum : ∑ i : Fin 3, (matVr 3 3 *ᵥ aRe₀ - matVi 3 3 *ᵥ aIm₀) i = ∑ i : Fin 3, c i := by
      rw [hre]
    have hc_sum : ∑ i : Fin 3, c i = 93 / 2 := by
      rw [Fin.sum_univ_three]; norm_num [c]
    have hlhs : ∑ i : Fin 3, (matVr 3 3 *ᵥ aRe₀ - matVi 3 3 *ᵥ aIm₀) i = 3 * aRe₀ 0 := by
      rw [Fin.sum_univ_three]
      simp only [Pi.sub_apply, Matrix.mulVec_apply, dotProduct, Matrix.row_apply,
        Fin.sum_univ_three, matVr_apply, matVi_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
        Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mul_zero, zero_mul, zero_div, mul_one,
        Real.cos_zero, Real.sin_zero]
      rw [show (2 : ℝ) * Real.pi * 2 / 3 = 4 * Real.pi / 3 by ring,
        show (2 : ℝ) * Real.pi * 2 * 2 / 3 = 8 * Real.pi / 3 by ring,
        cos_two_pi_div_three_val, cos_four_pi_div_three_val, cos_eight_pi_div_three_val,
        sin_two_pi_div_three_val, sin_four_pi_div_three_val, sin_eight_pi_div_three_val]
      ring
    linarith
  have hparseval : 3 * (aRe₀ ⬝ᵥ aRe₀ + aIm₀ ⬝ᵥ aIm₀) = c ⬝ᵥ c := by
    obtain ⟨horth1, horth2⟩ := dft_matrix_orthogonality (by decide : 0 < 3)
    let Vr := matVr 3 3
    let Vi := matVi 3 3
    have h12 : Vrᵀ * Vi = Viᵀ * Vr := sub_eq_zero.mp horth2
    have hid :
        (Vr *ᵥ aRe₀ - Vi *ᵥ aIm₀) ⬝ᵥ (Vr *ᵥ aRe₀ - Vi *ᵥ aIm₀) +
          (Vr *ᵥ aIm₀ + Vi *ᵥ aRe₀) ⬝ᵥ (Vr *ᵥ aIm₀ + Vi *ᵥ aRe₀) =
          3 * (aRe₀ ⬝ᵥ aRe₀ + aIm₀ ⬝ᵥ aIm₀) := by
      have hre_sq : (Vr *ᵥ aRe₀) ⬝ᵥ (Vr *ᵥ aRe₀) + (Vi *ᵥ aRe₀) ⬝ᵥ (Vi *ᵥ aRe₀) =
          3 * (aRe₀ ⬝ᵥ aRe₀) := by
        rw [mulVec_dotProduct_mulVec, mulVec_dotProduct_mulVec, ← dotProduct_add,
          ← Matrix.add_mulVec, horth1, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
          smul_eq_mul]
        norm_num
      have him_sq : (Vi *ᵥ aIm₀) ⬝ᵥ (Vi *ᵥ aIm₀) + (Vr *ᵥ aIm₀) ⬝ᵥ (Vr *ᵥ aIm₀) =
          3 * (aIm₀ ⬝ᵥ aIm₀) := by
        rw [mulVec_dotProduct_mulVec, mulVec_dotProduct_mulVec, ← dotProduct_add, add_comm,
          ← Matrix.add_mulVec, horth1, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
          smul_eq_mul]
        norm_num
      have hcross1 : (Vr *ᵥ aRe₀) ⬝ᵥ (Vi *ᵥ aIm₀) = (Vi *ᵥ aRe₀) ⬝ᵥ (Vr *ᵥ aIm₀) := by
        rw [mulVec_dotProduct_mulVec, mulVec_dotProduct_mulVec, h12]
      have hcross2 : (Vi *ᵥ aIm₀) ⬝ᵥ (Vr *ᵥ aRe₀) = (Vr *ᵥ aIm₀) ⬝ᵥ (Vi *ᵥ aRe₀) := by
        rw [dotProduct_comm, dotProduct_comm (Vr *ᵥ aIm₀), hcross1]
      rw [dotProduct_sub, sub_dotProduct, sub_dotProduct, dotProduct_add, add_dotProduct,
        add_dotProduct]
      linarith
    rw [hre, him, dotProduct_zero, add_zero] at hid
    exact hid.symm
  have hE_sum :
      (∑ j : Fin 3, ((matE 3 *ᵥ aRe₀) j) ^ 2) + (∑ j : Fin 3, ((matE 3 *ᵥ aIm₀) j) ^ 2) =
        147 / 2 := by
    have hc_dot : c ⬝ᵥ c = 25 + 676 + 961 / 4 := by
      rw [dotProduct, Fin.sum_univ_three]; norm_num [c]
    have hEre : ∑ j : Fin 3, ((matE 3 *ᵥ aRe₀) j) ^ 2 = aRe₀ ⬝ᵥ aRe₀ - aRe₀ 0 ^ 2 := by
      rw [Fin.sum_univ_three, dotProduct, Fin.sum_univ_three]
      simp [matE_def, Matrix.mulVec_diagonal]; ring
    have hEim : ∑ j : Fin 3, ((matE 3 *ᵥ aIm₀) j) ^ 2 = aIm₀ ⬝ᵥ aIm₀ - aIm₀ 0 ^ 2 := by
      rw [Fin.sum_univ_three, dotProduct, Fin.sum_univ_three]
      simp [matE_def, Matrix.mulVec_diagonal]; ring
    rw [hEre, hEim, haRe0, haIm0]
    linarith
  have hloss : snpEmpiricalLoss D (1 / 2) 3 aRe₀ aIm₀ (0 : H) = 65 := by
    have ht0 : D.t 0 = 0 := by rw [hD_t]; rfl
    have ht1 : D.t 1 = 1 := by rw [hD_t]; rfl
    have hread0 :
        PositiveSystem.causalReadoutSeq D.u (D.t 0) (snpDominantMode (1 / 2) 3 aRe₀ aIm₀) =
          5 := by
      rw [PositiveSystem.causalReadoutSeq_eq_sum_of_vanishes_before hu0 (D.t 0), ht0]
      rw [show (0 + 1 - 0 : ℤ).toNat = 1 from rfl, Finset.sum_range_one]
      have hu00 : D.u ((0 : ℤ) - ((0 : ℕ) : ℤ)) = 1 := by rw [hD_u]; norm_num
      rw [hu00, mul_one, snpDominantMode_mulVec (by decide : 0 < 3), pow_zero, one_mul]
      change (matVr 3 3 *ᵥ aRe₀ - matVi 3 3 *ᵥ aIm₀) 0 = 5
      rw [hre]; norm_num [c]
    have hread1 :
        PositiveSystem.causalReadoutSeq D.u (D.t 1) (snpDominantMode (1 / 2) 3 aRe₀ aIm₀) =
          13 := by
      rw [PositiveSystem.causalReadoutSeq_eq_sum_of_vanishes_before hu0 (D.t 1), ht1]
      rw [show (1 + 1 - 0 : ℤ).toNat = 2 from rfl, Finset.sum_range_succ, Finset.sum_range_one]
      have hu10 : D.u ((1 : ℤ) - ((0 : ℕ) : ℤ)) = 0 := by rw [hD_u]; norm_num
      have hu11 : D.u ((1 : ℤ) - ((1 : ℕ) : ℤ)) = 1 := by rw [hD_u]; norm_num
      rw [hu10, hu11, mul_zero, zero_add, mul_one,
        snpDominantMode_mulVec (by decide : 0 < 3), pow_one]
      change (1 / 2 : ℝ) * (matVr 3 3 *ᵥ aRe₀ - matVi 3 3 *ᵥ aIm₀) 1 = 13
      rw [hre]; norm_num [c]
    have hH0 : ∀ i : Fin 2, PositiveSystem.causalReadoutSeq D.u (D.t i) ((0 : H) : ℕ → ℝ) = 0 := by
      intro i
      rw [PositiveSystem.causalReadoutSeq_eq_sum_of_vanishes_before hu0 (D.t i)]
      exact Finset.sum_eq_zero fun s _ ↦ by
        have hs0 : ((0 : H) : ℕ → ℝ) s = 0 := by
          rw [← RKHS.inner_seqKerFun (0 : H) s, inner_zero_left]
        rw [hs0, zero_mul]
    rw [snpEmpiricalLoss_apply, Fin.sum_univ_two, hread0, hread1, hH0 0, hH0 1]
    have hy0 : D.y 0 = 1 := by rw [hD_y]; rfl
    have hy1 : D.y 1 = 20 := by rw [hD_y]; rfl
    rw [hy0, hy1]; norm_num
  refine ⟨aRe₀, aIm₀, hfeas, ?_⟩
  rw [snpRegObjective_apply, hloss, norm_zero]
  linarith

/-- Counterexample refuting the minus-sign data-fit residual in
`\label{eqn:min_rho_x_finite_dim_SNP}` (`sec_007_Extentions.tex`, line 289): for $n = 3$,
$\rho = 1/2$, $a_{\min} = 1$, $\lambda = 10000$, $\varepsilon = 1$,
$K = \mathbb{k}_{\mathrm{TC}}(1/16)$, and dataset $t = [0, 1]$, $y = [1, 20]$ under unit impulse
$u = \delta_0$, at *every* horizon $m \in \mathbb{N}$:
1. the verbatim QP objective `snpQPObjectiveVerbatim` attains its global minimum (uniquely up to
   `reconstructH`) at $(a^{\mathrm{r},*}, -a^{\mathrm{i},*}, x^*)$, where
   $(a^{\mathrm{r},*}, a^{\mathrm{i},*}, x^*)$ minimizes `snpQPObjective`;
2. $a^{\mathrm{i},*} \ne 0$, so $(a^{\mathrm{r},*}, -a^{\mathrm{i},*}, x^*)$ has strictly larger
   `snpQPObjective` than $(a^{\mathrm{r},*}, a^{\mathrm{i},*}, x^*)$ and fails optimality for
   `snpQPObjective`, `J_trunc_SNP`, and `J_F_SNP`. -/
theorem erratum_snpQPObjectiveVerbatim_counterexample :
    let K : ℕ → ℕ → ℝ := RKHS.tcKernel (1 / 16)
    let hM : RKHS.IsMercerKernel K := RKHS.isMercerKernel_tcKernel (by norm_num) (by norm_num)
    let H := RKHS.SeqRKHS K hM.posSemidef
    let D : IdentificationData 2 :=
      { u := fun k : ℤ ↦ if k = 0 then 1 else 0, t := ![0, 1], y := ![1, 20] }
    RKHS.IsFiniteHankelRankKernel K ∧
      RKHS.IsStableKernel K ∧
      RKHS.IsSeqRKHS K H ∧
      KernelDominated K (1 / 2) ∧
      DomPoleExciting D (1 / 2) ∧
      VanishesBefore D.u 0 ∧
      ∀ m : ℕ, ∃ (aRe_s aIm_s : Fin 3 → ℝ) (x_s : Fin (2 + (m + 1)) → ℝ),
        aIm_s ≠ 0 ∧
        IsSNPQPFeasible K D.u D.t (1 / 2) 3 1 m aRe_s aIm_s x_s ∧
        IsSNPQPFeasible K D.u D.t (1 / 2) 3 1 m aRe_s (-aIm_s) x_s ∧
        IsMinOn (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin (2 + (m + 1)) → ℝ) ↦
            snpQPObjective K D (1 / 2) 3 10000 1 m p.1 p.2.1 p.2.2)
          {p | IsSNPQPFeasible K D.u D.t (1 / 2) 3 1 m p.1 p.2.1 p.2.2}
          (aRe_s, aIm_s, x_s) ∧
        IsMinOn (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin (2 + (m + 1)) → ℝ) ↦
            snpQPObjectiveVerbatim K D (1 / 2) 3 10000 1 m p.1 p.2.1 p.2.2)
          {p | IsSNPQPFeasible K D.u D.t (1 / 2) 3 1 m p.1 p.2.1 p.2.2}
          (aRe_s, -aIm_s, x_s) ∧
        (∀ (aRe' aIm' : Fin 3 → ℝ) (x' : Fin (2 + (m + 1)) → ℝ),
          IsSNPQPFeasible K D.u D.t (1 / 2) 3 1 m aRe' aIm' x' →
          IsMinOn (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin (2 + (m + 1)) → ℝ) ↦
              snpQPObjectiveVerbatim K D (1 / 2) 3 10000 1 m p.1 p.2.1 p.2.2)
            {p | IsSNPQPFeasible K D.u D.t (1 / 2) 3 1 m p.1 p.2.1 p.2.2}
            (aRe', aIm', x') →
          aRe' = aRe_s ∧ aIm' = -aIm_s ∧
            reconstructH H D 0 m x' = reconstructH H D 0 m x_s) ∧
        snpQPObjective K D (1 / 2) 3 10000 1 m aRe_s aIm_s x_s <
          snpQPObjective K D (1 / 2) 3 10000 1 m aRe_s (-aIm_s) x_s ∧
        ¬ IsMinOn (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin (2 + (m + 1)) → ℝ) ↦
            snpQPObjective K D (1 / 2) 3 10000 1 m p.1 p.2.1 p.2.2)
          {p | IsSNPQPFeasible K D.u D.t (1 / 2) 3 1 m p.1 p.2.1 p.2.2}
          (aRe_s, -aIm_s, x_s) ∧
        ¬ IsMinOn (J_trunc_SNP D (1 / 2) 3 1 10000 1 m) Set.univ
          (aRe_s, -aIm_s, reconstructH H D 0 m x_s) ∧
        ¬ IsMinOn (J_F_SNP D (1 / 2) 3 1 10000 1) Set.univ
          (aRe_s, -aIm_s, reconstructH H D 0 m x_s) := by
  intro K hM H D
  have hKH : RKHS.IsSeqRKHS K H := RKHS.isSeqRKHS_seqRKHS hM.posSemidef
  have hK_fhr : RKHS.IsFiniteHankelRankKernel K :=
    RKHS.isFiniteHankelRankKernel_tcKernel (by norm_num) (by norm_num)
  have hK_stab : RKHS.IsStableKernel K :=
    RKHS.isStableKernel_tcKernel (by norm_num) (by norm_num)
  have hdom : KernelDominated K (1 / 2) := by
    rw [kernelDominated_iff]
    refine ⟨1, zero_le_one, 1 / 4, by norm_num, by norm_num, fun t ↦ ?_⟩
    change |RKHS.tcKernel (1 / 16) t t| ≤ 1 * (1 / 4 : ℝ) ^ (2 * t)
    rw [RKHS.tcKernel_self, one_mul, pow_mul, abs_of_nonneg (pow_nonneg (by norm_num) t)]
    norm_num
  have hu0 : ∀ k : ℤ, k < 0 → D.u k = 0 :=
    fun _ hk ↦ ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (ne_of_lt hk)
  have hu : VanishesBefore D.u 0 := vanishesBefore_iff.mpr ⟨le_rfl, hu0⟩
  have hexc : DomPoleExciting D (1 / 2) := by
    rw [domPoleExciting_iff]; refine ⟨0, ?_⟩
    have ht0 : D.t 0 = 0 := rfl
    rw [PositiveSystem.causalReadoutSeq_eq_sum_of_vanishes_before hu0 (D.t 0), ht0]
    norm_num [D, geomMode_apply]
  obtain ⟨aRe₀, aIm₀, hv₀_trunc, hv₀_val⟩ :=
    snp_erratum_witness_obj (H := H) D rfl rfl rfl
  obtain ⟨htrunc, _⟩ := prp_rep_posi_id_SNP (H := H) (by decide : 0 < 3)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 10000)
    (by norm_num : (0 : ℝ) < 1) hK_fhr hKH hdom hexc hu
  have hnorm_lt_of_le : ∀ (aRe aIm : Fin 3 → ℝ) (h : H),
      snpRegObjective D (1 / 2) 3 10000 1 aRe aIm h ≤ 277 / 2 →
      ‖h‖ < 1 / 8 ∧ ∀ t : ℕ, |h t| < (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ t ∧ |h t| ≤ 1 * (1 / 2 : ℝ) ^ t :=
    fun aRe aIm h hle ↦ by
      have hloss_nn : 0 ≤ snpEmpiricalLoss D (1 / 2) 3 aRe aIm h := by
        rw [snpEmpiricalLoss_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have here_nn : 0 ≤ ∑ j : Fin 3, ((matE 3 *ᵥ aRe) j) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have heim_nn : 0 ≤ ∑ j : Fin 3, ((matE 3 *ᵥ aIm) j) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      rw [snpRegObjective_apply] at hle
      have hsq_lt : ‖h‖ ^ 2 < 1 / 64 := by nlinarith
      have hnorm_lt : ‖h‖ < 1 / 8 := by nlinarith [norm_nonneg h]
      refine ⟨hnorm_lt, fun t ↦ ?_⟩
      have hkt : Real.sqrt (K t t) = (1 / 4 : ℝ) ^ t := by
        change Real.sqrt (RKHS.tcKernel (1 / 16) t t) = (1 / 4 : ℝ) ^ t
        rw [RKHS.tcKernel_self, show (1 / 16 : ℝ) ^ t = ((1 / 4 : ℝ) ^ t) ^ 2 by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num]
        exact Real.sqrt_sq (pow_nonneg (by norm_num) t)
      have h1 := (RKHS.abs_apply_le_norm_mul_sqrt hKH h t).trans_eq (congrArg (‖h‖ * ·) hkt)
      have hlt : |h t| < (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ t :=
        h1.trans_lt (mul_lt_mul_of_pos_right hnorm_lt (pow_pos (by norm_num) t))
      have hpow42 : (1 / 4 : ℝ) ^ t ≤ (1 / 2 : ℝ) ^ t :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) t
      have h12 : (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ t ≤ 1 * (1 / 2 : ℝ) ^ t :=
        (mul_le_mul_of_nonneg_left hpow42 (by norm_num)).trans
          (mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg (by norm_num) t))
      exact ⟨hlt, hlt.le.trans h12⟩
  refine ⟨hK_fhr, hK_stab, hKH, hdom, hexc, hu, fun m ↦ ?_⟩
  obtain ⟨aRe_s, aIm_s, h_s, x_s, hm_feas, hmin_trunc, huniq_trunc, hx_eq, hqp_feas, hqp_min,
    hqp_uniq⟩ := htrunc m
  have hobj_le : snpRegObjective D (1 / 2) 3 10000 1 aRe_s aIm_s h_s ≤ 277 / 2 := by
    have h := isMinOn_iff.mp hmin_trunc (aRe₀, aIm₀, (0 : H)) (Set.mem_univ _)
    rw [J_trunc_SNP_def, J_trunc_SNP_def, indicatorWithTop_of_mem hm_feas,
      indicatorWithTop_of_mem (hv₀_trunc m), add_zero, add_zero, WithTop.coe_le_coe,
      hv₀_val] at h
    exact h
  obtain ⟨_, hhs_bd⟩ := hnorm_lt_of_le aRe_s aIm_s h_s hobj_le
  have haIm_ne0 : aIm_s ≠ 0 := by
    intro h0
    have hobj0 : snpRegObjective D (1 / 2) 3 10000 1 aRe_s 0 h_s ≤ 277 / 2 := by
      rwa [← h0]
    have hu00 : D.u ((0 : ℤ) - ((0 : ℕ) : ℤ)) = 1 := by dsimp [D]
    have hu10 : D.u ((1 : ℤ) - ((0 : ℕ) : ℤ)) = 0 := by dsimp [D]
    have hu11 : D.u ((1 : ℤ) - ((1 : ℕ) : ℤ)) = 1 := by dsimp [D]
    have hread_h0 : PositiveSystem.causalReadoutSeq D.u (D.t 0) h_s = h_s 0 := by
      have ht0 : D.t 0 = 0 := rfl
      rw [PositiveSystem.causalReadoutSeq_eq_sum_of_vanishes_before hu0 (D.t 0), ht0,
        show (0 + 1 - 0 : ℤ).toNat = 1 from rfl, Finset.sum_range_one, hu00, mul_one]
    have hread_h1 : PositiveSystem.causalReadoutSeq D.u (D.t 1) h_s = h_s 1 := by
      have ht1 : D.t 1 = 1 := rfl
      rw [PositiveSystem.causalReadoutSeq_eq_sum_of_vanishes_before hu0 (D.t 1), ht1,
        show (1 + 1 - 0 : ℤ).toNat = 2 from rfl, Finset.sum_range_succ, Finset.sum_range_one,
        hu10, hu11, mul_zero, zero_add, mul_one]
    have hread_f0 :
        PositiveSystem.causalReadoutSeq D.u (D.t 0) (snpDominantMode (1 / 2) 3 aRe_s 0) =
          aRe_s 0 + aRe_s 1 + aRe_s 2 := by
      have ht0 : D.t 0 = 0 := rfl
      rw [PositiveSystem.causalReadoutSeq_eq_sum_of_vanishes_before hu0 (D.t 0), ht0,
        show (0 + 1 - 0 : ℤ).toNat = 1 from rfl, Finset.sum_range_one, hu00, mul_one]
      simp only [snpDominantMode_apply, Pi.zero_apply, zero_mul, sub_zero, snpModeRe_apply,
        pow_zero, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, mul_one, Fin.sum_univ_three]
    have hread_f1 :
        PositiveSystem.causalReadoutSeq D.u (D.t 1) (snpDominantMode (1 / 2) 3 aRe_s 0) =
          (1 / 2 : ℝ) * aRe_s 0 - (1 / 4 : ℝ) * aRe_s 1 - (1 / 4 : ℝ) * aRe_s 2 := by
      have ht1 : D.t 1 = 1 := rfl
      rw [PositiveSystem.causalReadoutSeq_eq_sum_of_vanishes_before hu0 (D.t 1), ht1,
        show (1 + 1 - 0 : ℤ).toNat = 2 from rfl, Finset.sum_range_succ, Finset.sum_range_one,
        hu10, hu11, mul_zero, zero_add, mul_one]
      simp only [snpDominantMode_apply, Pi.zero_apply, zero_mul, sub_zero, snpModeRe_apply,
        pow_one, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
        Nat.cast_one, Nat.cast_ofNat, mul_zero, zero_div, Real.cos_zero, mul_one]
      rw [show (2 : ℝ) * Real.pi * 2 / 3 = 4 * Real.pi / 3 by ring, cos_two_pi_div_three_val,
        cos_four_pi_div_three_val]
      ring
    let A : ℝ := 1 - (aRe_s 0 + aRe_s 1 + aRe_s 2) - h_s 0
    let B : ℝ := 20 - ((1 / 2 : ℝ) * aRe_s 0 - (1 / 4 : ℝ) * aRe_s 1 - (1 / 4 : ℝ) * aRe_s 2) -
      h_s 1
    have hsum4_le : A ^ 2 + B ^ 2 + aRe_s 1 ^ 2 + aRe_s 2 ^ 2 ≤ 277 / 2 := by
      rw [snpRegObjective_apply, snpEmpiricalLoss_apply, Fin.sum_univ_two, hread_h0, hread_h1,
        hread_f0, hread_f1] at hobj0
      have hy0 : D.y 0 = 1 := rfl
      have hy1 : D.y 1 = 20 := rfl
      have hE : ∑ j : Fin 3, ((matE 3 *ᵥ aRe_s) j) ^ 2 = aRe_s 1 ^ 2 + aRe_s 2 ^ 2 := by
        rw [Fin.sum_univ_three]; simp [matE_def, Matrix.mulVec_diagonal]
      have hnorm_nn : 0 ≤ 10000 * ‖h_s‖ ^ 2 := by positivity
      have heim0 : ∑ j : Fin 3, ((matE 3 *ᵥ (0 : Fin 3 → ℝ)) j) ^ 2 = 0 := by
        simp [Matrix.mulVec_zero]
      rw [hy0, hy1, hE, heim0] at hobj0
      have hA : (1 - (aRe_s 0 + aRe_s 1 + aRe_s 2) - h_s 0) ^ 2 = A ^ 2 := rfl
      have hB : (20 - (1 / 2 * aRe_s 0 - 1 / 4 * aRe_s 1 - 1 / 4 * aRe_s 2) - h_s 1) ^ 2 =
          B ^ 2 := rfl
      rw [hA, hB] at hobj0
      linarith
    have hh0_lt : |h_s 0| < 1 / 8 := by simpa using (hhs_bd 0).1
    have hh1_lt : |h_s 1| < 1 / 32 := by
      have h := (hhs_bd 1).1
      norm_num at h; exact h
    have hS_lt : (1 / 2 : ℝ) * A - B + (3 / 4 : ℝ) * aRe_s 1 + (3 / 4 : ℝ) * aRe_s 2 <
        -(621 / 32 : ℝ) := by
      dsimp only [A, B]
      linarith [neg_abs_le (h_s 0), hh0_lt, le_abs_self (h_s 1), hh1_lt]
    have hS_sq : (621 / 32 : ℝ) ^ 2 <
        ((1 / 2 : ℝ) * A - B + (3 / 4 : ℝ) * aRe_s 1 + (3 / 4 : ℝ) * aRe_s 2) ^ 2 := by
      nlinarith
    have hcs := four_sq_cauchy_schwarz A B (aRe_s 1) (aRe_s 2)
    nlinarith
  have hflip_feas : IsSNPQPFeasible K D.u D.t (1 / 2) 3 1 m aRe_s (-aIm_s) x_s :=
    snp_flip_imag_feasible hKH (by decide : 0 < 3) D hu (by norm_num) hqp_feas
      fun s ↦ by rw [← hx_eq]; exact (hhs_bd s.1).2
  have hverb_min :
      IsMinOn (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin (2 + (m + 1)) → ℝ) ↦
          snpQPObjectiveVerbatim K D (1 / 2) 3 10000 1 m p.1 p.2.1 p.2.2)
        {p | IsSNPQPFeasible K D.u D.t (1 / 2) 3 1 m p.1 p.2.1 p.2.2}
        (aRe_s, -aIm_s, x_s) := by
    rw [isMinOn_iff]; rintro ⟨aRe', aIm', x'⟩ hp_feas
    rw [snpQPObjectiveVerbatim_eq, snpQPObjectiveVerbatim_eq, neg_neg]
    rcases le_or_gt (snpQPObjective K D (1 / 2) 3 10000 1 m aRe' (-aIm') x') (277 / 2) with
        hle | hgt
    · have hreg_le :
          snpRegObjective D (1 / 2) 3 10000 1 aRe' (-aIm') (reconstructH H D 0 m x') ≤ 277 / 2 :=
        by rwa [← snpQPObjective_eq_regObjective hKH D hu]
      have hp'_feas : IsSNPQPFeasible K D.u D.t (1 / 2) 3 1 m aRe' (-aIm') x' :=
        snp_flip_imag_feasible hKH (by decide : 0 < 3) D hu (by norm_num) hp_feas
          fun s ↦ ((hnorm_lt_of_le aRe' (-aIm') _ hreg_le).2 s.1).2
      exact isMinOn_iff.mp hqp_min (aRe', -aIm', x') hp'_feas
    · have hs_le : snpQPObjective K D (1 / 2) 3 10000 1 m aRe_s aIm_s x_s ≤ 277 / 2 := by
        rwa [snpQPObjective_eq_regObjective hKH D hu, ← hx_eq]
      exact hs_le.trans hgt.le
  have hverb_uniq :
      ∀ (aRe' aIm' : Fin 3 → ℝ) (x' : Fin (2 + (m + 1)) → ℝ),
        IsSNPQPFeasible K D.u D.t (1 / 2) 3 1 m aRe' aIm' x' →
        IsMinOn (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin (2 + (m + 1)) → ℝ) ↦
            snpQPObjectiveVerbatim K D (1 / 2) 3 10000 1 m p.1 p.2.1 p.2.2)
          {p | IsSNPQPFeasible K D.u D.t (1 / 2) 3 1 m p.1 p.2.1 p.2.2}
          (aRe', aIm', x') →
        aRe' = aRe_s ∧ aIm' = -aIm_s ∧ reconstructH H D 0 m x' = reconstructH H D 0 m x_s := by
    intro aRe' aIm' x' hp_feas hp_min
    have hle_verb := isMinOn_iff.mp hp_min (aRe_s, -aIm_s, x_s) hflip_feas
    rw [snpQPObjectiveVerbatim_eq, snpQPObjectiveVerbatim_eq, neg_neg] at hle_verb
    have hreg_le :
        snpRegObjective D (1 / 2) 3 10000 1 aRe' (-aIm') (reconstructH H D 0 m x') ≤ 277 / 2 := by
      rw [← snpQPObjective_eq_regObjective hKH D hu]
      refine hle_verb.trans ?_
      rwa [snpQPObjective_eq_regObjective hKH D hu, ← hx_eq]
    have hp'_feas : IsSNPQPFeasible K D.u D.t (1 / 2) 3 1 m aRe' (-aIm') x' :=
      snp_flip_imag_feasible hKH (by decide : 0 < 3) D hu (by norm_num) hp_feas
        fun s ↦ ((hnorm_lt_of_le aRe' (-aIm') _ hreg_le).2 s.1).2
    have hp'_min :
        IsMinOn (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin (2 + (m + 1)) → ℝ) ↦
            snpQPObjective K D (1 / 2) 3 10000 1 m p.1 p.2.1 p.2.2)
          {p | IsSNPQPFeasible K D.u D.t (1 / 2) 3 1 m p.1 p.2.1 p.2.2}
          (aRe', -aIm', x') := by
      rw [isMinOn_iff]; rintro ⟨u, v, z⟩ hz_feas
      exact hle_verb.trans (isMinOn_iff.mp hqp_min (u, v, z) hz_feas)
    obtain ⟨h1, h2, h3⟩ := hqp_uniq aRe' (-aIm') x' hp'_feas hp'_min
    refine ⟨h1, ?_, ?_⟩
    · rw [← neg_neg aIm', h2]
    · rw [h3, hx_eq]
  have hlt_obj : snpQPObjective K D (1 / 2) 3 10000 1 m aRe_s aIm_s x_s <
      snpQPObjective K D (1 / 2) 3 10000 1 m aRe_s (-aIm_s) x_s := by
    by_contra hnot
    have hle1 : snpQPObjective K D (1 / 2) 3 10000 1 m aRe_s aIm_s x_s ≤
        snpQPObjective K D (1 / 2) 3 10000 1 m aRe_s (-aIm_s) x_s :=
      isMinOn_iff.mp hqp_min (aRe_s, -aIm_s, x_s) hflip_feas
    have heq_obj : snpQPObjective K D (1 / 2) 3 10000 1 m aRe_s (-aIm_s) x_s =
        snpQPObjective K D (1 / 2) 3 10000 1 m aRe_s aIm_s x_s :=
      le_antisymm (not_lt.mp hnot) hle1
    have hflip_min :
        IsMinOn (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin (2 + (m + 1)) → ℝ) ↦
            snpQPObjective K D (1 / 2) 3 10000 1 m p.1 p.2.1 p.2.2)
          {p | IsSNPQPFeasible K D.u D.t (1 / 2) 3 1 m p.1 p.2.1 p.2.2}
          (aRe_s, -aIm_s, x_s) := by
      rw [isMinOn_iff]; intro p hp
      rw [heq_obj]
      exact isMinOn_iff.mp hqp_min p hp
    have heq_im := (hqp_uniq aRe_s (-aIm_s) x_s hflip_feas hflip_min).2.1
    apply haIm_ne0; ext k
    have hk := congr_fun heq_im k
    simp only [Pi.neg_apply] at hk
    rw [Pi.zero_apply]; linarith
  have hnot_qp :
      ¬ IsMinOn (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin (2 + (m + 1)) → ℝ) ↦
          snpQPObjective K D (1 / 2) 3 10000 1 m p.1 p.2.1 p.2.2)
        {p | IsSNPQPFeasible K D.u D.t (1 / 2) 3 1 m p.1 p.2.1 p.2.2}
        (aRe_s, -aIm_s, x_s) := fun hmin ↦
    not_lt_of_ge (isMinOn_iff.mp hmin (aRe_s, aIm_s, x_s) hqp_feas) hlt_obj
  have hlt_reg : snpRegObjective D (1 / 2) 3 10000 1 aRe_s aIm_s h_s <
      snpRegObjective D (1 / 2) 3 10000 1 aRe_s (-aIm_s) h_s := by
    rw [hx_eq, ← snpQPObjective_eq_regObjective hKH D hu, ← snpQPObjective_eq_regObjective hKH D hu]
    exact hlt_obj
  have hnot_trunc :
      ¬ IsMinOn (J_trunc_SNP D (1 / 2) 3 1 10000 1 m) Set.univ
        (aRe_s, -aIm_s, reconstructH H D 0 m x_s) := by
    intro hmin
    have hle := isMinOn_iff.mp hmin (aRe_s, aIm_s, h_s) (Set.mem_univ _)
    have hflip_trunc := (isSNPQPFeasible_iff_trunc hKH D hu (1 / 2) 1 m aRe_s (-aIm_s) x_s).mp
      hflip_feas
    rw [J_trunc_SNP_def, J_trunc_SNP_def, indicatorWithTop_of_mem hflip_trunc,
      indicatorWithTop_of_mem hm_feas, add_zero, add_zero, WithTop.coe_le_coe, ← hx_eq] at hle
    exact not_lt_of_ge hle hlt_reg
  have hnot_JF :
      ¬ IsMinOn (J_F_SNP D (1 / 2) 3 1 10000 1) Set.univ
        (aRe_s, -aIm_s, reconstructH H D 0 m x_s) := by
    intro hmin
    have hm_f := mem_snpTruncPositivitySet_iff.mp hm_feas
    have hall_s : (aRe_s, aIm_s, h_s) ∈ snpAllPositivitySet (1 / 2) 3 1 := by
      rw [mem_snpAllPositivitySet_iff]
      refine ⟨fun t ↦ ?_,
        (snp_imagConstraint_iff (by norm_num : (0 : ℝ) < 1 / 2) (by decide : 0 < 3)
          aRe_s aIm_s).mpr hm_f.2.1,
        hm_f.2.2⟩
      have hdom_ge : 1 * (1 / 2 : ℝ) ^ t ≤ snpDominantMode (1 / 2) 3 aRe_s aIm_s t :=
        (le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) t)).mp
          ((snp_liminf_ge_iff_matVr_add_matVi_ge (by norm_num : (0 : ℝ) < 1 / 2)
            (by decide : 0 < 3) aRe_s aIm_s 1).mpr hm_f.2.2 t)
      linarith [neg_abs_le (h_s t), (hhs_bd t).2]
    have hfhr_s : h_s ∈ finiteRankSubspaceSet H := by
      rw [mem_finiteRankSubspaceSet_iff, hx_eq]
      exact hasFiniteHankelRank_reconstructH hK_fhr hKH D 0 m x_s
    have hle := isMinOn_iff.mp hmin (aRe_s, aIm_s, h_s) (Set.mem_univ _)
    rw [J_F_SNP_def, J_F_SNP_def, indicatorWithTop_of_mem hall_s,
      indicatorWithTop_of_mem hfhr_s, add_zero, add_zero, ← hx_eq] at hle
    have hge_lb : (snpRegObjective D (1 / 2) 3 10000 1 aRe_s (-aIm_s) h_s : WithTop ℝ) ≤
        (snpRegObjective D (1 / 2) 3 10000 1 aRe_s (-aIm_s) h_s : WithTop ℝ) +
          indicatorWithTop (snpAllPositivitySet (1 / 2) 3 1) (aRe_s, -aIm_s, h_s) +
          indicatorWithTop (finiteRankSubspaceSet H) h_s :=
      le_trans (le_add_of_nonneg_right (indicatorWithTop_nonneg _ _))
        (le_add_of_nonneg_right (indicatorWithTop_nonneg _ _))
    exact not_lt_of_ge (WithTop.coe_le_coe.mp (hge_lb.trans hle)) hlt_reg
  exact ⟨aRe_s, aIm_s, x_s, haIm_ne0, hqp_feas, hflip_feas, hqp_min, hverb_min, hverb_uniq,
    hlt_obj, hnot_qp, hnot_trunc, hnot_JF⟩

end Papers.arxiv_2111_00407
