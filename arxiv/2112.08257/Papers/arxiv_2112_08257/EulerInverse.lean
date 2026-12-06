module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavle Saksida, "Discrete nonlinear Fourier
   transforms and their inverses", arXiv:2112.08257, https://arxiv.org/abs/2112.08257, DOI:
   https://doi.org/10.1088/1361-6420/ac73ae. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Data.Nat.Hyperfactorial
public import Papers.arxiv_2112_08257.EulerTransform

/-!
# Inverse of the Euler Nonlinear Fourier Transform and Hyperfactorial Complexity

Nonlinear discrete Fourier system, last-component isolation, cyclic-shift recursion, statement
discrepancies with concrete counterexamples, sharp image characterization, and hyperfactorial
complexity identity for the inverse of $\mathcal{F}^E$ in Sections 5 and 7 of Pavle Saksida,
*Discrete nonlinear Fourier transforms and their inverses*, `arXiv:2112.08257`
(`main.tex`), proved under standard Lean axioms.

## Main declarations

- **Nonlinear DFT system & last-entry isolation**: `eulerAltMonomial`,
  `eulerOrderedOffDiagProd_even`, `eulerOrderedOffDiagProd_odd`, `eulerAlphaCoeff`,
  `eulerBetaCoeff`, `eulerTransform_zero_zero_eq_dft`, `eulerTransform_zero_one_eq_dft`,
  `dft_symm_eulerTransform_zero_one`, `dft_symm_eulerTransform_last`.
- **Recursive inverse & statement repairs**: `cyclicShiftRight`, `invEulerExtract`, `invEulerRHat`,
  `invEulerStepPaper`, `invEulerRecoverPaper`, `invEulerRecoverPaper_counterexample`,
  `invEulerStep`, `invEulerIter`, `invEulerRecover`, `invEulerExtract_eulerTransform`,
  `invEulerStep_eulerTransform`, `invEulerIter_eulerTransform`,
  `invEulerRecover_eulerTransform`, `eulerTransform_injective`.
- **Period-$N$ fixed point & range characterization**: `invEulerIter_self_eulerTransform`,
  `not_mem_range_eulerTransform_two_smul_one`, `mem_range_eulerTransform_iff`.
- **Hyperfactorial complexity**: `log_hyperfactorial_eq_log_prod_pow`,
  `sum_mul_log_eq_log_hyperfactorial`.

## Source correspondence

- Section 5, Theorem 2 (, , ,
  lines 827--1038) and Corollary 3 (lines 1040--1052).
- Section 7, modified Euler inversion complexity (lines 1324--1341).

## Formalization Notes

- **Section 5, Theorem 2 step (iii) (lines 874, 1005, 1028)**: The printed
  recursion applies $\mathrm{Ad}_{E_N(-2, z)}$ to $\widehat{R}_k(z)^{-1} \mathcal{A}_k(z)$.
  Because $U_n E_N(m, z) = E_N(-m, z) U_n$ flips the phase sign, shifting $-2n$ to $-2(n + 1)$
  requires $\mathrm{Ad}_{E_N(-1, z)}$ (`invEulerRecoverPaper_counterexample` vs
  `invEulerRecover_eulerTransform`). Also  (lines 833--834) writes
  $(-\overline{\alpha^E}, \overline{\beta^E})$ for $(-\overline{\beta^E}, \overline{\alpha^E})$,
  and lines 864--875 write $u_{N - k}$ for 0-indexed $u_{N - 1 - k}$.
- **Section 5, Corollary 3 (lines 1040--1052)**: Sufficiency of $\mathcal{A}_N = \mathcal{A}$
  fails for $\mathcal{A}(z) \equiv \mathrm{qsuMatrix}(2, 0) = 2 I$
  (`not_mem_range_eulerTransform_two_smul_one`), repaired in `mem_range_eulerTransform_iff`.
-/

public section

open Complex Finset Function
open scoped Matrix Real

namespace Papers.arxiv_2112_08257

private lemma finRange_succ_reverse (m : ℕ) :
    (List.finRange (m + 1)).reverse =
      Fin.last m :: ((List.finRange m).reverse.map Fin.castSucc) := by
  suffices List.finRange (m + 1) = (List.finRange m).map Fin.castSucc ++ [Fin.last m] by
    rw [this, List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_reverse]
  refine List.ext_getElem (by simp) fun i h₁ h₂ ↦ ?_
  simp only [List.getElem_finRange]
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ (by simpa using h₁)) with hi | rfl
  · rw [List.getElem_append_left (by simpa using hi)]; simp
  · rw [List.getElem_append_right (by simp)]; simp [Fin.last]

/-! ### 4. Off-Diagonal Monomials, Nonlinear DFT System, and Last-Component Isolation -/

section NonlinearDFT

/-- Alternating-conjugate monomial $u_{f(d-1)} \overline{u_{f(d-2)}} \cdots$ along `f`. -/
def eulerAltMonomial {N d : ℕ} (u : Fin N → ℂ) (f : Fin d → Fin N) : ℂ :=
  ∏ k : Fin d, if Even (d - 1 - (k : ℕ)) then u (f k) else star (u (f k))

/-- Definitional unfolding of `eulerAltMonomial`. -/
theorem eulerAltMonomial_def {N d : ℕ} (u : Fin N → ℂ) (f : Fin d → Fin N) :
    eulerAltMonomial u f =
      ∏ k : Fin d, if Even (d - 1 - (k : ℕ)) then u (f k) else star (u (f k)) := by rfl

@[simp, grind =] theorem eulerAltMonomial_zero {N : ℕ} (u : Fin N → ℂ) (f : Fin 0 → Fin N) :
    eulerAltMonomial u f = 1 := by simp [eulerAltMonomial_def]
@[simp, grind =] theorem eulerAltMonomial_one {N : ℕ} (u : Fin N → ℂ) (f : Fin 1 → Fin N) :
    eulerAltMonomial u f = u (f 0) := by simp [eulerAltMonomial_def]

/-- Reindexing `eulerAltMonomial` along `Fin.cast` preserves its value. -/
theorem eulerAltMonomial_comp_cast {N d₁ d₂ : ℕ} (h : d₁ = d₂) (u : Fin N → ℂ)
    (f : Fin d₂ → Fin N) : eulerAltMonomial u (f ∘ Fin.cast h) = eulerAltMonomial u f := by
  subst h; rfl

@[simp, grind =] theorem eulerAltMonomial_snoc {N d : ℕ} (u : Fin N → ℂ) (g : Fin d → Fin N)
    (a : Fin N) : eulerAltMonomial u (Fin.snoc g a) = u a * star (eulerAltMonomial u g) := by
  have he0 : Even 0 := ⟨0, rfl⟩
  rw [eulerAltMonomial_def, eulerAltMonomial_def, Fin.prod_univ_castSucc]
  simp only [Nat.add_sub_cancel, Fin.val_castSucc, Fin.snoc_castSucc, Fin.val_last, Nat.sub_self,
    he0, ↓reduceIte, Fin.snoc_last, star_prod]
  rw [mul_comm]; congr 1; refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hsub : d - (k : ℕ) = (d - 1 - (k : ℕ)) + 1 := by omega
  by_cases he : Even (d - 1 - (k : ℕ))
  · have hno : ¬ Even (d - (k : ℕ)) := by rw [hsub, Nat.even_add_one]; exact not_not_intro he
    simp [he, hno]
  · have hyes : Even (d - (k : ℕ)) := by rwa [hsub, Nat.even_add_one]
    simp [he, hyes]

/-- Closed-form diagonal block for an even-length ordered product of off-diagonal potential
matrices: $\prod_{r = 2k - 1}^0 U_{u(f(r))} = \mathrm{qsuMatrix}((-1)^k M(u, f), 0)$. -/
theorem eulerOrderedOffDiagProd_even {N k : ℕ} (u : Fin N → ℂ) (f : Fin (2 * k) → Fin N) :
    eulerOrderedOffDiagProd u f = qsuMatrix ((-1 : ℂ) ^ k * eulerAltMonomial u f) 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlen : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    let w : Fin (2 * k + 1 + 1) → Fin N := f ∘ Fin.cast hlen.symm
    have hwP : eulerOrderedOffDiagProd u f = eulerOrderedOffDiagProd u w :=
      (eulerOrderedOffDiagProd_comp_cast hlen.symm u f).symm
    have hwM : eulerAltMonomial u f = eulerAltMonomial u w :=
      (eulerAltMonomial_comp_cast hlen.symm u f).symm
    rw [hwP, hwM, ← Fin.snoc_init_self w, eulerOrderedOffDiagProd_snoc, eulerAltMonomial_snoc,
      ← Fin.snoc_init_self (Fin.init w), eulerOrderedOffDiagProd_snoc, eulerAltMonomial_snoc,
      ih (Fin.init (Fin.init w))]
    have hstar : star ((-1 : ℂ) ^ k) = (-1 : ℂ) ^ k := by simp
    have hmul₁ :
        offDiagMatrix (u (Fin.init w (Fin.last (2 * k)))) *
          qsuMatrix ((-1 : ℂ) ^ k * eulerAltMonomial u (Fin.init (Fin.init w))) 0 =
        offDiagMatrix ((-1 : ℂ) ^ k *
          (u (Fin.init w (Fin.last (2 * k))) *
            star (eulerAltMonomial u (Fin.init (Fin.init w))))) := by
      rw [offDiagMatrix_def, offDiagMatrix_def, qsuMatrix_mul]
      simp only [zero_mul, star_zero, zero_add, star_mul', hstar]
      congr 1 <;> ring
    rw [hmul₁, offDiagMatrix_mul_offDiagMatrix]
    congr 1
    simp only [star_mul', hstar, pow_succ]; ring

/-- Closed-form off-diagonal block for an odd-length ordered product of off-diagonal potential
matrices (`1 ≤ k`):
$\prod_{r = 2k - 2}^0 U_{u(f(r))} = \mathrm{offDiagMatrix}((-1)^{k - 1} M(u, f))$. -/
theorem eulerOrderedOffDiagProd_odd {N k : ℕ} (hk : 1 ≤ k) (u : Fin N → ℂ)
    (f : Fin (2 * k - 1) → Fin N) :
    eulerOrderedOffDiagProd u f = offDiagMatrix ((-1 : ℂ) ^ (k - 1) * eulerAltMonomial u f) := by
  have hlen : 2 * (k - 1) + 1 = 2 * k - 1 := by omega
  let w : Fin (2 * (k - 1) + 1) → Fin N := f ∘ Fin.cast hlen
  have hwP : eulerOrderedOffDiagProd u f = eulerOrderedOffDiagProd u w :=
    (eulerOrderedOffDiagProd_comp_cast hlen u f).symm
  have hwM : eulerAltMonomial u f = eulerAltMonomial u w :=
    (eulerAltMonomial_comp_cast hlen u f).symm
  rw [hwP, hwM, ← Fin.snoc_init_self w, eulerOrderedOffDiagProd_snoc, eulerAltMonomial_snoc,
    eulerOrderedOffDiagProd_even u (Fin.init w), offDiagMatrix_def, offDiagMatrix_def,
    qsuMatrix_mul]
  have hstar : star ((-1 : ℂ) ^ (k - 1)) = (-1 : ℂ) ^ (k - 1) := by simp
  simp only [zero_mul, star_zero, zero_add, star_mul', hstar]
  congr 1 <;> ring

/-- Nonlinear discrete Fourier coefficient $\widehat{\alpha}^E(l)$ (`l : ZMod N`) whose forward
`ZMod.dft` gives the $(0, 0)$ entry $\alpha^E(z)$ of `eulerTransform u z`. -/
noncomputable def eulerAlphaCoeff {N : ℕ} (u : Fin N → ℂ) (l : ZMod N) : ℂ :=
  (if l = 0 then (1 : ℂ) else 0) +
    ∑ k ∈ Finset.Icc 1 (N / 2), (-1 : ℂ) ^ k * ((N : ℂ)⁻¹) ^ (2 * k) *
      ∑ f ∈ simplexStratum N (2 * k) (l.val : ℤ), eulerAltMonomial u f

/-- Definitional unfolding of `eulerAlphaCoeff`. -/
theorem eulerAlphaCoeff_def {N : ℕ} (u : Fin N → ℂ) (l : ZMod N) :
    eulerAlphaCoeff u l =
      (if l = 0 then (1 : ℂ) else 0) +
        ∑ k ∈ Finset.Icc 1 (N / 2), (-1 : ℂ) ^ k * ((N : ℂ)⁻¹) ^ (2 * k) *
          ∑ f ∈ simplexStratum N (2 * k) (l.val : ℤ), eulerAltMonomial u f := by rfl

@[simp] theorem eulerAlphaCoeff_zero {N : ℕ} (u : Fin N → ℂ) :
    eulerAlphaCoeff u 0 = 1 := by
  rw [eulerAlphaCoeff_def]
  simp only [↓reduceIte, ZMod.val_zero, Nat.cast_zero]
  suffices ∑ k ∈ Finset.Icc 1 (N / 2), (-1 : ℂ) ^ k * ((N : ℂ)⁻¹) ^ (2 * k) *
      ∑ f ∈ simplexStratum N (2 * k) 0, eulerAltMonomial u f = 0 by rw [this, add_zero]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [simplexStratum_even_zero_eq_empty (Finset.mem_Icc.mp hk).1, Finset.sum_empty, mul_zero]

/-- Nonlinear discrete Fourier coefficient $\mathcal{S}(l)$ (`l : ZMod N`) whose forward
`ZMod.dft` gives the $(0, 1)$ entry $\beta^E(z)$ of `eulerTransform u z`. -/
noncomputable def eulerBetaCoeff {N : ℕ} (u : Fin N → ℂ) (l : ZMod N) : ℂ :=
  ∑ k ∈ Finset.Icc 1 ((N + 1) / 2), (-1 : ℂ) ^ (k - 1) * ((N : ℂ)⁻¹) ^ (2 * k - 1) *
    ∑ f ∈ simplexStratum N (2 * k - 1) (l.val : ℤ), eulerAltMonomial u f

/-- Definitional unfolding of `eulerBetaCoeff`. -/
theorem eulerBetaCoeff_def {N : ℕ} (u : Fin N → ℂ) (l : ZMod N) :
    eulerBetaCoeff u l =
      ∑ k ∈ Finset.Icc 1 ((N + 1) / 2), (-1 : ℂ) ^ (k - 1) * ((N : ℂ)⁻¹) ^ (2 * k - 1) *
        ∑ f ∈ simplexStratum N (2 * k - 1) (l.val : ℤ), eulerAltMonomial u f := by rfl

private lemma matrix_finset_sum_apply {α : Type*} (s : Finset α)
    (F : α → Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    (∑ x ∈ s, F x) i j = ∑ x ∈ s, F x i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha]

private lemma qsuMatrix_diag_mul_zero_apply (c : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin 2) :
    (qsuMatrix c 0 * M) 0 j = c * M 0 j := by simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma sum_range_eq_sum_zmod {N : ℕ} [NeZero N] (g : ZMod N → ℂ) :
    ∑ l ∈ Finset.range N, g (l : ZMod N) = ∑ x : ZMod N, g x := by
  refine Finset.sum_bij (fun l _ ↦ (l : ZMod N)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    (fun _ _ ↦ rfl)
  · intro l₁ hl₁ l₂ hl₂ heq
    have hv := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hl₁),
      ZMod.val_natCast_of_lt (Finset.mem_range.mp hl₂)] at hv
  · exact fun x _ ↦ ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩

private lemma stratum_sum_zero_zero_eq {N : ℕ} (u : Fin N → ℂ) (l : ℤ) :
    (∑ d ∈ Finset.Icc 1 N, ((N : ℂ)⁻¹) ^ d •
      ∑ f ∈ simplexStratum N d l, eulerOrderedOffDiagProd u f) 0 0 =
    ∑ k ∈ Finset.Icc 1 (N / 2), (-1 : ℂ) ^ k * ((N : ℂ)⁻¹) ^ (2 * k) *
      ∑ f ∈ simplexStratum N (2 * k) l, eulerAltMonomial u f := by
  rw [matrix_finset_sum_apply, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) Even]
  have hodd :
      ∑ d ∈ (Finset.Icc 1 N).filter (fun d ↦ ¬ Even d),
        (((N : ℂ)⁻¹) ^ d • ∑ f ∈ simplexStratum N d l, eulerOrderedOffDiagProd u f) 0 0 = 0 := by
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    rcases Nat.even_or_odd' d with ⟨m, rfl | rfl⟩
    · exact absurd (even_two_mul m) (Finset.mem_filter.mp hd).2
    · simp only [Matrix.smul_apply, matrix_finset_sum_apply]
      have hlen : 2 * m + 1 = 2 * (m + 1) - 1 := by omega
      have hzero : ∀ f ∈ simplexStratum N (2 * m + 1) l,
          eulerOrderedOffDiagProd u f 0 0 = 0 := fun f _ ↦ by
        let w : Fin (2 * (m + 1) - 1) → Fin N := f ∘ Fin.cast hlen.symm
        have hw : eulerOrderedOffDiagProd u f = eulerOrderedOffDiagProd u w :=
          (eulerOrderedOffDiagProd_comp_cast hlen.symm u f).symm
        rw [hw, eulerOrderedOffDiagProd_odd (by omega), offDiagMatrix_zero_zero]
      rw [Finset.sum_eq_zero hzero, smul_zero]
  rw [hodd, add_zero]; symm
  refine Finset.sum_bij (fun k _ ↦ 2 * k) ?_ (fun _ _ _ _ h ↦ by omega) ?_ ?_
  · intro k hk; have hk' := Finset.mem_Icc.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, even_two_mul k⟩
  · intro d hd; rcases (Finset.mem_filter.mp hd).2 with ⟨k, rfl⟩
    have hd' := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
    exact ⟨k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ring⟩
  · intro k _
    simp only [Matrix.smul_apply, matrix_finset_sum_apply, smul_eq_mul,
      eulerOrderedOffDiagProd_even, qsuMatrix_zero_zero, ← Finset.mul_sum]; ring

private lemma stratum_sum_zero_one_eq {N : ℕ} (u : Fin N → ℂ) (l : ℤ) :
    (∑ d ∈ Finset.Icc 1 N, ((N : ℂ)⁻¹) ^ d •
      ∑ f ∈ simplexStratum N d l, eulerOrderedOffDiagProd u f) 0 1 =
    ∑ k ∈ Finset.Icc 1 ((N + 1) / 2), (-1 : ℂ) ^ (k - 1) * ((N : ℂ)⁻¹) ^ (2 * k - 1) *
      ∑ f ∈ simplexStratum N (2 * k - 1) l, eulerAltMonomial u f := by
  rw [matrix_finset_sum_apply, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) Even]
  have heven :
      ∑ d ∈ (Finset.Icc 1 N).filter Even,
        (((N : ℂ)⁻¹) ^ d • ∑ f ∈ simplexStratum N d l, eulerOrderedOffDiagProd u f) 0 1 = 0 := by
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    rcases (Finset.mem_filter.mp hd).2 with ⟨k, rfl⟩
    rw [show k + k = 2 * k by ring]
    simp only [Matrix.smul_apply, matrix_finset_sum_apply, eulerOrderedOffDiagProd_even,
      qsuMatrix_zero_one, Finset.sum_const_zero, smul_zero]
  rw [heven, zero_add]; symm
  refine Finset.sum_bij (fun k _ ↦ 2 * k - 1) ?_ ?_ ?_ ?_
  · intro k hk; have hk' := Finset.mem_Icc.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, fun ⟨m, hm⟩ ↦ by omega⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    have h1 := (Finset.mem_Icc.mp hk₁).1; have h2 := (Finset.mem_Icc.mp hk₂).1; omega
  · intro d hd
    have hd_mem := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
    rcases Nat.even_or_odd' d with ⟨m, rfl | rfl⟩
    · exact absurd (even_two_mul m) (Finset.mem_filter.mp hd).2
    · exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k hk
    simp only [Matrix.smul_apply, matrix_finset_sum_apply, smul_eq_mul,
      eulerOrderedOffDiagProd_odd (Finset.mem_Icc.mp hk).1, offDiagMatrix_zero_one,
      ← Finset.mul_sum]; ring

/-- The $(0, 0)$ entry $\alpha^E(z)$ of `eulerTransform u z` equals the discrete Fourier transform
`ZMod.dft (eulerAlphaCoeff u) z`. -/
theorem eulerTransform_zero_zero_eq_dft {N : ℕ} [NeZero N] (u : Fin N → ℂ) (z : ZMod N) :
    eulerTransform u z 0 0 = ZMod.dft (eulerAlphaCoeff u) z := by
  rw [eulerTransform_eq_stratum_sum, Matrix.add_apply, Matrix.one_apply_eq,
    matrix_finset_sum_apply]
  have hterm : ∀ l ∈ Finset.range N,
      (eulerPhaseMatrix N (-2 * (l : ℤ)) z *
        ∑ d ∈ Finset.Icc 1 N, ((N : ℂ)⁻¹) ^ d •
          ∑ f ∈ simplexStratum N d (l : ℤ), eulerOrderedOffDiagProd u f) 0 0 =
      ZMod.stdAddChar (-(((l : ℕ) : ZMod N) * z)) *
        ∑ k ∈ Finset.Icc 1 (N / 2), (-1 : ℂ) ^ k * ((N : ℂ)⁻¹) ^ (2 * k) *
          ∑ f ∈ simplexStratum N (2 * k) (((l : ZMod N).val : ℕ) : ℤ), eulerAltMonomial u f := by
    intro l hl
    rw [eulerPhaseMatrix_neg_two_mul, qsuMatrix_diag_mul_zero_apply, Int.cast_natCast,
      ZMod.val_natCast_of_lt (Finset.mem_range.mp hl), stratum_sum_zero_zero_eq]
  rw [Finset.sum_congr rfl hterm,
    sum_range_eq_sum_zmod (fun x ↦ ZMod.stdAddChar (-(x * z)) *
      ∑ k ∈ Finset.Icc 1 (N / 2), (-1 : ℂ) ^ k * ((N : ℂ)⁻¹) ^ (2 * k) *
        ∑ f ∈ simplexStratum N (2 * k) (x.val : ℤ), eulerAltMonomial u f), ZMod.dft_apply]
  simp only [smul_eq_mul, eulerAlphaCoeff_def, mul_add, Finset.sum_add_distrib]
  congr 1
  simp

/-- Explicit expansion of $\alpha^E(z) = (\mathcal{F}^E[u](z))_{0, 0}$ as $1$ plus the even-stratum
Fourier sum over $l \in \{0, \dots, N - 1\}$. -/
theorem eulerTransform_zero_zero_eq_one_add_sum {N : ℕ} [NeZero N] (u : Fin N → ℂ) (z : ZMod N) :
    eulerTransform u z 0 0 =
      1 + ∑ l ∈ Finset.range N, ZMod.stdAddChar (-(((l : ℕ) : ZMod N) * z)) *
        ∑ k ∈ Finset.Icc 1 (N / 2), (-1 : ℂ) ^ k * ((N : ℂ)⁻¹) ^ (2 * k) *
          ∑ f ∈ simplexStratum N (2 * k) (l : ℤ), eulerAltMonomial u f := by
  rw [eulerTransform_eq_stratum_sum, Matrix.add_apply, Matrix.one_apply_eq,
    matrix_finset_sum_apply]
  congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [eulerPhaseMatrix_neg_two_mul, qsuMatrix_diag_mul_zero_apply, Int.cast_natCast,
    stratum_sum_zero_zero_eq]

/-- The $(0, 1)$ entry $\beta^E(z)$ of `eulerTransform u z` equals the discrete Fourier transform
`ZMod.dft (eulerBetaCoeff u) z`. -/
theorem eulerTransform_zero_one_eq_dft {N : ℕ} [NeZero N] (u : Fin N → ℂ) (z : ZMod N) :
    eulerTransform u z 0 1 = ZMod.dft (eulerBetaCoeff u) z := by
  rw [eulerTransform_eq_stratum_sum, Matrix.add_apply, Matrix.one_apply_ne (by decide), zero_add,
    matrix_finset_sum_apply]
  have hterm : ∀ l ∈ Finset.range N,
      (eulerPhaseMatrix N (-2 * (l : ℤ)) z *
        ∑ d ∈ Finset.Icc 1 N, ((N : ℂ)⁻¹) ^ d •
          ∑ f ∈ simplexStratum N d (l : ℤ), eulerOrderedOffDiagProd u f) 0 1 =
      ZMod.stdAddChar (-(((l : ℕ) : ZMod N) * z)) • eulerBetaCoeff u (l : ZMod N) := by
    intro l hl
    rw [eulerPhaseMatrix_neg_two_mul, qsuMatrix_diag_mul_zero_apply, Int.cast_natCast,
      stratum_sum_zero_one_eq, smul_eq_mul, eulerBetaCoeff_def,
      ZMod.val_natCast_of_lt (Finset.mem_range.mp hl)]
  rw [Finset.sum_congr rfl hterm,
    sum_range_eq_sum_zmod (fun x ↦ ZMod.stdAddChar (-(x * z)) • eulerBetaCoeff u x),
    ZMod.dft_apply]

/-- Applying the inverse linear discrete Fourier transform `ZMod.dft.symm` to $\alpha^E$ recovers
`eulerAlphaCoeff u`. -/
theorem dft_symm_eulerTransform_zero_zero {N : ℕ} [NeZero N] (u : Fin N → ℂ) :
    ZMod.dft.symm (fun z ↦ eulerTransform u z 0 0) = eulerAlphaCoeff u := by
  rw [funext (eulerTransform_zero_zero_eq_dft u), LinearEquiv.symm_apply_apply]

/-- Nonlinear inverse-DFT algebraic system: applying `ZMod.dft.symm` to
$z \mapsto (\mathcal{F}^E[u](z))_{0, 1}$ yields `eulerBetaCoeff u`. -/
theorem dft_symm_eulerTransform_zero_one {N : ℕ} [NeZero N] (u : Fin N → ℂ) :
    ZMod.dft.symm (fun z ↦ eulerTransform u z 0 1) = eulerBetaCoeff u := by
  rw [funext (eulerTransform_zero_one_eq_dft u), LinearEquiv.symm_apply_apply]

/-- At the top stratum index `N - 1`, all higher odd strata vanish and `eulerBetaCoeff u (N - 1)`
collapses to `u ⟨N - 1, _⟩ / N`. -/
theorem eulerBetaCoeff_last {N : ℕ} [NeZero N] (u : Fin N → ℂ) :
    eulerBetaCoeff u ((N - 1 : ℕ) : ZMod N) =
      u ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ / (N : ℂ) := by
  have hN : 0 < N := NeZero.pos N
  have hval : (((N - 1 : ℕ) : ZMod N).val : ℤ) = (N - 1 : ℤ) := by
    rw [ZMod.val_natCast_of_lt (Nat.sub_lt hN zero_lt_one)]; omega
  rw [eulerBetaCoeff_def, hval,
    ← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨le_rfl, show 1 ≤ (N + 1) / 2 by omega⟩)]
  have hrest :
      ∑ k ∈ (Finset.Icc 1 ((N + 1) / 2)).erase 1,
        (-1 : ℂ) ^ (k - 1) * ((N : ℂ)⁻¹) ^ (2 * k - 1) *
          ∑ f ∈ simplexStratum N (2 * k - 1) (N - 1 : ℤ), eulerAltMonomial u f = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk2 : 2 ≤ k := by
      have hne := (Finset.mem_erase.mp hk).1
      have hk1 := (Finset.mem_Icc.mp (Finset.mem_erase.mp hk).2).1; omega
    rw [simplexStratum_odd_last_eq_empty hN hk2, Finset.sum_empty, mul_zero]
  rw [hrest, add_zero, Nat.sub_self, pow_zero, one_mul, show 2 * 1 - 1 = 1 by rfl, pow_one,
    simplexStratum_one_last hN, Finset.sum_singleton, eulerAltMonomial_one, div_eq_inv_mul]

/-- Last-component isolation for $\mathcal{F}^E$: the $(N - 1)$-st inverse discrete Fourier
coefficient of $z \mapsto (\mathcal{F}^E[u](z))_{0, 1}$ equals $u_{N - 1} / N$. -/
theorem dft_symm_eulerTransform_last {N : ℕ} [NeZero N] (u : Fin N → ℂ) :
    ZMod.dft.symm (fun z ↦ eulerTransform u z 0 1) ((N - 1 : ℕ) : ZMod N) =
      u ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ / (N : ℂ) := by
  rw [dft_symm_eulerTransform_zero_one, eulerBetaCoeff_last]

end NonlinearDFT

/-! ### 5. Cyclic Shift, Erratum 4 Disproof, and Repaired Recursive Inverse of `𝓕^E` -/

section EulerInverseAlgorithm

/-- Cyclic right shift $(u_0, u_1, \dots, u_{N - 1}) \mapsto (u_{N - 1}, u_0, \dots, u_{N - 2})$
on `Fin N → ℂ`. -/
def cyclicShiftRight {N : ℕ} (u : Fin N → ℂ) (i : Fin N) : ℂ :=
  if _ : (i : ℕ) = 0 then u ⟨N - 1, Nat.sub_lt i.pos zero_lt_one⟩
  else u ⟨(i : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) i.isLt⟩

/-- Definitional unfolding of `cyclicShiftRight`. -/
theorem cyclicShiftRight_def {N : ℕ} (u : Fin N → ℂ) (i : Fin N) :
    cyclicShiftRight u i =
      if _ : (i : ℕ) = 0 then u ⟨N - 1, Nat.sub_lt i.pos zero_lt_one⟩
      else u ⟨(i : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) i.isLt⟩ := by rfl

@[simp, grind =] theorem cyclicShiftRight_zero {N : ℕ} (u : Fin (N + 1) → ℂ) :
    cyclicShiftRight u 0 = u (Fin.last N) := by simp [cyclicShiftRight_def, Fin.last]
@[simp, grind =] theorem cyclicShiftRight_succ {N : ℕ} (u : Fin (N + 1) → ℂ) (k : Fin N) :
    cyclicShiftRight u k.succ = u k.castSucc := by simp [cyclicShiftRight_def]; rfl

/-- For `k ≤ m < N`, iterating `cyclicShiftRight` `k` times at index `m` evaluates `u` at
`m - k`. -/
theorem cyclicShiftRight_iterate_apply_of_le {N : ℕ} (u : Fin N → ℂ) :
    ∀ {k m : ℕ} (hm : m < N), k ≤ m →
      (cyclicShiftRight^[k] u) ⟨m, hm⟩ = u ⟨m - k, by omega⟩
  | 0, _, _, _ => by simp
  | k + 1, m, hm, hkm => by
    have hm0 : m ≠ 0 := by omega
    simp only [Function.iterate_succ_apply', cyclicShiftRight_def, hm0, ↓reduceDIte]
    rw [@cyclicShiftRight_iterate_apply_of_le N u k (m - 1) (by omega) (by omega)]
    congr 1; ext; dsimp; omega

/-- Evaluating the `(N - 1 - i)`-th iterate of `cyclicShiftRight u` at `N - 1` recovers `u i`. -/
theorem cyclicShiftRight_iterate_last {N : ℕ} [NeZero N] (u : Fin N → ℂ) (i : Fin N) :
    (cyclicShiftRight^[N - 1 - (i : ℕ)] u) ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ =
      u i := by
  rw [cyclicShiftRight_iterate_apply_of_le u (Nat.sub_lt (NeZero.pos N) zero_lt_one) (by omega)]
  congr 1; ext; dsimp; have := i.isLt; omega

@[simp] theorem cyclicShiftRight_iterate_self {N : ℕ} (u : Fin N → ℂ) :
    cyclicShiftRight^[N] u = u := by
  ext i
  have hsplit : N = (i : ℕ) + (1 + (N - 1 - (i : ℕ))) := by have := i.isLt; omega
  have hiter : cyclicShiftRight^[N] u = cyclicShiftRight^[(i : ℕ) + (1 + (N - 1 - (i : ℕ)))] u :=
    congrArg (fun k ↦ cyclicShiftRight^[k] u) hsplit
  rw [hiter, Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one,
    cyclicShiftRight_iterate_apply_of_le _ i.isLt le_rfl]
  simp only [Nat.sub_self, cyclicShiftRight_def, ↓reduceDIte]
  rw [cyclicShiftRight_iterate_apply_of_le u (Nat.sub_lt i.pos zero_lt_one) (by omega)]
  congr 1; ext; dsimp; have := i.isLt; omega

/-- Extraction functional $\mathcal{A} \mapsto N \cdot ((F^D)^{-1}[\mathcal{A}_{0, 1}])(N - 1)$
computing the last unknown entry from a candidate Euler transform $\mathcal{A}$. -/
noncomputable def invEulerExtract {N : ℕ} [NeZero N]
    (A : ZMod N → Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  (N : ℂ) * ZMod.dft.symm (fun z ↦ A z 0 1) ((N - 1 : ℕ) : ZMod N)

/-- Definitional unfolding of `invEulerExtract`. -/
theorem invEulerExtract_def {N : ℕ} [NeZero N] (A : ZMod N → Matrix (Fin 2) (Fin 2) ℂ) :
    invEulerExtract A = (N : ℂ) * ZMod.dft.symm (fun z ↦ A z 0 1) ((N - 1 : ℕ) : ZMod N) := by rfl

@[simp] theorem invEulerExtract_eulerTransform {N : ℕ} [NeZero N] (u : Fin N → ℂ) :
    invEulerExtract (eulerTransform u) =
      u ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [invEulerExtract_def, dft_symm_eulerTransform_last, mul_div_cancel₀ _ hN]

/-- Top-index transfer factor
$\widehat{R}(w, z) = I + N^{-1} E_N(-2(N - 1), z) U_w$ peeled from the left of $\mathcal{A}(z)$
at each step of the Euler inversion algorithm. -/
noncomputable def invEulerRHat {N : ℕ} (w : ℂ) (z : ZMod N) : Matrix (Fin 2) (Fin 2) ℂ :=
  1 + (N : ℂ)⁻¹ • (eulerPhaseMatrix N (-2 * ((N - 1 : ℕ) : ℤ)) z * offDiagMatrix w)

/-- Definitional unfolding of `invEulerRHat`. -/
theorem invEulerRHat_def {N : ℕ} (w : ℂ) (z : ZMod N) :
    invEulerRHat w z =
      1 + (N : ℂ)⁻¹ • (eulerPhaseMatrix N (-2 * ((N - 1 : ℕ) : ℤ)) z * offDiagMatrix w) := by rfl

@[simp] theorem invEulerRHat_zero {N : ℕ} (z : ZMod N) :
    invEulerRHat 0 z = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by simp [invEulerRHat_def]

/-- When `w = u ⟨N - 1, _⟩`, `invEulerRHat w z` coincides with `eulerStepMatrix u ⟨N - 1, _⟩ z`. -/
theorem invEulerRHat_eq_eulerStepMatrix {N : ℕ} [NeZero N] (u : Fin N → ℂ) (z : ZMod N) :
    invEulerRHat (u ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩) z =
      eulerStepMatrix u ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ z := by
  rw [invEulerRHat_def, eulerStepMatrix_def, eulerGaugeLax_def]

/-- Unamended recursion step using $\mathrm{Ad}_{E_N(-2, z)}$ (rather than the repaired
$\mathrm{Ad}_{E_N(-1, z)}$). -/
noncomputable def invEulerStepPaper {N : ℕ} [NeZero N]
    (A : ZMod N → Matrix (Fin 2) (Fin 2) ℂ) (z : ZMod N) : Matrix (Fin 2) (Fin 2) ℂ :=
  eulerPhaseMatrix N (-2) z * ((invEulerRHat (invEulerExtract A) z)⁻¹ * A z) *
    eulerPhaseMatrix N 2 z * (1 + (N : ℂ)⁻¹ • offDiagMatrix (invEulerExtract A))

/-- Unamended recovery functional obtained by iterating `invEulerStepPaper` in place of
`invEulerStep`. -/
noncomputable def invEulerRecoverPaper {N : ℕ} [NeZero N]
    (A : ZMod N → Matrix (Fin 2) (Fin 2) ℂ) (i : Fin N) : ℂ :=
  invEulerExtract ((invEulerStepPaper^[N - 1 - (i : ℕ)]) A)

/-- Counterexample at $N = 2$ and $u = (1, 0)$ showing that conjugating by $E_N(-2, z)$ fails to
produce $\mathcal{F}^E[\mathrm{cyclicShiftRight}\,u]$ and fails to recover $u$. -/
theorem invEulerRecoverPaper_counterexample :
    let u : Fin 2 → ℂ := ![1, 0]
    invEulerStepPaper (eulerTransform u) ≠ eulerTransform (cyclicShiftRight u) ∧
      invEulerRecoverPaper (eulerTransform u) ≠ u := by
  intro u
  have hext : invEulerExtract (eulerTransform u) = 0 := by rw [invEulerExtract_eulerTransform]; rfl
  have hstep : invEulerStepPaper (eulerTransform u) = eulerTransform u := by
    funext z
    have hm2 : eulerPhaseMatrix 2 (-2) z = (-1 : ℂ) ^ z.val • 1 := eulerPhaseMatrix_neg_N z
    have hp2 : eulerPhaseMatrix 2 2 z = (-1 : ℂ) ^ z.val • 1 := eulerPhaseMatrix_N z
    simp only [invEulerStepPaper, hext, invEulerRHat_zero, inv_one, one_mul,
      offDiagMatrix_zero, smul_zero, add_zero, mul_one, hm2, hp2, smul_mul_assoc, mul_smul_comm,
      smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  refine ⟨fun hbad ↦ ?_, fun hrec ↦ ?_⟩
  · rw [hstep] at hbad
    have h01 := congrArg invEulerExtract hbad
    rw [invEulerExtract_eulerTransform, invEulerExtract_eulerTransform] at h01
    have hlhs : u ⟨2 - 1, Nat.sub_lt (NeZero.pos 2) zero_lt_one⟩ = 0 := rfl
    have hrhs : cyclicShiftRight u ⟨2 - 1, Nat.sub_lt (NeZero.pos 2) zero_lt_one⟩ = 1 := by
      simp [cyclicShiftRight_def, u]
    rw [hlhs, hrhs] at h01; exact zero_ne_one h01
  · have h0 := congrFun hrec 0
    simp only [invEulerRecoverPaper, Fin.val_zero, show 2 - 1 = 1 by rfl,
      Function.iterate_one, hstep, hext] at h0
    exact zero_ne_one (h0.trans (rfl : u 0 = 1))

/-- Repaired Euler recursion step: peel $\widehat{R}(w, z)$ on the left, conjugate by
$E_N(-1, z)$ (i.e., apply $\mathrm{Ad}_{E_N(-1, z)}$), and multiply on the right by
$I + N^{-1} U_w$, where $w = \mathrm{invEulerExtract}\,\mathcal{A}$. -/
noncomputable def invEulerStep {N : ℕ} [NeZero N]
    (A : ZMod N → Matrix (Fin 2) (Fin 2) ℂ) (z : ZMod N) : Matrix (Fin 2) (Fin 2) ℂ :=
  eulerPhaseMatrix N (-1) z * ((invEulerRHat (invEulerExtract A) z)⁻¹ * A z) *
    eulerPhaseMatrix N 1 z * (1 + (N : ℂ)⁻¹ • offDiagMatrix (invEulerExtract A))

/-- Definitional unfolding of `invEulerStep`. -/
theorem invEulerStep_def {N : ℕ} [NeZero N]
    (A : ZMod N → Matrix (Fin 2) (Fin 2) ℂ) (z : ZMod N) :
    invEulerStep A z =
      eulerPhaseMatrix N (-1) z * ((invEulerRHat (invEulerExtract A) z)⁻¹ * A z) *
        eulerPhaseMatrix N 1 z * (1 + (N : ℂ)⁻¹ • offDiagMatrix (invEulerExtract A)) := by rfl

/-- Iterated Euler recursion sequence $\mathcal{A}_k = \mathrm{invEulerStep}^{[k]}(\mathcal{A})$. -/
noncomputable def invEulerIter {N : ℕ} [NeZero N]
    (A : ZMod N → Matrix (Fin 2) (Fin 2) ℂ) (k : ℕ) : ZMod N → Matrix (Fin 2) (Fin 2) ℂ :=
  (invEulerStep^[k]) A

/-- Definitional unfolding of `invEulerIter`. -/
theorem invEulerIter_def {N : ℕ} [NeZero N]
    (A : ZMod N → Matrix (Fin 2) (Fin 2) ℂ) (k : ℕ) :
    invEulerIter A k = (invEulerStep^[k]) A := by rfl

@[simp] theorem invEulerIter_zero {N : ℕ} [NeZero N] (A : ZMod N → Matrix (Fin 2) (Fin 2) ℂ) :
    invEulerIter A 0 = A := by rfl

/-- One-step unfolding $\mathcal{A}_{k + 1} = \mathrm{invEulerStep}(\mathcal{A}_k)$. -/
theorem invEulerIter_succ {N : ℕ} [NeZero N] (A : ZMod N → Matrix (Fin 2) (Fin 2) ℂ) (k : ℕ) :
    invEulerIter A (k + 1) = invEulerStep (invEulerIter A k) :=
  Function.iterate_succ_apply' invEulerStep k A

/-- Recursive inverse functional $\mathrm{invEulerRecover}$ recovering every component `u i`
(`i : Fin N`) from $\mathcal{A} = \mathcal{F}^E[u]$ by extracting the last entry after
`N - 1 - i` repaired recursion steps. -/
noncomputable def invEulerRecover {N : ℕ} [NeZero N]
    (A : ZMod N → Matrix (Fin 2) (Fin 2) ℂ) (i : Fin N) : ℂ :=
  invEulerExtract (invEulerIter A (N - 1 - (i : ℕ)))

/-- Definitional unfolding of `invEulerRecover`. -/
theorem invEulerRecover_def {N : ℕ} [NeZero N]
    (A : ZMod N → Matrix (Fin 2) (Fin 2) ℂ) (i : Fin N) :
    invEulerRecover A i = invEulerExtract (invEulerIter A (N - 1 - (i : ℕ))) := by rfl

private lemma adPhase_neg_one_div_eq {m : ℕ} (z : ZMod (m + 1)) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    adPhase ((-1 : ℝ) / ((m + 1 : ℕ) : ℝ)) ((z.val : ℕ) : ℝ) M =
      eulerPhaseMatrix (m + 1) (-1) z * M * eulerPhaseMatrix (m + 1) 1 z := by
  have hx : -((-1 : ℝ) / ((m + 1 : ℕ) : ℝ)) = ((1 : ℤ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by
    simp only [Int.cast_one]; ring
  have hxm : ((-1 : ℝ) / ((m + 1 : ℕ) : ℝ)) = ((-1 : ℤ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by
    simp only [Int.cast_neg, Int.cast_one]
  rw [adPhase_def, eulerPhaseMatrix_def, eulerPhaseMatrix_def, hx, hxm]

private lemma adPhase_eulerStepMatrix_castSucc {m : ℕ} (u : Fin (m + 1) → ℂ)
    (z : ZMod (m + 1)) (k : Fin m) :
    adPhase ((-1 : ℝ) / ((m + 1 : ℕ) : ℝ)) ((z.val : ℕ) : ℝ)
        (eulerStepMatrix u k.castSucc z) =
      eulerStepMatrix (cyclicShiftRight u) k.succ z := by
  rw [eulerStepMatrix_def, adPhase_add, adPhase_one, adPhase_neg_one_div_eq, mul_smul_comm,
    smul_mul_assoc, eulerGaugeLax_def]
  have hconj :
      eulerPhaseMatrix (m + 1) (-1) z *
        (eulerPhaseMatrix (m + 1) (-2 * (k.castSucc : ℤ)) z * offDiagMatrix (u k.castSucc)) *
        eulerPhaseMatrix (m + 1) 1 z =
      eulerGaugeLax (cyclicShiftRight u) k.succ z := by
    calc
      eulerPhaseMatrix (m + 1) (-1) z *
          (eulerPhaseMatrix (m + 1) (-2 * (k.castSucc : ℤ)) z * offDiagMatrix (u k.castSucc)) *
          eulerPhaseMatrix (m + 1) 1 z
        = eulerPhaseMatrix (m + 1) (-1 + -2 * (k.castSucc : ℤ)) z *
            (offDiagMatrix (u k.castSucc) * eulerPhaseMatrix (m + 1) 1 z) := by
            rw [← mul_assoc (eulerPhaseMatrix (m + 1) (-1) z),
              eulerPhaseMatrix_mul_eulerPhaseMatrix, mul_assoc]
      _ = eulerPhaseMatrix (m + 1) (-1 + -2 * (k.castSucc : ℤ)) z *
            (eulerPhaseMatrix (m + 1) (-1) z * offDiagMatrix (u k.castSucc)) := by
            rw [offDiagMatrix_mul_eulerPhaseMatrix]
      _ = eulerPhaseMatrix (m + 1) (-2 * (k.succ : ℤ)) z *
            offDiagMatrix (cyclicShiftRight u k.succ) := by
            rw [← mul_assoc, eulerPhaseMatrix_mul_eulerPhaseMatrix, cyclicShiftRight_succ]
            congr 2; simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring
      _ = eulerGaugeLax (cyclicShiftRight u) k.succ z := (eulerGaugeLax_def _ _ _).symm
  rw [hconj, ← eulerStepMatrix_def]

/-- One repaired recursion step `invEulerStep` transforms `eulerTransform u` into the transform
`eulerTransform (cyclicShiftRight u)` of the cyclically shifted potential. -/
theorem invEulerStep_eulerTransform {N : ℕ} [NeZero N] (u : Fin N → ℂ) :
    invEulerStep (eulerTransform u) = eulerTransform (cyclicShiftRight u) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  funext z
  rw [invEulerStep_def, invEulerExtract_eulerTransform, invEulerRHat_eq_eulerStepMatrix]
  have hlast : (⟨m + 1 - 1, Nat.sub_lt (NeZero.pos (m + 1)) zero_lt_one⟩ : Fin (m + 1)) =
      Fin.last m := by ext; simp [Fin.last]
  rw [hlast]
  have hhead : eulerTransform u z = eulerStepMatrix u (Fin.last m) z *
      (((List.finRange m).reverse.map fun k : Fin m ↦ eulerStepMatrix u k.castSucc z).prod) := by
    rw [eulerTransform_def, finRange_succ_reverse, List.map_cons, List.prod_cons, List.map_map]; rfl
  have hinv : (eulerStepMatrix u (Fin.last m) z)⁻¹ * eulerStepMatrix u (Fin.last m) z = 1 :=
    Matrix.nonsing_inv_mul (eulerStepMatrix u (Fin.last m) z)
      ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_eulerStepMatrix u (Fin.last m) z))
  rw [hhead, ← mul_assoc ((eulerStepMatrix u (Fin.last m) z)⁻¹), hinv, one_mul,
    ← adPhase_neg_one_div_eq, adPhase_list_prod, List.map_map]
  have had_prod :
      (List.map ((adPhase ((-1 : ℝ) / ((m + 1 : ℕ) : ℝ)) ((z.val : ℕ) : ℝ)) ∘
        fun k : Fin m ↦ eulerStepMatrix u k.castSucc z) (List.finRange m).reverse).prod =
      (((List.finRange m).reverse.map fun k : Fin m ↦
        eulerStepMatrix (cyclicShiftRight u) k.succ z).prod) := by
    congr 1; exact List.map_congr_left fun k _ ↦ adPhase_eulerStepMatrix_castSucc u z k
  have htail : (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      ((m + 1 : ℕ) : ℂ)⁻¹ • offDiagMatrix (u (Fin.last m)) =
      eulerStepMatrix (cyclicShiftRight u) 0 z := by
    rw [eulerStepMatrix_def, eulerGaugeLax_def, Fin.val_zero, Nat.cast_zero, mul_zero,
      eulerPhaseMatrix_zero_left, one_mul, cyclicShiftRight_zero]
  rw [had_prod, htail, eulerTransform_def, List.finRange_succ, List.reverse_cons, List.map_append,
    List.prod_append, List.map_singleton, List.prod_singleton, ← List.map_reverse, List.map_map]
  rfl

/-- Iterating `invEulerStep` `k` times on `eulerTransform u` yields
`eulerTransform (cyclicShiftRight^[k] u)`. -/
theorem invEulerIter_eulerTransform {N : ℕ} [NeZero N] (u : Fin N → ℂ) (k : ℕ) :
    invEulerIter (eulerTransform u) k = eulerTransform (cyclicShiftRight^[k] u) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [invEulerIter_succ, ih, invEulerStep_eulerTransform,
      ← Function.iterate_succ_apply' cyclicShiftRight k u]

/-- Exact recursive left inverse for the Euler discrete nonlinear Fourier transform:
`invEulerRecover (eulerTransform u) = u` for every `u : Fin N → ℂ` (`N ≠ 0`). -/
@[simp] theorem invEulerRecover_eulerTransform {N : ℕ} [NeZero N] (u : Fin N → ℂ) :
    invEulerRecover (eulerTransform u) = u := by
  ext i
  rw [invEulerRecover_def, invEulerIter_eulerTransform, invEulerExtract_eulerTransform,
    cyclicShiftRight_iterate_last]

/-- The Euler discrete nonlinear Fourier transform `eulerTransform` (`N ≠ 0`) is injective on
`Fin N → ℂ`. -/
theorem eulerTransform_injective {N : ℕ} [NeZero N] :
    Function.Injective (eulerTransform (N := N)) :=
  Function.LeftInverse.injective invEulerRecover_eulerTransform

end EulerInverseAlgorithm

/-! ### 6. Period-`N` Fixed Point, Erratum 5 Counterexample, and Sharp Image Characterization -/

section RangeCharacterization

/-- Necessity half of the period-$N$ fixed-point property: for every `u : Fin N → ℂ` (`N ≠ 0`),
`invEulerIter (eulerTransform u) N = eulerTransform u`. -/
theorem invEulerIter_self_eulerTransform {N : ℕ} [NeZero N] (u : Fin N → ℂ) :
    invEulerIter (eulerTransform u) N = eulerTransform u := by
  rw [invEulerIter_eulerTransform, cyclicShiftRight_iterate_self]

/-- Counterexample refuting sufficiency in the unguarded period-$N$ fixed-point test:
$\mathcal{A}(z) \equiv \mathrm{qsuMatrix}(2, 0) = 2 I$ lies in `qsuSubalgebra` and satisfies
`invEulerIter A N = A` yet does not belong to the range of `eulerTransform`. -/
theorem not_mem_range_eulerTransform_two_smul_one {N : ℕ} [NeZero N] :
    let A : ZMod N → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ qsuMatrix 2 0
    (∀ z, A z ∈ qsuSubalgebra) ∧ invEulerIter A N = A ∧
      ¬ ∃ u : Fin N → ℂ, eulerTransform u = A := by
  intro A
  have hext : invEulerExtract A = 0 := by
    have hzero : (fun z : ZMod N ↦ A z 0 1) = 0 := by ext z; simp [A]
    rw [invEulerExtract_def, hzero, map_zero, Pi.zero_apply, mul_zero]
  have hstep : invEulerStep A = A := by
    funext z
    have htwo : A z = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A]
    rw [invEulerStep_def, hext, invEulerRHat_zero, inv_one, one_mul, offDiagMatrix_zero,
      smul_zero, add_zero, mul_one, htwo, mul_smul_comm, smul_mul_assoc, mul_one,
      eulerPhaseMatrix_mul_eulerPhaseMatrix, neg_add_cancel, eulerPhaseMatrix_zero_left]
  have hiter : ∀ k : ℕ, invEulerIter A k = A := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [invEulerIter_succ, ih, hstep]
  refine ⟨fun _ ↦ qsuMatrix_mem_qsuSubalgebra 2 0, hiter N, ?_⟩
  rintro ⟨u, hu⟩
  have hu0 : u = 0 := by
    rw [← invEulerRecover_eulerTransform u, hu]; ext i
    rw [invEulerRecover_def, hiter, hext, Pi.zero_apply]
  subst hu0
  have h00 := congrArg (fun M ↦ M 0 0) (congrFun hu 0)
  simp only [eulerTransform_zero_vec, Matrix.one_apply_eq, A, qsuMatrix_zero_zero] at h00
  norm_num at h00

/-- Sharp range characterization for `eulerTransform`: a matrix family
`A : ZMod N → Matrix (Fin 2) (Fin 2) ℂ` (`N ≠ 0`) lies in the image of `eulerTransform` if and
only if `eulerTransform (invEulerRecover A) = A`. -/
theorem mem_range_eulerTransform_iff {N : ℕ} [NeZero N]
    (A : ZMod N → Matrix (Fin 2) (Fin 2) ℂ) :
    (∃ u : Fin N → ℂ, eulerTransform u = A) ↔ eulerTransform (invEulerRecover A) = A :=
  ⟨fun ⟨u, hu⟩ ↦ by subst hu; exact congrArg eulerTransform (invEulerRecover_eulerTransform u),
    fun h ↦ ⟨invEulerRecover A, h⟩⟩

end RangeCharacterization

/-! ### 7. Hyperfactorial Complexity Identity for the Modified Euler Algorithm -/

section HyperfactorialComplexity

/-- Product-of-self-powers logarithmic identity
$\log H(N) = \log \prod_{k = 1}^N k^k$ for `Nat.hyperfactorial`. -/
theorem log_hyperfactorial_eq_log_prod_pow (N : ℕ) :
    Real.log (Nat.hyperfactorial N : ℝ) = Real.log (∏ k ∈ Finset.Icc 1 N, (k : ℝ) ^ k) := by
  rw [Nat.hyperfactorial_def, Nat.cast_prod]; simp only [Nat.cast_pow]

/-- Modified Euler inversion complexity identity
$\sum_{k = 1}^N k \log k = \log H(N)$ in terms of `Nat.hyperfactorial`. -/
theorem sum_mul_log_eq_log_hyperfactorial (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * Real.log (k : ℝ) = Real.log (Nat.hyperfactorial N : ℝ) := by
  rw [log_hyperfactorial_eq_log_prod_pow, Real.log_prod]
  · exact Finset.sum_congr rfl fun k _ ↦ (Real.log_pow (k : ℝ) k).symm
  · intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    positivity

end HyperfactorialComplexity

end Papers.arxiv_2112_08257

end
