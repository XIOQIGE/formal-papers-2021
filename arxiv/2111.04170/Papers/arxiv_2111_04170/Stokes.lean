module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey E. Mikhailov, "Periodic Solutions in
   $\mathbb R^n$ for Stationary Anisotropic Stokes and Navier-Stokes Systems", arXiv:2111.04170,
   https://arxiv.org/abs/2111.04170, DOI: https://doi.org/10.1007/978-3-031-07171-3_16. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_04170.SymbolSystem

/-!
# Stationary Anisotropic Stokes Well-Posedness (Theorem 1 and Corollary 1)

This module formalizes the global toroidal Sobolev well-posedness and regularity results of
Section 4 of Sergey E. Mikhailov, *Periodic Solutions in $\mathbb R^n$ for Stationary Anisotropic
Stokes and Navier-Stokes Systems* (`arXiv:2111.04170`,
`stat-torus-paper5.tex`), under standard Lean axioms:

 1. **Compressible anisotropic Stokes system (``, `\eqref{eq:mik29}`–`31`)**:
    the continuous linear operator `stokesMeanZeroOp`, unique solvability `stokes_exists_unique`,
    a priori estimates `stokes_apriori_l2_bound` and `stokes_apriori_bound`, topological linear
    isomorphism `stokesEquiv`, and `C^∞_#` regularity `stokes_smooth_regularity`.
 2. **Incompressible anisotropic Stokes system (``, `\eqref{eq:mik32}`)**:
    the continuous linear operator `incompressibleStokesOp`, unique solvability
    `incompressibleStokes_exists_unique`, a priori bound `incompressibleStokes_apriori_bound`,
    topological linear isomorphism `incompressibleStokesEquiv`, and `C^∞_#` regularity
    `incompressibleStokes_smooth_regularity`.

 ## Main declarations

 * `stokesMeanZeroOp`, `stokesMeanZeroOp_eq_iff_symbol`: compressible Stokes operator on
   `\dot{\mathbf{H}}^s_# × \dot{H}^{s-1}_#` and its Fourier symbol characterization.
 * `stokes_exists_unique`, `stokes_apriori_l2_bound`, `stokes_apriori_bound`, `stokesEquiv`,
   `stokes_smooth_regularity`: Theorem 1 on existence, uniqueness, a priori estimates, isomorphism,
   and smooth regularity for the compressible anisotropic Stokes system.
 * `incompressibleStokesOp`, `incompressibleStokes_exists_unique`,
   `incompressibleStokes_apriori_bound`, `incompressibleStokesEquiv`,
   `incompressibleStokes_smooth_regularity`: Corollary 1 on the incompressible anisotropic Stokes
   system.

 ## Source correspondence

 * `stat-torus-paper5.tex` (``, ``,
   ``, `\eqref{eq:mik29}`–`\eqref{eq:mik32}`, lines 403–495): all declarations in
   this module.

 ## Formalization notes

 * The `C^0` / `C_{pg}` dimensional `n^2` correction in `\eqref{eq:mik23}`–`\eqref{eq:mik24}`
   propagates only into the quantitative constant `C = C(C_𝔸, ‖𝔸‖, n)` in `stokes_apriori_bound`.
   See `Papers/arxiv_2111_04170/ErrataCounterexamples.lean` and `README.md#formalization-notes`.
 -/

public section

noncomputable section

open Filter MeasureTheory Topology PeriodicBox
open scoped InnerProductSpace

namespace Papers.arxiv_2111_04170

section StokesWellPosedness

private lemma sum_const_mul4' {ι : Type*} (s : Finset ι) (a b : ℂ) (f g : ι → ℂ) :
    (∑ i ∈ s, a * b * f i * g i) = (a * b) * ∑ i ∈ s, f i * g i := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Continuous `ℝ`-linear compressible anisotropic Stokes operator
`S(u, p) = (-ℒ(u, p), div u)` from `\dot{\mathbf{H}}^s_# × \dot{H}^{s-1}_#` to
`\dot{\mathbf{H}}^{s-2}_# × \dot{H}^{s-1}_#` (`\eqref{eq:mik29}`). -/
@[expose] def stokesMeanZeroOp (n : ℕ) (s : ℝ) (A : ViscosityTensor n) :
    MeanZeroVecTorusSobolev n s × MeanZeroTorusSobolev n (s - 1) →L[ℝ]
      MeanZeroVecTorusSobolev n (s - 2) × MeanZeroTorusSobolev n (s - 1) where
  toFun up :=
    (fun k ↦ ⟨-(stokesOp n (s - 2) A
        (fun j ↦ sobolevCast (by ring : s = (s - 2) + 2) (up.1 j : TorusSobolev n s),
          sobolevCast (by ring : s - 1 = (s - 2) + 1) (up.2 : TorusSobolev n (s - 1))) k),
        mem_meanZeroSubmodule.2 <| by
          simp [stokesOp_apply, viscousOp_apply, viscousOpComp_def, gradOp_apply]⟩,
     ⟨divOp n (s - 1)
        (fun j ↦ sobolevCast (by ring : s = (s - 1) + 1) (up.1 j : TorusSobolev n s)),
      mem_meanZeroSubmodule.2 <| by simp [divOp_def]⟩)
  map_add' up₁ up₂ := by
    refine Prod.ext (funext fun k ↦ Subtype.ext (TorusSobolev.ext_coeff fun ξ ↦ ?_))
      (Subtype.ext (TorusSobolev.ext_coeff fun ξ ↦ ?_))
    · have hvec : (fun j ↦ sobolevCast (by ring : s = (s - 2) + 2)
          ((up₁ + up₂).1 j : TorusSobolev n s)) =
          (fun j ↦ sobolevCast (by ring : s = (s - 2) + 2) (up₁.1 j : TorusSobolev n s)) +
          (fun j ↦ sobolevCast (by ring : s = (s - 2) + 2) (up₂.1 j : TorusSobolev n s)) :=
        funext fun j ↦ map_add _ _ _
      have hpr : sobolevCast (by ring : s - 1 = (s - 2) + 1)
            ((up₁ + up₂).2 : TorusSobolev n (s - 1)) =
          sobolevCast (by ring : s - 1 = (s - 2) + 1) (up₁.2 : TorusSobolev n (s - 1)) +
          sobolevCast (by ring : s - 1 = (s - 2) + 1) (up₂.2 : TorusSobolev n (s - 1)) :=
        map_add _ _ _
      change (-(stokesOp n (s - 2) A
          (fun j ↦ sobolevCast (by ring : s = (s - 2) + 2) ((up₁ + up₂).1 j : TorusSobolev n s),
            sobolevCast (by ring : s - 1 = (s - 2) + 1)
              ((up₁ + up₂).2 : TorusSobolev n (s - 1))) k)).coeff ξ =
        ((-(stokesOp n (s - 2) A
          (fun j ↦ sobolevCast (by ring : s = (s - 2) + 2) (up₁.1 j : TorusSobolev n s),
            sobolevCast (by ring : s - 1 = (s - 2) + 1)
              (up₁.2 : TorusSobolev n (s - 1))) k)) +
        (-(stokesOp n (s - 2) A
          (fun j ↦ sobolevCast (by ring : s = (s - 2) + 2) (up₂.1 j : TorusSobolev n s),
            sobolevCast (by ring : s - 1 = (s - 2) + 1)
              (up₂.2 : TorusSobolev n (s - 1))) k))).coeff ξ
      rw [hvec, hpr, ← Prod.mk_add_mk, map_add, Pi.add_apply, neg_add]
    · have hvec : (fun j ↦ sobolevCast (by ring : s = (s - 1) + 1)
          ((up₁ + up₂).1 j : TorusSobolev n s)) =
          (fun j ↦ sobolevCast (by ring : s = (s - 1) + 1) (up₁.1 j : TorusSobolev n s)) +
          (fun j ↦ sobolevCast (by ring : s = (s - 1) + 1) (up₂.1 j : TorusSobolev n s)) :=
        funext fun j ↦ map_add _ _ _
      change (divOp n (s - 1)
          (fun j ↦ sobolevCast (by ring : s = (s - 1) + 1)
            ((up₁ + up₂).1 j : TorusSobolev n s))).coeff ξ =
        ((divOp n (s - 1)
          (fun j ↦ sobolevCast (by ring : s = (s - 1) + 1)
            (up₁.1 j : TorusSobolev n s))) +
        (divOp n (s - 1)
          (fun j ↦ sobolevCast (by ring : s = (s - 1) + 1)
            (up₂.1 j : TorusSobolev n s)))).coeff ξ
      rw [hvec, map_add]
  map_smul' r up := by
    refine Prod.ext (funext fun k ↦ Subtype.ext (TorusSobolev.ext_coeff fun ξ ↦ ?_))
      (Subtype.ext (TorusSobolev.ext_coeff fun ξ ↦ ?_))
    · have hvec : (fun j ↦ sobolevCast (by ring : s = (s - 2) + 2)
          ((r • up).1 j : TorusSobolev n s)) =
          r • (fun j ↦ sobolevCast (by ring : s = (s - 2) + 2) (up.1 j : TorusSobolev n s)) :=
        funext fun j ↦ map_smul _ _ _
      have hpr : sobolevCast (by ring : s - 1 = (s - 2) + 1)
            ((r • up).2 : TorusSobolev n (s - 1)) =
          r • sobolevCast (by ring : s - 1 = (s - 2) + 1) (up.2 : TorusSobolev n (s - 1)) :=
        map_smul _ _ _
      change (-(stokesOp n (s - 2) A
          (fun j ↦ sobolevCast (by ring : s = (s - 2) + 2) ((r • up).1 j : TorusSobolev n s),
            sobolevCast (by ring : s - 1 = (s - 2) + 1)
              ((r • up).2 : TorusSobolev n (s - 1))) k)).coeff ξ =
        (r • (-(stokesOp n (s - 2) A
          (fun j ↦ sobolevCast (by ring : s = (s - 2) + 2) (up.1 j : TorusSobolev n s),
            sobolevCast (by ring : s - 1 = (s - 2) + 1)
              (up.2 : TorusSobolev n (s - 1))) k))).coeff ξ
      rw [hvec, hpr, ← Prod.smul_mk, map_smul, Pi.smul_apply, smul_neg]
    · have hvec : (fun j ↦ sobolevCast (by ring : s = (s - 1) + 1)
          ((r • up).1 j : TorusSobolev n s)) =
          r • (fun j ↦ sobolevCast (by ring : s = (s - 1) + 1) (up.1 j : TorusSobolev n s)) :=
        funext fun j ↦ map_smul _ _ _
      change (divOp n (s - 1)
          (fun j ↦ sobolevCast (by ring : s = (s - 1) + 1)
            ((r • up).1 j : TorusSobolev n s))).coeff ξ =
        (r • divOp n (s - 1)
          (fun j ↦ sobolevCast (by ring : s = (s - 1) + 1)
            (up.1 j : TorusSobolev n s))).coeff ξ
      rw [hvec, map_smul]
  cont := Continuous.prodMk
    (continuous_pi fun k ↦ Continuous.subtype_mk
      (Continuous.neg ((continuous_apply k).comp ((stokesOp n (s - 2) A).continuous.comp
        (Continuous.prodMk
          (continuous_pi fun j ↦ (sobolevCast (by ring : s = (s - 2) + 2)).continuous.comp
            (continuous_subtype_val.comp ((continuous_apply j).comp continuous_fst)))
          ((sobolevCast (by ring : s - 1 = (s - 2) + 1)).continuous.comp
            (continuous_subtype_val.comp continuous_snd)))))) _)
    (Continuous.subtype_mk ((divOp n (s - 1)).continuous.comp (continuous_pi fun j ↦
      (sobolevCast (by ring : s = (s - 1) + 1)).continuous.comp
        (continuous_subtype_val.comp ((continuous_apply j).comp continuous_fst)))) _)

@[simp] theorem stokesMeanZeroOp_apply_fst_coeff (n : ℕ) (s : ℝ) (A : ViscosityTensor n)
    (u : MeanZeroVecTorusSobolev n s) (p : MeanZeroTorusSobolev n (s - 1))
    (k : Fin n) (ξ : Fin n → ℤ) :
    (((stokesMeanZeroOp n s A (u, p)).1 k : TorusSobolev n (s - 2)).coeff ξ) =
      (-(stokesOp n (s - 2) A
        (fun j ↦ sobolevCast (by ring : s = (s - 2) + 2) (u j : TorusSobolev n s),
          sobolevCast (by ring : s - 1 = (s - 2) + 1)
            (p : TorusSobolev n (s - 1))) k)).coeff ξ := rfl

@[simp] theorem stokesMeanZeroOp_apply_snd_coeff (n : ℕ) (s : ℝ) (A : ViscosityTensor n)
    (u : MeanZeroVecTorusSobolev n s) (p : MeanZeroTorusSobolev n (s - 1)) (ξ : Fin n → ℤ) :
    (((stokesMeanZeroOp n s A (u, p)).2 : TorusSobolev n (s - 1)).coeff ξ) =
      (divOp n (s - 1)
        (fun j ↦ sobolevCast (by ring : s = (s - 1) + 1) (u j : TorusSobolev n s))).coeff ξ := rfl

/-- Characterization of `stokesMeanZeroOp n s A (u, p) = (f, g)` via `StokesSymbolSystem` at
nonzero modes under `IsSymmetric A`. -/
theorem stokesMeanZeroOp_eq_iff_symbol {n : ℕ} {A : ViscosityTensor n} (hA : IsSymmetric A)
    (s : ℝ) (u : MeanZeroVecTorusSobolev n s) (p : MeanZeroTorusSobolev n (s - 1))
    (f : MeanZeroVecTorusSobolev n (s - 2)) (g : MeanZeroTorusSobolev n (s - 1)) :
    stokesMeanZeroOp n s A (u, p) = (f, g) ↔
      ∀ {ξ : Fin n → ℤ}, ξ ≠ 0 →
        StokesSymbolSystem A ξ
          (fun j ↦ (u j : TorusSobolev n s).coeff ξ) ((p : TorusSobolev n (s - 1)).coeff ξ)
          (fun k ↦ (f k : TorusSobolev n (s - 2)).coeff ξ)
          ((g : TorusSobolev n (s - 1)).coeff ξ) := by
  refine ⟨fun h ξ _ ↦ (stokesSymbolSystem_def ..).2 ⟨fun k ↦ ?_, ?_⟩, fun hsym ↦ ?_⟩
  · simpa only [stokesMeanZeroOp_apply_fst_coeff, neg_stokesOp_coeff hA, sobolevCast_coeff] using
      congrArg (fun w : MeanZeroVecTorusSobolev n (s - 2) ↦ (w k : TorusSobolev n (s - 2)).coeff ξ)
        (congrArg Prod.fst h)
  · simpa only [stokesMeanZeroOp_apply_snd_coeff, divOp_coeff, sobolevCast_coeff] using
      congrArg (fun w : MeanZeroTorusSobolev n (s - 1) ↦ (w : TorusSobolev n (s - 1)).coeff ξ)
        (congrArg Prod.snd h)
  · refine Prod.ext (funext fun k ↦ Subtype.ext (TorusSobolev.ext_coeff fun ξ ↦ ?_))
      (Subtype.ext (TorusSobolev.ext_coeff fun ξ ↦ ?_))
    · by_cases hξ : ξ = 0
      · subst hξ; rw [mem_meanZeroSubmodule.1 ((stokesMeanZeroOp n s A (u, p)).1 k).2,
          mem_meanZeroSubmodule.1 (f k).2]
      · simpa only [stokesMeanZeroOp_apply_fst_coeff, neg_stokesOp_coeff hA, sobolevCast_coeff]
          using ((stokesSymbolSystem_def ..).1 (hsym hξ)).1 k
    · by_cases hξ : ξ = 0
      · subst hξ; rw [mem_meanZeroSubmodule.1 (stokesMeanZeroOp n s A (u, p)).2.2,
          mem_meanZeroSubmodule.1 g.2]
      · simpa only [stokesMeanZeroOp_apply_snd_coeff, divOp_coeff, sobolevCast_coeff] using
          ((stokesSymbolSystem_def ..).1 (hsym hξ)).2

private lemma intNormSq_pos_of_ne_zero' {n : ℕ} {ξ : Fin n → ℤ} (hξ : ξ ≠ 0) :
    0 < intNormSq ξ := by
  have h1 := half_besselWeight_sq_le_intNormSq hξ
  have h2 := besselWeight_pos (n := n) 1 ξ
  nlinarith

private lemma one_add_intNormSq_le_two_mul {n : ℕ} {ξ : Fin n → ℤ} (hξ : ξ ≠ 0) :
    1 + intNormSq ξ ≤ 2 * intNormSq ξ := by
  have h := half_besselWeight_sq_le_intNormSq hξ
  rw [besselWeight_sq, Real.rpow_one] at h
  linarith

private lemma sqrt_sq_add_bound {X a b : ℝ} (hX : 0 ≤ X) (h : Real.sqrt X ≤ a + b) :
    X ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  have h1 : Real.sqrt X ^ 2 ≤ (a + b) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [Real.sq_sqrt hX] at h1; nlinarith [sq_nonneg (a - b)]

private lemma bessel_sq_div_intNormSq_sq {n : ℕ} {ξ : Fin n → ℤ} (hξ : ξ ≠ 0) (r C : ℝ) :
    besselWeight r ξ ^ 2 * (C / ((2 * Real.pi) ^ 2 * intNormSq ξ)) ^ 2 ≤
      (C / (2 * Real.pi ^ 2)) ^ 2 * besselWeight (r - 2) ξ ^ 2 := by
  have hxi_pos : 0 < intNormSq ξ := intNormSq_pos_of_ne_zero' hξ
  have h1 := one_add_intNormSq_le_two_mul hξ
  have hsq : (1 + intNormSq ξ) ^ 2 ≤ (2 * intNormSq ξ) ^ 2 :=
    pow_le_pow_left₀ (by linarith [intNormSq_nonneg ξ]) h1 2
  have hbw : besselWeight r ξ ^ 2 = besselWeight (r - 2) ξ ^ 2 * (1 + intNormSq ξ) ^ 2 := by
    rw [besselWeight_sq, besselWeight_sq,
      show (1 + intNormSq ξ) ^ r = (1 + intNormSq ξ) ^ (r - 2) * (1 + intNormSq ξ) ^ 2 from by
        have hpos : 0 < 1 + intNormSq ξ := by linarith [intNormSq_nonneg ξ]
        rw [← Real.rpow_natCast (1 + intNormSq ξ) 2, ← Real.rpow_add hpos]
        congr 1; norm_num]
  rw [hbw, div_pow, mul_pow]
  have hmain : besselWeight (r - 2) ξ ^ 2 * (1 + intNormSq ξ) ^ 2 *
      (C ^ 2 / (((2 * Real.pi) ^ 2) ^ 2 * intNormSq ξ ^ 2)) ≤
      besselWeight (r - 2) ξ ^ 2 * (2 * intNormSq ξ) ^ 2 *
        (C ^ 2 / (((2 * Real.pi) ^ 2) ^ 2 * intNormSq ξ ^ 2)) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsq (sq_nonneg _)) (by positivity)
  refine hmain.trans_eq ?_
  field_simp [Real.pi_pos.ne', hxi_pos.ne']

private lemma bessel_sq_div_intNormSq {n : ℕ} {ξ : Fin n → ℤ} (hξ : ξ ≠ 0) (r C : ℝ) :
    besselWeight r ξ ^ 2 * (C / (2 * Real.pi * Real.sqrt (intNormSq ξ))) ^ 2 ≤
      (C / (Real.sqrt 2 * Real.pi)) ^ 2 * besselWeight (r - 1) ξ ^ 2 := by
  have hxi_pos : 0 < intNormSq ξ := intNormSq_pos_of_ne_zero' hξ
  have h1 := one_add_intNormSq_le_two_mul hξ
  have hbw : besselWeight r ξ ^ 2 = besselWeight (r - 1) ξ ^ 2 * (1 + intNormSq ξ) := by
    rw [besselWeight_sq, besselWeight_sq,
      show (1 + intNormSq ξ) ^ r = (1 + intNormSq ξ) ^ (r - 1) * (1 + intNormSq ξ) from by
        have hpos : 0 < 1 + intNormSq ξ := by linarith [intNormSq_nonneg ξ]
        calc
          (1 + intNormSq ξ) ^ r
            = (1 + intNormSq ξ) ^ ((r - 1) + 1) := by congr 1; ring
          _ = (1 + intNormSq ξ) ^ (r - 1) * (1 + intNormSq ξ) ^ (1 : ℝ) := Real.rpow_add hpos _ _
          _ = (1 + intNormSq ξ) ^ (r - 1) * (1 + intNormSq ξ) := by rw [Real.rpow_one]]
  rw [hbw, div_pow, mul_pow, mul_pow, Real.sq_sqrt hxi_pos.le]
  have hmain : besselWeight (r - 1) ξ ^ 2 * (1 + intNormSq ξ) *
      (C ^ 2 / ((2 : ℝ) ^ 2 * Real.pi ^ 2 * intNormSq ξ)) ≤
      besselWeight (r - 1) ξ ^ 2 * (2 * intNormSq ξ) *
        (C ^ 2 / ((2 : ℝ) ^ 2 * Real.pi ^ 2 * intNormSq ξ)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)) (by positivity)
  refine hmain.trans_eq ?_
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
  field_simp [Real.pi_pos.ne', hxi_pos.ne']

private lemma bessel_sq_comb_of_sqrt_bound {n : ℕ} {ξ : Fin n → ℤ} (hξ : ξ ≠ 0)
    (r c1 c2 X S G : ℝ) (hX : 0 ≤ X) (hS : 0 ≤ S)
    (h : Real.sqrt X ≤ c1 * (Real.sqrt S / ((2 * Real.pi) ^ 2 * intNormSq ξ)) +
      c2 * (G / (2 * Real.pi * Real.sqrt (intNormSq ξ)))) :
    besselWeight r ξ ^ 2 * X ≤
      2 * (c1 / (2 * Real.pi ^ 2)) ^ 2 * (besselWeight (r - 2) ξ ^ 2 * S) +
        2 * (c2 / (Real.sqrt 2 * Real.pi)) ^ 2 * (besselWeight (r - 1) ξ ^ 2 * G ^ 2) := by
  have ha' : besselWeight r ξ ^ 2 * (c1 * (Real.sqrt S / ((2 * Real.pi) ^ 2 * intNormSq ξ))) ^ 2 ≤
      (c1 / (2 * Real.pi ^ 2)) ^ 2 * (besselWeight (r - 2) ξ ^ 2 * S) := by
    have h0 := bessel_sq_div_intNormSq_sq hξ r (c1 * Real.sqrt S)
    have hL : besselWeight r ξ ^ 2 * (c1 * Real.sqrt S / ((2 * Real.pi) ^ 2 * intNormSq ξ)) ^ 2 =
        besselWeight r ξ ^ 2 * (c1 * (Real.sqrt S / ((2 * Real.pi) ^ 2 * intNormSq ξ))) ^ 2 := by
      ring
    have hR : (c1 * Real.sqrt S / (2 * Real.pi ^ 2)) ^ 2 * besselWeight (r - 2) ξ ^ 2 =
        (c1 / (2 * Real.pi ^ 2)) ^ 2 * (besselWeight (r - 2) ξ ^ 2 * S) := by
      rw [div_pow, mul_pow, Real.sq_sqrt hS]; ring
    rw [hL, hR] at h0
    exact h0
  have hb' : besselWeight r ξ ^ 2 * (c2 * (G / (2 * Real.pi * Real.sqrt (intNormSq ξ)))) ^ 2 ≤
      (c2 / (Real.sqrt 2 * Real.pi)) ^ 2 * (besselWeight (r - 1) ξ ^ 2 * G ^ 2) := by
    have h0 := bessel_sq_div_intNormSq hξ r (c2 * G)
    have hL : besselWeight r ξ ^ 2 * (c2 * G / (2 * Real.pi * Real.sqrt (intNormSq ξ))) ^ 2 =
        besselWeight r ξ ^ 2 * (c2 * (G / (2 * Real.pi * Real.sqrt (intNormSq ξ)))) ^ 2 := by
      ring
    have hR : (c2 * G / (Real.sqrt 2 * Real.pi)) ^ 2 * besselWeight (r - 1) ξ ^ 2 =
        (c2 / (Real.sqrt 2 * Real.pi)) ^ 2 * (besselWeight (r - 1) ξ ^ 2 * G ^ 2) := by
      ring
    rw [hL, hR] at h0
    exact h0
  have hmul := mul_le_mul_of_nonneg_left (sqrt_sq_add_bound hX h) (sq_nonneg (besselWeight r ξ))
  linarith

private lemma stokes_modal_u_bound {n : ℕ} {A : ViscosityTensor n} {C_A : ℝ}
    (hA : IsSymmetric A) (hEll : IsRelaxedElliptic A C_A) (s : ℝ)
    (f : MeanZeroVecTorusSobolev n (s - 2)) (g : MeanZeroTorusSobolev n (s - 1)) (ξ : Fin n → ℤ) :
    besselWeight s ξ ^ 2 *
        ∑ j : Fin n, ‖if hξ : ξ = 0 then (0 : ℂ) else stokesSymbolSolU A hA hEll hξ
          (fun k ↦ (f k : TorusSobolev n (s - 2)).coeff ξ)
          ((g : TorusSobolev n (s - 1)).coeff ξ) j‖ ^ 2 ≤
      2 * (2 * C_A / (2 * Real.pi ^ 2)) ^ 2 *
          (∑ k : Fin n,
            besselWeight (s - 2) ξ ^ 2 * ‖(f k : TorusSobolev n (s - 2)).coeff ξ‖ ^ 2) +
        2 * ((1 + 2 * C_A * (n : ℝ) ^ 2 * tensorNorm A) / (Real.sqrt 2 * Real.pi)) ^ 2 *
          (besselWeight (s - 1) ξ ^ 2 * ‖(g : TorusSobolev n (s - 1)).coeff ξ‖ ^ 2) := by
  by_cases hξ : ξ = 0
  · subst hξ; simp only [dite_true, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero,
      MulZeroClass.mul_zero]; positivity
  · simp only [hξ, ↓reduceDIte]
    simpa only [Finset.mul_sum] using bessel_sq_comb_of_sqrt_bound hξ s (2 * C_A)
      (1 + 2 * C_A * (n : ℝ) ^ 2 * tensorNorm A) _ _ _ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (norm_stokesSymbolSolU_le hA hEll hξ _ _)

private lemma stokes_modal_p_bound {n : ℕ} {A : ViscosityTensor n} {C_A : ℝ}
    (hA : IsSymmetric A) (hEll : IsRelaxedElliptic A C_A) (s : ℝ)
    (f : MeanZeroVecTorusSobolev n (s - 2)) (g : MeanZeroTorusSobolev n (s - 1)) (ξ : Fin n → ℤ) :
    besselWeight (s - 1) ξ ^ 2 *
        ‖if hξ : ξ = 0 then (0 : ℂ) else stokesSymbolSolP A hA hEll hξ
          (fun k ↦ (f k : TorusSobolev n (s - 2)).coeff ξ)
          ((g : TorusSobolev n (s - 1)).coeff ξ)‖ ^ 2 ≤
      2 * ((1 + 2 * C_A * (n : ℝ) ^ 2 * tensorNorm A) / (Real.sqrt 2 * Real.pi)) ^ 2 *
          (∑ k : Fin n,
            besselWeight (s - 2) ξ ^ 2 * ‖(f k : TorusSobolev n (s - 2)).coeff ξ‖ ^ 2) +
        2 * ((n : ℝ) ^ 2 * tensorNorm A * (1 + 2 * C_A * (n : ℝ) ^ 2 * tensorNorm A)) ^ 2 *
          (besselWeight (s - 1) ξ ^ 2 * ‖(g : TorusSobolev n (s - 1)).coeff ξ‖ ^ 2) := by
  by_cases hξ : ξ = 0
  · subst hξ; simp only [dite_true, norm_zero, zero_pow two_ne_zero, MulZeroClass.mul_zero]
    positivity
  · simp only [hξ, ↓reduceDIte]
    set F2 := ∑ k : Fin n, ‖(f k : TorusSobolev n (s - 2)).coeff ξ‖ ^ 2
    have hP_le : Real.sqrt (‖stokesSymbolSolP A hA hEll hξ
        (fun k ↦ (f k : TorusSobolev n (s - 2)).coeff ξ)
        ((g : TorusSobolev n (s - 1)).coeff ξ)‖ ^ 2) ≤
        (1 + 2 * C_A * (n : ℝ) ^ 2 * tensorNorm A) *
          (Real.sqrt F2 / (2 * Real.pi * Real.sqrt (intNormSq ξ))) +
        ((n : ℝ) ^ 2 * tensorNorm A * (1 + 2 * C_A * (n : ℝ) ^ 2 * tensorNorm A)) *
          ‖(g : TorusSobolev n (s - 1)).coeff ξ‖ := by
      rw [Real.sqrt_sq (norm_nonneg _)]
      exact norm_stokesSymbolSolP_le hA hEll hξ _ _
    have hP_sq := sqrt_sq_add_bound (sq_nonneg _) hP_le
    have ha' : besselWeight (s - 1) ξ ^ 2 * ((1 + 2 * C_A * (n : ℝ) ^ 2 * tensorNorm A) *
        (Real.sqrt F2 / (2 * Real.pi * Real.sqrt (intNormSq ξ)))) ^ 2 ≤
        ((1 + 2 * C_A * (n : ℝ) ^ 2 * tensorNorm A) / (Real.sqrt 2 * Real.pi)) ^ 2 *
          (∑ k : Fin n,
            besselWeight (s - 2) ξ ^ 2 * ‖(f k : TorusSobolev n (s - 2)).coeff ξ‖ ^ 2) := by
      have h0 := bessel_sq_div_intNormSq hξ (s - 1)
        ((1 + 2 * C_A * (n : ℝ) ^ 2 * tensorNorm A) * Real.sqrt F2)
      have hL : besselWeight (s - 1) ξ ^ 2 * ((1 + 2 * C_A * (n : ℝ) ^ 2 * tensorNorm A) *
          Real.sqrt F2 / (2 * Real.pi * Real.sqrt (intNormSq ξ))) ^ 2 =
          besselWeight (s - 1) ξ ^ 2 * ((1 + 2 * C_A * (n : ℝ) ^ 2 * tensorNorm A) *
            (Real.sqrt F2 / (2 * Real.pi * Real.sqrt (intNormSq ξ)))) ^ 2 := by ring
      have hF : F2 * besselWeight (s - 2) ξ ^ 2 =
          ∑ k : Fin n,
            besselWeight (s - 2) ξ ^ 2 * ‖(f k : TorusSobolev n (s - 2)).coeff ξ‖ ^ 2 := by
        dsimp only [F2]; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ _root_.mul_comm _ _
      have hR : ((1 + 2 * C_A * (n : ℝ) ^ 2 * tensorNorm A) * Real.sqrt F2 /
          (Real.sqrt 2 * Real.pi)) ^ 2 * besselWeight (s - 1 - 1) ξ ^ 2 =
          ((1 + 2 * C_A * (n : ℝ) ^ 2 * tensorNorm A) / (Real.sqrt 2 * Real.pi)) ^ 2 *
            (∑ k : Fin n,
              besselWeight (s - 2) ξ ^ 2 * ‖(f k : TorusSobolev n (s - 2)).coeff ξ‖ ^ 2) := by
        rw [show s - 1 - 1 = s - 2 by ring, div_pow, mul_pow,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), ← hF]
        ring
      rw [hL, hR] at h0
      exact h0
    have hmul := mul_le_mul_of_nonneg_left hP_sq (sq_nonneg (besselWeight (s - 1) ξ))
    linarith

private lemma hasSum_bessel_vec {n : ℕ} (r : ℝ) (v : MeanZeroVecTorusSobolev n r) :
    HasSum (fun ξ : Fin n → ℤ ↦
        ∑ k : Fin n, besselWeight r ξ ^ 2 * ‖(v k : TorusSobolev n r).coeff ξ‖ ^ 2)
      (∑ k : Fin n, ‖(v k : TorusSobolev n r)‖ ^ 2) :=
  (hasSum_sum fun k _ ↦ hasSum_norm_sq (v k : TorusSobolev n r)).congr_fun fun ξ ↦
    Finset.sum_congr rfl fun k _ ↦ by rw [besselWeight_sq]

private lemma hasSum_bessel_scalar {n : ℕ} (r : ℝ) (w : MeanZeroTorusSobolev n r) :
    HasSum (fun ξ : Fin n → ℤ ↦ besselWeight r ξ ^ 2 * ‖(w : TorusSobolev n r).coeff ξ‖ ^ 2)
      (‖(w : TorusSobolev n r)‖ ^ 2) :=
  (hasSum_norm_sq (w : TorusSobolev n r)).congr_fun fun ξ ↦ by rw [besselWeight_sq]

private lemma stokes_rhs_summable {n : ℕ} (s c_f c_g : ℝ)
    (f : MeanZeroVecTorusSobolev n (s - 2)) (g : MeanZeroTorusSobolev n (s - 1)) :
    Summable (fun ξ : Fin n → ℤ ↦
      c_f * (∑ k : Fin n,
          besselWeight (s - 2) ξ ^ 2 * ‖(f k : TorusSobolev n (s - 2)).coeff ξ‖ ^ 2) +
      c_g * (besselWeight (s - 1) ξ ^ 2 * ‖(g : TorusSobolev n (s - 1)).coeff ξ‖ ^ 2)) :=
  ((hasSum_bessel_vec (s - 2) f).summable.mul_left c_f).add
    ((hasSum_bessel_scalar (s - 1) g).summable.mul_left c_g)

private noncomputable def ofBesselSummable {n : ℕ} (r : ℝ) (coeffFn : (Fin n → ℤ) → ℂ)
    (hsum : Summable (fun ξ : Fin n → ℤ ↦ besselWeight r ξ ^ 2 * ‖coeffFn ξ‖ ^ 2))
    (hconj : ∀ ξ : Fin n → ℤ, coeffFn (-ξ) = star (coeffFn ξ)) (h0 : coeffFn 0 = 0) :
    MeanZeroTorusSobolev n r :=
  have hmem_box : Memℓp (fun ξ : Fin n → ℤ ↦ normWeight (unitBox n) r ξ • coeffFn ξ) 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    refine (hsum.mul_left (torusUpperConst r ^ 2)).of_nonneg_of_le
      (fun _ ↦ by positivity) fun ξ ↦ ?_
    have hnw := (normWeight_unitBox_bounds (n := n) r ξ).2
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul,
      Real.norm_of_nonneg (normWeight_nonneg _ _ _), mul_pow]
    have hsq := pow_le_pow_left₀ (normWeight_nonneg _ _ _) hnw 2
    nlinarith [sq_nonneg ‖coeffFn ξ‖]
  ⟨{ toBox := ⟨coeffFn, hmem_box⟩, conj_coeff := hconj }, mem_meanZeroSubmodule.2 h0⟩

private noncomputable def stokesSolveU {n : ℕ} {A : ViscosityTensor n} {C_A : ℝ}
    (hA : IsSymmetric A) (hEll : IsRelaxedElliptic A C_A) (s : ℝ)
    (f : MeanZeroVecTorusSobolev n (s - 2)) (g : MeanZeroTorusSobolev n (s - 1)) :
    MeanZeroVecTorusSobolev n s := fun j ↦
  let coeffFn : (Fin n → ℤ) → ℂ := fun ξ ↦ if hξ : ξ = 0 then 0 else stokesSymbolSolU A hA hEll hξ
    (fun k ↦ (f k : TorusSobolev n (s - 2)).coeff ξ) ((g : TorusSobolev n (s - 1)).coeff ξ) j
  ofBesselSummable s coeffFn
    ((stokes_rhs_summable s _ _ f g).of_nonneg_of_le (fun _ ↦ by positivity)
      fun ξ ↦ (mul_le_mul_of_nonneg_left (Finset.single_le_sum
        (fun i _ ↦ sq_nonneg ‖(if hξ : ξ = 0 then (0 : ℂ) else stokesSymbolSolU A hA hEll hξ
          (fun k ↦ (f k : TorusSobolev n (s - 2)).coeff ξ)
          ((g : TorusSobolev n (s - 1)).coeff ξ) i)‖) (Finset.mem_univ j))
        (sq_nonneg _)).trans (stokes_modal_u_bound hA hEll s f g ξ))
    (fun ξ ↦ by
      by_cases hξ : ξ = 0
      · subst hξ; simp [coeffFn]
      · have hneg : -ξ ≠ 0 := neg_ne_zero.2 hξ
        simp only [coeffFn, hneg, hξ, ↓reduceDIte]
        have hfc : ∀ k : Fin n, (f k : TorusSobolev n (s - 2)).coeff (-ξ) =
            star ((f k : TorusSobolev n (s - 2)).coeff ξ) :=
          fun k ↦ (f k : TorusSobolev n (s - 2)).conj_coeff ξ
        have hgc : (g : TorusSobolev n (s - 1)).coeff (-ξ) =
            star ((g : TorusSobolev n (s - 1)).coeff ξ) :=
          (g : TorusSobolev n (s - 1)).conj_coeff ξ
        simp_rw [hfc, hgc]
        exact congrFun (stokesSymbolSolU_conj hA hEll hξ
          (fun k ↦ (f k : TorusSobolev n (s - 2)).coeff ξ)
          ((g : TorusSobolev n (s - 1)).coeff ξ)) j)
    (by simp [coeffFn])

private noncomputable def stokesSolveP {n : ℕ} {A : ViscosityTensor n} {C_A : ℝ}
    (hA : IsSymmetric A) (hEll : IsRelaxedElliptic A C_A) (s : ℝ)
    (f : MeanZeroVecTorusSobolev n (s - 2)) (g : MeanZeroTorusSobolev n (s - 1)) :
    MeanZeroTorusSobolev n (s - 1) :=
  let coeffFn : (Fin n → ℤ) → ℂ := fun ξ ↦ if hξ : ξ = 0 then 0 else stokesSymbolSolP A hA hEll hξ
    (fun k ↦ (f k : TorusSobolev n (s - 2)).coeff ξ) ((g : TorusSobolev n (s - 1)).coeff ξ)
  ofBesselSummable (s - 1) coeffFn ((stokes_rhs_summable s _ _ f g).of_nonneg_of_le
    (fun _ ↦ by positivity) fun ξ ↦ stokes_modal_p_bound hA hEll s f g ξ)
    (fun ξ ↦ by
      by_cases hξ : ξ = 0
      · subst hξ; simp [coeffFn]
      · have hneg : -ξ ≠ 0 := neg_ne_zero.2 hξ
        simp only [coeffFn, hneg, hξ, ↓reduceDIte]
        have hfc : ∀ k : Fin n, (f k : TorusSobolev n (s - 2)).coeff (-ξ) =
            star ((f k : TorusSobolev n (s - 2)).coeff ξ) :=
          fun k ↦ (f k : TorusSobolev n (s - 2)).conj_coeff ξ
        have hgc : (g : TorusSobolev n (s - 1)).coeff (-ξ) =
            star ((g : TorusSobolev n (s - 1)).coeff ξ) :=
          (g : TorusSobolev n (s - 1)).conj_coeff ξ
        simp_rw [hfc, hgc]
        exact stokesSymbolSolP_conj hA hEll hξ
          (fun k ↦ (f k : TorusSobolev n (s - 2)).coeff ξ)
          ((g : TorusSobolev n (s - 1)).coeff ξ))
    (by simp [coeffFn])

private lemma stokesSolveU_coeff {n : ℕ} {A : ViscosityTensor n} {C_A : ℝ}
    (hA : IsSymmetric A) (hEll : IsRelaxedElliptic A C_A) (s : ℝ)
    (f : MeanZeroVecTorusSobolev n (s - 2)) (g : MeanZeroTorusSobolev n (s - 1))
    (j : Fin n) (ξ : Fin n → ℤ) :
    (stokesSolveU hA hEll s f g j : TorusSobolev n s).coeff ξ =
      if hξ : ξ = 0 then 0 else stokesSymbolSolU A hA hEll hξ
        (fun k ↦ (f k : TorusSobolev n (s - 2)).coeff ξ)
        ((g : TorusSobolev n (s - 1)).coeff ξ) j := rfl

private lemma stokesSolveP_coeff {n : ℕ} {A : ViscosityTensor n} {C_A : ℝ}
    (hA : IsSymmetric A) (hEll : IsRelaxedElliptic A C_A) (s : ℝ)
    (f : MeanZeroVecTorusSobolev n (s - 2)) (g : MeanZeroTorusSobolev n (s - 1)) (ξ : Fin n → ℤ) :
    (stokesSolveP hA hEll s f g : TorusSobolev n (s - 1)).coeff ξ =
      if hξ : ξ = 0 then 0 else stokesSymbolSolP A hA hEll hξ
        (fun k ↦ (f k : TorusSobolev n (s - 2)).coeff ξ)
        ((g : TorusSobolev n (s - 1)).coeff ξ) := rfl

private lemma stokesSolve_spec {n : ℕ} {A : ViscosityTensor n} {C_A : ℝ}
    (hA : IsSymmetric A) (hEll : IsRelaxedElliptic A C_A) (s : ℝ)
    (f : MeanZeroVecTorusSobolev n (s - 2)) (g : MeanZeroTorusSobolev n (s - 1)) :
    stokesMeanZeroOp n s A (stokesSolveU hA hEll s f g, stokesSolveP hA hEll s f g) = (f, g) := by
  rw [stokesMeanZeroOp_eq_iff_symbol hA]; intro ξ hξ
  simpa [stokesSolveU_coeff, stokesSolveP_coeff, hξ] using
    stokesSymbolSystem_sol hA hEll hξ _ _

private lemma eq_stokesSolve {n : ℕ} {A : ViscosityTensor n} {C_A : ℝ}
    (hA : IsSymmetric A) (hEll : IsRelaxedElliptic A C_A) (s : ℝ)
    {u : MeanZeroVecTorusSobolev n s} {p : MeanZeroTorusSobolev n (s - 1)}
    {f : MeanZeroVecTorusSobolev n (s - 2)} {g : MeanZeroTorusSobolev n (s - 1)}
    (heq : stokesMeanZeroOp n s A (u, p) = (f, g)) :
    (u, p) = (stokesSolveU hA hEll s f g, stokesSolveP hA hEll s f g) := by
  have hsym {ξ : Fin n → ℤ} (hξ : ξ ≠ 0) :=
    (stokesMeanZeroOp_eq_iff_symbol hA s u p f g).1 heq hξ
  refine Prod.ext (funext fun j ↦ Subtype.ext (TorusSobolev.ext_coeff fun ξ ↦ ?_))
    (Subtype.ext (TorusSobolev.ext_coeff fun ξ ↦ ?_))
  · by_cases hξ : ξ = 0
    · subst hξ; rw [mem_meanZeroSubmodule.1 (u j).2,
        mem_meanZeroSubmodule.1 (stokesSolveU hA hEll s f g j).2]
    · simpa [stokesSolveU_coeff, hξ] using
        congrFun (stokesSymbolSystem_unique hA hEll hξ (hsym hξ)).1 j
  · by_cases hξ : ξ = 0
    · subst hξ; rw [mem_meanZeroSubmodule.1 p.2,
        mem_meanZeroSubmodule.1 (stokesSolveP hA hEll s f g).2]
    · simpa [stokesSolveP_coeff, hξ] using
        (stokesSymbolSystem_unique hA hEll hξ (hsym hξ)).2

/-- **Theorem 1(i) — Existence and uniqueness (``, `\eqref{eq:mik30}`)**:
under `IsSymmetric A` and `IsRelaxedElliptic A C_A`, for every
`(f, g) ∈ \dot{\mathbf{H}}^{s-2}_# × \dot{H}^{s-1}_#` there exists a unique solution
`(u, p) ∈ \dot{\mathbf{H}}^s_# × \dot{H}^{s-1}_#` to `(-ℒ(u, p), div u) = (f, g)`, given
mode-by-mode by `stokesSymbolSolU` and `stokesSymbolSolP` at `ξ ≠ 0` and zero at `ξ = 0`. -/
theorem stokes_exists_unique {n : ℕ} {A : ViscosityTensor n} {C_A : ℝ}
    (hA : IsSymmetric A) (hEll : IsRelaxedElliptic A C_A) (s : ℝ)
    (f : MeanZeroVecTorusSobolev n (s - 2)) (g : MeanZeroTorusSobolev n (s - 1)) :
    ∃! up : MeanZeroVecTorusSobolev n s × MeanZeroTorusSobolev n (s - 1),
      stokesMeanZeroOp n s A up = (f, g) ∧
      (∀ (j : Fin n) (ξ : Fin n → ℤ),
        (up.1 j : TorusSobolev n s).coeff ξ = if hξ : ξ = 0 then 0 else
          stokesSymbolSolU A hA hEll hξ (fun k ↦ (f k : TorusSobolev n (s - 2)).coeff ξ)
            ((g : TorusSobolev n (s - 1)).coeff ξ) j) ∧
      (∀ ξ : Fin n → ℤ,
        (up.2 : TorusSobolev n (s - 1)).coeff ξ = if hξ : ξ = 0 then 0 else
          stokesSymbolSolP A hA hEll hξ (fun k ↦ (f k : TorusSobolev n (s - 2)).coeff ξ)
            ((g : TorusSobolev n (s - 1)).coeff ξ)) :=
  ⟨(stokesSolveU hA hEll s f g, stokesSolveP hA hEll s f g),
    ⟨stokesSolve_spec hA hEll s f g, fun _ _ ↦ stokesSolveU_coeff ..,
      fun _ ↦ stokesSolveP_coeff ..⟩,
    fun _ h ↦ eq_stokesSolve hA hEll s h.1⟩

private lemma sqrt_two_sq_comb {X c1 c2 F G : ℝ} (_hX : 0 ≤ X)
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (h : X ≤ 2 * c1 ^ 2 * F ^ 2 + 2 * c2 ^ 2 * G ^ 2) :
    Real.sqrt X ≤ Real.sqrt 2 * (c1 + c2) * (F + G) := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, h.trans ?_⟩
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  have hdiff : 2 * (c1 + c2) ^ 2 * (F + G) ^ 2 - (2 * c1 ^ 2 * F ^ 2 + 2 * c2 ^ 2 * G ^ 2) =
      2 * c1 ^ 2 * (2 * F * G + G ^ 2) + 4 * c1 * c2 * (F + G) ^ 2 +
        2 * c2 ^ 2 * (F ^ 2 + 2 * F * G) := by ring
  have hnn : 0 ≤ 2 * c1 ^ 2 * (2 * F * G + G ^ 2) + 4 * c1 * c2 * (F + G) ^ 2 +
      2 * c2 ^ 2 * (F ^ 2 + 2 * F * G) := by positivity
  linarith

/-- **Theorem 1(i) — A priori estimate in componentwise `L²` Sobolev norms (`\eqref{eq:mik31}`)**:
there exists `C > 0` depending only on `C_A`, `tensorNorm A`, and `n` such that every solution
to `stokesMeanZeroOp n s A (u, p) = (f, g)` satisfies
`√(∑_j ‖u_j‖_{H^s}^2) + ‖p‖_{H^{s-1}} ≤ C * (√(∑_k ‖f_k‖_{H^{s-2}}^2) + ‖g‖_{H^{s-1}})`. -/
theorem stokes_apriori_l2_bound {n : ℕ} {A : ViscosityTensor n} {C_A : ℝ}
    (hA : IsSymmetric A) (hEll : IsRelaxedElliptic A C_A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℝ)
      (u : MeanZeroVecTorusSobolev n s) (p : MeanZeroTorusSobolev n (s - 1))
      (f : MeanZeroVecTorusSobolev n (s - 2)) (g : MeanZeroTorusSobolev n (s - 1)),
      stokesMeanZeroOp n s A (u, p) = (f, g) →
        Real.sqrt (∑ j : Fin n, ‖(u j : TorusSobolev n s)‖ ^ 2) +
            ‖(p : TorusSobolev n (s - 1))‖ ≤
          C * (Real.sqrt (∑ k : Fin n, ‖(f k : TorusSobolev n (s - 2))‖ ^ 2) +
            ‖(g : TorusSobolev n (s - 1))‖) := by
  have hCA : 0 < C_A := hEll.pos; have hA_nn := tensorNorm_nonneg A
  let c1 := 2 * C_A / (2 * Real.pi ^ 2)
  let c2 := (1 + 2 * C_A * (n : ℝ) ^ 2 * tensorNorm A) / (Real.sqrt 2 * Real.pi)
  let c3 := (n : ℝ) ^ 2 * tensorNorm A * (1 + 2 * C_A * (n : ℝ) ^ 2 * tensorNorm A)
  refine ⟨Real.sqrt 2 * (c1 + c2) + Real.sqrt 2 * (c2 + c3) + 1, by positivity, ?_⟩
  intro s u p f g heq
  have hup := eq_stokesSolve hA hEll s heq
  have hu_eq : u = stokesSolveU hA hEll s f g := congrArg Prod.fst hup
  have hp_eq : p = stokesSolveP hA hEll s f g := congrArg Prod.snd hup
  have hu_sq : ∑ j : Fin n, ‖(u j : TorusSobolev n s)‖ ^ 2 ≤
      2 * c1 ^ 2 * (∑ k : Fin n, ‖(f k : TorusSobolev n (s - 2))‖ ^ 2) +
        2 * c2 ^ 2 * ‖(g : TorusSobolev n (s - 1))‖ ^ 2 := by
    refine hasSum_le (fun ξ ↦ ?_)
      (hasSum_bessel_vec s u)
      (((hasSum_bessel_vec (s - 2) f).mul_left (2 * c1 ^ 2)).add
        ((hasSum_bessel_scalar (s - 1) g).mul_left (2 * c2 ^ 2)))
    simp_rw [show ∀ j : Fin n, (u j : TorusSobolev n s).coeff ξ = if hξ : ξ = 0 then 0 else
      stokesSymbolSolU A hA hEll hξ (fun k ↦ (f k : TorusSobolev n (s - 2)).coeff ξ)
        ((g : TorusSobolev n (s - 1)).coeff ξ) j from fun j ↦ by
      rw [hu_eq]; exact stokesSolveU_coeff ..]
    have hmod := stokes_modal_u_bound hA hEll s f g ξ
    rwa [Finset.mul_sum] at hmod
  have hp_sq : ‖(p : TorusSobolev n (s - 1))‖ ^ 2 ≤
      2 * c2 ^ 2 * (∑ k : Fin n, ‖(f k : TorusSobolev n (s - 2))‖ ^ 2) +
        2 * c3 ^ 2 * ‖(g : TorusSobolev n (s - 1))‖ ^ 2 := by
    refine hasSum_le (fun ξ ↦ ?_) (hasSum_bessel_scalar (s - 1) p)
      (((hasSum_bessel_vec (s - 2) f).mul_left (2 * c2 ^ 2)).add
        ((hasSum_bessel_scalar (s - 1) g).mul_left (2 * c3 ^ 2)))
    rw [show (p : TorusSobolev n (s - 1)).coeff ξ = if hξ : ξ = 0 then 0 else
      stokesSymbolSolP A hA hEll hξ (fun k ↦ (f k : TorusSobolev n (s - 2)).coeff ξ)
        ((g : TorusSobolev n (s - 1)).coeff ξ) from by
      rw [hp_eq]; exact stokesSolveP_coeff ..]
    exact stokes_modal_p_bound hA hEll s f g ξ
  set Fnorm := Real.sqrt (∑ k : Fin n, ‖(f k : TorusSobolev n (s - 2))‖ ^ 2)
  set Gnorm := ‖(g : TorusSobolev n (s - 1))‖
  have hF_sq : Fnorm ^ 2 = ∑ k : Fin n, ‖(f k : TorusSobolev n (s - 2))‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hu_lin := sqrt_two_sq_comb (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (by positivity : 0 ≤ c1) (by positivity : 0 ≤ c2) (Real.sqrt_nonneg _) (norm_nonneg _)
    (hF_sq ▸ hu_sq)
  have hp_lin : ‖(p : TorusSobolev n (s - 1))‖ ≤ Real.sqrt 2 * (c2 + c3) * (Fnorm + Gnorm) := by
    have h1 := sqrt_two_sq_comb (sq_nonneg ‖(p : TorusSobolev n (s - 1))‖)
      (by positivity : 0 ≤ c2) (by positivity : 0 ≤ c3) (Real.sqrt_nonneg _) (norm_nonneg _)
      (hF_sq ▸ hp_sq)
    rwa [Real.sqrt_sq (norm_nonneg _)] at h1
  have hfg_nn : 0 ≤ Fnorm + Gnorm := by positivity
  nlinarith

/-- **Theorem 1(i) — A priori estimate `\eqref{eq:mik31}`** in product Sobolev norms:
`‖u‖ + ‖p‖ ≤ C * (‖f‖ + ‖g‖)`. -/
theorem stokes_apriori_bound {n : ℕ} {A : ViscosityTensor n} {C_A : ℝ}
    (hA : IsSymmetric A) (hEll : IsRelaxedElliptic A C_A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℝ)
      (u : MeanZeroVecTorusSobolev n s) (p : MeanZeroTorusSobolev n (s - 1))
      (f : MeanZeroVecTorusSobolev n (s - 2)) (g : MeanZeroTorusSobolev n (s - 1)),
      stokesMeanZeroOp n s A (u, p) = (f, g) → ‖u‖ + ‖p‖ ≤ C * (‖f‖ + ‖g‖) := by
  obtain ⟨C₀, hC₀, hbound⟩ := stokes_apriori_l2_bound hA hEll
  refine ⟨C₀ * (Real.sqrt (n : ℝ) + 1), by positivity, fun s u p f g heq ↦ ?_⟩
  have hl2 := hbound s u p f g heq; have hu_le := pi_norm_le_sqrt_sum_sq u
  have hf_le := sqrt_sum_sq_le_sqrt_mul_pi_norm f
  have h2 : Real.sqrt (∑ k : Fin n, ‖(f k : TorusSobolev n (s - 2))‖ ^ 2) +
      ‖(g : TorusSobolev n (s - 1))‖ ≤ (Real.sqrt (n : ℝ) + 1) * (‖f‖ + ‖g‖) := by
    change Real.sqrt (∑ k : Fin n, ‖(f k : TorusSobolev n (s - 2))‖ ^ 2) + ‖g‖ ≤
      (Real.sqrt (n : ℝ) + 1) * (‖f‖ + ‖g‖)
    nlinarith [norm_nonneg f, norm_nonneg g, Real.sqrt_nonneg (n : ℝ)]
  have hp_norm : ‖p‖ = ‖(p : TorusSobolev n (s - 1))‖ := Submodule.norm_coe p
  have h1 : ‖u‖ + ‖p‖ ≤ C₀ * (Real.sqrt (∑ k : Fin n, ‖(f k : TorusSobolev n (s - 2))‖ ^ 2) +
      ‖(g : TorusSobolev n (s - 1))‖) := by
    rw [hp_norm]; linarith
  exact h1.trans ((mul_le_mul_of_nonneg_left h2 hC₀.le).trans_eq (_root_.mul_assoc _ _ _).symm)

/-- **Theorem 1(i) — Continuous linear isomorphism (``)**:
`stokesMeanZeroOp n s A` is a topological linear isomorphism
`\dot{\mathbf{H}}^s_# × \dot{H}^{s-1}_# ≃L[ℝ] \dot{\mathbf{H}}^{s-2}_# × \dot{H}^{s-1}_#`
under `IsSymmetric A` and `IsRelaxedElliptic A C_A`. -/
noncomputable def stokesEquiv {n : ℕ} {A : ViscosityTensor n} {C_A : ℝ}
    (hA : IsSymmetric A) (hEll : IsRelaxedElliptic A C_A) (s : ℝ) :
    (MeanZeroVecTorusSobolev n s × MeanZeroTorusSobolev n (s - 1)) ≃L[ℝ]
      MeanZeroVecTorusSobolev n (s - 2) × MeanZeroTorusSobolev n (s - 1) :=
  let invFun :
      MeanZeroVecTorusSobolev n (s - 2) × MeanZeroTorusSobolev n (s - 1) →
        MeanZeroVecTorusSobolev n s × MeanZeroTorusSobolev n (s - 1) :=
    fun fg ↦ (stokesSolveU hA hEll s fg.1 fg.2, stokesSolveP hA hEll s fg.1 fg.2)
  have hleft : ∀ up, invFun (stokesMeanZeroOp n s A up) = up :=
    fun _ ↦ (eq_stokesSolve hA hEll s rfl).symm
  have hright : ∀ fg, stokesMeanZeroOp n s A (invFun fg) = fg :=
    fun fg ↦ stokesSolve_spec hA hEll s fg.1 fg.2
  let invCLM :
      MeanZeroVecTorusSobolev n (s - 2) × MeanZeroTorusSobolev n (s - 1) →L[ℝ]
        MeanZeroVecTorusSobolev n s × MeanZeroTorusSobolev n (s - 1) :=
    LinearMap.mkContinuous
      { toFun := invFun
        map_add' := fun x y ↦ by rw [← hleft (invFun x + invFun y), map_add, hright, hright]
        map_smul' := fun r x ↦ by
          rw [RingHom.id_apply, ← hleft (r • invFun x), map_smul, hright] }
      (2 * Classical.choose (stokes_apriori_bound hA hEll)) fun fg ↦ by
        have hC_nn : 0 ≤ Classical.choose (stokes_apriori_bound hA hEll) :=
          (Classical.choose_spec (stokes_apriori_bound hA hEll)).1.le
        have hb := (Classical.choose_spec (stokes_apriori_bound hA hEll)).2 s _ _ fg.1 fg.2
          (stokesSolve_spec hA hEll s fg.1 fg.2)
        have h1 : ‖invFun fg‖ ≤
            ‖stokesSolveU hA hEll s fg.1 fg.2‖ + ‖stokesSolveP hA hEll s fg.1 fg.2‖ := by
          rw [Prod.norm_def]
          exact max_le (le_add_of_nonneg_right (norm_nonneg _))
            (le_add_of_nonneg_left (norm_nonneg _))
        have h2 : ‖fg.1‖ + ‖fg.2‖ ≤ 2 * ‖fg‖ := by
          rw [Prod.norm_def]; linarith [le_max_left ‖fg.1‖ ‖fg.2‖, le_max_right ‖fg.1‖ ‖fg.2‖]
        change ‖invFun fg‖ ≤ 2 * Classical.choose (stokes_apriori_bound hA hEll) * ‖fg‖
        nlinarith
  { toLinearEquiv :=
      { toFun := stokesMeanZeroOp n s A
        map_add' := map_add (stokesMeanZeroOp n s A)
        map_smul' := map_smul (stokesMeanZeroOp n s A)
        invFun := invCLM
        left_inv := hleft
        right_inv := hright }
    continuous_toFun := (stokesMeanZeroOp n s A).continuous
    continuous_invFun := invCLM.continuous }

@[simp] theorem stokesEquiv_apply {n : ℕ} {A : ViscosityTensor n} {C_A : ℝ}
    (hA : IsSymmetric A) (hEll : IsRelaxedElliptic A C_A) (s : ℝ)
    (up : MeanZeroVecTorusSobolev n s × MeanZeroTorusSobolev n (s - 1)) :
    stokesEquiv hA hEll s up = stokesMeanZeroOp n s A up := by
  unfold stokesEquiv; rfl

/-- **Theorem 1(ii) — Smooth regularity (``)**:
if `(f, g) ∈ (\dot{C}^∞_#)^n × \dot{C}^∞_#`, then the unique solution `(u, p)` belongs to
`(\dot{C}^∞_#)^n × \dot{C}^∞_#`. -/
theorem stokes_smooth_regularity {n : ℕ} {A : ViscosityTensor n} {C_A : ℝ}
    (hA : IsSymmetric A) (hEll : IsRelaxedElliptic A C_A) (s : ℝ)
    {u : MeanZeroVecTorusSobolev n s} {p : MeanZeroTorusSobolev n (s - 1)}
    {f : MeanZeroVecTorusSobolev n (s - 2)} {g : MeanZeroTorusSobolev n (s - 1)}
    (heq : stokesMeanZeroOp n s A (u, p) = (f, g))
    (hf : ∀ k : Fin n, IsMeanZeroSmoothPeriodic (f k)) (hg : IsMeanZeroSmoothPeriodic g) :
    (∀ j : Fin n, IsMeanZeroSmoothPeriodic (u j)) ∧ IsMeanZeroSmoothPeriodic p := by
  have hsym {ξ : Fin n → ℤ} (hξ : ξ ≠ 0) :=
    (stokesMeanZeroOp_eq_iff_symbol hA s u p f g).1 heq hξ
  have hreg (r : ℝ) : ∃ (ur : MeanZeroVecTorusSobolev n r) (pr : MeanZeroTorusSobolev n (r - 1)),
      (∀ j : Fin n, (ur j : TorusSobolev n r).coeff = (u j : TorusSobolev n s).coeff) ∧
      (pr : TorusSobolev n (r - 1)).coeff = (p : TorusSobolev n (s - 1)).coeff := by
    choose fr_raw hfr_raw using
      fun k : Fin n ↦ (isMeanZeroSmoothPeriodic_iff (f k)).1 (hf k) (r - 2)
    obtain ⟨gr_raw, hgr_raw⟩ := (isMeanZeroSmoothPeriodic_iff g).1 hg (r - 1)
    let ur := stokesSolveU hA hEll r fr_raw gr_raw; let pr := stokesSolveP hA hEll r fr_raw gr_raw
    have hsym_r' {ξ : Fin n → ℤ} (hξ : ξ ≠ 0) : StokesSymbolSystem A ξ
        (fun i ↦ (ur i : TorusSobolev n r).coeff ξ) ((pr : TorusSobolev n (r - 1)).coeff ξ)
        (fun k ↦ (f k : TorusSobolev n (s - 2)).coeff ξ)
        ((g : TorusSobolev n (s - 1)).coeff ξ) := by
      simpa only [funext_iff.1 (hfr_raw _) ξ, congrFun hgr_raw ξ] using
        (stokesMeanZeroOp_eq_iff_symbol hA r ur pr fr_raw gr_raw).1
          (stokesSolve_spec hA hEll r fr_raw gr_raw) hξ
    refine ⟨ur, pr, fun j ↦ funext fun ξ ↦ ?_, funext fun ξ ↦ ?_⟩
    · by_cases hξ : ξ = 0
      · subst hξ; rw [mem_meanZeroSubmodule.1 (ur j).2, mem_meanZeroSubmodule.1 (u j).2]
      · exact congrFun ((stokesSymbolSystem_unique hA hEll hξ (hsym_r' hξ)).1.trans
          (stokesSymbolSystem_unique hA hEll hξ (hsym hξ)).1.symm) j
    · by_cases hξ : ξ = 0
      · subst hξ; rw [mem_meanZeroSubmodule.1 pr.2, mem_meanZeroSubmodule.1 p.2]
      · exact (stokesSymbolSystem_unique hA hEll hξ (hsym_r' hξ)).2.trans
          (stokesSymbolSystem_unique hA hEll hξ (hsym hξ)).2.symm
  refine ⟨fun j ↦ (isMeanZeroSmoothPeriodic_iff (u j)).2 fun r ↦ ?_,
    (isMeanZeroSmoothPeriodic_iff p).2 fun r ↦ ?_⟩
  · obtain ⟨ur, _, hur, _⟩ := hreg r; exact ⟨ur j, hur j⟩
  · obtain ⟨_, pr, _, hpr⟩ := hreg (r + 1)
    exact ⟨⟨sobolevCast (by ring) (pr : TorusSobolev n (r + 1 - 1)), mem_meanZeroSubmodule.2 <| by
      simpa [sobolevCast_coeff] using mem_meanZeroSubmodule.1 pr.2⟩,
      funext fun ξ ↦ by simpa [sobolevCast_coeff] using congrFun hpr ξ⟩

/-- Continuous `ℝ`-linear incompressible anisotropic Stokes operator
`-ℒ : \dot{\mathbf{H}}^s_{#\sigma} × \dot{H}^{s-1}_# →L[ℝ] \dot{\mathbf{H}}^{s-2}_#`
(`\eqref{eq:mik32}`). -/
@[expose] def incompressibleStokesOp (n : ℕ) (s : ℝ) (A : ViscosityTensor n) :
    DivFreeTorusSobolev n s × MeanZeroTorusSobolev n (s - 1) →L[ℝ]
      MeanZeroVecTorusSobolev n (s - 2) where
  toFun up := (stokesMeanZeroOp n s A (up.1.1, up.2)).1
  map_add' up₁ up₂ :=
    congrArg Prod.fst (map_add (stokesMeanZeroOp n s A) (up₁.1.1, up₁.2) (up₂.1.1, up₂.2))
  map_smul' r up :=
    congrArg Prod.fst (map_smul (stokesMeanZeroOp n s A) r (up.1.1, up.2))
  cont := continuous_fst.comp ((stokesMeanZeroOp n s A).continuous.comp
    (Continuous.prodMk (continuous_subtype_val.comp continuous_fst) continuous_snd))

@[simp] theorem incompressibleStokesOp_apply (n : ℕ) (s : ℝ) (A : ViscosityTensor n)
    (u : DivFreeTorusSobolev n s) (p : MeanZeroTorusSobolev n (s - 1)) :
    incompressibleStokesOp n s A (u, p) = (stokesMeanZeroOp n s A (u.1, p)).1 := rfl

private lemma stokesMeanZeroOp_snd_eq_zero_iff (n : ℕ) (s : ℝ) (A : ViscosityTensor n)
    (u : MeanZeroVecTorusSobolev n s) (p : MeanZeroTorusSobolev n (s - 1)) :
    (stokesMeanZeroOp n s A (u, p)).2 = 0 ↔ u ∈ divFreeSubmodule n s := by
  have h2pi_ne : (2 * Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
      Complex.I_ne_zero
  rw [mem_divFreeSubmodule]; constructor
  · intro h ξ
    have hξ := congrArg (fun w : MeanZeroTorusSobolev n (s - 1) ↦
      (w : TorusSobolev n (s - 1)).coeff ξ) h
    simp only [stokesMeanZeroOp_apply_snd_coeff, divOp_coeff, sobolevCast_coeff,
      Submodule.coe_zero, TorusSobolev.zero_coeff] at hξ
    rw [sum_const_mul4'] at hξ; exact (mul_eq_zero.1 hξ).resolve_left h2pi_ne
  · intro hu; refine Subtype.ext (TorusSobolev.ext_coeff fun ξ ↦ ?_)
    simp only [stokesMeanZeroOp_apply_snd_coeff, divOp_coeff, sobolevCast_coeff,
      Submodule.coe_zero, TorusSobolev.zero_coeff]
    rw [sum_const_mul4', hu ξ, MulZeroClass.mul_zero]

private lemma incompressibleStokesOp_eq_iff (n : ℕ) (s : ℝ) (A : ViscosityTensor n)
    (u : DivFreeTorusSobolev n s) (p : MeanZeroTorusSobolev n (s - 1))
    (f : MeanZeroVecTorusSobolev n (s - 2)) :
    incompressibleStokesOp n s A (u, p) = f ↔ stokesMeanZeroOp n s A (u.1, p) = (f, 0) :=
  ⟨fun h ↦ Prod.ext h ((stokesMeanZeroOp_snd_eq_zero_iff n s A u.1 p).2 u.2), congrArg Prod.fst⟩

private noncomputable def incompressibleSolve {n : ℕ} {A : ViscosityTensor n} {C_A : ℝ}
    (hA : IsSymmetric A) (hEll : IsRelaxedElliptic A C_A) (s : ℝ)
    (f : MeanZeroVecTorusSobolev n (s - 2)) :
    DivFreeTorusSobolev n s × MeanZeroTorusSobolev n (s - 1) :=
  (⟨stokesSolveU hA hEll s f 0, (stokesMeanZeroOp_snd_eq_zero_iff n s A _ _).1
    (congrArg Prod.snd (stokesSolve_spec hA hEll s f 0))⟩, stokesSolveP hA hEll s f 0)

private lemma eq_incompressibleSolve {n : ℕ} {A : ViscosityTensor n} {C_A : ℝ}
    (hA : IsSymmetric A) (hEll : IsRelaxedElliptic A C_A) (s : ℝ)
    {up : DivFreeTorusSobolev n s × MeanZeroTorusSobolev n (s - 1)}
    {f : MeanZeroVecTorusSobolev n (s - 2)} (heq : incompressibleStokesOp n s A up = f) :
    up = incompressibleSolve hA hEll s f := by
  have hpair := eq_stokesSolve hA hEll s ((incompressibleStokesOp_eq_iff n s A up.1 up.2 f).1 heq)
  refine Prod.ext (Subtype.ext (funext fun j ↦ Subtype.ext (TorusSobolev.ext_coeff fun ξ ↦ ?_)))
    (Subtype.ext (TorusSobolev.ext_coeff fun ξ ↦ ?_))
  · exact congrArg (fun w : MeanZeroVecTorusSobolev n s × MeanZeroTorusSobolev n (s - 1) ↦
      (w.1 j : TorusSobolev n s).coeff ξ) hpair
  · exact congrArg (fun w : MeanZeroVecTorusSobolev n s × MeanZeroTorusSobolev n (s - 1) ↦
      (w.2 : TorusSobolev n (s - 1)).coeff ξ) hpair

/-- **Corollary 1(i) — Incompressible Stokes existence and uniqueness (``,
`\eqref{eq:mik32}`)**: under `IsSymmetric A` and `IsRelaxedElliptic A C_A`, for every
`f ∈ \dot{\mathbf{H}}^{s-2}_#` there exists a unique incompressible solution
`(u, p) ∈ \dot{\mathbf{H}}^s_{#\sigma} × \dot{H}^{s-1}_#` to `-ℒ(u, p) = f`, with Fourier
coefficients given by `stokesSymbolSolU` and `stokesSymbolSolP` with `G = 0`. -/
theorem incompressibleStokes_exists_unique {n : ℕ} {A : ViscosityTensor n} {C_A : ℝ}
    (hA : IsSymmetric A) (hEll : IsRelaxedElliptic A C_A) (s : ℝ)
    (f : MeanZeroVecTorusSobolev n (s - 2)) :
    ∃! up : DivFreeTorusSobolev n s × MeanZeroTorusSobolev n (s - 1),
      incompressibleStokesOp n s A up = f ∧
      (∀ (j : Fin n) (ξ : Fin n → ℤ),
        (up.1.1 j : TorusSobolev n s).coeff ξ = if hξ : ξ = 0 then 0 else
          stokesSymbolSolU A hA hEll hξ (fun k ↦ (f k : TorusSobolev n (s - 2)).coeff ξ) 0 j) ∧
      (∀ ξ : Fin n → ℤ,
        (up.2 : TorusSobolev n (s - 1)).coeff ξ = if hξ : ξ = 0 then 0 else
          stokesSymbolSolP A hA hEll hξ (fun k ↦ (f k : TorusSobolev n (s - 2)).coeff ξ) 0) :=
  ⟨incompressibleSolve hA hEll s f,
    ⟨congrArg Prod.fst (stokesSolve_spec hA hEll s f 0), fun _ _ ↦ stokesSolveU_coeff ..,
      fun _ ↦ stokesSolveP_coeff ..⟩,
    fun _ h ↦ eq_incompressibleSolve hA hEll s h.1⟩

/-- **Corollary 1(i) — Incompressible Stokes a priori estimate (``)**:
`‖u‖ + ‖p‖ ≤ C * ‖f‖`. -/
theorem incompressibleStokes_apriori_bound {n : ℕ} {A : ViscosityTensor n} {C_A : ℝ}
    (hA : IsSymmetric A) (hEll : IsRelaxedElliptic A C_A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℝ) (u : DivFreeTorusSobolev n s) (p : MeanZeroTorusSobolev n (s - 1))
      (f : MeanZeroVecTorusSobolev n (s - 2)),
      incompressibleStokesOp n s A (u, p) = f → ‖u‖ + ‖p‖ ≤ C * ‖f‖ := by
  obtain ⟨C, hC, hbound⟩ := stokes_apriori_bound hA hEll
  refine ⟨C, hC, fun s u p f heq ↦ ?_⟩
  have h1 := hbound s u.1 p f 0 ((incompressibleStokesOp_eq_iff n s A u p f).1 heq)
  simpa only [Submodule.norm_coe, norm_zero, add_zero] using h1

/-- **Corollary 1(i) — Incompressible Stokes continuous linear isomorphism (``)**:
`incompressibleStokesOp n s A` gives
`\dot{\mathbf{H}}^s_{#\sigma} × \dot{H}^{s-1}_# ≃L[ℝ] \dot{\mathbf{H}}^{s-2}_#`. -/
noncomputable def incompressibleStokesEquiv {n : ℕ} {A : ViscosityTensor n} {C_A : ℝ}
    (hA : IsSymmetric A) (hEll : IsRelaxedElliptic A C_A) (s : ℝ) :
    (DivFreeTorusSobolev n s × MeanZeroTorusSobolev n (s - 1)) ≃L[ℝ]
      MeanZeroVecTorusSobolev n (s - 2) :=
  let invFun :
      MeanZeroVecTorusSobolev n (s - 2) →
        DivFreeTorusSobolev n s × MeanZeroTorusSobolev n (s - 1) :=
    incompressibleSolve hA hEll s
  have hleft : ∀ up, invFun (incompressibleStokesOp n s A up) = up :=
    fun _ ↦ (eq_incompressibleSolve hA hEll s rfl).symm
  have hright : ∀ f, incompressibleStokesOp n s A (invFun f) = f :=
    fun f ↦ congrArg Prod.fst (stokesSolve_spec hA hEll s f 0)
  let invCLM :
      MeanZeroVecTorusSobolev n (s - 2) →L[ℝ]
        DivFreeTorusSobolev n s × MeanZeroTorusSobolev n (s - 1) :=
    LinearMap.mkContinuous
      { toFun := invFun
        map_add' := fun x y ↦ by rw [← hleft (invFun x + invFun y), map_add, hright, hright]
        map_smul' := fun r x ↦ by
          rw [RingHom.id_apply, ← hleft (r • invFun x), map_smul, hright] }
      (Classical.choose (incompressibleStokes_apriori_bound hA hEll)) fun f ↦ by
        have hspec := Classical.choose_spec (incompressibleStokes_apriori_bound hA hEll)
        have hb := hspec.2 s (incompressibleSolve hA hEll s f).1
          (incompressibleSolve hA hEll s f).2 f
          (congrArg Prod.fst (stokesSolve_spec hA hEll s f 0))
        rw [Prod.norm_def]
        exact (max_le (le_add_of_nonneg_right (norm_nonneg _))
          (le_add_of_nonneg_left (norm_nonneg _))).trans hb
  { toLinearEquiv :=
      { toFun := incompressibleStokesOp n s A
        map_add' := map_add (incompressibleStokesOp n s A)
        map_smul' := map_smul (incompressibleStokesOp n s A)
        invFun := invCLM
        left_inv := hleft
        right_inv := hright }
    continuous_toFun := (incompressibleStokesOp n s A).continuous
    continuous_invFun := invCLM.continuous }

@[simp] theorem incompressibleStokesEquiv_apply {n : ℕ} {A : ViscosityTensor n} {C_A : ℝ}
    (hA : IsSymmetric A) (hEll : IsRelaxedElliptic A C_A) (s : ℝ)
    (up : DivFreeTorusSobolev n s × MeanZeroTorusSobolev n (s - 1)) :
    incompressibleStokesEquiv hA hEll s up = incompressibleStokesOp n s A up := by
  unfold incompressibleStokesEquiv; rfl

/-- **Corollary 1(ii) — Incompressible Stokes smooth regularity (``)**:
if `f ∈ (\dot{C}^∞_#)^n`, then the unique incompressible solution `(u, p)` belongs to
`(\dot{C}^∞_#)^n × \dot{C}^∞_#`. -/
theorem incompressibleStokes_smooth_regularity {n : ℕ} {A : ViscosityTensor n} {C_A : ℝ}
    (hA : IsSymmetric A) (hEll : IsRelaxedElliptic A C_A) (s : ℝ)
    {u : DivFreeTorusSobolev n s} {p : MeanZeroTorusSobolev n (s - 1)}
    {f : MeanZeroVecTorusSobolev n (s - 2)} (heq : incompressibleStokesOp n s A (u, p) = f)
    (hf : ∀ k : Fin n, IsMeanZeroSmoothPeriodic (f k)) :
    (∀ j : Fin n, IsMeanZeroSmoothPeriodic (u.1 j)) ∧ IsMeanZeroSmoothPeriodic p :=
  stokes_smooth_regularity hA hEll s
    ((incompressibleStokesOp_eq_iff n s A u p f).1 heq) hf
    ((isMeanZeroSmoothPeriodic_iff 0).2 fun _ ↦ ⟨0, rfl⟩)

end StokesWellPosedness

end Papers.arxiv_2111_04170
