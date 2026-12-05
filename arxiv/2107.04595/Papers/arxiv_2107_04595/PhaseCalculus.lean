module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Talamucci, "Energy balance for
   nonholonomic nonlinear systems", arXiv:2107.04595 (v1), https://arxiv.org/abs/2107.04595.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2107_04595.PhaseSpace

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Phase-Space Chain Rules, Constraint Reduction, and Voronec Coefficients

Coordinate update derivatives, Clairaut symmetry, total-time chain rules, restriction of
phase-space functions to explicit kinematic constraints, implicit-to-explicit reduction, and
core Voronec/energy-balance coefficients (`arXiv:2107.04595v1`, Sections 2–4).

## Main declarations

* Smoothness & Clairaut symmetry: `partialQ_comm`, `partialQ_partialT_comm`,
  `phasePartialQ_comm`, `phasePartialV_comm`, `phasePartialV_phasePartialQ_comm`,
  `phasePartialV_phasePartialT_comm`, `phasePartialQ_phasePartialT_comm`.
* Total-time chain rules: `hasDerivAt_comp_configTime`, `hasDerivAt_comp_phaseTime`,
  `deriv_comp_phaseTime_real`.
* Restriction & implicit reduction: `restrictToConstraints`, `constraintVelJacobian`,
  `exists_explicit_constraints_of_det_ne_zero`.
* Constrained Lagrangian & coefficients: `restrictedKinetic`, `constrainedLagrangian`,
  `systemEnergy`, `depMomentum`, `coeffB`, `barAlpha`, `barB`, `linearConstraint`,
  `affineConstraint`.
-/

namespace Papers.arxiv_2107_04595

public section

open scoped Topology ContDiff

/-! ### Coordinate-slice derivatives, higher smoothness, and Clairaut symmetry -/

section SliceClairaut
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma hasDerivAt_update_fin {n : ℕ} (u : Fin n → ℝ) (j : Fin n) :
    HasDerivAt (fun s : ℝ ↦ Function.update u j s) (Pi.single j 1) (u j) := by
  rw [hasDerivAt_pi]; intro i; by_cases hij : i = j
  · subst hij; simpa [Function.update_self, Pi.single_eq_same] using hasDerivAt_id' (u i)
  · simpa [Function.update_of_ne hij, Pi.single_eq_of_ne hij] using hasDerivAt_const (u j) (u i)

/-- Coordinate partial `partialQ` as a 1D slice derivative along `Function.update`. -/
theorem partialQ_eq_deriv_update {n : ℕ} {g : ConfigTime n → E} {p : ConfigTime n}
    (hg : DifferentiableAt ℝ g p) (j : Fin n) :
    partialQ g j p = deriv (fun s ↦ g (Function.update p.1 j s, p.2)) (p.1 j) := by
  rw [partialQ_apply]
  exact (hg.hasFDerivAt.comp_hasDerivAt_of_eq (p.1 j)
    ((hasDerivAt_update_fin p.1 j).prodMk (hasDerivAt_const (p.1 j) p.2)) (by simp)).deriv.symm

/-- Time partial `partialT` as a 1D slice derivative in the second slot. -/
theorem partialT_eq_deriv {n : ℕ} {g : ConfigTime n → E} {p : ConfigTime n}
    (hg : DifferentiableAt ℝ g p) : partialT g p = deriv (fun s ↦ g (p.1, s)) p.2 := by
  rw [partialT_apply]
  exact (hg.hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))).deriv.symm

/-- Coordinate partial `phasePartialQ` as a 1D slice derivative along `Function.update`. -/
theorem phasePartialQ_eq_deriv_update {n m : ℕ} {F : PhaseTime n m → E} {p : PhaseTime n m}
    (hF : DifferentiableAt ℝ F p) (j : Fin n) : phasePartialQ F j p =
      deriv (fun s ↦ F ((Function.update p.1.1 j s, p.1.2), p.2)) (p.1.1 j) := by
  rw [phasePartialQ_apply]
  exact (hF.hasFDerivAt.comp_hasDerivAt_of_eq (p.1.1 j)
    (((hasDerivAt_update_fin p.1.1 j).prodMk (hasDerivAt_const (p.1.1 j) p.1.2)).prodMk
      (hasDerivAt_const (p.1.1 j) p.2)) (by simp)).deriv.symm

/-- Velocity partial `phasePartialV` as a 1D slice derivative along `Function.update`. -/
theorem phasePartialV_eq_deriv_update {n m : ℕ} {F : PhaseTime n m → E} {p : PhaseTime n m}
    (hF : DifferentiableAt ℝ F p) (r : Fin m) : phasePartialV F r p =
      deriv (fun s ↦ F ((p.1.1, Function.update p.1.2 r s), p.2)) (p.1.2 r) := by
  rw [phasePartialV_apply]
  exact (hF.hasFDerivAt.comp_hasDerivAt_of_eq (p.1.2 r)
    (((hasDerivAt_const (p.1.2 r) p.1.1).prodMk (hasDerivAt_update_fin p.1.2 r)).prodMk
      (hasDerivAt_const (p.1.2 r) p.2)) (by simp)).deriv.symm

/-- Time partial `phasePartialT` as a 1D slice derivative in the last slot. -/
theorem phasePartialT_eq_deriv {n m : ℕ} {F : PhaseTime n m → E} {p : PhaseTime n m}
    (hF : DifferentiableAt ℝ F p) : phasePartialT F p = deriv (fun s ↦ F (p.1, s)) p.2 := by
  rw [phasePartialT_apply]
  exact (hF.hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))).deriv.symm

private lemma contDiffAt_fderiv_dir {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {F : P → E} {k : ℕ∞ω} {p : P} (w : P) (hF : ContDiffAt ℝ (k + 1) F p) :
    ContDiffAt ℝ k (fun x ↦ fderiv ℝ F x w) p :=
  (ContinuousLinearMap.apply ℝ E w).contDiff.contDiffAt.comp p (hF.fderiv_right le_rfl)
private lemma contDiff_fderiv_dir {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {F : P → E} {k : ℕ∞ω} (w : P) (hF : ContDiff ℝ (k + 1) F) :
    ContDiff ℝ k (fun x ↦ fderiv ℝ F x w) :=
  (ContinuousLinearMap.apply ℝ E w).contDiff.comp (hF.fderiv_right le_rfl)
private lemma differentiableAt_fderiv_dir {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {F : P → E} {p : P} (w : P) (hF : ContDiffAt ℝ 2 F p) :
    DifferentiableAt ℝ (fun x ↦ fderiv ℝ F x w) p :=
  (contDiffAt_fderiv_dir (k := 1) w hF).differentiableAt one_ne_zero
private lemma fderiv_apply_comm {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {F : P → E} {p : P} (hF : ContDiffAt ℝ 2 F p) (v w : P) :
    fderiv ℝ (fun x ↦ fderiv ℝ F x w) p v = fderiv ℝ (fun x ↦ fderiv ℝ F x v) p w := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ F) p :=
    (hF.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have h1 : ∀ u : P, HasFDerivAt (fun x ↦ fderiv ℝ F x u)
      ((ContinuousLinearMap.apply ℝ E u).comp (fderiv ℝ (fderiv ℝ F) p)) p := fun u ↦ by
    simpa [Function.comp_def] using (ContinuousLinearMap.apply ℝ E u).hasFDerivAt.comp p
      hdf.hasFDerivAt
  rw [(h1 w).fderiv, (h1 v).fderiv]; exact (hF.isSymmSndFDerivAt (by simp)).eq v w

section SmoothClairaut
variable {n m : ℕ} {g : ConfigTime n → E} {F : PhaseTime n m → E} {r : ℕ∞ω}

/-- Local `C^r` smoothness of `partialQ g j` from `C^(r+1)` smoothness of `g`. -/
theorem contDiffAt_partialQ {p : ConfigTime n} (j : Fin n) (hg : ContDiffAt ℝ (r + 1) g p) :
    ContDiffAt ℝ r (partialQ g j) p := by
  simpa only [partialQ_def] using contDiffAt_fderiv_dir (Pi.single j 1, 0) hg
/-- Global `C^r` smoothness of `partialQ g j`. -/
theorem contDiff_partialQ (j : Fin n) (hg : ContDiff ℝ (r + 1) g) :
    ContDiff ℝ r (partialQ g j) := by
  simpa only [partialQ_def] using contDiff_fderiv_dir (Pi.single j 1, 0) hg
/-- Differentiability of `partialQ g j` from `C^2` smoothness of `g`. -/
theorem differentiableAt_partialQ {p : ConfigTime n} (j : Fin n) (hg : ContDiffAt ℝ 2 g p) :
    DifferentiableAt ℝ (partialQ g j) p := by
  simpa only [partialQ_def] using differentiableAt_fderiv_dir (Pi.single j 1, 0) hg
/-- Local `C^r` smoothness of `partialT g`. -/
theorem contDiffAt_partialT {p : ConfigTime n} (hg : ContDiffAt ℝ (r + 1) g p) :
    ContDiffAt ℝ r (partialT g) p := by
  simpa only [partialT_def] using contDiffAt_fderiv_dir (0, 1) hg
/-- Global `C^r` smoothness of `partialT g`. -/
theorem contDiff_partialT (hg : ContDiff ℝ (r + 1) g) :
    ContDiff ℝ r (partialT g) := by
  simpa only [partialT_def] using contDiff_fderiv_dir (0, 1) hg
/-- Differentiability of `partialT g`. -/
theorem differentiableAt_partialT {p : ConfigTime n} (hg : ContDiffAt ℝ 2 g p) :
    DifferentiableAt ℝ (partialT g) p := by
  simpa only [partialT_def] using differentiableAt_fderiv_dir (0, 1) hg
/-- Local `C^r` smoothness of `phasePartialQ F j`. -/
theorem contDiffAt_phasePartialQ {p : PhaseTime n m} (j : Fin n) (hF : ContDiffAt ℝ (r + 1) F p) :
    ContDiffAt ℝ r (phasePartialQ F j) p := by
  simpa only [phasePartialQ_def] using contDiffAt_fderiv_dir ((Pi.single j 1, 0), 0) hF
/-- Global `C^r` smoothness of `phasePartialQ F j`. -/
theorem contDiff_phasePartialQ (j : Fin n) (hF : ContDiff ℝ (r + 1) F) :
    ContDiff ℝ r (phasePartialQ F j) := by
  simpa only [phasePartialQ_def] using contDiff_fderiv_dir ((Pi.single j 1, 0), 0) hF
/-- Differentiability of `phasePartialQ F j`. -/
theorem differentiableAt_phasePartialQ {p : PhaseTime n m} (j : Fin n) (hF : ContDiffAt ℝ 2 F p) :
    DifferentiableAt ℝ (phasePartialQ F j) p := by
  simpa only [phasePartialQ_def] using differentiableAt_fderiv_dir ((Pi.single j 1, 0), 0) hF
/-- Local `C^r` smoothness of `phasePartialV F s`. -/
theorem contDiffAt_phasePartialV {p : PhaseTime n m} (s : Fin m) (hF : ContDiffAt ℝ (r + 1) F p) :
    ContDiffAt ℝ r (phasePartialV F s) p := by
  simpa only [phasePartialV_def] using contDiffAt_fderiv_dir ((0, Pi.single s 1), 0) hF
/-- Global `C^r` smoothness of `phasePartialV F s`. -/
theorem contDiff_phasePartialV (s : Fin m) (hF : ContDiff ℝ (r + 1) F) :
    ContDiff ℝ r (phasePartialV F s) := by
  simpa only [phasePartialV_def] using contDiff_fderiv_dir ((0, Pi.single s 1), 0) hF
/-- Differentiability of `phasePartialV F s`. -/
theorem differentiableAt_phasePartialV {p : PhaseTime n m} (s : Fin m) (hF : ContDiffAt ℝ 2 F p) :
    DifferentiableAt ℝ (phasePartialV F s) p := by
  simpa only [phasePartialV_def] using differentiableAt_fderiv_dir ((0, Pi.single s 1), 0) hF
/-- Local `C^r` smoothness of `phasePartialT F`. -/
theorem contDiffAt_phasePartialT {p : PhaseTime n m} (hF : ContDiffAt ℝ (r + 1) F p) :
    ContDiffAt ℝ r (phasePartialT F) p := by
  simpa only [phasePartialT_def] using contDiffAt_fderiv_dir ((0, 0), 1) hF
/-- Global `C^r` smoothness of `phasePartialT F`. -/
theorem contDiff_phasePartialT (hF : ContDiff ℝ (r + 1) F) :
    ContDiff ℝ r (phasePartialT F) := by
  simpa only [phasePartialT_def] using contDiff_fderiv_dir ((0, 0), 1) hF
/-- Differentiability of `phasePartialT F`. -/
theorem differentiableAt_phasePartialT {p : PhaseTime n m} (hF : ContDiffAt ℝ 2 F p) :
    DifferentiableAt ℝ (phasePartialT F) p := by
  simpa only [phasePartialT_def] using differentiableAt_fderiv_dir ((0, 0), 1) hF

/-- Clairaut symmetry of configuration coordinate partial derivatives. -/
theorem partialQ_comm {p : ConfigTime n} (hg : ContDiffAt ℝ 2 g p) (i j : Fin n) :
    partialQ (partialQ g j) i p = partialQ (partialQ g i) j p := by
  simp only [partialQ_def]; exact fderiv_apply_comm hg (Pi.single i 1, 0) (Pi.single j 1, 0)

/-- Clairaut symmetry between configuration coordinate and time partial derivatives. -/
theorem partialQ_partialT_comm {p : ConfigTime n} (hg : ContDiffAt ℝ 2 g p) (i : Fin n) :
    partialQ (partialT g) i p = partialT (partialQ g i) p := by
  simp only [partialQ_def, partialT_def]; exact fderiv_apply_comm hg (Pi.single i 1, 0) (0, 1)

/-- Clairaut symmetry of configuration coordinate partial derivatives on `PhaseTime`. -/
theorem phasePartialQ_comm {p : PhaseTime n m} (hF : ContDiffAt ℝ 2 F p) (i j : Fin n) :
    phasePartialQ (phasePartialQ F j) i p = phasePartialQ (phasePartialQ F i) j p := by
  simp only [phasePartialQ_def]
  exact fderiv_apply_comm hF ((Pi.single i 1, 0), 0) ((Pi.single j 1, 0), 0)

/-- Clairaut symmetry of velocity partial derivatives on `PhaseTime`. -/
theorem phasePartialV_comm {p : PhaseTime n m} (hF : ContDiffAt ℝ 2 F p) (r s : Fin m) :
    phasePartialV (phasePartialV F s) r p = phasePartialV (phasePartialV F r) s p := by
  simp only [phasePartialV_def]
  exact fderiv_apply_comm hF ((0, Pi.single r 1), 0) ((0, Pi.single s 1), 0)

/-- Clairaut symmetry between velocity and configuration partial derivatives on `PhaseTime`. -/
theorem phasePartialV_phasePartialQ_comm {p : PhaseTime n m} (hF : ContDiffAt ℝ 2 F p) (r : Fin m)
    (j : Fin n) :
    phasePartialV (phasePartialQ F j) r p = phasePartialQ (phasePartialV F r) j p := by
  simp only [phasePartialV_def, phasePartialQ_def]
  exact fderiv_apply_comm hF ((0, Pi.single r 1), 0) ((Pi.single j 1, 0), 0)

/-- Clairaut symmetry between velocity and time partial derivatives on `PhaseTime`. -/
theorem phasePartialV_phasePartialT_comm {p : PhaseTime n m} (hF : ContDiffAt ℝ 2 F p)
    (r : Fin m) : phasePartialV (phasePartialT F) r p = phasePartialT (phasePartialV F r) p := by
  simp only [phasePartialV_def, phasePartialT_def]
  exact fderiv_apply_comm hF ((0, Pi.single r 1), 0) ((0, 0), 1)

/-- Clairaut symmetry between configuration and time partial derivatives on `PhaseTime`. -/
theorem phasePartialQ_phasePartialT_comm {p : PhaseTime n m} (hF : ContDiffAt ℝ 2 F p)
    (j : Fin n) : phasePartialQ (phasePartialT F) j p = phasePartialT (phasePartialQ F j) p := by
  simp only [phasePartialQ_def, phasePartialT_def]
  exact fderiv_apply_comm hF ((Pi.single j 1, 0), 0) ((0, 0), 1)

end SmoothClairaut

/-! ### Total-time chain rules along trajectories -/

private lemma configTime_clm_expand {n : ℕ} (L : ConfigTime n →L[ℝ] E) (u : Fin n → ℝ) (τ : ℝ) :
    L (u, τ) = (∑ j : Fin n, u j • L (Pi.single j 1, 0)) + τ • L (0, 1) := by
  have hd : (u, τ) = (∑ j : Fin n, u j • (Pi.single j (1 : ℝ), (0 : ℝ))) + τ • (0, 1) := by
    ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [hd, map_add, map_sum, map_smul]; simp only [map_smul]

private lemma phaseTime_clm_expand {n m : ℕ} (L : PhaseTime n m →L[ℝ] E)
    (u : Fin n → ℝ) (v : Fin m → ℝ) (τ : ℝ) : L ((u, v), τ) =
      (∑ j : Fin n, u j • L ((Pi.single j 1, 0), 0)) +
        (∑ r : Fin m, v r • L ((0, Pi.single r 1), 0)) + τ • L ((0, 0), 1) := by
  have hd : ((u, v), τ) =
      (∑ j : Fin n, u j • ((Pi.single j (1 : ℝ), (0 : Fin m → ℝ)), (0 : ℝ))) +
        (∑ r : Fin m, v r • (((0 : Fin n → ℝ), Pi.single r (1 : ℝ)), (0 : ℝ))) +
        τ • ((0, 0), 1) := by
    ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [hd, map_add, map_add, map_sum, map_sum, map_smul]; simp only [map_smul]

/-- Chain rule along `t ↦ (q t, t)` for an unconstrained differentiable trajectory `q`. -/
theorem hasDerivAt_comp_configTime_full {n : ℕ} {g : ConfigTime n → E}
    {q : ℝ → Fin n → ℝ} {t : ℝ} (hg : DifferentiableAt ℝ g (q t, t)) (hq : DifferentiableAt ℝ q t) :
    HasDerivAt (fun s ↦ g (q s, s))
      ((∑ j : Fin n, deriv (fun s ↦ q s j) t • partialQ g j (q t, t)) + partialT g (q t, t)) t := by
  have hq' : HasDerivAt q (fun j ↦ deriv (fun s ↦ q s j) t) t :=
    hasDerivAt_pi.mpr fun j ↦ (differentiableAt_pi.mp hq j).hasDerivAt
  refine (hg.hasFDerivAt.comp_hasDerivAt_of_eq t (hq'.prodMk (hasDerivAt_id' t)) rfl).congr_deriv ?_
  rw [configTime_clm_expand]; simp [partialQ_apply, partialT_apply]

/-- Chain rule along `t ↦ (q t, t)` under explicit kinematic constraints `α`. -/
theorem hasDerivAt_comp_configTime {m k : ℕ} {g : ConfigTime (m + k) → E}
    {α : Fin k → PhaseTime (m + k) m → ℝ} {q : ℝ → Fin (m + k) → ℝ} {I : Set ℝ} {t : ℝ}
    (hg : DifferentiableAt ℝ g (q t, t)) (hq : DifferentiableAt ℝ q t)
    (hcon : SatisfiesConstraints α q I) (ht : t ∈ I) :
    HasDerivAt (fun s ↦ g (q s, s))
      ((∑ r : Fin m, indepVel q t r • partialQ g (Fin.castAdd k r) (q t, t)) +
        (∑ ν : Fin k, α ν (phasePoint q t) • partialQ g (Fin.natAdd m ν) (q t, t)) +
        partialT g (q t, t)) t := by
  refine (hasDerivAt_comp_configTime_full hg hq).congr_deriv ?_
  rw [satisfiesConstraints_def] at hcon
  rw [Fin.sum_univ_add]; congr 1; congr 1
  · refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [← indepVel_apply]
  · refine Finset.sum_congr rfl fun ν _ ↦ ?_; rw [← depVel_apply, hcon t ht ν]

/-- Chain rule along `phasePoint q` for `F : PhaseTime (m + k) m → E` under `α`. -/
theorem hasDerivAt_comp_phaseTime {m k : ℕ} {F : PhaseTime (m + k) m → E}
    {α : Fin k → PhaseTime (m + k) m → ℝ} {q : ℝ → Fin (m + k) → ℝ} {I : Set ℝ} {t : ℝ}
    (hF : DifferentiableAt ℝ F (phasePoint q t)) (hq : DifferentiableAt ℝ q t)
    (hqv : DifferentiableAt ℝ (indepVel q) t) (hcon : SatisfiesConstraints α q I) (ht : t ∈ I) :
    HasDerivAt (fun s ↦ F (phasePoint q s))
      ((∑ r : Fin m, indepVel q t r • phasePartialQ F (Fin.castAdd k r) (phasePoint q t)) +
        (∑ ν : Fin k, α ν (phasePoint q t) • phasePartialQ F (Fin.natAdd m ν) (phasePoint q t)) +
        (∑ r : Fin m, indepAccel q t r • phasePartialV F r (phasePoint q t)) +
        phasePartialT F (phasePoint q t)) t := by
  have hq' := hasDerivAt_traj_of_satisfiesConstraints hq hcon ht
  have hv' : HasDerivAt (indepVel q) (indepAccel q t) t := by
    rw [indepAccel_def]
    exact hasDerivAt_pi.mpr fun r ↦ (differentiableAt_pi.mp hqv r).hasDerivAt
  have hcomp : HasDerivAt (fun s ↦ F (phasePoint q s))
      ((fderiv ℝ F (phasePoint q t))
        ((liftVel (indepVel q t) fun ν ↦ α ν (phasePoint q t), indepAccel q t), 1)) t := by
    have hp' := (hq'.prodMk hv').prodMk (hasDerivAt_id' t)
    rw [show (fun s ↦ ((q s, indepVel q s), s)) = phasePoint q from
      (funext (phasePoint_def q)).symm] at hp'
    exact hF.hasFDerivAt.comp_hasDerivAt t hp'
  refine hcomp.congr_deriv ?_
  rw [phaseTime_clm_expand, Fin.sum_univ_add]
  simp [phasePartialQ_apply, phasePartialV_apply, phasePartialT_apply, add_assoc]

end SliceClairaut

/-- Scalar-valued chain rule along `phasePoint q` under explicit constraints `α`. -/
theorem hasDerivAt_comp_phaseTime_real {m k : ℕ} {F : PhaseTime (m + k) m → ℝ}
    {α : Fin k → PhaseTime (m + k) m → ℝ} {q : ℝ → Fin (m + k) → ℝ} {I : Set ℝ} {t : ℝ}
    (hF : DifferentiableAt ℝ F (phasePoint q t)) (hq : DifferentiableAt ℝ q t)
    (hqv : DifferentiableAt ℝ (indepVel q) t) (hcon : SatisfiesConstraints α q I) (ht : t ∈ I) :
    HasDerivAt (fun s ↦ F (phasePoint q s))
      ((∑ r : Fin m, indepVel q t r * phasePartialQ F (Fin.castAdd k r) (phasePoint q t)) +
        (∑ ν : Fin k, α ν (phasePoint q t) * phasePartialQ F (Fin.natAdd m ν) (phasePoint q t)) +
        (∑ r : Fin m, indepAccel q t r * phasePartialV F r (phasePoint q t)) +
        phasePartialT F (phasePoint q t)) t := by
  simpa only [smul_eq_mul] using hasDerivAt_comp_phaseTime hF hq hqv hcon ht

/-- Derivative formula along `phasePoint q` for a scalar phase-time function under `α`. -/
theorem deriv_comp_phaseTime_real {m k : ℕ} {F : PhaseTime (m + k) m → ℝ}
    {α : Fin k → PhaseTime (m + k) m → ℝ} {q : ℝ → Fin (m + k) → ℝ} {I : Set ℝ} {t : ℝ}
    (hF : DifferentiableAt ℝ F (phasePoint q t)) (hq : DifferentiableAt ℝ q t)
    (hqv : DifferentiableAt ℝ (indepVel q) t) (hcon : SatisfiesConstraints α q I) (ht : t ∈ I) :
    deriv (fun s ↦ F (phasePoint q s)) t =
      (∑ r : Fin m, indepVel q t r * phasePartialQ F (Fin.castAdd k r) (phasePoint q t)) +
        (∑ ν : Fin k, α ν (phasePoint q t) * phasePartialQ F (Fin.natAdd m ν) (phasePoint q t)) +
        (∑ r : Fin m, indepAccel q t r * phasePartialV F r (phasePoint q t)) +
        phasePartialT F (phasePoint q t) :=
  (hasDerivAt_comp_phaseTime_real hF hq hqv hcon ht).deriv

/-! ### Restriction of phase functions to explicit kinematic constraints -/

/-- Restrict `T : PhaseTime (m + k) (m + k) → ℝ` to `PhaseTime (m + k) m` via `α`. -/
def restrictToConstraints {m k : ℕ} (T : PhaseTime (m + k) (m + k) → ℝ)
    (α : Fin k → PhaseTime (m + k) m → ℝ) (p : PhaseTime (m + k) m) : ℝ :=
  T ((p.1.1, liftVel p.1.2 (fun ν ↦ α ν p)), p.2)

/-- Definitional formula for `restrictToConstraints`. -/
theorem restrictToConstraints_def {m k : ℕ} (T : PhaseTime (m + k) (m + k) → ℝ)
    (α : Fin k → PhaseTime (m + k) m → ℝ) :
    restrictToConstraints T α =
      fun p ↦ T ((p.1.1, liftVel p.1.2 (fun ν ↦ α ν p)), p.2) := by rfl

/-- Evaluation formula for `restrictToConstraints`. -/
theorem restrictToConstraints_apply {m k : ℕ} (T : PhaseTime (m + k) (m + k) → ℝ)
    (α : Fin k → PhaseTime (m + k) m → ℝ) (p : PhaseTime (m + k) m) :
    restrictToConstraints T α p = T ((p.1.1, liftVel p.1.2 (fun ν ↦ α ν p)), p.2) := by rfl

section Restrict
variable {m k : ℕ} {T : PhaseTime (m + k) (m + k) → ℝ} {α : Fin k → PhaseTime (m + k) m → ℝ}
  {p : PhaseTime (m + k) m}

/-- Local `C^r` smoothness of `restrictToConstraints T α`. -/
theorem contDiffAt_restrictToConstraints {r : ℕ∞ω}
    (hT : ContDiffAt ℝ r T ((p.1.1, liftVel p.1.2 (fun ν ↦ α ν p)), p.2))
    (hα : ∀ ν, ContDiffAt ℝ r (α ν) p) : ContDiffAt ℝ r (restrictToConstraints T α) p := by
  rw [restrictToConstraints_def]
  exact hT.comp p (((contDiffAt_fst.fst).prodMk
    (contDiffAt_liftVel (by fun_prop) (contDiffAt_pi.mpr hα))).prodMk contDiffAt_snd)

/-- Differentiability of `restrictToConstraints T α`. -/
theorem differentiableAt_restrictToConstraints
    (hT : DifferentiableAt ℝ T ((p.1.1, liftVel p.1.2 (fun ν ↦ α ν p)), p.2))
    (hα : ∀ ν, DifferentiableAt ℝ (α ν) p) : DifferentiableAt ℝ (restrictToConstraints T α) p := by
  rw [restrictToConstraints_def]
  exact hT.comp p (((differentiableAt_fst.fst).prodMk
    (differentiableAt_liftVel (by fun_prop) (differentiableAt_pi.mpr hα))).prodMk
    differentiableAt_snd)

private lemma phasePartial_restrict_dir
    (hT : DifferentiableAt ℝ T ((p.1.1, liftVel p.1.2 (fun ν ↦ α ν p)), p.2))
    (hα : ∀ ν, DifferentiableAt ℝ (α ν) p) (d : PhaseTime (m + k) m) :
    fderiv ℝ (restrictToConstraints T α) p d =
      fderiv ℝ T ((p.1.1, liftVel p.1.2 (fun ν ↦ α ν p)), p.2) ((d.1.1, liftVel d.1.2 0), d.2) +
        ∑ ν : Fin k, phasePartialV T (Fin.natAdd m ν)
          ((p.1.1, liftVel p.1.2 (fun ν ↦ α ν p)), p.2) * fderiv ℝ (α ν) p d := by
  let fst := ContinuousLinearMap.fst ℝ ((Fin (m + k) → ℝ) × (Fin m → ℝ)) ℝ
  have hq : HasFDerivAt (fun x : PhaseTime (m + k) m ↦ x.1.1)
      ((ContinuousLinearMap.fst ℝ (Fin (m + k) → ℝ) (Fin m → ℝ)).comp fst) p :=
    ((ContinuousLinearMap.fst ℝ (Fin (m + k) → ℝ) (Fin m → ℝ)).comp fst).hasFDerivAt
  have hv := ((ContinuousLinearMap.snd ℝ (Fin (m + k) → ℝ) (Fin m → ℝ)).comp fst).hasFDerivAt
    (x := p)
  have hαd : HasFDerivAt (fun x ν ↦ α ν x)
      (ContinuousLinearMap.pi fun ν ↦ fderiv ℝ (α ν) p) p :=
    hasFDerivAt_pi.mpr fun ν ↦ by simpa using (hα ν).hasFDerivAt
  have hvw : HasFDerivAt (fun x : PhaseTime (m + k) m ↦ liftVel x.1.2 (fun ν ↦ α ν x))
      ((liftVelCLM m k).comp
        (((ContinuousLinearMap.snd ℝ (Fin (m + k) → ℝ) (Fin m → ℝ)).comp fst).prod
          (ContinuousLinearMap.pi fun ν ↦ fderiv ℝ (α ν) p))) p :=
    hasFDerivAt_liftVel (E := PhaseTime (m + k) m) hv hαd
  have ht : HasFDerivAt (fun x : PhaseTime (m + k) m ↦ x.2)
      (ContinuousLinearMap.snd ℝ ((Fin (m + k) → ℝ) × (Fin m → ℝ)) ℝ) p :=
    (ContinuousLinearMap.snd ℝ ((Fin (m + k) → ℝ) × (Fin m → ℝ)) ℝ).hasFDerivAt
  have hcomp := hT.hasFDerivAt.comp p ((hq.prodMk hvw).prodMk ht)
  rw [show T ∘ (fun x : PhaseTime (m + k) m ↦ ((x.1.1, liftVel x.1.2 fun ν ↦ α ν x), x.2)) =
    restrictToConstraints T α from (restrictToConstraints_def T α).symm] at hcomp
  rw [hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, liftVelCLM_apply]
  have heq : ((d.1.1, liftVel d.1.2 (fun ν ↦ fderiv ℝ (α ν) p d)), d.2) =
      ((d.1.1, liftVel d.1.2 0), d.2) + ((0, liftVel 0 (fun ν ↦ fderiv ℝ (α ν) p d)), 0) := by
    ext i <;> [simp; refine Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i; simp]
  change (fderiv ℝ T ((p.1.1, liftVel p.1.2 fun ν ↦ α ν p), p.2))
      ((d.1.1, liftVel d.1.2 fun ν ↦ (fderiv ℝ (α ν) p) d), d.2) = _
  rw [heq, map_add]; congr 1
  rw [phaseTime_clm_expand]; simp only [smul_eq_mul, zero_mul, add_zero]
  rw [Fin.sum_univ_add (f := fun r' : Fin (m + k) ↦
    liftVel (0 : Fin m → ℝ) (fun ν ↦ fderiv ℝ (α ν) p d) r' *
      fderiv ℝ T ((p.1.1, liftVel p.1.2 (fun ν ↦ α ν p)), p.2) ((0, Pi.single r' 1), 0))]
  simp [phasePartialV_apply, mul_comm]

/-- Velocity partial derivative of `restrictToConstraints T α`. -/
theorem phasePartialV_restrictToConstraints
    (hT : DifferentiableAt ℝ T ((p.1.1, liftVel p.1.2 (fun ν ↦ α ν p)), p.2))
    (hα : ∀ ν, DifferentiableAt ℝ (α ν) p) (r : Fin m) :
    phasePartialV (restrictToConstraints T α) r p =
      phasePartialV T (Fin.castAdd k r) ((p.1.1, liftVel p.1.2 (fun ν ↦ α ν p)), p.2) +
        ∑ ν : Fin k, phasePartialV T (Fin.natAdd m ν)
          ((p.1.1, liftVel p.1.2 (fun ν ↦ α ν p)), p.2) * phasePartialV (α ν) r p := by
  have hl : liftVel (Pi.single r (1 : ℝ)) 0 = Pi.single (Fin.castAdd k r) (1 : ℝ) := by
    ext j; refine Fin.addCases (fun s ↦ ?_) (fun ν ↦ ?_) j
    · simp [Pi.single_apply]
    · simp only [liftVel_natAdd, Pi.zero_apply, Pi.single_apply, Fin.ext_iff, Fin.val_castAdd,
        Fin.val_natAdd]; exact (by omega : m + (ν : ℕ) ≠ (r : ℕ)) |> fun h ↦ by simp [h]
  rw [phasePartialV_apply, phasePartial_restrict_dir hT hα, hl]
  simp [phasePartialV_apply]

/-- Configuration coordinate partial derivative of `restrictToConstraints T α`. -/
theorem phasePartialQ_restrictToConstraints
    (hT : DifferentiableAt ℝ T ((p.1.1, liftVel p.1.2 (fun ν ↦ α ν p)), p.2))
    (hα : ∀ ν, DifferentiableAt ℝ (α ν) p) (j : Fin (m + k)) :
    phasePartialQ (restrictToConstraints T α) j p =
      phasePartialQ T j ((p.1.1, liftVel p.1.2 (fun ν ↦ α ν p)), p.2) +
        ∑ ν : Fin k, phasePartialV T (Fin.natAdd m ν)
          ((p.1.1, liftVel p.1.2 (fun ν ↦ α ν p)), p.2) * phasePartialQ (α ν) j p := by
  rw [phasePartialQ_apply, phasePartial_restrict_dir hT hα]
  simp [phasePartialQ_apply, liftVel_zero]

/-- Time partial derivative of `restrictToConstraints T α`. -/
theorem phasePartialT_restrictToConstraints
    (hT : DifferentiableAt ℝ T ((p.1.1, liftVel p.1.2 (fun ν ↦ α ν p)), p.2))
    (hα : ∀ ν, DifferentiableAt ℝ (α ν) p) :
    phasePartialT (restrictToConstraints T α) p =
      phasePartialT T ((p.1.1, liftVel p.1.2 (fun ν ↦ α ν p)), p.2) +
        ∑ ν : Fin k, phasePartialV T (Fin.natAdd m ν)
          ((p.1.1, liftVel p.1.2 (fun ν ↦ α ν p)), p.2) * phasePartialT (α ν) p := by
  rw [phasePartialT_apply, phasePartial_restrict_dir hT hα]
  simp [phasePartialT_apply, liftVel_zero]

end Restrict

/-! ### Implicit-to-explicit kinematic constraint reduction -/

/-- The `k × k` velocity Jacobian matrix `∂Φ_ν / ∂v_{m+μ}` of `k` implicit constraints. -/
noncomputable def constraintVelJacobian {m k : ℕ}
    (Φ : Fin k → PhaseTime (m + k) (m + k) → ℝ) (p : PhaseTime (m + k) (m + k)) :
    Matrix (Fin k) (Fin k) ℝ := Matrix.of fun ν μ ↦ phasePartialV (Φ ν) (Fin.natAdd m μ) p

/-- Definitional formula for `constraintVelJacobian`. -/
theorem constraintVelJacobian_def {m k : ℕ}
    (Φ : Fin k → PhaseTime (m + k) (m + k) → ℝ) (p : PhaseTime (m + k) (m + k)) :
    constraintVelJacobian Φ p = Matrix.of fun ν μ ↦ phasePartialV (Φ ν) (Fin.natAdd m μ) p := by
  rfl

@[simp, grind =] theorem constraintVelJacobian_apply {m k : ℕ}
    (Φ : Fin k → PhaseTime (m + k) (m + k) → ℝ) (p : PhaseTime (m + k) (m + k))
    (ν μ : Fin k) :
    constraintVelJacobian Φ p ν μ = phasePartialV (Φ ν) (Fin.natAdd m μ) p := by rfl

private def assemblePhaseCLM (m k : ℕ) :
    (PhaseTime (m + k) m × (Fin k → ℝ)) →L[ℝ] PhaseTime (m + k) (m + k) :=
  let π₁ := ContinuousLinearMap.fst ℝ (PhaseTime (m + k) m) (Fin k → ℝ)
  let π₂ := ContinuousLinearMap.snd ℝ (PhaseTime (m + k) m) (Fin k → ℝ)
  let qCLM := (ContinuousLinearMap.fst ℝ (Fin (m + k) → ℝ) (Fin m → ℝ)).comp
    ((ContinuousLinearMap.fst ℝ ((Fin (m + k) → ℝ) × (Fin m → ℝ)) ℝ).comp π₁)
  let vCLM := (ContinuousLinearMap.snd ℝ (Fin (m + k) → ℝ) (Fin m → ℝ)).comp
    ((ContinuousLinearMap.fst ℝ ((Fin (m + k) → ℝ) × (Fin m → ℝ)) ℝ).comp π₁)
  let tCLM := (ContinuousLinearMap.snd ℝ ((Fin (m + k) → ℝ) × (Fin m → ℝ)) ℝ).comp π₁
  (qCLM.prod ((liftVelCLM m k).comp (vCLM.prod π₂))).prod tCLM

/-- Local resolution of `k` independent implicit kinematic constraints `Φ ν = 0` into explicit
velocity functions `w ν = α ν ((q, v), t)` of class `C^r` around a base point where the trailing
velocity Jacobian determinant is nonzero. -/
theorem exists_explicit_constraints_of_det_ne_zero {m k : ℕ} {r : ℕ∞ω} (hr : r ≠ 0)
    {Φ : Fin k → PhaseTime (m + k) (m + k) → ℝ}
    {q₀ : Fin (m + k) → ℝ} {v₀ : Fin m → ℝ} {w₀ : Fin k → ℝ} {t₀ : ℝ}
    (hΦ : ∀ ν : Fin k, ContDiffAt ℝ r (Φ ν) ((q₀, liftVel v₀ w₀), t₀))
    (hΦ₀ : ∀ ν : Fin k, Φ ν ((q₀, liftVel v₀ w₀), t₀) = 0)
    (hdet : (constraintVelJacobian Φ ((q₀, liftVel v₀ w₀), t₀)).det ≠ 0) :
    ∃ α : Fin k → PhaseTime (m + k) m → ℝ,
      (∀ ν : Fin k, ContDiffAt ℝ r (α ν) ((q₀, v₀), t₀)) ∧
      (∀ ν : Fin k, α ν ((q₀, v₀), t₀) = w₀ ν) ∧
      ∀ᶠ pw : PhaseTime (m + k) m × (Fin k → ℝ) in 𝓝 (((q₀, v₀), t₀), w₀),
        (∀ ν : Fin k, Φ ν ((pw.1.1.1, liftVel pw.1.1.2 pw.2), pw.1.2) = 0) ↔
          ∀ ν : Fin k, pw.2 ν = α ν pw.1 := by
  let p₀ : PhaseTime (m + k) (m + k) := ((q₀, liftVel v₀ w₀), t₀)
  let u₀ : PhaseTime (m + k) m × (Fin k → ℝ) := (((q₀, v₀), t₀), w₀)
  have hu₀ : assemblePhaseCLM m k u₀ = p₀ := by simp [assemblePhaseCLM, u₀, p₀]
  let f : PhaseTime (m + k) m × (Fin k → ℝ) → (Fin k → ℝ) := fun u ν ↦ Φ ν (assemblePhaseCLM m k u)
  have hdf : ContDiffAt ℝ r f u₀ := by
    rw [contDiffAt_pi]; intro ν
    have hΦν : ContDiffAt ℝ r (Φ ν) (assemblePhaseCLM m k u₀) := by simpa [hu₀] using hΦ ν
    exact hΦν.comp u₀ (assemblePhaseCLM m k).contDiff.contDiffAt
  let J := constraintVelJacobian Φ p₀
  let L : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) :=
    fderiv ℝ f u₀ ∘L ContinuousLinearMap.inr ℝ (PhaseTime (m + k) m) (Fin k → ℝ)
  have hLw : ∀ w : Fin k → ℝ, L w = Matrix.mulVec J w := fun w ↦ by
    have hf' : HasFDerivAt f
        (ContinuousLinearMap.pi fun ν ↦ (fderiv ℝ (Φ ν) p₀).comp (assemblePhaseCLM m k)) u₀ := by
      refine hasFDerivAt_pi.mpr fun ν ↦ ?_
      have hν : HasFDerivAt (fun x ↦ Φ ν x) (fderiv ℝ (Φ ν) p₀) (assemblePhaseCLM m k u₀) := by
        rw [hu₀]; exact ((hΦ ν).differentiableAt hr).hasFDerivAt
      exact hν.comp u₀ (assemblePhaseCLM m k).hasFDerivAt
    ext ν; simp only [L, ContinuousLinearMap.comp_apply, hf'.fderiv, ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.inr_apply]
    have hass : assemblePhaseCLM m k (0, w) = ((0, liftVel 0 w), 0) := by simp [assemblePhaseCLM]
    rw [hass, phaseTime_clm_expand]; simp only [smul_eq_mul, zero_mul, add_zero]
    rw [Fin.sum_univ_add (f := fun x : Fin (m + k) ↦
      liftVel (0 : Fin m → ℝ) w x * fderiv ℝ (Φ ν) p₀ ((0, Pi.single x 1), 0))]
    simp [J, Matrix.mulVec, dotProduct, phasePartialV_apply, mul_comm]
  let G : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) := LinearMap.toContinuousLinearMap (Matrix.toLin' J⁻¹)
  have hunit : IsUnit J.det := isUnit_iff_ne_zero.mpr hdet
  have hLG : L ∘L G = ContinuousLinearMap.id ℝ (Fin k → ℝ) := by
    ext w ν; change L (Matrix.mulVec J⁻¹ w) ν = w ν
    simp [hLw, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv J hunit]
  have hGL : G ∘L L = ContinuousLinearMap.id ℝ (Fin k → ℝ) := by
    ext w ν; change Matrix.mulVec J⁻¹ (L w) ν = w ν
    simp [hLw, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul J hunit]
  have hinv := ContinuousLinearMap.IsInvertible.of_inverse hLG hGL
  let ψ := hdf.implicitFunction hr hinv
  refine ⟨fun ν p ↦ ψ p ν, fun ν ↦ ?_,
    fun ν ↦ congr_fun (hdf.implicitFunction_apply_self hr hinv) ν, ?_⟩
  · simpa [Function.comp_def] using (ContinuousLinearMap.proj ν).contDiff.contDiffAt.comp
      ((q₀, v₀), t₀) (hdf.contDiffAt_implicitFunction hr hinv)
  · have hfu₀ : f u₀ = 0 := by ext ν; simpa [f, hu₀] using hΦ₀ ν
    filter_upwards [hdf.eventually_apply_eq_iff_implicitFunction hr hinv] with pw hpw
    have hass : assemblePhaseCLM m k pw = ((pw.1.1.1, liftVel pw.1.1.2 pw.2), pw.1.2) := by
      simp [assemblePhaseCLM]
    rw [hfu₀] at hpw
    calc (∀ ν : Fin k, Φ ν ((pw.1.1.1, liftVel pw.1.1.2 pw.2), pw.1.2) = 0)
        ↔ f pw = 0 := by simp [f, hass, funext_iff]
      _ ↔ ψ pw.1 = pw.2 := hpw
      _ ↔ ∀ ν : Fin k, pw.2 ν = ψ pw.1 ν := by simp [funext_iff, eq_comm]

/-! ### Constrained Lagrangian quantities and Voronec / balance coefficients -/

/-- Restricted kinetic energy `T*` obtained by substituting `q̇_{m+ν} = α_ν`. -/
def restrictedKinetic {m k : ℕ} (T : PhaseTime (m + k) (m + k) → ℝ)
    (α : Fin k → PhaseTime (m + k) m → ℝ) (p : PhaseTime (m + k) m) : ℝ :=
  restrictToConstraints T α p

/-- Constrained Lagrangian `L* = T* + U` on `PhaseTime (m + k) m`. -/
def constrainedLagrangian {m k : ℕ} (T : PhaseTime (m + k) (m + k) → ℝ)
    (α : Fin k → PhaseTime (m + k) m → ℝ) (U : ConfigTime (m + k) → ℝ)
    (p : PhaseTime (m + k) m) : ℝ := restrictedKinetic T α p + U (p.1.1, p.2)

/-- Mechanical energy `E* = ∑ i, q̇_i (∂L*/∂q̇_i) - L*` in terms of independent velocities. -/
noncomputable def systemEnergy {m k : ℕ} (Lstar : PhaseTime (m + k) m → ℝ)
    (p : PhaseTime (m + k) m) : ℝ := (∑ i : Fin m, p.1.2 i * phasePartialV Lstar i p) - Lstar p

/-- Dependent velocity partial derivative `(∂T/∂q̇_{m+ν})|_{q̇_{m+μ}=α_μ}`. -/
noncomputable def depMomentum {m k : ℕ} (T : PhaseTime (m + k) (m + k) → ℝ)
    (α : Fin k → PhaseTime (m + k) m → ℝ) (ν : Fin k) (p : PhaseTime (m + k) m) : ℝ :=
  phasePartialV T (Fin.natAdd m ν) ((p.1.1, liftVel p.1.2 (fun μ ↦ α μ p)), p.2)

/-- Voronec nonlinear constraint coefficient `B_i^ν` with independent acceleration `accel`. -/
noncomputable def coeffB {m k : ℕ} (α : Fin k → PhaseTime (m + k) m → ℝ)
    (i : Fin m) (ν : Fin k) (p : PhaseTime (m + k) m) (accel : Fin m → ℝ) : ℝ :=
  (∑ r : Fin m, (p.1.2 r * phasePartialQ (phasePartialV (α ν) i) (Fin.castAdd k r) p +
      accel r * phasePartialV (phasePartialV (α ν) i) r p)) -
    phasePartialQ (α ν) (Fin.castAdd k i) p +
    (∑ μ : Fin k, (α μ p * phasePartialQ (phasePartialV (α ν) i) (Fin.natAdd m μ) p -
      phasePartialV (α μ) i p * phasePartialQ (α ν) (Fin.natAdd m μ) p)) +
    phasePartialT (phasePartialV (α ν) i) p

/-- Euler homogeneity contraction `ᾱ_ν = ∑ i, q̇_i (∂α_ν / ∂q̇_i)`. -/
noncomputable def barAlpha {m k : ℕ} (α : Fin k → PhaseTime (m + k) m → ℝ)
    (ν : Fin k) (p : PhaseTime (m + k) m) : ℝ := ∑ i : Fin m, p.1.2 i * phasePartialV (α ν) i p

/-- Energy-balance kinematic coefficient `B̄_ν` using `ᾱ_ν`. -/
noncomputable def barB {m k : ℕ} (α : Fin k → PhaseTime (m + k) m → ℝ)
    (ν : Fin k) (p : PhaseTime (m + k) m) (accel : Fin m → ℝ) : ℝ :=
  (∑ r : Fin m, p.1.2 r * (phasePartialQ (barAlpha α ν) (Fin.castAdd k r) p -
      phasePartialQ (α ν) (Fin.castAdd k r) p)) +
    (∑ μ : Fin k, (α μ p * phasePartialQ (barAlpha α ν) (Fin.natAdd m μ) p -
      barAlpha α μ p * phasePartialQ (α ν) (Fin.natAdd m μ) p)) +
    (∑ r : Fin m, accel r * (phasePartialV (barAlpha α ν) r p - phasePartialV (α ν) r p)) +
    phasePartialT (barAlpha α ν) p

/-- Explicit linear nonholonomic constraint `α_ν = ∑ j, a_{ν,j}(q, t) q̇_j`. -/
def linearConstraint {m k : ℕ} (a : Fin k → Fin m → ConfigTime (m + k) → ℝ) :
    Fin k → PhaseTime (m + k) m → ℝ := fun ν p ↦ ∑ j : Fin m, a ν j (p.1.1, p.2) * p.1.2 j

/-- Explicit affine nonholonomic constraint `α_ν = ∑ j, a_{ν,j}(q, t) q̇_j + c_ν(t)`. -/
def affineConstraint {m k : ℕ} (a : Fin k → Fin m → ConfigTime (m + k) → ℝ)
    (c : Fin k → ℝ → ℝ) : Fin k → PhaseTime (m + k) m → ℝ :=
  fun ν p ↦ (∑ j : Fin m, a ν j (p.1.1, p.2) * p.1.2 j) + c ν p.2

section CoeffAPI
variable {m k : ℕ} (T : PhaseTime (m + k) (m + k) → ℝ) (α : Fin k → PhaseTime (m + k) m → ℝ)
  (U : ConfigTime (m + k) → ℝ) (Lstar : PhaseTime (m + k) m → ℝ) (p : PhaseTime (m + k) m)

/-- Definitional formula for `restrictedKinetic`. -/
theorem restrictedKinetic_def : restrictedKinetic T α = restrictToConstraints T α := by rfl

@[simp, grind =] theorem restrictedKinetic_apply :
    restrictedKinetic T α p = restrictToConstraints T α p := by rfl

/-- Definitional formula for `constrainedLagrangian`. -/
theorem constrainedLagrangian_def :
    constrainedLagrangian T α U = fun p ↦ restrictedKinetic T α p + U (p.1.1, p.2) := by rfl

@[simp, grind =] theorem constrainedLagrangian_apply :
    constrainedLagrangian T α U p = restrictedKinetic T α p + U (p.1.1, p.2) := by rfl

/-- Definitional formula for `systemEnergy`. -/
theorem systemEnergy_def :
    systemEnergy Lstar p = (∑ i : Fin m, p.1.2 i * phasePartialV Lstar i p) - Lstar p := by rfl

/-- Definitional formula for `depMomentum`. -/
theorem depMomentum_def (ν : Fin k) : depMomentum T α ν p =
    phasePartialV T (Fin.natAdd m ν) ((p.1.1, liftVel p.1.2 (fun μ ↦ α μ p)), p.2) := by rfl

/-- Definitional formula for `coeffB`. -/
theorem coeffB_def (i : Fin m) (ν : Fin k) (accel : Fin m → ℝ) : coeffB α i ν p accel =
    (∑ r : Fin m, (p.1.2 r * phasePartialQ (phasePartialV (α ν) i) (Fin.castAdd k r) p +
        accel r * phasePartialV (phasePartialV (α ν) i) r p)) - phasePartialQ (α ν)
      (Fin.castAdd k i) p + (∑ μ : Fin k, (α μ p * phasePartialQ (phasePartialV (α ν) i)
        (Fin.natAdd m μ) p - phasePartialV (α μ) i p * phasePartialQ (α ν) (Fin.natAdd m μ) p)) +
      phasePartialT (phasePartialV (α ν) i) p := by rfl

/-- Definitional formula for `barAlpha`. -/
theorem barAlpha_def (ν : Fin k) :
    barAlpha α ν p = ∑ i : Fin m, p.1.2 i * phasePartialV (α ν) i p := by rfl

/-- Definitional formula for `barB`. -/
theorem barB_def (ν : Fin k) (accel : Fin m → ℝ) : barB α ν p accel =
    (∑ r : Fin m, p.1.2 r * (phasePartialQ (barAlpha α ν) (Fin.castAdd k r) p - phasePartialQ (α ν)
      (Fin.castAdd k r) p)) + (∑ μ : Fin k, (α μ p * phasePartialQ (barAlpha α ν)
      (Fin.natAdd m μ) p - barAlpha α μ p * phasePartialQ (α ν) (Fin.natAdd m μ) p)) +
      (∑ r : Fin m, accel r * (phasePartialV (barAlpha α ν) r p - phasePartialV (α ν) r p)) +
      phasePartialT (barAlpha α ν) p := by rfl

/-- Definitional formula for `linearConstraint`. -/
theorem linearConstraint_def (a : Fin k → Fin m → ConfigTime (m + k) → ℝ) :
    linearConstraint a = fun ν p ↦ ∑ j : Fin m, a ν j (p.1.1, p.2) * p.1.2 j := by rfl

@[simp, grind =] theorem linearConstraint_apply (a : Fin k → Fin m → ConfigTime (m + k) → ℝ)
    (ν : Fin k) : linearConstraint a ν p = ∑ j : Fin m, a ν j (p.1.1, p.2) * p.1.2 j := by rfl

/-- Definitional formula for `affineConstraint`. -/
theorem affineConstraint_def (a : Fin k → Fin m → ConfigTime (m + k) → ℝ) (c : Fin k → ℝ → ℝ) :
    affineConstraint a c = fun ν p ↦ (∑ j : Fin m, a ν j (p.1.1, p.2) * p.1.2 j) + c ν p.2 := by
  rfl

@[simp, grind =] theorem affineConstraint_apply (a : Fin k → Fin m → ConfigTime (m + k) → ℝ)
    (c : Fin k → ℝ → ℝ) (ν : Fin k) :
    affineConstraint a c ν p = (∑ j : Fin m, a ν j (p.1.1, p.2) * p.1.2 j) + c ν p.2 := by rfl

end CoeffAPI

end

end Papers.arxiv_2107_04595
