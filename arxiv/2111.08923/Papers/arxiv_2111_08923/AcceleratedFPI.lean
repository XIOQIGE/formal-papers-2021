module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chun-Yueh Chiang, Hung-Yuan Fan, "An
   efficient iteration for the extremal solutions of discrete-time algebraic Riccati equations",
   arXiv:2111.08923, https://arxiv.org/abs/2111.08923. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_08923.NegativeExtremalDual2

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.Topology.Instances.Matrix

/-!
# Order-r R-Superlinear Convergence Analysis of AFPI

Section 4.3 of Chiang and Fan (`arXiv:2111.08923v1`) under standard Lean
axioms:

1. **Theorem 4.2** (`thm4p2_i`, `thm4p2_ii`, `thm4p2`): under Theorem 3.2 hypotheses (`R > 0`,
   `H ≥ 0`, and stabilizing `Xstar` with `ρ(T_{Xstar}) < 1`), the `AFPI(r)` sequences (`r ≥ 2`)
   `Hbf k := (afpiAlgTriple r ⟨A, G, H⟩ k).H` and `Xhat k := afpiXhat r ⟨A, G, H⟩ Xhat₀ k`
   converge at least R-superlinearly of order `r` to `Xpm` (rate
   `ρ_{\mathbb{D}}(T_{Xpm})^2 < 1`) and to `XpM` (rate `ρ(T_{XpM})^2` when `ρ(T_{XpM}) < 1`).
   `afpiXhat_L1266_counterexample` refutes the literal `r^k - 1` exponent typo in the proof of
   Theorem 4.2 (`MaxSolDARE_1022_arxiv.tex` line 1266).
2. **Corollary 4.3** (`cor4p3_i`, `cor4p3_ii`, `cor4p3`): under controllability of `(A, B)` and
   $\mathcal{D}_\ge^{(2)} \cap \mathbb{N}_n \neq \emptyset$, `Gbf k = (afpiAlgTriple r X₀ k).G`
   coincides with `dual2FPI A (dareG B R) H (dareG B R) (r^k - 1)` and converges at least
   R-superlinearly of order `r` to `Ginf > 0` with repaired rate `ρ_{\mathbb{D}}(W_{Ginf})^2 < 1`
   (and when `IsUnit A`, `Xmm = -Ginf⁻¹` is the unique almost antistabilizing solution), while
   `Hbf` and `Xhat` satisfy Theorem 4.2. `cor4p3_rate_subscript_counterexample` refutes the
   literal `T_{G_\infty}^{-1}` subscript typo (`L1284`).
3. **Theorem 4.4** (`thm4p4_i`, `thm4p4_ii`, `thm4p4`): under the dual DARE hypotheses of
   Theorem 3.1 (dual), initializing `AFPI(r)` at the dual triple
   `⟨Ahat, Ghat, Hhat⟩` yields order-`r` R-superlinear convergence of `-Hbf` to `XmM` and (when
   `ρ(T_{Xmm}⁻¹) < 1`, i.e., `1 < μ(T_{Xmm})` on `[Nonempty n]`) of `-Xhat` to `Xmm`.
4. **Remark (i)** (`cor4p3_dual2ClosedLoop_spectralRadiusReal_lt_one`,
   `remark_afpi_convergence_comparison`): proves that under Corollary 4.3 + `IsUnit A`, the
   second dual Stein identity and controllability already force `ρ(W_{Ginf}) < 1` (hence
   `1 < μ(T_{Xmm})` on `[Nonempty n]`), so Theorem 4.4(ii) also applies with order-`r`
   R-superlinear convergence; meanwhile under Theorem 4.4(ii)'s PBH hypothesis alone, `μ(T_{Xmm})
   = 1` is realized on a scalar `Fin 2` system where $\mathcal{D}_\ge^{(2)} \cap \mathbb{N}_n
   = \emptyset$.

## Main declarations

- `Papers.arxiv_2111_08923.thm4p2_i`, `Papers.arxiv_2111_08923.thm4p2_ii`,
  `Papers.arxiv_2111_08923.thm4p2`, `Papers.arxiv_2111_08923.afpiXhat_L1266_counterexample`.
- `Papers.arxiv_2111_08923.cor4p3_i`, `Papers.arxiv_2111_08923.cor4p3_ii`,
  `Papers.arxiv_2111_08923.cor4p3`,
  `Papers.arxiv_2111_08923.cor4p3_rate_subscript_counterexample`.
- `Papers.arxiv_2111_08923.thm4p4_i`, `Papers.arxiv_2111_08923.thm4p4_ii`,
  `Papers.arxiv_2111_08923.thm4p4`.
- `Papers.arxiv_2111_08923.cor4p3_dual2ClosedLoop_spectralRadiusReal_lt_one`,
  `Papers.arxiv_2111_08923.remark_afpi_convergence_comparison`.

## Source correspondence

Anchored to `MaxSolDARE_1022_arxiv.tex`:
- Section 3.2 (`L901`) and `L1292`: standing nonsingularity hypothesis `IsUnit A` for Theorem 4.4.
- Section 4.3 (`L1239–1329`): Theorem 4.2, Corollary 4.3,
  Theorem 4.4, and Remark (`L1317–1329`).

## Formalization notes

- `L1266`: proof of Theorem 4.2 writes $\widehat{X}_k = \mathcal{R}^{(r^k-1)}(X_0)$ instead of
  $\mathcal{R}^{(r^k)}(X_0)$ for $k \ge 1$ (`afpiXhat_L1266_counterexample`).
- `L1284`: Corollary 4.3(i) writes $\rho_{\mathbb{D}}(T_{G_\infty}^{-1})^2$ instead of
  $\rho_{\mathbb{D}}(W_{G_\infty})^2$ (`cor4p3_rate_subscript_counterexample`).
See `Papers/arxiv_2111_08923/README.md`.
-/

public section

open Filter Set
open scoped Topology Matrix MatrixOrder ComplexOrder ENNReal Matrix.Norms.L2Operator

namespace Papers.arxiv_2111_08923

/-! ### 1. AFPI Sequence Identifications and Theorem 4.2 -/

section Theorem4p2

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

private lemma afpiAlgTriple_H_eq_dareFPI_zero {A G H : Matrix n n ℂ}
    (hG : G.PosSemidef) (hH : H.PosSemidef) {r : ℕ} (hr : 2 ≤ r) (k : ℕ) :
    (afpiAlgTriple r ⟨A, G, H⟩ k).H = dareFPI A G H 0 (r ^ k) := by
  have hX₀ : (⟨A, G, H⟩ : DareTriple n).IsPsd := DareTriple.isPsd_iff.mpr ⟨hG, hH⟩
  have hpow : 1 ≤ r ^ k := Nat.one_le_pow k r (by omega)
  calc (afpiAlgTriple r ⟨A, G, H⟩ k).H
      = (seqF ⟨A, G, H⟩ (r ^ k - 1)).H := by
          rw [afpiAlgTriple_eq_seqF hr hX₀ k]
    _ = dareFPI A G H 0 (r ^ k - 1 + 1) := seqF_H_eq_dareFPI_zero hX₀ (r ^ k - 1)
    _ = dareFPI A G H 0 (r ^ k) := by rw [Nat.sub_add_cancel hpow]

private lemma afpiAlgTriple_H_eq_dareFPI_self {A G H : Matrix n n ℂ}
    (hG : G.PosSemidef) (hH : H.PosSemidef) {r : ℕ} (hr : 2 ≤ r) (k : ℕ) :
    (afpiAlgTriple r ⟨A, G, H⟩ k).H = dareFPI A G H H (r ^ k - 1) := by
  have hX₀ : (⟨A, G, H⟩ : DareTriple n).IsPsd := DareTriple.isPsd_iff.mpr ⟨hG, hH⟩
  rw [afpiAlgTriple_eq_seqF hr hX₀ k]
  exact seqF_H_eq_dareFPI hX₀ (r ^ k - 1)

private lemma afpiAlgTriple_G_eq_dual2FPI_self {A G H : Matrix n n ℂ}
    (hG : G.PosSemidef) (hH : H.PosSemidef) {r : ℕ} (hr : 2 ≤ r) (k : ℕ) :
    (afpiAlgTriple r ⟨A, G, H⟩ k).G = dual2FPI A G H G (r ^ k - 1) := by
  have hX₀ : (⟨A, G, H⟩ : DareTriple n).IsPsd := DareTriple.isPsd_iff.mpr ⟨hG, hH⟩
  rw [afpiAlgTriple_eq_seqF hr hX₀ k]
  exact seqF_G_eq_dual2FPI hX₀ (r ^ k - 1)

private lemma afpiAlgTriple_G_eq_dual2FPI_zero {A G H : Matrix n n ℂ}
    (hG : G.PosSemidef) (hH : H.PosSemidef) {r : ℕ} (hr : 2 ≤ r) (k : ℕ) :
    (afpiAlgTriple r ⟨A, G, H⟩ k).G = dual2FPI A G H 0 (r ^ k) := by
  have hX₀ : (⟨A, G, H⟩ : DareTriple n).IsPsd := DareTriple.isPsd_iff.mpr ⟨hG, hH⟩
  have hpow : 1 ≤ r ^ k := Nat.one_le_pow k r (by omega)
  calc (afpiAlgTriple r ⟨A, G, H⟩ k).G
      = (seqF ⟨A, G, H⟩ (r ^ k - 1)).G := by
          rw [afpiAlgTriple_eq_seqF hr hX₀ k]
    _ = dual2FPI A G H 0 (r ^ k - 1 + 1) := seqF_G_eq_dual2FPI_zero hX₀ (r ^ k - 1)
    _ = dual2FPI A G H 0 (r ^ k) := by rw [Nat.sub_add_cancel hpow]

private lemma dareFPI_nondecreasing_subseq_mono {A G H X₀ : Matrix n n ℂ}
    (hmono : ∀ m : ℕ, (dareFPI A G H X₀ (m + 1) - dareFPI A G H X₀ m).PosSemidef)
    {j k : ℕ} (hjk : j ≤ k) :
    (dareFPI A G H X₀ k - dareFPI A G H X₀ j).PosSemidef := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  clear hjk
  induction d with
  | zero => simp [Matrix.PosSemidef.zero]
  | succ d ih =>
      have hdec : dareFPI A G H X₀ (j + (d + 1)) - dareFPI A G H X₀ j =
          (dareFPI A G H X₀ (j + d + 1) - dareFPI A G H X₀ (j + d)) +
            (dareFPI A G H X₀ (j + d) - dareFPI A G H X₀ j) := by
        rw [Nat.add_assoc]; abel
      exact hdec ▸ (hmono (j + d)).add ih

private lemma dareFPI_nonincreasing_subseq_anti {A G H X₀ : Matrix n n ℂ}
    (hanti : ∀ m : ℕ, (dareFPI A G H X₀ m - dareFPI A G H X₀ (m + 1)).PosSemidef)
    {j k : ℕ} (hjk : j ≤ k) :
    (dareFPI A G H X₀ j - dareFPI A G H X₀ k).PosSemidef := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  clear hjk
  induction d with
  | zero => simp [Matrix.PosSemidef.zero]
  | succ d ih =>
      have hdec : dareFPI A G H X₀ j - dareFPI A G H X₀ (j + (d + 1)) =
          (dareFPI A G H X₀ j - dareFPI A G H X₀ (j + d)) +
            (dareFPI A G H X₀ (j + d) - dareFPI A G H X₀ (j + d + 1)) := by
        rw [Nat.add_assoc]; abel
      exact hdec ▸ ih.add (hanti (j + d))

/-- **Theorem 4.2(i)**: under Theorem 3.2 hypotheses (`R > 0`, `H ≥ 0`, and
`spectralRadiusReal (dareClosedLoop A B R Xstar) < 1`), the `AFPI(r)` sequence (`2 ≤ r`)
`Hbf k := (afpiAlgTriple r ⟨A, dareG B R, H⟩ k).H` equals `dareFPI A (dareG B R) H 0 (r ^ k)`
(equivalently `dareFPI A (dareG B R) H H (r ^ k - 1)`), increases monotonically to the minimal
positive semidefinite DARE solution `Xpm`, and converges at least R-superlinearly of order `r`
with `matrixOrderRootFactor r Hbf Xpm ≤ (dareClosedLoop A B R Xpm).spectralRadiusInOpenUnitDisk ^ 2
< 1`. -/
theorem thm4p2_i {A : Matrix n n ℂ} {B : Matrix n m ℂ} {R : Matrix m m ℂ} {H Xstar : Matrix n n ℂ}
    {r : ℕ} (hr : 2 ≤ r) (hR : R.PosDef) (hH : H.PosSemidef)
    (hTstar : spectralRadiusReal (dareClosedLoop A B R Xstar) < 1) :
    let X₀ : DareTriple n := ⟨A, dareG B R, H⟩
    let Hbf : ℕ → Matrix n n ℂ := fun k ↦ (afpiAlgTriple r X₀ k).H
    let Xpm := Matrix.hermitianLoewnerLim (dareFPI A (dareG B R) H 0)
    (∀ k : ℕ, Hbf k = dareFPI A (dareG B R) H 0 (r ^ k)) ∧
      (∀ k : ℕ, Hbf k = dareFPI A (dareG B R) H H (r ^ k - 1)) ∧
      (∀ k : ℕ, (Hbf k).PosSemidef) ∧
      (∀ k : ℕ, (Hbf (k + 1) - Hbf k).PosSemidef) ∧
      Tendsto Hbf atTop (𝓝 Xpm) ∧
      Xpm ∈ dareSolSet A B R H ∧
      Xpm.PosSemidef ∧
      (∀ S : Matrix n n ℂ, S ∈ dareSuperSet A B R H → S.PosSemidef → (S - Xpm).PosSemidef) ∧
      matrixOrderRootFactor (r : ℝ) Hbf Xpm ≤
        ENNReal.ofReal ((dareClosedLoop A B R Xpm).spectralRadiusInOpenUnitDisk ^ 2) ∧
      (dareClosedLoop A B R Xpm).spectralRadiusInOpenUnitDisk ^ 2 < 1 ∧
      ConvergesAtLeastRSuperlinearlyOrderTo (r : ℝ) Hbf Xpm := by
  intro X₀ Hbf Xpm
  have hG_psd : (dareG B R).PosSemidef := posSemidef_dareG B hR.posSemidef
  obtain ⟨hXstar_mem, _, hsubset⟩ := thm3p2_i hR hH hTstar
  obtain ⟨hS_super, hS_psd⟩ := hsubset _ hXstar_mem
  have hnonempty : ∃ S : Matrix n n ℂ, S ∈ dareSuperSet A B R H ∧ S.PosSemidef :=
    ⟨_, hS_super, hS_psd⟩
  obtain ⟨hXk_psd, hmono, hlim, hXpm_sol, hXpm_psd, hmin, hrate, hrho_lt, _⟩ :=
    thm3p1 hR hH hnonempty Matrix.PosSemidef.zero (by simpa using hH)
  have hH_zero : ∀ k : ℕ, Hbf k = dareFPI A (dareG B R) H 0 (r ^ k) :=
    afpiAlgTriple_H_eq_dareFPI_zero hG_psd hH hr
  have hH_self : ∀ k : ℕ, Hbf k = dareFPI A (dareG B R) H H (r ^ k - 1) :=
    afpiAlgTriple_H_eq_dareFPI_self hG_psd hH hr
  have hr_gt : 1 < r := by omega
  have hphi : Tendsto (fun k : ℕ ↦ r ^ k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hr_gt
  have hH_lim : Tendsto Hbf atTop (𝓝 Xpm) :=
    (hlim.comp hphi).congr fun k ↦ (hH_zero k).symm
  have hH_fun : Hbf = fun k ↦ dareFPI A (dareG B R) H 0 (r ^ k) := funext hH_zero
  have hord_rate :
      matrixOrderRootFactor (r : ℝ) Hbf Xpm ≤
        ENNReal.ofReal ((dareClosedLoop A B R Xpm).spectralRadiusInOpenUnitDisk ^ 2) := by
    rw [hH_fun]
    exact matrixOrderRootFactor_pow_le hr_gt hrate
  have hsuper : ConvergesAtLeastRSuperlinearlyOrderTo (r : ℝ) Hbf Xpm :=
    convergesAtLeastRSuperlinearlyOrderTo_of_le (by exact_mod_cast hr_gt)
      (sq_nonneg _) hrho_lt hord_rate
  refine ⟨hH_zero, hH_self, fun k ↦ hH_zero k ▸ hXk_psd (r ^ k), fun k ↦ ?_,
    hH_lim, hXpm_sol, hXpm_psd, hmin, hord_rate, hrho_lt, hsuper⟩
  rw [hH_zero (k + 1), hH_zero k]
  exact dareFPI_nondecreasing_subseq_mono hmono (Nat.pow_le_pow_right (by omega) (Nat.le_succ k))

/-- **Theorem 4.2(ii)**: under Theorem 3.2 hypotheses (`R > 0`, `H ≥ 0`, and
`spectralRadiusReal (dareClosedLoop A B R Xstar) < 1`), starting from
`Xhat₀ = Matrix.hermitianSteinSeries (dareClosedLoop A B R Xstar) (dareClosedCost A B R H Xstar)`,
the `AFPI(r)` sequence (`2 ≤ r`) `Xhat k := afpiXhat r ⟨A, dareG B R, H⟩ Xhat₀ k` equals
`dareFPI A (dareG B R) H Xhat₀ (r ^ k)` for every `k ≥ 1`, decreases monotonically to the maximal
DARE solution `XpM`, and when `spectralRadiusReal (dareClosedLoop A B R XpM) < 1`, converges at
least R-superlinearly of order `r` with
`matrixOrderRootFactor r Xhat XpM ≤ spectralRadiusReal (dareClosedLoop A B R XpM) ^ 2`. -/
theorem thm4p2_ii {A : Matrix n n ℂ} {B : Matrix n m ℂ} {R : Matrix m m ℂ} {H Xstar : Matrix n n ℂ}
    {r : ℕ} (hr : 2 ≤ r) (hR : R.PosDef) (hH : H.PosSemidef)
    (hTstar : spectralRadiusReal (dareClosedLoop A B R Xstar) < 1) :
    let X₀ : DareTriple n := ⟨A, dareG B R, H⟩
    let Xhat₀ :=
      Matrix.hermitianSteinSeries (dareClosedLoop A B R Xstar) (dareClosedCost A B R H Xstar)
    let Xhat : ℕ → Matrix n n ℂ := afpiXhat r X₀ Xhat₀
    let XpM := Matrix.hermitianLoewnerLim (dareFPI A (dareG B R) H Xhat₀)
    (∀ k : ℕ, 1 ≤ k → Xhat k = dareFPI A (dareG B R) H Xhat₀ (r ^ k)) ∧
      (∀ k : ℕ, (Xhat k).PosSemidef) ∧
      (∀ k : ℕ, (Xhat k - Xhat (k + 1)).PosSemidef) ∧
      Tendsto Xhat atTop (𝓝 XpM) ∧
      XpM ∈ dareSolSet A B R H ∧
      XpM.PosSemidef ∧
      (∀ S : Matrix n n ℂ, S ∈ dareSolSet A B R H → (XpM - S).PosSemidef) ∧
      (spectralRadiusReal (dareClosedLoop A B R XpM) < 1 →
        matrixOrderRootFactor (r : ℝ) Xhat XpM ≤
            ENNReal.ofReal (spectralRadiusReal (dareClosedLoop A B R XpM) ^ 2) ∧
          ConvergesAtLeastRSuperlinearlyOrderTo (r : ℝ) Xhat XpM) := by
  intro X₀ Xhat₀ Xhat XpM
  have hG_psd : (dareG B R).PosSemidef := posSemidef_dareG B hR.posSemidef
  have hX₀_psd : X₀.IsPsd := DareTriple.isPsd_iff.mpr ⟨hG_psd, hH⟩
  obtain ⟨hXk_psd, hanti, hlim, hXpM_sol, hXpM_psd, hmax, hrate_fn⟩ := thm3p2_ii hR hH hTstar
  have hXhat₀_psd : Xhat₀.PosSemidef := dareFPI_zero A (dareG B R) H Xhat₀ ▸ hXk_psd 0
  have hXhat_eq : ∀ k : ℕ, 1 ≤ k → Xhat k = dareFPI A (dareG B R) H Xhat₀ (r ^ k) :=
    fun k hk ↦ afpiXhat_eq_dareFPI hr hX₀_psd hXhat₀_psd hk
  have hr_gt : 1 < r := by omega
  have hphi : Tendsto (fun k : ℕ ↦ r ^ k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hr_gt
  have hev : ∀ᶠ k in atTop, Xhat k = dareFPI A (dareG B R) H Xhat₀ (r ^ k) :=
    eventually_atTop.mpr ⟨1, hXhat_eq⟩
  have hXhat_lim : Tendsto Xhat atTop (𝓝 XpM) :=
    (hlim.comp hphi).congr' (hev.mono fun k hk ↦ hk.symm)
  have hXhat_psd : ∀ k : ℕ, (Xhat k).PosSemidef := afpiXhat_isPsd hr hX₀_psd hXhat₀_psd
  have hXhat_anti : ∀ k : ℕ, (Xhat k - Xhat (k + 1)).PosSemidef := by
    intro k
    cases k with
    | zero =>
        rw [hXhat_eq 1 le_rfl, pow_one]
        dsimp only [Xhat]
        rw [afpiXhat_zero]
        simpa only [dareFPI_zero] using dareFPI_nonincreasing_subseq_anti hanti (Nat.zero_le r)
    | succ k =>
        rw [hXhat_eq (k + 1) (by omega), hXhat_eq (k + 2) (by omega)]
        exact dareFPI_nonincreasing_subseq_anti hanti
          (Nat.pow_le_pow_right (by omega) (Nat.le_succ (k + 1)))
  refine ⟨hXhat_eq, hXhat_psd, hXhat_anti, hXhat_lim, hXpM_sol, hXpM_psd, hmax, fun hrho ↦ ?_⟩
  obtain ⟨hrate, _⟩ := hrate_fn hrho
  have hord_rate :
      matrixOrderRootFactor (r : ℝ) Xhat XpM ≤
        ENNReal.ofReal (spectralRadiusReal (dareClosedLoop A B R XpM) ^ 2) :=
    matrixOrderRootFactor_eventually_pow_le hr_gt hev hrate
  have hrho_sq_lt1 : spectralRadiusReal (dareClosedLoop A B R XpM) ^ 2 < 1 := by
    have h0 := spectralRadiusReal_nonneg (dareClosedLoop A B R XpM)
    nlinarith
  exact ⟨hord_rate, convergesAtLeastRSuperlinearlyOrderTo_of_le (by exact_mod_cast hr_gt)
    (sq_nonneg _) hrho_sq_lt1 hord_rate⟩

/-- **Theorem 4.2**: bundled R-superlinear order-`r` convergence theorem for
`Hbf` and `Xhat` generated by `AFPI(r)` (`2 ≤ r`) under Theorem 3.2 hypotheses. -/
theorem thm4p2 {A : Matrix n n ℂ} {B : Matrix n m ℂ} {R : Matrix m m ℂ} {H Xstar : Matrix n n ℂ}
    {r : ℕ} (hr : 2 ≤ r) (hR : R.PosDef) (hH : H.PosSemidef)
    (hTstar : spectralRadiusReal (dareClosedLoop A B R Xstar) < 1) :
    let X₀ : DareTriple n := ⟨A, dareG B R, H⟩
    let Hbf : ℕ → Matrix n n ℂ := fun k ↦ (afpiAlgTriple r X₀ k).H
    let Xpm := Matrix.hermitianLoewnerLim (dareFPI A (dareG B R) H 0)
    let Xhat₀ :=
      Matrix.hermitianSteinSeries (dareClosedLoop A B R Xstar) (dareClosedCost A B R H Xstar)
    let Xhat : ℕ → Matrix n n ℂ := afpiXhat r X₀ Xhat₀
    let XpM := Matrix.hermitianLoewnerLim (dareFPI A (dareG B R) H Xhat₀)
    ((∀ k : ℕ, Hbf k = dareFPI A (dareG B R) H 0 (r ^ k)) ∧
      (∀ k : ℕ, Hbf k = dareFPI A (dareG B R) H H (r ^ k - 1)) ∧
      Tendsto Hbf atTop (𝓝 Xpm) ∧
      Xpm ∈ dareSolSet A B R H ∧
      Xpm.PosSemidef ∧
      matrixOrderRootFactor (r : ℝ) Hbf Xpm ≤
        ENNReal.ofReal ((dareClosedLoop A B R Xpm).spectralRadiusInOpenUnitDisk ^ 2) ∧
      (dareClosedLoop A B R Xpm).spectralRadiusInOpenUnitDisk ^ 2 < 1 ∧
      ConvergesAtLeastRSuperlinearlyOrderTo (r : ℝ) Hbf Xpm) ∧
      ((∀ k : ℕ, 1 ≤ k → Xhat k = dareFPI A (dareG B R) H Xhat₀ (r ^ k)) ∧
        Tendsto Xhat atTop (𝓝 XpM) ∧
        XpM ∈ dareSolSet A B R H ∧
        XpM.PosSemidef ∧
        (spectralRadiusReal (dareClosedLoop A B R XpM) < 1 →
          matrixOrderRootFactor (r : ℝ) Xhat XpM ≤
              ENNReal.ofReal (spectralRadiusReal (dareClosedLoop A B R XpM) ^ 2) ∧
            ConvergesAtLeastRSuperlinearlyOrderTo (r : ℝ) Xhat XpM)) := by
  obtain ⟨h1, h2, _, _, h5, h6, h7, _, h9, h10, h11⟩ := thm4p2_i hr hR hH hTstar
  obtain ⟨g1, _, _, g4, g5, g6, _, g8⟩ := thm4p2_ii hr hR hH hTstar
  exact ⟨⟨h1, h2, h5, h6, h7, h9, h10, h11⟩, ⟨g1, g4, g5, g6, g8⟩⟩

/-- Counterexample on `Fin 2` to the literal `r^k - 1` exponent typo in the proof of
Theorem 4.2 (`MaxSolDARE_1022_arxiv.tex` line 1266): with `A = (1/2) • 1`, `B = 1`, `R = 1`,
`H = 1`, `Xstar = 0`, and `r = 2`, all Theorem 4.2 hypotheses hold, `Xhat₀ = (4/3) • 1`, and at
`k = 1`, `afpiXhat 2 X₀ Xhat₀ 1 = (17/15) • 1 ≠ (8/7) • 1 = dareFPI A G H Xhat₀ (2 ^ 1 - 1)`. -/
theorem afpiXhat_L1266_counterexample :
    ∃ (A B R H Xstar : Matrix (Fin 2) (Fin 2) ℂ) (r : ℕ),
      2 ≤ r ∧ R.PosDef ∧ H.PosSemidef ∧
      spectralRadiusReal (dareClosedLoop A B R Xstar) < 1 ∧
      let Xhat₀ :=
        Matrix.hermitianSteinSeries (dareClosedLoop A B R Xstar) (dareClosedCost A B R H Xstar)
      afpiXhat r ⟨A, dareG B R, H⟩ Xhat₀ 1 ≠ dareFPI A (dareG B R) H Xhat₀ (r ^ 1 - 1) := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := ((1 / 2 : ℝ) : ℂ) • 1
  let B : Matrix (Fin 2) (Fin 2) ℂ := 1
  let R : Matrix (Fin 2) (Fin 2) ℂ := 1
  let H : Matrix (Fin 2) (Fin 2) ℂ := 1
  let Xstar : Matrix (Fin 2) (Fin 2) ℂ := 0
  have hTstar : spectralRadiusReal (dareClosedLoop A B R Xstar) < 1 := by
    rw [show dareClosedLoop A B R Xstar = A by simp [Xstar]]
    exact (isComplexSchurStable_iff_spectralRadiusReal_lt_one A).mp
      (Matrix.isComplexSchurStable_smul_one (by
        rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]; norm_num))
  have hXhat₀ :
      Matrix.hermitianSteinSeries (dareClosedLoop A B R Xstar) (dareClosedCost A B R H Xstar) =
        ((4 / 3 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hT : dareClosedLoop A B R Xstar = A := by simp [Xstar]
    have hC : dareClosedCost A B R H Xstar = 1 := by simp [Xstar, dareClosedCost_def, H]
    rw [hT, hC]
    have hA_schur : A.IsComplexSchurStable :=
      (isComplexSchurStable_iff_spectralRadiusReal_lt_one A).mpr (hT ▸ hTstar)
    have hmap : Matrix.hermitianSteinMap A
        (((4 / 3 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
      rw [Matrix.hermitianSteinMap_apply]
      ext i j; fin_cases i <;> fin_cases j <;> simp [A] <;> norm_num
    exact (hA_schur.eq_hermitianSteinSeries_of_hermitianSteinMap_eq hmap).symm
  have h1G_87 :
      (1 + dareG B R * (((4 / 3 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)))⁻¹ =
        ((3 / 7 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
    (isUnit_and_inv_eq_of_mul_eq_one (by
      rw [dareG_one_right]; dsimp only [B]
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num)).2
  have hstep1 :
      dareFPI A (dareG B R) H (((4 / 3 : ℝ) : ℂ) • 1) 1 =
        ((8 / 7 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [dareFPI_succ, dareFPI_zero, dareMap_def, h1G_87]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, H] <;> norm_num
  have h1G_15 :
      (1 + dareG B R * (((8 / 7 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)))⁻¹ =
        ((7 / 15 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
    (isUnit_and_inv_eq_of_mul_eq_one (by
      rw [dareG_one_right]; dsimp only [B]
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num)).2
  have hstep2 :
      dareFPI A (dareG B R) H (((4 / 3 : ℝ) : ℂ) • 1) 2 =
        ((17 / 15 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [dareFPI_succ, hstep1, dareMap_def, h1G_15]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, H] <;> norm_num
  refine ⟨A, B, R, H, Xstar, 2, le_rfl, Matrix.PosDef.one, Matrix.PosDef.one.posSemidef,
    hTstar, ?_⟩
  dsimp only
  rw [hXhat₀]
  have hX₀_psd : (⟨A, dareG B R, H⟩ : DareTriple (Fin 2)).IsPsd :=
    DareTriple.isPsd_iff.mpr
      ⟨posSemidef_dareG B Matrix.PosSemidef.one, Matrix.PosDef.one.posSemidef⟩
  have hx0_psd : (((4 / 3 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef :=
    (Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr (by norm_num))).posSemidef
  rw [afpiXhat_eq_dareFPI (r := 2) le_rfl hX₀_psd hx0_psd (k := 1) le_rfl,
    show 2 ^ 1 = 2 from rfl, show 2 - 1 = 1 from rfl, hstep2, hstep1]
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
  norm_num at h00

end Theorem4p2

/-! ### 2. Corollary 4.3 and `L1284` Rate-Subscript Counterexample -/

section Corollary4p3

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- **Corollary 4.3(i)** (`\label{cor4p3}`, repaired `L1284` rate): assuming `2 ≤ r`, `R > 0`,
`H ≥ 0`, `(A, B)` is controllable, and $\mathcal{D}_\ge^{(2)} \cap \mathbb{N}_n \neq \emptyset$:
the sequence `Gbf k := (afpiAlgTriple r ⟨A, dareG B R, H⟩ k).G` satisfies `Gbf k =
dual2FPI A (dareG B R) H (dareG B R) (r ^ k - 1)` (and `dual2FPI A (dareG B R) H 0 (r ^ k)`),
increases monotonically to the unique almost stabilizing solution `Ginf > 0` of the second dual
DARE, and converges at least R-superlinearly of order `r` with rate bounded by
`(dual2ClosedLoop A H Ginf).spectralRadiusInOpenUnitDisk ^ 2 < 1`. If `IsUnit A`, then
`Xmm := -Ginf⁻¹` is the unique almost antistabilizing solution and minimal solution in
`dareSolSet A B R H`, with matching rate
`(dareClosedLoop A B R Xmm)⁻¹.spectralRadiusInOpenUnitDisk =
(dual2ClosedLoop A H Ginf).spectralRadiusInOpenUnitDisk`. -/
theorem cor4p3_i {A : Matrix n n ℂ} {B : Matrix n m ℂ} {R : Matrix m m ℂ} {H : Matrix n n ℂ}
    {r : ℕ} (hr : 2 ≤ r) (hR : R.PosDef) (hH : H.PosSemidef)
    (hctrl : Matrix.IsControllable A B)
    (hnonempty : ∃ S : Matrix n n ℂ, S ∈ dual2SuperSet A (dareG B R) H ∧ S.PosSemidef) :
    let X₀ : DareTriple n := ⟨A, dareG B R, H⟩
    let Gbf : ℕ → Matrix n n ℂ := fun k ↦ (afpiAlgTriple r X₀ k).G
    let Ginf := Matrix.hermitianLoewnerLim (dual2FPI A (dareG B R) H 0)
    (∀ k : ℕ, Gbf k = dual2FPI A (dareG B R) H (dareG B R) (r ^ k - 1)) ∧
      (∀ k : ℕ, Gbf k = dual2FPI A (dareG B R) H 0 (r ^ k)) ∧
      (∀ k : ℕ, (Gbf k).PosSemidef) ∧
      (∀ k : ℕ, (Gbf (k + 1) - Gbf k).PosSemidef) ∧
      Tendsto Gbf atTop (𝓝 Ginf) ∧
      Ginf.PosDef ∧
      Ginf ∈ dual2SolSet A (dareG B R) H ∧
      spectralRadiusReal (dual2ClosedLoop A H Ginf) ≤ 1 ∧
      (∀ Z ∈ dual2SolSet A (dareG B R) H,
        spectralRadiusReal (dual2ClosedLoop A H Z) ≤ 1 → Z = Ginf) ∧
      matrixOrderRootFactor (r : ℝ) Gbf Ginf ≤
        ENNReal.ofReal ((dual2ClosedLoop A H Ginf).spectralRadiusInOpenUnitDisk ^ 2) ∧
      (dual2ClosedLoop A H Ginf).spectralRadiusInOpenUnitDisk ^ 2 < 1 ∧
      ConvergesAtLeastRSuperlinearlyOrderTo (r : ℝ) Gbf Ginf ∧
      (IsUnit A →
        let Xmm := -Ginf⁻¹
        (-Xmm).PosDef ∧
          Xmm ∈ dareSolSet A B R H ∧
          IsAlmostAntistabilizingSol A B R H Xmm ∧
          (∀ S ∈ dareSolSet A B R H, (S - Xmm).PosSemidef) ∧
          (∀ S : Matrix n n ℂ, IsAlmostAntistabilizingSol A B R H S → S = Xmm) ∧
          (dual2ClosedLoop A H Ginf).spectralRadiusInOpenUnitDisk =
            (dareClosedLoop A B R Xmm)⁻¹.spectralRadiusInOpenUnitDisk ∧
          matrixOrderRootFactor (r : ℝ) Gbf Ginf ≤
            ENNReal.ofReal ((dareClosedLoop A B R Xmm)⁻¹.spectralRadiusInOpenUnitDisk ^ 2) ∧
          (dareClosedLoop A B R Xmm)⁻¹.spectralRadiusInOpenUnitDisk ^ 2 < 1) := by
  intro X₀ Gbf Ginf
  have hG_psd : (dareG B R).PosSemidef := posSemidef_dareG B hR.posSemidef
  obtain ⟨hZ_psd, hZ_mono, _, hZ_lim, hGinf_pd, hGinf_sol, hGinf_rho, hGinf_uniq,
    hrate, hrho_lt, _, hunit_fn⟩ := thm3p7 hR hH hnonempty hctrl
  have hG_self : ∀ k : ℕ, Gbf k = dual2FPI A (dareG B R) H (dareG B R) (r ^ k - 1) :=
    afpiAlgTriple_G_eq_dual2FPI_self hG_psd hH hr
  have hG_zero : ∀ k : ℕ, Gbf k = dual2FPI A (dareG B R) H 0 (r ^ k) :=
    afpiAlgTriple_G_eq_dual2FPI_zero hG_psd hH hr
  have hr_gt : 1 < r := by omega
  have hphi : Tendsto (fun k : ℕ ↦ r ^ k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hr_gt
  have hG_lim : Tendsto Gbf atTop (𝓝 Ginf) :=
    (hZ_lim.comp hphi).congr fun k ↦ (hG_zero k).symm
  have hG_fun : Gbf = fun k ↦ dual2FPI A (dareG B R) H 0 (r ^ k) := funext hG_zero
  have hord_rate :
      matrixOrderRootFactor (r : ℝ) Gbf Ginf ≤
        ENNReal.ofReal ((dual2ClosedLoop A H Ginf).spectralRadiusInOpenUnitDisk ^ 2) := by
    rw [hG_fun]
    exact matrixOrderRootFactor_pow_le hr_gt hrate
  have hsuper : ConvergesAtLeastRSuperlinearlyOrderTo (r : ℝ) Gbf Ginf :=
    convergesAtLeastRSuperlinearlyOrderTo_of_le (by exact_mod_cast hr_gt)
      (sq_nonneg _) hrho_lt hord_rate
  refine ⟨hG_self, hG_zero, fun k ↦ hG_zero k ▸ hZ_psd (r ^ k), fun k ↦ ?_,
    hG_lim, hGinf_pd, hGinf_sol, hGinf_rho, hGinf_uniq, hord_rate, hrho_lt, hsuper,
    fun hA ↦ ?_⟩
  · rw [hG_zero (k + 1), hG_zero k, dual2FPI_eq_dareFPI, dual2FPI_eq_dareFPI]
    exact dareFPI_nondecreasing_subseq_mono
      (fun m ↦ by simpa only [dual2FPI_eq_dareFPI] using hZ_mono m)
      (Nat.pow_le_pow_right (Nat.zero_lt_of_lt hr_gt) (Nat.le_succ k))
  · obtain ⟨h1, h2, h3, h4, _, h6, h7, _, h9⟩ := hunit_fn hA
    have hord_x :
        matrixOrderRootFactor (r : ℝ) Gbf Ginf ≤
          ENNReal.ofReal ((dareClosedLoop A B R (-Ginf⁻¹))⁻¹.spectralRadiusInOpenUnitDisk ^ 2) :=
      h7 ▸ hord_rate
    exact ⟨h1, h2, h3, h4, h6, h7, hord_x, h9⟩

/-- **Corollary 4.3(ii)**: under controllability of `(A, B)`, a Hermitian
closed-loop Schur-stabilizing matrix `Xstar` (`spectralRadiusReal (dareClosedLoop A B R Xstar) < 1`)
exists (Theorem 3.3), and for every such `Xstar`, `Hbf` and `Xhat` satisfy Theorem 4.2. -/
theorem cor4p3_ii {A : Matrix n n ℂ} {B : Matrix n m ℂ} {R : Matrix m m ℂ} {H : Matrix n n ℂ}
    {r : ℕ} (hr : 2 ≤ r) (hR : R.PosDef) (hH : H.PosSemidef)
    (hctrl : Matrix.IsControllable A B) :
    ∃ Xstar : Matrix n n ℂ,
      Xstar.IsHermitian ∧
      spectralRadiusReal (dareClosedLoop A B R Xstar) < 1 ∧
      let X₀ : DareTriple n := ⟨A, dareG B R, H⟩
      let Hbf : ℕ → Matrix n n ℂ := fun k ↦ (afpiAlgTriple r X₀ k).H
      let Xpm := Matrix.hermitianLoewnerLim (dareFPI A (dareG B R) H 0)
      let Xhat₀ :=
        Matrix.hermitianSteinSeries (dareClosedLoop A B R Xstar) (dareClosedCost A B R H Xstar)
      let Xhat : ℕ → Matrix n n ℂ := afpiXhat r X₀ Xhat₀
      let XpM := Matrix.hermitianLoewnerLim (dareFPI A (dareG B R) H Xhat₀)
      ((∀ k : ℕ, Hbf k = dareFPI A (dareG B R) H 0 (r ^ k)) ∧
        Tendsto Hbf atTop (𝓝 Xpm) ∧
        Xpm ∈ dareSolSet A B R H ∧
        Xpm.PosSemidef ∧
        matrixOrderRootFactor (r : ℝ) Hbf Xpm ≤
          ENNReal.ofReal ((dareClosedLoop A B R Xpm).spectralRadiusInOpenUnitDisk ^ 2) ∧
        (dareClosedLoop A B R Xpm).spectralRadiusInOpenUnitDisk ^ 2 < 1 ∧
        ConvergesAtLeastRSuperlinearlyOrderTo (r : ℝ) Hbf Xpm) ∧
        ((∀ k : ℕ, 1 ≤ k → Xhat k = dareFPI A (dareG B R) H Xhat₀ (r ^ k)) ∧
          Tendsto Xhat atTop (𝓝 XpM) ∧
          XpM ∈ dareSolSet A B R H ∧
          XpM.PosSemidef ∧
          (spectralRadiusReal (dareClosedLoop A B R XpM) < 1 →
            matrixOrderRootFactor (r : ℝ) Xhat XpM ≤
                ENNReal.ofReal (spectralRadiusReal (dareClosedLoop A B R XpM) ^ 2) ∧
              ConvergesAtLeastRSuperlinearlyOrderTo (r : ℝ) Xhat XpM)) := by
  obtain ⟨Xstar, hXstar_her, hTstar⟩ :=
    (thm3p3_i_iff_ii H hR hH).mp hctrl.isComplexStabilizable
  obtain ⟨⟨h1, _, h3, h4, h5, h6, h7, h8⟩, h_ii⟩ := thm4p2 hr hR hH hTstar
  exact ⟨Xstar, hXstar_her, hTstar, ⟨h1, h3, h4, h5, h6, h7, h8⟩, h_ii⟩

/-- **Corollary 4.3**: bundled version combining parts (i) and (ii). -/
theorem cor4p3 {A : Matrix n n ℂ} {B : Matrix n m ℂ} {R : Matrix m m ℂ} {H : Matrix n n ℂ}
    {r : ℕ} (hr : 2 ≤ r) (hR : R.PosDef) (hH : H.PosSemidef)
    (hctrl : Matrix.IsControllable A B)
    (hnonempty : ∃ S : Matrix n n ℂ, S ∈ dual2SuperSet A (dareG B R) H ∧ S.PosSemidef) :
    (let X₀ : DareTriple n := ⟨A, dareG B R, H⟩
     let Gbf : ℕ → Matrix n n ℂ := fun k ↦ (afpiAlgTriple r X₀ k).G
     let Ginf := Matrix.hermitianLoewnerLim (dual2FPI A (dareG B R) H 0)
     (∀ k : ℕ, Gbf k = dual2FPI A (dareG B R) H (dareG B R) (r ^ k - 1)) ∧
       Tendsto Gbf atTop (𝓝 Ginf) ∧
       Ginf.PosDef ∧
       Ginf ∈ dual2SolSet A (dareG B R) H ∧
       spectralRadiusReal (dual2ClosedLoop A H Ginf) ≤ 1 ∧
       matrixOrderRootFactor (r : ℝ) Gbf Ginf ≤
         ENNReal.ofReal ((dual2ClosedLoop A H Ginf).spectralRadiusInOpenUnitDisk ^ 2) ∧
       (dual2ClosedLoop A H Ginf).spectralRadiusInOpenUnitDisk ^ 2 < 1 ∧
       ConvergesAtLeastRSuperlinearlyOrderTo (r : ℝ) Gbf Ginf ∧
       (IsUnit A →
         let Xmm := -Ginf⁻¹
         (-Xmm).PosDef ∧
           Xmm ∈ dareSolSet A B R H ∧
           IsAlmostAntistabilizingSol A B R H Xmm ∧
           (∀ S : Matrix n n ℂ, IsAlmostAntistabilizingSol A B R H S → S = Xmm))) ∧
      (∀ Xstar : Matrix n n ℂ, spectralRadiusReal (dareClosedLoop A B R Xstar) < 1 →
        let X₀ : DareTriple n := ⟨A, dareG B R, H⟩
        let Hbf : ℕ → Matrix n n ℂ := fun k ↦ (afpiAlgTriple r X₀ k).H
        let Xpm := Matrix.hermitianLoewnerLim (dareFPI A (dareG B R) H 0)
        let Xhat₀ :=
          Matrix.hermitianSteinSeries (dareClosedLoop A B R Xstar) (dareClosedCost A B R H Xstar)
        let Xhat : ℕ → Matrix n n ℂ := afpiXhat r X₀ Xhat₀
        let XpM := Matrix.hermitianLoewnerLim (dareFPI A (dareG B R) H Xhat₀)
        Tendsto Hbf atTop (𝓝 Xpm) ∧
          ConvergesAtLeastRSuperlinearlyOrderTo (r : ℝ) Hbf Xpm ∧
          Tendsto Xhat atTop (𝓝 XpM) ∧
          (spectralRadiusReal (dareClosedLoop A B R XpM) < 1 →
            ConvergesAtLeastRSuperlinearlyOrderTo (r : ℝ) Xhat XpM)) ∧
      (∃ Xstar : Matrix n n ℂ, Xstar.IsHermitian ∧
        spectralRadiusReal (dareClosedLoop A B R Xstar) < 1) := by
  refine ⟨?_, fun Xstar hTstar ↦ ?_, (thm3p3_i_iff_ii H hR hH).mp hctrl.isComplexStabilizable⟩
  · obtain ⟨h1, _, _, _, h5, h6, h7, h8, _, h10, h11, h12, h13⟩ :=
      cor4p3_i hr hR hH hctrl hnonempty
    refine ⟨h1, h5, h6, h7, h8, h10, h11, h12, fun hA ↦ ?_⟩
    obtain ⟨p1, p2, p3, _, p5, _⟩ := h13 hA
    exact ⟨p1, p2, p3, p5⟩
  · obtain ⟨⟨_, _, h3, _, _, _, _, h8⟩, ⟨_, g2, _, _, g5⟩⟩ := thm4p2 hr hR hH hTstar
    exact ⟨h3, h8, g2, fun hrho ↦ (g5 hrho).2⟩

/-- Counterexample on `Fin 2` to the literal `T_{G_\infty}^{-1}` subscript typo in Corollary 4.3(i)
(`MaxSolDARE_1022_arxiv.tex` line 1284): with `A = (2 : ℂ) • 1`, `B = 1`, `R = 1`, `H = 1`, and
`r = 2`, all Corollary 4.3 hypotheses hold, `Ginf = (2 + √5) • 1`,
`(dareClosedLoop A B R Ginf)⁻¹.spectralRadiusInOpenUnitDisk ^ 2 = 0`, yet
`¬ matrixOrderRootFactor 2 Gbf Ginf ≤ 0`. -/
theorem cor4p3_rate_subscript_counterexample :
    ∃ (A B R H : Matrix (Fin 2) (Fin 2) ℂ) (r : ℕ),
      2 ≤ r ∧ IsUnit A ∧ R.PosDef ∧ H.PosSemidef ∧
      Matrix.IsControllable A B ∧
      (∃ S : Matrix (Fin 2) (Fin 2) ℂ, S ∈ dual2SuperSet A (dareG B R) H ∧ S.PosSemidef) ∧
      let Gbf := fun k ↦ (afpiAlgTriple r ⟨A, dareG B R, H⟩ k).G
      let Ginf := Matrix.hermitianLoewnerLim (dual2FPI A (dareG B R) H 0)
      ¬ matrixOrderRootFactor (r : ℝ) Gbf Ginf ≤
        ENNReal.ofReal ((dareClosedLoop A B R Ginf)⁻¹.spectralRadiusInOpenUnitDisk ^ 2) := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℂ) • 1
  let B : Matrix (Fin 2) (Fin 2) ℂ := 1
  let R : Matrix (Fin 2) (Fin 2) ℂ := 1
  let H : Matrix (Fin 2) (Fin 2) ℂ := 1
  have hA : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (by simp [A])
  have hctrl : Matrix.IsControllable A B :=
    Matrix.isControllable_iff.mpr (eq_top_iff.mpr fun x _ ↦ by
      simpa [B] using Matrix.mulVec_mem_reachableSubmodule A B x)
  have hsqrt5_gt2 : (2 : ℝ) < √5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt5_sq : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  let z_inf : ℝ := 2 + √5
  have hz_inf_pos : 0 < z_inf := by dsimp [z_inf]; positivity
  have hz_inf_quad : z_inf ^ 2 - 4 * z_inf - 1 = 0 := by
    dsimp [z_inf]; linear_combination hsqrt5_sq
  have hz_inf_fp : 4 * z_inf / (1 + z_inf) + 1 = z_inf := by
    have h1 : 1 + z_inf ≠ 0 := by positivity
    field_simp [h1]; linarith
  let Zinf_mat : Matrix (Fin 2) (Fin 2) ℂ := (Complex.ofReal z_inf • (1 : Matrix (Fin 2) (Fin 2) ℂ))
  have hZinf_pd : Zinf_mat.PosDef := Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr hz_inf_pos)
  have h1Zinf_inv :
      (1 + H * Zinf_mat)⁻¹ = (Complex.ofReal (1 + z_inf)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :=
    (isUnit_and_inv_eq_of_mul_eq_one (by
      have h1Z : 1 + H * Zinf_mat =
          Complex.ofReal (1 + z_inf) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [H, Zinf_mat, Complex.ofReal_add]
      rw [h1Z, smul_mul_smul_comm, Matrix.one_mul, ← Complex.ofReal_mul,
        mul_inv_cancel₀ (by positivity : 1 + z_inf ≠ 0), Complex.ofReal_one, one_smul])).2
  have hZinf_sol : Zinf_mat ∈ dual2SolSet A (dareG B R) H := by
    rw [mem_dual2SolSet_iff]
    refine ⟨hZinf_pd.isHermitian, isUnit_one_add_mul_of_posSemidef Matrix.PosSemidef.one
      hZinf_pd.posSemidef, ?_⟩
    rw [dual2Op_apply, dareG_one_right, h1Zinf_inv]
    have hA_coe : A = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by ext i j; simp [A]
    have hAH : Aᴴ = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [hA_coe, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]; simp
    have hscalar : (2 : ℂ) * (Complex.ofReal z_inf * (Complex.ofReal (1 + z_inf)⁻¹ * 2)) + 1 =
        Complex.ofReal z_inf := by
      have hz_eq : 2 * (z_inf * ((1 + z_inf)⁻¹ * 2)) + 1 = z_inf := by
        calc 2 * (z_inf * ((1 + z_inf)⁻¹ * 2)) + 1 = 4 * z_inf / (1 + z_inf) + 1 := by ring
          _ = z_inf := hz_inf_fp
      calc (2 : ℂ) * (Complex.ofReal z_inf * (Complex.ofReal (1 + z_inf)⁻¹ * 2)) + 1
          = Complex.ofReal (2 * (z_inf * ((1 + z_inf)⁻¹ * 2)) + 1) := by
              simp [Complex.ofReal_add, Complex.ofReal_mul]
        _ = Complex.ofReal z_inf := congrArg Complex.ofReal hz_eq
    rw [hAH, hA_coe]
    dsimp only [B, Zinf_mat]
    simp only [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.mul_smul, smul_smul]
    have hadd :
        ((2 : ℂ) * (Complex.ofReal (1 + z_inf)⁻¹ * (Complex.ofReal z_inf * 2))) •
            (1 : Matrix (Fin 2) (Fin 2) ℂ) + 1 =
          ((2 : ℂ) * (Complex.ofReal (1 + z_inf)⁻¹ * (Complex.ofReal z_inf * 2)) + 1) •
            (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [add_smul, one_smul]
    have hcomm :
        ((2 : ℂ) * (Complex.ofReal (1 + z_inf)⁻¹ * (Complex.ofReal z_inf * 2)) + 1) =
          Complex.ofReal z_inf := by
      linear_combination hscalar
    rw [hadd, hcomm]
  have hnonempty :
      ∃ S : Matrix (Fin 2) (Fin 2) ℂ, S ∈ dual2SuperSet A (dareG B R) H ∧ S.PosSemidef :=
    ⟨Zinf_mat, dual2SolSet_subset_dual2SuperSet _ _ _ hZinf_sol, hZinf_pd.posSemidef⟩
  have hlim_eq : Matrix.hermitianLoewnerLim (dual2FPI A (dareG B R) H 0) = Zinf_mat :=
    ((thm3p4_ii Matrix.PosDef.one Matrix.PosSemidef.one hnonempty hctrl).2.2.2.2.2 Zinf_mat
      hZinf_sol (by
        rw [dual2ClosedLoop_apply, h1Zinf_inv]
        have hAH : Aᴴ = (2 : ℂ) • 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
        rw [hAH]
        have hcl_eq' :
            (Complex.ofReal (1 + z_inf)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * ((2 : ℂ) • 1) =
              (Complex.ofReal (2 / (1 + z_inf)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, div_eq_mul_inv, mul_comm]
        rw [hcl_eq']
        exact ((isComplexSchurStable_iff_spectralRadiusReal_lt_one _).mp
          (Matrix.isComplexSchurStable_smul_one (by
            rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_lt_one (by positivity)]
            linarith))).le)).symm
  have hcl_Zinf :
      dareClosedLoop A B R Zinf_mat =
        (Complex.ofReal (2 / (1 + z_inf)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    rw [dareClosedLoop_eq_inv_one_add_dareG_mul A Matrix.PosDef.one
        (inDareDom_of_posSemidef Matrix.PosDef.one B hZinf_pd.posSemidef),
      dareG_one_right]
    have hinv_eq :
        (1 + B * Bᴴ * Zinf_mat)⁻¹ =
          (Complex.ofReal (1 + z_inf)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
      simpa [B, H] using h1Zinf_inv
    rw [hinv_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_two, div_eq_mul_inv, mul_comm]
  have hcl_inv :
      (dareClosedLoop A B R Zinf_mat)⁻¹ =
        (Complex.ofReal ((1 + z_inf) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :=
    (isUnit_and_inv_eq_of_mul_eq_one (by
      rw [hcl_Zinf]
      have h1C : 1 + Complex.ofReal z_inf ≠ 0 := by exact_mod_cast (by positivity : 1 + z_inf ≠ 0)
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, h1C])).2
  have hdisk_zero : (dareClosedLoop A B R Zinf_mat)⁻¹.spectralRadiusInOpenUnitDisk = 0 := by
    rw [hcl_inv]
    let c : ℂ := Complex.ofReal ((1 + z_inf) / 2)
    have hnorm_ge : 1 ≤ ‖c‖ := by
      dsimp [c]
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), one_le_div (by norm_num)]
      dsimp [z_inf]; linarith
    have hmem : ∀ lam ∈ spectrum ℂ (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)), ‖lam‖ = ‖c‖ := by
      intro lam hlam
      obtain ⟨v, hv_ne, hv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hlam
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hv_ne
      have hvi : c * v i = lam * v i := by
        simpa only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul] using
          congrFun hv i
      rw [mul_right_cancel₀ hi hvi.symm]
    rw [Matrix.spectralRadiusInOpenUnitDisk_def]
    have hempty : {lam ∈ spectrum ℂ (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) | ‖lam‖ < 1} = ∅ := by
      ext lam
      simp only [Set.mem_sep_iff, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      intro hlam
      rw [hmem lam hlam]
      exact hnorm_ge
    rw [hempty]
    simp
  let z : ℕ → ℝ := Nat.rec 0 (fun _ zk ↦ 4 * zk / (1 + zk) + 1)
  have hz_bounds : ∀ k : ℕ, 0 ≤ z k ∧ z k < z_inf := fun k ↦ by
    induction k with
    | zero => exact ⟨le_rfl, hz_inf_pos⟩
    | succ k ih =>
        have hzk0 : 0 ≤ z k := ih.1
        have h1zk : 0 < 1 + z k := by linarith
        have h1zi : 0 < 1 + z_inf := by positivity
        refine ⟨show 0 ≤ 4 * z k / (1 + z k) + 1 by positivity, ?_⟩
        dsimp [z]
        rw [← hz_inf_fp]
        have hdiff :
            (4 * z_inf / (1 + z_inf) + 1) - (4 * z k / (1 + z k) + 1) =
              4 * (z_inf - z k) / ((1 + z_inf) * (1 + z k)) := by
          field_simp [h1zk.ne', h1zi.ne']; ring
        linarith [show 0 < 4 * (z_inf - z k) / ((1 + z_inf) * (1 + z k)) by
          exact div_pos (mul_pos (by norm_num) (sub_pos.mpr ih.2)) (mul_pos h1zi h1zk)]
  have hZ_eq : ∀ k : ℕ, dual2FPI A (dareG B R) H 0 k =
      (Complex.ofReal (z k) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := fun k ↦ by
    induction k with
    | zero => simp [z]
    | succ k ih =>
        rw [dual2FPI_succ, ih, dual2Map_eq_dareMap, dareMap_def, dareG_one_right]
        have h1zk : 0 < 1 + z k := by linarith [(hz_bounds k).1]
        have hinv_k :
            (1 + H * (Complex.ofReal (z k) • (1 : Matrix (Fin 2) (Fin 2) ℂ)))⁻¹ =
              (Complex.ofReal (1 + z k)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :=
          (isUnit_and_inv_eq_of_mul_eq_one (by
            have h1Z : 1 + H * (Complex.ofReal (z k) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
                Complex.ofReal (1 + z k) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
              ext i j; fin_cases i <;> fin_cases j <;> simp [H, Complex.ofReal_add]
            rw [h1Z, smul_mul_smul_comm, Matrix.one_mul, ← Complex.ofReal_mul,
              mul_inv_cancel₀ h1zk.ne', Complex.ofReal_one, one_smul])).2
        rw [hinv_k]
        have hA_coe : A = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by ext i j; simp [A]
        have hAH : Aᴴ = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
          rw [hA_coe, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]; simp
        have hstep_zC :
            (2 : ℂ) * (Complex.ofReal (z k) * (Complex.ofReal (1 + z k)⁻¹ * 2)) + 1 =
              Complex.ofReal (4 * z k / (1 + z k) + 1) := by
          have hreal : 2 * (z k * ((1 + z k)⁻¹ * 2)) + 1 = 4 * z k / (1 + z k) + 1 := by ring
          calc (2 : ℂ) * (Complex.ofReal (z k) * (Complex.ofReal (1 + z k)⁻¹ * 2)) + 1
              = Complex.ofReal (2 * (z k * ((1 + z k)⁻¹ * 2)) + 1) := by
                  simp [Complex.ofReal_add, Complex.ofReal_mul]
            _ = Complex.ofReal (4 * z k / (1 + z k) + 1) := congrArg Complex.ofReal hreal
        have hz_succ : z (k + 1) = 4 * z k / (1 + z k) + 1 := rfl
        rw [hz_succ, Matrix.conjTranspose_conjTranspose, hAH, hA_coe]
        dsimp only [B]
        simp only [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.mul_smul, smul_smul]
        have hadd :
            ((2 : ℂ) * (Complex.ofReal (1 + z k)⁻¹ * (Complex.ofReal (z k) * 2))) •
                (1 : Matrix (Fin 2) (Fin 2) ℂ) + 1 =
              ((2 : ℂ) * (Complex.ofReal (1 + z k)⁻¹ * (Complex.ofReal (z k) * 2)) + 1) •
                (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
          rw [add_smul, one_smul]
        have hcomm :
            ((2 : ℂ) * (Complex.ofReal (1 + z k)⁻¹ * (Complex.ofReal (z k) * 2)) + 1) =
              Complex.ofReal (4 * z k / (1 + z k) + 1) := by
          linear_combination hstep_zC
        rw [hadd, hcomm]
  let ρ : ℝ := 4 / (1 + z_inf) ^ 2
  have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
  have hlow_err : ∀ m : ℕ, z_inf * ρ ^ m ≤ z_inf - z m := fun m ↦ by
    induction m with
    | zero => simp [z]
    | succ m ih =>
        have h1zm : 0 < 1 + z m := by linarith [(hz_bounds m).1]
        have h1zi : 0 < 1 + z_inf := by positivity
        have h1_le : 1 + z m ≤ 1 + z_inf := by linarith [(hz_bounds m).2]
        have hstep : z_inf - z (m + 1) = 4 * (z_inf - z m) / ((1 + z_inf) * (1 + z m)) := by
          have hz_succ : z (m + 1) = 4 * z m / (1 + z m) + 1 := rfl
          rw [hz_succ]
          conv_lhs => rw [← hz_inf_fp]
          field_simp [h1zm.ne', h1zi.ne']; ring
        have hfrac : ρ ≤ 4 / ((1 + z_inf) * (1 + z m)) := by
          dsimp [ρ]; rw [sq]
          exact div_le_div_of_nonneg_left (by norm_num)
            (mul_pos h1zi h1zm) (mul_le_mul_of_nonneg_left h1_le h1zi.le)
        calc z_inf * ρ ^ (m + 1) = (z_inf * ρ ^ m) * ρ := by rw [pow_succ, mul_assoc]
          _ ≤ (z_inf - z m) * ρ := mul_le_mul_of_nonneg_right ih hρ_pos.le
          _ ≤ (z_inf - z m) * (4 / ((1 + z_inf) * (1 + z m))) :=
                mul_le_mul_of_nonneg_left hfrac (sub_nonneg.mpr (hz_bounds m).2.le)
          _ = z_inf - z (m + 1) := by rw [hstep]; ring
  have hGbf_eq : ∀ k : ℕ,
      (afpiAlgTriple 2 ⟨A, dareG B R, H⟩ k).G = dual2FPI A (dareG B R) H 0 (2 ^ k) :=
    afpiAlgTriple_G_eq_dual2FPI_zero (posSemidef_dareG B Matrix.PosSemidef.one)
      Matrix.PosDef.one.posSemidef le_rfl
  have hnorm_err : ∀ k : ℕ,
      z_inf * ρ ^ (2 ^ k) ≤ ‖(afpiAlgTriple 2 ⟨A, dareG B R, H⟩ k).G - Zinf_mat‖ := by
    intro k
    rw [hGbf_eq k, hZ_eq (2 ^ k)]
    have hsub_mat :
        (Complex.ofReal (z (2 ^ k)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) - Zinf_mat =
          (Complex.ofReal (z (2 ^ k) - z_inf) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
      dsimp [Zinf_mat]; simp only [sub_smul]
    have h00 :
        ‖((Complex.ofReal (z (2 ^ k) - z_inf) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (0 : Fin 2) 0)‖ =
          z_inf - z (2 ^ k) := by
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      rw [Complex.norm_real, Real.norm_of_nonpos (sub_nonpos.mpr (hz_bounds (2 ^ k)).2.le), neg_sub]
    calc z_inf * ρ ^ (2 ^ k) ≤ z_inf - z (2 ^ k) := hlow_err (2 ^ k)
      _ = ‖((Complex.ofReal (z (2 ^ k) - z_inf) •
            (1 : Matrix (Fin 2) (Fin 2) ℂ)) (0 : Fin 2) 0)‖ := h00.symm
      _ ≤ ‖Complex.ofReal (z (2 ^ k) - z_inf) • (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ :=
            Matrix.norm_apply_le_l2_opNorm _ 0 0
      _ = ‖Complex.ofReal (z (2 ^ k)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Zinf_mat‖ := by
            rw [hsub_mat]
  refine ⟨A, B, R, H, 2, le_rfl, hA, Matrix.PosDef.one, Matrix.PosDef.one.posSemidef,
    hctrl, hnonempty, ?_⟩
  dsimp only
  rw [hlim_eq, hdisk_zero, zero_pow (by norm_num), ENNReal.ofReal_zero]
  intro hle0
  have hlt : matrixOrderRootFactor (2 : ℝ)
      (fun k ↦ (afpiAlgTriple 2 ⟨A, dareG B R, H⟩ k).G) Zinf_mat < ENNReal.ofReal (ρ / 2) := by
    have heq0 : matrixOrderRootFactor (2 : ℝ)
        (fun k ↦ (afpiAlgTriple 2 ⟨A, dareG B R, H⟩ k).G) Zinf_mat = 0 := le_antisymm hle0 bot_le
    rw [heq0]
    exact ENNReal.ofReal_pos.mpr (half_pos hρ_pos)
  rw [matrixOrderRootFactor_def] at hlt
  have hev := Filter.eventually_lt_of_limsup_lt hlt
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (1 / z_inf) (by norm_num : (1 : ℝ) < 2)
  let k : ℕ := max N m
  have hk_lt : ‖(afpiAlgTriple 2 ⟨A, dareG B R, H⟩ k).G - Zinf_mat‖ ^ (1 / (2 : ℝ) ^ k) < ρ / 2 :=
    (ENNReal.ofReal_lt_ofReal_iff (half_pos hρ_pos)).mp (hN k (le_max_left N m))
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos (by norm_num) k
  have hpow_eq :
      (‖(afpiAlgTriple 2 ⟨A, dareG B R, H⟩ k).G - Zinf_mat‖ ^ (1 / (2 : ℝ) ^ k)) ^
          ((2 : ℝ) ^ k) =
        ‖(afpiAlgTriple 2 ⟨A, dareG B R, H⟩ k).G - Zinf_mat‖ := by
    rw [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel h2k_pos.ne', Real.rpow_one]
  have hnorm_lt :
      ‖(afpiAlgTriple 2 ⟨A, dareG B R, H⟩ k).G - Zinf_mat‖ < (ρ / 2) ^ (2 ^ k) := by
    have hle := Real.rpow_lt_rpow (Real.rpow_nonneg (norm_nonneg _) _) hk_lt h2k_pos
    rwa [hpow_eq, show (2 : ℝ) ^ k = ((2 ^ k : ℕ) : ℝ) by norm_cast, Real.rpow_natCast] at hle
  have hlow := hnorm_err k
  have hk_le_2k : k ≤ 2 ^ k := Nat.le_of_lt Nat.lt_two_pow_self
  have h1_lt_pow : 1 / z_inf < (2 : ℝ) ^ (2 ^ k) :=
    lt_of_lt_of_le hm (pow_le_pow_right₀ (by norm_num) ((le_max_right N m).trans hk_le_2k))
  have hdiv : (ρ / 2) ^ (2 ^ k) < z_inf * ρ ^ (2 ^ k) := by
    rw [div_pow, div_lt_iff₀ (pow_pos (by norm_num) (2 ^ k))]
    have hmul_lt : 1 < z_inf * (2 : ℝ) ^ (2 ^ k) := by
      rw [mul_comm]
      exact (div_lt_iff₀ hz_inf_pos).mp h1_lt_pow
    calc ρ ^ (2 ^ k) = ρ ^ (2 ^ k) * 1 := (mul_one _).symm
      _ < ρ ^ (2 ^ k) * (z_inf * (2 : ℝ) ^ (2 ^ k)) :=
            mul_lt_mul_of_pos_left hmul_lt (pow_pos hρ_pos (2 ^ k))
      _ = z_inf * ρ ^ (2 ^ k) * 2 ^ (2 ^ k) := by ring
  linarith

end Corollary4p3

/-! ### 3. Theorem 4.4 for Negative Semidefinite Extremal Solutions -/

section Theorem4p4

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- **Theorem 4.4(i)**: assuming `2 ≤ r`, Section 3.2's standing `IsUnit A`,
`R > 0`, `H ≥ 0`, and $\mathcal{D}_\ge^{(1)} \cap \mathbb{N}_n \neq \emptyset$, initializing
`AFPI(r)` at the dual triple `⟨dual1Ahat A B R H, dual1Ghat A B R H, dual1Hhat A B R H⟩` produces
`Hbf k = (afpiAlgTriple r XhatTriple k).H` converging at least R-superlinearly of order `r` to
`-XmM` (equivalently `-Hbf k → XmM`) with rate bounded by
`(dareClosedLoop A B R XmM)⁻¹.spectralRadiusInOpenUnitDisk ^ 2 < 1`. -/
theorem thm4p4_i {A : Matrix n n ℂ} {B : Matrix n m ℂ} {R : Matrix m m ℂ} {H : Matrix n n ℂ}
    {r : ℕ} (hr : 2 ≤ r) (hA : IsUnit A) (hR : R.PosDef) (hH : H.PosSemidef)
    (hnonempty : ∃ S : Matrix n n ℂ, S ∈ dual1SuperSet A B R H ∧ S.PosSemidef) :
    let X₀ : DareTriple n := ⟨dual1Ahat A B R H, dual1Ghat A B R H, dual1Hhat A B R H⟩
    let Hbf : ℕ → Matrix n n ℂ := fun k ↦ (afpiAlgTriple r X₀ k).H
    let XmM := -Matrix.hermitianLoewnerLim
      (dareFPI (dual1Ahat A B R H) (dual1Ghat A B R H) (dual1Hhat A B R H) 0)
    (∀ k : ℕ, Hbf k = dareFPI (dual1Ahat A B R H) (dual1Ghat A B R H) (dual1Hhat A B R H) 0
        (r ^ k)) ∧
      (∀ k : ℕ, (Hbf k).PosSemidef) ∧
      (∀ k : ℕ, (Hbf (k + 1) - Hbf k).PosSemidef) ∧
      Tendsto Hbf atTop (𝓝 (-XmM)) ∧
      Tendsto (fun k ↦ -Hbf k) atTop (𝓝 XmM) ∧
      XmM ∈ dareSolSet A B R H ∧
      (-XmM).PosSemidef ∧
      (∀ S ∈ dareSolSet A B R H, (-S).PosSemidef → (XmM - S).PosSemidef) ∧
      matrixOrderRootFactor (r : ℝ) Hbf (-XmM) ≤
        ENNReal.ofReal ((dareClosedLoop A B R XmM)⁻¹.spectralRadiusInOpenUnitDisk ^ 2) ∧
      matrixOrderRootFactor (r : ℝ) (fun k ↦ -Hbf k) XmM ≤
        ENNReal.ofReal ((dareClosedLoop A B R XmM)⁻¹.spectralRadiusInOpenUnitDisk ^ 2) ∧
      (dareClosedLoop A B R XmM)⁻¹.spectralRadiusInOpenUnitDisk ^ 2 < 1 ∧
      ConvergesAtLeastRSuperlinearlyOrderTo (r : ℝ) Hbf (-XmM) ∧
      ConvergesAtLeastRSuperlinearlyOrderTo (r : ℝ) (fun k ↦ -Hbf k) XmM := by
  intro X₀ Hbf XmM
  have hGhat_psd : (dual1Ghat A B R H).PosSemidef := posSemidef_dual1Ghat A B hR hH
  have hHhat_psd : (dual1Hhat A B R H).PosSemidef := posSemidef_dual1Hhat A B hR hH
  obtain ⟨hYk_psd, hmono, hlim, hXmM_sol, hXmM_neg_psd, hmax, _, hrate, hrho_lt, _⟩ :=
    thm3p1_dual_i hA hR hH hnonempty Matrix.PosSemidef.zero (by simpa using hHhat_psd)
  have hH_eq : ∀ k : ℕ,
      Hbf k = dareFPI (dual1Ahat A B R H) (dual1Ghat A B R H) (dual1Hhat A B R H) 0 (r ^ k) :=
    afpiAlgTriple_H_eq_dareFPI_zero hGhat_psd hHhat_psd hr
  have hr_gt : 1 < r := by omega
  have hphi : Tendsto (fun k : ℕ ↦ r ^ k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hr_gt
  have hH_lim : Tendsto Hbf atTop (𝓝 (-XmM)) := (hlim.comp hphi).congr fun k ↦ (hH_eq k).symm
  have hH_fun : Hbf = fun k ↦
      dareFPI (dual1Ahat A B R H) (dual1Ghat A B R H) (dual1Hhat A B R H) 0 (r ^ k) :=
    funext hH_eq
  have hord_rate :
      matrixOrderRootFactor (r : ℝ) Hbf (-XmM) ≤
        ENNReal.ofReal ((dareClosedLoop A B R XmM)⁻¹.spectralRadiusInOpenUnitDisk ^ 2) := by
    rw [hH_fun]
    exact matrixOrderRootFactor_pow_le hr_gt hrate
  have hord_neg :
      matrixOrderRootFactor (r : ℝ) (fun k ↦ -Hbf k) XmM ≤
        ENNReal.ofReal ((dareClosedLoop A B R XmM)⁻¹.spectralRadiusInOpenUnitDisk ^ 2) := by
    conv_lhs => rw [← neg_neg XmM, matrixOrderRootFactor_neg (r : ℝ) Hbf (-XmM)]
    exact hord_rate
  have hsuper_H : ConvergesAtLeastRSuperlinearlyOrderTo (r : ℝ) Hbf (-XmM) :=
    convergesAtLeastRSuperlinearlyOrderTo_of_le (by exact_mod_cast hr_gt)
      (sq_nonneg _) hrho_lt hord_rate
  have hsuper_neg : ConvergesAtLeastRSuperlinearlyOrderTo (r : ℝ) (fun k ↦ -Hbf k) XmM :=
    convergesAtLeastRSuperlinearlyOrderTo_of_le (by exact_mod_cast hr_gt)
      (sq_nonneg _) hrho_lt hord_neg
  refine ⟨hH_eq, fun k ↦ hH_eq k ▸ hYk_psd (r ^ k), fun k ↦ ?_, hH_lim,
    by simpa only [neg_neg] using hH_lim.neg, hXmM_sol, hXmM_neg_psd, hmax,
    hord_rate, hord_neg, hrho_lt, hsuper_H, hsuper_neg⟩
  rw [hH_eq (k + 1), hH_eq k]
  exact dareFPI_nondecreasing_subseq_mono hmono (Nat.pow_le_pow_right (by omega) (Nat.le_succ k))

/-- **Theorem 4.4(ii)**: assuming `2 ≤ r`, Section 3.2's `IsUnit A`, `R > 0`,
`H ≥ 0`, the dual PBH rank condition on `0 < ‖λ‖ ≤ 1`, and a Schur-stabilizing gain `Fhat` for
`(dual1Ahat A B R H, dual1Bhat A B)` (whose existence is guaranteed by Theorem 3.1 (dual)), the
`AFPI(r)` sequence `Xhat := afpiXhat r ⟨Ahat, Ghat, Hhat⟩ Y₀` converges monotonically from above to
`-Xmm` (equivalently `-Xhat → Xmm`), and when `spectralRadiusReal (dareClosedLoop A B R Xmm)⁻¹ < 1`
(equivalently `1 < minSpectrumNorm (dareClosedLoop A B R Xmm)` on `[Nonempty n]`), converges at
least R-superlinearly of order `r` with rate `spectralRadiusReal (dareClosedLoop A B R Xmm)⁻¹ ^ 2
= (minSpectrumNorm (dareClosedLoop A B R Xmm))⁻¹ ^ 2`. -/
theorem thm4p4_ii {A : Matrix n n ℂ} {B : Matrix n m ℂ} {R : Matrix m m ℂ} {H : Matrix n n ℂ}
    {Fhat : Matrix m n ℂ} {r : ℕ} (hr : 2 ≤ r) (hA : IsUnit A) (hR : R.PosDef)
    (hH : H.PosSemidef)
    (hpbh : ∀ lam : ℂ, lam ≠ 0 → ‖lam‖ ≤ 1 →
      (Matrix.fromCols (A - lam • 1) B).rank = Fintype.card n)
    (hFhat : (dareFeedbackMat (dual1Ahat A B R H) (dual1Bhat A B) Fhat).IsComplexSchurStable) :
    let X₀ : DareTriple n := ⟨dual1Ahat A B R H, dual1Ghat A B R H, dual1Hhat A B R H⟩
    let Xhat₀ := Matrix.hermitianSteinSeries
      (dareFeedbackMat (dual1Ahat A B R H) (dual1Bhat A B) Fhat)
      (dareCostMat (dual1Hhat A B R H) (dual1Rhat A B R H) Fhat)
    let Xhat : ℕ → Matrix n n ℂ := afpiXhat r X₀ Xhat₀
    let Xmm := -Matrix.hermitianLoewnerLim
      (dareFPI (dual1Ahat A B R H) (dual1Ghat A B R H) (dual1Hhat A B R H) Xhat₀)
    (∀ k : ℕ, 1 ≤ k → Xhat k =
        dareFPI (dual1Ahat A B R H) (dual1Ghat A B R H) (dual1Hhat A B R H) Xhat₀ (r ^ k)) ∧
      (∀ k : ℕ, (Xhat k).PosSemidef) ∧
      (∀ k : ℕ, (Xhat k - Xhat (k + 1)).PosSemidef) ∧
      Tendsto Xhat atTop (𝓝 (-Xmm)) ∧
      Tendsto (fun k ↦ -Xhat k) atTop (𝓝 Xmm) ∧
      Xmm ∈ dareSolSet A B R H ∧
      (-Xmm).PosSemidef ∧
      (∀ S ∈ dareSolSet A B R H, (S - Xmm).PosSemidef) ∧
      IsAlmostAntistabilizingSol A B R H Xmm ∧
      (spectralRadiusReal (dareClosedLoop A B R Xmm)⁻¹ < 1 →
        matrixOrderRootFactor (r : ℝ) Xhat (-Xmm) ≤
            ENNReal.ofReal (spectralRadiusReal (dareClosedLoop A B R Xmm)⁻¹ ^ 2) ∧
          matrixOrderRootFactor (r : ℝ) (fun k ↦ -Xhat k) Xmm ≤
            ENNReal.ofReal (spectralRadiusReal (dareClosedLoop A B R Xmm)⁻¹ ^ 2) ∧
          (Nonempty n →
            1 < minSpectrumNorm (dareClosedLoop A B R Xmm) ∧
            spectralRadiusReal (dareClosedLoop A B R Xmm)⁻¹ ^ 2 =
              (minSpectrumNorm (dareClosedLoop A B R Xmm))⁻¹ ^ 2) ∧
          ConvergesAtLeastRSuperlinearlyOrderTo (r : ℝ) Xhat (-Xmm) ∧
          ConvergesAtLeastRSuperlinearlyOrderTo (r : ℝ) (fun k ↦ -Xhat k) Xmm) := by
  intro X₀ Xhat₀ Xhat Xmm
  have hGhat_psd : (dual1Ghat A B R H).PosSemidef := posSemidef_dual1Ghat A B hR hH
  have hHhat_psd : (dual1Hhat A B R H).PosSemidef := posSemidef_dual1Hhat A B hR hH
  have hX₀_psd : X₀.IsPsd := DareTriple.isPsd_iff.mpr ⟨hGhat_psd, hHhat_psd⟩
  obtain ⟨_, hYk_psd, hanti, hlim, hXmm_sol, hXmm_neg_psd, hmin, hcl_unit, hrho_le1,
    hrate_raw, _, _, _⟩ := thm3p1_dual_ii hA hR hH hpbh hFhat
  have hXhat₀_psd : Xhat₀.PosSemidef :=
    dareFPI_zero (dual1Ahat A B R H) (dual1Ghat A B R H) (dual1Hhat A B R H) Xhat₀ ▸ hYk_psd 0
  have hXhat_eq : ∀ k : ℕ, 1 ≤ k → Xhat k =
      dareFPI (dual1Ahat A B R H) (dual1Ghat A B R H) (dual1Hhat A B R H) Xhat₀ (r ^ k) :=
    fun k hk ↦ afpiXhat_eq_dareFPI hr hX₀_psd hXhat₀_psd hk
  have hr_gt : 1 < r := by omega
  have hphi : Tendsto (fun k : ℕ ↦ r ^ k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hr_gt
  have hev : ∀ᶠ k in atTop, Xhat k =
      dareFPI (dual1Ahat A B R H) (dual1Ghat A B R H) (dual1Hhat A B R H) Xhat₀ (r ^ k) :=
    eventually_atTop.mpr ⟨1, hXhat_eq⟩
  have hXhat_lim : Tendsto Xhat atTop (𝓝 (-Xmm)) :=
    (hlim.comp hphi).congr' (hev.mono fun k hk ↦ hk.symm)
  have hXhat_psd : ∀ k : ℕ, (Xhat k).PosSemidef := afpiXhat_isPsd hr hX₀_psd hXhat₀_psd
  have hXhat_anti : ∀ k : ℕ, (Xhat k - Xhat (k + 1)).PosSemidef := fun k ↦ by
    cases k with
    | zero =>
        rw [hXhat_eq 1 le_rfl, pow_one]
        dsimp only [Xhat]
        rw [afpiXhat_zero]
        simpa only [dareFPI_zero] using dareFPI_nonincreasing_subseq_anti hanti (Nat.zero_le r)
    | succ k =>
        rw [hXhat_eq (k + 1) (by omega), hXhat_eq (k + 2) (by omega)]
        exact dareFPI_nonincreasing_subseq_anti hanti
          (Nat.pow_le_pow_right (by omega) (Nat.le_succ (k + 1)))
  have hXmm_as : IsAlmostAntistabilizingSol A B R H Xmm :=
    isAlmostAntistabilizingSol_iff.mpr ⟨hXmm_sol, hcl_unit, hrho_le1⟩
  refine ⟨hXhat_eq, hXhat_psd, hXhat_anti, hXhat_lim, by simpa only [neg_neg] using hXhat_lim.neg,
    hXmm_sol, hXmm_neg_psd, hmin, hXmm_as, fun hrho_lt1 ↦ ?_⟩
  have hord_rate :
      matrixOrderRootFactor (r : ℝ) Xhat (-Xmm) ≤
        ENNReal.ofReal (spectralRadiusReal (dareClosedLoop A B R Xmm)⁻¹ ^ 2) :=
    matrixOrderRootFactor_eventually_pow_le hr_gt hev hrate_raw
  have hord_neg :
      matrixOrderRootFactor (r : ℝ) (fun k ↦ -Xhat k) Xmm ≤
        ENNReal.ofReal (spectralRadiusReal (dareClosedLoop A B R Xmm)⁻¹ ^ 2) := by
    conv_lhs => rw [← neg_neg Xmm, matrixOrderRootFactor_neg (r : ℝ) Xhat (-Xmm)]
    exact hord_rate
  have hrho_sq_lt1 : spectralRadiusReal (dareClosedLoop A B R Xmm)⁻¹ ^ 2 < 1 := by
    have h0 := spectralRadiusReal_nonneg (dareClosedLoop A B R Xmm)⁻¹
    nlinarith
  have hmu_eq : Nonempty n →
      1 < minSpectrumNorm (dareClosedLoop A B R Xmm) ∧
      spectralRadiusReal (dareClosedLoop A B R Xmm)⁻¹ ^ 2 =
        (minSpectrumNorm (dareClosedLoop A B R Xmm))⁻¹ ^ 2 := fun _ ↦ by
    refine ⟨?_, by rw [spectralRadiusReal_inv hcl_unit]⟩
    have hschur : ((dareClosedLoop A B R Xmm)⁻¹).IsComplexSchurStable :=
      (isComplexSchurStable_iff_spectralRadiusReal_lt_one _).mpr hrho_lt1
    exact (one_lt_minSpectrumNorm_iff_isComplexSchurStable_inv hcl_unit).mpr hschur
  have hsuper_X : ConvergesAtLeastRSuperlinearlyOrderTo (r : ℝ) Xhat (-Xmm) :=
    convergesAtLeastRSuperlinearlyOrderTo_of_le (by exact_mod_cast hr_gt)
      (sq_nonneg _) hrho_sq_lt1 hord_rate
  have hsuper_neg : ConvergesAtLeastRSuperlinearlyOrderTo (r : ℝ) (fun k ↦ -Xhat k) Xmm :=
    convergesAtLeastRSuperlinearlyOrderTo_of_le (by exact_mod_cast hr_gt)
      (sq_nonneg _) hrho_sq_lt1 hord_neg
  exact ⟨hord_rate, hord_neg, hmu_eq, hsuper_X, hsuper_neg⟩

/-- **Theorem 4.4**: bundled statement combining parts (i) and (ii), including
existence of a Schur-stabilizing gain `Fhat` for `(dual1Ahat A B R H, dual1Bhat A B)` under the
dual PBH hypothesis. -/
theorem thm4p4 {A : Matrix n n ℂ} {B : Matrix n m ℂ} {R : Matrix m m ℂ} {H : Matrix n n ℂ}
    {r : ℕ} (hr : 2 ≤ r) (hA : IsUnit A) (hR : R.PosDef) (hH : H.PosSemidef) :
    ((∃ S : Matrix n n ℂ, S ∈ dual1SuperSet A B R H ∧ S.PosSemidef) →
      let X₀ : DareTriple n := ⟨dual1Ahat A B R H, dual1Ghat A B R H, dual1Hhat A B R H⟩
      let Hbf : ℕ → Matrix n n ℂ := fun k ↦ (afpiAlgTriple r X₀ k).H
      let XmM := -Matrix.hermitianLoewnerLim
        (dareFPI (dual1Ahat A B R H) (dual1Ghat A B R H) (dual1Hhat A B R H) 0)
      Tendsto Hbf atTop (𝓝 (-XmM)) ∧
        XmM ∈ dareSolSet A B R H ∧
        (-XmM).PosSemidef ∧
        matrixOrderRootFactor (r : ℝ) Hbf (-XmM) ≤
          ENNReal.ofReal ((dareClosedLoop A B R XmM)⁻¹.spectralRadiusInOpenUnitDisk ^ 2) ∧
        (dareClosedLoop A B R XmM)⁻¹.spectralRadiusInOpenUnitDisk ^ 2 < 1 ∧
        ConvergesAtLeastRSuperlinearlyOrderTo (r : ℝ) Hbf (-XmM)) ∧
      ((∀ lam : ℂ, lam ≠ 0 → ‖lam‖ ≤ 1 →
          (Matrix.fromCols (A - lam • 1) B).rank = Fintype.card n) →
        ∃ Fhat : Matrix m n ℂ,
          (dareFeedbackMat (dual1Ahat A B R H) (dual1Bhat A B) Fhat).IsComplexSchurStable ∧
          let X₀ : DareTriple n := ⟨dual1Ahat A B R H, dual1Ghat A B R H, dual1Hhat A B R H⟩
          let Xhat₀ := Matrix.hermitianSteinSeries
            (dareFeedbackMat (dual1Ahat A B R H) (dual1Bhat A B) Fhat)
            (dareCostMat (dual1Hhat A B R H) (dual1Rhat A B R H) Fhat)
          let Xhat : ℕ → Matrix n n ℂ := afpiXhat r X₀ Xhat₀
          let Xmm := -Matrix.hermitianLoewnerLim
            (dareFPI (dual1Ahat A B R H) (dual1Ghat A B R H) (dual1Hhat A B R H) Xhat₀)
          Tendsto Xhat atTop (𝓝 (-Xmm)) ∧
            Xmm ∈ dareSolSet A B R H ∧
            (-Xmm).PosSemidef ∧
            IsAlmostAntistabilizingSol A B R H Xmm ∧
            (spectralRadiusReal (dareClosedLoop A B R Xmm)⁻¹ < 1 →
              matrixOrderRootFactor (r : ℝ) Xhat (-Xmm) ≤
                  ENNReal.ofReal (spectralRadiusReal (dareClosedLoop A B R Xmm)⁻¹ ^ 2) ∧
                ConvergesAtLeastRSuperlinearlyOrderTo (r : ℝ) Xhat (-Xmm))) := by
  refine ⟨fun hne ↦ ?_, fun hpbh ↦ ?_⟩
  · obtain ⟨_, _, _, hlim, _, hsol, hneg_psd, _, hrate, _, hlt, hsuper, _⟩ :=
      thm4p4_i hr hA hR hH hne
    exact ⟨hlim, hsol, hneg_psd, hrate, hlt, hsuper⟩
  · obtain ⟨Fhat, hFhat_schur, _⟩ := (thm3p1_dual hA hR hH).2 hpbh
    obtain ⟨_, _, _, hlim, _, hsol, hneg_psd, _, has, hfn⟩ := thm4p4_ii hr hA hR hH hpbh hFhat_schur
    exact ⟨Fhat, hFhat_schur, hlim, hsol, hneg_psd, has,
      fun hlt ↦ ⟨(hfn hlt).1, (hfn hlt).2.2.2.1⟩⟩

end Theorem4p4

/-! ### 4. Remark on Convergence Comparison (`MaxSolDARE_1022_arxiv.tex` lines 1317–1324) -/

section RemarkComparison

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

omit [DecidableEq n] [DecidableEq m] in
private lemma mulVec_eq_zero_of_re_star_dotProduct_posSemidef_eq_zero {M : Matrix n n ℂ}
    (hM : M.PosSemidef) {z : n → ℂ} (hz : (star z ⬝ᵥ (M *ᵥ z)).re = 0) :
    M *ᵥ z = 0 := by
  obtain ⟨L, rfl⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hM
  have hnorm : ‖WithLp.toLp 2 (L *ᵥ z)‖ ^ 2 = 0 := by
    have hid : (star (L *ᵥ z) ⬝ᵥ (L *ᵥ z)).re = ‖WithLp.toLp 2 (L *ᵥ z)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (star ((L *ᵥ z) i) * (L *ᵥ z) i).re = ‖(L *ᵥ z) i‖ ^ 2
      rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    calc ‖WithLp.toLp 2 (L *ᵥ z)‖ ^ 2 = (star (L *ᵥ z) ⬝ᵥ (L *ᵥ z)).re := hid.symm
      _ = (star z ⬝ᵥ ((Lᴴ * L) *ᵥ z)).re := by
            rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      _ = 0 := hz
  have hLz : L *ᵥ z = 0 := by
    have h0 : WithLp.toLp 2 (L *ᵥ z) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
    exact congrArg WithLp.ofLp h0
  rw [← Matrix.mulVec_mulVec, hLz, Matrix.mulVec_zero]

omit [DecidableEq n] in
private lemma dareG_mulVec_eq_zero_iff_conjTranspose_mulVec_eq_zero {B : Matrix n m ℂ}
    {R : Matrix m m ℂ} (hR : R.PosDef) {y : n → ℂ} :
    dareG B R *ᵥ y = 0 → Bᴴ *ᵥ y = 0 := by
  intro hy
  have hre : (star (Bᴴ *ᵥ y) ⬝ᵥ (R⁻¹ *ᵥ (Bᴴ *ᵥ y))).re = 0 := by
    have h1 : star (Bᴴ *ᵥ y) ⬝ᵥ (R⁻¹ *ᵥ (Bᴴ *ᵥ y)) = star y ⬝ᵥ (dareG B R *ᵥ y) := by
      calc star (Bᴴ *ᵥ y) ⬝ᵥ (R⁻¹ *ᵥ (Bᴴ *ᵥ y))
          = (star y ᵥ* B) ⬝ᵥ (R⁻¹ *ᵥ (Bᴴ *ᵥ y)) := by
              rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
        _ = star y ⬝ᵥ (B *ᵥ (R⁻¹ *ᵥ (Bᴴ *ᵥ y))) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = star y ⬝ᵥ (dareG B R *ᵥ y) := by
              rw [dareG_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [h1, hy, dotProduct_zero, Complex.zero_re]
  by_contra hne
  exact absurd hre (hR.inv.re_dotProduct_pos hne).ne'

/-- Strengthening under Corollary 4.3 (`L1319–1323`): under controllability of `(A, B)` and
$\mathcal{D}_\ge^{(2)} \cap \mathbb{N}_n \neq \emptyset$, the second dual closed-loop matrix
`dual2ClosedLoop A H Ginf` cannot have a unimodular eigenvalue, hence automatically satisfies
`spectralRadiusReal (dual2ClosedLoop A H Ginf) < 1`; consequently, under `IsUnit A`,
`spectralRadiusReal (dareClosedLoop A B R Xmm)⁻¹ < 1` (and `1 < minSpectrumNorm
(dareClosedLoop A B R Xmm)` on `[Nonempty n]`) also holds, so Theorem 4.4(ii) applies with
order-`r` R-superlinear convergence to `Xmm`. -/
theorem cor4p3_dual2ClosedLoop_spectralRadiusReal_lt_one
    {A : Matrix n n ℂ} {B : Matrix n m ℂ} {R : Matrix m m ℂ} {H : Matrix n n ℂ}
    (hR : R.PosDef) (hH : H.PosSemidef) (hctrl : Matrix.IsControllable A B)
    (hnonempty : ∃ S : Matrix n n ℂ, S ∈ dual2SuperSet A (dareG B R) H ∧ S.PosSemidef) :
    let Ginf := Matrix.hermitianLoewnerLim (dual2FPI A (dareG B R) H 0)
    spectralRadiusReal (dual2ClosedLoop A H Ginf) < 1 ∧
      (IsUnit A →
        let Xmm := -Ginf⁻¹
        spectralRadiusReal (dareClosedLoop A B R Xmm)⁻¹ < 1 ∧
          (Nonempty n → 1 < minSpectrumNorm (dareClosedLoop A B R Xmm))) := by
  intro Ginf
  obtain ⟨_, _, _, _, hGinf_pd, hGinf_sol, hrho_le1, _, _, _, _, hunit_fn⟩ :=
    thm3p7 hR hH hnonempty hctrl
  let W := dual2ClosedLoop A H Ginf
  have hW_lt1 : spectralRadiusReal W < 1 := by
    by_cases hne : Nonempty n
    · by_contra hge
      have hnot_schur : ¬ W.IsComplexSchurStable := by
        rwa [isComplexSchurStable_iff_spectralRadiusReal_lt_one]
      rw [Matrix.isComplexSchurStable_iff_forall_mem_spectrum_norm_lt_one] at hnot_schur
      push Not at hnot_schur
      obtain ⟨lam, hlam_mem, hlam_ge⟩ := hnot_schur
      have hlam_le : ‖lam‖ ≤ 1 := (norm_le_spectralRadiusReal hlam_mem).trans hrho_le1
      have hlam_eq1 : ‖lam‖ = 1 := le_antisymm hlam_le hlam_ge
      have hlam_ne0 : lam ≠ 0 := fun h0 ↦ by simp [h0] at hlam_eq1
      obtain ⟨y, hy_ne, hWy⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hlam_mem
      obtain ⟨_, hHG_unit, hGinf_eq⟩ := mem_dual2SolSet_iff.mp hGinf_sol
      have hGinf_her : Ginf.IsHermitian := hGinf_pd.isHermitian
      have hW_add : (1 + H * Ginf) * W = Aᴴ := by
        rw [show W = (1 + H * Ginf)⁻¹ * Aᴴ from dual2ClosedLoop_apply A H Ginf, ← Matrix.mul_assoc,
          Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hHG_unit), Matrix.one_mul]
      have hWh : Wᴴ = A * (1 + Ginf * H)⁻¹ := by
        have h1 := congrArg Matrix.conjTranspose (dual2ClosedLoop_apply A H Ginf)
        rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
          Matrix.conjTranspose_mul, hH.isHermitian.eq, hGinf_her.eq] at h1
      have hquad : Ginf - dareG B R = Wᴴ * (Ginf + Ginf * H * Ginf) * W := by
        have hstep : A * Ginf * (1 + H * Ginf)⁻¹ * Aᴴ =
            Wᴴ * (Ginf + Ginf * H * Ginf) * W := by
          have h1 : A * Ginf = Wᴴ * (1 + Ginf * H) * Ginf := by
            have hinv : Wᴴ * (1 + Ginf * H) = A := by
              have hGH_unit : IsUnit (1 + Ginf * H) := by
                have heq : (1 + H * Ginf)ᴴ = 1 + Ginf * H := by
                  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
                    hH.isHermitian.eq, hGinf_her.eq]
                rw [← heq, Matrix.isUnit_iff_isUnit_det, Matrix.det_conjTranspose]
                exact ((Matrix.isUnit_iff_isUnit_det _).mp hHG_unit).star
              rw [hWh, Matrix.mul_assoc,
                Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hGH_unit),
                Matrix.mul_one]
            rw [hinv]
          have h2 : (1 + H * Ginf)⁻¹ * Aᴴ = W := (dual2ClosedLoop_apply A H Ginf).symm
          calc A * Ginf * (1 + H * Ginf)⁻¹ * Aᴴ
              = (A * Ginf) * ((1 + H * Ginf)⁻¹ * Aᴴ) := by simp only [Matrix.mul_assoc]
            _ = (Wᴴ * (1 + Ginf * H) * Ginf) * W := by rw [h1, h2]
            _ = Wᴴ * (Ginf + Ginf * H * Ginf) * W := by
                simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_one,
                  Matrix.mul_assoc]
        calc Ginf - dareG B R = (dual2Op A (dareG B R) H Ginf) - dareG B R := by rw [← hGinf_eq]
          _ = A * Ginf * (1 + H * Ginf)⁻¹ * Aᴴ := by rw [dual2Op_apply, add_sub_cancel_right]
          _ = Wᴴ * (Ginf + Ginf * H * Ginf) * W := hstep
      have hstein : Matrix.hermitianSteinMap W Ginf = dareG B R + Wᴴ * (Ginf * H * Ginf) * W := by
        have hW_mul : Wᴴ * (Ginf + Ginf * H * Ginf) * W =
            Wᴴ * Ginf * W + Wᴴ * (Ginf * H * Ginf) * W := by
          rw [Matrix.mul_add, Matrix.add_mul]
        rw [Matrix.hermitianSteinMap_apply]
        calc Ginf - Wᴴ * Ginf * W = (Ginf - dareG B R) - Wᴴ * Ginf * W + dareG B R := by abel
          _ = dareG B R + Wᴴ * (Ginf * H * Ginf) * W := by rw [hquad, hW_mul]; abel
      have hnorm_id : (star y ⬝ᵥ (Matrix.hermitianSteinMap W Ginf *ᵥ y)).re = 0 := by
        have h1 := Matrix.star_dotProduct_hermitianSteinMap_mulVec W Ginf y
        have h2 : star (W *ᵥ y) ⬝ᵥ (Ginf *ᵥ (W *ᵥ y)) = star y ⬝ᵥ (Ginf *ᵥ y) := by
          have hlam_sq : star lam * lam = 1 := by
            rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hlam_eq1]
            norm_num
          rw [hWy, Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul,
            smul_eq_mul, smul_eq_mul, ← mul_assoc, hlam_sq, one_mul]
        rw [h2, sub_self] at h1
        rw [← h1, Complex.zero_re]
      have hG_re0 : (star y ⬝ᵥ (dareG B R *ᵥ y)).re = 0 := by
        have hG_nn : 0 ≤ (star y ⬝ᵥ (dareG B R *ᵥ y)).re :=
          (posSemidef_dareG B hR.posSemidef).re_dotProduct_nonneg y
        have hZ_psd : (Wᴴ * (Ginf * H * Ginf) * W).PosSemidef := by
          have hZHZ : (Ginf * H * Ginf).PosSemidef :=
            (show Ginf * H * Ginf = Ginfᴴ * H * Ginf by rw [hGinf_her.eq]) ▸
              hH.conjTranspose_mul_mul_same Ginf
          exact hZHZ.conjTranspose_mul_mul_same W
        have hZ_nn : 0 ≤ (star y ⬝ᵥ ((Wᴴ * (Ginf * H * Ginf) * W) *ᵥ y)).re :=
          hZ_psd.re_dotProduct_nonneg y
        rw [hstein, Matrix.add_mulVec, dotProduct_add, Complex.add_re] at hnorm_id
        linarith
      have hZ_re0 : (star y ⬝ᵥ ((Wᴴ * (Ginf * H * Ginf) * W) *ᵥ y)).re = 0 := by
        rw [hstein, Matrix.add_mulVec, dotProduct_add, Complex.add_re, hG_re0, zero_add] at hnorm_id
        exact hnorm_id
      have hG_vec0 : dareG B R *ᵥ y = 0 :=
        mulVec_eq_zero_of_re_star_dotProduct_posSemidef_eq_zero
          (posSemidef_dareG B hR.posSemidef) hG_re0
      have hBy : Bᴴ *ᵥ y = 0 := dareG_mulVec_eq_zero_iff_conjTranspose_mulVec_eq_zero hR hG_vec0
      have hH_re0 : (star (Ginf *ᵥ (W *ᵥ y)) ⬝ᵥ (H *ᵥ (Ginf *ᵥ (W *ᵥ y)))).re = 0 := by
        have h1 : star (Ginf *ᵥ (W *ᵥ y)) ⬝ᵥ (H *ᵥ (Ginf *ᵥ (W *ᵥ y))) =
            star y ⬝ᵥ ((Wᴴ * (Ginf * H * Ginf) * W) *ᵥ y) := by
          calc star (Ginf *ᵥ (W *ᵥ y)) ⬝ᵥ (H *ᵥ (Ginf *ᵥ (W *ᵥ y)))
              = (star (W *ᵥ y) ᵥ* Ginfᴴ) ⬝ᵥ (H *ᵥ (Ginf *ᵥ (W *ᵥ y))) := by
                  rw [Matrix.star_mulVec]
            _ = (star y ᵥ* (Wᴴ * Ginf)) ⬝ᵥ (H *ᵥ (Ginf *ᵥ (W *ᵥ y))) := by
                  rw [hGinf_her.eq, Matrix.star_mulVec, Matrix.vecMul_vecMul]
            _ = star y ⬝ᵥ ((Wᴴ * Ginf) *ᵥ (H *ᵥ (Ginf *ᵥ (W *ᵥ y)))) :=
                  (Matrix.dotProduct_mulVec _ _ _).symm
            _ = star y ⬝ᵥ ((Wᴴ * (Ginf * H * Ginf) * W) *ᵥ y) := by
                  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [h1, hZ_re0]
      have hHGW : H *ᵥ (Ginf *ᵥ (W *ᵥ y)) = 0 :=
        mulVec_eq_zero_of_re_star_dotProduct_posSemidef_eq_zero hH hH_re0
      have hHGy : H *ᵥ (Ginf *ᵥ y) = 0 := by
        rw [hWy, Matrix.mulVec_smul, Matrix.mulVec_smul] at hHGW
        exact (smul_eq_zero.mp hHGW).resolve_left hlam_ne0
      have hAy : Aᴴ *ᵥ y = lam • y := by
        calc Aᴴ *ᵥ y = ((1 + H * Ginf) * W) *ᵥ y := by rw [hW_add]
          _ = (1 + H * Ginf) *ᵥ (W *ᵥ y) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = (1 + H * Ginf) *ᵥ (lam • y) := by rw [hWy]
          _ = lam • ((1 + H * Ginf) *ᵥ y) := Matrix.mulVec_smul _ _ _
          _ = lam • (y + H *ᵥ (Ginf *ᵥ y)) := by
                rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
          _ = lam • y := by rw [hHGy, add_zero]
      exact Matrix.isComplexStabilizable_iff_forall_eigenvector_conjTranspose.mp
        hctrl.isComplexStabilizable lam y hlam_eq1.ge hy_ne hAy hBy
    · have : IsEmpty n := not_nonempty_iff.mp hne
      rw [Subsingleton.elim W 0, spectralRadiusReal_zero]
      exact zero_lt_one
  refine ⟨hW_lt1, fun hA ↦ ?_⟩
  obtain ⟨_, hXmm_sol, _, _, _, _, _, _, _⟩ := hunit_fn hA
  have hGinf_unit : IsUnit Ginf := hGinf_pd.isUnit
  have hXmm_compact : (-Ginf⁻¹) ∈ dareCompactSolSet A (dareG B R) H := by
    rwa [← dareSolSet_eq_dareCompactSolSet A B H hR]
  have hXmm_unit : IsUnit (-Ginf⁻¹) := by
    have : IsUnit Ginf⁻¹ := isUnit_nonsing_inv hGinf_unit
    exact this.neg
  have hneg_inv : -(-Ginf⁻¹)⁻¹ = Ginf := by
    have hmul : (-Ginf⁻¹) * (-Ginf) = 1 := by
      rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg,
        Matrix.nonsing_inv_mul Ginf ((Matrix.isUnit_iff_isUnit_det Ginf).mp hGinf_unit)]
    exact neg_eq_iff_eq_neg.mpr (isUnit_and_inv_eq_of_mul_eq_one hmul).2
  have hspec := spectrum_dual2ClosedLoop_neg_inv_eq hA hXmm_compact hXmm_unit
  have hcl_eq : dareClosedLoop A B R (-Ginf⁻¹) = (1 + dareG B R * (-Ginf⁻¹))⁻¹ * A :=
    dareClosedLoop_eq_inv_one_add_dareG_mul A hR (mem_dareSolSet_iff.mp hXmm_sol).1
  have hcl_unit : IsUnit (dareClosedLoop A B R (-Ginf⁻¹)) := hcl_eq ▸ hspec.1
  have hspec_eq :
      spectrum ℂ W = spectrum ℂ (dareClosedLoop A B R (-Ginf⁻¹))⁻¹ := by
    dsimp [W]
    rw [dual2ClosedLoop_apply, hcl_eq]
    conv_lhs => rw [← hneg_inv]
    exact hspec.2.2
  have hrho_inv_lt1 : spectralRadiusReal (dareClosedLoop A B R (-Ginf⁻¹))⁻¹ < 1 := by
    have heq : spectralRadiusReal (dareClosedLoop A B R (-Ginf⁻¹))⁻¹ = spectralRadiusReal W := by
      simp only [spectralRadiusReal_def, spectralRadius_eq_of_unital, hspec_eq]
    exact heq.symm ▸ hW_lt1
  refine ⟨hrho_inv_lt1, fun _ ↦ ?_⟩
  exact (one_lt_minSpectrumNorm_iff_isComplexSchurStable_inv hcl_unit).mpr
    ((isComplexSchurStable_iff_spectralRadiusReal_lt_one _).mpr hrho_inv_lt1)

/-- **Remark (i)** (`MaxSolDARE_1022_arxiv.tex` lines 1317–1324):
1. Under Corollary 4.3 + `IsUnit A`, `cor4p3_dual2ClosedLoop_spectralRadiusReal_lt_one` implies
   `spectralRadiusReal (dareClosedLoop A B R Xmm)⁻¹ < 1` (and `1 < minSpectrumNorm
   (dareClosedLoop A B R Xmm)` on `[Nonempty n]`), so **both** `{Gbf_k}` (Corollary 4.3) and
   `{-Xhat_k}` (Theorem 4.4(ii)) converge R-superlinearly of order `r` to `Xmm` with matching
   spectral-radius rate bound `ρ(T_{Xmm}⁻¹)^2 = ρ(W_{Ginf})^2 < 1`.
2. In Theorem 4.4(ii) without $\mathcal{D}_\ge^{(2)} \cap \mathbb{N}_n \neq \emptyset$, the
   boundary case `μ(T_{Xmm}) = 1` occurs on `A = 1, B = 1, R = 1, H = 0` (`Fin 2`), where `(A, B)`
   is controllable, `Xmm = 0`, and `minSpectrumNorm (dareClosedLoop A B R Xmm) = 1` (while
   `dual2SuperSet A (dareG B R) H ∩ PSD = ∅`). -/
theorem remark_afpi_convergence_comparison :
    (∀ {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
        {A : Matrix p p ℂ} {B : Matrix p q ℂ} {R : Matrix q q ℂ} {H : Matrix p p ℂ}
        {Fhat : Matrix q p ℂ} {r : ℕ},
        2 ≤ r → IsUnit A → R.PosDef → H.PosSemidef → Matrix.IsControllable A B →
        (∃ S : Matrix p p ℂ, S ∈ dual2SuperSet A (dareG B R) H ∧ S.PosSemidef) →
        (dareFeedbackMat (dual1Ahat A B R H) (dual1Bhat A B) Fhat).IsComplexSchurStable →
        let Gbf := fun k ↦ (afpiAlgTriple r ⟨A, dareG B R, H⟩ k).G
        let Ginf := Matrix.hermitianLoewnerLim (dual2FPI A (dareG B R) H 0)
        let X₀ : DareTriple p := ⟨dual1Ahat A B R H, dual1Ghat A B R H, dual1Hhat A B R H⟩
        let Xhat₀ := Matrix.hermitianSteinSeries
          (dareFeedbackMat (dual1Ahat A B R H) (dual1Bhat A B) Fhat)
          (dareCostMat (dual1Hhat A B R H) (dual1Rhat A B R H) Fhat)
        let Xhat := afpiXhat r X₀ Xhat₀
        let Xmm := -Matrix.hermitianLoewnerLim
          (dareFPI (dual1Ahat A B R H) (dual1Ghat A B R H) (dual1Hhat A B R H) Xhat₀)
        Xmm = -Ginf⁻¹ ∧
          ConvergesAtLeastRSuperlinearlyOrderTo (r : ℝ) Gbf Ginf ∧
          ConvergesAtLeastRSuperlinearlyOrderTo (r : ℝ) (fun k ↦ -Xhat k) Xmm ∧
          (Nonempty p → 1 < minSpectrumNorm (dareClosedLoop A B R Xmm))) ∧
      (∃ A B R H Fhat : Matrix (Fin 2) (Fin 2) ℂ,
        IsUnit A ∧ R.PosDef ∧ H.PosSemidef ∧
        (∀ lam : ℂ, lam ≠ 0 → ‖lam‖ ≤ 1 →
          (Matrix.fromCols (A - lam • 1) B).rank = 2) ∧
        (dareFeedbackMat (dual1Ahat A B R H) (dual1Bhat A B) Fhat).IsComplexSchurStable ∧
        ¬ (∃ S : Matrix (Fin 2) (Fin 2) ℂ,
            S ∈ dual2SuperSet A (dareG B R) H ∧ S.PosSemidef) ∧
        let Xhat₀ := Matrix.hermitianSteinSeries
          (dareFeedbackMat (dual1Ahat A B R H) (dual1Bhat A B) Fhat)
          (dareCostMat (dual1Hhat A B R H) (dual1Rhat A B R H) Fhat)
        let Xmm := -Matrix.hermitianLoewnerLim
          (dareFPI (dual1Ahat A B R H) (dual1Ghat A B R H) (dual1Hhat A B R H) Xhat₀)
        minSpectrumNorm (dareClosedLoop A B R Xmm) = 1) := by
  refine ⟨fun {_ _ _ _ _ _ A B R H Fhat r} hr hA hR hH hctrl hne hFhat ↦ ?_, ?_⟩
  · have hpbh : ∀ lam : ℂ, lam ≠ 0 → ‖lam‖ ≤ 1 →
        (Matrix.fromCols (A - lam • 1) B).rank = Fintype.card _ := fun lam _ _ ↦ by
      rw [Matrix.rank_eq_card_iff_vecMul_injective]
      intro v₁ v₂ heq
      have hv : (v₁ - v₂) ᵥ* Matrix.fromCols (A - lam • 1) B = 0 := by
        change v₁ ᵥ* Matrix.fromCols (A - lam • 1) B = v₂ ᵥ* Matrix.fromCols (A - lam • 1) B at heq
        rw [Matrix.sub_vecMul, heq, sub_self]
      have hAt : (v₁ - v₂) ᵥ* A = lam • (v₁ - v₂) := by
        have h1 : (v₁ - v₂) ᵥ* (A - lam • 1) = 0 := by ext j; simpa using congrFun hv (Sum.inl j)
        rwa [Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one, sub_eq_zero] at h1
      have hBt : (v₁ - v₂) ᵥ* B = 0 := by ext j; simpa using congrFun hv (Sum.inr j)
      have hpow : ∀ k : ℕ, (v₁ - v₂) ᵥ* (A ^ k * B) = 0 := fun k ↦ by
        induction k with
        | zero => simpa using hBt
        | succ k ih =>
          rw [pow_succ', Matrix.mul_assoc, ← Matrix.vecMul_vecMul, hAt, Matrix.smul_vecMul, ih,
            smul_zero]
      let S : Submodule ℂ (_ → ℂ) :=
        { carrier := {y | (v₁ - v₂) ⬝ᵥ y = 0}
          zero_mem' := by simp
          add_mem' := fun ha hb ↦ by change _ = 0; rw [dotProduct_add, ha, hb, add_zero]
          smul_mem' := fun c _ ha ↦ by change _ = 0; rw [dotProduct_smul, ha, smul_zero] }
      have hle : Matrix.reachableSubmodule A B ≤ S := by
        rw [Matrix.reachableSubmodule_def]
        refine iSup_le fun k ↦ ?_
        rintro _ ⟨u, rfl⟩
        change (v₁ - v₂) ⬝ᵥ ((A ^ k * B) *ᵥ u) = 0
        rw [Matrix.dotProduct_mulVec, hpow k, zero_dotProduct]
      exact sub_eq_zero.mp (funext fun i ↦ by
        have hi : (v₁ - v₂) ⬝ᵥ (Pi.single i (1 : ℂ)) = 0 :=
          hle (by rw [Matrix.isControllable_iff.mp hctrl]; trivial)
        simpa using hi)
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hG_sup, hunit_fn⟩ := cor4p3_i hr hR hH hctrl hne
    obtain ⟨_, hXmm1_sol, hXmm1_as, _, hXmm1_uniq, _⟩ := hunit_fn hA
    obtain ⟨_, _, _, _, _, _, _, _, hXmm2_as, hrate_fn⟩ := thm4p4_ii hr hA hR hH hpbh hFhat
    have hXmm_eq := hXmm1_uniq _ hXmm2_as
    obtain ⟨_, hrho_inv_fn⟩ := cor4p3_dual2ClosedLoop_spectralRadiusReal_lt_one hR hH hctrl hne
    have hrho2_lt1 : spectralRadiusReal (dareClosedLoop A B R _)⁻¹ < 1 :=
      hXmm_eq ▸ (hrho_inv_fn hA).1
    obtain ⟨_, _, hmu_fn, _, hneg_sup⟩ := hrate_fn hrho2_lt1
    exact ⟨hXmm_eq, hG_sup, hneg_sup, fun hp ↦ (hmu_fn hp).1⟩
  · let A : Matrix (Fin 2) (Fin 2) ℂ := 1
    let B : Matrix (Fin 2) (Fin 2) ℂ := 1
    let R : Matrix (Fin 2) (Fin 2) ℂ := 1
    let H : Matrix (Fin 2) (Fin 2) ℂ := 0
    let Fhat : Matrix (Fin 2) (Fin 2) ℂ := ((1 / 2 : ℝ) : ℂ) • 1
    have hpbh : ∀ lam : ℂ, lam ≠ 0 → ‖lam‖ ≤ 1 →
        (Matrix.fromCols (A - lam • 1) B).rank = 2 := fun lam _ _ ↦ by
      change (Matrix.fromCols (A - lam • 1) B).rank = Fintype.card (Fin 2)
      rw [Matrix.rank_eq_card_iff_vecMul_injective]
      intro v₁ v₂ h
      have hsub : (v₁ - v₂) ᵥ* Matrix.fromCols (A - lam • 1) B = 0 := by
        change v₁ ᵥ* Matrix.fromCols (A - lam • 1) B = v₂ ᵥ* Matrix.fromCols (A - lam • 1) B at h
        rw [Matrix.sub_vecMul, h, sub_self]
      ext j
      have hj := congrFun hsub (Sum.inr j)
      simp only [Matrix.vecMul, dotProduct, Matrix.fromCols_apply_inr, Matrix.one_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply, B]
        at hj
      exact sub_eq_zero.mp hj
    have hFhat_schur :
        (dareFeedbackMat (dual1Ahat A B R H) (dual1Bhat A B) Fhat).IsComplexSchurStable := by
      have heq : dareFeedbackMat (dual1Ahat A B R H) (dual1Bhat A B) Fhat =
          ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        rw [dareFeedbackMat_def, dual1Ahat_zero, dual1Bhat_def]
        dsimp [A, B, Fhat]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
      rw [heq]
      exact Matrix.isComplexSchurStable_smul_one (by
        rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]; norm_num)
    have hno_super : ¬ (∃ S : Matrix (Fin 2) (Fin 2) ℂ,
        S ∈ dual2SuperSet A (dareG B R) H ∧ S.PosSemidef) := by
      rintro ⟨S, hS, _⟩
      obtain ⟨_, _, hS_psd⟩ := mem_dual2SuperSet_iff.mp hS
      have h00 := (Complex.nonneg_iff.mp (hS_psd.diag_nonneg (i := 0))).1
      rw [dual2Op_apply, dareG_one_right] at h00
      simp [A, B, H] at h00
      norm_num at h00
    have hY₀_zero : Matrix.hermitianSteinSeries
        (dareFeedbackMat (dual1Ahat A B R H) (dual1Bhat A B) Fhat)
        (dareCostMat (dual1Hhat A B R H) (dual1Rhat A B R H) Fhat) =
        ((1 / 3 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      have heq : dareFeedbackMat (dual1Ahat A B R H) (dual1Bhat A B) Fhat =
          ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        rw [dareFeedbackMat_def, dual1Ahat_zero, dual1Bhat_def]
        dsimp [A, B, Fhat]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
      have hC : dareCostMat (dual1Hhat A B R H) (dual1Rhat A B R H) Fhat =
          ((1 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        rw [dareCostMat_def, dual1Hhat_zero, dual1Rhat_zero]
        dsimp [R, Fhat]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
      rw [heq, hC]
      have hschur : (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).IsComplexSchurStable :=
        Matrix.isComplexSchurStable_smul_one (by
          rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]; norm_num)
      refine (hschur.eq_hermitianSteinSeries_of_hermitianSteinMap_eq ?_).symm
      rw [Matrix.hermitianSteinMap_apply]
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
    have hXmm_zero :
        -Matrix.hermitianLoewnerLim
          (dareFPI (dual1Ahat A B R H) (dual1Ghat A B R H) (dual1Hhat A B R H)
            (Matrix.hermitianSteinSeries
              (dareFeedbackMat (dual1Ahat A B R H) (dual1Bhat A B) Fhat)
              (dareCostMat (dual1Hhat A B R H) (dual1Rhat A B R H) Fhat))) = 0 := by
      have hAhat : dual1Ahat A B R H = 1 := by simp [A, H]
      have hGhat : dual1Ghat A B R H = 1 := by rw [dual1Ghat_def]; simp [A, B, R, H]
      have hHhat : dual1Hhat A B R H = 0 := by simp [H]
      have hanti_eq : ∀ k : ℕ,
          dareFPI 1 1 0 (((1 / 3 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) k =
            Complex.ofReal (1 / ((k : ℝ) + 3)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
            rw [dareFPI_succ, ih, dareMap_def]
            have hkpos : (0 : ℝ) < (k : ℝ) + 3 := by positivity
            have h1k : (1 : Matrix (Fin 2) (Fin 2) ℂ) +
                (1 : Matrix (Fin 2) (Fin 2) ℂ) *
                  (Complex.ofReal (1 / ((k : ℝ) + 3)) • 1) =
                Complex.ofReal (((k : ℝ) + 4) / ((k : ℝ) + 3)) •
                  (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
              ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.ofReal_div,
                Complex.ofReal_add] <;> field_simp [hkpos.ne'] <;> ring
            have hinv_k :
                (1 + 1 * (Complex.ofReal (1 / ((k : ℝ) + 3)) •
                    (1 : Matrix (Fin 2) (Fin 2) ℂ)))⁻¹ =
                  Complex.ofReal (((k : ℝ) + 3) / ((k : ℝ) + 4)) •
                    (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
              (isUnit_and_inv_eq_of_mul_eq_one (by
                rw [h1k, smul_mul_smul_comm, Matrix.one_mul, ← Complex.ofReal_mul]
                have hmul1 : (((k : ℝ) + 4) / ((k : ℝ) + 3)) * (((k : ℝ) + 3) / ((k : ℝ) + 4)) =
                    1 := by
                  field_simp [hkpos.ne', show (k : ℝ) + 4 ≠ 0 by positivity]
                rw [hmul1, Complex.ofReal_one, one_smul])).2
            rw [hinv_k]
            simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, add_zero,
              smul_mul_smul_comm]
            rw [← Complex.ofReal_mul]
            congr 2
            push_cast
            field_simp [hkpos.ne', show (k : ℝ) + 4 ≠ 0 by positivity]
            ring
      have htend_scalar : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 3)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
      have htend :
          Tendsto (dareFPI 1 1 0 (((1 / 3 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) atTop
            (𝓝 0) := by
        have ht0 : Tendsto (fun k : ℕ ↦
            Complex.ofReal (1 / ((k : ℝ) + 3)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) atTop
              (𝓝 ((Complex.ofReal 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) :=
          (Complex.continuous_ofReal.tendsto 0 |>.comp htend_scalar).smul tendsto_const_nhds
        simp only [Complex.ofReal_zero, zero_smul] at ht0
        exact ht0.congr fun k ↦ (hanti_eq k).symm
      rw [hY₀_zero, hAhat, hGhat, hHhat, Matrix.hermitianLoewnerLim_eq_of_tendsto htend, neg_zero]
    refine ⟨A, B, R, H, Fhat, isUnit_one, Matrix.PosDef.one, Matrix.PosSemidef.zero,
      hpbh, hFhat_schur, hno_super, ?_⟩
    dsimp only
    rw [hXmm_zero]
    simp only [dareClosedLoop_zero, A]
    have hspec1 : spectrum ℂ (1 : Matrix (Fin 2) (Fin 2) ℂ) = {(1 : ℂ)} := by
      ext z
      simp only [spectrum.mem_iff, Set.mem_singleton_iff, Algebra.algebraMap_eq_smul_one]
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
        show z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - 1 = (z - 1) • 1 by rw [sub_smul, one_smul],
        Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, sq_eq_zero_iff,
        sub_eq_zero, eq_comm]
    simp [minSpectrumNorm_def, hspec1]

end RemarkComparison

end Papers.arxiv_2111_08923
