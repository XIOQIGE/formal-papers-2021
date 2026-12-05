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

public import Papers.arxiv_2111_08923.DualDARE
public import Papers.arxiv_2111_08923.NegativeExtremal
public import Papers.arxiv_2111_08923.PositiveExtremal
public import Papers.arxiv_2111_08923.SemigroupFPI

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.Topology.Instances.Matrix

/-!
# Minimal Negative Semidefinite Extremal Solution via the Second Dual DARE

Section 3.2.2 of Chiang and Fan (`arXiv:2111.08923v1`)
under standard Lean axioms:

1. **Almost antistabilizing DARE solutions** (`IsAlmostAntistabilizingSol`):
   `X ∈ dareSolSet A B R H` with `IsUnit (dareClosedLoop A B R X)` and
   `spectralRadiusReal (dareClosedLoop A B R X)⁻¹ ≤ 1` (equivalently
   `1 ≤ minSpectrumNorm (dareClosedLoop A B R X)` on `[Nonempty n]`).
2. **Lemma 3.5** (`thm3p4_i`, `thm3p4_ii`, `thm3p4_iii`, `thm3p4`):
   - Part (i): when $\mathcal{D}_\ge^{(2)} \cap \mathbb{N}_n \neq \emptyset$ and $0 \le Z_0 \le G$,
     the second dual FPI `dual2FPI A (dareG B R) H Z₀` increases monotonically to the minimal
     element $Z_\infty$ of $\mathcal{D}_\ge^{(2)} \cap \mathbb{N}_n$, with R-linear rate bounded
     by $\rho_{\mathbb{D}}(W_{Z_\infty})^2 < 1$.
   - Part (ii): when $(A, B)$ is controllable, $Z_k > 0$ for $k \ge n$ ($Z_0 = 0$) and for
     $k \ge n - 1$ ($Z_0 = G$), and $Z_\infty > 0$ is the unique almost stabilizing solution of
     the second dual DARE.
   - Part (iii): when $0 \le Z_0 \le G$ and $(A (I + Z_\infty H)^{-1}, B)$ is controllable,
     $Z_\infty > 0$ is a stabilizing solution ($\rho(W_{Z_\infty}) < 1$).
3. **Theorem 3.6** (`thm3p7` and `thm3p7_rate_subscript_counterexample`):
   assuming $(A, B)$ is controllable, $\mathcal{D}_\ge^{(2)} \cap \mathbb{N}_n \neq \emptyset$,
   and (Section 3.2 standing assumption) `IsUnit A`, $Z_0 = 0$ produces $Z_k \to Z_\infty > 0$ with
   repaired convergence rate $\rho_{\mathbb{D}}(W_{Z_\infty})^2 =
   \rho_{\mathbb{D}}(T_{X_{-,m}}^{-1})^2 < 1$, and $X_{-,m} = -Z_\infty^{-1} < 0$ is the minimal
   solution in $\mathcal{R}_=$ and unique almost antistabilizing solution. An explicit `Fin 2`
   witness refutes the literal `T_{Z_\infty}^{-1}` subscript typo (`L1061`).

## Main declarations

- `Papers.arxiv_2111_08923.IsAlmostAntistabilizingSol`,
  `Papers.arxiv_2111_08923.isAlmostAntistabilizingSol_iff_minSpectrumNorm`.
- `Papers.arxiv_2111_08923.thm3p4_i`, `Papers.arxiv_2111_08923.thm3p4_ii`,
  `Papers.arxiv_2111_08923.thm3p4_iii`, `Papers.arxiv_2111_08923.thm3p4`.
- `Papers.arxiv_2111_08923.thm3p7`,
  `Papers.arxiv_2111_08923.thm3p7_rate_subscript_counterexample`.

## Source correspondence

Anchored to `MaxSolDARE_1022_arxiv.tex`:
- Section 3.2 (`L900–903`): nonsingularity of `A`.
- Section 3.2.2 (`L985–1075`): Lemma 3.5 and Theorem 3.6.

## Formalization notes

- `L1061`: Theorem 3.6 writes $\rho_{\mathbb{D}}(T_{Z_\infty}^{-1})^2$ instead of
  $\rho_{\mathbb{D}}(W_{Z_\infty})^2 = \rho_{\mathbb{D}}(T_{X_{-,m}}^{-1})^2$
  (`thm3p7_rate_subscript_counterexample`).
See `Papers/arxiv_2111_08923/README.md`.
-/

public section

open Filter Set
open scoped Topology Matrix MatrixOrder ComplexOrder ENNReal Matrix.Norms.L2Operator

namespace Papers.arxiv_2111_08923

/-! ### 1. Almost antistabilizing solutions and dual2-to-primal reduction helpers -/

section AntistabilizingDef

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- An **almost antistabilizing solution** of the DARE (`L143–144`): `X ∈ dareSolSet A B R H`
with nonsingular closed-loop matrix `dareClosedLoop A B R X` satisfying
`spectralRadiusReal (dareClosedLoop A B R X)⁻¹ ≤ 1` (equivalently `μ(T_X) ≥ 1` on
`[Nonempty n]`). -/
def IsAlmostAntistabilizingSol (A : Matrix n n ℂ) (B : Matrix n m ℂ) (R : Matrix m m ℂ)
    (H X : Matrix n n ℂ) : Prop :=
  X ∈ dareSolSet A B R H ∧
    IsUnit (dareClosedLoop A B R X) ∧
    spectralRadiusReal (dareClosedLoop A B R X)⁻¹ ≤ 1

/-- Definitional unfolding of `IsAlmostAntistabilizingSol`. -/
theorem isAlmostAntistabilizingSol_def (A : Matrix n n ℂ) (B : Matrix n m ℂ) (R : Matrix m m ℂ)
    (H X : Matrix n n ℂ) :
    IsAlmostAntistabilizingSol A B R H X =
      (X ∈ dareSolSet A B R H ∧
        IsUnit (dareClosedLoop A B R X) ∧
        spectralRadiusReal (dareClosedLoop A B R X)⁻¹ ≤ 1) := by rfl

/-- Simplification characterization of `IsAlmostAntistabilizingSol`. -/
@[simp, grind =]
theorem isAlmostAntistabilizingSol_iff {A : Matrix n n ℂ} {B : Matrix n m ℂ} {R : Matrix m m ℂ}
    {H X : Matrix n n ℂ} :
    IsAlmostAntistabilizingSol A B R H X ↔
      X ∈ dareSolSet A B R H ∧
        IsUnit (dareClosedLoop A B R X) ∧
        spectralRadiusReal (dareClosedLoop A B R X)⁻¹ ≤ 1 := by rfl

/-- Minimum-modulus spectrum equivalence for `IsAlmostAntistabilizingSol` on `[Nonempty n]`:
`IsAlmostAntistabilizingSol A B R H X ↔ X ∈ dareSolSet A B R H ∧ 1 ≤ μ(T_X)`. -/
theorem isAlmostAntistabilizingSol_iff_minSpectrumNorm [Nonempty n]
    {A : Matrix n n ℂ} {B : Matrix n m ℂ} {R : Matrix m m ℂ} {H X : Matrix n n ℂ} :
    IsAlmostAntistabilizingSol A B R H X ↔
      X ∈ dareSolSet A B R H ∧ 1 ≤ minSpectrumNorm (dareClosedLoop A B R X) := by
  constructor
  · rintro ⟨hsol, hu, hle⟩
    exact ⟨hsol, (one_le_minSpectrumNorm_iff_spectralRadiusReal_inv_le_one hu).mpr hle⟩
  · rintro ⟨hsol, hmu⟩
    have h0_notMem : (0 : ℂ) ∉ spectrum ℂ (dareClosedLoop A B R X) := by
      intro h0
      have hle := minSpectrumNorm_le_norm h0
      rw [norm_zero] at hle
      linarith
    have hu : IsUnit (dareClosedLoop A B R X) := by
      have hneg : IsUnit (-(dareClosedLoop A B R X)) := by
        simpa only [Algebra.algebraMap_eq_smul_one, zero_smul, zero_sub] using
          spectrum.notMem_iff.mp h0_notMem
      exact (neg_neg (dareClosedLoop A B R X)) ▸ hneg.neg
    exact ⟨hsol, hu, (one_le_minSpectrumNorm_iff_spectralRadiusReal_inv_le_one hu).mp hmu⟩

end AntistabilizingDef

section Dual2Helpers

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

private lemma detU {k : Type*} [Fintype k] [DecidableEq k] {M : Matrix k k ℂ} (h : IsUnit M) :
    IsUnit M.det :=
  (Matrix.isUnit_iff_isUnit_det M).mp h

private lemma exists_dareG_eq_of_posSemidef {H : Matrix n n ℂ} (hH : H.PosSemidef) :
    ∃ L : Matrix n n ℂ, dareG L (1 : Matrix n n ℂ) = H := by
  obtain ⟨L₀, hL₀⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hH
  exact ⟨L₀ᴴ, by rw [dareG_one_right, Matrix.conjTranspose_conjTranspose, hL₀]⟩

private lemma dual2ClosedLoop_conjTranspose {A H Z : Matrix n n ℂ}
    (hH : H.IsHermitian) (hZ : Z.IsHermitian) :
    (dual2ClosedLoop A H Z)ᴴ = A * (1 + Z * H)⁻¹ := by
  rw [dual2ClosedLoop_apply, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    Matrix.conjTranspose_mul, hZ.eq, hH.eq]

omit [DecidableEq n] in
private lemma mulVec_zero_of_psd_re_zero {M : Matrix n n ℂ} (hM : M.PosSemidef) {v : n → ℂ}
    (hre : (star v ⬝ᵥ (M *ᵥ v)).re = 0) : M *ᵥ v = 0 := by
  have hnn := Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg v)
  exact hM.dotProduct_mulVec_zero_iff.mp (Complex.ext hre hnn.2.symm)

private lemma mulVec_eq_zero_of_dual2Op_mulVec_eq_zero {A : Matrix n n ℂ} {B : Matrix n m ℂ}
    {R : Matrix m m ℂ} {H Z : Matrix n n ℂ} (hR : R.PosDef) (hH : H.PosSemidef)
    (hZ : Z.PosSemidef) {v : n → ℂ} (hv : dual2Op A (dareG B R) H Z *ᵥ v = 0) :
    Bᴴ *ᵥ v = 0 ∧ Z *ᵥ (Aᴴ *ᵥ v) = 0 := by
  let G := dareG B R
  let M₁ := A * (Z * (1 + H * Z)⁻¹) * Aᴴ
  have hHZ : IsUnit (1 + H * Z) := isUnit_one_add_mul_of_posSemidef hH hZ
  have hZ_inv_psd : (Z * (1 + H * Z)⁻¹).PosSemidef := posSemidef_mul_inv_one_add_mul hH hZ
  have hM₁_psd : M₁.PosSemidef := by
    simpa [M₁, Matrix.mul_assoc] using hZ_inv_psd.conjTranspose_mul_mul_same Aᴴ
  have hG_psd : G.PosSemidef := posSemidef_dareG B hR.posSemidef
  have hsum_re : (star v ⬝ᵥ (M₁ *ᵥ v)).re + (star v ⬝ᵥ (G *ᵥ v)).re = 0 := by
    have hsplit : dual2Op A G H Z = M₁ + G := by
      rw [dual2Op_apply]; simp only [M₁, Matrix.mul_assoc]
    have h0 : (star v ⬝ᵥ (dual2Op A G H Z *ᵥ v)).re = 0 := by
      rw [hv, dotProduct_zero, Complex.zero_re]
    rwa [hsplit, Matrix.add_mulVec, dotProduct_add, Complex.add_re] at h0
  have hM₁_nn : 0 ≤ (star v ⬝ᵥ (M₁ *ᵥ v)).re := hM₁_psd.re_dotProduct_nonneg v
  have hG_nn : 0 ≤ (star v ⬝ᵥ (G *ᵥ v)).re := hG_psd.re_dotProduct_nonneg v
  have hM₁_re : (star v ⬝ᵥ (M₁ *ᵥ v)).re = 0 := by linarith
  have hG_re : (star v ⬝ᵥ (G *ᵥ v)).re = 0 := by linarith
  have hBv : Bᴴ *ᵥ v = 0 := by
    have hquad : star v ⬝ᵥ (G *ᵥ v) = star (Bᴴ *ᵥ v) ⬝ᵥ (R⁻¹ *ᵥ (Bᴴ *ᵥ v)) := by
      dsimp [G]
      rw [dareG_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec]
    rw [hquad] at hG_re
    by_contra hne
    exact absurd hG_re (hR.inv.re_dotProduct_pos hne).ne'
  have hZAv : Z *ᵥ (Aᴴ *ᵥ v) = 0 := by
    have hquad_eq := dareMap_sub_eq_closedLoopCompact_quad (1 : Matrix n n ℂ) (0 : Matrix n n ℂ)
      hH.isHermitian hZ.isHermitian hHZ
    simp only [dareMap_def, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, add_zero,
      sub_zero, dareClosedLoopCompact_def] at hquad_eq
    let u : n → ℂ := (1 + H * Z)⁻¹ *ᵥ (Aᴴ *ᵥ v)
    have hM₁_quad : star v ⬝ᵥ (M₁ *ᵥ v) =
        star u ⬝ᵥ (Z *ᵥ u) + star u ⬝ᵥ ((Z * H * Z) *ᵥ u) := by
      have hM₁_eq : M₁ = A * ((1 + H * Z)⁻¹ᴴ * (Z + Z * H * Z) * (1 + H * Z)⁻¹) * Aᴴ := by
        dsimp [M₁]; rw [hquad_eq]
      have h1 : star v ⬝ᵥ (M₁ *ᵥ v) = star u ⬝ᵥ ((Z + Z * H * Z) *ᵥ u) := by
        have hstep : M₁ *ᵥ v = (A * (1 + H * Z)⁻¹ᴴ) *ᵥ ((Z + Z * H * Z) *ᵥ u) := by
          rw [hM₁_eq]; dsimp [u]
          simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
        have hu_star : star u = star v ᵥ* (A * (1 + H * Z)⁻¹ᴴ) := by
          dsimp [u]
          rw [Matrix.star_mulVec, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
            Matrix.vecMul_vecMul]
        rw [hstep, Matrix.dotProduct_mulVec, ← hu_star]
      rw [h1, Matrix.add_mulVec, dotProduct_add]
    have hZHZ_psd : (Z * H * Z).PosSemidef := by
      have heq : Z * H * Z = Zᴴ * H * Z := by rw [hZ.isHermitian.eq]
      exact heq ▸ hH.conjTranspose_mul_mul_same Z
    rw [hM₁_quad, Complex.add_re] at hM₁_re
    have hZ_nn : 0 ≤ (star u ⬝ᵥ (Z *ᵥ u)).re := hZ.re_dotProduct_nonneg u
    have hZHZ_nn : 0 ≤ (star u ⬝ᵥ ((Z * H * Z) *ᵥ u)).re := hZHZ_psd.re_dotProduct_nonneg u
    have hZu_re : (star u ⬝ᵥ (Z *ᵥ u)).re = 0 := by linarith
    have hZu : Z *ᵥ u = 0 := mulVec_zero_of_psd_re_zero hZ hZu_re
    have hu_eq : u = Aᴴ *ᵥ v := by
      have hinv : (1 + H * Z) * (1 + H * Z)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (detU hHZ)
      calc u = u + H *ᵥ (Z *ᵥ u) := by rw [hZu, Matrix.mulVec_zero, add_zero]
        _ = (1 + H * Z) *ᵥ u := by rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
        _ = ((1 + H * Z) * (1 + H * Z)⁻¹) *ᵥ (Aᴴ *ᵥ v) := by
              dsimp [u]; rw [Matrix.mulVec_mulVec]
        _ = Aᴴ *ᵥ v := by rw [hinv, Matrix.one_mulVec]
    rwa [← hu_eq]
  exact ⟨hBv, hZAv⟩

private lemma obs_of_dual2FPI_zero_mulVec_eq_zero {A : Matrix n n ℂ} {B : Matrix n m ℂ}
    {R : Matrix m m ℂ} {H : Matrix n n ℂ} (hR : R.PosDef) (hH : H.PosSemidef) :
    ∀ (k : ℕ) (v : n → ℂ), dual2FPI A (dareG B R) H 0 k *ᵥ v = 0 →
      ∀ j < k, Bᴴ *ᵥ ((Aᴴ ^ j) *ᵥ v) = 0 := by
  intro k
  have hG_psd : (dareG B R).PosSemidef := posSemidef_dareG B hR.posSemidef
  have hZk_psd : ∀ m : ℕ, (dual2FPI A (dareG B R) H 0 m).PosSemidef := fun m ↦ by
    rw [dual2FPI_eq_dareFPI]
    exact posSemidef_dareFPI Aᴴ hH hG_psd Matrix.PosSemidef.zero m
  induction k with
  | zero => intro v _ j hj; exact absurd hj (Nat.not_lt_zero j)
  | succ k ih =>
      intro v hv j hj
      rw [dual2FPI_succ, dual2Map_eq_dareMap, ← dual2Op_def] at hv
      obtain ⟨hBv, hZk_Av⟩ :=
        mulVec_eq_zero_of_dual2Op_mulVec_eq_zero hR hH (hZk_psd k) hv
      cases j with
      | zero => simpa using hBv
      | succ j =>
          have hj' : j < k := Nat.lt_of_succ_lt_succ hj
          have h := ih (Aᴴ *ᵥ v) hZk_Av j hj'
          rwa [pow_succ, ← Matrix.mulVec_mulVec]

private lemma star_conjTranspose_mulVec_eq {p q : Type*} [Fintype q]
    (M : Matrix q p ℂ) (x : q → ℂ) :
    Mᵀ *ᵥ star x = star (Mᴴ *ᵥ x) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.conjTranspose_apply,
    Pi.star_apply, star_sum, star_mul, star_star, mul_comm]

private lemma star_pow_conjTranspose_mulVec_eq {A : Matrix n n ℂ} (j : ℕ) (v : n → ℂ) :
    (Aᵀ ^ j) *ᵥ star v = star ((Aᴴ ^ j) *ᵥ v) := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [pow_succ', pow_succ', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ih,
        star_conjTranspose_mulVec_eq]

omit [DecidableEq m] in
private lemma isControllable_iff_pbh_complex {A : Matrix n n ℂ} {B : Matrix n m ℂ} :
    Matrix.IsControllable A B ↔
      ∀ (lam : ℂ) (v : n → ℂ), v ≠ 0 → Aᵀ *ᵥ v = lam • v → Bᵀ *ᵥ v ≠ 0 := by
  refine ⟨fun hctrl lam v hv hA hB ↦ ?_, fun hpbh ↦ ?_⟩
  · have hpow : ∀ k : ℕ, v ᵥ* (A ^ k * B) = 0 := fun k ↦ by
      induction k with
      | zero => simpa [← Matrix.mulVec_transpose] using hB
      | succ k ih =>
        rw [pow_succ', Matrix.mul_assoc, ← Matrix.vecMul_vecMul, ← Matrix.mulVec_transpose A v,
          hA, Matrix.smul_vecMul, ih, smul_zero]
    let S : Submodule ℂ (n → ℂ) :=
      { carrier := {y | v ⬝ᵥ y = 0}
        zero_mem' := by simp
        add_mem' := fun ha hb ↦ by change _ = 0; rw [dotProduct_add, ha, hb, add_zero]
        smul_mem' := fun c _ ha ↦ by change _ = 0; rw [dotProduct_smul, ha, smul_zero] }
    have hle : Matrix.reachableSubmodule A B ≤ S := by
      rw [Matrix.reachableSubmodule_def]
      refine iSup_le fun k ↦ ?_
      rintro _ ⟨u, rfl⟩
      change v ⬝ᵥ ((A ^ k * B) *ᵥ u) = 0
      rw [Matrix.dotProduct_mulVec, hpow k, zero_dotProduct]
    refine hv (funext fun i ↦ ?_)
    have hi : v ⬝ᵥ (Pi.single i (1 : ℂ)) = 0 :=
      hle (by rw [Matrix.isControllable_iff.mp hctrl]; trivial)
    simpa using hi
  · by_contra hnot
    have hlt : Matrix.reachableSubmodule A B < ⊤ :=
      lt_top_iff_ne_top.mpr (mt Matrix.isControllable_iff.mpr hnot)
    obtain ⟨φ, hφ_ne, hφ_le⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
    let W : Submodule ℂ (n → ℂ) :=
      { carrier := {v : n → ℂ | ∀ x ∈ Matrix.reachableSubmodule A B, v ⬝ᵥ x = 0}
        zero_mem' := fun x _ ↦ by simp
        add_mem' := fun ha hb x hx ↦ by rw [add_dotProduct, ha x hx, hb x hx, add_zero]
        smul_mem' := fun c _ ha x hx ↦ by rw [smul_dotProduct, ha x hx, smul_zero] }
    have hW_ne : W ≠ ⊥ := by
      let v₀ : n → ℂ := fun i ↦ φ (Pi.single i 1)
      have hv₀_mem : v₀ ∈ W := by
        intro x hx
        have hfx : v₀ ⬝ᵥ x = φ x := by
          have hx_sum : x = ∑ i, x i • Pi.single i (1 : ℂ) := by
            ext j; simp [Finset.sum_apply, Pi.single_apply]
          calc v₀ ⬝ᵥ x = ∑ i, x i * φ (Pi.single i 1) := by
                  simp [dotProduct, v₀, mul_comm]
            _ = φ (∑ i, x i • Pi.single i (1 : ℂ)) := by
                  simp [map_sum, map_smul, smul_eq_mul]
            _ = φ x := by rw [← hx_sum]
        rw [hfx, LinearMap.mem_ker.mp (hφ_le hx)]
      have hv₀_ne : v₀ ≠ 0 := by
        intro h0
        apply hφ_ne
        refine LinearMap.ext fun x ↦ ?_
        have hx_sum : x = ∑ i, x i • Pi.single i (1 : ℂ) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        rw [hx_sum, map_sum, LinearMap.zero_apply]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [map_smul, show φ (Pi.single i 1) = 0 from congrFun h0 i, smul_zero]
      exact fun hbot ↦ hv₀_ne (by rwa [hbot] at hv₀_mem)
    have _ : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW_ne
    have hW_inv : ∀ v ∈ W, Aᵀ *ᵥ v ∈ W := by
      intro v hv x hx
      have hAx : A *ᵥ x ∈ Matrix.reachableSubmodule A B :=
        Matrix.map_mulVecLin_reachableSubmodule_le A B ⟨x, hx, rfl⟩
      calc (Aᵀ *ᵥ v) ⬝ᵥ x = (v ᵥ* A) ⬝ᵥ x := by rw [Matrix.mulVec_transpose]
        _ = v ⬝ᵥ (A *ᵥ x) := (Matrix.dotProduct_mulVec v A x).symm
        _ = 0 := hv (A *ᵥ x) hAx
    let g : Module.End ℂ W := Aᵀ.mulVecLin.restrict hW_inv
    obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue g
    obtain ⟨⟨v, hvW⟩, hv_eig⟩ := hlam.exists_hasEigenvector
    have hv_ne : v ≠ 0 := fun h0 ↦ hv_eig.2 (Subtype.ext h0)
    have hvA : Aᵀ *ᵥ v = lam • v := congrArg Subtype.val hv_eig.apply_eq_smul
    have hvB : Bᵀ *ᵥ v = 0 := by
      classical
      ext j
      have hj := hvW (B *ᵥ Pi.single j 1) (Matrix.mulVec_mem_reachableSubmodule A B _)
      rw [Matrix.dotProduct_mulVec] at hj
      simpa [Matrix.mulVec_transpose, dotProduct, Pi.single_apply] using hj
    exact hpbh lam v hv_ne hvA hvB

omit [DecidableEq m] in
private lemma isControllable_iff_pbh_conjTranspose {A : Matrix n n ℂ} {B : Matrix n m ℂ} :
    Matrix.IsControllable A B ↔
      ∀ (lam : ℂ) (v : n → ℂ), v ≠ 0 → Aᴴ *ᵥ v = lam • v → Bᴴ *ᵥ v ≠ 0 := by
  rw [isControllable_iff_pbh_complex]
  constructor
  · intro h lam v hv_ne hAv hBv
    have hstar_ne : star v ≠ 0 := fun h0 ↦ hv_ne (star_eq_zero.mp h0)
    have hA_t : Aᵀ *ᵥ star v = star lam • star v := by
      rw [star_conjTranspose_mulVec_eq, hAv, star_smul]
    have hB_t : Bᵀ *ᵥ star v = 0 := by
      rw [star_conjTranspose_mulVec_eq, hBv, star_zero]
    exact h (star lam) (star v) hstar_ne hA_t hB_t
  · intro h lam v hv_ne hAv hBv
    have hstar_ne : star v ≠ 0 := fun h0 ↦ hv_ne (star_eq_zero.mp h0)
    have hA_h : Aᴴ *ᵥ star v = star lam • star v := by
      calc Aᴴ *ᵥ star v = star (star (Aᴴ *ᵥ star v)) := (star_star _).symm
        _ = star (Aᵀ *ᵥ star (star v)) := by rw [← star_conjTranspose_mulVec_eq]
        _ = star (Aᵀ *ᵥ v) := by rw [star_star]
        _ = star lam • star v := by rw [hAv, star_smul]
    have hB_h : Bᴴ *ᵥ star v = 0 := by
      calc Bᴴ *ᵥ star v = star (star (Bᴴ *ᵥ star v)) := (star_star _).symm
        _ = star (Bᵀ *ᵥ star (star v)) := by rw [← star_conjTranspose_mulVec_eq]
        _ = star (Bᵀ *ᵥ v) := by rw [star_star]
        _ = 0 := by rw [hBv, star_zero]
    exact h (star lam) (star v) hstar_ne hA_h hB_h

private lemma dual2FPI_zero_posDef_of_isControllable {A : Matrix n n ℂ} {B : Matrix n m ℂ}
    {R : Matrix m m ℂ} {H : Matrix n n ℂ} (hR : R.PosDef) (hH : H.PosSemidef)
    (hctrl : Matrix.IsControllable A B) {k : ℕ} (hk : Fintype.card n ≤ k) :
    (dual2FPI A (dareG B R) H 0 k).PosDef := by
  have hG_psd : (dareG B R).PosSemidef := posSemidef_dareG B hR.posSemidef
  have hZk_psd : (dual2FPI A (dareG B R) H 0 k).PosSemidef := by
    rw [dual2FPI_eq_dareFPI]
    exact posSemidef_dareFPI Aᴴ hH hG_psd Matrix.PosSemidef.zero k
  rw [hZk_psd.posDef_iff_mulVec_injective]
  intro v₁ v₂ heq
  have hv_zero : dual2FPI A (dareG B R) H 0 k *ᵥ (v₁ - v₂) = 0 := by
    rw [Matrix.mulVec_sub, heq, sub_self]
  have hobs_j : ∀ j < Fintype.card n, Bᴴ *ᵥ ((Aᴴ ^ j) *ᵥ (v₁ - v₂)) = 0 := fun j hj ↦
    obs_of_dual2FPI_zero_mulVec_eq_zero hR hH k (v₁ - v₂) hv_zero j (lt_of_lt_of_le hj hk)
  have hmem : star (v₁ - v₂) ∈ Matrix.unobservableSubmoduleUpTo Aᵀ Bᵀ (Fintype.card n) := by
    rw [Matrix.mem_unobservableSubmoduleUpTo_iff]
    intro j hj
    rw [← Matrix.mulVec_mulVec, star_pow_conjTranspose_mulVec_eq, star_conjTranspose_mulVec_eq,
      hobs_j j hj, star_zero]
  rw [Matrix.unobservableSubmoduleUpTo_card] at hmem
  let S : Submodule ℂ (n → ℂ) :=
    { carrier := {y | star (v₁ - v₂) ⬝ᵥ y = 0}
      zero_mem' := by simp
      add_mem' := fun ha hb ↦ by change _ = 0; rw [dotProduct_add, ha, hb, add_zero]
      smul_mem' := fun c _ ha ↦ by change _ = 0; rw [dotProduct_smul, ha, smul_zero] }
  have hle : Matrix.reachableSubmodule A B ≤ S := by
    rw [Matrix.reachableSubmodule_def]
    refine iSup_le fun j ↦ ?_
    rintro _ ⟨u, rfl⟩
    have hj := (Matrix.mem_unobservableSubmodule_iff.mp hmem) j
    rw [← Matrix.transpose_pow, ← Matrix.transpose_mul, Matrix.mulVec_transpose] at hj
    change star (v₁ - v₂) ⬝ᵥ ((A ^ j * B) *ᵥ u) = 0
    rw [Matrix.dotProduct_mulVec, hj, zero_dotProduct]
  have hstar0 : star (v₁ - v₂) = 0 := funext fun i ↦ by
    have hi : star (v₁ - v₂) ⬝ᵥ (Pi.single i (1 : ℂ)) = 0 :=
      hle (by rw [Matrix.isControllable_iff.mp hctrl]; trivial)
    simpa using hi
  exact sub_eq_zero.mp (star_eq_zero.mp hstar0)

private lemma isComplexStabilizable_conjTranspose_of_posDef_mem_dual2SolSet
    {A : Matrix n n ℂ} {B : Matrix n m ℂ} {R : Matrix m m ℂ} {H L Z : Matrix n n ℂ}
    (hR : R.PosDef) (hH : H.PosSemidef) (hHL : dareG L (1 : Matrix n n ℂ) = H)
    (hctrl : Matrix.IsControllable A B)
    (hZ : Z ∈ dual2SolSet A (dareG B R) H) (hZ_pd : Z.PosDef) :
    Matrix.IsComplexStabilizable Aᴴ L := by
  rw [Matrix.isComplexStabilizable_iff_forall_eigenvector_conjTranspose]
  intro lam v hlam_ge hv_ne hAv hLv
  rw [Matrix.conjTranspose_conjTranspose] at hAv
  have hlam_ne : lam ≠ 0 := fun h0 ↦ by simp [h0] at hlam_ge; norm_num at hlam_ge
  have hHv : H *ᵥ v = 0 := by
    rw [← hHL, dareG_one_right, ← Matrix.mulVec_mulVec, hLv, Matrix.mulVec_zero]
  let M : Matrix n n ℂ := Z⁻¹ + H
  have hZ_unit : IsUnit Z := hZ_pd.isUnit
  have hM_pd : M.PosDef := hZ_pd.inv.add_posSemidef hH
  have hM_inv : M⁻¹ = Z * (1 + H * Z)⁻¹ := by
    have hHZ : IsUnit (1 + H * Z) := isUnit_one_add_mul_of_posSemidef hH hZ_pd.posSemidef
    have hMZ : M * Z = 1 + H * Z := by
      dsimp [M]
      rw [Matrix.add_mul, Matrix.nonsing_inv_mul Z (detU hZ_unit), add_comm]
    refine (isUnit_and_inv_eq_of_mul_eq_one (M := M) (N := Z * (1 + H * Z)⁻¹) ?_).2
    rw [← Matrix.mul_assoc, hMZ, Matrix.mul_nonsing_inv _ (detU hHZ)]
  have hZ_eq : Z = A * M⁻¹ * Aᴴ + dareG B R := by
    have hsol := (mem_dual2SolSet_iff.mp hZ).2.2
    rw [dual2Op_apply] at hsol
    simpa only [Matrix.mul_assoc, hM_inv] using hsol
  let w₁ : n → ℂ := (-lam) • (Z⁻¹ *ᵥ v)
  let y : n → ℂ := M⁻¹ *ᵥ (Aᴴ *ᵥ w₁) + v
  have hquad_lhs_eq :
      star y ⬝ᵥ (M *ᵥ y) + star w₁ ⬝ᵥ (dareG B R *ᵥ w₁) =
        star w₁ ⬝ᵥ (Z *ᵥ w₁) + star w₁ ⬝ᵥ (A *ᵥ v) + star v ⬝ᵥ (Aᴴ *ᵥ w₁) +
          star v ⬝ᵥ (M *ᵥ v) := by
    have hMy : M *ᵥ y = Aᴴ *ᵥ w₁ + M *ᵥ v := by
      dsimp [y]
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv M (detU hM_pd.isUnit), Matrix.one_mulVec]
    have hyM_step : star (M⁻¹ *ᵥ (Aᴴ *ᵥ w₁)) ⬝ᵥ (Aᴴ *ᵥ w₁) =
        star w₁ ⬝ᵥ ((A * M⁻¹ * Aᴴ) *ᵥ w₁) := by
      calc star (M⁻¹ *ᵥ (Aᴴ *ᵥ w₁)) ⬝ᵥ (Aᴴ *ᵥ w₁)
          = (star (Aᴴ *ᵥ w₁) ᵥ* M⁻¹ᴴ) ⬝ᵥ (Aᴴ *ᵥ w₁) := by rw [Matrix.star_mulVec]
        _ = star (Aᴴ *ᵥ w₁) ⬝ᵥ (M⁻¹ *ᵥ (Aᴴ *ᵥ w₁)) := by
              rw [hM_pd.isHermitian.inv.eq, (Matrix.dotProduct_mulVec _ _ _).symm]
        _ = (star w₁ ᵥ* A) ⬝ᵥ (M⁻¹ *ᵥ (Aᴴ *ᵥ w₁)) := by
              rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
        _ = star w₁ ⬝ᵥ ((A * M⁻¹ * Aᴴ) *ᵥ w₁) := by
              rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
                Matrix.mul_assoc]
    have hy_v_A : star (M⁻¹ *ᵥ (Aᴴ *ᵥ w₁)) ⬝ᵥ (M *ᵥ v) = star w₁ ⬝ᵥ (A *ᵥ v) := by
      calc star (M⁻¹ *ᵥ (Aᴴ *ᵥ w₁)) ⬝ᵥ (M *ᵥ v)
          = (star (Aᴴ *ᵥ w₁) ᵥ* M⁻¹ᴴ) ⬝ᵥ (M *ᵥ v) := by rw [Matrix.star_mulVec]
        _ = star (Aᴴ *ᵥ w₁) ⬝ᵥ ((M⁻¹ * M) *ᵥ v) := by
              rw [hM_pd.isHermitian.inv.eq, (Matrix.dotProduct_mulVec _ _ _).symm,
                Matrix.mulVec_mulVec]
        _ = (star w₁ ᵥ* A) ⬝ᵥ v := by
              rw [Matrix.nonsing_inv_mul M (detU hM_pd.isUnit), Matrix.one_mulVec,
                Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
        _ = star w₁ ⬝ᵥ (A *ᵥ v) := (Matrix.dotProduct_mulVec _ _ _).symm
    have hv_M_inv : star v ⬝ᵥ (M *ᵥ (M⁻¹ *ᵥ (Aᴴ *ᵥ w₁))) = star v ⬝ᵥ (Aᴴ *ᵥ w₁) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M (detU hM_pd.isUnit), Matrix.one_mulVec]
    have hyM_exp : star y ⬝ᵥ (M *ᵥ y) =
        star w₁ ⬝ᵥ ((A * M⁻¹ * Aᴴ) *ᵥ w₁) + star w₁ ⬝ᵥ (A *ᵥ v) + star v ⬝ᵥ (Aᴴ *ᵥ w₁) +
          star v ⬝ᵥ (M *ᵥ v) := by
      have h1 : star y ⬝ᵥ (M *ᵥ y) =
          star (M⁻¹ *ᵥ (Aᴴ *ᵥ w₁)) ⬝ᵥ (Aᴴ *ᵥ w₁ + M *ᵥ v) +
            star v ⬝ᵥ (M *ᵥ (M⁻¹ *ᵥ (Aᴴ *ᵥ w₁) + v)) := by
        calc star y ⬝ᵥ (M *ᵥ y)
            = star (M⁻¹ *ᵥ (Aᴴ *ᵥ w₁)) ⬝ᵥ (M *ᵥ y) + star v ⬝ᵥ (M *ᵥ y) := by
                dsimp [y]; rw [star_add, add_dotProduct]
          _ = star (M⁻¹ *ᵥ (Aᴴ *ᵥ w₁)) ⬝ᵥ (Aᴴ *ᵥ w₁ + M *ᵥ v) +
                star v ⬝ᵥ (M *ᵥ (M⁻¹ *ᵥ (Aᴴ *ᵥ w₁) + v)) := by rw [hMy]
      rw [h1, dotProduct_add, Matrix.mulVec_add, dotProduct_add, hyM_step, hy_v_A, hv_M_inv]
      ring
    have hZ_split : star w₁ ⬝ᵥ (Z *ᵥ w₁) =
        star w₁ ⬝ᵥ ((A * M⁻¹ * Aᴴ) *ᵥ w₁) + star w₁ ⬝ᵥ (dareG B R *ᵥ w₁) := by
      conv_lhs => rw [hZ_eq, Matrix.add_mulVec, dotProduct_add]
    rw [hyM_exp, hZ_split]
    ring
  have hZw₁ : Z *ᵥ w₁ = (-lam) • v := by
    dsimp [w₁]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv Z (detU hZ_unit), Matrix.one_mulVec]
  have hstar_lam : star lam * lam = ((‖lam‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hquad_12 : star w₁ ⬝ᵥ (Z *ᵥ w₁) + star w₁ ⬝ᵥ (A *ᵥ v) = 0 := by
    rw [hZw₁, hAv]
    dsimp [w₁]
    simp only [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  have hquad_3 : star v ⬝ᵥ (Aᴴ *ᵥ w₁) = -(((‖lam‖ ^ 2 : ℝ) : ℂ) * (star v ⬝ᵥ (Z⁻¹ *ᵥ v))) := by
    have hA_adj : star v ⬝ᵥ (Aᴴ *ᵥ w₁) = star (A *ᵥ v) ⬝ᵥ w₁ := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
    rw [hA_adj, hAv]
    dsimp [w₁]
    rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      mul_neg, hstar_lam, neg_mul]
  have hquad_4 : star v ⬝ᵥ (M *ᵥ v) = star v ⬝ᵥ (Z⁻¹ *ᵥ v) := by
    dsimp [M]
    rw [Matrix.add_mulVec, dotProduct_add, hHv, dotProduct_zero, add_zero]
  have hrhs_re : (star w₁ ⬝ᵥ (Z *ᵥ w₁) + star w₁ ⬝ᵥ (A *ᵥ v) + star v ⬝ᵥ (Aᴴ *ᵥ w₁) +
      star v ⬝ᵥ (M *ᵥ v)).re = (1 - ‖lam‖ ^ 2) * (star v ⬝ᵥ (Z⁻¹ *ᵥ v)).re := by
    rw [hquad_12, zero_add, hquad_3, hquad_4]
    have him : (star v ⬝ᵥ (Z⁻¹ *ᵥ v)).im = 0 :=
      (Complex.nonneg_iff.mp (hZ_pd.inv.posSemidef.dotProduct_mulVec_nonneg v)).2.symm
    rw [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    ring
  have hG_psd : (dareG B R).PosSemidef := posSemidef_dareG B hR.posSemidef
  have hy_re : 0 ≤ (star y ⬝ᵥ (M *ᵥ y)).re := hM_pd.posSemidef.re_dotProduct_nonneg y
  have hw_re : 0 ≤ (star w₁ ⬝ᵥ (dareG B R *ᵥ w₁)).re := hG_psd.re_dotProduct_nonneg w₁
  have hZinv_pos : 0 < (star v ⬝ᵥ (Z⁻¹ *ᵥ v)).re := hZ_pd.inv.re_dotProduct_pos hv_ne
  have hlam_sq_ge : 1 ≤ ‖lam‖ ^ 2 := by nlinarith [norm_nonneg lam]
  have hrhs_nonpos : (1 - ‖lam‖ ^ 2) * (star v ⬝ᵥ (Z⁻¹ *ᵥ v)).re ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) hZinv_pos.le
  have hlhs_re : (star y ⬝ᵥ (M *ᵥ y)).re + (star w₁ ⬝ᵥ (dareG B R *ᵥ w₁)).re =
      (1 - ‖lam‖ ^ 2) * (star v ⬝ᵥ (Z⁻¹ *ᵥ v)).re := by
    rw [← Complex.add_re, hquad_lhs_eq, hrhs_re]
  have hy_zero_re : (star y ⬝ᵥ (M *ᵥ y)).re = 0 := by linarith
  have hw_zero_re : (star w₁ ⬝ᵥ (dareG B R *ᵥ w₁)).re = 0 := by linarith
  have hy0 : y = 0 := by
    by_contra hne
    exact absurd hy_zero_re (hM_pd.re_dotProduct_pos hne).ne'
  let u : n → ℂ := Z⁻¹ *ᵥ v
  have hu_ne : u ≠ 0 := fun hu0 ↦ by
    apply hv_ne
    calc v = (Z * Z⁻¹) *ᵥ v := by rw [Matrix.mul_nonsing_inv Z (detU hZ_unit), Matrix.one_mulVec]
      _ = Z *ᵥ u := (Matrix.mulVec_mulVec v Z Z⁻¹).symm
      _ = 0 := by rw [hu0, Matrix.mulVec_zero]
  have hAu : Aᴴ *ᵥ u = lam⁻¹ • u := by
    have h1 : M⁻¹ *ᵥ (Aᴴ *ᵥ w₁) = -v := eq_neg_of_add_eq_zero_left hy0
    have h2 : Aᴴ *ᵥ w₁ = -(M *ᵥ v) := by
      calc Aᴴ *ᵥ w₁ = (M * M⁻¹) *ᵥ (Aᴴ *ᵥ w₁) := by
              rw [Matrix.mul_nonsing_inv M (detU hM_pd.isUnit), Matrix.one_mulVec]
        _ = M *ᵥ (M⁻¹ *ᵥ (Aᴴ *ᵥ w₁)) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = -(M *ᵥ v) := by rw [h1, Matrix.mulVec_neg]
    have h3 : -(M *ᵥ v) = -u := by
      dsimp [M, u]
      rw [Matrix.add_mulVec, hHv, add_zero]
    rw [h3] at h2
    have h4 : (-lam) • (Aᴴ *ᵥ u) = -u := by
      simpa only [w₁, u, Matrix.mulVec_smul] using h2
    calc Aᴴ *ᵥ u = (-lam)⁻¹ • ((-lam) • (Aᴴ *ᵥ u)) := by
            rw [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hlam_ne), one_smul]
      _ = (-lam)⁻¹ • (-u) := by rw [h4]
      _ = lam⁻¹ • u := by rw [inv_neg, neg_smul, smul_neg, neg_neg]
  have hBu : Bᴴ *ᵥ u = 0 := by
    have hquad : star w₁ ⬝ᵥ (dareG B R *ᵥ w₁) = star (Bᴴ *ᵥ w₁) ⬝ᵥ (R⁻¹ *ᵥ (Bᴴ *ᵥ w₁)) := by
      rw [dareG_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec]
    rw [hquad] at hw_zero_re
    have hBw₁ : Bᴴ *ᵥ w₁ = 0 := by
      by_contra hne
      exact absurd hw_zero_re (hR.inv.re_dotProduct_pos hne).ne'
    have h5 : (-lam) • (Bᴴ *ᵥ u) = 0 := by
      simpa only [w₁, u, Matrix.mulVec_smul] using hBw₁
    exact (smul_eq_zero.mp h5).resolve_left (neg_ne_zero.mpr hlam_ne)
  exact isControllable_iff_pbh_conjTranspose.mp hctrl lam⁻¹ u hu_ne hAu hBu

private lemma spectralRadiusReal_dual2ClosedLoop_le_one {A : Matrix n n ℂ} {B : Matrix n m ℂ}
    {R : Matrix m m ℂ} {H Z : Matrix n n ℂ} (hR : R.PosDef) (hH : H.PosSemidef)
    (hZ_sol : Z ∈ dual2SolSet A (dareG B R) H) (hZ_pd : Z.PosDef) :
    spectralRadiusReal (dual2ClosedLoop A H Z) ≤ 1 := by
  by_cases hne : Nonempty n
  · rw [spectralRadiusReal_le_iff]
    intro lam hlam
    obtain ⟨y, hy_ne, hWy⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hlam
    let W := dual2ClosedLoop A H Z
    have hHZ : IsUnit (1 + H * Z) := isUnit_one_add_mul_of_posSemidef hH hZ_pd.posSemidef
    have hZ_eq := (mem_dual2SolSet_iff.mp hZ_sol).2.2
    rw [dual2Op_def] at hZ_eq
    have hquad := dareMap_sub_eq_closedLoopCompact_quad Aᴴ (dareG B R) hH.isHermitian
      hZ_pd.isHermitian hHZ
    rw [← hZ_eq, ← dual2ClosedLoop_def] at hquad
    have hstein : Matrix.hermitianSteinMap W Z =
        dareG B R + Wᴴ * (Z * H * Z) * W := by
      have hquad' : Z - dareG B R = Wᴴ * (Z + Z * H * Z) * W := hquad
      have hW_add : Wᴴ * (Z + Z * H * Z) * W = Wᴴ * Z * W + Wᴴ * (Z * H * Z) * W := by
        rw [Matrix.mul_add, Matrix.add_mul]
      rw [Matrix.hermitianSteinMap_apply]
      calc Z - Wᴴ * Z * W = dareG B R + (Z - dareG B R) - Wᴴ * Z * W := by abel
        _ = dareG B R + Wᴴ * (Z * H * Z) * W := by rw [hquad', hW_add]; abel
    have hstein_psd : (Matrix.hermitianSteinMap W Z).PosSemidef := by
      have hZHZ : (Z * H * Z).PosSemidef := by
        have heq : Z * H * Z = Zᴴ * H * Z := by rw [hZ_pd.isHermitian.eq]
        exact heq ▸ hH.conjTranspose_mul_mul_same Z
      rw [hstein]
      exact (posSemidef_dareG B hR.posSemidef).add (hZHZ.conjTranspose_mul_mul_same W)
    have hnorm_id : (1 - ‖lam‖ ^ 2) * (star y ⬝ᵥ (Z *ᵥ y)).re =
        (star y ⬝ᵥ (Matrix.hermitianSteinMap W Z *ᵥ y)).re := by
      have h1 := Matrix.star_dotProduct_hermitianSteinMap_mulVec W Z y
      have h2 : star (W *ᵥ y) ⬝ᵥ (Z *ᵥ (W *ᵥ y)) =
          ((‖lam‖ ^ 2 : ℝ) : ℂ) * (star y ⬝ᵥ (Z *ᵥ y)) := by
        rw [hWy, Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          smul_eq_mul, ← mul_assoc, mul_comm (star lam) lam, RCLike.star_def, Complex.mul_conj,
          Complex.normSq_eq_norm_sq]
      rw [h2] at h1
      have hre := congr_arg Complex.re h1
      have him : (star y ⬝ᵥ (Z *ᵥ y)).im = 0 :=
        (Complex.nonneg_iff.mp (hZ_pd.posSemidef.dotProduct_mulVec_nonneg y)).2.symm
      rw [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero] at hre
      linarith
    have hy_pos : 0 < (star y ⬝ᵥ (Z *ᵥ y)).re := hZ_pd.re_dotProduct_pos hy_ne
    have hstein_nn : 0 ≤ (star y ⬝ᵥ (Matrix.hermitianSteinMap W Z *ᵥ y)).re :=
      hstein_psd.re_dotProduct_nonneg y
    have h1_ge : 0 ≤ 1 - ‖lam‖ ^ 2 := by
      by_contra hlt
      have : (1 - ‖lam‖ ^ 2) * (star y ⬝ᵥ (Z *ᵥ y)).re < 0 :=
        mul_neg_of_neg_of_pos (not_le.mp hlt) hy_pos
      linarith
    nlinarith [norm_nonneg lam]
  · have : IsEmpty n := not_nonempty_iff.mp hne
    rw [Subsingleton.elim (dual2ClosedLoop A H Z) 0, spectralRadiusReal_zero]
    exact zero_le_one

end Dual2Helpers

/-! ### 2. Lemma 3.5 and Theorem 3.6 -/

section SecondDualApproach

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- **Lemma 3.5(i)**: assuming `R > 0`, `H ≥ 0`,
$\mathcal{D}_\ge^{(2)} \cap \mathbb{N}_n \neq \emptyset$, and $0 \le Z_0 \le G$, the second dual
FPI `Z := dual2FPI A (dareG B R) H Z₀` generates a nondecreasing PSD sequence converging at least
R-linearly to the minimal element `Zinf` of `dual2SuperSet A (dareG B R) H ∩ PSD` (and hence of
`dual2SolSet A (dareG B R) H ∩ PSD`), with rate bounded by
`(dual2ClosedLoop A H Zinf).spectralRadiusInOpenUnitDisk ^ 2 < 1`. -/
theorem thm3p4_i {A : Matrix n n ℂ} {B : Matrix n m ℂ} {R : Matrix m m ℂ} {H Z₀ : Matrix n n ℂ}
    (hR : R.PosDef) (hH : H.PosSemidef)
    (hnonempty : ∃ S : Matrix n n ℂ, S ∈ dual2SuperSet A (dareG B R) H ∧ S.PosSemidef)
    (hZ₀ : Z₀.PosSemidef) (hGZ₀ : (dareG B R - Z₀).PosSemidef) :
    let Z := dual2FPI A (dareG B R) H Z₀
    let Zinf := Matrix.hermitianLoewnerLim Z
    (∀ k : ℕ, (Z k).PosSemidef) ∧
      (∀ k : ℕ, (Z (k + 1) - Z k).PosSemidef) ∧
      Tendsto Z atTop (𝓝 Zinf) ∧
      Zinf ∈ dual2SolSet A (dareG B R) H ∧
      Zinf.PosSemidef ∧
      (∀ S : Matrix n n ℂ, S ∈ dual2SuperSet A (dareG B R) H → S.PosSemidef →
        (S - Zinf).PosSemidef) ∧
      matrixRootFactor Z Zinf ≤
        ENNReal.ofReal ((dual2ClosedLoop A H Zinf).spectralRadiusInOpenUnitDisk ^ 2) ∧
      (dual2ClosedLoop A H Zinf).spectralRadiusInOpenUnitDisk ^ 2 < 1 ∧
      ConvergesAtLeastRLinearlyTo Z Zinf := by
  intro Z Zinf
  obtain ⟨L, hHL⟩ := exists_dareG_eq_of_posSemidef hH
  have hG_psd : (dareG B R).PosSemidef := posSemidef_dareG B hR.posSemidef
  have hZ_eq : Z = dareFPI Aᴴ (dareG L (1 : Matrix n n ℂ)) (dareG B R) Z₀ := by
    ext1 k; rw [hHL]; exact dual2FPI_eq_dareFPI A (dareG B R) H Z₀ k
  have hsuper_eq : dual2SuperSet A (dareG B R) H =
      dareSuperSet Aᴴ L (1 : Matrix n n ℂ) (dareG B R) := by
    rw [dual2SuperSet_def, dareSuperSet_eq_dareCompactSuperSet _ _ _ Matrix.PosDef.one, hHL]
  have hsol_eq : dual2SolSet A (dareG B R) H =
      dareSolSet Aᴴ L (1 : Matrix n n ℂ) (dareG B R) := by
    rw [dual2SolSet_def, dareSolSet_eq_dareCompactSolSet _ _ _ Matrix.PosDef.one, hHL]
  have hne' : ∃ S : Matrix n n ℂ,
      S ∈ dareSuperSet Aᴴ L (1 : Matrix n n ℂ) (dareG B R) ∧ S.PosSemidef := by
    simpa only [← hsuper_eq] using hnonempty
  have h31 := thm3p1 (A := Aᴴ) (B := L) (R := (1 : Matrix n n ℂ)) (H := dareG B R) (X₀ := Z₀)
    Matrix.PosDef.one hG_psd hne' hZ₀ hGZ₀
  simp only [← hZ_eq] at h31
  obtain ⟨hZk_psd, hmono, hlim, hZinf_sol, hZinf_psd, hZinf_min, hrate, hrho_lt, hlin⟩ := h31
  have hcl_eq : dareClosedLoop Aᴴ L (1 : Matrix n n ℂ) Zinf = dual2ClosedLoop A H Zinf := by
    rw [dareClosedLoop_eq_dareClosedLoopCompact _ Matrix.PosDef.one
      (inDareDom_of_posSemidef Matrix.PosDef.one L hZinf_psd), hHL, dual2ClosedLoop_def]
  rw [hcl_eq] at hrate hrho_lt
  refine ⟨hZk_psd, hmono, hlim, hsol_eq.symm ▸ hZinf_sol, hZinf_psd, ?_, hrate, hrho_lt, hlin⟩
  intro S hS_super hS_psd
  exact hZinf_min S (hsuper_eq ▸ hS_super) hS_psd

/-- Independence of the limit in Lemma 3.5(i) from `Z₀` satisfying `0 ≤ Z₀ ≤ G`.
-/
theorem thm3p4_lim_eq_zero_init {A : Matrix n n ℂ} {B : Matrix n m ℂ} {R : Matrix m m ℂ}
    {H Z₀ : Matrix n n ℂ} (hR : R.PosDef) (hH : H.PosSemidef)
    (hnonempty : ∃ S : Matrix n n ℂ, S ∈ dual2SuperSet A (dareG B R) H ∧ S.PosSemidef)
    (hZ₀ : Z₀.PosSemidef) (hGZ₀ : (dareG B R - Z₀).PosSemidef) :
    Matrix.hermitianLoewnerLim (dual2FPI A (dareG B R) H Z₀) =
      Matrix.hermitianLoewnerLim (dual2FPI A (dareG B R) H 0) := by
  have hG_psd : (dareG B R).PosSemidef := posSemidef_dareG B hR.posSemidef
  obtain ⟨_, _, _, h1_sol, h1_psd, h1_min, _⟩ := thm3p4_i hR hH hnonempty hZ₀ hGZ₀
  obtain ⟨_, _, _, h0_sol, h0_psd, h0_min, _⟩ :=
    thm3p4_i hR hH hnonempty Matrix.PosSemidef.zero (by simpa using hG_psd)
  exact le_antisymm
    (Matrix.le_iff.mpr (h1_min _ (dual2SolSet_subset_dual2SuperSet _ _ _ h0_sol) h0_psd))
    (Matrix.le_iff.mpr (h0_min _ (dual2SolSet_subset_dual2SuperSet _ _ _ h1_sol) h1_psd))

/-- **Lemma 3.5(ii)**: if `R > 0`, `H ≥ 0`,
$\mathcal{D}_\ge^{(2)} \cap \mathbb{N}_n \neq \emptyset$, and `(A, B)` is controllable, then:
1. `(dual2FPI A (dareG B R) H 0 k).PosDef` for all `k ≥ Fintype.card n`;
2. `(dual2FPI A (dareG B R) H (dareG B R) k).PosDef` for all `k ≥ Fintype.card n - 1`;
3. `Zinf := Matrix.hermitianLoewnerLim (dual2FPI A (dareG B R) H 0)` is positive definite and is
   the unique almost stabilizing solution of the second dual DARE (i.e., `Zinf ∈ dual2SolSet`,
   `spectralRadiusReal (dual2ClosedLoop A H Zinf) ≤ 1`, and any other solution with
   `spectralRadiusReal (dual2ClosedLoop A H Z) ≤ 1` equals `Zinf`). -/
theorem thm3p4_ii {A : Matrix n n ℂ} {B : Matrix n m ℂ} {R : Matrix m m ℂ} {H : Matrix n n ℂ}
    (hR : R.PosDef) (hH : H.PosSemidef)
    (hnonempty : ∃ S : Matrix n n ℂ, S ∈ dual2SuperSet A (dareG B R) H ∧ S.PosSemidef)
    (hctrl : Matrix.IsControllable A B) :
    let Z_zero := dual2FPI A (dareG B R) H 0
    let Z_G := dual2FPI A (dareG B R) H (dareG B R)
    let Zinf := Matrix.hermitianLoewnerLim Z_zero
    (∀ k : ℕ, Fintype.card n ≤ k → (Z_zero k).PosDef) ∧
      (∀ k : ℕ, Fintype.card n - 1 ≤ k → (Z_G k).PosDef) ∧
      Zinf.PosDef ∧
      Zinf ∈ dual2SolSet A (dareG B R) H ∧
      spectralRadiusReal (dual2ClosedLoop A H Zinf) ≤ 1 ∧
      (∀ Z : Matrix n n ℂ, Z ∈ dual2SolSet A (dareG B R) H →
        spectralRadiusReal (dual2ClosedLoop A H Z) ≤ 1 → Z = Zinf) := by
  intro Z_zero Z_G Zinf
  have hG_psd : (dareG B R).PosSemidef := posSemidef_dareG B hR.posSemidef
  have hZ0_pd : ∀ k : ℕ, Fintype.card n ≤ k → (Z_zero k).PosDef := fun k hk ↦
    dual2FPI_zero_posDef_of_isControllable hR hH hctrl hk
  have hZG_pd : ∀ k : ℕ, Fintype.card n - 1 ≤ k → (Z_G k).PosDef := by
    intro k hk
    by_cases hne : Nonempty n
    · have hk1 : Fintype.card n ≤ k + 1 := by
        have hpos : 1 ≤ Fintype.card n := Fintype.card_pos
        omega
      have heq : Z_G k = Z_zero (k + 1) := by
        dsimp [Z_G, Z_zero]
        rw [dual2FPI_apply, dual2FPI_apply, Function.iterate_succ_apply, dual2Map_zero]
      exact heq ▸ hZ0_pd (k + 1) hk1
    · have : IsEmpty n := not_nonempty_iff.mp hne
      rw [Matrix.PosDef]
      refine ⟨?_, fun x hx ↦ ?_⟩
      · dsimp [Z_G]
        rw [dual2FPI_eq_dareFPI]
        exact (posSemidef_dareFPI Aᴴ hH hG_psd hG_psd k).isHermitian
      · exact (hx (Subsingleton.elim x 0)).elim
  have h34_0 := thm3p4_i hR hH hnonempty Matrix.PosSemidef.zero (by simpa using hG_psd)
  obtain ⟨_, hmono, _, hZinf_sol, hZinf_psd, _, _, _, _⟩ := h34_0
  have hbdd : ∀ k : ℕ, (Zinf - Z_zero k).PosSemidef := fun k ↦ by
    have hstep : ∀ S : Matrix n n ℂ, (∀ j : ℕ, (S - Z_zero j).PosSemidef) →
        (Zinf - Z_zero k).PosSemidef := fun S hS ↦
      Matrix.posSemidef_hermitianLoewnerLim_sub hmono hS k
    obtain ⟨S₀, hS₀_super, hS₀_psd⟩ := hnonempty
    exact hstep S₀ fun j ↦ by
      induction j with
      | zero => simpa [Z_zero] using hS₀_psd
      | succ j ih =>
          dsimp [Z_zero]
          rw [dual2FPI_succ, dual2Map_eq_dareMap]
          have hS₀_step : (S₀ - dareMap Aᴴ H (dareG B R) S₀).PosSemidef := by
            simpa [dual2Op_def] using (mem_dual2SuperSet_iff.mp hS₀_super).2.2
          have heq : S₀ - dareMap Aᴴ H (dareG B R) (Z_zero j) =
              (S₀ - dareMap Aᴴ H (dareG B R) S₀) +
                (dareMap Aᴴ H (dareG B R) S₀ - dareMap Aᴴ H (dareG B R) (Z_zero j)) := by abel
          have hZ_j_psd : (Z_zero j).PosSemidef := by
            dsimp [Z_zero]
            rw [dual2FPI_eq_dareFPI]
            exact posSemidef_dareFPI Aᴴ hH hG_psd Matrix.PosSemidef.zero j
          exact heq ▸ hS₀_step.add (dareMap_mono Aᴴ (dareG B R) hH hZ_j_psd ih)
  have hZinf_pd : Zinf.PosDef :=
    Matrix.posDef_of_posDef_of_posSemidef_sub_complex
      (hZ0_pd (Fintype.card n) le_rfl) (hbdd (Fintype.card n))
  have hZinf_rho : spectralRadiusReal (dual2ClosedLoop A H Zinf) ≤ 1 :=
    spectralRadiusReal_dual2ClosedLoop_le_one hR hH hZinf_sol hZinf_pd
  obtain ⟨L, hHL⟩ := exists_dareG_eq_of_posSemidef hH
  have hstab : Matrix.IsComplexStabilizable Aᴴ L :=
    isComplexStabilizable_conjTranspose_of_posDef_mem_dual2SolSet
      hR hH hHL hctrl hZinf_sol hZinf_pd
  obtain ⟨Zuniq, hZuniq, hZuniq_eq⟩ := (thm3p3_i_iff_iii Matrix.PosDef.one hG_psd).mp hstab
  have hsol_eq : dual2SolSet A (dareG B R) H =
      dareSolSet Aᴴ L (1 : Matrix n n ℂ) (dareG B R) := by
    rw [dual2SolSet_def, dareSolSet_eq_dareCompactSolSet _ _ _ Matrix.PosDef.one, hHL]
  have has_dual2_iff : ∀ Z : Matrix n n ℂ,
      (Z ∈ dual2SolSet A (dareG B R) H ∧ spectralRadiusReal (dual2ClosedLoop A H Z) ≤ 1) ↔
        IsAlmostStabilizingSol Aᴴ L (1 : Matrix n n ℂ) (dareG B R) Z := by
    intro Z
    rw [isAlmostStabilizingSol_iff, hsol_eq]
    constructor
    · rintro ⟨hZ_sol, hZ_rho⟩
      have hdom := (mem_dareSolSet_iff.mp hZ_sol).1
      rw [dareClosedLoop_eq_dareClosedLoopCompact _ Matrix.PosDef.one hdom, hHL,
        ← dual2ClosedLoop_def]
      exact ⟨hZ_sol, hZ_rho⟩
    · rintro ⟨hZ_sol, hZ_rho⟩
      have hdom := (mem_dareSolSet_iff.mp hZ_sol).1
      rw [dareClosedLoop_eq_dareClosedLoopCompact _ Matrix.PosDef.one hdom, hHL,
        ← dual2ClosedLoop_def] at hZ_rho
      exact ⟨hZ_sol, hZ_rho⟩
  have hZinf_eq_uniq : Zinf = Zuniq :=
    hZuniq_eq Zinf ((has_dual2_iff Zinf).mp ⟨hZinf_sol, hZinf_rho⟩)
  refine ⟨hZ0_pd, hZG_pd, hZinf_pd, hZinf_sol, hZinf_rho, fun Z hZ hZ_rho ↦ ?_⟩
  exact (hZuniq_eq Z ((has_dual2_iff Z).mp ⟨hZ, hZ_rho⟩)).trans hZinf_eq_uniq.symm

/-- **Lemma 3.5(iii)**: if `R > 0`, `H ≥ 0`,
$\mathcal{D}_\ge^{(2)} \cap \mathbb{N}_n \neq \emptyset$, $0 \le Z_0 \le G$, and the pair
`(A * (1 + Zinf * H)⁻¹, B)` is controllable (where `Zinf` is the minimal element of
`dual2SuperSet A (dareG B R) H ∩ PSD`), then `Zinf.PosDef` and
`spectralRadiusReal (dual2ClosedLoop A H Zinf) < 1` (i.e. `Zinf` is a positive definite stabilizing
solution to the second dual DARE). -/
theorem thm3p4_iii {A : Matrix n n ℂ} {B : Matrix n m ℂ} {R : Matrix m m ℂ} {H Z₀ : Matrix n n ℂ}
    (hR : R.PosDef) (hH : H.PosSemidef)
    (hnonempty : ∃ S : Matrix n n ℂ, S ∈ dual2SuperSet A (dareG B R) H ∧ S.PosSemidef)
    (hZ₀ : Z₀.PosSemidef) (hGZ₀ : (dareG B R - Z₀).PosSemidef)
    (hctrl_W :
      let Zinf := Matrix.hermitianLoewnerLim (dual2FPI A (dareG B R) H Z₀)
      Matrix.IsControllable (A * (1 + Zinf * H)⁻¹) B) :
    let Zinf := Matrix.hermitianLoewnerLim (dual2FPI A (dareG B R) H Z₀)
    Zinf ∈ dual2SolSet A (dareG B R) H ∧
      Zinf.PosDef ∧
      spectralRadiusReal (dual2ClosedLoop A H Zinf) < 1 := by
  intro Zinf
  dsimp only [Zinf] at hctrl_W
  obtain ⟨_, _, _, hZinf_sol, hZinf_psd, _, _, _, _⟩ :=
    thm3p4_i hR hH hnonempty hZ₀ hGZ₀
  obtain ⟨L_R, hR_inv⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hR.inv.posSemidef
  have hLR_unit : IsUnit L_R := by
    have hprod : IsUnit (L_Rᴴ * L_R) := hR_inv ▸ hR.inv.isUnit
    exact (IsUnit.mul_iff.mp hprod).2
  let Btilde : Matrix n m ℂ := B * L_Rᴴ
  have hBB_eq_G : Btilde * Btildeᴴ = dareG B R := by
    dsimp [Btilde]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc L_Rᴴ, ← hR_inv, dareG_def, Matrix.mul_assoc]
  let W := dual2ClosedLoop A H Zinf
  have hHZ : IsUnit (1 + H * Zinf) := isUnit_one_add_mul_of_posSemidef hH hZinf_psd
  have hZ_eq := (mem_dual2SolSet_iff.mp hZinf_sol).2.2
  rw [dual2Op_def] at hZ_eq
  have hquad := dareMap_sub_eq_closedLoopCompact_quad Aᴴ (dareG B R) hH.isHermitian
    hZinf_psd.isHermitian hHZ
  rw [← hZ_eq, ← dual2ClosedLoop_def] at hquad
  have hstein_ge : (Matrix.hermitianSteinMap W Zinf - Btilde * Btildeᴴ).PosSemidef := by
    have heq : Matrix.hermitianSteinMap W Zinf - Btilde * Btildeᴴ =
        Wᴴ * (Zinf * H * Zinf) * W := by
      have hW_add : Wᴴ * (Zinf + Zinf * H * Zinf) * W =
          Wᴴ * Zinf * W + Wᴴ * (Zinf * H * Zinf) * W := by
        rw [Matrix.mul_add, Matrix.add_mul]
      rw [Matrix.hermitianSteinMap_apply, hBB_eq_G]
      calc Zinf - Wᴴ * Zinf * W - dareG B R
          = (Zinf - dareG B R) - Wᴴ * Zinf * W := by abel
        _ = Wᴴ * (Zinf * H * Zinf) * W := by rw [hquad, hW_add]; abel
    have hZHZ : (Zinf * H * Zinf).PosSemidef := by
      have heq' : Zinf * H * Zinf = Zinfᴴ * H * Zinf := by rw [hZinf_psd.isHermitian.eq]
      exact heq' ▸ hH.conjTranspose_mul_mul_same Zinf
    exact heq ▸ hZHZ.conjTranspose_mul_mul_same W
  have hWh_eq : Wᴴ = A * (1 + Zinf * H)⁻¹ :=
    dual2ClosedLoop_conjTranspose hH.isHermitian hZinf_psd.isHermitian
  have hW_ctrl : Matrix.IsControllable Wᴴ B := hWh_eq ▸ hctrl_W
  have hobs : ∀ lam ∈ spectrum ℂ W,
      LinearMap.ker (W - lam • 1).mulVecLin ⊓ LinearMap.ker Btildeᴴ.mulVecLin = ⊥ := by
    intro lam _
    rw [eq_bot_iff]
    rintro v ⟨hvW, hvB⟩
    have hWv : W *ᵥ v = lam • v := by
      have h := LinearMap.mem_ker.mp hvW
      rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        sub_eq_zero] at h
      exact h
    have hBtv : Btildeᴴ *ᵥ v = 0 := LinearMap.mem_ker.mp hvB
    have hBv : Bᴴ *ᵥ v = 0 := by
      have hL : L_R *ᵥ (Bᴴ *ᵥ v) = 0 := by
        simpa only [Btilde, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mulVec_mulVec] using hBtv
      have hL_left : L_R⁻¹ * L_R = 1 := Matrix.nonsing_inv_mul L_R (detU hLR_unit)
      calc Bᴴ *ᵥ v = (L_R⁻¹ * L_R) *ᵥ (Bᴴ *ᵥ v) := by rw [hL_left, Matrix.one_mulVec]
        _ = L_R⁻¹ *ᵥ (L_R *ᵥ (Bᴴ *ᵥ v)) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hL, Matrix.mulVec_zero]
    by_contra hv_ne
    have hW_pbh := isControllable_iff_pbh_conjTranspose.mp hW_ctrl lam v hv_ne
    rw [Matrix.conjTranspose_conjTranspose] at hW_pbh
    exact hW_pbh hWv hBv
  have hZinf_pd : Zinf.PosDef := lem2p6_ii hZinf_psd hstein_ge hobs
  have hW_rho : spectralRadiusReal W < 1 := by
    by_cases hne : Nonempty n
    · exact lem2p6_i hZinf_psd hstein_ge fun lam hlam _ ↦ hobs lam hlam
    · have : IsEmpty n := not_nonempty_iff.mp hne
      rw [Subsingleton.elim W 0, spectralRadiusReal_zero]
      exact zero_lt_one
  exact ⟨hZinf_sol, hZinf_pd, hW_rho⟩

/-- **Lemma 3.5**: bundled statement combining parts (i), (ii), and (iii). -/
theorem thm3p4 {A : Matrix n n ℂ} {B : Matrix n m ℂ} {R : Matrix m m ℂ} {H : Matrix n n ℂ}
    (hR : R.PosDef) (hH : H.PosSemidef)
    (hnonempty : ∃ S : Matrix n n ℂ, S ∈ dual2SuperSet A (dareG B R) H ∧ S.PosSemidef) :
    (∀ Z₀ : Matrix n n ℂ, Z₀.PosSemidef → (dareG B R - Z₀).PosSemidef →
      let Z := dual2FPI A (dareG B R) H Z₀
      let Zinf := Matrix.hermitianLoewnerLim Z
      (∀ k : ℕ, (Z k).PosSemidef) ∧
        (∀ k : ℕ, (Z (k + 1) - Z k).PosSemidef) ∧
        Tendsto Z atTop (𝓝 Zinf) ∧
        Zinf ∈ dual2SolSet A (dareG B R) H ∧
        Zinf.PosSemidef ∧
        (∀ S ∈ dual2SuperSet A (dareG B R) H, S.PosSemidef → (S - Zinf).PosSemidef) ∧
        matrixRootFactor Z Zinf ≤
          ENNReal.ofReal ((dual2ClosedLoop A H Zinf).spectralRadiusInOpenUnitDisk ^ 2) ∧
        (dual2ClosedLoop A H Zinf).spectralRadiusInOpenUnitDisk ^ 2 < 1 ∧
        ConvergesAtLeastRLinearlyTo Z Zinf) ∧
      (Matrix.IsControllable A B →
        let Z_zero := dual2FPI A (dareG B R) H 0
        let Z_G := dual2FPI A (dareG B R) H (dareG B R)
        let Zinf := Matrix.hermitianLoewnerLim Z_zero
        (∀ k : ℕ, Fintype.card n ≤ k → (Z_zero k).PosDef) ∧
          (∀ k : ℕ, Fintype.card n - 1 ≤ k → (Z_G k).PosDef) ∧
          Zinf.PosDef ∧ Zinf ∈ dual2SolSet A (dareG B R) H ∧
          spectralRadiusReal (dual2ClosedLoop A H Zinf) ≤ 1 ∧
          (∀ Z ∈ dual2SolSet A (dareG B R) H,
            spectralRadiusReal (dual2ClosedLoop A H Z) ≤ 1 → Z = Zinf)) ∧
      (∀ Z₀ : Matrix n n ℂ, Z₀.PosSemidef → (dareG B R - Z₀).PosSemidef →
        let Zinf := Matrix.hermitianLoewnerLim (dual2FPI A (dareG B R) H Z₀)
        Matrix.IsControllable (A * (1 + Zinf * H)⁻¹) B →
        Zinf ∈ dual2SolSet A (dareG B R) H ∧ Zinf.PosDef ∧
          spectralRadiusReal (dual2ClosedLoop A H Zinf) < 1) :=
  ⟨fun _ hZ₀ hGZ₀ ↦ thm3p4_i hR hH hnonempty hZ₀ hGZ₀,
    fun hctrl ↦ thm3p4_ii hR hH hnonempty hctrl,
    fun _ hZ₀ hGZ₀ hctrlW ↦ thm3p4_iii hR hH hnonempty hZ₀ hGZ₀ hctrlW⟩

/-- **Theorem 3.6** (`\label{thm3p7}`, repaired `L1061` rate and §3.2 standing `IsUnit A`):
assuming `R > 0`, `H ≥ 0`, $\mathcal{D}_\ge^{(2)} \cap \mathbb{N}_n \neq \emptyset$, and
`(A, B)` is controllable:
1. `Z := dual2FPI A (dareG B R) H 0` is nondecreasing, positive semidefinite, positive definite for
   `k ≥ Fintype.card n`, and converges at least R-linearly to `Zinf > 0` with rate bounded by
   `(dual2ClosedLoop A H Zinf).spectralRadiusInOpenUnitDisk ^ 2 < 1`;
2. under the Section 3.2 standing nonsingularity hypothesis `IsUnit A` (`L901`),
   `Xmm := -Zinf⁻¹` satisfies `(-Xmm).PosDef`, `IsAlmostAntistabilizingSol A B R H Xmm`,
   uniqueness among almost antistabilizing DARE solutions, minimality among all Hermitian
   solutions in `dareSolSet A B R H` (`∀ S ∈ dareSolSet A B R H, (S - Xmm).PosSemidef`), and
   matching rate `(dareClosedLoop A B R Xmm)⁻¹.spectralRadiusInOpenUnitDisk ^ 2 =
   (dual2ClosedLoop A H Zinf).spectralRadiusInOpenUnitDisk ^ 2 < 1`. -/
theorem thm3p7 {A : Matrix n n ℂ} {B : Matrix n m ℂ} {R : Matrix m m ℂ} {H : Matrix n n ℂ}
    (hR : R.PosDef) (hH : H.PosSemidef)
    (hnonempty : ∃ S : Matrix n n ℂ, S ∈ dual2SuperSet A (dareG B R) H ∧ S.PosSemidef)
    (hctrl : Matrix.IsControllable A B) :
    let Z := dual2FPI A (dareG B R) H 0
    let Zinf := Matrix.hermitianLoewnerLim Z
    (∀ k : ℕ, (Z k).PosSemidef) ∧
      (∀ k : ℕ, (Z (k + 1) - Z k).PosSemidef) ∧
      (∀ k : ℕ, Fintype.card n ≤ k → (Z k).PosDef) ∧
      Tendsto Z atTop (𝓝 Zinf) ∧
      Zinf.PosDef ∧
      Zinf ∈ dual2SolSet A (dareG B R) H ∧
      spectralRadiusReal (dual2ClosedLoop A H Zinf) ≤ 1 ∧
      (∀ Z' ∈ dual2SolSet A (dareG B R) H,
        spectralRadiusReal (dual2ClosedLoop A H Z') ≤ 1 → Z' = Zinf) ∧
      matrixRootFactor Z Zinf ≤
        ENNReal.ofReal ((dual2ClosedLoop A H Zinf).spectralRadiusInOpenUnitDisk ^ 2) ∧
      (dual2ClosedLoop A H Zinf).spectralRadiusInOpenUnitDisk ^ 2 < 1 ∧
      ConvergesAtLeastRLinearlyTo Z Zinf ∧
      (IsUnit A →
        let Xmm := -Zinf⁻¹
        (-Xmm).PosDef ∧
          Xmm ∈ dareSolSet A B R H ∧
          IsAlmostAntistabilizingSol A B R H Xmm ∧
          (∀ S ∈ dareSolSet A B R H, (S - Xmm).PosSemidef) ∧
          (∀ S ∈ dareSolSet A B R H, (-S).PosSemidef → (S - Xmm).PosSemidef) ∧
          (∀ S : Matrix n n ℂ, IsAlmostAntistabilizingSol A B R H S → S = Xmm) ∧
          (dual2ClosedLoop A H Zinf).spectralRadiusInOpenUnitDisk =
            (dareClosedLoop A B R Xmm)⁻¹.spectralRadiusInOpenUnitDisk ∧
          matrixRootFactor Z Zinf ≤
            ENNReal.ofReal ((dareClosedLoop A B R Xmm)⁻¹.spectralRadiusInOpenUnitDisk ^ 2) ∧
          (dareClosedLoop A B R Xmm)⁻¹.spectralRadiusInOpenUnitDisk ^ 2 < 1) := by
  intro Z Zinf
  have hG_psd : (dareG B R).PosSemidef := posSemidef_dareG B hR.posSemidef
  obtain ⟨hZk_psd, hmono, hlim, hZinf_sol, _, _, hrate, hrho_lt, hlin⟩ :=
    thm3p4_i hR hH hnonempty Matrix.PosSemidef.zero (by simpa using hG_psd)
  obtain ⟨hZk_pd, _, hZinf_pd, _, hZinf_rho, hZinf_uniq⟩ :=
    thm3p4_ii hR hH hnonempty hctrl
  refine ⟨hZk_psd, hmono, hZk_pd, hlim, hZinf_pd, hZinf_sol, hZinf_rho, hZinf_uniq,
    hrate, hrho_lt, hlin, fun hA ↦ ?_⟩
  let Xmm : Matrix n n ℂ := -Zinf⁻¹
  have hXmm_neg_pd : (-Xmm).PosDef := by
    have heq : -Xmm = Zinf⁻¹ := neg_neg Zinf⁻¹
    exact heq ▸ hZinf_pd.inv
  have hXmm_unit : IsUnit Xmm := (neg_neg Xmm) ▸ hXmm_neg_pd.isUnit.neg
  have hZinf_unit : IsUnit Zinf := hZinf_pd.isUnit
  have hXmm_compact : Xmm ∈ dareCompactSolSet A (dareG B R) H :=
    neg_inv_mem_dareCompactSolSet_of_mem_dual2SolSet hA hZinf_sol hZinf_unit
  have hXmm_sol : Xmm ∈ dareSolSet A B R H := by
    rwa [dareSolSet_eq_dareCompactSolSet A B H hR]
  have hspec_eq := spectrum_dual2ClosedLoop_neg_inv_eq hA hXmm_compact hXmm_unit
  have hcl_eq : dareClosedLoop A B R Xmm = (1 + dareG B R * Xmm)⁻¹ * A :=
    dareClosedLoop_eq_inv_one_add_dareG_mul A hR (mem_dareSolSet_iff.mp hXmm_sol).1
  have hcl_unit : IsUnit (dareClosedLoop A B R Xmm) := hcl_eq ▸ hspec_eq.1
  have hneg_inv : -Xmm⁻¹ = Zinf := by
    have hmul : Xmm * (-Zinf) = 1 := by
      dsimp [Xmm]
      rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.nonsing_inv_mul Zinf (detU hZinf_unit)]
    exact neg_eq_iff_eq_neg.mpr (isUnit_and_inv_eq_of_mul_eq_one hmul).2
  have hspec_eq_cl :
      spectrum ℂ (dual2ClosedLoop A H Zinf) = spectrum ℂ (dareClosedLoop A B R Xmm)⁻¹ := by
    rw [← hneg_inv, dual2ClosedLoop_apply, hcl_eq]
    exact hspec_eq.2.2
  have hdisk_eq :
      (dual2ClosedLoop A H Zinf).spectralRadiusInOpenUnitDisk =
        (dareClosedLoop A B R Xmm)⁻¹.spectralRadiusInOpenUnitDisk := by
    simp only [Matrix.spectralRadiusInOpenUnitDisk_def, hspec_eq_cl]
  have hXmm_rho : spectralRadiusReal (dareClosedLoop A B R Xmm)⁻¹ ≤ 1 := by
    have heq_rho :
        spectralRadiusReal (dareClosedLoop A B R Xmm)⁻¹ =
          spectralRadiusReal (dual2ClosedLoop A H Zinf) := by
      simp only [spectralRadiusReal_def, spectralRadius_eq_of_unital, hspec_eq_cl]
    exact heq_rho.symm ▸ hZinf_rho
  have hXmm_as : IsAlmostAntistabilizingSol A B R H Xmm := ⟨hXmm_sol, hcl_unit, hXmm_rho⟩
  have hpbh : ∀ lam : ℂ, lam ≠ 0 → ‖lam‖ ≤ 1 →
      (Matrix.fromCols (A - lam • 1) B).rank = Fintype.card n := by
    intro lam _ _
    rw [Matrix.rank_eq_card_iff_vecMul_injective]
    intro v₁ v₂ heq
    have hv : (v₁ - v₂) ᵥ* Matrix.fromCols (A - lam • 1) B = 0 := by
      change v₁ ᵥ* Matrix.fromCols (A - lam • 1) B = v₂ ᵥ* Matrix.fromCols (A - lam • 1) B at heq
      rw [Matrix.sub_vecMul, heq, sub_self]
    have hA_row : (v₁ - v₂) ᵥ* (A - lam • 1) = 0 := by
      ext j
      simpa using congrFun hv (Sum.inl j)
    have hB_row : (v₁ - v₂) ᵥ* B = 0 := by
      ext j
      simpa using congrFun hv (Sum.inr j)
    have hA_col : (Aᴴ - star lam • 1) *ᵥ star (v₁ - v₂) = 0 := by
      have h1 := congr_arg star (star_conjTranspose_mulVec_eq (A - lam • 1) (star (v₁ - v₂)))
      rw [star_star] at h1
      have h2 : (A - lam • 1)ᵀ *ᵥ (v₁ - v₂) = 0 := by
        rw [Matrix.mulVec_transpose]
        exact hA_row
      rw [h2, star_zero] at h1
      simpa [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
        using h1.symm
    have hB_col : Bᴴ *ᵥ star (v₁ - v₂) = 0 := by
      have h1 := congr_arg star (star_conjTranspose_mulVec_eq B (star (v₁ - v₂)))
      rw [star_star] at h1
      have h2 : Bᵀ *ᵥ (v₁ - v₂) = 0 := by
        rw [Matrix.mulVec_transpose]
        exact hB_row
      rw [h2, star_zero] at h1
      simpa using h1.symm
    have hAv : Aᴴ *ᵥ star (v₁ - v₂) = star lam • star (v₁ - v₂) := by
      rwa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hA_col
    by_contra hne
    have hstar_ne : star (v₁ - v₂) ≠ 0 := fun h0 ↦ hne (sub_eq_zero.mp (star_eq_zero.mp h0))
    exact isControllable_iff_pbh_conjTranspose.mp hctrl (star lam) (star (v₁ - v₂)) hstar_ne
      hAv hB_col
  have hmin_all : ∀ S : Matrix n n ℂ, S ∈ dareSolSet A B R H → (S - Xmm).PosSemidef := by
    obtain ⟨Fhat, hFhat⟩ := Matrix.isComplexStabilizable_iff.mp
      ((isComplexStabilizable_dual1Ahat_dual1Bhat_iff_pbh B hA hR hH).mpr hpbh)
    have hFhat_schur :
        (dareFeedbackMat (dual1Ahat A B R H) (dual1Bhat A B) Fhat).IsComplexSchurStable := by
      rw [dareFeedbackMat_def]
      exact Matrix.isComplexSchurStable_iff.mpr hFhat
    obtain ⟨_, _, _, _, hXmm_all_sol, _, hXmm_all_min, _, hXmm_all_rho, _, _, _, _⟩ :=
      thm3p1_dual_ii hA hR hH hpbh hFhat_schur
    let Ahat := dual1Ahat A B R H; let Bhat := dual1Bhat A B
    let Rhat := dual1Rhat A B R H; let Hhat := dual1Hhat A B R H
    let Y₀ := Matrix.hermitianSteinSeries (dareFeedbackMat Ahat Bhat Fhat)
      (dareCostMat Hhat Rhat Fhat)
    let Xmm_all := -Matrix.hermitianLoewnerLim (dareFPI Ahat (dual1Ghat A B R H) Hhat Y₀)
    have hXmm_all_neg_pd : (-Xmm_all).PosDef := by
      have hge : ((-Xmm_all) - (-Xmm)).PosSemidef := by
        dsimp [Xmm_all]
        simpa only [neg_neg, sub_eq_add_neg, add_comm] using hXmm_all_min Xmm hXmm_sol
      exact Matrix.posDef_of_posDef_of_posSemidef_sub_complex hXmm_neg_pd hge
    have hXmm_all_unit : IsUnit Xmm_all := (neg_neg Xmm_all) ▸ hXmm_all_neg_pd.isUnit.neg
    have hXmm_all_compact : Xmm_all ∈ dareCompactSolSet A (dareG B R) H := by
      rwa [← dareSolSet_eq_dareCompactSolSet A B H hR]
    have hY_mem : (-Xmm_all⁻¹) ∈ dual2SolSet A (dareG B R) H :=
      neg_inv_mem_dual2SolSet_of_mem_dareCompactSolSet hA hXmm_all_compact hXmm_all_unit
    have hY_spec := spectrum_dual2ClosedLoop_neg_inv_eq hA hXmm_all_compact hXmm_all_unit
    have hY_cl_spec :
        spectrum ℂ (dual2ClosedLoop A H (-Xmm_all⁻¹)) =
          spectrum ℂ (dareClosedLoop A B R Xmm_all)⁻¹ := by
      rw [dual2ClosedLoop_apply, dareClosedLoop_eq_inv_one_add_dareG_mul A hR
        (mem_dareSolSet_iff.mp hXmm_all_sol).1]
      exact hY_spec.2.2
    have hY_rho : spectralRadiusReal (dual2ClosedLoop A H (-Xmm_all⁻¹)) ≤ 1 := by
      have heq :
          spectralRadiusReal (dual2ClosedLoop A H (-Xmm_all⁻¹)) =
            spectralRadiusReal (dareClosedLoop A B R Xmm_all)⁻¹ := by
        simp only [spectralRadiusReal_def, spectralRadius_eq_of_unital, hY_cl_spec]
      exact heq.symm ▸ hXmm_all_rho
    have hY_eq_Zinf : -Xmm_all⁻¹ = Zinf := hZinf_uniq (-Xmm_all⁻¹) hY_mem hY_rho
    have hXmm_all_eq : Xmm_all = Xmm := by
      have hmul : Xmm_all * (-Zinf) = 1 := by
        rw [← hY_eq_Zinf, neg_neg, Matrix.mul_nonsing_inv Xmm_all (detU hXmm_all_unit)]
      have hmul' : Xmm * (-Zinf) = 1 := by
        dsimp [Xmm]
        rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg,
          Matrix.nonsing_inv_mul Zinf (detU hZinf_unit)]
      calc Xmm_all = Xmm_all * ((-Zinf) * Xmm) := by
            have := (isUnit_and_inv_eq_of_mul_eq_one hmul').2
            have hinv_r : (-Zinf) * Xmm = 1 := by
              rw [← this]; exact Matrix.nonsing_inv_mul _ (detU (isUnit_nonsing_inv hZinf_unit).neg)
            rw [hinv_r, Matrix.mul_one]
        _ = (Xmm_all * (-Zinf)) * Xmm := (Matrix.mul_assoc _ _ _).symm
        _ = Xmm := by rw [hmul, Matrix.one_mul]
    exact hXmm_all_eq ▸ hXmm_all_min
  have huniq : ∀ S : Matrix n n ℂ, IsAlmostAntistabilizingSol A B R H S → S = Xmm := by
    intro S ⟨hS_sol, _, hS_rho⟩
    let Ahat := dual1Ahat A B R H; let Bhat := dual1Bhat A B
    let Rhat := dual1Rhat A B R H; let Hhat := dual1Hhat A B R H
    have hRhat : Rhat.PosDef := posDef_dual1Rhat A B hR hH
    have hHhat : Hhat.PosSemidef := posSemidef_dual1Hhat A B hR hH
    have hGhat : dareG Bhat Rhat = dual1Ghat A B R H := (dual1Ghat_eq_dareG A B hR hH).symm
    have hstab1 : Matrix.IsComplexStabilizable Ahat Bhat :=
      (isComplexStabilizable_dual1Ahat_dual1Bhat_iff_pbh B hA hR hH).mpr hpbh
    obtain ⟨Yuniq, _, hYuniq⟩ := (thm3p3_i_iff_iii hRhat hHhat).mp hstab1
    have hGH : IsUnit (1 + dareG B R * conjInv A H) :=
      isUnit_one_add_mul_of_posSemidef hG_psd (posSemidef_conjInv A hH)
    have hAhat_eq : dual1AhatCompact A (dareG B R) H = Ahat := by
      dsimp [Ahat]
      rw [dual1AhatCompact_def, dual1Ahat_def]
    have hGhat_eq : dual1GhatCompact A (dareG B R) H = dual1Ghat A B R H := by
      rw [dual1GhatCompact_def, dual1Ghat_def, hAhat_eq]
    have hto_as : ∀ W : Matrix n n ℂ, W ∈ dareSolSet A B R H →
        spectralRadiusReal (dareClosedLoop A B R W)⁻¹ ≤ 1 →
        IsAlmostStabilizingSol Ahat Bhat Rhat Hhat (-W) := by
      intro W hW_sol hW_rho
      have hW_compact : W ∈ dareCompactSolSet A (dareG B R) H := by
        rwa [← dareSolSet_eq_dareCompactSolSet A B H hR]
      have hnegW_dual1 : -W ∈ dual1SolSet A B R H :=
        (mem_dareSolSet_iff_neg_mem_dual1SolSet hA hR hH).mp hW_sol
      have hnegW_sol : -W ∈ dareSolSet Ahat Bhat Rhat Hhat := by
        rwa [← dual1SolSet_eq_dareSolSet A B hR hH]
      have hrec := dareClosedLoopCompact_mul_dual1ClosedLoop_eq_one hA hGH hW_compact
      have hcl_W : dareClosedLoop A B R W = dareClosedLoopCompact A (dareG B R) W :=
        dareClosedLoop_eq_dareClosedLoopCompact A hR (mem_dareSolSet_iff.mp hW_sol).1
      have hcl_negW :
          dareClosedLoop Ahat Bhat Rhat (-W) = (dareClosedLoop A B R W)⁻¹ := by
        rw [dareClosedLoop_eq_dareClosedLoopCompact Ahat hRhat (mem_dareSolSet_iff.mp hnegW_sol).1,
          hGhat, ← hAhat_eq, ← hGhat_eq, hcl_W, hrec.2.2]
      exact isAlmostStabilizingSol_iff.mpr ⟨hnegW_sol, hcl_negW ▸ hW_rho⟩
    have hnegS := hYuniq (-S) (hto_as S hS_sol hS_rho)
    have hnegX := hYuniq (-Xmm) (hto_as Xmm hXmm_sol hXmm_rho)
    exact neg_inj.mp (hnegS.trans hnegX.symm)
  have hrate_Xmm :
      matrixRootFactor Z Zinf ≤
        ENNReal.ofReal ((dareClosedLoop A B R Xmm)⁻¹.spectralRadiusInOpenUnitDisk ^ 2) := by
    rwa [← hdisk_eq]
  have hrho_Xmm : (dareClosedLoop A B R Xmm)⁻¹.spectralRadiusInOpenUnitDisk ^ 2 < 1 := by
    rwa [← hdisk_eq]
  exact ⟨hXmm_neg_pd, hXmm_sol, hXmm_as, hmin_all, fun S hS _ ↦ hmin_all S hS,
    huniq, hdisk_eq, hrate_Xmm, hrho_Xmm⟩

/-- Explicit `Fin 2` counterexample refuting the closed-loop subscript `T_{Z_\infty}^{-1}` in
Theorem 3.6 (`MaxSolDARE_1022_arxiv.tex` line 1061): with `A = (2 : ℂ) • 1`, `B = 1`, `R = 1`,
`H = 1` (`IsUnit A`, `(A, B)` controllable, `D_\ge^(2) ∩ N_2 ≠ ∅`), the FPI `Z = dual2FPI A
(dareG B R) H 0` converges to `Zinf = (2 + √5) • 1` at actual R-linear rate
`((3 - √5)/2)^2 > 0`, whereas `dareClosedLoop A B R Zinf = ((3 - √5)/2) • 1` has inverse
`((3 + √5)/2) • 1` with no eigenvalues in the open unit disk (`spectralRadiusInOpenUnitDisk = 0`).
-/
theorem thm3p7_rate_subscript_counterexample :
    ∃ (A B R H : Matrix (Fin 2) (Fin 2) ℂ),
      IsUnit A ∧ R.PosDef ∧ H.PosSemidef ∧ Matrix.IsControllable A B ∧
      (∃ S : Matrix (Fin 2) (Fin 2) ℂ, S ∈ dual2SuperSet A (dareG B R) H ∧ S.PosSemidef) ∧
      let Z := dual2FPI A (dareG B R) H 0
      let Zinf := Matrix.hermitianLoewnerLim Z
      ¬ matrixRootFactor Z Zinf ≤
        ENNReal.ofReal ((dareClosedLoop A B R Zinf)⁻¹.spectralRadiusInOpenUnitDisk ^ 2) := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℂ) • 1
  let B : Matrix (Fin 2) (Fin 2) ℂ := 1
  let R : Matrix (Fin 2) (Fin 2) ℂ := 1
  let H : Matrix (Fin 2) (Fin 2) ℂ := 1
  have hA : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (by simp [A])
  have hctrl : Matrix.IsControllable A B := by
    rw [Matrix.isControllable_iff]
    rw [eq_top_iff]
    intro x _
    simpa [B] using Matrix.mulVec_mem_reachableSubmodule A B x
  have hsqrt5_gt2 : 2 < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  let z_inf : ℝ := 2 + Real.sqrt 5
  have hz_inf_pos : 0 < z_inf := by dsimp [z_inf]; linarith
  have hz_inf_quad : z_inf ^ 2 - 4 * z_inf - 1 = 0 := by
    dsimp [z_inf]
    nlinarith [hsqrt5_sq]
  have hz_inf_fp : 4 * z_inf / (1 + z_inf) + 1 = z_inf := by
    have h1 : 1 + z_inf ≠ 0 := by positivity
    field_simp [h1]
    linarith [hz_inf_quad]
  let Zinf_mat : Matrix (Fin 2) (Fin 2) ℂ := Complex.ofReal z_inf • 1
  have hZinf_pd : Zinf_mat.PosDef := Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr hz_inf_pos)
  have h1Zinf_inv :
      (1 + H * Zinf_mat)⁻¹ = (Complex.ofReal (1 + z_inf)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :=
    (isUnit_and_inv_eq_of_mul_eq_one (by
      have h1Z : 1 + H * Zinf_mat =
          Complex.ofReal (1 + z_inf) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [H, Zinf_mat, Complex.ofReal_add]
      rw [h1Z, smul_mul_smul_comm, Matrix.one_mul, ← Complex.ofReal_mul,
        mul_inv_cancel₀ (by positivity : 1 + z_inf ≠ 0), Complex.ofReal_one, one_smul])).2
  have hZinf_sol : Zinf_mat ∈ dual2SolSet A (dareG B R) H := by
    rw [mem_dual2SolSet_iff]
    refine ⟨hZinf_pd.isHermitian, isUnit_one_add_mul_of_posSemidef Matrix.PosSemidef.one
      hZinf_pd.posSemidef, ?_⟩
    rw [dual2Op_apply, dareG_one_right, h1Zinf_inv]
    have hA_coe : A = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j; simp [A]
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
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_two, div_eq_mul_inv, mul_comm]
  have hlim_eq : Matrix.hermitianLoewnerLim (dual2FPI A (dareG B R) H 0) = Zinf_mat :=
    ((thm3p4_ii Matrix.PosDef.one Matrix.PosSemidef.one hnonempty hctrl).2.2.2.2.2 Zinf_mat
      hZinf_sol (by
        rw [dual2ClosedLoop_apply, h1Zinf_inv]
        have hAH : Aᴴ = (2 : ℂ) • 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [A]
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
      have hlam_eq : lam = c := mul_right_cancel₀ hi (hvi.symm)
      rw [hlam_eq]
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
  have hz_bounds : ∀ k : ℕ, 0 ≤ z k ∧ z k < z_inf := by
    intro k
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
          field_simp [h1zk.ne', h1zi.ne']
          ring
        linarith [show 0 < 4 * (z_inf - z k) / ((1 + z_inf) * (1 + z k)) by
          exact div_pos (mul_pos (by norm_num) (sub_pos.mpr ih.2)) (mul_pos h1zi h1zk)]
  have hZ_eq : ∀ k : ℕ, dual2FPI A (dareG B R) H 0 k =
      (Complex.ofReal (z k) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    intro k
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
              ext i j
              fin_cases i <;> fin_cases j <;> simp [H, Complex.ofReal_add]
            rw [h1Z, smul_mul_smul_comm, Matrix.one_mul, ← Complex.ofReal_mul,
              mul_inv_cancel₀ h1zk.ne', Complex.ofReal_one, one_smul])).2
        rw [hinv_k]
        have hA_coe : A = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
          ext i j; simp [A]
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
  have hlow_err : ∀ k : ℕ, z_inf * ρ ^ k ≤ z_inf - z k := by
    intro k
    induction k with
    | zero => simp [z]
    | succ k ih =>
        have h1zk : 0 < 1 + z k := by linarith [(hz_bounds k).1]
        have h1zi : 0 < 1 + z_inf := by positivity
        have h1_le : 1 + z k ≤ 1 + z_inf := by linarith [(hz_bounds k).2]
        have hstep : z_inf - z (k + 1) = 4 * (z_inf - z k) / ((1 + z_inf) * (1 + z k)) := by
          have hz_succ : z (k + 1) = 4 * z k / (1 + z k) + 1 := rfl
          rw [hz_succ]
          conv_lhs => rw [← hz_inf_fp]
          field_simp [h1zk.ne', h1zi.ne']
          ring
        have hfrac : ρ ≤ 4 / ((1 + z_inf) * (1 + z k)) := by
          dsimp [ρ]
          rw [sq]
          exact div_le_div_of_nonneg_left (by norm_num)
            (mul_pos h1zi h1zk) (mul_le_mul_of_nonneg_left h1_le h1zi.le)
        have hsub_nn : 0 ≤ z_inf - z k := sub_nonneg.mpr (hz_bounds k).2.le
        calc z_inf * ρ ^ (k + 1) = (z_inf * ρ ^ k) * ρ := by rw [pow_succ, mul_assoc]
          _ ≤ (z_inf - z k) * ρ := mul_le_mul_of_nonneg_right ih hρ_pos.le
          _ ≤ (z_inf - z k) * (4 / ((1 + z_inf) * (1 + z k))) :=
                mul_le_mul_of_nonneg_left hfrac hsub_nn
          _ = z_inf - z (k + 1) := by rw [hstep]; ring
  have hnorm_err : ∀ k : ℕ, z_inf * ρ ^ k ≤ ‖dual2FPI A (dareG B R) H 0 k - Zinf_mat‖ := by
    intro k
    rw [hZ_eq k]
    have hsub_mat :
        (Complex.ofReal (z k) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) - Zinf_mat =
          (Complex.ofReal (z k - z_inf) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
      dsimp [Zinf_mat]
      simp only [sub_smul]
    have h00 :
        ‖((Complex.ofReal (z k - z_inf) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (0 : Fin 2) 0)‖ =
          z_inf - z k := by
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      rw [Complex.norm_real, Real.norm_of_nonpos (sub_nonpos.mpr (hz_bounds k).2.le), neg_sub]
    calc z_inf * ρ ^ k ≤ z_inf - z k := hlow_err k
      _ = ‖((Complex.ofReal (z k - z_inf) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (0 : Fin 2) 0)‖ :=
            h00.symm
      _ ≤ ‖Complex.ofReal (z k - z_inf) • (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ :=
            Matrix.norm_apply_le_l2_opNorm _ 0 0
      _ = ‖Complex.ofReal (z k) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Zinf_mat‖ := by
            rw [hsub_mat]
  refine ⟨A, B, R, H, hA, Matrix.PosDef.one, Matrix.PosDef.one.posSemidef, hctrl, hnonempty, ?_⟩
  dsimp only
  rw [hlim_eq, hdisk_zero, zero_pow (by norm_num), ENNReal.ofReal_zero]
  intro hle0
  have hlt : Optimization.rootConvergenceFactor (dual2FPI A (dareG B R) H 0) Zinf_mat <
      ENNReal.ofReal (ρ / 2) := by
    rw [← matrixRootFactor_eq_rootConvergenceFactor]
    have heq0 : matrixRootFactor (dual2FPI A (dareG B R) H 0) Zinf_mat = 0 :=
      le_antisymm hle0 bot_le
    rw [heq0]
    exact (ENNReal.ofReal_pos.mpr (half_pos hρ_pos))
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp (Optimization.eventually_dist_le_pow_of_rootConvergenceFactor_lt hlt)
  obtain ⟨k, hkN, hk_big⟩ : ∃ k ≥ N, 1 / z_inf < (2 : ℝ) ^ k := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (1 / z_inf) (by norm_num : (1 : ℝ) < 2)
    refine ⟨max N m, le_max_left _ _, lt_of_lt_of_le hm ?_⟩
    exact pow_le_pow_right₀ (by norm_num) (le_max_right N m)
  have hdist : ‖dual2FPI A (dareG B R) H 0 k - Zinf_mat‖ ≤ (ρ / 2) ^ k := by
    simpa only [dist_eq_norm] using hN k hkN
  have hlow := hnorm_err k
  have hdiv : (ρ / 2) ^ k < z_inf * ρ ^ k := by
    rw [div_pow, div_lt_iff₀ (pow_pos (by norm_num) k)]
    have hmul_lt : 1 < z_inf * (2 : ℝ) ^ k := by
      rw [mul_comm]
      exact (div_lt_iff₀ hz_inf_pos).mp hk_big
    calc ρ ^ k = ρ ^ k * 1 := (mul_one _).symm
      _ < ρ ^ k * (z_inf * (2 : ℝ) ^ k) := mul_lt_mul_of_pos_left hmul_lt (pow_pos hρ_pos k)
      _ = z_inf * ρ ^ k * 2 ^ k := by ring
  linarith

end SecondDualApproach

end Papers.arxiv_2111_08923
