module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Floridia, H. Takase, M. Yamamoto, "A
   Carleman estimate and an energy method for a first-order symmetric hyperbolic system",
   arXiv:2110.12465, https://arxiv.org/abs/2110.12465, DOI: https://doi.org/10.3934/ipi.2022016.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_12465.LatTrace

/-!
# Matrix Operator Bounds, Measurability, and `L²` Inner-Product Convergence

Establishes Euclidean matrix linearity identities (`toEuclideanLin_apply`), uniform `L^∞`
operator-norm bounds and `AEStronglyMeasurable` properties for `C¹(closure Q)` matrices, their
coordinate derivatives, Carleman matrices `A = ∑ (∂_k φ) H^k`, lateral boundary flux matrices, and
`L^∞(Q)` matrices, together with `L²` convergence of matrix inner products.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_12465

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Topology

section MatrixBounds

theorem toEuclideanLin_apply {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (v : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    M.toEuclideanLin v i = ∑ j : Fin N, M i j * v j := by
  simp [Matrix.mulVec, dotProduct]

theorem zero_toEuclideanLin {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) :
    (0 : Matrix (Fin N) (Fin N) ℝ).toEuclideanLin v = 0 := by
  ext i
  simp

theorem one_toEuclideanLin {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) :
    (1 : Matrix (Fin N) (Fin N) ℝ).toEuclideanLin v = v := by
  ext i
  simp

theorem add_toEuclideanLin {N : ℕ} (M₁ M₂ : Matrix (Fin N) (Fin N) ℝ)
    (v : EuclideanSpace ℝ (Fin N)) :
    (M₁ + M₂).toEuclideanLin v = M₁.toEuclideanLin v + M₂.toEuclideanLin v := by
  ext i
  simp only [PiLp.add_apply, toEuclideanLin_apply, Matrix.add_apply, add_mul,
    Finset.sum_add_distrib]

theorem sub_toEuclideanLin {N : ℕ} (M₁ M₂ : Matrix (Fin N) (Fin N) ℝ)
    (v : EuclideanSpace ℝ (Fin N)) :
    (M₁ - M₂).toEuclideanLin v = M₁.toEuclideanLin v - M₂.toEuclideanLin v := by
  ext i
  simp only [PiLp.sub_apply, toEuclideanLin_apply, Matrix.sub_apply, sub_mul,
    Finset.sum_sub_distrib]

theorem smul_toEuclideanLin {N : ℕ} (c : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (v : EuclideanSpace ℝ (Fin N)) :
    (c • M).toEuclideanLin v = c • M.toEuclideanLin v := by
  ext i
  simp only [PiLp.smul_apply, smul_eq_mul, toEuclideanLin_apply, Matrix.smul_apply, mul_assoc,
    Finset.mul_sum]

theorem sum_toEuclideanLin {N : ℕ} {ι : Type*} (s : Finset ι)
    (M : ι → Matrix (Fin N) (Fin N) ℝ) (v : EuclideanSpace ℝ (Fin N)) :
    (∑ k ∈ s, M k).toEuclideanLin v = ∑ k ∈ s, (M k).toEuclideanLin v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_toEuclideanLin, ih]

theorem inner_toEuclideanLin_symm {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hSymm : M.IsSymm)
    (v w : EuclideanSpace ℝ (Fin N)) :
    ⟪M.toEuclideanLin v, w⟫_ℝ = ⟪v, M.toEuclideanLin w⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hji : M i j = M j i := by
    simpa using congrArg (fun A : Matrix (Fin N) (Fin N) ℝ => A j i) hSymm.eq
  rw [hji]
  ring

theorem norm_toEuclideanLin_le_of_entry_bound {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hM : ∀ i j, |M i j| ≤ B) (v : EuclideanSpace ℝ (Fin N)) :
    ‖M.toEuclideanLin v‖ ≤ (N : ℝ) * B * ‖v‖ := by
  have hsq : ‖M.toEuclideanLin v‖ ^ 2 ≤ ((N : ℝ) * B * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hrow : ∀ i : Fin N, ‖M.toEuclideanLin v i‖ ^ 2 ≤ (N : ℝ) * B ^ 2 * ‖v‖ ^ 2 := by
      intro i
      rw [Real.norm_eq_abs, sq_abs, toEuclideanLin_apply]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
        (fun j => M i j) (fun j => v j)
      have hsumM : ∑ j : Fin N, (M i j) ^ 2 ≤ (N : ℝ) * B ^ 2 := by
        calc
          ∑ j : Fin N, (M i j) ^ 2 ≤ ∑ _j : Fin N, B ^ 2 :=
              Finset.sum_le_sum fun j _ => by
                rw [← sq_abs (M i j)]
                exact pow_le_pow_left₀ (abs_nonneg _) (hM i j) 2
          _ = (N : ℝ) * B ^ 2 := by simp
      have hsumv : ∑ j : Fin N, (v j) ^ 2 = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Real.norm_eq_abs, sq_abs]
      rw [hsumv] at hcs
      exact hcs.trans (mul_le_mul_of_nonneg_right hsumM (sq_nonneg _))
    calc
      ∑ i : Fin N, ‖M.toEuclideanLin v i‖ ^ 2
        ≤ ∑ _i : Fin N, (N : ℝ) * B ^ 2 * ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ => hrow i
      _ = ((N : ℝ) * B * ‖v‖) ^ 2 := by simp; ring
  nlinarith [norm_nonneg (M.toEuclideanLin v),
    mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hB) (norm_nonneg v)]

theorem exists_bound_of_isC1Matrix {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {T : ℝ}
    {M : SpaceTime d → Matrix (Fin N) (Fin N) ℝ}
    (hM : IsC1MatrixOnClosure (cylOpenSet Ω T) M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ closure (cylOpenSet Ω T), ∀ i j : Fin N, |M z i j| ≤ B := by
  have hcomp : ∀ i j : Fin N, ∃ B0 : ℝ, 0 ≤ B0 ∧
      ∀ z ∈ closure (cylOpenSet Ω T), |M z i j| ≤ B0 := fun i j => by
    obtain ⟨B0, _, hB0, _, hbd, _⟩ := isC1OnClosure_bounds hΩ.isBounded T
      ((isC1MatrixOnClosure_def _ _).mp hM i j)
    exact ⟨B0, hB0, hbd⟩
  choose B0 hB0_nn hB0_bd using hcomp
  refine ⟨∑ i : Fin N, ∑ j : Fin N, B0 i j,
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hB0_nn i j, fun z hz i j => ?_⟩
  have h1 : B0 i j ≤ ∑ j' : Fin N, B0 i j' :=
    Finset.single_le_sum (fun j' _ => hB0_nn i j') (Finset.mem_univ j)
  have h2 : ∑ j' : Fin N, B0 i j' ≤ ∑ i' : Fin N, ∑ j' : Fin N, B0 i' j' :=
    Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun j' _ => hB0_nn i' j')
      (Finset.mem_univ i)
  exact (hB0_bd i j z hz).trans (h1.trans h2)

theorem exists_deriv_bound_of_isC1Matrix {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {T : ℝ}
    {M : SpaceTime d → Matrix (Fin N) (Fin N) ℝ}
    (hM : IsC1MatrixOnClosure (cylOpenSet Ω T) M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k : Fin (d + 1), ∀ z ∈ closure (cylOpenSet Ω T),
      ∀ i j : Fin N, |stMatrixDeriv k M z i j| ≤ B := by
  have hcomp : ∀ i j : Fin N, ∃ B1 : ℝ, 0 ≤ B1 ∧
      ∀ z ∈ closure (cylOpenSet Ω T), ‖fderiv ℝ (fun w => M w i j) z‖ ≤ B1 := fun i j => by
    obtain ⟨_, B1, _, hB1, _, hbd⟩ := isC1OnClosure_bounds hΩ.isBounded T
      ((isC1MatrixOnClosure_def _ _).mp hM i j)
    exact ⟨B1, hB1, hbd⟩
  choose B1 hB1_nn hB1_bd using hcomp
  refine ⟨∑ i : Fin N, ∑ j : Fin N, B1 i j,
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hB1_nn i j, fun k z hz i j => ?_⟩
  have hder : |stMatrixDeriv k M z i j| ≤ B1 i j := by
    rw [stMatrixDeriv_apply, stDeriv_def]
    calc
      |fderiv ℝ (fun w => M w i j) z (stDir k)|
        = ‖fderiv ℝ (fun w => M w i j) z (stDir k)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ (fun w => M w i j) z‖ * ‖(stDir k : SpaceTime d)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ (fun w => M w i j) z‖ := by rw [norm_stDir, mul_one]
      _ ≤ B1 i j := hB1_bd i j z hz
  have h1 : B1 i j ≤ ∑ j' : Fin N, B1 i j' :=
    Finset.single_le_sum (fun j' _ => hB1_nn i j') (Finset.mem_univ j)
  have h2 : ∑ j' : Fin N, B1 i j' ≤ ∑ i' : Fin N, ∑ j' : Fin N, B1 i' j' :=
    Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun j' _ => hB1_nn i' j')
      (Finset.mem_univ i)
  exact hder.trans (h1.trans h2)

theorem exists_opNorm_bound_of_isC1Matrix {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {T : ℝ}
    {M : SpaceTime d → Matrix (Fin N) (Fin N) ℝ}
    (hM : IsC1MatrixOnClosure (cylOpenSet Ω T) M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ closure (cylOpenSet Ω T), ∀ v : EuclideanSpace ℝ (Fin N),
      ‖(M z).toEuclideanLin v‖ ≤ K * ‖v‖ := by
  obtain ⟨B, hB, hbd⟩ := exists_bound_of_isC1Matrix hΩ hM
  exact ⟨(N : ℝ) * B, mul_nonneg (Nat.cast_nonneg N) hB,
    fun z hz v => norm_toEuclideanLin_le_of_entry_bound hB (hbd z hz) v⟩

theorem exists_deriv_opNorm_bound_of_isC1Matrix {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {T : ℝ}
    {M : SpaceTime d → Matrix (Fin N) (Fin N) ℝ}
    (hM : IsC1MatrixOnClosure (cylOpenSet Ω T) M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ k : Fin (d + 1), ∀ z ∈ closure (cylOpenSet Ω T),
      ∀ v : EuclideanSpace ℝ (Fin N), ‖(stMatrixDeriv k M z).toEuclideanLin v‖ ≤ K * ‖v‖ := by
  obtain ⟨B, hB, hbd⟩ := exists_deriv_bound_of_isC1Matrix hΩ hM
  exact ⟨(N : ℝ) * B, mul_nonneg (Nat.cast_nonneg N) hB,
    fun k z hz v => norm_toEuclideanLin_le_of_entry_bound hB (hbd k z hz) v⟩

theorem exists_opNorm_bound_of_isC1Matrix_family {d N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {T : ℝ}
    {H : Fin (d + 1) → SpaceTime d → Matrix (Fin N) (Fin N) ℝ}
    (hH : ∀ k : Fin (d + 1), IsC1MatrixOnClosure (cylOpenSet Ω T) (H k)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ k : Fin (d + 1), ∀ z ∈ closure (cylOpenSet Ω T),
      ∀ v : EuclideanSpace ℝ (Fin N), ‖(H k z).toEuclideanLin v‖ ≤ K * ‖v‖ := by
  have hcomp : ∀ k : Fin (d + 1), ∃ K0 : ℝ, 0 ≤ K0 ∧ ∀ z ∈ closure (cylOpenSet Ω T),
      ∀ v : EuclideanSpace ℝ (Fin N), ‖(H k z).toEuclideanLin v‖ ≤ K0 * ‖v‖ := fun k =>
    exists_opNorm_bound_of_isC1Matrix hΩ (hH k)
  choose K0 hK0_nn hK0_bd using hcomp
  refine ⟨∑ k : Fin (d + 1), K0 k, Finset.sum_nonneg fun k _ => hK0_nn k, fun k z hz v => ?_⟩
  have hk : K0 k ≤ ∑ k' : Fin (d + 1), K0 k' :=
    Finset.single_le_sum (fun k' _ => hK0_nn k') (Finset.mem_univ k)
  exact (hK0_bd k z hz v).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg v))

theorem exists_deriv_opNorm_bound_of_isC1Matrix_family {d N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {T : ℝ}
    {H : Fin (d + 1) → SpaceTime d → Matrix (Fin N) (Fin N) ℝ}
    (hH : ∀ k : Fin (d + 1), IsC1MatrixOnClosure (cylOpenSet Ω T) (H k)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ k j : Fin (d + 1), ∀ z ∈ closure (cylOpenSet Ω T),
      ∀ v : EuclideanSpace ℝ (Fin N),
        ‖(stMatrixDeriv j (H k) z).toEuclideanLin v‖ ≤ K * ‖v‖ := by
  have hcomp : ∀ k : Fin (d + 1), ∃ K0 : ℝ, 0 ≤ K0 ∧
      ∀ j : Fin (d + 1), ∀ z ∈ closure (cylOpenSet Ω T), ∀ v : EuclideanSpace ℝ (Fin N),
        ‖(stMatrixDeriv j (H k) z).toEuclideanLin v‖ ≤ K0 * ‖v‖ := fun k =>
    exists_deriv_opNorm_bound_of_isC1Matrix hΩ (hH k)
  choose K0 hK0_nn hK0_bd using hcomp
  refine ⟨∑ k : Fin (d + 1), K0 k, Finset.sum_nonneg fun k _ => hK0_nn k, fun k j z hz v => ?_⟩
  have hk : K0 k ≤ ∑ k' : Fin (d + 1), K0 k' :=
    Finset.single_le_sum (fun k' _ => hK0_nn k') (Finset.mem_univ k)
  exact (hK0_bd k j z hz v).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg v))

theorem exists_opNorm_bound_of_isLInfMatrix {d N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ}
    {P : SpaceTime d → Matrix (Fin N) (Fin N) ℝ}
    (hP : IsLInfMatrixOn (cylOpenSet Ω T) P) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ z ∂volume.restrict (cylOpenSet Ω T),
      ∀ v : EuclideanSpace ℝ (Fin N), ‖(P z).toEuclideanLin v‖ ≤ K * ‖v‖ := by
  let μ := volume.restrict (cylOpenSet Ω T)
  have hcomp : ∀ i j : Fin N, ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ z ∂μ, |P z i j| ≤ B := fun i j => by
    have hmem := (isLInfMatrixOn_def _ _).mp hP i j
    have hlt : eLpNormEssSup (fun z => P z i j) μ < ⊤ := by
      rw [← eLpNorm_exponent_top hmem.aestronglyMeasurable]
      exact hmem.eLpNorm_lt_top
    refine ⟨(eLpNormEssSup (fun z => P z i j) μ).toReal, ENNReal.toReal_nonneg, ?_⟩
    filter_upwards [ae_le_eLpNormEssSup (f := fun z => P z i j) (μ := μ)] with z hz
    have hle_ofReal : ENNReal.ofReal |P z i j| ≤
        ENNReal.ofReal (eLpNormEssSup (fun z => P z i j) μ).toReal := by
      simpa only [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_toReal hlt.ne] using hz
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle_ofReal
  choose B hB_nn hB_ae using hcomp
  let Bsum : ℝ := ∑ i : Fin N, ∑ j : Fin N, B i j
  have hBsum : 0 ≤ Bsum :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hB_nn i j
  have hall : ∀ᵐ z ∂μ, ∀ i j : Fin N, |P z i j| ≤ Bsum := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    filter_upwards [hB_ae i j] with z hz
    have h1 : B i j ≤ ∑ j' : Fin N, B i j' :=
      Finset.single_le_sum (fun j' _ => hB_nn i j') (Finset.mem_univ j)
    have h2 : ∑ j' : Fin N, B i j' ≤ Bsum :=
      Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun j' _ => hB_nn i' j')
        (Finset.mem_univ i)
    exact hz.trans (h1.trans h2)
  refine ⟨(N : ℝ) * Bsum, mul_nonneg (Nat.cast_nonneg N) hBsum, ?_⟩
  filter_upwards [hall] with z hz v
  exact norm_toEuclideanLin_le_of_entry_bound hBsum hz v

theorem exists_opNorm_bound_of_bdryMatrix {d N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {T : ℝ}
    (hT : 0 < T) {H : Fin (d + 1) → SpaceTime d → Matrix (Fin N) (Fin N) ℝ}
    (hH : ∀ k : Fin (d + 1), IsC1MatrixOnClosure (cylOpenSet Ω T) (H k)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ p : ℝ × EuclideanSpace ℝ (Fin d) ∂latMeasure Ω T,
      ∀ v : EuclideanSpace ℝ (Fin N), ‖(bdryMatrix Ω H p.2 p.1).toEuclideanLin v‖ ≤ K * ‖v‖ := by
  have hcomp : ∀ k : Fin d, ∃ B : ℝ, 0 ≤ B ∧
      ∀ z ∈ closure (cylOpenSet Ω T), ∀ i j : Fin N, |H k.succ z i j| ≤ B := fun k =>
    exists_bound_of_isC1Matrix hΩ (hH k.succ)
  choose Bk hBk_nn hBk_bd using hcomp
  let Bsum : ℝ := ∑ k : Fin d, Bk k
  have hBsum : 0 ≤ Bsum := Finset.sum_nonneg fun k _ => hBk_nn k
  refine ⟨(N : ℝ) * Bsum, mul_nonneg (Nat.cast_nonneg N) hBsum, ?_⟩
  filter_upwards [ae_latMeasure_Ioo_prod_frontier hΩ T] with p hp v
  refine norm_toEuclideanLin_le_of_entry_bound hBsum (fun i j => ?_) v
  rw [bdryMatrix_def, Matrix.sum_apply]
  calc
    |∑ k : Fin d, (TauCeti.PDE.boundaryOutwardUnitNormal Ω p.2 k • H k.succ (mkST p.2 p.1)) i j|
      ≤ ∑ k : Fin d, |TauCeti.PDE.boundaryOutwardUnitNormal Ω p.2 k *
          H k.succ (mkST p.2 p.1) i j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin d, |TauCeti.PDE.boundaryOutwardUnitNormal Ω p.2 k| *
          |H k.succ (mkST p.2 p.1) i j| := by
        refine Finset.sum_congr rfl fun k _ => abs_mul _ _
    _ ≤ ∑ k : Fin d, 1 * Bk k := by
        refine Finset.sum_le_sum fun k _ => mul_le_mul ?_ ?_ (abs_nonneg _) zero_le_one
        · calc
            |TauCeti.PDE.boundaryOutwardUnitNormal Ω p.2 k|
              = ‖TauCeti.PDE.boundaryOutwardUnitNormal Ω p.2 k‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖TauCeti.PDE.boundaryOutwardUnitNormal Ω p.2‖ :=
                PiLp.norm_apply_le _ k
            _ = 1 := norm_boundaryOutwardUnitNormal_allDim hΩ hp.2
        · exact hBk_bd k _ (mkST_mem_closure_cylOpenSet hT (frontier_subset_closure hp.2)
            (Ioo_subset_Icc_self hp.1)) i j
    _ = Bsum := by simp [Bsum]

theorem continuousOn_stDeriv_of_isC1OnClosure {d : ℕ}
    {S : Set (SpaceTime d)} {φ : SpaceTime d → ℝ}
    (hφ : IsC1OnClosure S φ) (k : Fin (d + 1)) :
    ContinuousOn (stDeriv k φ) (closure S) := by
  obtain ⟨W, hW, hSW, hcd⟩ := (isC1OnClosure_iff S φ).mp hφ
  have hfd : ContinuousOn (fderiv ℝ φ) W := hcd.continuousOn_fderiv_of_isOpen hW le_rfl
  exact ((hfd.mono hSW).clm_apply continuousOn_const).congr fun z _ => by rw [stDeriv_def]

theorem exists_opNorm_bound_of_carlemanMatrix {d N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {T : ℝ}
    {H : Fin (d + 1) → SpaceTime d → Matrix (Fin N) (Fin N) ℝ}
    (hH : ∀ k : Fin (d + 1), IsC1MatrixOnClosure (cylOpenSet Ω T) (H k))
    {φ : SpaceTime d → ℝ} (hφ : IsC1OnClosure (cylOpenSet Ω T) φ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ closure (cylOpenSet Ω T), ∀ v : EuclideanSpace ℝ (Fin N),
      ‖(carlemanMatrix H φ z).toEuclideanLin v‖ ≤ K * ‖v‖ := by
  obtain ⟨KH, hKH_nn, hKH⟩ := exists_opNorm_bound_of_isC1Matrix_family hΩ hH
  obtain ⟨_, M₁, _, hM₁_nn, _, hM₁⟩ := isC1OnClosure_bounds hΩ.isBounded T hφ
  refine ⟨((d : ℝ) + 1) * M₁ * KH, by positivity, fun z hz v => ?_⟩
  rw [carlemanMatrix_def, sum_toEuclideanLin]
  calc
    ‖∑ k : Fin (d + 1), (stDeriv k φ z • H k z).toEuclideanLin v‖
      ≤ ∑ k : Fin (d + 1), ‖(stDeriv k φ z • H k z).toEuclideanLin v‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin (d + 1), M₁ * (KH * ‖v‖) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [smul_toEuclideanLin, norm_smul, Real.norm_eq_abs]
        have hst : |stDeriv k φ z| ≤ M₁ := by
          rw [stDeriv_def, ← Real.norm_eq_abs]
          calc
            ‖fderiv ℝ φ z (stDir k)‖ ≤ ‖fderiv ℝ φ z‖ * ‖(stDir k : SpaceTime d)‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ = ‖fderiv ℝ φ z‖ := by rw [norm_stDir, mul_one]
            _ ≤ M₁ := hM₁ z hz
        exact mul_le_mul hst (hKH k z hz v) (norm_nonneg _) hM₁_nn
    _ = ((d : ℝ) + 1) * M₁ * KH * ‖v‖ := by simp; ring

theorem aestronglyMeasurable_matrixMul {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {N : ℕ} {M : α → Matrix (Fin N) (Fin N) ℝ} {u : α → EuclideanSpace ℝ (Fin N)}
    (hM : ∀ i j : Fin N, AEStronglyMeasurable (fun z => M z i j) μ)
    (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (fun z => (M z).toEuclideanLin (u z)) μ := by
  have hfun : (fun z => (M z).toEuclideanLin (u z)) = fun z => ∑ i : Fin N, ∑ j : Fin N,
      (M z i j * u z j) • EuclideanSpace.single i (1 : ℝ) := by
    funext z
    ext i
    rw [toEuclideanLin_apply]
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hfun]
  refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ =>
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ => ?_
  have huj : AEStronglyMeasurable (fun z => u z j) μ :=
    (EuclideanSpace.proj j).continuous.comp_aestronglyMeasurable hu
  exact ((hM i j).mul huj).smul aestronglyMeasurable_const

theorem aestronglyMeasurable_isC1Matrix_cylOpenSet {d N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {T : ℝ}
    {M : SpaceTime d → Matrix (Fin N) (Fin N) ℝ}
    (hM : IsC1MatrixOnClosure (cylOpenSet Ω T) M) (i j : Fin N) :
    AEStronglyMeasurable (fun z => M z i j) (volume.restrict (cylOpenSet Ω T)) :=
  (isC1OnClosure_memLp_cylOpenSet hΩ.isOpen hΩ.isBounded T
    ((isC1MatrixOnClosure_def _ _).mp hM i j) ∞).aestronglyMeasurable

theorem aestronglyMeasurable_deriv_isC1Matrix_cylOpenSet {d N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {T : ℝ}
    {M : SpaceTime d → Matrix (Fin N) (Fin N) ℝ}
    (hM : IsC1MatrixOnClosure (cylOpenSet Ω T) M) (k : Fin (d + 1)) (i j : Fin N) :
    AEStronglyMeasurable (fun z => stMatrixDeriv k M z i j)
      (volume.restrict (cylOpenSet Ω T)) := by
  have heq : (fun z => stMatrixDeriv k M z i j) =
      stDeriv k (fun w => M w i j) := by
    funext z
    exact stMatrixDeriv_apply k M z i j
  rw [heq]
  exact (isC1OnClosure_stDeriv_memLp_cylOpenSet hΩ.isOpen hΩ.isBounded T
    ((isC1MatrixOnClosure_def _ _).mp hM i j) k ∞).aestronglyMeasurable

theorem aestronglyMeasurable_carlemanMatrix_cylOpenSet {d N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {T : ℝ}
    {H : Fin (d + 1) → SpaceTime d → Matrix (Fin N) (Fin N) ℝ}
    (hH : ∀ k : Fin (d + 1), IsC1MatrixOnClosure (cylOpenSet Ω T) (H k))
    {φ : SpaceTime d → ℝ} (hφ : IsC1OnClosure (cylOpenSet Ω T) φ) (i j : Fin N) :
    AEStronglyMeasurable (fun z => carlemanMatrix H φ z i j)
      (volume.restrict (cylOpenSet Ω T)) := by
  have heq : (fun z => carlemanMatrix H φ z i j) =
      fun z => ∑ k : Fin (d + 1), stDeriv k φ z * H k z i j := by
    funext z
    simp [carlemanMatrix_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [heq]
  refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ => ?_
  have h1 : AEStronglyMeasurable (stDeriv k φ) (volume.restrict (cylOpenSet Ω T)) :=
    (isC1OnClosure_stDeriv_memLp_cylOpenSet hΩ.isOpen hΩ.isBounded T hφ k ∞).aestronglyMeasurable
  exact h1.mul (aestronglyMeasurable_isC1Matrix_cylOpenSet hΩ (hH k) i j)

theorem aestronglyMeasurable_isLInfMatrix_cylOpenSet {d N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ}
    {P : SpaceTime d → Matrix (Fin N) (Fin N) ℝ}
    (hP : IsLInfMatrixOn (cylOpenSet Ω T) P) (i j : Fin N) :
    AEStronglyMeasurable (fun z => P z i j) (volume.restrict (cylOpenSet Ω T)) :=
  ((isLInfMatrixOn_def _ _).mp hP i j).aestronglyMeasurable

theorem aestronglyMeasurable_isC1Matrix_timeSlice {d N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {T : ℝ}
    (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc 0 T)
    {M : SpaceTime d → Matrix (Fin N) (Fin N) ℝ}
    (hM : IsC1MatrixOnClosure (cylOpenSet Ω T) M) (i j : Fin N) :
    AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) => M (mkST x t) i j)
      (volume.restrict Ω) := by
  have hmk : Continuous (fun x : EuclideanSpace ℝ (Fin d) => mkST x t) := by
    have hfn : (fun x : EuclideanSpace ℝ (Fin d) => mkST x t) =
        (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).symm ∘
          fun x => (x, t) := by
      funext x; rw [mkST_def]; rfl
    rw [hfn]
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ _ ℝ).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  have hc := (isC1OnClosure_continuousOn ((isC1MatrixOnClosure_def _ _).mp hM i j)).comp
    hmk.continuousOn (fun x hx => mkST_mem_closure_cylOpenSet hT (subset_closure hx) ht)
  exact hc.aestronglyMeasurable hΩ.isOpen.measurableSet

theorem aestronglyMeasurable_bdryMatrix {d N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {T : ℝ}
    (hT : 0 < T) {H : Fin (d + 1) → SpaceTime d → Matrix (Fin N) (Fin N) ℝ}
    (hH : ∀ k : Fin (d + 1), IsC1MatrixOnClosure (cylOpenSet Ω T) (H k)) (i j : Fin N) :
    AEStronglyMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => bdryMatrix Ω H p.2 p.1 i j)
      (latMeasure Ω T) := by
  have hrestrict : (latMeasure Ω T).restrict (Ioo 0 T ×ˢ frontier Ω) = latMeasure Ω T :=
    Measure.restrict_eq_self_of_ae_mem (ae_latMeasure_Ioo_prod_frontier hΩ T)
  rw [← hrestrict]
  have hν : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
      TauCeti.PDE.boundaryOutwardUnitNormal Ω p.2) (Ioo 0 T ×ˢ frontier Ω) :=
    (continuousOn_boundaryOutwardUnitNormal_allDim hΩ).comp continuousOn_snd
      (fun _ hp => hp.2)
  have hmk : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) => mkST p.2 p.1) := by
    have hfn : (fun p : ℝ × EuclideanSpace ℝ (Fin d) => mkST p.2 p.1) =
        (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).symm ∘
          fun p => (p.2, p.1) := by
      funext p; rw [mkST_def]; rfl
    rw [hfn]
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ _ ℝ).symm.continuous.comp
      (continuous_snd.prodMk continuous_fst)
  have hcont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
      bdryMatrix Ω H p.2 p.1 i j) (Ioo 0 T ×ˢ frontier Ω) := by
    simp only [bdryMatrix_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine continuousOn_finsetSum Finset.univ fun k _ => ?_
    have hk1 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
        TauCeti.PDE.boundaryOutwardUnitNormal Ω p.2 k) (Ioo 0 T ×ˢ frontier Ω) :=
      (EuclideanSpace.proj k).continuous.comp_continuousOn hν
    have hk2 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
        H k.succ (mkST p.2 p.1) i j) (Ioo 0 T ×ˢ frontier Ω) :=
      (isC1OnClosure_continuousOn ((isC1MatrixOnClosure_def _ _).mp (hH k.succ) i j)).comp
        hmk.continuousOn fun p hp =>
          mkST_mem_closure_cylOpenSet hT (frontier_subset_closure hp.2) (Ioo_subset_Icc_self hp.1)
    exact hk1.mul hk2
  exact hcont.aestronglyMeasurable (measurableSet_Ioo.prod isClosed_frontier.measurableSet)

theorem memLp_matrixMul {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {N : ℕ} {M : α → Matrix (Fin N) (Fin N) ℝ} {u : α → EuclideanSpace ℝ (Fin N)}
    (hM : ∀ i j : Fin N, AEStronglyMeasurable (fun z => M z i j) μ)
    {K : ℝ} (hK : ∀ᵐ z ∂μ, ∀ v : EuclideanSpace ℝ (Fin N), ‖(M z).toEuclideanLin v‖ ≤ K * ‖v‖)
    (hu : MemLp u 2 μ) :
    MemLp (fun z => (M z).toEuclideanLin (u z)) 2 μ := by
  refine (hu.norm.const_mul (max K 0)).mono'
    (aestronglyMeasurable_matrixMul μ hM hu.aestronglyMeasurable) ?_
  filter_upwards [hK] with z hz
  exact (hz (u z)).trans (mul_le_mul_of_nonneg_right (le_max_left K 0) (norm_nonneg _))

theorem integrable_inner_bounded_matrix {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {N : ℕ} {M : α → Matrix (Fin N) (Fin N) ℝ}
    {u w : α → EuclideanSpace ℝ (Fin N)}
    (hM : ∀ i j : Fin N, AEStronglyMeasurable (fun z => M z i j) μ)
    {K : ℝ} (hK : ∀ᵐ z ∂μ, ∀ v : EuclideanSpace ℝ (Fin N), ‖(M z).toEuclideanLin v‖ ≤ K * ‖v‖)
    (hu : MemLp u 2 μ) (hw : MemLp w 2 μ) :
    Integrable (fun z => ⟪(M z).toEuclideanLin (u z), w z⟫_ℝ) μ := by
  have hm_u := aestronglyMeasurable_matrixMul μ hM hu.aestronglyMeasurable
  have hdom : Integrable (fun z => max K 0 * (‖u z‖ ^ 2 + ‖w z‖ ^ 2)) μ :=
    ((hu.integrable_norm_pow two_ne_zero).add (hw.integrable_norm_pow two_ne_zero)).const_mul _
  refine hdom.mono' (hm_u.inner hw.aestronglyMeasurable) ?_
  filter_upwards [hK] with z hz
  rw [Real.norm_eq_abs]
  have hcs := abs_real_inner_le_norm ((M z).toEuclideanLin (u z)) (w z)
  have h1 : ‖(M z).toEuclideanLin (u z)‖ ≤ max K 0 * ‖u z‖ :=
    (hz (u z)).trans (mul_le_mul_of_nonneg_right (le_max_left K 0) (norm_nonneg _))
  have h2 : ‖u z‖ * ‖w z‖ ≤ ‖u z‖ ^ 2 + ‖w z‖ ^ 2 := by
    nlinarith [sq_nonneg (‖u z‖ - ‖w z‖), sq_nonneg ‖u z‖, sq_nonneg ‖w z‖]
  calc
    |⟪(M z).toEuclideanLin (u z), w z⟫_ℝ|
      ≤ ‖(M z).toEuclideanLin (u z)‖ * ‖w z‖ := hcs
    _ ≤ (max K 0 * ‖u z‖) * ‖w z‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = max K 0 * (‖u z‖ * ‖w z‖) := by ring
    _ ≤ max K 0 * (‖u z‖ ^ 2 + ‖w z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (le_max_right K 0)

theorem cylOpenSet_mono_time {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {t T : ℝ} (htT : t ≤ T) :
    cylOpenSet Ω t ⊆ cylOpenSet Ω T := fun _ hz => by
  rw [mem_cylOpenSet_iff] at hz ⊢
  exact ⟨hz.1, hz.2.1, hz.2.2.trans_le htT⟩

theorem latMeasure_restrict_Ioo_eq {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {t T : ℝ} (htT : t ≤ T) :
    (latMeasure Ω T).restrict (Ioo 0 t ×ˢ univ) = latMeasure Ω t := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (Metric.isBounded_Ioo (0 : ℝ) T).measure_lt_top⟩
  have : IsFiniteMeasure (TauCeti.PDE.surfaceMeasure Ω) :=
    isFiniteMeasure_surfaceMeasure_allDim hΩ
  rw [latMeasure_def, latMeasure_def, ← Measure.prod_restrict, Measure.restrict_univ,
    Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_self_of_subset_left (Ioo_subset_Ioo_right htT)]

theorem tendsto_integral_inner_matrix {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {N : ℕ} {M : α → Matrix (Fin N) (Fin N) ℝ} (K : ℝ) (hK_nn : 0 ≤ K)
    (hK : ∀ᵐ z ∂μ, ∀ v : EuclideanSpace ℝ (Fin N), ‖(M z).toEuclideanLin v‖ ≤ K * ‖v‖)
    {aₙ bₙ : ℕ → α → EuclideanSpace ℝ (Fin N)} {a b : α → EuclideanSpace ℝ (Fin N)}
    (haₙ : ∀ n, MemLp (aₙ n) 2 μ) (hbₙ : ∀ n, MemLp (bₙ n) 2 μ)
    (ha : MemLp a 2 μ) (hb : MemLp b 2 μ)
    (hM_meas : ∀ i j : Fin N, AEStronglyMeasurable (fun z => M z i j) μ)
    (hta : Tendsto (fun n => ∫ z, ‖aₙ n z - a z‖ ^ 2 ∂μ) atTop (𝓝 0))
    (htb : Tendsto (fun n => ∫ z, ‖bₙ n z - b z‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, ⟪(M z).toEuclideanLin (aₙ n z), bₙ n z⟫_ℝ ∂μ) atTop
      (𝓝 (∫ z, ⟪(M z).toEuclideanLin (a z), b z⟫_ℝ ∂μ)) := by
  have hint_n : ∀ n, Integrable (fun z => ⟪(M z).toEuclideanLin (aₙ n z), bₙ n z⟫_ℝ) μ :=
    fun n => integrable_inner_bounded_matrix μ hM_meas hK (haₙ n) (hbₙ n)
  have hint_lim : Integrable (fun z => ⟪(M z).toEuclideanLin (a z), b z⟫_ℝ) μ :=
    integrable_inner_bounded_matrix μ hM_meas hK ha hb
  have hba_bound : ∃ B : ℝ, 0 < B ∧ (∀ n, ∫ z, ‖bₙ n z‖ ^ 2 ∂μ ≤ B) ∧
      ∫ z, ‖a z‖ ^ 2 ∂μ ≤ B := by
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp htb) 1 one_pos
    let Ba := ∫ z, ‖a z‖ ^ 2 ∂μ
    let Bb := ∫ z, ‖b z‖ ^ 2 ∂μ
    let Bmax := max (2 + 2 * Bb)
      (max Ba (∑ n ∈ Finset.range (N₀ + 1), ∫ z, ‖bₙ n z‖ ^ 2 ∂μ + 1))
    refine ⟨max Bmax 1, by positivity, fun n => ?_, ?_⟩
    · by_cases hn : n < N₀ + 1
      · have hle : ∫ z, ‖bₙ n z‖ ^ 2 ∂μ ≤
            ∑ k ∈ Finset.range (N₀ + 1), ∫ z, ‖bₙ k z‖ ^ 2 ∂μ :=
          Finset.single_le_sum (f := fun k => ∫ z, ‖bₙ k z‖ ^ 2 ∂μ)
            (fun k _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_range.mpr hn)
        have hsum : ∑ k ∈ Finset.range (N₀ + 1), ∫ z, ‖bₙ k z‖ ^ 2 ∂μ ≤ Bmax :=
          (le_add_of_nonneg_right zero_le_one).trans
            ((le_max_right _ _).trans (le_max_right _ _))
        exact hle.trans (hsum.trans (le_max_left _ _))
      · have hn' : N₀ ≤ n := by omega
        have hdist : ∫ z, ‖bₙ n z - b z‖ ^ 2 ∂μ < 1 := by
          have := hN₀ n hn'
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at this
          exact this
        have hint_sub : Integrable (fun z => ‖bₙ n z - b z‖ ^ 2) μ := by
          simpa using ((hbₙ n).sub hb).integrable_norm_pow two_ne_zero
        have hint_b : Integrable (fun z => ‖b z‖ ^ 2) μ :=
          hb.integrable_norm_pow two_ne_zero
        have hint_bn : Integrable (fun z => ‖bₙ n z‖ ^ 2) μ :=
          (hbₙ n).integrable_norm_pow two_ne_zero
        have hmono : ∫ z, ‖bₙ n z‖ ^ 2 ∂μ ≤
            ∫ z, (2 * ‖bₙ n z - b z‖ ^ 2 + 2 * ‖b z‖ ^ 2) ∂μ := by
          refine integral_mono hint_bn ((hint_sub.const_mul 2).add (hint_b.const_mul 2)) fun z => ?_
          have htri : ‖bₙ n z‖ ≤ ‖bₙ n z - b z‖ + ‖b z‖ := by
            calc ‖bₙ n z‖ = ‖(bₙ n z - b z) + b z‖ := by abel_nf
              _ ≤ ‖bₙ n z - b z‖ + ‖b z‖ := norm_add_le _ _
          have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
          nlinarith [sq_nonneg (‖bₙ n z - b z‖ - ‖b z‖)]
        rw [integral_add (hint_sub.const_mul 2) (hint_b.const_mul 2), integral_const_mul,
          integral_const_mul] at hmono
        have hle1 : ∫ z, ‖bₙ n z‖ ^ 2 ∂μ ≤ 2 + 2 * Bb := by linarith
        exact hle1.trans ((le_max_left _ _).trans (le_max_left _ _))
    · have hle : Ba ≤ Bmax := (le_max_left _ _).trans (le_max_right _ _)
      exact hle.trans (le_max_left _ _)
  obtain ⟨B, hB, hBn, hBa⟩ := hba_bound
  rw [Metric.tendsto_atTop]
  intro ε hε
  let K' : ℝ := K + 1
  have hK' : 0 < K' := by positivity
  let δ : ℝ := ε / (4 * K' * B)
  have hδ : 0 < δ := by positivity
  let Ccoeff : ℝ := K' / (2 * δ)
  have hCcoeff : 0 < Ccoeff := by positivity
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hta (ε / (4 * Ccoeff)) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp htb (ε / (4 * Ccoeff)) (by positivity)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hta_n : ∫ z, ‖aₙ n z - a z‖ ^ 2 ∂μ < ε / (4 * Ccoeff) := by
    have h := hN₁ n (le_of_max_le_left hn)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at h
  have htb_n : ∫ z, ‖bₙ n z - b z‖ ^ 2 ∂μ < ε / (4 * Ccoeff) := by
    have h := hN₂ n (le_of_max_le_right hn)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at h
  have hdiff_eq : ∫ z, ⟪(M z).toEuclideanLin (aₙ n z), bₙ n z⟫_ℝ ∂μ -
        ∫ z, ⟪(M z).toEuclideanLin (a z), b z⟫_ℝ ∂μ =
      ∫ z, (⟪(M z).toEuclideanLin (aₙ n z - a z), bₙ n z⟫_ℝ +
        ⟪(M z).toEuclideanLin (a z), bₙ n z - b z⟫_ℝ) ∂μ := by
    have hsub : (fun z => ⟪(M z).toEuclideanLin (aₙ n z), bₙ n z⟫_ℝ -
          ⟪(M z).toEuclideanLin (a z), b z⟫_ℝ) =
        fun z => ⟪(M z).toEuclideanLin (aₙ n z - a z), bₙ n z⟫_ℝ +
          ⟪(M z).toEuclideanLin (a z), bₙ n z - b z⟫_ℝ := by
      funext z
      rw [map_sub, inner_sub_left, inner_sub_right]
      ring
    rw [← integral_sub (hint_n n) hint_lim, hsub]
  have hpt : ∀ᵐ z ∂μ, |⟪(M z).toEuclideanLin (aₙ n z - a z), bₙ n z⟫_ℝ +
      ⟪(M z).toEuclideanLin (a z), bₙ n z - b z⟫_ℝ| ≤
      Ccoeff * ‖aₙ n z - a z‖ ^ 2 + (K' * δ / 2) * ‖bₙ n z‖ ^ 2 +
        ((K' * δ / 2) * ‖a z‖ ^ 2 + Ccoeff * ‖bₙ n z - b z‖ ^ 2) := by
    filter_upwards [hK] with z hz
    have hyoung : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
        K * x * y ≤ Ccoeff * x ^ 2 + (K' * δ / 2) * y ^ 2 := fun x y hx_nn hy_nn => by
      have hxy0 : x * y ≤ x ^ 2 / (2 * δ) + δ / 2 * y ^ 2 := by
        have hdiff : x ^ 2 / (2 * δ) + δ / 2 * y ^ 2 - x * y =
            (x - δ * y) ^ 2 / (2 * δ) := by
          field_simp [hδ.ne']
          ring
        linarith [div_nonneg (sq_nonneg (x - δ * y)) (show (0 : ℝ) ≤ 2 * δ by positivity)]
      have hxy : K' * (x * y) ≤ K' * (x ^ 2 / (2 * δ) + δ / 2 * y ^ 2) :=
        mul_le_mul_of_nonneg_left hxy0 hK'.le
      have hKx : K * x * y ≤ K' * (x * y) := by
        nlinarith [mul_nonneg hx_nn hy_nn]
      have hrhs : K' * (x ^ 2 / (2 * δ) + δ / 2 * y ^ 2) =
          Ccoeff * x ^ 2 + (K' * δ / 2) * y ^ 2 := by
        dsimp only [Ccoeff]
        ring
      linarith
    have hc1 : |⟪(M z).toEuclideanLin (aₙ n z - a z), bₙ n z⟫_ℝ| ≤
        Ccoeff * ‖aₙ n z - a z‖ ^ 2 + (K' * δ / 2) * ‖bₙ n z‖ ^ 2 := by
      have h1 := (abs_real_inner_le_norm ((M z).toEuclideanLin (aₙ n z - a z)) (bₙ n z)).trans
        (mul_le_mul_of_nonneg_right (hz (aₙ n z - a z)) (norm_nonneg (bₙ n z)))
      exact h1.trans (hyoung _ _ (norm_nonneg _) (norm_nonneg _))
    have hc2 : |⟪(M z).toEuclideanLin (a z), bₙ n z - b z⟫_ℝ| ≤
        (K' * δ / 2) * ‖a z‖ ^ 2 + Ccoeff * ‖bₙ n z - b z‖ ^ 2 := by
      have h1 := (abs_real_inner_le_norm ((M z).toEuclideanLin (a z)) (bₙ n z - b z)).trans
        (mul_le_mul_of_nonneg_right (hz (a z)) (norm_nonneg (bₙ n z - b z)))
      have h2 := hyoung ‖bₙ n z - b z‖ ‖a z‖ (norm_nonneg _) (norm_nonneg _)
      have hmul : K * ‖a z‖ * ‖bₙ n z - b z‖ = K * ‖bₙ n z - b z‖ * ‖a z‖ := by ring
      linarith
    exact (abs_add_le _ _).trans (add_le_add hc1 hc2)
  have hint_diff : Integrable (fun z => ⟪(M z).toEuclideanLin (aₙ n z - a z), bₙ n z⟫_ℝ +
      ⟪(M z).toEuclideanLin (a z), bₙ n z - b z⟫_ℝ) μ :=
    (integrable_inner_bounded_matrix μ hM_meas hK ((haₙ n).sub ha) (hbₙ n)).add
      (integrable_inner_bounded_matrix μ hM_meas hK ha ((hbₙ n).sub hb))
  have hint_da : Integrable (fun z => Ccoeff * ‖aₙ n z - a z‖ ^ 2) μ :=
    (((haₙ n).sub ha).integrable_norm_pow two_ne_zero).const_mul _
  have hint_bn : Integrable (fun z => (K' * δ / 2) * ‖bₙ n z‖ ^ 2) μ :=
    ((hbₙ n).integrable_norm_pow two_ne_zero).const_mul _
  have hint_a : Integrable (fun z => (K' * δ / 2) * ‖a z‖ ^ 2) μ :=
    (ha.integrable_norm_pow two_ne_zero).const_mul _
  have hint_db : Integrable (fun z => Ccoeff * ‖bₙ n z - b z‖ ^ 2) μ :=
    (((hbₙ n).sub hb).integrable_norm_pow two_ne_zero).const_mul _
  have h12 : Integrable (fun z =>
      Ccoeff * ‖aₙ n z - a z‖ ^ 2 + (K' * δ / 2) * ‖bₙ n z‖ ^ 2) μ :=
    hint_da.add hint_bn
  have h34 : Integrable (fun z =>
      (K' * δ / 2) * ‖a z‖ ^ 2 + Ccoeff * ‖bₙ n z - b z‖ ^ 2) μ :=
    hint_a.add hint_db
  have hint_rhs : Integrable (fun z =>
      Ccoeff * ‖aₙ n z - a z‖ ^ 2 + (K' * δ / 2) * ‖bₙ n z‖ ^ 2 +
        ((K' * δ / 2) * ‖a z‖ ^ 2 + Ccoeff * ‖bₙ n z - b z‖ ^ 2)) μ :=
    h12.add h34
  have hle_int : |∫ z, (⟪(M z).toEuclideanLin (aₙ n z - a z), bₙ n z⟫_ℝ +
        ⟪(M z).toEuclideanLin (a z), bₙ n z - b z⟫_ℝ) ∂μ| ≤
      ∫ z, (Ccoeff * ‖aₙ n z - a z‖ ^ 2 + (K' * δ / 2) * ‖bₙ n z‖ ^ 2 +
        ((K' * δ / 2) * ‖a z‖ ^ 2 + Ccoeff * ‖bₙ n z - b z‖ ^ 2)) ∂μ :=
    (abs_integral_le_integral_abs).trans (integral_mono_ae hint_diff.abs hint_rhs hpt)
  have hrhs_eq : ∫ z, (Ccoeff * ‖aₙ n z - a z‖ ^ 2 + (K' * δ / 2) * ‖bₙ n z‖ ^ 2 +
        ((K' * δ / 2) * ‖a z‖ ^ 2 + Ccoeff * ‖bₙ n z - b z‖ ^ 2)) ∂μ =
      Ccoeff * ∫ z, ‖aₙ n z - a z‖ ^ 2 ∂μ + (K' * δ / 2) * ∫ z, ‖bₙ n z‖ ^ 2 ∂μ +
        ((K' * δ / 2) * ∫ z, ‖a z‖ ^ 2 ∂μ + Ccoeff * ∫ z, ‖bₙ n z - b z‖ ^ 2 ∂μ) := by
    rw [integral_add h12 h34, integral_add hint_da hint_bn, integral_add hint_a hint_db,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  rw [hrhs_eq] at hle_int
  have h1 : Ccoeff * ∫ z, ‖aₙ n z - a z‖ ^ 2 ∂μ < ε / 4 := by
    calc Ccoeff * ∫ z, ‖aₙ n z - a z‖ ^ 2 ∂μ < Ccoeff * (ε / (4 * Ccoeff)) :=
        mul_lt_mul_of_pos_left hta_n hCcoeff
      _ = ε / 4 := by field_simp [hCcoeff.ne']
  have h2 : (K' * δ / 2) * ∫ z, ‖bₙ n z‖ ^ 2 ∂μ ≤ ε / 8 := by
    calc (K' * δ / 2) * ∫ z, ‖bₙ n z‖ ^ 2 ∂μ ≤ (K' * δ / 2) * B :=
        mul_le_mul_of_nonneg_left (hBn n) (by positivity)
      _ = ε / 8 := by dsimp only [δ]; field_simp [hK'.ne', hB.ne']; ring
  have h3 : (K' * δ / 2) * ∫ z, ‖a z‖ ^ 2 ∂μ ≤ ε / 8 := by
    calc (K' * δ / 2) * ∫ z, ‖a z‖ ^ 2 ∂μ ≤ (K' * δ / 2) * B :=
        mul_le_mul_of_nonneg_left hBa (by positivity)
      _ = ε / 8 := by dsimp only [δ]; field_simp [hK'.ne', hB.ne']; ring
  have h4 : Ccoeff * ∫ z, ‖bₙ n z - b z‖ ^ 2 ∂μ < ε / 4 := by
    calc Ccoeff * ∫ z, ‖bₙ n z - b z‖ ^ 2 ∂μ < Ccoeff * (ε / (4 * Ccoeff)) :=
        mul_lt_mul_of_pos_left htb_n hCcoeff
      _ = ε / 4 := by field_simp [hCcoeff.ne']
  rw [Real.dist_eq, hdiff_eq]
  linarith

end MatrixBounds

end Papers.arxiv_2110_12465
