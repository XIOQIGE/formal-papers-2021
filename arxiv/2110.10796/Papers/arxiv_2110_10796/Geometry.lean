module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Yoav A. Gath, "Distribution and Moments of the Error Term in the Lattice Point Counting Problem
for 3-Dimensional Cygan-Korányi Balls", arXiv:2110.10796 (v1), https://arxiv.org/abs/2110.10796.
Original paper copyright (c) 2021 Yoav A. Gath, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2110_10796/README.md.
-/

public import PaperLib.Analysis.HeisenbergHeat.Group

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Cygan–Korányi Geometry and Heisenberg Group Volume

Foundational geometric and measure-theoretic definitions for Cygan–Korányi balls in
`EuclideanSpace ℝ (Fin (2 * q + 1))` (with emphasis on $q = 1$), bridged to the canonical
`HeisenbergGroupN` carrier.

## Main declarations

* `Papers.arxiv_2110_10796.cyganKoranyiNorm`, `cyganKoranyiDilation`: Cygan–Korányi gauge and
  anisotropic Heisenberg dilations on `EuclideanSpace ℝ (Fin (2 * q + 1))`.
* `Papers.arxiv_2110_10796.heisenbergEquivCygan`, `measurePreserving_heisenbergEquivCygan`:
  measure-preserving bridge to `HeisenbergGroupN`.
* `Papers.arxiv_2110_10796.cyganKoranyiUnitBall`, `isCompact_cyganKoranyiUnitBall`,
  `volume_real_cyganKoranyiUnitBall_pos`, `volume_real_cyganKoranyiUnitBall_one`: compactness,
  strictly positive volume, and exact 3-dimensional volume $\pi^2 / 2$.

## Source correspondence

Formalizes Section 1.1 geometric definitions from `main.tex`
(`arXiv:2110.10796v1`, lines 108–125).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2110_10796

/-- The **Cygan–Korányi norm** on $\mathbb{R}^{2q+1}$:
$|\mathbf{u}|_{\mathrm{Cyg}} = \bigl((u_1^2 + \cdots + u_{2q}^2)^2 + u_{2q+1}^2\bigr)^{1/4}$. -/
noncomputable def cyganKoranyiNorm (q : ℕ) (u : EuclideanSpace ℝ (Fin (2 * q + 1))) : ℝ :=
  Real.sqrt (Real.sqrt
    ((∑ i : Fin (2 * q), u (Fin.castLE (by omega) i) ^ 2) ^ 2 + u (Fin.last (2 * q)) ^ 2))

/-- Definitional unfolding of `cyganKoranyiNorm`. -/
theorem cyganKoranyiNorm_def (q : ℕ) (u : EuclideanSpace ℝ (Fin (2 * q + 1))) :
    cyganKoranyiNorm q u = Real.sqrt (Real.sqrt
      ((∑ i : Fin (2 * q), u (Fin.castLE (by omega) i) ^ 2) ^ 2 +
        u (Fin.last (2 * q)) ^ 2)) := by rfl

/-- Quarter-power representation of `cyganKoranyiNorm`. -/
theorem cyganKoranyiNorm_eq_rpow (q : ℕ) (u : EuclideanSpace ℝ (Fin (2 * q + 1))) :
    cyganKoranyiNorm q u =
      ((∑ i : Fin (2 * q), u (Fin.castLE (by omega) i) ^ 2) ^ 2 +
        u (Fin.last (2 * q)) ^ 2) ^ (1 / 4 : ℝ) := by
  rw [cyganKoranyiNorm_def, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  norm_num

/-- Nonnegativity of `cyganKoranyiNorm`. -/
theorem cyganKoranyiNorm_nonneg (q : ℕ) (u : EuclideanSpace ℝ (Fin (2 * q + 1))) :
    0 ≤ cyganKoranyiNorm q u := by
  rw [cyganKoranyiNorm_def]
  exact Real.sqrt_nonneg _

private theorem cyganKoranyiNorm_sq_eq (q : ℕ) (u : EuclideanSpace ℝ (Fin (2 * q + 1))) :
    cyganKoranyiNorm q u ^ 2 = Real.sqrt
      ((∑ i : Fin (2 * q), u (Fin.castLE (by omega) i) ^ 2) ^ 2 + u (Fin.last (2 * q)) ^ 2) := by
  rw [cyganKoranyiNorm_def]
  exact Real.sq_sqrt (Real.sqrt_nonneg _)

/-- Fourth-power identity for `cyganKoranyiNorm`. -/
theorem cyganKoranyiNorm_pow_four (q : ℕ) (u : EuclideanSpace ℝ (Fin (2 * q + 1))) :
    cyganKoranyiNorm q u ^ 4 =
      (∑ i : Fin (2 * q), u (Fin.castLE (by omega) i) ^ 2) ^ 2 + u (Fin.last (2 * q)) ^ 2 := by
  rw [show cyganKoranyiNorm q u ^ 4 = (cyganKoranyiNorm q u ^ 2) ^ 2 by ring,
    cyganKoranyiNorm_sq_eq, Real.sq_sqrt (by positivity)]

@[simp, grind =]
theorem cyganKoranyiNorm_zero (q : ℕ) : cyganKoranyiNorm q 0 = 0 := by
  simp [cyganKoranyiNorm_def]

/-- Continuity of `cyganKoranyiNorm q`. -/
theorem continuous_cyganKoranyiNorm (q : ℕ) : Continuous (cyganKoranyiNorm q) := by
  have hdef : cyganKoranyiNorm q = fun u ↦ Real.sqrt (Real.sqrt
      ((∑ i : Fin (2 * q), u (Fin.castLE (by omega) i) ^ 2) ^ 2 +
        u (Fin.last (2 * q)) ^ 2)) :=
    funext fun u ↦ cyganKoranyiNorm_def q u
  rw [hdef]
  have hcoord : ∀ k : Fin (2 * q + 1),
      Continuous (fun u : EuclideanSpace ℝ (Fin (2 * q + 1)) ↦ u k) :=
    fun k ↦ PiLp.continuous_apply 2 (fun _ : Fin (2 * q + 1) ↦ ℝ) k
  fun_prop

/-- The **Heisenberg dilation** $\delta_x$ on $\mathbb{R}^{2q+1}$, scaling the first $2q$
coordinates by $x$ and the last coordinate by $x^2$. -/
noncomputable def cyganKoranyiDilation (q : ℕ) (x : ℝ)
    (u : EuclideanSpace ℝ (Fin (2 * q + 1))) : EuclideanSpace ℝ (Fin (2 * q + 1)) :=
  WithLp.toLp 2 fun i : Fin (2 * q + 1) ↦ if i.val < 2 * q then x * u i else x ^ 2 * u i

/-- Definitional unfolding of `cyganKoranyiDilation`. -/
theorem cyganKoranyiDilation_def (q : ℕ) (x : ℝ) (u : EuclideanSpace ℝ (Fin (2 * q + 1))) :
    cyganKoranyiDilation q x u =
      WithLp.toLp 2 fun i : Fin (2 * q + 1) ↦
        if i.val < 2 * q then x * u i else x ^ 2 * u i := by rfl

@[simp, grind =]
theorem cyganKoranyiDilation_apply_castLE (q : ℕ) (x : ℝ)
    (u : EuclideanSpace ℝ (Fin (2 * q + 1))) (i : Fin (2 * q)) :
    cyganKoranyiDilation q x u (Fin.castLE (by omega) i) =
      x * u (Fin.castLE (by omega) i) := by
  rw [cyganKoranyiDilation_def, PiLp.toLp_apply]
  simp [i.isLt]

@[simp, grind =]
theorem cyganKoranyiDilation_apply_last (q : ℕ) (x : ℝ)
    (u : EuclideanSpace ℝ (Fin (2 * q + 1))) :
    cyganKoranyiDilation q x u (Fin.last (2 * q)) = x ^ 2 * u (Fin.last (2 * q)) := by
  rw [cyganKoranyiDilation_def, PiLp.toLp_apply]
  simp

/-- Coordinate evaluation of `cyganKoranyiDilation` at indices `i.val < 2 * q`. -/
theorem cyganKoranyiDilation_apply_of_lt (q : ℕ) (x : ℝ)
    (u : EuclideanSpace ℝ (Fin (2 * q + 1))) {i : Fin (2 * q + 1)} (hi : i.val < 2 * q) :
    cyganKoranyiDilation q x u i = x * u i := by
  rw [cyganKoranyiDilation_def, PiLp.toLp_apply]
  simp only [hi, ↓reduceIte]

@[simp, grind =]
theorem cyganKoranyiDilation_one (q : ℕ) (u : EuclideanSpace ℝ (Fin (2 * q + 1))) :
    cyganKoranyiDilation q 1 u = u := by
  ext i
  rw [cyganKoranyiDilation_def, PiLp.toLp_apply]
  split_ifs <;> simp

/-- Composition law for anisotropic Heisenberg dilations:
`cyganKoranyiDilation q x (cyganKoranyiDilation q y u) = cyganKoranyiDilation q (x * y) u`. -/
theorem cyganKoranyiDilation_mul (q : ℕ) (x y : ℝ) (u : EuclideanSpace ℝ (Fin (2 * q + 1))) :
    cyganKoranyiDilation q x (cyganKoranyiDilation q y u) =
      cyganKoranyiDilation q (x * y) u := by
  ext i
  rw [cyganKoranyiDilation_def, PiLp.toLp_apply, cyganKoranyiDilation_def, PiLp.toLp_apply,
    cyganKoranyiDilation_def, PiLp.toLp_apply]
  by_cases hi : i.val < 2 * q
  · simp only [hi, ↓reduceIte]
    ring
  · simp only [hi, ↓reduceIte]
    ring

/-- Degree-one homogeneity of `cyganKoranyiNorm` under `cyganKoranyiDilation`:
`cyganKoranyiNorm q (cyganKoranyiDilation q x u) = |x| * cyganKoranyiNorm q u`. -/
theorem cyganKoranyiNorm_dilation (q : ℕ) (x : ℝ) (u : EuclideanSpace ℝ (Fin (2 * q + 1))) :
    cyganKoranyiNorm q (cyganKoranyiDilation q x u) = |x| * cyganKoranyiNorm q u := by
  rw [cyganKoranyiNorm_def, cyganKoranyiNorm_def]
  simp only [cyganKoranyiDilation_apply_castLE, cyganKoranyiDilation_apply_last]
  have hsum :
      (∑ i : Fin (2 * q), (x * u (Fin.castLE (by omega) i)) ^ 2) ^ 2 +
          (x ^ 2 * u (Fin.last (2 * q))) ^ 2 =
        x ^ 4 * ((∑ i : Fin (2 * q), u (Fin.castLE (by omega) i) ^ 2) ^ 2 +
          u (Fin.last (2 * q)) ^ 2) := by
    have hmul :
        ∑ i : Fin (2 * q), (x * u (Fin.castLE (by omega) i)) ^ 2 =
          x ^ 2 * ∑ i : Fin (2 * q), u (Fin.castLE (by omega) i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hmul]
    ring
  rw [hsum, Real.sqrt_mul (by positivity),
    show Real.sqrt (x ^ 4) = x ^ 2 by
      rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg x)],
    Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq_eq_abs]

/-- Measurable equivalence between `HeisenbergGroupN q` and `EuclideanSpace ℝ (Fin (2 * q + 1))`
identifying the Korányi gauge and anisotropic dilations with `cyganKoranyiNorm` and
`cyganKoranyiDilation`. -/
noncomputable def heisenbergEquivCygan (q : ℕ) :
    HeisenbergGroupN q ≃ᵐ EuclideanSpace ℝ (Fin (2 * q + 1)) :=
  HeisenbergGroupN.coords.toMeasurableEquiv.trans
    (MeasurableEquiv.toLp 2 (Fin (2 * q + 1) → ℝ))

@[simp, grind =]
theorem heisenbergEquivCygan_apply (q : ℕ) (η : HeisenbergGroupN q) :
    heisenbergEquivCygan q η = WithLp.toLp 2 (HeisenbergGroupN.coords η) := by rfl

@[simp, grind =]
theorem heisenbergEquivCygan_symm_apply (q : ℕ) (u : EuclideanSpace ℝ (Fin (2 * q + 1))) :
    (heisenbergEquivCygan q).symm u = HeisenbergGroupN.coords.symm (WithLp.ofLp u) := by rfl

/-- `heisenbergEquivCygan q` preserves Lebesgue `volume`. -/
theorem measurePreserving_heisenbergEquivCygan (q : ℕ) :
    MeasurePreserving (heisenbergEquivCygan q) volume volume := by
  have hsymm : Measure.map (HeisenbergGroupN.coords (n := q)).symm volume =
      (volume : Measure (HeisenbergGroupN q)) := by
    rw [← HeisenbergGroupN.haarMeasure_eq_volume, HomogeneousGroup.haarMeasure_def]
    rfl
  have hcoords_symm : MeasurePreserving
      (HeisenbergGroupN.coords (n := q)).toMeasurableEquiv.symm volume volume :=
    ⟨(HeisenbergGroupN.coords (n := q)).symm.continuous.measurable, hsymm⟩
  have hcoords : MeasurePreserving
      (HeisenbergGroupN.coords (n := q)).toMeasurableEquiv volume volume :=
    hcoords_symm.symm
  exact (PiLp.volume_preserving_toLp (Fin (2 * q + 1))).comp hcoords

private theorem heisenberg_coords_apply_lt (q : ℕ) (η : HeisenbergGroupN q) (j : Fin q) :
    HeisenbergGroupN.coords η ⟨j.val, by omega⟩ = η.x j := by
  change (if h1 : j.val < q then η.x ⟨j.val, h1⟩ else _) = η.x j
  simp [j.isLt]

private theorem heisenberg_coords_apply_add (q : ℕ) (η : HeisenbergGroupN q) (j : Fin q) :
    HeisenbergGroupN.coords η ⟨q + j.val, by omega⟩ = η.y j := by
  change (if h1 : q + j.val < q then _ else if h2 : q + j.val < 2 * q then _ else _) = η.y j
  simp [show ¬ q + j.val < q by omega, show q + j.val < 2 * q by omega]

private theorem heisenberg_coords_apply_last (q : ℕ) (η : HeisenbergGroupN q) :
    HeisenbergGroupN.coords η (Fin.last (2 * q)) = η.τ := by
  change (if h1 : 2 * q < q then _ else if h2 : 2 * q < 2 * q then _ else η.τ) = η.τ
  simp [show ¬ 2 * q < q by omega]

/-- `heisenbergEquivCygan q` identifies `cyganKoranyiNorm q` with `HeisenbergGroupN.koranyiNorm`.
-/
theorem cyganKoranyiNorm_heisenbergEquivCygan (q : ℕ) (η : HeisenbergGroupN q) :
    cyganKoranyiNorm q (heisenbergEquivCygan q η) = HeisenbergGroupN.koranyiNorm η := by
  rw [cyganKoranyiNorm_def, HeisenbergGroupN.koranyiNorm_def, heisenbergEquivCygan_apply]
  have hlast : (WithLp.toLp 2 (HeisenbergGroupN.coords η)) (Fin.last (2 * q)) = η.τ := by
    rw [PiLp.toLp_apply, heisenberg_coords_apply_last]
  have hsum :
      ∑ i : Fin (2 * q),
          (WithLp.toLp 2 (HeisenbergGroupN.coords η)) (Fin.castLE (by omega) i) ^ 2 =
        ‖η.x‖ ^ 2 + ‖η.y‖ ^ 2 := by
    have heq :
        (∑ i : Fin (2 * q),
            (WithLp.toLp 2 (HeisenbergGroupN.coords η)) (Fin.castLE (by omega) i) ^ 2) =
          ∑ i : Fin (q + q),
            HeisenbergGroupN.coords η ⟨i.val, by omega⟩ ^ 2 := by
      refine Fintype.sum_equiv (Fin.castOrderIso (by omega)).toEquiv _ _ fun i ↦ ?_
      rw [PiLp.toLp_apply]
      rfl
    rw [heq, Fin.sum_univ_add]
    have hx : ∑ i : Fin q, HeisenbergGroupN.coords η ⟨(Fin.castAdd q i).val, by omega⟩ ^ 2 =
        ‖η.x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [heisenberg_coords_apply_lt, Real.norm_eq_abs, sq_abs]
    have hy : ∑ i : Fin q, HeisenbergGroupN.coords η ⟨(Fin.natAdd q i).val, by omega⟩ ^ 2 =
        ‖η.y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hval : (⟨(Fin.natAdd q i).val, by omega⟩ : Fin (2 * q + 1)) =
          ⟨q + i.val, by omega⟩ := by
        ext; dsimp
      rw [hval, heisenberg_coords_apply_add, Real.norm_eq_abs, sq_abs]
    rw [hx, hy]
  rw [hlast, hsum]

/-- `heisenbergEquivCygan q` intertwines `HeisenbergGroupN.dilation` with `cyganKoranyiDilation`.
-/
theorem heisenbergEquivCygan_dilation (q : ℕ) (x : ℝ) (η : HeisenbergGroupN q) :
    heisenbergEquivCygan q (HeisenbergGroupN.dilation x η) =
      cyganKoranyiDilation q x (heisenbergEquivCygan q η) := by
  ext i
  rw [heisenbergEquivCygan_apply, PiLp.toLp_apply, cyganKoranyiDilation_def, PiLp.toLp_apply,
    heisenbergEquivCygan_apply, PiLp.toLp_apply]
  by_cases h1 : i.val < q
  · have hi1 : i.val < 2 * q := by omega
    have hi_eq : i = ⟨(⟨i.val, h1⟩ : Fin q).val, by omega⟩ := by ext; rfl
    simp only [hi1, ↓reduceIte]
    rw [hi_eq, heisenberg_coords_apply_lt, heisenberg_coords_apply_lt,
      HeisenbergGroupN.dilation_x, PiLp.smul_apply, smul_eq_mul]
  · by_cases h2 : i.val < 2 * q
    · have hi_eq : i = ⟨q + (⟨i.val - q, by omega⟩ : Fin q).val, by omega⟩ := by
        ext; dsimp; omega
      simp only [h2, ↓reduceIte]
      rw [hi_eq, heisenberg_coords_apply_add, heisenberg_coords_apply_add,
        HeisenbergGroupN.dilation_y, PiLp.smul_apply, smul_eq_mul]
    · have hi_eq : i = Fin.last (2 * q) := by ext; dsimp; omega
      simp only [h2, ↓reduceIte]
      rw [hi_eq, heisenberg_coords_apply_last, heisenberg_coords_apply_last,
        HeisenbergGroupN.dilation_τ]

/-- The **Cygan–Korányi unit ball**
$\mathcal{B} = \{\mathbf{u} \in \mathbb{R}^{2q+1} : |\mathbf{u}|_{\mathrm{Cyg}} \le 1\}$. -/
def cyganKoranyiUnitBall (q : ℕ) : Set (EuclideanSpace ℝ (Fin (2 * q + 1))) :=
  {u | cyganKoranyiNorm q u ≤ 1}

/-- Definitional unfolding of `cyganKoranyiUnitBall`. -/
theorem cyganKoranyiUnitBall_def (q : ℕ) :
    cyganKoranyiUnitBall q = {u | cyganKoranyiNorm q u ≤ 1} := by rfl

@[simp, grind =]
theorem mem_cyganKoranyiUnitBall {q : ℕ} {u : EuclideanSpace ℝ (Fin (2 * q + 1))} :
    u ∈ cyganKoranyiUnitBall q ↔ cyganKoranyiNorm q u ≤ 1 := Iff.rfl

private theorem isClosed_cyganKoranyiUnitBall (q : ℕ) : IsClosed (cyganKoranyiUnitBall q) :=
  isClosed_le (continuous_cyganKoranyiNorm q) continuous_const

/-- `cyganKoranyiUnitBall q` is Borel measurable. -/
theorem measurableSet_cyganKoranyiUnitBall (q : ℕ) : MeasurableSet (cyganKoranyiUnitBall q) :=
  (isClosed_cyganKoranyiUnitBall q).measurableSet

/-- `cyganKoranyiUnitBall q` is compact. -/
theorem isCompact_cyganKoranyiUnitBall (q : ℕ) : IsCompact (cyganKoranyiUnitBall q) := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (2 * q + 1)))
    (Real.sqrt 2)).of_isClosed_subset (isClosed_cyganKoranyiUnitBall q) fun u hu ↦ ?_
  rw [mem_cyganKoranyiUnitBall] at hu
  have h4 : (∑ i : Fin (2 * q), u (Fin.castLE (by omega) i) ^ 2) ^ 2 +
      u (Fin.last (2 * q)) ^ 2 ≤ 1 := by
    rw [← cyganKoranyiNorm_pow_four]
    exact pow_le_one₀ (cyganKoranyiNorm_nonneg q u) hu
  have hsum : ∑ i : Fin (2 * q), u (Fin.castLE (by omega) i) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (u (Fin.last (2 * q))),
      sq_nonneg (∑ i : Fin (2 * q), u (Fin.castLE (by omega) i) ^ 2)]
  have hlast : u (Fin.last (2 * q)) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (∑ i : Fin (2 * q), u (Fin.castLE (by omega) i) ^ 2)]
  have hnorm_sq : ‖u‖ ^ 2 ≤ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    have hcast : ∑ i : Fin (2 * q), ‖u i.castSucc‖ ^ 2 =
        ∑ i : Fin (2 * q), u (Fin.castLE (by omega) i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Real.norm_eq_abs, sq_abs]
      rfl
    rw [hcast, Real.norm_eq_abs, sq_abs]
    linarith
  rw [Metric.mem_closedBall, dist_zero_right]
  exact Real.le_sqrt_of_sq_le hnorm_sq

/-- `cyganKoranyiUnitBall q` has finite Lebesgue measure. -/
theorem volume_cyganKoranyiUnitBall_lt_top (q : ℕ) :
    volume (cyganKoranyiUnitBall q) < ⊤ :=
  (isCompact_cyganKoranyiUnitBall q).measure_lt_top

/-- `cyganKoranyiUnitBall q` has strictly positive real Lebesgue volume. -/
theorem volume_real_cyganKoranyiUnitBall_pos (q : ℕ) :
    0 < volume.real (cyganKoranyiUnitBall q) := by
  have hopen : IsOpen {u : EuclideanSpace ℝ (Fin (2 * q + 1)) | cyganKoranyiNorm q u < 1} :=
    isOpen_lt (continuous_cyganKoranyiNorm q) continuous_const
  have hne : {u : EuclideanSpace ℝ (Fin (2 * q + 1)) | cyganKoranyiNorm q u < 1}.Nonempty :=
    ⟨0, by simp⟩
  have hpos : 0 < volume {u : EuclideanSpace ℝ (Fin (2 * q + 1)) | cyganKoranyiNorm q u < 1} :=
    hopen.measure_pos volume hne
  have hsub : {u : EuclideanSpace ℝ (Fin (2 * q + 1)) | cyganKoranyiNorm q u < 1} ⊆
      cyganKoranyiUnitBall q := fun _ hu ↦ mem_cyganKoranyiUnitBall.mpr (le_of_lt hu)
  exact ENNReal.toReal_pos (hpos.trans_le (measure_mono hsub)).ne'
    (volume_cyganKoranyiUnitBall_lt_top q).ne

/-- Exact 3-dimensional Lebesgue volume of the Cygan–Korányi unit ball:
$\mathrm{vol}(\mathcal{B}) = \pi^2 / 2$ for $q = 1$. -/
theorem volume_real_cyganKoranyiUnitBall_one :
    volume.real (cyganKoranyiUnitBall 1) = Real.pi ^ 2 / 2 := by
  let e : (ℝ × ℝ) × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
    ((@MeasurableEquiv.finTwoArrow ℝ _).symm.prodCongr (MeasurableEquiv.refl ℝ)).trans <|
      MeasurableEquiv.prodComm.trans <|
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) (Fin.last 2)).symm.trans
          (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
  have he_mp : MeasurePreserving e volume volume :=
    (PiLp.volume_preserving_toLp (Fin 3)).comp <|
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) (Fin.last 2)).symm.comp <|
        Measure.measurePreserving_swap.comp <|
          (volume_preserving_finTwoArrow ℝ).symm.prod (MeasurePreserving.id volume)
  have he_pre : e ⁻¹' cyganKoranyiUnitBall 1 =
      {q : (ℝ × ℝ) × ℝ | (q.1.1 ^ 2 + q.1.2 ^ 2) ^ 2 + q.2 ^ 2 ≤ 1} := by
    ext ⟨⟨u₀, u₁⟩, u₂⟩
    simp only [mem_preimage, mem_cyganKoranyiUnitBall, mem_ofPred_eq]
    have h0 : e ((u₀, u₁), u₂) (Fin.castLE (by omega) (0 : Fin (2 * 1))) = u₀ := by
      have hc : Fin.castLE (by omega : 2 * 1 ≤ 2 * 1 + 1) (0 : Fin (2 * 1)) =
          (Fin.last 2).succAbove (0 : Fin 2) := rfl
      rw [hc]
      simp [e]
      rfl
    have h1 : e ((u₀, u₁), u₂) (Fin.castLE (by omega) (1 : Fin (2 * 1))) = u₁ := by
      have hc : Fin.castLE (by omega : 2 * 1 ≤ 2 * 1 + 1) (1 : Fin (2 * 1)) =
          (Fin.last 2).succAbove (1 : Fin 2) := rfl
      rw [hc]
      simp [e]
      rfl
    have h2 : e ((u₀, u₁), u₂) (Fin.last 2) = u₂ := by
      simp [e]
      rfl
    rw [cyganKoranyiNorm_def, Fin.sum_univ_two, h0, h1, h2]
    constructor
    · intro h
      have hsq1 : Real.sqrt ((u₀ ^ 2 + u₁ ^ 2) ^ 2 + u₂ ^ 2) ≤ 1 := by
        nlinarith [Real.sqrt_nonneg (Real.sqrt ((u₀ ^ 2 + u₁ ^ 2) ^ 2 + u₂ ^ 2)),
          Real.sq_sqrt (Real.sqrt_nonneg ((u₀ ^ 2 + u₁ ^ 2) ^ 2 + u₂ ^ 2))]
      nlinarith [Real.sqrt_nonneg ((u₀ ^ 2 + u₁ ^ 2) ^ 2 + u₂ ^ 2),
        Real.sq_sqrt (show 0 ≤ (u₀ ^ 2 + u₁ ^ 2) ^ 2 + u₂ ^ 2 by positivity)]
    · intro h
      refine Real.sqrt_le_iff.mpr ⟨zero_le_one, ?_⟩
      rw [one_pow]
      exact Real.sqrt_le_iff.mpr ⟨zero_le_one, by simpa using h⟩
  let S : Set ((ℝ × ℝ) × ℝ) := {q : (ℝ × ℝ) × ℝ | (q.1.1 ^ 2 + q.1.2 ^ 2) ^ 2 + q.2 ^ 2 ≤ 1}
  have hS_meas : MeasurableSet S := by
    have hS_eq : S = e ⁻¹' cyganKoranyiUnitBall 1 := he_pre.symm
    rw [hS_eq]
    exact e.measurable (measurableSet_cyganKoranyiUnitBall 1)
  have hvol_eq : volume (cyganKoranyiUnitBall 1) = volume S := by
    rw [← he_mp.measure_preimage (measurableSet_cyganKoranyiUnitBall 1).nullMeasurableSet, he_pre]
  have hfib : ∀ p : ℝ × ℝ, volume (Prod.mk p ⁻¹' S) =
      ENNReal.ofReal (2 * Real.sqrt (1 - (p.1 ^ 2 + p.2 ^ 2) ^ 2)) := by
    intro ⟨u₀, u₁⟩
    by_cases hp : u₀ ^ 2 + u₁ ^ 2 ≤ 1
    · have ha_nn : 0 ≤ 1 - (u₀ ^ 2 + u₁ ^ 2) ^ 2 := by
        have hsq : (u₀ ^ 2 + u₁ ^ 2) ^ 2 ≤ 1 := by
          nlinarith [show 0 ≤ u₀ ^ 2 + u₁ ^ 2 by positivity]
        linarith
      set a := Real.sqrt (1 - (u₀ ^ 2 + u₁ ^ 2) ^ 2)
      have heq_Icc : Prod.mk (u₀, u₁) ⁻¹' S = Icc (-a) a := by
        ext u₂
        simp only [S, mem_preimage, mem_ofPred_eq, mem_Icc, a]
        rw [← abs_le, ← sq_le_sq₀ (abs_nonneg u₂) (Real.sqrt_nonneg _), sq_abs,
          Real.sq_sqrt ha_nn]
        constructor <;> intro h <;> linarith
      rw [heq_Icc, Real.volume_Icc]
      congr 1
      ring
    · push Not at hp
      have hsq : 1 < (u₀ ^ 2 + u₁ ^ 2) ^ 2 := by nlinarith
      have hneg : 1 - (u₀ ^ 2 + u₁ ^ 2) ^ 2 ≤ 0 := by linarith
      have heq_empty : Prod.mk (u₀, u₁) ⁻¹' S = ∅ := by
        ext u₂
        simp only [S, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
        nlinarith [sq_nonneg u₂]
      rw [heq_empty, measure_empty, Real.sqrt_eq_zero_of_nonpos hneg, mul_zero, ENNReal.ofReal_zero]
  have hprod : volume S =
      ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (2 * Real.sqrt (1 - (p.1 ^ 2 + p.2 ^ 2) ^ 2)) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hS_meas]
    exact lintegral_congr hfib
  have hpolar :
      (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (2 * Real.sqrt (1 - (p.1 ^ 2 + p.2 ^ 2) ^ 2))) =
        ∫⁻ q in polarCoord.target,
          ENNReal.ofReal (2 * q.1 * Real.sqrt (1 - q.1 ^ 4)) := by
    rw [← lintegral_comp_polarCoord_symm]
    refine setLIntegral_congr_fun polarCoord.open_target.measurableSet fun ⟨r, θ⟩ hq ↦ ?_
    have hr : 0 < r := hq.1
    have htrig : (polarCoord.symm (r, θ)).1 ^ 2 + (polarCoord.symm (r, θ)).2 ^ 2 = r ^ 2 := by
      simp only [polarCoord_symm_apply]
      calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
          = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
        _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    rw [htrig, show (r ^ 2) ^ 2 = r ^ 4 by ring, smul_eq_mul,
      ← ENNReal.ofReal_mul hr.le]
    congr 1
    ring
  have hsep :
      (∫⁻ q in polarCoord.target,
          ENNReal.ofReal (2 * q.1 * Real.sqrt (1 - q.1 ^ 4))) =
        ENNReal.ofReal (2 * Real.pi) *
          ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (2 * r * Real.sqrt (1 - r ^ 4)) := by
    have hmeas1 : Measurable fun q : ℝ × ℝ ↦ ENNReal.ofReal (2 * q.1 * Real.sqrt (1 - q.1 ^ 4)) :=
      ENNReal.continuous_ofReal.measurable.comp
        (by fun_prop : Continuous fun q : ℝ × ℝ ↦ 2 * q.1 * Real.sqrt (1 - q.1 ^ 4)).measurable
    have hmeas2 : Measurable fun r : ℝ ↦ ENNReal.ofReal (2 * r * Real.sqrt (1 - r ^ 4)) :=
      ENNReal.continuous_ofReal.measurable.comp
        (by fun_prop : Continuous fun r : ℝ ↦ 2 * r * Real.sqrt (1 - r ^ 4)).measurable
    rw [polarCoord_target, Measure.volume_eq_prod,
      setLIntegral_prod _ hmeas1.aemeasurable]
    simp_rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      Real.volume_Ioo]
    rw [show Real.pi - -Real.pi = 2 * Real.pi by ring,
      lintegral_mul_const _ hmeas2, mul_comm]
  have hcut :
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (2 * r * Real.sqrt (1 - r ^ 4))) =
        ∫⁻ r in Ioc (0 : ℝ) 1, ENNReal.ofReal (2 * r * Real.sqrt (1 - r ^ 4)) := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
    congr 1
    ext r
    by_cases hr0 : 0 < r
    · by_cases hr1 : r ≤ 1
      · simp [hr0, hr1]
      · have hr4 : 1 - r ^ 4 ≤ 0 := by
          have : 1 ≤ r ^ 4 := one_le_pow₀ (le_of_not_ge hr1)
          linarith
        simp [hr0, hr1, Real.sqrt_eq_zero_of_nonpos hr4]
    · simp [hr0]
  have hint_eq :
      (∫⁻ r in Ioc (0 : ℝ) 1, ENNReal.ofReal (2 * r * Real.sqrt (1 - r ^ 4))) =
        ENNReal.ofReal (∫ r in (0 : ℝ)..1, 2 * r * Real.sqrt (1 - r ^ 4)) := by
    have hcont : Continuous (fun r : ℝ ↦ 2 * r * Real.sqrt (1 - r ^ 4)) := by fun_prop
    have hint : IntervalIntegrable (fun r : ℝ ↦ 2 * r * Real.sqrt (1 - r ^ 4)) volume 0 1 :=
      hcont.intervalIntegrable 0 1
    rw [← ofReal_integral_eq_lintegral_ofReal hint.1
        (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦
          mul_nonneg (mul_nonneg zero_le_two hr.1.le) (Real.sqrt_nonneg _)),
      intervalIntegral.integral_of_le zero_le_one]
  have hval : ∫ r in (0 : ℝ)..1, 2 * r * Real.sqrt (1 - r ^ 4) = Real.pi / 4 := by
    have hsub :
        (∫ r in (0 : ℝ)..1, 2 * r * Real.sqrt (1 - r ^ 4)) =
          ∫ s in (0 : ℝ)..1, Real.sqrt (1 - s ^ 2) := by
      have hderiv : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * r) r :=
        fun r _ ↦ by simpa using hasDerivAt_pow 2 r
      have hcomp := intervalIntegral.integral_comp_mul_deriv
        (f := fun t : ℝ ↦ t ^ 2) (f' := fun t : ℝ ↦ 2 * t)
        (g := fun s : ℝ ↦ Real.sqrt (1 - s ^ 2)) hderiv (by fun_prop) (by fun_prop)
      simp only [zero_pow two_ne_zero, one_pow] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      change 2 * r * Real.sqrt (1 - r ^ 4) = Real.sqrt (1 - (r ^ 2) ^ 2) * (2 * r)
      rw [show (r ^ 2) ^ 2 = r ^ 4 by ring, mul_comm]
    have heven :
        (∫ s in (-1 : ℝ)..0, Real.sqrt (1 - s ^ 2)) =
          ∫ s in (0 : ℝ)..1, Real.sqrt (1 - s ^ 2) := by
      have h := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 0)
        (f := fun s : ℝ ↦ Real.sqrt (1 - s ^ 2))
      simpa using h
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (b := (0 : ℝ)) (a := (-1 : ℝ)) (c := 1) (μ := volume)
      ((by fun_prop : Continuous fun s : ℝ ↦ Real.sqrt (1 - s ^ 2)).intervalIntegrable
        (μ := volume) (-1) 0)
      ((by fun_prop : Continuous fun s : ℝ ↦ Real.sqrt (1 - s ^ 2)).intervalIntegrable
        (μ := volume) 0 1)
    rw [heven, integral_sqrt_one_sub_sq] at hsplit
    linarith
  have hvol_final : volume (cyganKoranyiUnitBall 1) = ENNReal.ofReal (Real.pi ^ 2 / 2) := by
    rw [hvol_eq, hprod, hpolar, hsep, hcut, hint_eq, hval,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [Measure.real, hvol_final, ENNReal.toReal_ofReal (by positivity)]

end Papers.arxiv_2110_10796
