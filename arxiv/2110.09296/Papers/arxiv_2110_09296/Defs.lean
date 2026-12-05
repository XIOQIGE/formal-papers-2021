module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vasiliki Kouni and Holger Rauhut, "Spark Deficient Gabor Frames for Inverse Problems",
arXiv:2110.09296 (2021-10-13), https://arxiv.org/abs/2110.09296. Original paper copyright (c)
2021 the authors, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.EquiangularTightFrame.Spark
public import Mathlib.Algebra.Algebra.ZMod

/-!
# Definitions for Discrete Gabor Frames, Zauner Unitaries, and Analysis l1 Problems

Core definitions for the formalization of *Spark Deficient Gabor Frames for Inverse Problems*
(`arXiv:2110.09296` by Vasiliki Kouni and Holger Rauhut): cyclic index shifts, discrete Gabor
systems and frames, the Gabor analysis operator (DGT), the Zauner matrix and unitary, full-spark
and spark-deficient frames, and the analysis Compressed Sensing and denoising optimization problems.

## Main declarations

- Cyclic shifts and discrete Gabor frames (`Papers.arxiv_2110_09296`): `shiftIdx`,
  `discreteGaborAtom`, `discreteGaborMatrix`, `IsDiscreteGaborFrame`, `gaborAnalysisOp`,
  `gaborAnalysisVecOp`, `realToComplexEuclidean`.
- Zauner matrix and unitary (`Papers.arxiv_2110_09296`): `zaunerMat`, `zaunerTau`,
  `zaunerUnitary`, `IsStarWindow`, `starDGT`, `starDGTVec`.
- Spark terminology (`Papers.arxiv_2110_09296`): `IsFullSparkFrame`, `IsSparkDeficientFrame`.
- Analysis `l1` optimization (`Papers.arxiv_2110_09296`): `l1Norm`, `csFeasibleSet`,
  `denoisingFeasibleSet`, `IsAnalysisCSMinimizer`, `IsAnalysisDenoisingMinimizer`.

## Source correspondence

From `bare_conf_ICCHA.tex`:

- `\eqref{regl1}`, `\eqref{regl1d}`: `l1Norm`, `csFeasibleSet`, `denoisingFeasibleSet`,
  `IsAnalysisCSMinimizer`, `IsAnalysisDenoisingMinimizer`, `realToComplexEuclidean`.
- Definition 2.1, `\eqref{gaborsystem}`: `shiftIdx`, `discreteGaborAtom`, `discreteGaborMatrix`,
  `IsDiscreteGaborFrame`.
- Definition 2.2, `\eqref{gabcoeff}`: `gaborAnalysisOp`, `gaborAnalysisVecOp`.
- Definition 2.3, `\eqref{sic}`: `zaunerMat`, `zaunerTau`, `zaunerUnitary`.
- Definition 2.4: `IsFullSparkFrame`, `IsSparkDeficientFrame`.
- Section 2 (`g_*`, `\Phi_{g_*}`): `IsStarWindow`, `starDGT`, `starDGTVec`.

## Formalization Notes

None in definitions; see `GaborFrame.lean`, `SparkDeficient.lean`, and
`README.md#formalization-notes` for line 515
(`ab < L` vs `ab ≤ L`) and Table I parameter discrepancies.
-/

public section

open scoped InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2110_09296

/-! ### Cyclic shifts and discrete Gabor systems -/

section DiscreteGaborSystem

/-- Cyclic modular shift `l - k (mod L)` on `Fin L`. -/
def shiftIdx {L : ℕ} (l : Fin L) (k : ℕ) : Fin L :=
  ⟨(L + l.1 - k % L) % L, Nat.mod_lt _ l.pos⟩

theorem shiftIdx_def {L : ℕ} (l : Fin L) (k : ℕ) :
    shiftIdx l k = ⟨(L + l.1 - k % L) % L, Nat.mod_lt _ l.pos⟩ := by rfl

@[simp, grind =]
theorem val_shiftIdx {L : ℕ} (l : Fin L) (k : ℕ) :
    (shiftIdx l k).1 = (L + l.1 - k % L) % L := by rfl

@[simp, grind =]
theorem shiftIdx_zero {L : ℕ} (l : Fin L) : shiftIdx l 0 = l := by
  ext
  simp [Nat.mod_eq_of_lt l.2]

/-- Modular compatibility of `shiftIdx` with subtraction in `ZMod L`. -/
theorem zmod_shiftIdx {L : ℕ} (l : Fin L) (k : ℕ) :
    ((shiftIdx l k).1 : ZMod L) = (l.1 : ZMod L) - (k : ZMod L) := by
  have hmod : k % L < L := Nat.mod_lt k l.pos
  have hle : k % L ≤ L + l.1 := by omega
  apply eq_sub_of_add_eq
  rw [val_shiftIdx, ZMod.natCast_mod, ← ZMod.natCast_mod k L, ← Nat.cast_add,
    Nat.sub_add_cancel hle, Nat.cast_add, ZMod.natCast_self, zero_add]

private lemma fin_eq_of_zmod_eq {L : ℕ} {x y : Fin L}
    (h : (x.1 : ZMod L) = (y.1 : ZMod L)) : x = y := by
  have : NeZero L := ⟨x.pos.ne'⟩
  ext
  have hval := congrArg ZMod.val h
  simpa [ZMod.val_natCast, Nat.mod_eq_of_lt x.2, Nat.mod_eq_of_lt y.2] using hval

/-- Composition law for cyclic modular shifts. -/
theorem shiftIdx_add {L : ℕ} (l : Fin L) (k₁ k₂ : ℕ) :
    shiftIdx (shiftIdx l k₁) k₂ = shiftIdx l (k₁ + k₂) := by
  refine fin_eq_of_zmod_eq ?_
  rw [zmod_shiftIdx, zmod_shiftIdx, zmod_shiftIdx]
  push_cast
  ring

/-- Cyclic modular shift `l ↦ shiftIdx l k` is bijective on `Fin L`. -/
theorem shiftIdx_bijective (L k : ℕ) : Function.Bijective (fun l : Fin L ↦ shiftIdx l k) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact ⟨fun l ↦ l.elim0, fun l ↦ l.elim0⟩
  · refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun l₁ l₂ h ↦ ?_, rfl⟩
    have hz : ((shiftIdx l₁ k).1 : ZMod L) = ((shiftIdx l₂ k).1 : ZMod L) :=
      congrArg (fun x : Fin L ↦ (x.1 : ZMod L)) h
    rw [zmod_shiftIdx, zmod_shiftIdx, sub_left_inj] at hz
    exact fin_eq_of_zmod_eq hz

/-- Discrete Gabor atom `g_{n, m}(l) = exp (2π i m b l / L) * g (l - n a)` in
`EuclideanSpace ℂ (Fin L)`. -/
noncomputable def discreteGaborAtom {L : ℕ} (g : EuclideanSpace ℂ (Fin L)) (a b : ℕ)
    (n : Fin (L / a)) (m : Fin (L / b)) : EuclideanSpace ℂ (Fin L) :=
  WithLp.toLp 2 fun l : Fin L ↦
    Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) * (b : ℂ) * (l.1 : ℂ) / (L : ℂ)) *
      g (shiftIdx l (n.1 * a))

theorem discreteGaborAtom_def {L : ℕ} (g : EuclideanSpace ℂ (Fin L)) (a b : ℕ)
    (n : Fin (L / a)) (m : Fin (L / b)) :
    discreteGaborAtom g a b n m = WithLp.toLp 2 fun l : Fin L ↦
      Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) * (b : ℂ) * (l.1 : ℂ) / (L : ℂ)) *
        g (shiftIdx l (n.1 * a)) := by rfl

@[simp, grind =]
theorem discreteGaborAtom_apply {L : ℕ} (g : EuclideanSpace ℂ (Fin L)) (a b : ℕ)
    (n : Fin (L / a)) (m : Fin (L / b)) (l : Fin L) :
    discreteGaborAtom g a b n m l =
      Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) * (b : ℂ) * (l.1 : ℂ) / (L : ℂ)) *
        g (shiftIdx l (n.1 * a)) := by rfl

/-- The `L × ((L / a) × (L / b))` Gabor dictionary matrix whose `(n, m)`-column is
`discreteGaborAtom g a b n m`. -/
noncomputable def discreteGaborMatrix {L : ℕ} (g : EuclideanSpace ℂ (Fin L)) (a b : ℕ) :
    Matrix (Fin L) (Fin (L / a) × Fin (L / b)) ℂ :=
  Matrix.of fun l p ↦ discreteGaborAtom g a b p.1 p.2 l

theorem discreteGaborMatrix_def {L : ℕ} (g : EuclideanSpace ℂ (Fin L)) (a b : ℕ) :
    discreteGaborMatrix g a b = Matrix.of fun l p ↦ discreteGaborAtom g a b p.1 p.2 l := by rfl

@[simp, grind =]
theorem discreteGaborMatrix_apply {L : ℕ} (g : EuclideanSpace ℂ (Fin L)) (a b : ℕ)
    (l : Fin L) (p : Fin (L / a) × Fin (L / b)) :
    discreteGaborMatrix g a b l p = discreteGaborAtom g a b p.1 p.2 l := by rfl

@[simp, grind =]
theorem frameCol_discreteGaborMatrix {L : ℕ} (g : EuclideanSpace ℂ (Fin L)) (a b : ℕ)
    (p : Fin (L / a) × Fin (L / b)) :
    Matrix.frameCol (discreteGaborMatrix g a b) p = discreteGaborAtom g a b p.1 p.2 := by rfl

/-- The number of atoms `(L / a) * (L / b)` in the Gabor system equals `L ^ 2 / (a * b)` when
`a ∣ L` and `b ∣ L`. -/
theorem card_gaborIndex_eq {L a b : ℕ} (ha : a ∣ L) (hb : b ∣ L) :
    Fintype.card (Fin (L / a) × Fin (L / b)) = L ^ 2 / (a * b) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rcases Nat.eq_zero_or_pos a with rfl | ha_pos
  · simp [zero_dvd_iff.mp ha]
  rcases Nat.eq_zero_or_pos b with rfl | hb_pos
  · simp [zero_dvd_iff.mp hb]
  obtain ⟨N, hLa⟩ := ha
  obtain ⟨M, hLb⟩ := hb
  have h1 : L ^ 2 = (a * b) * (N * M) := by
    calc L ^ 2 = L * L := sq L
      _ = (a * N) * (b * M) := congrArg₂ (· * ·) hLa hLb
      _ = (a * b) * (N * M) := by ring
  calc (L / a) * (L / b)
      = ((a * N) / a) * ((b * M) / b) := by rw [← hLa, ← hLb]
    _ = N * M := by rw [Nat.mul_div_cancel_left _ ha_pos, Nat.mul_div_cancel_left _ hb_pos]
    _ = (a * b) * (N * M) / (a * b) := (Nat.mul_div_cancel_left _ (Nat.mul_pos ha_pos hb_pos)).symm
    _ = L ^ 2 / (a * b) := by rw [← h1]

/-- `(g, a, b)` is a discrete Gabor frame on `ℂ^L` when `0 < L`, `a ∣ L`, `b ∣ L`,
and the time-frequency shifts `{g_{n, m}}` span `EuclideanSpace ℂ (Fin L)`. -/
def IsDiscreteGaborFrame {L : ℕ} (g : EuclideanSpace ℂ (Fin L)) (a b : ℕ) : Prop :=
  0 < L ∧ a ∣ L ∧ b ∣ L ∧
    Submodule.span ℂ (Set.range fun p : Fin (L / a) × Fin (L / b) ↦
      discreteGaborAtom g a b p.1 p.2) = ⊤

theorem isDiscreteGaborFrame_def {L : ℕ} (g : EuclideanSpace ℂ (Fin L)) (a b : ℕ) :
    IsDiscreteGaborFrame g a b = (0 < L ∧ a ∣ L ∧ b ∣ L ∧
      Submodule.span ℂ (Set.range fun p : Fin (L / a) × Fin (L / b) ↦
        discreteGaborAtom g a b p.1 p.2) = ⊤) := by rfl

@[simp, grind =]
theorem isDiscreteGaborFrame_iff {L : ℕ} {g : EuclideanSpace ℂ (Fin L)} {a b : ℕ} :
    IsDiscreteGaborFrame g a b ↔ 0 < L ∧ a ∣ L ∧ b ∣ L ∧
      Submodule.span ℂ (Set.range fun p : Fin (L / a) × Fin (L / b) ↦
        discreteGaborAtom g a b p.1 p.2) = ⊤ := by rfl

theorem IsDiscreteGaborFrame.pos_dim {L : ℕ} {g : EuclideanSpace ℂ (Fin L)} {a b : ℕ}
    (h : IsDiscreteGaborFrame g a b) : 0 < L := h.1

theorem IsDiscreteGaborFrame.dvd_time {L : ℕ} {g : EuclideanSpace ℂ (Fin L)} {a b : ℕ}
    (h : IsDiscreteGaborFrame g a b) : a ∣ L := h.2.1

theorem IsDiscreteGaborFrame.dvd_freq {L : ℕ} {g : EuclideanSpace ℂ (Fin L)} {a b : ℕ}
    (h : IsDiscreteGaborFrame g a b) : b ∣ L := h.2.2.1

theorem IsDiscreteGaborFrame.pos_time {L : ℕ} {g : EuclideanSpace ℂ (Fin L)} {a b : ℕ}
    (h : IsDiscreteGaborFrame g a b) : 0 < a :=
  Nat.pos_of_ne_zero fun ha ↦ h.1.ne' (zero_dvd_iff.mp (ha ▸ h.2.1))

theorem IsDiscreteGaborFrame.pos_freq {L : ℕ} {g : EuclideanSpace ℂ (Fin L)} {a b : ℕ}
    (h : IsDiscreteGaborFrame g a b) : 0 < b :=
  Nat.pos_of_ne_zero fun hb ↦ h.1.ne' (zero_dvd_iff.mp (hb ▸ h.2.2.1))

theorem IsDiscreteGaborFrame.span_eq_top {L : ℕ} {g : EuclideanSpace ℂ (Fin L)} {a b : ℕ}
    (h : IsDiscreteGaborFrame g a b) :
    Submodule.span ℂ (Set.range fun p : Fin (L / a) × Fin (L / b) ↦
      discreteGaborAtom g a b p.1 p.2) = ⊤ := h.2.2.2

/-- Equivalence between spanning `EuclideanSpace ℂ (Fin L)` and spanning by columns of
`discreteGaborMatrix g a b`. -/
theorem isDiscreteGaborFrame_iff_span_frameCol {L : ℕ} {g : EuclideanSpace ℂ (Fin L)}
    {a b : ℕ} :
    IsDiscreteGaborFrame g a b ↔ 0 < L ∧ a ∣ L ∧ b ∣ L ∧
      Submodule.span ℂ (Set.range (Matrix.frameCol (discreteGaborMatrix g a b))) = ⊤ := by
  have hcol : Matrix.frameCol (discreteGaborMatrix g a b) =
      fun p : Fin (L / a) × Fin (L / b) ↦ discreteGaborAtom g a b p.1 p.2 :=
    funext (frameCol_discreteGaborMatrix g a b)
  rw [isDiscreteGaborFrame_iff, hcol]

end DiscreteGaborSystem

/-! ### Gabor analysis operator (DGT) -/

section GaborAnalysisOp

/-- The Gabor analysis operator (digital Gabor transform)
`Φ_g : ℂ^L →ₗ[ℂ] Matrix (Fin (L / b)) (Fin (L / a)) ℂ`, with `(m, n)` entry
`∑ l, x l * conj (g (l - n a)) * exp (-2π i m b l / L)`. -/
noncomputable def gaborAnalysisOp {L : ℕ} (g : EuclideanSpace ℂ (Fin L)) (a b : ℕ) :
    EuclideanSpace ℂ (Fin L) →ₗ[ℂ] Matrix (Fin (L / b)) (Fin (L / a)) ℂ where
  toFun x := Matrix.of fun m n ↦
    ∑ l : Fin L, x l * star (g (shiftIdx l (n.1 * a))) *
      Complex.exp (-2 * Real.pi * Complex.I * (m.1 : ℂ) * (b : ℂ) * (l.1 : ℂ) / (L : ℂ))
  map_add' x y := by
    ext m n
    simp only [Matrix.of_apply, Matrix.add_apply, PiLp.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    ext m n
    simp only [Matrix.of_apply, Matrix.smul_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring

theorem gaborAnalysisOp_apply {L : ℕ} (g : EuclideanSpace ℂ (Fin L)) (a b : ℕ)
    (x : EuclideanSpace ℂ (Fin L)) (m : Fin (L / b)) (n : Fin (L / a)) :
    gaborAnalysisOp g a b x m n =
      ∑ l : Fin L, x l * star (g (shiftIdx l (n.1 * a))) *
        Complex.exp (-2 * Real.pi * Complex.I * (m.1 : ℂ) * (b : ℂ) * (l.1 : ℂ) / (L : ℂ)) := by
  rfl

/-- Entries of `gaborAnalysisOp g a b x` coincide with inner products `⟪g_{n, m}, x⟫_ℂ`. -/
theorem gaborAnalysisOp_apply_eq_inner {L : ℕ} (g : EuclideanSpace ℂ (Fin L)) (a b : ℕ)
    (x : EuclideanSpace ℂ (Fin L)) (m : Fin (L / b)) (n : Fin (L / a)) :
    gaborAnalysisOp g a b x m n = ⟪discreteGaborAtom g a b n m, x⟫_ℂ := by
  simp only [gaborAnalysisOp_apply, PiLp.inner_apply, RCLike.inner_apply,
    discreteGaborAtom_apply, Complex.star_def, map_mul, ← Complex.exp_conj]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hconj : (starRingEnd ℂ) (2 * (Real.pi : ℂ) * Complex.I * (m.1 : ℂ) * (b : ℂ) *
      (l.1 : ℂ) / (L : ℂ)) =
      -2 * (Real.pi : ℂ) * Complex.I * (m.1 : ℂ) * (b : ℂ) * (l.1 : ℂ) / (L : ℂ) := by
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      Complex.conj_natCast]
    ring
  rw [hconj]
  ring

/-- Flattened vector version of the Gabor analysis operator
`ℂ^L →ₗ[ℂ] (Fin (L / a) × Fin (L / b) → ℂ)` matching `TauCeti.analysisMap` on `discreteGaborAtom`.
-/
noncomputable def gaborAnalysisVecOp {L : ℕ} (g : EuclideanSpace ℂ (Fin L)) (a b : ℕ) :
    EuclideanSpace ℂ (Fin L) →ₗ[ℂ] (Fin (L / a) × Fin (L / b) → ℂ) where
  toFun x p := gaborAnalysisOp g a b x p.2 p.1
  map_add' x y := by ext p; simp
  map_smul' c x := by ext p; simp

@[simp, grind =]
theorem gaborAnalysisVecOp_apply {L : ℕ} (g : EuclideanSpace ℂ (Fin L)) (a b : ℕ)
    (x : EuclideanSpace ℂ (Fin L)) (p : Fin (L / a) × Fin (L / b)) :
    gaborAnalysisVecOp g a b x p = gaborAnalysisOp g a b x p.2 p.1 := by rfl

theorem gaborAnalysisVecOp_eq_tauCeti_analysisMap {L : ℕ} (g : EuclideanSpace ℂ (Fin L))
    (a b : ℕ) (x : EuclideanSpace ℂ (Fin L)) (p : Fin (L / a) × Fin (L / b)) :
    gaborAnalysisVecOp g a b x p =
      TauCeti.analysisMap ℂ (fun q : Fin (L / a) × Fin (L / b) ↦
        discreteGaborAtom g a b q.1 q.2) x p := by
  simp [gaborAnalysisOp_apply_eq_inner]

end GaborAnalysisOp

/-! ### Zauner matrix, Zauner unitary, and star window -/

section ZaunerDefs

/-- The `2 × 2` Zauner matrix `Z = [[0, β], [1, β]]` over `ZMod L` where
`β = L - 1 ≡ -1 (mod L)`. -/
def zaunerMat (L : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod L) :=
  Matrix.of fun
    | 0, 0 => 0
    | 0, 1 => ((L : ℤ) - 1 : ℤ)
    | 1, 0 => 1
    | 1, 1 => ((L : ℤ) - 1 : ℤ)

theorem zaunerMat_def (L : ℕ) :
    zaunerMat L = Matrix.of fun
      | 0, 0 => 0
      | 0, 1 => ((L : ℤ) - 1 : ℤ)
      | 1, 0 => 1
      | 1, 1 => ((L : ℤ) - 1 : ℤ) := by rfl

@[simp, grind =]
theorem zaunerMat_apply_zero_zero (L : ℕ) : zaunerMat L 0 0 = 0 := by rfl

@[simp, grind =]
theorem zaunerMat_apply_zero_one (L : ℕ) : zaunerMat L 0 1 = -1 := by
  simp [zaunerMat]

@[simp, grind =]
theorem zaunerMat_apply_one_zero (L : ℕ) : zaunerMat L 1 0 = 1 := by rfl

@[simp, grind =]
theorem zaunerMat_apply_one_one (L : ℕ) : zaunerMat L 1 1 = -1 := by
  simp [zaunerMat]

/-- The root of unity `τ = -exp (i π / L)` appearing in the Zauner unitary. -/
noncomputable def zaunerTau (L : ℕ) : ℂ :=
  -Complex.exp (Complex.I * Real.pi / (L : ℂ))

theorem zaunerTau_def (L : ℕ) :
    zaunerTau L = -Complex.exp (Complex.I * Real.pi / (L : ℂ)) := by rfl

theorem zaunerTau_ne_zero (L : ℕ) : zaunerTau L ≠ 0 := by
  rw [zaunerTau_def]
  exact neg_ne_zero.mpr (Complex.exp_ne_zero _)

/-- The Zauner unitary matrix `U_Z` on `ℂ^L`, given for `0`-indexed `u, v : Fin L`
by `(exp (i θ) / √L) * τ ^ (βInv * ((L - 1) * u^2 - 2 * u * v))`. -/
noncomputable def zaunerUnitary (L : ℕ) (βInv : ℤ) (θ : ℝ) : Matrix (Fin L) (Fin L) ℂ :=
  Matrix.of fun u v : Fin L ↦
    (Complex.exp (Complex.I * (θ : ℂ)) / (Real.sqrt L : ℂ)) *
      (zaunerTau L) ^ (βInv * (((L : ℤ) - 1) * (u.1 : ℤ) ^ 2 - 2 * (u.1 : ℤ) * (v.1 : ℤ)))

theorem zaunerUnitary_def (L : ℕ) (βInv : ℤ) (θ : ℝ) :
    zaunerUnitary L βInv θ = Matrix.of fun u v : Fin L ↦
      (Complex.exp (Complex.I * (θ : ℂ)) / (Real.sqrt L : ℂ)) *
        (zaunerTau L) ^
          (βInv * (((L : ℤ) - 1) * (u.1 : ℤ) ^ 2 - 2 * (u.1 : ℤ) * (v.1 : ℤ))) := by rfl

@[simp, grind =]
theorem zaunerUnitary_apply (L : ℕ) (βInv : ℤ) (θ : ℝ) (u v : Fin L) :
    zaunerUnitary L βInv θ u v =
      (Complex.exp (Complex.I * (θ : ℂ)) / (Real.sqrt L : ℂ)) *
        (zaunerTau L) ^
          (βInv * (((L : ℤ) - 1) * (u.1 : ℤ) ^ 2 - 2 * (u.1 : ℤ) * (v.1 : ℤ))) := by rfl

/-- A nonzero vector `g : EuclideanSpace ℂ (Fin L)` is a *star window* for `(L, βInv, θ)` if it
is an eigenvector of `zaunerUnitary L βInv θ`. -/
def IsStarWindow {L : ℕ} (βInv : ℤ) (θ : ℝ) (g : EuclideanSpace ℂ (Fin L)) : Prop :=
  g ≠ 0 ∧ ∃ μ : ℂ, (zaunerUnitary L βInv θ).mulVec g.ofLp = μ • g.ofLp

theorem isStarWindow_def {L : ℕ} (βInv : ℤ) (θ : ℝ) (g : EuclideanSpace ℂ (Fin L)) :
    IsStarWindow βInv θ g =
      (g ≠ 0 ∧ ∃ μ : ℂ, (zaunerUnitary L βInv θ).mulVec g.ofLp = μ • g.ofLp) := by rfl

@[simp, grind =]
theorem isStarWindow_iff {L : ℕ} {βInv : ℤ} {θ : ℝ} {g : EuclideanSpace ℂ (Fin L)} :
    IsStarWindow βInv θ g ↔
      g ≠ 0 ∧ ∃ μ : ℂ, (zaunerUnitary L βInv θ).mulVec g.ofLp = μ • g.ofLp := by rfl

/-- Characterization of `IsStarWindow` via `Module.End.HasEigenvector` of `toEuclideanLin`. -/
theorem isStarWindow_iff_exists_hasEigenvector {L : ℕ} {βInv : ℤ} {θ : ℝ}
    {g : EuclideanSpace ℂ (Fin L)} :
    IsStarWindow βInv θ g ↔
      ∃ μ : ℂ, Module.End.HasEigenvector (Matrix.toEuclideanLin (zaunerUnitary L βInv θ)) μ g := by
  rw [isStarWindow_iff]
  constructor
  · rintro ⟨hg0, μ, hmul⟩
    refine ⟨μ, Module.End.mem_eigenspace_iff.mpr ?_, hg0⟩
    ext l
    exact congrFun hmul l
  · rintro ⟨μ, hmem, hg0⟩
    refine ⟨hg0, μ, funext fun l ↦ ?_⟩
    exact congrFun (congrArg WithLp.ofLp (Module.End.mem_eigenspace_iff.mp hmem)) l

/-- The star-DGT operator associated with a window vector `g_*` and lattice `(a, b)`. -/
noncomputable abbrev starDGT {L : ℕ} (g : EuclideanSpace ℂ (Fin L)) (a b : ℕ) :
    EuclideanSpace ℂ (Fin L) →ₗ[ℂ] Matrix (Fin (L / b)) (Fin (L / a)) ℂ :=
  gaborAnalysisOp g a b

/-- Flattened vector star-DGT operator associated with a window vector `g_*` and lattice `(a, b)`.
-/
noncomputable abbrev starDGTVec {L : ℕ} (g : EuclideanSpace ℂ (Fin L)) (a b : ℕ) :
    EuclideanSpace ℂ (Fin L) →ₗ[ℂ] (Fin (L / a) × Fin (L / b) → ℂ) :=
  gaborAnalysisVecOp g a b

end ZaunerDefs

/-! ### Full-spark and spark-deficient frames -/

section SparkDefs

/-- A matrix `Φ : Matrix (Fin L) J ℂ` is *full spark* (as a frame in `ℂ^L`) if
every `L`-element subset of columns is `ℂ`-linearly independent. -/
def IsFullSparkFrame {L : ℕ} {J : Type*} (Φ : Matrix (Fin L) J ℂ) : Prop :=
  ∀ S : Finset J, S.card = L → LinearIndependent ℂ fun j : S ↦ Matrix.frameCol Φ j.1

theorem isFullSparkFrame_def {L : ℕ} {J : Type*} (Φ : Matrix (Fin L) J ℂ) :
    IsFullSparkFrame Φ =
      (∀ S : Finset J, S.card = L → LinearIndependent ℂ fun j : S ↦ Matrix.frameCol Φ j.1) := by
  rfl

@[simp, grind =]
theorem isFullSparkFrame_iff {L : ℕ} {J : Type*} {Φ : Matrix (Fin L) J ℂ} :
    IsFullSparkFrame Φ ↔
      ∀ S : Finset J, S.card = L → LinearIndependent ℂ fun j : S ↦ Matrix.frameCol Φ j.1 := by
  rfl

/-- A frame matrix `Φ : Matrix (Fin L) J ℂ` is *spark deficient* if it is not full
spark, i.e. some `L`-element subset of columns is linearly dependent. -/
def IsSparkDeficientFrame {L : ℕ} {J : Type*} (Φ : Matrix (Fin L) J ℂ) : Prop :=
  ¬ IsFullSparkFrame Φ

theorem isSparkDeficientFrame_def {L : ℕ} {J : Type*} (Φ : Matrix (Fin L) J ℂ) :
    IsSparkDeficientFrame Φ = ¬ IsFullSparkFrame Φ := by rfl

@[simp, grind =]
theorem isSparkDeficientFrame_iff {L : ℕ} {J : Type*} {Φ : Matrix (Fin L) J ℂ} :
    IsSparkDeficientFrame Φ ↔ ¬ IsFullSparkFrame Φ := by rfl

/-- Characterization of `IsSparkDeficientFrame` via `Matrix.IsLinearlyDependentSubfamily`. -/
theorem isSparkDeficientFrame_iff_exists_dependent {L : ℕ} {J : Type*} {Φ : Matrix (Fin L) J ℂ} :
    IsSparkDeficientFrame Φ ↔
      ∃ S : Finset J, S.card = L ∧ Matrix.IsLinearlyDependentSubfamily Φ S := by
  simp [isSparkDeficientFrame_iff, isFullSparkFrame_iff]

/-- Overdetermined / underdetermined bridge: when `L < Fintype.card J`, `IsFullSparkFrame Φ`
agrees with `Matrix.IsFullSpark Φ`. -/
theorem isFullSparkFrame_iff_isFullSpark {L : ℕ} {J : Type*} [Fintype J]
    {Φ : Matrix (Fin L) J ℂ} (hcard : L < Fintype.card J) :
    IsFullSparkFrame Φ ↔ Matrix.IsFullSpark Φ := by
  have hcard' : Fintype.card (Fin L) < Fintype.card J := by simpa using hcard
  rw [Matrix.isFullSpark_iff_forall_card_le hcard', isFullSparkFrame_iff]
  simp only [Fintype.card_fin, Matrix.isLinearlyDependentSubfamily_iff, not_not]
  refine ⟨fun h S hSL ↦ ?_, fun h S hS ↦ h S hS.le⟩
  obtain ⟨T, hST, hTcard⟩ := Finset.exists_superset_card_eq hSL hcard.le
  exact (h T hTcard).comp (Set.inclusion hST) (Set.inclusion_injective hST)

/-- When `L < Fintype.card J`, `IsFullSparkFrame Φ` agrees with `Matrix.InGeneralLinearPosition`. -/
theorem isFullSparkFrame_iff_inGeneralLinearPosition {L : ℕ} {J : Type*} [Fintype J]
    {Φ : Matrix (Fin L) J ℂ} (hcard : L < Fintype.card J) :
    IsFullSparkFrame Φ ↔ Φ.InGeneralLinearPosition := by
  rw [isFullSparkFrame_iff_isFullSpark hcard, Matrix.isFullSpark_iff_inGeneralLinearPosition]
  simp [hcard]

/-- When `L < Fintype.card J`, `IsSparkDeficientFrame Φ` holds iff `Matrix.spark Φ ≤ L`. -/
theorem isSparkDeficientFrame_iff_spark_le {L : ℕ} {J : Type*} [Fintype J]
    {Φ : Matrix (Fin L) J ℂ} (hcard : L < Fintype.card J) :
    IsSparkDeficientFrame Φ ↔ Φ.spark ≤ (L : ℕ∞) := by
  rw [isSparkDeficientFrame_iff, isFullSparkFrame_iff_inGeneralLinearPosition hcard,
    Matrix.inGeneralLinearPosition_iff_card_add_one_le_spark, Fintype.card_fin, not_le]
  cases h : Φ.spark with
  | top => simp
  | coe k =>
    change ((k : ℕ∞) < ((L + 1 : ℕ) : ℕ∞)) ↔ ((k : ℕ∞) ≤ (L : ℕ∞))
    norm_cast
    omega

/-- When `L < Fintype.card J`, `IsSparkDeficientFrame Φ` holds iff `Matrix.sparkNat Φ ≤ L`. -/
theorem isSparkDeficientFrame_iff_sparkNat_le {L : ℕ} {J : Type*} [Fintype J]
    {Φ : Matrix (Fin L) J ℂ} (hcard : L < Fintype.card J) :
    IsSparkDeficientFrame Φ ↔ Φ.sparkNat ≤ L := by
  have hcard' : Fintype.card (Fin L) < Fintype.card J := by simpa using hcard
  have htop : Φ.spark ≠ ⊤ := Matrix.spark_ne_top_of_card_lt Φ hcard'
  rw [isSparkDeficientFrame_iff_spark_le hcard, ← Matrix.natCast_sparkNat_eq_spark htop]
  norm_cast

/-- Any linearly dependent column subfamily of size `≤ L` certifies `IsSparkDeficientFrame Φ`. -/
theorem isSparkDeficientFrame_of_dependent_le {L : ℕ} {J : Type*} [Fintype J]
    {Φ : Matrix (Fin L) J ℂ} (hcard : L ≤ Fintype.card J) {S : Finset J} (hSL : S.card ≤ L)
    (hdep : Matrix.IsLinearlyDependentSubfamily Φ S) : IsSparkDeficientFrame Φ := by
  obtain ⟨T, hST, hTcard⟩ := Finset.exists_superset_card_eq hSL hcard
  exact isSparkDeficientFrame_iff_exists_dependent.mpr ⟨T, hTcard, hdep.mono hST⟩

end SparkDefs

/-! ### Analysis `l1` optimization problems `\eqref{regl1}` and `\eqref{regl1d}` -/

section AnalysisOptimization

/-- The `l1` norm `‖z‖₁ = ∑ p, ‖z p‖` on a finite-dimensional coefficient space `P → 𝕜`. -/
noncomputable def l1Norm {P 𝕜 : Type*} [Fintype P] [NormedAddCommGroup 𝕜] (z : P → 𝕜) : ℝ :=
  ∑ p : P, ‖z p‖

theorem l1Norm_def {P 𝕜 : Type*} [Fintype P] [NormedAddCommGroup 𝕜] (z : P → 𝕜) :
    l1Norm z = ∑ p : P, ‖z p‖ := by rfl

@[simp, grind =]
theorem l1Norm_zero {P 𝕜 : Type*} [Fintype P] [NormedAddCommGroup 𝕜] :
    l1Norm (0 : P → 𝕜) = 0 := by simp [l1Norm_def]

theorem l1Norm_nonneg {P 𝕜 : Type*} [Fintype P] [NormedAddCommGroup 𝕜] (z : P → 𝕜) :
    0 ≤ l1Norm z := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

theorem l1Norm_eq_zero_iff {P 𝕜 : Type*} [Fintype P] [NormedAddCommGroup 𝕜] (z : P → 𝕜) :
    l1Norm z = 0 ↔ z = 0 := by
  rw [l1Norm_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ norm_nonneg _]
  exact ⟨fun h ↦ funext fun p ↦ norm_eq_zero.mp (h p (Finset.mem_univ p)),
    fun h p _ ↦ by simp [h]⟩

theorem l1Norm_add_le {P 𝕜 : Type*} [Fintype P] [NormedAddCommGroup 𝕜] (u v : P → 𝕜) :
    l1Norm (u + v) ≤ l1Norm u + l1Norm v := by
  simp only [l1Norm_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun p _ ↦ norm_add_le (u p) (v p)

theorem l1Norm_smul {P 𝕜 : Type*} [Fintype P] [NormedField 𝕜] (c : 𝕜) (z : P → 𝕜) :
    l1Norm (c • z) = ‖c‖ * l1Norm z := by
  simp only [l1Norm_def, Pi.smul_apply, smul_eq_mul, norm_mul, Finset.mul_sum]

theorem l1Norm_real_smul {P 𝕜 : Type*} [Fintype P] [RCLike 𝕜] (c : ℝ) (z : P → 𝕜) :
    l1Norm (c • z) = |c| * l1Norm z := by
  simp only [l1Norm_def, Pi.smul_apply, norm_smul, Real.norm_eq_abs, Finset.mul_sum]

theorem convexOn_l1Norm {P 𝕜 : Type*} [Fintype P] [RCLike 𝕜] :
    ConvexOn ℝ Set.univ (l1Norm : (P → 𝕜) → ℝ) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb _ ↦ ?_⟩
  simp only [smul_eq_mul]
  calc l1Norm (a • u + b • v)
      ≤ l1Norm (a • u) + l1Norm (b • v) := l1Norm_add_le _ _
    _ = a * l1Norm u + b * l1Norm v := by
        rw [l1Norm_real_smul, l1Norm_real_smul, abs_of_nonneg ha, abs_of_nonneg hb]

theorem continuous_l1Norm {P 𝕜 : Type*} [Fintype P] [NormedAddCommGroup 𝕜] :
    Continuous (l1Norm : (P → 𝕜) → ℝ) := by
  have h : (l1Norm : (P → 𝕜) → ℝ) = fun z ↦ ∑ p : P, ‖z p‖ := funext l1Norm_def
  rw [h]
  fun_prop

/-- Isometric `ℝ`-linear embedding of `EuclideanSpace ℝ (Fin L)` into `EuclideanSpace ℂ (Fin L)`
given coordinatewise by `Complex.ofReal`. -/
noncomputable def realToComplexEuclidean {L : ℕ} :
    EuclideanSpace ℝ (Fin L) →ₗ[ℝ] EuclideanSpace ℂ (Fin L) where
  toFun x := WithLp.toLp 2 fun l ↦ (x l : ℂ)
  map_add' x y := PiLp.ext fun l ↦ by simp
  map_smul' c x := PiLp.ext fun l ↦ by simp

theorem realToComplexEuclidean_def {L : ℕ} (x : EuclideanSpace ℝ (Fin L)) :
    realToComplexEuclidean x = WithLp.toLp 2 fun l ↦ (x l : ℂ) := by rfl

@[simp, grind =]
theorem realToComplexEuclidean_apply {L : ℕ} (x : EuclideanSpace ℝ (Fin L)) (l : Fin L) :
    realToComplexEuclidean x l = (x l : ℂ) := by rfl

theorem norm_realToComplexEuclidean {L : ℕ} (x : EuclideanSpace ℝ (Fin L)) :
    ‖realToComplexEuclidean x‖ = ‖x‖ := by
  have hsq : ‖realToComplexEuclidean x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp [Complex.norm_real]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

theorem realToComplexEuclidean_injective (L : ℕ) :
    Function.Injective (realToComplexEuclidean (L := L)) := by
  intro x y hxy
  ext l
  exact Complex.ofReal_injective
    (congrArg (fun v : EuclideanSpace ℂ (Fin L) ↦ v l) hxy)

/-- Feasible set `{x ∈ 𝕜^L : ‖A x - y‖₂ ≤ η}` for the analysis Compressed Sensing problem. -/
def csFeasibleSet {L K : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : EuclideanSpace 𝕜 (Fin L) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin K))
    (y : EuclideanSpace 𝕜 (Fin K)) (η : ℝ) : Set (EuclideanSpace 𝕜 (Fin L)) :=
  {x | ‖A x - y‖ ≤ η}

theorem csFeasibleSet_def {L K : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : EuclideanSpace 𝕜 (Fin L) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin K))
    (y : EuclideanSpace 𝕜 (Fin K)) (η : ℝ) :
    csFeasibleSet A y η = {x | ‖A x - y‖ ≤ η} := by rfl

@[simp, grind =]
theorem mem_csFeasibleSet_iff {L K : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : EuclideanSpace 𝕜 (Fin L) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin K)}
    {y : EuclideanSpace 𝕜 (Fin K)} {η : ℝ} {x : EuclideanSpace 𝕜 (Fin L)} :
    x ∈ csFeasibleSet A y η ↔ ‖A x - y‖ ≤ η := by rfl

/-- Feasible set `{x ∈ 𝕜^L : ‖x - y‖₂ ≤ η}` for the analysis denoising problem. -/
def denoisingFeasibleSet {L : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (y : EuclideanSpace 𝕜 (Fin L)) (η : ℝ) : Set (EuclideanSpace 𝕜 (Fin L)) :=
  {x | ‖x - y‖ ≤ η}

theorem denoisingFeasibleSet_def {L : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (y : EuclideanSpace 𝕜 (Fin L)) (η : ℝ) :
    denoisingFeasibleSet y η = {x | ‖x - y‖ ≤ η} := by rfl

@[simp, grind =]
theorem mem_denoisingFeasibleSet_iff {L : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {y : EuclideanSpace 𝕜 (Fin L)} {η : ℝ} {x : EuclideanSpace 𝕜 (Fin L)} :
    x ∈ denoisingFeasibleSet y η ↔ ‖x - y‖ ≤ η := by rfl

theorem denoisingFeasibleSet_eq_closedBall {L : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (y : EuclideanSpace 𝕜 (Fin L)) (η : ℝ) :
    denoisingFeasibleSet y η = Metric.closedBall y η := by
  ext x
  simp [Metric.mem_closedBall, dist_eq_norm]

/-- `x₀` solves the analysis Compressed Sensing problem:
`min_{x ∈ 𝕜^L} ‖Φ x‖₁` subject to `‖A x - y‖₂ ≤ η`. -/
def IsAnalysisCSMinimizer {L K : ℕ} {P 𝕜 : Type*} [Fintype P] [RCLike 𝕜]
    (Φ : EuclideanSpace 𝕜 (Fin L) →ₗ[𝕜] (P → 𝕜))
    (A : EuclideanSpace 𝕜 (Fin L) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin K))
    (y : EuclideanSpace 𝕜 (Fin K)) (η : ℝ) (x₀ : EuclideanSpace 𝕜 (Fin L)) : Prop :=
  x₀ ∈ csFeasibleSet A y η ∧ IsMinOn (fun x ↦ l1Norm (Φ x)) (csFeasibleSet A y η) x₀

theorem isAnalysisCSMinimizer_def {L K : ℕ} {P 𝕜 : Type*} [Fintype P] [RCLike 𝕜]
    (Φ : EuclideanSpace 𝕜 (Fin L) →ₗ[𝕜] (P → 𝕜))
    (A : EuclideanSpace 𝕜 (Fin L) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin K))
    (y : EuclideanSpace 𝕜 (Fin K)) (η : ℝ) (x₀ : EuclideanSpace 𝕜 (Fin L)) :
    IsAnalysisCSMinimizer Φ A y η x₀ =
      (x₀ ∈ csFeasibleSet A y η ∧ IsMinOn (fun x ↦ l1Norm (Φ x)) (csFeasibleSet A y η) x₀) := by
  rfl

@[simp, grind =]
theorem isAnalysisCSMinimizer_iff {L K : ℕ} {P 𝕜 : Type*} [Fintype P] [RCLike 𝕜]
    {Φ : EuclideanSpace 𝕜 (Fin L) →ₗ[𝕜] (P → 𝕜)}
    {A : EuclideanSpace 𝕜 (Fin L) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin K)}
    {y : EuclideanSpace 𝕜 (Fin K)} {η : ℝ} {x₀ : EuclideanSpace 𝕜 (Fin L)} :
    IsAnalysisCSMinimizer Φ A y η x₀ ↔
      x₀ ∈ csFeasibleSet A y η ∧ IsMinOn (fun x ↦ l1Norm (Φ x)) (csFeasibleSet A y η) x₀ := by
  rfl

/-- `x₀` solves the analysis denoising problem:
`min_{x ∈ 𝕜^L} ‖Φ x‖₁` subject to `‖x - y‖₂ ≤ η`. -/
def IsAnalysisDenoisingMinimizer {L : ℕ} {P 𝕜 : Type*} [Fintype P] [RCLike 𝕜]
    (Φ : EuclideanSpace 𝕜 (Fin L) →ₗ[𝕜] (P → 𝕜))
    (y : EuclideanSpace 𝕜 (Fin L)) (η : ℝ) (x₀ : EuclideanSpace 𝕜 (Fin L)) : Prop :=
  x₀ ∈ denoisingFeasibleSet y η ∧ IsMinOn (fun x ↦ l1Norm (Φ x)) (denoisingFeasibleSet y η) x₀

theorem isAnalysisDenoisingMinimizer_def {L : ℕ} {P 𝕜 : Type*} [Fintype P] [RCLike 𝕜]
    (Φ : EuclideanSpace 𝕜 (Fin L) →ₗ[𝕜] (P → 𝕜))
    (y : EuclideanSpace 𝕜 (Fin L)) (η : ℝ) (x₀ : EuclideanSpace 𝕜 (Fin L)) :
    IsAnalysisDenoisingMinimizer Φ y η x₀ =
      (x₀ ∈ denoisingFeasibleSet y η ∧
        IsMinOn (fun x ↦ l1Norm (Φ x)) (denoisingFeasibleSet y η) x₀) := by
  rfl

@[simp, grind =]
theorem isAnalysisDenoisingMinimizer_iff {L : ℕ} {P 𝕜 : Type*} [Fintype P] [RCLike 𝕜]
    {Φ : EuclideanSpace 𝕜 (Fin L) →ₗ[𝕜] (P → 𝕜)}
    {y : EuclideanSpace 𝕜 (Fin L)} {η : ℝ} {x₀ : EuclideanSpace 𝕜 (Fin L)} :
    IsAnalysisDenoisingMinimizer Φ y η x₀ ↔
      x₀ ∈ denoisingFeasibleSet y η ∧
        IsMinOn (fun x ↦ l1Norm (Φ x)) (denoisingFeasibleSet y η) x₀ := by
  rfl

end AnalysisOptimization

end Papers.arxiv_2110_09296
