module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vasiliki Kouni and Holger Rauhut, "Spark Deficient Gabor Frames for Inverse Problems",
arXiv:2110.09296 (2021-10-13), https://arxiv.org/abs/2110.09296. Original paper copyright (c)
2021 the authors, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2110_09296.GaborFrame
public import Papers.arxiv_2110_09296.Zauner

import Mathlib.Data.Nat.Squarefree

/-!
# Spark-Deficient Gabor Frames from Zauner Eigenvectors and Table I Verification

Proof of the main theorem of *Spark Deficient Gabor Frames for Inverse Problems*
(`arXiv:2110.09296` by Vasiliki Kouni and Holger Rauhut) for the unit time-frequency lattice
`(a, b) = (1, 1)` when `Odd L` and `3 ∣ L` (without requiring `Squarefree L`), existence of
analysis Compressed Sensing (`\eqref{regl1}`) and denoising (`\eqref{regl1d}`) `l1` minimizers for
the resulting star-DGT operator, non-vacuity, generalization, and hypothesis-sharpness witnesses,
and arithmetic verification of the parameters in Table I (``).

## Main declarations

- Orbit-basis-trace contradiction (`Papers.arxiv_2110_09296`): `zaunerOrbitMap`,
  `zaunerOrbitMap_injective`, `zaunerFinPair_zaunerOrbitMap`, `zaunerOrbitFinset`,
  `card_zaunerOrbitFinset`, `linearDependent_zaunerOrbitFinset`.
- Main theorem and star-DGT optimization (`Papers.arxiv_2110_09296`):
  `zauner_eigenvector_generates_sparkDeficient_gaborFrame_one_one`,
  `exists_sparkDeficient_gaborFrame_of_isStarWindow`,
  `exists_starWindow_sparkDeficient_gaborFrame_and_minimizers`,
  `exists_starWindow_sparkDeficient_gaborFrame_and_real_minimizers`.
- Intended-domain non-vacuity, generalization, and sharpness witnesses
  (`Papers.arxiv_2110_09296`): `threeStarWindow`, `isStarWindow_threeStarWindow`,
  `isSparkDeficient_threeStarWindow_one_one`, `not_isDiscreteGaborFrame_threeStarWindow_one_three`,
  `threeFullSparkStarWindow`, `isStarWindow_threeFullSparkStarWindow`,
  `isFullSparkFrame_of_isDiscreteGaborFrame_one_three`,
  `isFullSparkFrame_threeFullSparkStarWindow_one_three`, `exists_intended_starWindow_sdgf_fifteen`,
  `exists_starWindow_sdgf_not_squarefree_nine`, `twoFullSparkStarWindow`,
  `isStarWindow_twoFullSparkStarWindow`, `isFullSparkFrame_twoFullSparkStarWindow_one_one`,
  `exists_isStarWindow_not_isDiscreteGaborFrame_fifteen_five_one`,
  `exists_isStarWindow_not_isDiscreteGaborFrame_fiftyseven_one_nineteen`.
- Table I (``) parameter verification (`Papers.arxiv_2110_09296`):
  `tableI_row1_valid`, `tableI_row2_invalid_freq_dvd`, `tableI_row3_valid`, `tableI_row4_valid`,
  `tableI_row5_not_squarefree`.

## Source correspondence

From `bare_conf_ICCHA.tex` (`arXiv:2110.09296`):

- ``: `linearDependent_zaunerOrbitFinset`,
  `zauner_eigenvector_generates_sparkDeficient_gaborFrame_one_one`,
  `exists_sparkDeficient_gaborFrame_of_isStarWindow`.
- Section 2 (`\Phi_{g_*}` in `\eqref{regl1}` and `\eqref{regl1d}`):
  `exists_starWindow_sparkDeficient_gaborFrame_and_minimizers`,
  `exists_starWindow_sparkDeficient_gaborFrame_and_real_minimizers`.
- Table I (``): `tableI_row1_valid`, `tableI_row2_invalid_freq_dvd`,
  `tableI_row3_valid`, `tableI_row4_valid`, `tableI_row5_not_squarefree`.

## Formalization Notes

- `bare_conf_ICCHA.tex:537-539` (``): (1) The theorem
  assumes `L` is square-free, which is superfluous for unit-lattice `(1, 1)` spark-deficient Gabor
  frames (`zauner_eigenvector_generates_sparkDeficient_gaborFrame_one_one` omits `Squarefree L`,
  and `exists_starWindow_sdgf_not_squarefree_nine` witnesses a star-window spark-deficient Gabor
  frame at `L = 9`); (2) the statement omits the Gabor lattice parameters `(a, b)`, whereas for
  `(a, b) ≠ (1, 1)` an eigenvector of `U_Z` need not span even when `Squarefree L`, `a ∣ L`,
  `b ∣ L`, and `a * b < L` (`(15, 5, 1)` in
  `exists_isStarWindow_not_isDiscreteGaborFrame_fifteen_five_one`, Table I's `(57, 1, 19)` in
  `exists_isStarWindow_not_isDiscreteGaborFrame_fiftyseven_one_nineteen`, and `(3, 1, 3)` in
  `not_isDiscreteGaborFrame_threeStarWindow_one_three`) and may generate a full-spark frame
  (`isFullSparkFrame_threeFullSparkStarWindow_one_three`).
- `bare_conf_ICCHA.tex:773` (Table I, ``, row 2):
  lists `(L, a, b) = (51051, 21, 23)`, where `23` does not divide `51051`
  (`tableI_row2_invalid_freq_dvd`), failing the frame divisibility condition `b ∣ L`; row 5 also
  uses `L = 45`, which is not square-free (`tableI_row5_not_squarefree`).
-/

public section

open scoped InnerProductSpace ComplexConjugate Matrix

namespace Papers.arxiv_2110_09296

/-! ### Orbit-basis-trace contradiction for `Odd L` and `3 ∣ L` -/

section OrbitContradiction

/-- Explicit `k` disjoint `3`-cycles of the Zauner matrix action on `Fin L × Fin L` when
`L = 3 * k` and `0 < k`, sending `(i, 0) ↦ (0, i + 1)`, `(i, 1) ↦ (L - (i + 1), L - (i + 1))`,
and `(i, 2) ↦ (i + 1, 0)`. -/
def zaunerOrbitMap {L k : ℕ} (hLk : L = 3 * k) (hk : 0 < k) (i : Fin k) (c : Fin 3) :
    Fin L × Fin L :=
  if c = 0 then
    (⟨0, by omega⟩, ⟨i.1 + 1, by have hi := i.2; omega⟩)
  else if c = 1 then
    (⟨L - (i.1 + 1), by have hi := i.2; omega⟩, ⟨L - (i.1 + 1), by have hi := i.2; omega⟩)
  else
    (⟨i.1 + 1, by have hi := i.2; omega⟩, ⟨0, by omega⟩)

theorem zaunerOrbitMap_def {L k : ℕ} (hLk : L = 3 * k) (hk : 0 < k) (i : Fin k) (c : Fin 3) :
    zaunerOrbitMap hLk hk i c =
      if c = 0 then
        (⟨0, by omega⟩, ⟨i.1 + 1, by have hi := i.2; omega⟩)
      else if c = 1 then
        (⟨L - (i.1 + 1), by have hi := i.2; omega⟩, ⟨L - (i.1 + 1), by have hi := i.2; omega⟩)
      else
        (⟨i.1 + 1, by have hi := i.2; omega⟩, ⟨0, by omega⟩) := by
  rfl

@[simp, grind =]
theorem zaunerOrbitMap_zero {L k : ℕ} (hLk : L = 3 * k) (hk : 0 < k) (i : Fin k) :
    zaunerOrbitMap hLk hk i 0 = (⟨0, by omega⟩, ⟨i.1 + 1, by have hi := i.2; omega⟩) := by
  rfl

@[simp, grind =]
theorem zaunerOrbitMap_one {L k : ℕ} (hLk : L = 3 * k) (hk : 0 < k) (i : Fin k) :
    zaunerOrbitMap hLk hk i 1 =
      (⟨L - (i.1 + 1), by have hi := i.2; omega⟩,
        ⟨L - (i.1 + 1), by have hi := i.2; omega⟩) := by
  rfl

@[simp, grind =]
theorem zaunerOrbitMap_two {L k : ℕ} (hLk : L = 3 * k) (hk : 0 < k) (i : Fin k) :
    zaunerOrbitMap hLk hk i 2 = (⟨i.1 + 1, by have hi := i.2; omega⟩, ⟨0, by omega⟩) := by
  rfl

/-- `zaunerOrbitMap` is injective on `Fin k × Fin 3`. -/
theorem zaunerOrbitMap_injective {L k : ℕ} (hLk : L = 3 * k) (hk : 0 < k) :
    Function.Injective fun p : Fin k × Fin 3 ↦ zaunerOrbitMap hLk hk p.1 p.2 := by
  rintro ⟨i₁, c₁⟩ ⟨i₂, c₂⟩ h
  have hi₁ := i₁.2
  have hi₂ := i₂.2
  have hfst : (zaunerOrbitMap hLk hk i₁ c₁).1.1 = (zaunerOrbitMap hLk hk i₂ c₂).1.1 :=
    congrArg (fun q : Fin L × Fin L ↦ q.1.1) h
  have hsnd : (zaunerOrbitMap hLk hk i₁ c₁).2.1 = (zaunerOrbitMap hLk hk i₂ c₂).2.1 :=
    congrArg (fun q : Fin L × Fin L ↦ q.2.1) h
  have hc₁ : c₁ = 0 ∨ c₁ = 1 ∨ c₁ = 2 := by fin_cases c₁ <;> simp
  have hc₂ : c₂ = 0 ∨ c₂ = 1 ∨ c₂ = 2 := by fin_cases c₂ <;> simp
  rcases hc₁ with rfl | rfl | rfl <;> rcases hc₂ with rfl | rfl | rfl <;>
    simp only [zaunerOrbitMap_zero, zaunerOrbitMap_one, zaunerOrbitMap_two, Fin.val_mk]
      at hfst hsnd
  · exact Prod.ext (Fin.ext (by dsimp at hfst hsnd ⊢; omega)) rfl
  · omega
  · omega
  · omega
  · exact Prod.ext (Fin.ext (by dsimp at hfst hsnd ⊢; omega)) rfl
  · omega
  · omega
  · omega
  · exact Prod.ext (Fin.ext (by dsimp at hfst hsnd ⊢; omega)) rfl

/-- `zaunerFinPair` cyclically shifts the `Fin 3` orbit coordinate of `zaunerOrbitMap` by `1`. -/
theorem zaunerFinPair_zaunerOrbitMap {L k : ℕ} (hLk : L = 3 * k) (hk : 0 < k)
    (i : Fin k) (c : Fin 3) :
    zaunerFinPair (zaunerOrbitMap hLk hk i c) = zaunerOrbitMap hLk hk i (c + 1) := by
  have hi := i.2
  have hc : c = 0 ∨ c = 1 ∨ c = 2 := by fin_cases c <;> simp
  rcases hc with rfl | rfl | rfl
  · refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · rw [fst_zaunerFinPair, zaunerOrbitMap_zero, show (0 : Fin 3) + 1 = 1 by decide,
        zaunerOrbitMap_one]
      exact Nat.mod_eq_of_lt (show L - (i.1 + 1) < L by omega)
    · rw [snd_zaunerFinPair, zaunerOrbitMap_zero, show (0 : Fin 3) + 1 = 1 by decide,
        zaunerOrbitMap_one]
      change (L + 0 - (i.1 + 1)) % L = L - (i.1 + 1)
      rw [show L + 0 - (i.1 + 1) = L - (i.1 + 1) by omega]
      exact Nat.mod_eq_of_lt (show L - (i.1 + 1) < L by omega)
  · refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · rw [fst_zaunerFinPair, zaunerOrbitMap_one, show (1 : Fin 3) + 1 = 2 by decide,
        zaunerOrbitMap_two]
      change (L - (L - (i.1 + 1))) % L = i.1 + 1
      rw [show L - (L - (i.1 + 1)) = i.1 + 1 by omega]
      exact Nat.mod_eq_of_lt (show i.1 + 1 < L by omega)
    · rw [snd_zaunerFinPair, zaunerOrbitMap_one, show (1 : Fin 3) + 1 = 2 by decide,
        zaunerOrbitMap_two]
      change (L + (L - (i.1 + 1)) - (L - (i.1 + 1))) % L = 0
      rw [show L + (L - (i.1 + 1)) - (L - (i.1 + 1)) = L by omega, Nat.mod_self]
  · refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · rw [fst_zaunerFinPair, zaunerOrbitMap_two, show (2 : Fin 3) + 1 = 0 by decide,
        zaunerOrbitMap_zero]
      change (L - 0) % L = 0
      rw [Nat.sub_zero, Nat.mod_self]
    · rw [snd_zaunerFinPair, zaunerOrbitMap_two, show (2 : Fin 3) + 1 = 0 by decide,
        zaunerOrbitMap_zero]
      change (L + (i.1 + 1) - 0) % L = i.1 + 1
      rw [Nat.sub_zero, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (show i.1 + 1 < L by omega)

/-- The `L`-element column subfamily of `(1, 1)`-lattice Gabor indices formed by the image of
`zaunerOrbitMap`. -/
def zaunerOrbitFinset {L k : ℕ} (hLk : L = 3 * k) (hk : 0 < k) :
    Finset (Fin (L / 1) × Fin (L / 1)) :=
  Finset.univ.image fun p : Fin k × Fin 3 ↦
    (Fin.cast (Nat.div_one L).symm (zaunerOrbitMap hLk hk p.1 p.2).1,
      Fin.cast (Nat.div_one L).symm (zaunerOrbitMap hLk hk p.1 p.2).2)

theorem zaunerOrbitFinset_def {L k : ℕ} (hLk : L = 3 * k) (hk : 0 < k) :
    zaunerOrbitFinset hLk hk = Finset.univ.image fun p : Fin k × Fin 3 ↦
      (Fin.cast (Nat.div_one L).symm (zaunerOrbitMap hLk hk p.1 p.2).1,
        Fin.cast (Nat.div_one L).symm (zaunerOrbitMap hLk hk p.1 p.2).2) := by
  rfl

theorem mem_zaunerOrbitFinset_iff {L k : ℕ} (hLk : L = 3 * k) (hk : 0 < k)
    (q : Fin (L / 1) × Fin (L / 1)) :
    q ∈ zaunerOrbitFinset hLk hk ↔
      ∃ i : Fin k, ∃ c : Fin 3,
        q = (Fin.cast (Nat.div_one L).symm (zaunerOrbitMap hLk hk i c).1,
          Fin.cast (Nat.div_one L).symm (zaunerOrbitMap hLk hk i c).2) := by
  simp [zaunerOrbitFinset_def, eq_comm]

/-- `zaunerOrbitFinset hLk hk` has cardinality `L`. -/
theorem card_zaunerOrbitFinset {L k : ℕ} (hLk : L = 3 * k) (hk : 0 < k) :
    (zaunerOrbitFinset hLk hk).card = L := by
  have hinj : Function.Injective (fun p : Fin k × Fin 3 ↦
      (Fin.cast (Nat.div_one L).symm (zaunerOrbitMap hLk hk p.1 p.2).1,
        Fin.cast (Nat.div_one L).symm (zaunerOrbitMap hLk hk p.1 p.2).2)) := by
    intro p₁ p₂ hp
    apply zaunerOrbitMap_injective hLk hk
    exact Prod.ext
      (Fin.ext (congrArg (fun q : Fin (L / 1) × Fin (L / 1) ↦ q.1.1) hp))
      (Fin.ext (congrArg (fun q : Fin (L / 1) × Fin (L / 1) ↦ q.2.1) hp))
  rw [zaunerOrbitFinset_def, Finset.card_image_of_injective _ hinj, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hLk, mul_comm]

/-- When `Odd L`, `L = 3 * k` (`0 < k`), `((L : ℤ) - 1) * βInv ≡ 1 [ZMOD (L : ℤ)]`, and `g` is a
star window for `(βInv, θ)`, the `L`-element Gabor column subfamily `zaunerOrbitFinset hLk hk` of
`discreteGaborMatrix g 1 1` is linearly dependent. -/
theorem linearDependent_zaunerOrbitFinset {L k : ℕ} (hL : Odd L) (hLk : L = 3 * k) (hk : 0 < k)
    {βInv : ℤ} (hβ : ((L : ℤ) - 1) * βInv ≡ 1 [ZMOD (L : ℤ)]) {θ : ℝ}
    {g : EuclideanSpace ℂ (Fin L)} (hg : IsStarWindow βInv θ g) :
    Matrix.IsLinearlyDependentSubfamily (discreteGaborMatrix g 1 1) (zaunerOrbitFinset hLk hk) := by
  rw [Matrix.isLinearlyDependentSubfamily_iff]
  intro hnot
  obtain ⟨_, μ, heig⟩ := isStarWindow_iff.mp hg
  let idx : Fin k × Fin 3 → Fin (L / 1) × Fin (L / 1) := fun p ↦
    (Fin.cast (Nat.div_one L).symm (zaunerOrbitMap hLk hk p.1 p.2).1,
      Fin.cast (Nat.div_one L).symm (zaunerOrbitMap hLk hk p.1 p.2).2)
  have hidx_inj : Function.Injective idx := fun p₁ p₂ hp ↦
    zaunerOrbitMap_injective hLk hk
      (Prod.ext
        (Fin.ext (congrArg (fun q : Fin (L / 1) × Fin (L / 1) ↦ q.1.1) hp))
        (Fin.ext (congrArg (fun q : Fin (L / 1) × Fin (L / 1) ↦ q.2.1) hp)))
  let toS : Fin k × Fin 3 → zaunerOrbitFinset hLk hk := fun p ↦
    ⟨idx p, (mem_zaunerOrbitFinset_iff hLk hk (idx p)).mpr ⟨p.1, p.2, rfl⟩⟩
  have htoS_inj : Function.Injective toS := fun _ _ h ↦ hidx_inj (congrArg Subtype.val h)
  let v : Fin k × Fin 3 → EuclideanSpace ℂ (Fin L) := fun p ↦
    discreteGaborAtom g 1 1 (idx p).1 (idx p).2
  have hv_eq : v = (fun j : zaunerOrbitFinset hLk hk ↦
      Matrix.frameCol (discreteGaborMatrix g 1 1) j.1) ∘ toS := by
    ext p l
    simp [v, toS, frameCol_discreteGaborMatrix]
  have hv_li : LinearIndependent ℂ v := by
    rw [hv_eq]
    exact hnot.comp toS htoS_inj
  have hne : Nonempty (Fin k × Fin 3) := ⟨(⟨0, hk⟩, 0)⟩
  have hcard : Fintype.card (Fin k × Fin 3) = Module.finrank ℂ (EuclideanSpace ℂ (Fin L)) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, finrank_euclideanSpace_fin, hLk,
      mul_comm]
  let B := basisOfLinearIndependentOfCardEqFinrank hv_li hcard
  let T : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin L) :=
    Matrix.toEuclideanLin (zaunerUnitary L βInv θ)
  have hTB (i : Fin k) (c : Fin 3) :
      T (B (i, c)) =
        (zaunerPhase L ((zaunerOrbitMap hLk hk i c).1.1 : ℤ)
          ((zaunerOrbitMap hLk hk i c).2.1 : ℤ) * μ) • B (i, c + 1) := by
    have hB1 : B (i, c) = discreteGaborAtom g 1 1
        (Fin.cast (Nat.div_one L).symm (zaunerOrbitMap hLk hk i c).1)
        (Fin.cast (Nat.div_one L).symm (zaunerOrbitMap hLk hk i c).2) := by
      simp [B, v, idx]
    have hB2 : B (i, c + 1) = discreteGaborAtom g 1 1
        (Fin.cast (Nat.div_one L).symm (zaunerOrbitMap hLk hk i (c + 1)).1)
        (Fin.cast (Nat.div_one L).symm (zaunerOrbitMap hLk hk i (c + 1)).2) := by
      simp [B, v, idx]
    rw [hB1, hB2]
    have hcov := toEuclideanLin_zaunerUnitary_discreteGaborAtom_of_eigenvector hL hβ heig
      (zaunerOrbitMap hLk hk i c).1 (zaunerOrbitMap hLk hk i c).2
    simpa only [zaunerFinPair_zaunerOrbitMap hLk hk i c] using hcov
  have hdiag (p : Fin k × Fin 3) : LinearMap.toMatrix B B T p p = 0 := by
    rcases p with ⟨i, c⟩
    rw [LinearMap.toMatrix_apply, hTB i c, map_smul, Finsupp.smul_apply, smul_eq_mul,
      B.repr_self_apply]
    have hne_c : c ≠ c + 1 := by fin_cases c <;> decide
    have hne_pair : (i, c + 1) ≠ (i, c) := fun h ↦ hne_c (congrArg Prod.snd h).symm
    simp [hne_pair]
  have htr_zero : LinearMap.trace ℂ (EuclideanSpace ℂ (Fin L)) T = 0 := by
    rw [LinearMap.trace_eq_matrix_trace ℂ B T, Matrix.trace]
    exact Finset.sum_eq_zero fun p _ ↦ hdiag p
  have htr_mat : LinearMap.trace ℂ (EuclideanSpace ℂ (Fin L)) T =
      (zaunerUnitary L βInv θ).trace := by
    change LinearMap.trace ℂ (EuclideanSpace ℂ (Fin L))
      (Matrix.toEuclideanLin (zaunerUnitary L βInv θ)) = (zaunerUnitary L βInv θ).trace
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]
  exact trace_zaunerUnitary_ne_zero_of_odd_three_dvd hL ⟨k, hLk⟩ hβ θ (htr_mat.symm.trans htr_zero)

end OrbitContradiction

/-! ### Main theorem (``) and star-DGT optimization -/

section MainTheorem

/-- Any star window `g` for `(L, βInv, θ)` with `Odd L`, `3 ∣ L`, and
`((L : ℤ) - 1) * βInv ≡ 1 [ZMOD (L : ℤ)]` generates a spark-deficient discrete Gabor frame on the
unit lattice `(a, b) = (1, 1)` with `sparkNat ≤ L` (and hence not `Matrix.IsFullSpark`), without
requiring `Squarefree L`. -/
theorem zauner_eigenvector_generates_sparkDeficient_gaborFrame_one_one {L : ℕ} (hL : Odd L)
    (h3 : 3 ∣ L) {βInv : ℤ} (hβ : ((L : ℤ) - 1) * βInv ≡ 1 [ZMOD (L : ℤ)]) (θ : ℝ)
    {g : EuclideanSpace ℂ (Fin L)} (hg : IsStarWindow βInv θ g) :
    IsDiscreteGaborFrame g 1 1 ∧
      IsSparkDeficientFrame (discreteGaborMatrix g 1 1) ∧
      (discreteGaborMatrix g 1 1).sparkNat ≤ L ∧
      ¬ Matrix.IsFullSpark (discreteGaborMatrix g 1 1) := by
  have hg0 : g ≠ 0 := (isStarWindow_iff.mp hg).1
  have hframe : IsDiscreteGaborFrame g 1 1 := isDiscreteGaborFrame_one_one_of_ne_zero hL.pos hg0
  obtain ⟨k, hLk⟩ := h3
  have hk_odd : Odd k := (Nat.odd_mul.mp (hLk ▸ hL)).2
  have hk_pos : 0 < k := hk_odd.pos
  have hdep := linearDependent_zaunerOrbitFinset hL hLk hk_pos hβ hg
  have hcard : (zaunerOrbitFinset hLk hk_pos).card = L := card_zaunerOrbitFinset hLk hk_pos
  have hsd : IsSparkDeficientFrame (discreteGaborMatrix g 1 1) :=
    isSparkDeficientFrame_iff_exists_dependent.mpr ⟨zaunerOrbitFinset hLk hk_pos, hcard, hdep⟩
  have hspark : (discreteGaborMatrix g 1 1).sparkNat ≤ L :=
    (Matrix.sparkNat_le_card hdep).trans_eq hcard
  have hlt : L < Fintype.card (Fin (L / 1) × Fin (L / 1)) := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.div_one]
    nlinarith [show 3 ≤ L by omega]
  have hnot_full : ¬ Matrix.IsFullSpark (discreteGaborMatrix g 1 1) := by
    rw [← isFullSparkFrame_iff_isFullSpark hlt, ← isSparkDeficientFrame_iff]
    exact hsd
  exact ⟨hframe, hsd, hspark, hnot_full⟩

/-- Existential lattice specialization for star windows: when `Odd L`, `3 ∣ L`,
`((L : ℤ) - 1) * βInv ≡ 1 [ZMOD (L : ℤ)]`, and `g` is a star window for `(βInv, θ)`, there
exists a lattice `(a, b)` such that `(g, a, b)` is a spark-deficient discrete Gabor frame
(specifically `(a, b) = (1, 1)`). -/
theorem exists_sparkDeficient_gaborFrame_of_isStarWindow {L : ℕ} (hL : Odd L) (h3 : 3 ∣ L)
    {βInv : ℤ} (hβ : ((L : ℤ) - 1) * βInv ≡ 1 [ZMOD (L : ℤ)]) (θ : ℝ)
    {g : EuclideanSpace ℂ (Fin L)} (hg : IsStarWindow βInv θ g) :
    ∃ a b : ℕ, IsDiscreteGaborFrame g a b ∧ IsSparkDeficientFrame (discreteGaborMatrix g a b) := by
  obtain ⟨hframe, hsd, _, _⟩ :=
    zauner_eigenvector_generates_sparkDeficient_gaborFrame_one_one hL h3 hβ θ hg
  exact ⟨1, 1, hframe, hsd⟩

/-- Combined existence theorem for star-DGT optimization: whenever `Odd L`, `3 ∣ L`, and
`((L : ℤ) - 1) * βInv ≡ 1 [ZMOD (L : ℤ)]`, for any phase `θ : ℝ` there exists a star window `g`
generating a spark-deficient `(1, 1)`-lattice discrete Gabor frame whose star-DGT operator
`starDGTVec g 1 1` attains minimizers for both analysis Compressed Sensing and analysis denoising.
-/
theorem exists_starWindow_sparkDeficient_gaborFrame_and_minimizers {L : ℕ} (hL : Odd L)
    (h3 : 3 ∣ L) {βInv : ℤ} (hβ : ((L : ℤ) - 1) * βInv ≡ 1 [ZMOD (L : ℤ)]) (θ : ℝ) :
    ∃ g : EuclideanSpace ℂ (Fin L),
      IsStarWindow βInv θ g ∧
      IsDiscreteGaborFrame g 1 1 ∧
      IsSparkDeficientFrame (discreteGaborMatrix g 1 1) ∧
      (∀ {K : ℕ} (A : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin K))
        (y : EuclideanSpace ℂ (Fin K)) (η : ℝ),
        (csFeasibleSet A y η).Nonempty →
          ∃ x₀, IsAnalysisCSMinimizer (starDGTVec g 1 1) A y η x₀) ∧
      (∀ (y : EuclideanSpace ℂ (Fin L)) (η : ℝ), 0 ≤ η →
        ∃ x₀, IsAnalysisDenoisingMinimizer (starDGTVec g 1 1) y η x₀) := by
  obtain ⟨g, hg_star⟩ := exists_isStarWindow hL.pos βInv θ
  obtain ⟨hg_frame, hg_sd, _, _⟩ :=
    zauner_eigenvector_generates_sparkDeficient_gaborFrame_one_one hL h3 hβ θ hg_star
  refine ⟨g, hg_star, hg_frame, hg_sd, ?_, ?_⟩
  · intro K A y η hne
    exact exists_isAnalysisCSMinimizer_gabor hg_frame hne
  · intro y η hη
    exact exists_isAnalysisDenoisingMinimizer_gabor g 1 1 y η hη

/-- Combined real-signal existence theorem for star-DGT optimization: whenever `Odd L`, `3 ∣ L`,
and `((L : ℤ) - 1) * βInv ≡ 1 [ZMOD (L : ℤ)]`, for any phase `θ : ℝ` there exists a star window
`g` generating a spark-deficient `(1, 1)`-lattice discrete Gabor frame whose star-DGT operator
`starDGTVec g 1 1` composed with `realToComplexEuclidean` attains minimizers for both real-signal
analysis Compressed Sensing and analysis denoising. -/
theorem exists_starWindow_sparkDeficient_gaborFrame_and_real_minimizers {L : ℕ} (hL : Odd L)
    (h3 : 3 ∣ L) {βInv : ℤ} (hβ : ((L : ℤ) - 1) * βInv ≡ 1 [ZMOD (L : ℤ)]) (θ : ℝ) :
    ∃ g : EuclideanSpace ℂ (Fin L),
      IsStarWindow βInv θ g ∧
      IsDiscreteGaborFrame g 1 1 ∧
      IsSparkDeficientFrame (discreteGaborMatrix g 1 1) ∧
      (∀ {K : ℕ} (A : EuclideanSpace ℝ (Fin L) →ₗ[ℝ] EuclideanSpace ℝ (Fin K))
        (y : EuclideanSpace ℝ (Fin K)) (η : ℝ),
        (csFeasibleSet A y η).Nonempty →
          ∃ x₀ ∈ csFeasibleSet A y η,
            IsMinOn (fun x ↦ l1Norm (starDGTVec g 1 1 (realToComplexEuclidean x)))
              (csFeasibleSet A y η) x₀) ∧
      (∀ (y : EuclideanSpace ℝ (Fin L)) (η : ℝ), 0 ≤ η →
        ∃ x₀ ∈ denoisingFeasibleSet y η,
          IsMinOn (fun x ↦ l1Norm (starDGTVec g 1 1 (realToComplexEuclidean x)))
            (denoisingFeasibleSet y η) x₀) := by
  obtain ⟨g, hg_star⟩ := exists_isStarWindow hL.pos βInv θ
  obtain ⟨hg_frame, hg_sd, _, _⟩ :=
    zauner_eigenvector_generates_sparkDeficient_gaborFrame_one_one hL h3 hβ θ hg_star
  refine ⟨g, hg_star, hg_frame, hg_sd, ?_, ?_⟩
  · intro K A y η hne
    exact exists_realSignal_cs_minimizer_gabor hg_frame hne
  · intro y η hη
    exact exists_realSignal_denoising_minimizer_gabor g 1 1 y η hη

end MainTheorem

/-! ### Intended-domain non-vacuity, generalization, and sharpness witnesses -/

section Witnesses

/-- Explicit star window `![0, 1, -1]` in `ℂ^3` for `(βInv, θ) = (-1, 0)`. -/
noncomputable def threeStarWindow : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 ![0, 1, -1]

theorem threeStarWindow_def :
    threeStarWindow = WithLp.toLp 2 ![0, 1, -1] := by
  rfl

@[simp, grind =]
theorem threeStarWindow_apply (l : Fin 3) :
    threeStarWindow l = (![0, 1, -1] : Fin 3 → ℂ) l := by
  rfl

private lemma zaunerTau_three_sq :
    (zaunerTau 3) ^ 2 = Complex.exp (2 * Real.pi * Complex.I / 3) := by
  simpa using zaunerTau_sq (by norm_num : 0 < 3)

private lemma zaunerTau_three_zpow_neg_two : (zaunerTau 3) ^ (-2 : ℤ) = zaunerTau 3 := by
  rw [zaunerTau_zpow_modEq_of_odd (by decide : Odd 3) (by decide : (-2 : ℤ) ≡ 1 [ZMOD 3]),
    zpow_one]

private lemma zaunerTau_three_zpow_neg_four :
    (zaunerTau 3) ^ (-4 : ℤ) = Complex.exp (2 * Real.pi * Complex.I / 3) := by
  rw [zaunerTau_zpow_modEq_of_odd (by decide : Odd 3) (by decide : (-4 : ℤ) ≡ 2 [ZMOD 3]),
    show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, zaunerTau_three_sq]

private lemma zaunerTau_three_zpow_neg_eight : (zaunerTau 3) ^ (-8 : ℤ) = zaunerTau 3 := by
  rw [zaunerTau_zpow_modEq_of_odd (by decide : Odd 3) (by decide : (-8 : ℤ) ≡ 1 [ZMOD 3]),
    zpow_one]

private lemma zaunerTau_three_zpow_two :
    (zaunerTau 3) ^ (2 : ℤ) = Complex.exp (2 * Real.pi * Complex.I / 3) := by
  rw [show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, zaunerTau_three_sq]

private lemma zaunerUnitary_three_entry (u v : Fin 3) (k : ℤ)
    (hk : (-1 : ℤ) * (((3 : ℕ) - 1) * (u.1 : ℤ) ^ 2 - 2 * (u.1 : ℤ) * (v.1 : ℤ)) = k) :
    zaunerUnitary 3 (-1) 0 u v = (1 / (Real.sqrt 3 : ℂ)) * (zaunerTau 3) ^ k := by
  rw [zaunerUnitary_apply, hk]
  simp

/-- `threeStarWindow` is a star window for `L = 3, βInv = -1, θ = 0`, with eigenvalue
`(1 - Complex.exp (2 * Real.pi * Complex.I / 3)) / (Real.sqrt 3 : ℂ)`. -/
theorem isStarWindow_threeStarWindow : IsStarWindow (-1) 0 threeStarWindow := by
  rw [isStarWindow_iff]
  refine ⟨fun h0 ↦ ?_, (1 - Complex.exp (2 * Real.pi * Complex.I / 3)) / (Real.sqrt 3 : ℂ), ?_⟩
  · have h1 := congrArg (fun x : EuclideanSpace ℂ (Fin 3) ↦ x 1) h0
    simp at h1
  · ext u
    have hw0 : threeStarWindow 0 = 0 := by rfl
    have hw1 : threeStarWindow 1 = 1 := by rfl
    have hw2 : threeStarWindow 2 = -1 := by rfl
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, hw0, hw1, hw2]
    have hu : u = 0 ∨ u = 1 ∨ u = 2 := by fin_cases u <;> simp
    rcases hu with rfl | rfl | rfl
    · rw [hw0, zaunerUnitary_three_entry 0 1 0 (by norm_num),
        zaunerUnitary_three_entry 0 2 0 (by norm_num), zpow_zero]
      ring
    · rw [hw1, zaunerUnitary_three_entry 1 1 0 (by norm_num),
        zaunerUnitary_three_entry 1 2 2 (by norm_num), zpow_zero, zaunerTau_three_zpow_two]
      ring
    · rw [hw2, zaunerUnitary_three_entry 2 1 (-4) (by norm_num),
        zaunerUnitary_three_entry 2 2 0 (by norm_num), zaunerTau_three_zpow_neg_four, zpow_zero]
      ring

/-- `threeStarWindow` generates a spark-deficient `(1, 1)`-lattice discrete Gabor frame with
`sparkNat ≤ 3`. -/
theorem isSparkDeficient_threeStarWindow_one_one :
    IsDiscreteGaborFrame threeStarWindow 1 1 ∧
      IsSparkDeficientFrame (discreteGaborMatrix threeStarWindow 1 1) ∧
      (discreteGaborMatrix threeStarWindow 1 1).sparkNat ≤ 3 := by
  have h := zauner_eigenvector_generates_sparkDeficient_gaborFrame_one_one
    (by decide : Odd 3) (dvd_refl 3) (by decide : ((3 : ℤ) - 1) * (-1) ≡ 1 [ZMOD (3 : ℤ)]) 0
    isStarWindow_threeStarWindow
  exact ⟨h.1, h.2.1, h.2.2.1⟩

private lemma shiftIdx_fin3_vals :
    shiftIdx (0 : Fin 3) 0 = 0 ∧ shiftIdx (1 : Fin 3) 0 = 1 ∧ shiftIdx (2 : Fin 3) 0 = 2 ∧
    shiftIdx (0 : Fin 3) 1 = 2 ∧ shiftIdx (1 : Fin 3) 1 = 0 ∧ shiftIdx (2 : Fin 3) 1 = 1 ∧
    shiftIdx (0 : Fin 3) 2 = 1 ∧ shiftIdx (1 : Fin 3) 2 = 2 ∧ shiftIdx (2 : Fin 3) 2 = 0 := by
  refine ⟨shiftIdx_zero 0, shiftIdx_zero 1, shiftIdx_zero 2,
    Fin.ext (by simp [val_shiftIdx]), Fin.ext (by simp [val_shiftIdx]),
    Fin.ext (by simp [val_shiftIdx]), Fin.ext (by simp [val_shiftIdx]),
    Fin.ext (by simp [val_shiftIdx]), Fin.ext (by simp [val_shiftIdx])⟩

/-- On the non-unit lattice `(a, b) = (1, 3)` in `ℂ^3`, the star window `threeStarWindow` does
not span `ℂ^3` and hence does not generate a discrete Gabor frame. -/
theorem not_isDiscreteGaborFrame_threeStarWindow_one_three :
    ¬ IsDiscreteGaborFrame threeStarWindow 1 3 := by
  intro hframe
  have hinj := (isDiscreteGaborFrame_iff_injective_gaborAnalysisVecOp.mp hframe).2.2.2
  let x : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
  have hx0 : x ≠ 0 := by
    intro h0
    have h00 := congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v 0) h0
    simp [x] at h00
  have hker : gaborAnalysisVecOp threeStarWindow 1 3 x = 0 := by
    ext p
    rcases p with ⟨n, m⟩
    rw [Pi.zero_apply, gaborAnalysisVecOp_apply, gaborAnalysisOp_apply, Fin.sum_univ_three]
    have hm0 : m.1 = 0 := by omega
    have hx_val (l : Fin 3) : x l = 1 := by fin_cases l <;> rfl
    simp_rw [hm0, Nat.cast_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero, mul_one, hx_val,
      one_mul]
    have hn : n = 0 ∨ n = 1 ∨ n = 2 := by fin_cases n <;> simp
    rcases hn with rfl | rfl | rfl
    · simp [shiftIdx_fin3_vals.1, shiftIdx_fin3_vals.2.1, shiftIdx_fin3_vals.2.2.1]
    · simp [shiftIdx_fin3_vals.2.2.2.1, shiftIdx_fin3_vals.2.2.2.2.1,
        shiftIdx_fin3_vals.2.2.2.2.2.1]
    · simp [shiftIdx_fin3_vals.2.2.2.2.2.2.1, shiftIdx_fin3_vals.2.2.2.2.2.2.2.1,
        shiftIdx_fin3_vals.2.2.2.2.2.2.2.2]
  exact hx0 (hinj (hker.trans (map_zero (gaborAnalysisVecOp threeStarWindow 1 3)).symm))

/-- Explicit star window `![1, exp (2π i / 3), exp (2π i / 3)]` in `ℂ^3` for
`(βInv, θ) = (-1, 0)` that generates a full-spark frame on the lattice `(1, 3)`. -/
noncomputable def threeFullSparkStarWindow : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 ![1, Complex.exp (2 * Real.pi * Complex.I / 3),
    Complex.exp (2 * Real.pi * Complex.I / 3)]

theorem threeFullSparkStarWindow_def :
    threeFullSparkStarWindow = WithLp.toLp 2 ![1, Complex.exp (2 * Real.pi * Complex.I / 3),
      Complex.exp (2 * Real.pi * Complex.I / 3)] := by
  rfl

@[simp, grind =]
theorem threeFullSparkStarWindow_apply (l : Fin 3) :
    threeFullSparkStarWindow l =
      (![1, Complex.exp (2 * Real.pi * Complex.I / 3),
        Complex.exp (2 * Real.pi * Complex.I / 3)] : Fin 3 → ℂ) l := by
  rfl

private lemma exp_two_pi_I_div_three_eq :
    Complex.exp (2 * Real.pi * Complex.I / 3) =
      (-1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
  have harg : (2 * Real.pi * Complex.I / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  rw [harg, ← Complex.cos_add_sin_I]
  change (Complex.cos ((2 * Real.pi / 3 : ℝ) : ℂ)) +
      (Complex.sin ((2 * Real.pi / 3 : ℝ) : ℂ)) * Complex.I = _
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
  simp only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

private lemma one_add_two_exp_two_pi_I_div_three :
    1 + 2 * Complex.exp (2 * Real.pi * Complex.I / 3) = Complex.I * (Real.sqrt 3 : ℂ) := by
  rw [exp_two_pi_I_div_three_eq]
  simp only [Complex.ofReal_div, Complex.ofReal_ofNat]
  ring

private lemma zaunerTau_three_eq :
    zaunerTau 3 = (-1 / 2 : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
  have harg : Complex.I * (Real.pi : ℂ) / 3 = ((Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [zaunerTau_def, Nat.cast_ofNat, harg, ← Complex.cos_add_sin_I]
  change -(Complex.cos ((Real.pi / 3 : ℝ) : ℂ) + Complex.sin ((Real.pi / 3 : ℝ) : ℂ) * Complex.I) =
    _
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
  simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

/-- `threeFullSparkStarWindow` is a star window for `L = 3, βInv = -1, θ = 0` with eigenvalue
`Complex.I`. -/
theorem isStarWindow_threeFullSparkStarWindow :
    IsStarWindow (-1) 0 threeFullSparkStarWindow := by
  rw [isStarWindow_iff]
  refine ⟨fun h0 ↦ ?_, Complex.I, ?_⟩
  · have h00 := congrArg (fun x : EuclideanSpace ℂ (Fin 3) ↦ x 0) h0
    simp at h00
  · have hsqrt3 : (Real.sqrt 3 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
    ext u
    have hw0 : threeFullSparkStarWindow 0 = 1 := rfl
    have hw1 : threeFullSparkStarWindow 1 = Complex.exp (2 * Real.pi * Complex.I / 3) := rfl
    have hw2 : threeFullSparkStarWindow 2 = Complex.exp (2 * Real.pi * Complex.I / 3) := rfl
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, hw0, hw1, hw2]
    have hu : u = 0 ∨ u = 1 ∨ u = 2 := by fin_cases u <;> simp
    rcases hu with rfl | rfl | rfl
    · rw [hw0, zaunerUnitary_three_entry 0 0 0 (by norm_num),
        zaunerUnitary_three_entry 0 1 0 (by norm_num),
        zaunerUnitary_three_entry 0 2 0 (by norm_num), zpow_zero]
      have hlhs : (1 / (Real.sqrt 3 : ℂ)) * 1 * 1 +
          (1 / (Real.sqrt 3 : ℂ)) * 1 * Complex.exp (2 * Real.pi * Complex.I / 3) +
          (1 / (Real.sqrt 3 : ℂ)) * 1 * Complex.exp (2 * Real.pi * Complex.I / 3) =
          (1 + 2 * Complex.exp (2 * Real.pi * Complex.I / 3)) / (Real.sqrt 3 : ℂ) := by ring
      rw [hlhs, one_add_two_exp_two_pi_I_div_three, mul_div_assoc, div_self hsqrt3, mul_one]
    · rw [hw1, zaunerUnitary_three_entry 1 0 (-2) (by norm_num),
        zaunerUnitary_three_entry 1 1 0 (by norm_num),
        zaunerUnitary_three_entry 1 2 2 (by norm_num),
        zaunerTau_three_zpow_neg_two, zpow_zero, zaunerTau_three_zpow_two, zaunerTau_three_eq,
        exp_two_pi_I_div_three_eq]
      simp only [Complex.ofReal_div, Complex.ofReal_ofNat]
      have hlhs : (1 / (Real.sqrt 3 : ℂ)) * (-1 / 2 - (Real.sqrt 3 : ℂ) / 2 * Complex.I) * 1 +
          (1 / (Real.sqrt 3 : ℂ)) * 1 * (-1 / 2 + (Real.sqrt 3 : ℂ) / 2 * Complex.I) +
          (1 / (Real.sqrt 3 : ℂ)) * (-1 / 2 + (Real.sqrt 3 : ℂ) / 2 * Complex.I) *
            (-1 / 2 + (Real.sqrt 3 : ℂ) / 2 * Complex.I) =
          ((-1 / 2 - (Real.sqrt 3 : ℂ) / 2 * Complex.I) +
            (-1 / 2 + (Real.sqrt 3 : ℂ) / 2 * Complex.I) +
            (-1 / 2 + (Real.sqrt 3 : ℂ) / 2 * Complex.I) *
              (-1 / 2 + (Real.sqrt 3 : ℂ) / 2 * Complex.I)) / (Real.sqrt 3 : ℂ) := by ring
      rw [hlhs]
      apply div_eq_of_eq_mul hsqrt3
      apply Complex.ext
      · simp [Complex.ofReal_re, Complex.ofReal_im]
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      · simp [Complex.ofReal_re, Complex.ofReal_im]
        ring
    · rw [hw2, zaunerUnitary_three_entry 2 0 (-8) (by norm_num),
        zaunerUnitary_three_entry 2 1 (-4) (by norm_num),
        zaunerUnitary_three_entry 2 2 0 (by norm_num),
        zaunerTau_three_zpow_neg_eight, zaunerTau_three_zpow_neg_four, zpow_zero,
        zaunerTau_three_eq, exp_two_pi_I_div_three_eq]
      simp only [Complex.ofReal_div, Complex.ofReal_ofNat]
      have hlhs : (1 / (Real.sqrt 3 : ℂ)) * (-1 / 2 - (Real.sqrt 3 : ℂ) / 2 * Complex.I) * 1 +
          (1 / (Real.sqrt 3 : ℂ)) * (-1 / 2 + (Real.sqrt 3 : ℂ) / 2 * Complex.I) *
            (-1 / 2 + (Real.sqrt 3 : ℂ) / 2 * Complex.I) +
          (1 / (Real.sqrt 3 : ℂ)) * 1 * (-1 / 2 + (Real.sqrt 3 : ℂ) / 2 * Complex.I) =
          ((-1 / 2 - (Real.sqrt 3 : ℂ) / 2 * Complex.I) +
            (-1 / 2 + (Real.sqrt 3 : ℂ) / 2 * Complex.I) *
              (-1 / 2 + (Real.sqrt 3 : ℂ) / 2 * Complex.I) +
            (-1 / 2 + (Real.sqrt 3 : ℂ) / 2 * Complex.I)) / (Real.sqrt 3 : ℂ) := by ring
      rw [hlhs]
      apply div_eq_of_eq_mul hsqrt3
      apply Complex.ext
      · simp [Complex.ofReal_re, Complex.ofReal_im]
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      · simp [Complex.ofReal_re, Complex.ofReal_im]
        ring

/-- Any `(1, 3)`-lattice discrete Gabor frame in `ℂ^3` has only `3` atoms (`(3 / 1) * (3 / 3)`),
so its `3 × 3` dictionary matrix is necessarily full spark (and not spark deficient). -/
theorem isFullSparkFrame_of_isDiscreteGaborFrame_one_three {g : EuclideanSpace ℂ (Fin 3)}
    (hg : IsDiscreteGaborFrame g 1 3) :
    IsFullSparkFrame (discreteGaborMatrix g 1 3) ∧
      ¬ IsSparkDeficientFrame (discreteGaborMatrix g 1 3) := by
  have htop : Submodule.span ℂ (Set.range (Matrix.frameCol (discreteGaborMatrix g 1 3))) = ⊤ :=
    (isDiscreteGaborFrame_iff_span_frameCol.mp hg).2.2.2
  have hcard : Fintype.card (Fin (3 / 1) × Fin (3 / 3)) =
      Module.finrank ℂ (EuclideanSpace ℂ (Fin 3)) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, finrank_euclideanSpace_fin]
  have hli_all : LinearIndependent ℂ (Matrix.frameCol (discreteGaborMatrix g 1 3)) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank htop.ge hcard
  have hfull : IsFullSparkFrame (discreteGaborMatrix g 1 3) := by
    rw [isFullSparkFrame_iff]
    intro S _
    exact hli_all.comp (fun j : S ↦ j.1) Subtype.val_injective
  exact ⟨hfull, (isSparkDeficientFrame_iff).not.mpr (not_not.mpr hfull)⟩

/-- `threeFullSparkStarWindow` generates a full-spark discrete Gabor frame on the `(1, 3)` lattice
of `ℂ^3`. -/
theorem isFullSparkFrame_threeFullSparkStarWindow_one_three :
    IsDiscreteGaborFrame threeFullSparkStarWindow 1 3 ∧
      IsFullSparkFrame (discreteGaborMatrix threeFullSparkStarWindow 1 3) ∧
      ¬ IsSparkDeficientFrame (discreteGaborMatrix threeFullSparkStarWindow 1 3) := by
  have hframe : IsDiscreteGaborFrame threeFullSparkStarWindow 1 3 := by
    rw [isDiscreteGaborFrame_iff_injective_gaborAnalysisVecOp]
    refine ⟨by norm_num, one_dvd 3, dvd_refl 3, (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_⟩
    have hrow (n : Fin 3) : gaborAnalysisVecOp threeFullSparkStarWindow 1 3 x
        (⟨n.1, by omega⟩, ⟨0, by norm_num⟩) = 0 := by
      have h := congrFun hx (⟨n.1, by omega⟩, ⟨0, by norm_num⟩)
      simpa only [Pi.zero_apply] using h
    have hconj : (starRingEnd ℂ) (Complex.exp (2 * Real.pi * Complex.I / 3)) =
        (-1 / 2 : ℂ) - ((Real.sqrt 3 : ℂ) / 2) * Complex.I := by
      rw [exp_two_pi_I_div_three_eq, map_add, map_div₀, map_neg, map_one, map_ofNat, map_mul,
        Complex.conj_ofReal, Complex.conj_I]
      simp only [Complex.ofReal_div, Complex.ofReal_ofNat]
      ring
    have heq (n : Fin 3) :
        (∑ l : Fin 3, x l * star (threeFullSparkStarWindow (shiftIdx l n.1))) = 0 := by
      have hn := hrow n
      rw [gaborAnalysisVecOp_apply, gaborAnalysisOp_apply, Fin.sum_univ_three] at hn
      simpa only [Nat.cast_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero, mul_one,
        Nat.mul_one, Fin.sum_univ_three] using hn
    have h0 := heq 0
    have h1 := heq 1
    have h2 := heq 2
    rw [Fin.sum_univ_three] at h0 h1 h2
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, shiftIdx_fin3_vals.1,
      shiftIdx_fin3_vals.2.1, shiftIdx_fin3_vals.2.2.1, shiftIdx_fin3_vals.2.2.2.1,
      shiftIdx_fin3_vals.2.2.2.2.1, shiftIdx_fin3_vals.2.2.2.2.2.1,
      shiftIdx_fin3_vals.2.2.2.2.2.2.1, shiftIdx_fin3_vals.2.2.2.2.2.2.2.1,
      shiftIdx_fin3_vals.2.2.2.2.2.2.2.2, threeFullSparkStarWindow_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Complex.star_def, map_one, hconj] at h0 h1 h2
    have h0' : x 0 + ((-1 / 2 : ℂ) - ((Real.sqrt 3 : ℂ) / 2) * Complex.I) * (x 1 + x 2) = 0 := by
      linear_combination h0
    have h1' : x 1 + ((-1 / 2 : ℂ) - ((Real.sqrt 3 : ℂ) / 2) * Complex.I) * (x 0 + x 2) = 0 := by
      linear_combination h1
    have h2' : x 2 + ((-1 / 2 : ℂ) - ((Real.sqrt 3 : ℂ) / 2) * Complex.I) * (x 0 + x 1) = 0 := by
      linear_combination h2
    have hsum : (x 0 + x 1 + x 2) * (-Complex.I * (Real.sqrt 3 : ℂ)) = 0 := by
      linear_combination h0' + h1' + h2'
    have hfac1 : -Complex.I * (Real.sqrt 3 : ℂ) ≠ 0 := by
      refine mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) ?_
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
    have hx_sum : x 0 + x 1 + x 2 = 0 := (mul_eq_zero.mp hsum).resolve_right hfac1
    have hfac2 : (3 / 2 : ℂ) + ((Real.sqrt 3 : ℂ) / 2) * Complex.I ≠ 0 := by
      intro h0_fac
      have hre := congrArg Complex.re h0_fac
      simp at hre
    have hx0 : x 0 = 0 := (mul_eq_zero.mp (show x 0 *
        ((3 / 2 : ℂ) + ((Real.sqrt 3 : ℂ) / 2) * Complex.I) = 0 by
      linear_combination
        h0' - ((-1 / 2 : ℂ) - ((Real.sqrt 3 : ℂ) / 2) * Complex.I) * hx_sum)).resolve_right hfac2
    have hx1 : x 1 = 0 := (mul_eq_zero.mp (show x 1 *
        ((3 / 2 : ℂ) + ((Real.sqrt 3 : ℂ) / 2) * Complex.I) = 0 by
      linear_combination
        h1' - ((-1 / 2 : ℂ) - ((Real.sqrt 3 : ℂ) / 2) * Complex.I) * hx_sum)).resolve_right hfac2
    have hx2 : x 2 = 0 := by linear_combination hx_sum - hx0 - hx1
    ext l
    fin_cases l <;> simp [hx0, hx1, hx2]
  exact ⟨hframe, isFullSparkFrame_of_isDiscreteGaborFrame_one_three hframe⟩

/-- Intended-domain non-vacuity witness at `L = 15` (`Odd 15`, `3 ∣ 15`, `Squarefree 15`): there
exists a star window `g` for `(βInv, θ) = (-1, 0)` generating a spark-deficient `(1, 1)`-lattice
discrete Gabor frame. -/
theorem exists_intended_starWindow_sdgf_fifteen :
    ∃ g : EuclideanSpace ℂ (Fin 15),
      IsStarWindow (-1) 0 g ∧
      IsDiscreteGaborFrame g 1 1 ∧
      IsSparkDeficientFrame (discreteGaborMatrix g 1 1) := by
  obtain ⟨g, hstar, hframe, hsd, _⟩ :=
    exists_starWindow_sparkDeficient_gaborFrame_and_minimizers (L := 15) (βInv := -1)
      (by decide) (by decide) (by decide) 0
  exact ⟨g, hstar, hframe, hsd⟩

/-- Explicit non-square-free witness at `L = 9` (`¬ Squarefree 9`, `Odd 9`, `3 ∣ 9`): there exists
a star window `g` for `(βInv, θ) = (-1, 0)` generating a spark-deficient `(1, 1)`-lattice discrete
Gabor frame, showing `Squarefree L` is not needed on the `(1, 1)` lattice. -/
theorem exists_starWindow_sdgf_not_squarefree_nine :
    ¬ Squarefree 9 ∧
      ∃ g : EuclideanSpace ℂ (Fin 9),
        IsStarWindow (-1) 0 g ∧
        IsDiscreteGaborFrame g 1 1 ∧
        IsSparkDeficientFrame (discreteGaborMatrix g 1 1) := by
  have hnsq : ¬ Squarefree (9 : ℕ) := by
    intro hsq
    have hunit : IsUnit (3 : ℕ) := hsq 3 (by norm_num)
    norm_num at hunit
  obtain ⟨g, hstar, hframe, hsd, _⟩ :=
    exists_starWindow_sparkDeficient_gaborFrame_and_minimizers (L := 9) (βInv := -1)
      (by decide) (by decide) (by decide) 0
  exact ⟨hnsq, g, hstar, hframe, hsd⟩

/-- Counterexample with `Odd 15`, `3 ∣ 15`, `Squarefree 15`, `5 ∣ 15`, `1 ∣ 15`, and `5 * 1 < 15`:
there exists a star window `g` for `(βInv, θ) = (-1, 0)` in `ℂ^15` that does not generate a
`(5, 1)`-lattice discrete Gabor frame. -/
theorem exists_isStarWindow_not_isDiscreteGaborFrame_fifteen_five_one :
    ∃ g : EuclideanSpace ℂ (Fin 15), IsStarWindow (-1) 0 g ∧ ¬ IsDiscreteGaborFrame g 5 1 := by
  obtain ⟨μ, hμ⟩ := exists_finrank_eigenspace_zaunerUnitary_ge
    (by decide : Odd 15) (by decide : ((15 : ℤ) - 1) * (-1) ≡ 1 [ZMOD (15 : ℤ)]) 0
  let T : Module.End ℂ (EuclideanSpace ℂ (Fin 15)) :=
    Matrix.toEuclideanLin (zaunerUnitary 15 (-1) 0)
  let E := Module.End.eigenspace T μ
  let φ : E →ₗ[ℂ] (Fin 3 → ℂ) :=
    { toFun := fun g j ↦ g.1 ⟨5 * j.1, by have := j.2; omega⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hlt : Module.finrank ℂ (Fin 3 → ℂ) < Module.finrank ℂ E := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    change 15 ≤ 3 * Module.finrank ℂ E at hμ
    omega
  have hker : φ.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hlt
  obtain ⟨⟨g, hg_mem⟩, hg_ker, hg_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hg0 : g ≠ 0 := fun h ↦ hg_ne (Subtype.ext h)
  have hg_star : IsStarWindow (-1) 0 g :=
    isStarWindow_iff_exists_hasEigenvector.mpr ⟨μ, hg_mem, hg0⟩
  have hzero (j : Fin 3) : g ⟨5 * j.1, by have := j.2; omega⟩ = 0 := congrFun hg_ker j
  refine ⟨g, hg_star, fun hframe ↦ ?_⟩
  have hinj := (isDiscreteGaborFrame_iff_injective_gaborAnalysisVecOp.mp hframe).2.2.2
  let x : EuclideanSpace ℂ (Fin 15) :=
    WithLp.toLp 2 fun l : Fin 15 ↦ if l = 0 then (1 : ℂ) else 0
  have hx0 : x ≠ 0 := by
    intro h0
    have h := congrArg (fun v : EuclideanSpace ℂ (Fin 15) ↦ v 0) h0
    simp [x] at h
  have hax : gaborAnalysisVecOp g 5 1 x = 0 := by
    ext ⟨n, m⟩
    rw [Pi.zero_apply, gaborAnalysisVecOp_apply, gaborAnalysisOp_apply]
    have hsingle : ∀ l ∈ Finset.univ, l ≠ (0 : Fin 15) →
        x l * star (g (shiftIdx l (n.1 * 5))) *
          Complex.exp (-2 * Real.pi * Complex.I * (m.1 : ℂ) * (1 : ℕ) * (l.1 : ℂ) / 15) = 0 := by
      intro l _ hl
      simp [x, hl]
    have hsum := Finset.sum_eq_single (0 : Fin 15) hsingle (by simp)
    have hidx : shiftIdx (0 : Fin 15) (n.1 * 5) = ⟨5 * ((3 - n.1) % 3), by omega⟩ := by
      rw [Fin.ext_iff, val_shiftIdx]
      dsimp only [Fin.val_mk, Fin.val_zero]
      have hn : n.1 = 0 ∨ n.1 = 1 ∨ n.1 = 2 := by omega
      rcases hn with h0 | h1 | h2
      · rw [h0]
      · rw [h1]
      · rw [h2]
    have hterm : x 0 * star (g (shiftIdx (0 : Fin 15) (n.1 * 5))) *
        Complex.exp (-2 * Real.pi * Complex.I * ((m.1 : ℕ) : ℂ) * ((1 : ℕ) : ℂ) *
          (((0 : Fin 15).1 : ℕ) : ℂ) / ((15 : ℕ) : ℂ)) = 0 := by
      rw [hidx, hzero ⟨(3 - n.1) % 3, by omega⟩, star_zero, mul_zero, zero_mul]
    exact hsum.trans hterm
  exact hx0 (hinj (hax.trans (map_zero (gaborAnalysisVecOp g 5 1)).symm))

/-- Counterexample for parameters `(L, a, b) = (57, 1, 19)` (satisfying `Odd 57`, `3 ∣ 57`,
`Squarefree 57`, `1 ∣ 57`, `19 ∣ 57`, and `1 * 19 < 57`): there exists a star window `g` for
`(βInv, θ) = (-1, 0)` in `ℂ^57` that does not generate a `(1, 19)`-lattice discrete Gabor frame.
-/
theorem exists_isStarWindow_not_isDiscreteGaborFrame_fiftyseven_one_nineteen :
    ∃ g : EuclideanSpace ℂ (Fin 57), IsStarWindow (-1) 0 g ∧ ¬ IsDiscreteGaborFrame g 1 19 := by
  obtain ⟨μ, hμ⟩ := exists_finrank_eigenspace_zaunerUnitary_ge
    (by decide : Odd 57) (by decide : ((57 : ℤ) - 1) * (-1) ≡ 1 [ZMOD (57 : ℤ)]) 0
  let T : Module.End ℂ (EuclideanSpace ℂ (Fin 57)) :=
    Matrix.toEuclideanLin (zaunerUnitary 57 (-1) 0)
  let E := Module.End.eigenspace T μ
  let ψ : E →ₗ[ℂ] (Fin 3 → ℂ) :=
    { toFun := fun g s ↦ ∑ j : Fin 19, g.1 ⟨3 * j.1 + s.1, by have := j.2; have := s.2; omega⟩
      map_add' := fun _ _ ↦ by ext s; simp [Finset.sum_add_distrib]
      map_smul' := fun c _ ↦ by ext s; simp [Finset.mul_sum] }
  have hlt : Module.finrank ℂ (Fin 3 → ℂ) < Module.finrank ℂ E := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    change 57 ≤ 3 * Module.finrank ℂ E at hμ
    omega
  have hker : ψ.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hlt
  obtain ⟨⟨g, hg_mem⟩, hg_ker, hg_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hg0 : g ≠ 0 := fun h ↦ hg_ne (Subtype.ext h)
  have hg_star : IsStarWindow (-1) 0 g :=
    isStarWindow_iff_exists_hasEigenvector.mpr ⟨μ, hg_mem, hg0⟩
  have hsum_zero (s : Fin 3) :
      ∑ j : Fin 19, g ⟨3 * j.1 + s.1, by have := j.2; have := s.2; omega⟩ = 0 :=
    congrFun hg_ker s
  refine ⟨g, hg_star, fun hframe ↦ ?_⟩
  have hinj := (isDiscreteGaborFrame_iff_injective_gaborAnalysisVecOp.mp hframe).2.2.2
  let x : EuclideanSpace ℂ (Fin 57) := WithLp.toLp 2 (fun _ : Fin 57 ↦ (1 : ℂ))
  have hx0 : x ≠ 0 := by
    intro h0
    have h := congrArg (fun v : EuclideanSpace ℂ (Fin 57) ↦ v 0) h0
    simp [x] at h
  have hax : gaborAnalysisVecOp g 1 19 x = 0 := by
    ext ⟨n, m⟩
    rw [Pi.zero_apply, gaborAnalysisVecOp_apply, gaborAnalysisOp_apply]
    have hx1 (l : Fin 57) : x l = 1 := rfl
    simp_rw [hx1, one_mul, Nat.mul_one]
    have hphase_eq (l : Fin 57) :
        Complex.exp (-2 * Real.pi * Complex.I * (m.1 : ℂ) * (19 : ℕ) * (l.1 : ℂ) / 57) =
          Complex.exp (-2 * Real.pi * Complex.I * (m.1 : ℂ) * (n.1 : ℂ) / 3) *
            Complex.exp (-2 * Real.pi * Complex.I * (m.1 : ℂ) *
              ((shiftIdx l n.1).1 : ℂ) / 3) := by
      rw [← Complex.exp_add]
      have hmod : (n.1 : ℤ) + ((shiftIdx l n.1).1 : ℤ) ≡ (l.1 : ℤ) [ZMOD 3] := by
        have hz57 : ((shiftIdx l n.1).1 : ZMod 57) = (l.1 : ZMod 57) - (n.1 : ZMod 57) := by
          simpa using zmod_shiftIdx l n.1
        have h57 : (n.1 : ℤ) + ((shiftIdx l n.1).1 : ℤ) ≡ (l.1 : ℤ) [ZMOD 57] :=
          (ZMod.intCast_eq_intCast_iff _ _ 57).mp (by push_cast; linear_combination hz57)
        exact h57.of_dvd (by decide : (3 : ℤ) ∣ 57)
      obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hmod
      have hl_eq : (l.1 : ℂ) = (n.1 : ℂ) + ((shiftIdx l n.1).1 : ℂ) + 3 * (t : ℂ) := by
        have : (l.1 : ℤ) = (n.1 : ℤ) + ((shiftIdx l n.1).1 : ℤ) + 3 * t := by linarith
        exact_mod_cast this
      rw [show -2 * (Real.pi : ℂ) * Complex.I * (m.1 : ℂ) * (19 : ℕ) * (l.1 : ℂ) / 57 =
          (-2 * (Real.pi : ℂ) * Complex.I * (m.1 : ℂ) * (n.1 : ℂ) / 3 +
            -2 * (Real.pi : ℂ) * Complex.I * (m.1 : ℂ) * ((shiftIdx l n.1).1 : ℂ) / 3) +
            ((-(m.1 : ℤ) * t : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
          rw [hl_eq]; push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hrew : (∑ l : Fin 57, star (g (shiftIdx l n.1)) *
          Complex.exp (-2 * Real.pi * Complex.I * ((m.1 : ℕ) : ℂ) * ((19 : ℕ) : ℂ) *
            (l.1 : ℂ) / ((57 : ℕ) : ℂ))) =
        Complex.exp (-2 * Real.pi * Complex.I * (m.1 : ℂ) * (n.1 : ℂ) / 3) *
          ∑ u : Fin 57, star (g u) *
            Complex.exp (-2 * Real.pi * Complex.I * (m.1 : ℂ) * (u.1 : ℂ) / 3) := by
      have hterm (l : Fin 57) :
          star (g (shiftIdx l n.1)) *
            Complex.exp (-2 * Real.pi * Complex.I * ((m.1 : ℕ) : ℂ) * ((19 : ℕ) : ℂ) *
              (l.1 : ℂ) / ((57 : ℕ) : ℂ)) =
          Complex.exp (-2 * Real.pi * Complex.I * (m.1 : ℂ) * (n.1 : ℂ) / 3) *
            (star (g (shiftIdx l n.1)) *
              Complex.exp (-2 * Real.pi * Complex.I * (m.1 : ℂ) *
                ((shiftIdx l n.1).1 : ℂ) / 3)) := by
        calc star (g (shiftIdx l n.1)) *
              Complex.exp (-2 * Real.pi * Complex.I * ((m.1 : ℕ) : ℂ) * ((19 : ℕ) : ℂ) *
                (l.1 : ℂ) / ((57 : ℕ) : ℂ))
            = star (g (shiftIdx l n.1)) *
                (Complex.exp (-2 * Real.pi * Complex.I * (m.1 : ℂ) * (n.1 : ℂ) / 3) *
                  Complex.exp (-2 * Real.pi * Complex.I * (m.1 : ℂ) *
                    ((shiftIdx l n.1).1 : ℂ) / 3)) := by
                simpa using congrArg (star (g (shiftIdx l n.1)) * ·) (hphase_eq l)
          _ = Complex.exp (-2 * Real.pi * Complex.I * (m.1 : ℂ) * (n.1 : ℂ) / 3) *
                (star (g (shiftIdx l n.1)) *
                  Complex.exp (-2 * Real.pi * Complex.I * (m.1 : ℂ) *
                    ((shiftIdx l n.1).1 : ℂ) / 3)) := by ring
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      exact Fintype.sum_bijective (fun l : Fin 57 ↦ shiftIdx l n.1)
        (shiftIdx_bijective 57 n.1) _ _ fun _ ↦ rfl
    change (∑ l : Fin 57, star (g (shiftIdx l n.1)) *
        Complex.exp (-2 * Real.pi * Complex.I * ((m.1 : ℕ) : ℂ) * ((19 : ℕ) : ℂ) *
          (l.1 : ℂ) / ((57 : ℕ) : ℂ))) = 0
    rw [hrew]
    let e : Fin 19 × Fin 3 ≃ Fin 57 :=
      { toFun := fun p ↦ ⟨3 * p.1.1 + p.2.1, by have := p.1.2; have := p.2.2; omega⟩
        invFun := fun u ↦ (⟨u.1 / 3, by have := u.2; omega⟩, ⟨u.1 % 3, by omega⟩)
        left_inv := fun ⟨j, s⟩ ↦ Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
        right_inv := fun u ↦ Fin.ext (by dsimp; omega) }
    let f : Fin 57 → ℂ := fun u ↦
      star (g u) * Complex.exp (-2 * Real.pi * Complex.I * (m.1 : ℂ) * (u.1 : ℂ) / 3)
    have hsplit : ∑ u : Fin 57, f u =
        ∑ s : Fin 3, Complex.exp (-2 * Real.pi * Complex.I * (m.1 : ℂ) * (s.1 : ℂ) / 3) *
          star (∑ j : Fin 19, g ⟨3 * j.1 + s.1, by have := j.2; have := s.2; omega⟩) := by
      have h1 : ∑ u : Fin 57, f u = ∑ p : Fin 19 × Fin 3, f (e p) :=
        (Fintype.sum_equiv e (f ∘ e) f fun _ ↦ rfl).symm
      rw [h1, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [star_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have he_val : ((e (j, s)).1 : ℂ) = 3 * (j.1 : ℂ) + (s.1 : ℂ) := by
        change ((3 * j.1 + s.1 : ℕ) : ℂ) = 3 * (j.1 : ℂ) + (s.1 : ℂ)
        push_cast; rfl
      have hexp : Complex.exp (-2 * Real.pi * Complex.I * (m.1 : ℂ) *
            ((e (j, s)).1 : ℂ) / 3) =
          Complex.exp (-2 * Real.pi * Complex.I * (m.1 : ℂ) * (s.1 : ℂ) / 3) := by
        rw [show -2 * (Real.pi : ℂ) * Complex.I * (m.1 : ℂ) * ((e (j, s)).1 : ℂ) / 3 =
            -2 * (Real.pi : ℂ) * Complex.I * (m.1 : ℂ) * (s.1 : ℂ) / 3 +
              ((-(m.1 : ℤ) * (j.1 : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
            rw [he_val]; push_cast; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      dsimp only [f]
      rw [hexp, mul_comm]
      rfl
    change Complex.exp (-2 * Real.pi * Complex.I * (m.1 : ℂ) * (n.1 : ℂ) / 3) *
        (∑ u : Fin 57, f u) = 0
    rw [hsplit]
    simp_rw [hsum_zero, star_zero, mul_zero, Finset.sum_const_zero, mul_zero]
  exact hx0 (hinj (hax.trans (map_zero (gaborAnalysisVecOp g 1 19)).symm))

/-- Explicit star window in `ℂ^2` for `(βInv, θ) = (1, 0)` witnessing sharpness of `3 ∣ L`. -/
noncomputable def twoFullSparkStarWindow : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![1, (((Real.sqrt 3 - 1) / 2 : ℝ) : ℂ) * (1 - Complex.I)]

theorem twoFullSparkStarWindow_def :
    twoFullSparkStarWindow =
      WithLp.toLp 2 ![1, (((Real.sqrt 3 - 1) / 2 : ℝ) : ℂ) * (1 - Complex.I)] := by
  rfl

@[simp, grind =]
theorem twoFullSparkStarWindow_apply (l : Fin 2) :
    twoFullSparkStarWindow l =
      (![1, (((Real.sqrt 3 - 1) / 2 : ℝ) : ℂ) * (1 - Complex.I)] : Fin 2 → ℂ) l := by
  rfl

private lemma zaunerTau_two_eq : zaunerTau 2 = -Complex.I := by
  rw [zaunerTau_def, Nat.cast_ofNat,
    show Complex.I * (Real.pi : ℂ) / 2 = (Real.pi : ℂ) / 2 * Complex.I by ring,
    Complex.exp_pi_div_two_mul_I]

private lemma zaunerUnitary_two_entry (u v : Fin 2) (k : ℤ)
    (hk : (1 : ℤ) * (((2 : ℕ) - 1) * (u.1 : ℤ) ^ 2 - 2 * (u.1 : ℤ) * (v.1 : ℤ)) = k) :
    zaunerUnitary 2 1 0 u v = (1 / (Real.sqrt 2 : ℂ)) * (zaunerTau 2) ^ k := by
  rw [zaunerUnitary_apply, hk]
  simp

/-- `twoFullSparkStarWindow` is a star window for `L = 2, βInv = 1, θ = 0`. -/
theorem isStarWindow_twoFullSparkStarWindow : IsStarWindow 1 0 twoFullSparkStarWindow := by
  rw [isStarWindow_iff]
  refine ⟨fun h0 ↦ ?_,
    (1 + (((Real.sqrt 3 - 1) / 2 : ℝ) : ℂ) * (1 - Complex.I)) / (Real.sqrt 2 : ℂ), ?_⟩
  · have h00 := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 0) h0
    simp at h00
  · ext u
    have hw0 : twoFullSparkStarWindow 0 = 1 := rfl
    have hw1 : twoFullSparkStarWindow 1 =
        (((Real.sqrt 3 - 1) / 2 : ℝ) : ℂ) * (1 - Complex.I) := rfl
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, hw0, hw1]
    have hu : u = 0 ∨ u = 1 := by fin_cases u <;> simp
    rcases hu with rfl | rfl
    · rw [hw0, zaunerUnitary_two_entry 0 0 0 (by norm_num),
        zaunerUnitary_two_entry 0 1 0 (by norm_num), zpow_zero]
      ring
    · rw [hw1, zaunerUnitary_two_entry 1 0 1 (by norm_num),
        zaunerUnitary_two_entry 1 1 (-1) (by norm_num), zaunerTau_two_eq, zpow_one, zpow_neg_one,
        inv_neg, Complex.inv_I, neg_neg]
      have hlhs : (1 / (Real.sqrt 2 : ℂ)) * (-Complex.I) * 1 +
          (1 / (Real.sqrt 2 : ℂ)) * Complex.I *
            ((((Real.sqrt 3 - 1) / 2 : ℝ) : ℂ) * (1 - Complex.I)) =
          (-Complex.I + Complex.I *
            ((((Real.sqrt 3 - 1) / 2 : ℝ) : ℂ) * (1 - Complex.I))) / (Real.sqrt 2 : ℂ) := by ring
      have hrhs : (1 + (((Real.sqrt 3 - 1) / 2 : ℝ) : ℂ) * (1 - Complex.I)) /
            (Real.sqrt 2 : ℂ) * ((((Real.sqrt 3 - 1) / 2 : ℝ) : ℂ) * (1 - Complex.I)) =
          ((1 + (((Real.sqrt 3 - 1) / 2 : ℝ) : ℂ) * (1 - Complex.I)) *
            ((((Real.sqrt 3 - 1) / 2 : ℝ) : ℂ) * (1 - Complex.I))) / (Real.sqrt 2 : ℂ) := by ring
      rw [hlhs, hrhs]
      congr 1
      apply Complex.ext
      · simp [Complex.ofReal_re, Complex.ofReal_im]
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      · simp [Complex.ofReal_re, Complex.ofReal_im]
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- Sharpness of `3 ∣ L`: on `ℂ^2`, `twoFullSparkStarWindow` is a star window generating a
`(1, 1)`-lattice discrete Gabor frame that is full spark (hence not spark deficient). -/
theorem isFullSparkFrame_twoFullSparkStarWindow_one_one :
    IsDiscreteGaborFrame twoFullSparkStarWindow 1 1 ∧
      IsFullSparkFrame (discreteGaborMatrix twoFullSparkStarWindow 1 1) ∧
      ¬ IsSparkDeficientFrame (discreteGaborMatrix twoFullSparkStarWindow 1 1) := by
  have hg0 : twoFullSparkStarWindow ≠ 0 := by
    intro h0
    have h00 := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 0) h0
    simp at h00
  have hframe : IsDiscreteGaborFrame twoFullSparkStarWindow 1 1 :=
    isDiscreteGaborFrame_one_one_of_ne_zero (by norm_num) hg0
  have hcard : Fintype.card (Fin 2) < Fintype.card (Fin (2 / 1) × Fin (2 / 1)) := by decide
  have ha_pos : 0 < (Real.sqrt 3 - 1) / 2 := by
    have hlt : (1 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hs00 : shiftIdx (0 : Fin 2) 0 = 0 := shiftIdx_zero 0
  have hs01 : shiftIdx (0 : Fin 2) 1 = 1 := Fin.ext (by simp [val_shiftIdx])
  have hs10 : shiftIdx (1 : Fin 2) 0 = 1 := shiftIdx_zero 1
  have hs11 : shiftIdx (1 : Fin 2) 1 = 0 := Fin.ext (by simp [val_shiftIdx])
  have hdet_ne : ∀ cols : Fin 2 ↪ Fin (2 / 1) × Fin (2 / 1),
      ((discreteGaborMatrix twoFullSparkStarWindow 1 1).submatrix id cols).det ≠ 0 := by
    intro cols
    rw [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, id_eq, discreteGaborMatrix_apply, discreteGaborAtom_apply,
      Nat.cast_one, mul_one, Nat.cast_ofNat]
    have hne : cols 0 ≠ cols 1 := cols.injective.ne (by decide)
    rcases hp : cols 0 with ⟨p1, p2⟩
    rcases hq : cols 1 with ⟨q1, q2⟩
    have hne' : (p1, p2) ≠ (q1, q2) := by rw [← hp, ← hq]; exact hne
    have hexp0 (m : Fin (2 / 1)) :
        Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) * ((0 : Fin 2).1 : ℂ) / 2) = 1 := by
      simp
    have hexp1 (m : Fin (2 / 1)) :
        Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) * ((1 : Fin 2).1 : ℂ) / 2) =
          if m.1 = 0 then 1 else -1 := by
      have hm : m.1 = 0 ∨ m.1 = 1 := by omega
      rcases hm with hm0 | hm1
      · simp [hm0]
      · rw [ite_eq_right (by omega), hm1, Fin.val_one, Nat.cast_one, mul_one, mul_one,
          show 2 * (Real.pi : ℂ) * Complex.I / 2 = Real.pi * Complex.I by ring,
          Complex.exp_pi_mul_I]
    simp_rw [hexp0, hexp1]
    intro hzero
    have him := congrArg Complex.im hzero
    rw [Complex.zero_im] at him
    have hp1 : p1 = 0 ∨ p1 = 1 := by fin_cases p1 <;> simp
    have hp2 : p2 = 0 ∨ p2 = 1 := by fin_cases p2 <;> simp
    have hq1 : q1 = 0 ∨ q1 = 1 := by fin_cases q1 <;> simp
    have hq2 : q2 = 0 ∨ q2 = 1 := by fin_cases q2 <;> simp
    rcases hp1 with rfl | rfl <;> rcases hp2 with rfl | rfl <;>
      rcases hq1 with rfl | rfl <;> rcases hq2 with rfl | rfl
    all_goals
      try exact hne' rfl
    all_goals
      simp only [Fin.val_zero, Fin.val_one, hs00, hs01, hs10, hs11,
        twoFullSparkStarWindow_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte,
        one_ne_zero, one_mul, Complex.sub_im, Complex.mul_im, Complex.mul_re, Complex.neg_re,
        Complex.neg_im, Complex.one_re, Complex.one_im, Complex.sub_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im] at him
      nlinarith
  have hfull : IsFullSparkFrame (discreteGaborMatrix twoFullSparkStarWindow 1 1) :=
    (isFullSparkFrame_iff_isFullSpark hcard).mpr
      (Matrix.isFullSpark_of_forall_det_submatrix_ne_zero hcard hdet_ne)
  exact ⟨hframe, hfull, (isSparkDeficientFrame_iff).not.mpr (not_not.mpr hfull)⟩

end Witnesses

/-! ### Table I (``) parameter and errata verification -/

section TableI

private lemma squarefree_mul_of_prime_left {p m : ℕ} (hp : Nat.Prime p) (hm : Squarefree m)
    (hcop : p.Coprime m) : Squarefree (p * m) :=
  (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, hm⟩

/-- Parameter verification for `(L, a, b) = (33915, 51, 19)`: `Odd 33915`, `3 ∣ 33915`,
`Squarefree 33915`, `51 ∣ 33915`, and `19 ∣ 33915` all hold. -/
theorem tableI_row1_valid :
    Odd 33915 ∧ 3 ∣ 33915 ∧ Squarefree 33915 ∧ 51 ∣ 33915 ∧ 19 ∣ 33915 := by
  have hp3 : Nat.Prime 3 := by decide
  have hp5 : Nat.Prime 5 := by decide
  have hp7 : Nat.Prime 7 := by decide
  have hp17 : Nat.Prime 17 := by decide
  have hp19 : Nat.Prime 19 := by decide
  have hsq17_19 : Squarefree (17 * 19) :=
    squarefree_mul_of_prime_left hp17 hp19.squarefree
      ((Nat.coprime_primes hp17 hp19).mpr (by decide))
  have hsq7 : Squarefree (7 * (17 * 19)) :=
    squarefree_mul_of_prime_left hp7 hsq17_19
      (((Nat.coprime_primes hp7 hp17).mpr (by decide)).mul_right
        ((Nat.coprime_primes hp7 hp19).mpr (by decide)))
  have hsq5 : Squarefree (5 * (7 * (17 * 19))) :=
    squarefree_mul_of_prime_left hp5 hsq7
      (((Nat.coprime_primes hp5 hp7).mpr (by decide)).mul_right
        (((Nat.coprime_primes hp5 hp17).mpr (by decide)).mul_right
          ((Nat.coprime_primes hp5 hp19).mpr (by decide))))
  have hsq3 : Squarefree (3 * (5 * (7 * (17 * 19)))) :=
    squarefree_mul_of_prime_left hp3 hsq5
      (((Nat.coprime_primes hp3 hp5).mpr (by decide)).mul_right
        (((Nat.coprime_primes hp3 hp7).mpr (by decide)).mul_right
          (((Nat.coprime_primes hp3 hp17).mpr (by decide)).mul_right
            ((Nat.coprime_primes hp3 hp19).mpr (by decide)))))
  have hsq : Squarefree 33915 := by
    rw [show (33915 : ℕ) = 3 * (5 * (7 * (17 * 19))) by norm_num]
    exact hsq3
  exact ⟨⟨16957, by norm_num⟩, ⟨11305, by norm_num⟩, hsq, ⟨665, by norm_num⟩, ⟨1785, by norm_num⟩⟩

/-- Parameter discrepancy for `(L, a, b) = (51051, 21, 23)`: `23` does not divide `51051`, so the
frequency step `b = 23` violates the Gabor frame condition `b ∣ L`. -/
theorem tableI_row2_invalid_freq_dvd : ¬ (23 ∣ 51051) := by
  norm_num

/-- Parameter verification for `(L, a, b) = (51051, 33, 17)`: `Odd 51051`, `3 ∣ 51051`,
`Squarefree 51051`, `33 ∣ 51051`, and `17 ∣ 51051` all hold. -/
theorem tableI_row3_valid :
    Odd 51051 ∧ 3 ∣ 51051 ∧ Squarefree 51051 ∧ 33 ∣ 51051 ∧ 17 ∣ 51051 := by
  have hp3 : Nat.Prime 3 := by decide
  have hp7 : Nat.Prime 7 := by decide
  have hp11 : Nat.Prime 11 := by decide
  have hp13 : Nat.Prime 13 := by decide
  have hp17 : Nat.Prime 17 := by decide
  have hsq13_17 : Squarefree (13 * 17) :=
    squarefree_mul_of_prime_left hp13 hp17.squarefree
      ((Nat.coprime_primes hp13 hp17).mpr (by decide))
  have hsq11 : Squarefree (11 * (13 * 17)) :=
    squarefree_mul_of_prime_left hp11 hsq13_17
      (((Nat.coprime_primes hp11 hp13).mpr (by decide)).mul_right
        ((Nat.coprime_primes hp11 hp17).mpr (by decide)))
  have hsq7 : Squarefree (7 * (11 * (13 * 17))) :=
    squarefree_mul_of_prime_left hp7 hsq11
      (((Nat.coprime_primes hp7 hp11).mpr (by decide)).mul_right
        (((Nat.coprime_primes hp7 hp13).mpr (by decide)).mul_right
          ((Nat.coprime_primes hp7 hp17).mpr (by decide))))
  have hsq3 : Squarefree (3 * (7 * (11 * (13 * 17)))) :=
    squarefree_mul_of_prime_left hp3 hsq7
      (((Nat.coprime_primes hp3 hp7).mpr (by decide)).mul_right
        (((Nat.coprime_primes hp3 hp11).mpr (by decide)).mul_right
          (((Nat.coprime_primes hp3 hp13).mpr (by decide)).mul_right
            ((Nat.coprime_primes hp3 hp17).mpr (by decide)))))
  have hsq : Squarefree 51051 := by
    rw [show (51051 : ℕ) = 3 * (7 * (11 * (13 * 17))) by norm_num]
    exact hsq3
  exact ⟨⟨25525, by norm_num⟩, ⟨17017, by norm_num⟩, hsq, ⟨1547, by norm_num⟩, ⟨3003, by norm_num⟩⟩

/-- Parameter verification for `(L, a, b) = (57, 1, 19)`: `Odd 57`, `3 ∣ 57`, `Squarefree 57`,
`1 ∣ 57`, and `19 ∣ 57` all hold. -/
theorem tableI_row4_valid :
    Odd 57 ∧ 3 ∣ 57 ∧ Squarefree 57 ∧ 1 ∣ 57 ∧ 19 ∣ 57 := by
  have hp3 : Nat.Prime 3 := by decide
  have hp19 : Nat.Prime 19 := by decide
  have hsq : Squarefree 57 := by
    rw [show (57 : ℕ) = 3 * 19 by norm_num]
    exact squarefree_mul_of_prime_left hp3 hp19.squarefree
      ((Nat.coprime_primes hp3 hp19).mpr (by decide))
  exact ⟨⟨28, by norm_num⟩, ⟨19, by norm_num⟩, hsq, one_dvd 57, ⟨3, by norm_num⟩⟩

/-- Parameter check for `(L, a, b) = (45, 9, 1)`: `Odd 45`, `3 ∣ 45`, `9 ∣ 45`, and `1 ∣ 45` hold,
while `45` is not square-free (`¬ Squarefree 45`). -/
theorem tableI_row5_not_squarefree :
    Odd 45 ∧ 3 ∣ 45 ∧ 9 ∣ 45 ∧ 1 ∣ 45 ∧ ¬ Squarefree 45 := by
  refine ⟨⟨22, by norm_num⟩, ⟨15, by norm_num⟩, ⟨5, by norm_num⟩, one_dvd 45, fun hsq ↦ ?_⟩
  have hunit : IsUnit (3 : ℕ) := hsq 3 (by norm_num)
  norm_num at hunit

end TableI

end Papers.arxiv_2110_09296
