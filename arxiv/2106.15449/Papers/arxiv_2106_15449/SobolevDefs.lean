module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Creutz, Nikita Evseev, "An approach to
   metric space valued Sobolev maps via weak* derivatives", arXiv:2106.15449v1,
   https://arxiv.org/abs/2106.15449v1, DOI: https://doi.org/10.1515/agms-2023-0107. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_15449.ACL.CoordLines
public import Papers.arxiv_2106_15449.Measurability
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Banach-Valued Bochner, Weak-$*$, and Reshetnyak–Sobolev Spaces

Defines the Banach-space-valued function spaces and seminorms of Sections 1 and 3:
Bochner $L^p(\Omega; V)$ and $W^{1,p}(\Omega; V)$, weak-$*$ $L^p_*(\Omega; V^*)$ and
$W^{1,p}_*(\Omega; V^*)$ with weak-$*$ gradient and seminorm, and the Reshetnyak–Sobolev spaces
$R^{1,p}(\Omega; V)$ and $R^{1,p}_*(\Omega; V^*)$ with their weak and weak-$*$ upper-gradient
seminorms, together with bridges to `MeasureTheory.MemLp`, `TauCeti.HasWeakLineDerivOn`,
`TauCeti.HasWeakFDerivOn`, and `TauCeti.W1p`.

## Main declarations

- `Papers.arxiv_2106_15449.IsBorelLebesgueMeasurableOn`,
  `Papers.arxiv_2106_15449.MemBochnerLp`, `Papers.arxiv_2106_15449.memBochnerLp_iff_memLp`.
- `Papers.arxiv_2106_15449.HasBochnerWeakPartialDeriv`,
  `Papers.arxiv_2106_15449.MemBochnerSobolev`, `Papers.arxiv_2106_15449.bochnerSobolevSet`,
  `Papers.arxiv_2106_15449.scalarWeakPartialDeriv`, `Papers.arxiv_2106_15449.scalarWeakGrad`.
- `Papers.arxiv_2106_15449.MemWeakStarLp`, `Papers.arxiv_2106_15449.HasWeakStarPartialDeriv`,
  `Papers.arxiv_2106_15449.MemWeakStarSobolev`, `Papers.arxiv_2106_15449.weakStarSobolevSet`,
  `Papers.arxiv_2106_15449.weakStarPartialDeriv`, `Papers.arxiv_2106_15449.weakStarGradNorm`,
  `Papers.arxiv_2106_15449.weakStarSobolevSeminorm`.
- `Papers.arxiv_2106_15449.IsWeakUpperGradient`,
  `Papers.arxiv_2106_15449.MemReshetnyakSobolev`,
  `Papers.arxiv_2106_15449.reshetnyakSobolevSet`,
  `Papers.arxiv_2106_15449.reshetnyakSobolevSeminorm`.
- `Papers.arxiv_2106_15449.IsWeakStarUpperGradient`,
  `Papers.arxiv_2106_15449.MemReshetnyakWeakStarSobolev`,
  `Papers.arxiv_2106_15449.reshetnyakWeakStarSobolevSet`,
  `Papers.arxiv_2106_15449.reshetnyakWeakStarSobolevSeminorm`.

## Source correspondence

Corresponds to Section 1.2 (Definition 1.1, Definition 1.3, and Equation (2)), Section 2.2
(Gelfand integrability of `φ • f` for `f ∈ L^p_*`), Section 3.1
(Definition 3.1 and Definition 3.2), and Section 3.2
(weak-$*$ gradient and `‖·‖_{W^{1,p}_*}`) of `main.tex` (`arXiv:2106.15449v1`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped Distributions ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2106_15449

/-! ### 1. Bochner $L^p(\Omega; V)$ and $W^{1,p}(\Omega; V)$ -/

section BochnerSobolev

variable {n : ℕ}

/-- A map `f : α → β` into a topological space is **Borel–Lebesgue measurable** on `E` with
respect to `μ` if it is `(μ.restrict E)`-null-measurable for the Borel `σ`-algebra `borel β`. -/
def IsBorelLebesgueMeasurableOn {α β : Type*} [MeasurableSpace α] [TopologicalSpace β]
    (E : Set α) (μ : Measure α) (f : α → β) : Prop :=
  @NullMeasurable α β _ (borel β) f (μ.restrict E)

theorem isBorelLebesgueMeasurableOn_def {α β : Type*} [MeasurableSpace α] [TopologicalSpace β]
    (E : Set α) (μ : Measure α) (f : α → β) :
    IsBorelLebesgueMeasurableOn E μ f = @NullMeasurable α β _ (borel β) f (μ.restrict E) := by
  unfold IsBorelLebesgueMeasurableOn; rfl

/-- When `β` carries a Borel measurable space, `IsBorelLebesgueMeasurableOn` coincides with
`MeasureTheory.NullMeasurable` on `μ.restrict E`. -/
@[simp, grind =]
theorem isBorelLebesgueMeasurableOn_iff_nullMeasurable {α β : Type*} [MeasurableSpace α]
    [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β] {E : Set α} {μ : Measure α}
    {f : α → β} :
    IsBorelLebesgueMeasurableOn E μ f ↔ NullMeasurable f (μ.restrict E) := by
  rw [isBorelLebesgueMeasurableOn_def, ← BorelSpace.measurable_eq (α := β)]

/-- **Bochner $L^p(\Omega; V)$ membership**: `f` is Borel–Lebesgue measurable on `Ω`, essentially
separably valued on `Ω`, and `x ↦ ‖f x‖` lies in `L^p(Ω)`. -/
def MemBochnerLp {V : Type*} [NormedAddCommGroup V]
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (p : ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin n) → V) : Prop :=
  IsBorelLebesgueMeasurableOn (Ω : Set (EuclideanSpace ℝ (Fin n))) volume f ∧
    IsEssentiallySeparablyValuedOn (Ω : Set (EuclideanSpace ℝ (Fin n))) volume f ∧
    MemLp (fun x ↦ ‖f x‖) p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))

theorem memBochnerLp_def {V : Type*} [NormedAddCommGroup V]
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (p : ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin n) → V) :
    MemBochnerLp Ω p f =
      (IsBorelLebesgueMeasurableOn (Ω : Set (EuclideanSpace ℝ (Fin n))) volume f ∧
        IsEssentiallySeparablyValuedOn (Ω : Set (EuclideanSpace ℝ (Fin n))) volume f ∧
        MemLp (fun x ↦ ‖f x‖) p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) := by
  unfold MemBochnerLp; rfl

/-- `MemBochnerLp Ω p f` is equivalent to canonical `MeasureTheory.MemLp` on
`volume.restrict Ω`. -/
@[simp, grind =]
theorem memBochnerLp_iff_memLp {V : Type*} [NormedAddCommGroup V]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin n) → V} :
    MemBochnerLp Ω p f ↔
      MemLp f p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  rw [memBochnerLp_def, isBorelLebesgueMeasurableOn_def]
  let _ : MeasurableSpace V := borel V
  have : BorelSpace V := ⟨rfl⟩
  have hΩm : NullMeasurableSet (Ω : Set (EuclideanSpace ℝ (Fin n))) volume :=
    Ω.isOpen.measurableSet.nullMeasurableSet
  refine ⟨fun ⟨hnm, hsep, hnorm⟩ ↦ ?_, fun hlp ↦ ?_⟩
  · have haesm : AEStronglyMeasurable f
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
      (hsep.aestronglyMeasurable_iff_nullMeasurable hΩm).2 hnm
    exact (memLp_norm_iff haesm).1 hnorm
  · have hpair := aestronglyMeasurable_iff_nullMeasurable_separable.1 hlp.aestronglyMeasurable
    exact ⟨hpair.1, (isEssentiallySeparablyValuedOn_iff_exists_isSeparable_ae hΩm).2 hpair.2,
      hlp.norm⟩

/-- Every `f ∈ L^p(Ω; V)` with `1 ≤ p` is locally Bochner integrable on `Ω`. -/
theorem locallyIntegrableOn_of_memLp {V : Type*} [NormedAddCommGroup V]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : EuclideanSpace ℝ (Fin n) → V}
    (hf : MemLp f p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    LocallyIntegrableOn f (Ω : Set (EuclideanSpace ℝ (Fin n))) volume :=
  (locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed).2 fun _ hKΩ hK ↦
    hf.integrableOn_of_subset hp hKΩ hK.measure_lt_top.ne

/-- For `1 ≤ p < ∞` and `f ∈ L^p(Ω; V)`, `(eLpNorm f p (volume.restrict Ω)).toReal` equals
`(∫ x in Ω, ‖f x‖ ^ p.toReal) ^ (1 / p.toReal)`. -/
theorem eLpNorm_toReal_eq_rpow_integral {V : Type*} [NormedAddCommGroup V]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ∞)
    {f : EuclideanSpace ℝ (Fin n) → V}
    (hf : MemLp f p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    (eLpNorm f p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))).toReal =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖f x‖ ^ p.toReal) ^ (1 / p.toReal) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hint := hf.integrable_norm_rpow hp0 hptop
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hf.aestronglyMeasurable,
    ← ENNReal.toReal_rpow, integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hint.aestronglyMeasurable]
  congr 2
  refine lintegral_congr fun x ↦ ?_
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le, ofReal_norm]

/-- **`j`-th Bochner weak partial derivative** on `Ω`: `V` is a Banach space (`CompleteSpace V`)
and `∫_Ω ∂_j φ(x) • f(x) dx = -∫_Ω φ(x) • fj(x) dx` for every test function `φ ∈ C_c^∞(Ω)`. -/
def HasBochnerWeakPartialDeriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → V) (j : Fin n) (fj : EuclideanSpace ℝ (Fin n) → V) : Prop :=
  CompleteSpace V ∧
    ∀ φ : 𝓓(Ω, ℝ),
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (coordUnit j) • f x =
      -∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • fj x

theorem hasBochnerWeakPartialDeriv_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → V) (j : Fin n) (fj : EuclideanSpace ℝ (Fin n) → V) :
    HasBochnerWeakPartialDeriv Ω f j fj =
      (CompleteSpace V ∧
        ∀ φ : 𝓓(Ω, ℝ),
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (coordUnit j) • f x =
          -∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • fj x) := by
  unfold HasBochnerWeakPartialDeriv; rfl

/-- The target space of a Bochner weak partial derivative is complete. -/
theorem HasBochnerWeakPartialDeriv.completeSpace {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {f fj : EuclideanSpace ℝ (Fin n) → V} {j : Fin n}
    (h : HasBochnerWeakPartialDeriv Ω f j fj) : CompleteSpace V :=
  h.1

@[simp, grind =]
theorem hasBochnerWeakPartialDeriv_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → V} {j : Fin n}
    {fj : EuclideanSpace ℝ (Fin n) → V} :
    HasBochnerWeakPartialDeriv Ω f j fj ↔
      ∀ φ : 𝓓(Ω, ℝ),
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (coordUnit j) • f x =
        -∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • fj x := by
  unfold HasBochnerWeakPartialDeriv
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨inferInstance, h⟩⟩

/-- For locally integrable maps into a Banach space, `HasBochnerWeakPartialDeriv Ω f j fj` is
equivalent to `TauCeti.HasWeakLineDerivOn volume Ω f fj (coordUnit j)`. -/
theorem hasBochnerWeakPartialDeriv_iff_hasWeakLineDerivOn {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {f fj : EuclideanSpace ℝ (Fin n) → V}
    (hf : LocallyIntegrableOn f (Ω : Set (EuclideanSpace ℝ (Fin n))) volume)
    (hfj : LocallyIntegrableOn fj (Ω : Set (EuclideanSpace ℝ (Fin n))) volume) (j : Fin n) :
    HasBochnerWeakPartialDeriv Ω f j fj ↔
      TauCeti.HasWeakLineDerivOn volume Ω f fj (coordUnit j) := by
  rw [hasBochnerWeakPartialDeriv_iff, TauCeti.hasWeakLineDerivOn_iff_testFunction]
  refine ⟨fun h ↦ ⟨inferInstance, hf, hfj, fun φ ↦ ?_⟩, fun ⟨_, _, _, h⟩ φ ↦ ?_⟩
  · rw [← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ (coordUnit j),
      ← TauCeti.setIntegral_smul_eq_integral_smul φ]
    exact h φ
  · rw [TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ (coordUnit j),
      TauCeti.setIntegral_smul_eq_integral_smul φ]
    exact h φ

/-- **Bochner–Sobolev space $W^{1,p}(\Omega; V)$ membership**: `V` is a Banach space
(`CompleteSpace V`), `f ∈ L^p(Ω; V)`, and for every `j : Fin n` there exists `fj ∈ L^p(Ω; V)`
satisfying `HasBochnerWeakPartialDeriv Ω f j fj`. -/
def MemBochnerSobolev {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (p : ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin n) → V) : Prop :=
  CompleteSpace V ∧
    MemBochnerLp Ω p f ∧
      ∀ j : Fin n, ∃ fj : EuclideanSpace ℝ (Fin n) → V,
        MemBochnerLp Ω p fj ∧ HasBochnerWeakPartialDeriv Ω f j fj

theorem memBochnerSobolev_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (p : ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin n) → V) :
    MemBochnerSobolev Ω p f =
      (CompleteSpace V ∧
        MemBochnerLp Ω p f ∧
          ∀ j : Fin n, ∃ fj : EuclideanSpace ℝ (Fin n) → V,
            MemBochnerLp Ω p fj ∧ HasBochnerWeakPartialDeriv Ω f j fj) := by
  unfold MemBochnerSobolev; rfl

/-- The target space of a Bochner–Sobolev map is complete. -/
theorem MemBochnerSobolev.completeSpace {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} {f : EuclideanSpace ℝ (Fin n) → V}
    (hf : MemBochnerSobolev Ω p f) : CompleteSpace V :=
  hf.1

@[simp, grind =]
theorem memBochnerSobolev_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin n) → V} :
    MemBochnerSobolev Ω p f ↔
      MemBochnerLp Ω p f ∧
        ∀ j : Fin n, ∃ fj : EuclideanSpace ℝ (Fin n) → V,
          MemBochnerLp Ω p fj ∧ HasBochnerWeakPartialDeriv Ω f j fj := by
  unfold MemBochnerSobolev
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨inferInstance, h⟩⟩

/-- The Bochner–Sobolev space $W^{1,p}(\Omega; V)$ as a subset of `EuclideanSpace ℝ (Fin n) → V`. -/
def bochnerSobolevSet (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (p : ℝ≥0∞) :
    Set (EuclideanSpace ℝ (Fin n) → V) :=
  {f | MemBochnerSobolev Ω p f}

@[simp, grind =]
theorem mem_bochnerSobolevSet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin n) → V} :
    f ∈ bochnerSobolevSet V Ω p ↔ MemBochnerSobolev Ω p f := by
  unfold bochnerSobolevSet; rfl

/-- Characterization of `MemBochnerSobolev` via `MemLp` and `TauCeti.HasWeakLineDerivOn` for a
Banach target space and `1 ≤ p`. -/
theorem memBochnerSobolev_iff_memLp_hasWeakLineDerivOn {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}
    (hp : 1 ≤ p) {f : EuclideanSpace ℝ (Fin n) → V} :
    MemBochnerSobolev Ω p f ↔
      MemLp f p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) ∧
        ∀ j : Fin n, ∃ fj : EuclideanSpace ℝ (Fin n) → V,
          MemLp fj p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) ∧
          TauCeti.HasWeakLineDerivOn volume Ω f fj (coordUnit j) := by
  rw [memBochnerSobolev_iff, memBochnerLp_iff_memLp]
  refine and_congr_right fun hf ↦ forall_congr' fun j ↦ exists_congr fun fj ↦ ?_
  rw [memBochnerLp_iff_memLp]
  exact and_congr_right fun hfj ↦ hasBochnerWeakPartialDeriv_iff_hasWeakLineDerivOn
    (locallyIntegrableOn_of_memLp hp hf) (locallyIntegrableOn_of_memLp hp hfj) j

end BochnerSobolev

/-! ### 2. Classical scalar Sobolev space $W^{1,p}(\Omega) := W^{1,p}(\Omega; \mathbb{R})$ -/

section ScalarSobolev

variable {n : ℕ}

/-- Canonical `j`-th weak partial derivative of `u : EuclideanSpace ℝ (Fin n) → ℝ` on `Ω`,
selecting a witness for `TauCeti.HasWeakLineDerivOn` when one exists and `0` otherwise. -/
def scalarWeakPartialDeriv (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (j : Fin n) : EuclideanSpace ℝ (Fin n) → ℝ := by
  classical
  exact if h : ∃ uj, TauCeti.HasWeakLineDerivOn volume Ω u uj (coordUnit j) then h.choose else 0

/-- If `u` admits a weak partial derivative in direction `coordUnit j`, then
`scalarWeakPartialDeriv Ω u j` is a weak partial derivative of `u`. -/
theorem hasWeakLineDerivOn_scalarWeakPartialDeriv {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {j : Fin n}
    (h : ∃ uj, TauCeti.HasWeakLineDerivOn volume Ω u uj (coordUnit j)) :
    TauCeti.HasWeakLineDerivOn volume Ω u (scalarWeakPartialDeriv Ω u j) (coordUnit j) := by
  classical
  unfold scalarWeakPartialDeriv
  simpa only [h, ↓reduceDIte] using h.choose_spec

/-- Any weak partial derivative `uj` of `u` in direction `coordUnit j` agrees a.e. on `Ω` with
`scalarWeakPartialDeriv Ω u j`. -/
theorem scalarWeakPartialDeriv_ae_eq {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u uj : EuclideanSpace ℝ (Fin n) → ℝ} {j : Fin n}
    (h : TauCeti.HasWeakLineDerivOn volume Ω u uj (coordUnit j)) :
    scalarWeakPartialDeriv Ω u j =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] uj :=
  (hasWeakLineDerivOn_scalarWeakPartialDeriv ⟨uj, h⟩).ae_eq h

/-- Canonical weak gradient `∇ u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` of a
real-valued function on `Ω`. -/
def scalarWeakGrad (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j : Fin n ↦ scalarWeakPartialDeriv Ω u j x

@[simp, grind =]
theorem scalarWeakGrad_apply (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    scalarWeakGrad Ω u x j = scalarWeakPartialDeriv Ω u j x := by
  unfold scalarWeakGrad; rfl

/-- Euclidean norm formula `|∇ u(x)| = (∑ j, (∂_j u(x))^2)^{1/2}`. -/
theorem norm_scalarWeakGrad (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖scalarWeakGrad Ω u x‖ = Real.sqrt (∑ j : Fin n, (scalarWeakPartialDeriv Ω u j x) ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs, sq_abs]

/-- Given explicit weak partial derivatives `uj j` of `u` along `coordUnit j` for every `j`,
`‖scalarWeakGrad Ω u x‖` agrees a.e. on `Ω` with `√(∑ j, (uj j x)^2)`. -/
theorem norm_scalarWeakGrad_ae_eq_of_hasWeakLineDerivOn {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {uj : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (h : ∀ j : Fin n, TauCeti.HasWeakLineDerivOn volume Ω u (uj j) (coordUnit j)) :
    (fun x ↦ ‖scalarWeakGrad Ω u x‖) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ Real.sqrt (∑ j : Fin n, (uj j x) ^ 2) := by
  filter_upwards [ae_all_iff.2 fun j ↦ scalarWeakPartialDeriv_ae_eq (h j)] with x hx
  rw [norm_scalarWeakGrad]
  simp [hx]

/-- If `u ∈ W^{1,p}(Ω; ℝ)` (`1 ≤ p`), then `scalarWeakGrad Ω u` lies in `L^p(Ω; ℝ^n)` and gives
the weak Fréchet derivative `x ↦ innerSL ℝ (scalarWeakGrad Ω u x)` of `u` on `Ω`. -/
theorem MemBochnerSobolev.hasWeakFDerivOn_and_memLp_scalarWeakGrad
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemBochnerSobolev Ω p u) :
    TauCeti.HasWeakFDerivOn volume Ω u (fun x ↦ innerSL ℝ (scalarWeakGrad Ω u x)) ∧
      MemLp (scalarWeakGrad Ω u) p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  obtain ⟨hu_lp, hpart⟩ := (memBochnerSobolev_iff_memLp_hasWeakLineDerivOn hp).1 hu
  have hpart_mem (j : Fin n) :
      MemLp (scalarWeakPartialDeriv Ω u j) p
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
    obtain ⟨uj, huj_lp, huj_w⟩ := hpart j
    exact huj_lp.ae_eq (scalarWeakPartialDeriv_ae_eq huj_w).symm
  have hbasis_eq (j : Fin n) : (EuclideanSpace.basisFun (Fin n) ℝ).toBasis j = coordUnit j := by
    ext i
    simp [coordUnit_apply]
  have hfderiv : TauCeti.HasWeakFDerivOn volume Ω u
      (fun x ↦ innerSL ℝ (scalarWeakGrad Ω u x)) := by
    refine (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.hasWeakFDerivOn_of_forall
      (locallyIntegrableOn_of_memLp hp hu_lp) fun j ↦ ?_
    obtain ⟨uj, _, huj_w⟩ := hpart j
    have hw := hasWeakLineDerivOn_scalarWeakPartialDeriv ⟨uj, huj_w⟩
    have hinner : (fun x ↦ (innerSL ℝ (scalarWeakGrad Ω u x))
        ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis j)) = scalarWeakPartialDeriv Ω u j := by
      ext x
      rw [hbasis_eq, innerSL_apply_apply, inner_coordUnit_right, scalarWeakGrad_apply]
    rw [hinner, hbasis_eq]
    exact hw
  have hgrad_lp : MemLp (scalarWeakGrad Ω u) p
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
    change MemLp (fun x ↦ WithLp.toLp 2 fun j : Fin n ↦ scalarWeakPartialDeriv Ω u j x) p _
    exact (memLp_piLp_iff (p := p) (q := 2)).2 hpart_mem
  exact ⟨hfderiv, hgrad_lp⟩

/-- Equivalence between `MemBochnerSobolev Ω p u` (`V = ℝ`) and canonical `TauCeti.W1p volume Ω p`
for `1 ≤ p`. -/
theorem memBochnerSobolev_real_iff_exists_w1p {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    MemBochnerSobolev Ω p u ↔
      ∃ U : TauCeti.W1p volume Ω p,
        (TauCeti.W1p.value U : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
          volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] u := by
  have hp : 1 ≤ p := Fact.out
  refine ⟨fun hu ↦ ?_, fun ⟨U, hU⟩ ↦ ?_⟩
  · obtain ⟨hu_lp, _⟩ := (memBochnerSobolev_iff_memLp_hasWeakLineDerivOn hp).1 hu
    obtain ⟨hfderiv, hgrad_lp⟩ := hu.hasWeakFDerivOn_and_memLp_scalarWeakGrad hp
    have hD_lp : MemLp (fun x ↦ innerSL ℝ (scalarWeakGrad Ω u x)) p
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
      (innerSL ℝ).comp_memLp' hgrad_lp
    obtain ⟨U, hval, _⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
      hu_lp hD_lp hfderiv
    exact ⟨U, hval⟩
  · rw [memBochnerSobolev_iff_memLp_hasWeakLineDerivOn hp]
    refine ⟨(Lp.memLp (TauCeti.W1p.value U)).ae_eq hU, fun j ↦ ?_⟩
    refine ⟨fun x ↦ TauCeti.W1p.gradient U x j, ?_, ?_⟩
    · have hpi := (memLp_piLp_iff (p := p) (q := 2)).1
        (Lp.memLp (TauCeti.W1p.gradient U))
      exact hpi j
    · have hw := ((TauCeti.W1p.hasWeakFDerivOn U).congr_ae hU).hasWeakLineDerivOn (coordUnit j)
      refine hw.congr_ae_deriv (Eventually.of_forall fun x ↦ ?_)
      simp [innerSL_apply_apply]

end ScalarSobolev

/-! ### 3. Weak-$*$ $L^p_*(\Omega; V^*)$ and $W^{1,p}_*(\Omega; V^*)$ -/

section WeakStarSobolevDefs

variable {n : ℕ}

/-- **Weak-$*$ $L^p_*(\Omega; V^*)$ membership**: `f : Ω → V*` is weak-$*$ measurable on `Ω` and
`x ↦ ‖f x‖` lies in `L^p(Ω)`. -/
def MemWeakStarLp {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (p : ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin n) → StrongDual ℝ V) : Prop :=
  IsWeakStarMeasurableOn (Ω : Set (EuclideanSpace ℝ (Fin n))) volume f ∧
    MemLp (fun x ↦ ‖f x‖) p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))

theorem memWeakStarLp_def {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (p : ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin n) → StrongDual ℝ V) :
    MemWeakStarLp Ω p f =
      (IsWeakStarMeasurableOn (Ω : Set (EuclideanSpace ℝ (Fin n))) volume f ∧
        MemLp (fun x ↦ ‖f x‖) p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) := by
  unfold MemWeakStarLp; rfl

@[simp, grind =]
theorem memWeakStarLp_iff {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin n) → StrongDual ℝ V} :
    MemWeakStarLp Ω p f ↔
      IsWeakStarMeasurableOn (Ω : Set (EuclideanSpace ℝ (Fin n))) volume f ∧
        MemLp (fun x ↦ ‖f x‖) p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  unfold MemWeakStarLp; rfl

/-- Bochner $L^p(\Omega; V^*)$ embeds into weak-$*$ $L^p_*(\Omega; V^*)$. -/
theorem MemBochnerLp.memWeakStarLp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin n) → StrongDual ℝ V} (hf : MemBochnerLp Ω p f) :
    MemWeakStarLp Ω p f := by
  have hlp := memBochnerLp_iff_memLp.1 hf
  refine ⟨(isWeakStarMeasurableOn_iff_aestronglyMeasurable).2 fun v ↦
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_aestronglyMeasurable
      hlp.aestronglyMeasurable, hlp.norm⟩

/-- If `f ∈ L^p_*(Ω; V*)`, then for every `v : V` the scalar evaluation `x ↦ f x v` lies in
`L^p(Ω)`. -/
theorem MemWeakStarLp.memLp_eval {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin n) → StrongDual ℝ V} (hf : MemWeakStarLp Ω p f) (v : V) :
    MemLp (fun x ↦ f x v) p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  obtain ⟨hws, hnorm⟩ := memWeakStarLp_iff.1 hf
  refine (hnorm.const_mul ‖v‖).mono
    ((isWeakStarMeasurableOn_iff_aestronglyMeasurable.1 hws) v)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, mul_comm]
  simpa [Real.norm_eq_abs] using (f x).le_opNorm v

/-- If `f ∈ L^p_*(Ω; V*)` (`1 ≤ p`) and `φ ∈ C_c^∞(Ω)`, then `φ • f` is Gelfand integrable on
`Ω`. -/
theorem MemWeakStarLp.isWeakStarScalarlyIntegrable_testFunction_smul {V : Type*}
    [SeminormedAddCommGroup V] [NormedSpace ℝ V] {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : EuclideanSpace ℝ (Fin n) → StrongDual ℝ V}
    (hf : MemWeakStarLp Ω p f) (φ : 𝓓(Ω, ℝ)) :
    IsWeakStarScalarlyIntegrable
      (fun x ↦ StrongDual.toWeakDual ((φ : EuclideanSpace ℝ (Fin n) → ℝ) x • f x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := fun v ↦ by
  simpa only [StrongDual.toWeakDual_apply, smul_apply, smul_eq_mul] using
    (φ.integrable_smul (locallyIntegrableOn_of_memLp hp (hf.memLp_eval v))).restrict

/-- If `f ∈ L^p_*(Ω; V*)` (`1 ≤ p`) and `φ ∈ C_c^∞(Ω)`, then `∂_j φ • f` is Gelfand integrable
on `Ω`. -/
theorem MemWeakStarLp.isWeakStarScalarlyIntegrable_lineDeriv_smul {V : Type*}
    [SeminormedAddCommGroup V] [NormedSpace ℝ V] {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : EuclideanSpace ℝ (Fin n) → StrongDual ℝ V}
    (hf : MemWeakStarLp Ω p f) (φ : 𝓓(Ω, ℝ)) (j : Fin n) :
    IsWeakStarScalarlyIntegrable
      (fun x ↦ StrongDual.toWeakDual
        (lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (coordUnit j) • f x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := fun v ↦ by
  simpa only [StrongDual.toWeakDual_apply, smul_apply, smul_eq_mul] using
    (TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn
      (locallyIntegrableOn_of_memLp hp (hf.memLp_eval v)) φ (coordUnit j)).restrict

/-- **`j`-th weak-$*$ partial derivative** on `Ω`: `∫_Ω ∂_j φ(x) • f(x) dx =
-∫_Ω φ(x) • fj(x) dx` in the sense of Gelfand integrals for every `φ ∈ C_c^∞(Ω)`. -/
def HasWeakStarPartialDeriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → StrongDual ℝ V)
    (j : Fin n) (fj : EuclideanSpace ℝ (Fin n) → StrongDual ℝ V) : Prop :=
  ∀ φ : 𝓓(Ω, ℝ),
    gelfandIntegralOn volume (Ω : Set (EuclideanSpace ℝ (Fin n)))
      (fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (coordUnit j) • f x) =
    -gelfandIntegralOn volume (Ω : Set (EuclideanSpace ℝ (Fin n)))
      (fun x ↦ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • fj x)

theorem hasWeakStarPartialDeriv_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → StrongDual ℝ V)
    (j : Fin n) (fj : EuclideanSpace ℝ (Fin n) → StrongDual ℝ V) :
    HasWeakStarPartialDeriv Ω f j fj =
      (∀ φ : 𝓓(Ω, ℝ),
        gelfandIntegralOn volume (Ω : Set (EuclideanSpace ℝ (Fin n)))
          (fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (coordUnit j) • f x) =
        -gelfandIntegralOn volume (Ω : Set (EuclideanSpace ℝ (Fin n)))
          (fun x ↦ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • fj x)) := by
  unfold HasWeakStarPartialDeriv; rfl

@[simp, grind =]
theorem hasWeakStarPartialDeriv_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → StrongDual ℝ V}
    {j : Fin n} {fj : EuclideanSpace ℝ (Fin n) → StrongDual ℝ V} :
    HasWeakStarPartialDeriv Ω f j fj ↔
      ∀ φ : 𝓓(Ω, ℝ),
        gelfandIntegralOn volume (Ω : Set (EuclideanSpace ℝ (Fin n)))
          (fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (coordUnit j) • f x) =
        -gelfandIntegralOn volume (Ω : Set (EuclideanSpace ℝ (Fin n)))
          (fun x ↦ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • fj x) := by
  unfold HasWeakStarPartialDeriv; rfl

/-- For `f, fj ∈ L^p_*(Ω; V*)` (`1 ≤ p`), `HasWeakStarPartialDeriv Ω f j fj` is equivalent to
`fun x ↦ fj x v` being the `j`-th scalar weak partial derivative of `fun x ↦ f x v` for every
`v : V`. -/
theorem hasWeakStarPartialDeriv_iff_forall_hasWeakLineDerivOn {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}
    (hp : 1 ≤ p) {f fj : EuclideanSpace ℝ (Fin n) → StrongDual ℝ V}
    (hf : MemWeakStarLp Ω p f) (hfj : MemWeakStarLp Ω p fj) (j : Fin n) :
    HasWeakStarPartialDeriv Ω f j fj ↔
      ∀ v : V, TauCeti.HasWeakLineDerivOn volume Ω (fun x ↦ f x v) (fun x ↦ fj x v)
        (coordUnit j) := by
  rw [hasWeakStarPartialDeriv_iff]
  refine ⟨fun h v ↦ ?_, fun h φ ↦ ?_⟩
  · refine TauCeti.hasWeakLineDerivOn_iff_testFunction.2
      ⟨inferInstance, locallyIntegrableOn_of_memLp hp (hf.memLp_eval v),
        locallyIntegrableOn_of_memLp hp (hfj.memLp_eval v), fun φ ↦ ?_⟩
    have hφ := DFunLike.congr_fun (h φ) v
    rw [neg_apply,
      gelfandIntegralOn_apply (hf.isWeakStarScalarlyIntegrable_lineDeriv_smul hp φ j) v,
      gelfandIntegralOn_apply (hfj.isWeakStarScalarlyIntegrable_testFunction_smul hp φ) v] at hφ
    simp only [smul_apply, smul_eq_mul] at hφ
    rw [← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ (coordUnit j),
      ← TauCeti.setIntegral_smul_eq_integral_smul φ]
    simpa only [smul_eq_mul] using hφ
  · ext v
    rw [neg_apply,
      gelfandIntegralOn_apply (hf.isWeakStarScalarlyIntegrable_lineDeriv_smul hp φ j) v,
      gelfandIntegralOn_apply (hfj.isWeakStarScalarlyIntegrable_testFunction_smul hp φ) v]
    simp only [smul_apply]
    rw [TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ (coordUnit j),
      TauCeti.setIntegral_smul_eq_integral_smul φ]
    exact (h v).integral_lineDeriv_smul_eq_neg_integral_smul φ

/-- When `Y` is separable and `1 ≤ p`, weak-$*$ partial derivatives in $L^p_*(\Omega; Y^*)$ are
almost everywhere unique on `Ω`. -/
theorem HasWeakStarPartialDeriv.ae_eq_of_separableSpace {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f fj₁ fj₂ : EuclideanSpace ℝ (Fin n) → StrongDual ℝ Y}
    (hf : MemWeakStarLp Ω p f) (hfj₁ : MemWeakStarLp Ω p fj₁) (hfj₂ : MemWeakStarLp Ω p fj₂)
    {j : Fin n} (h₁ : HasWeakStarPartialDeriv Ω f j fj₁)
    (h₂ : HasWeakStarPartialDeriv Ω f j fj₂) :
    fj₁ =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] fj₂ := by
  refine WeakStarAEEq.ae_eq_of_separableSpace fun y ↦ ?_
  have hw₁ := (hasWeakStarPartialDeriv_iff_forall_hasWeakLineDerivOn hp hf hfj₁ j).1 h₁ y
  have hw₂ := (hasWeakStarPartialDeriv_iff_forall_hasWeakLineDerivOn hp hf hfj₂ j).1 h₂ y
  exact hw₁.ae_eq hw₂

/-- **Weak-$*$ Sobolev space $W^{1,p}_*(\Omega; V^*)$ membership**: `f ∈ L^p(Ω; V*)` and for every
`j : Fin n` there exists `fj ∈ L^p_*(Ω; V*)` satisfying `HasWeakStarPartialDeriv Ω f j fj`. -/
def MemWeakStarSobolev {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (p : ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin n) → StrongDual ℝ V) : Prop :=
  MemBochnerLp Ω p f ∧
    ∀ j : Fin n, ∃ fj : EuclideanSpace ℝ (Fin n) → StrongDual ℝ V,
      MemWeakStarLp Ω p fj ∧ HasWeakStarPartialDeriv Ω f j fj

theorem memWeakStarSobolev_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (Ω : Opens (EuclideanSpace ℝ (Fin n))) (p : ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin n) → StrongDual ℝ V) :
    MemWeakStarSobolev Ω p f =
      (MemBochnerLp Ω p f ∧
        ∀ j : Fin n, ∃ fj : EuclideanSpace ℝ (Fin n) → StrongDual ℝ V,
          MemWeakStarLp Ω p fj ∧ HasWeakStarPartialDeriv Ω f j fj) := by
  unfold MemWeakStarSobolev; rfl

/-- The weak-$*$ Sobolev space $W^{1,p}_*(\Omega; V^*)$ as a subset of
`EuclideanSpace ℝ (Fin n) → StrongDual ℝ V`. -/
def weakStarSobolevSet (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (p : ℝ≥0∞) :
    Set (EuclideanSpace ℝ (Fin n) → StrongDual ℝ V) :=
  {f | MemWeakStarSobolev Ω p f}

@[simp, grind =]
theorem mem_weakStarSobolevSet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin n) → StrongDual ℝ V} :
    f ∈ weakStarSobolevSet V Ω p ↔ MemWeakStarSobolev Ω p f := by
  unfold weakStarSobolevSet; rfl

/-- Every Bochner–Sobolev map `f ∈ W^{1,p}(Ω; V*)` (`1 ≤ p`) belongs to `W^{1,p}_*(Ω; V*)`, with
the same Bochner weak partial derivatives serving as weak-$*$ partial derivatives. -/
theorem MemBochnerSobolev.memWeakStarSobolev {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : EuclideanSpace ℝ (Fin n) → StrongDual ℝ V} (hf : MemBochnerSobolev Ω p f) :
    MemWeakStarSobolev Ω p f := by
  obtain ⟨_, hflp, hpart⟩ := hf
  refine ⟨hflp, fun j ↦ ?_⟩
  obtain ⟨fj, hfjlp, hfj_deriv⟩ := hpart j
  refine ⟨fj, hfjlp.memWeakStarLp, fun φ ↦ ?_⟩
  have hfloc := locallyIntegrableOn_of_memLp hp (memBochnerLp_iff_memLp.1 hflp)
  have hfjloc := locallyIntegrableOn_of_memLp hp (memBochnerLp_iff_memLp.1 hfjlp)
  have hL_int : IntegrableOn
      (fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (coordUnit j) • f x)
      (Ω : Set (EuclideanSpace ℝ (Fin n))) volume :=
    (TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hfloc φ (coordUnit j)).integrableOn
  have hR_int : IntegrableOn
      (fun x ↦ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • fj x)
      (Ω : Set (EuclideanSpace ℝ (Fin n))) volume :=
    (φ.integrable_smul hfjloc).integrableOn
  rw [gelfandIntegralOn_eq_bochnerIntegral hL_int, gelfandIntegralOn_eq_bochnerIntegral hR_int]
  exact hfj_deriv.2 φ

/-- Canonical `j`-th weak-$*$ partial derivative `∂_j f` of `f` in $W^{1,p}_*(\Omega; V^*)$,
choosing an $L^p_*$ weak-$*$ partial derivative when one exists and `0` otherwise. -/
def weakStarPartialDeriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (p : ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin n) → StrongDual ℝ V) (j : Fin n) :
    EuclideanSpace ℝ (Fin n) → StrongDual ℝ V := by
  classical
  exact if h : ∃ fj, MemWeakStarLp Ω p fj ∧ HasWeakStarPartialDeriv Ω f j fj then h.choose else 0

/-- Specification of `weakStarPartialDeriv` for `f ∈ W^{1,p}_*(Ω; V*)`. -/
theorem MemWeakStarSobolev.memWeakStarLp_and_hasWeakStarPartialDeriv
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin n) → StrongDual ℝ V} (hf : MemWeakStarSobolev Ω p f) (j : Fin n) :
    MemWeakStarLp Ω p (weakStarPartialDeriv Ω p f j) ∧
      HasWeakStarPartialDeriv Ω f j (weakStarPartialDeriv Ω p f j) := by
  classical
  have hj := hf.2 j
  unfold weakStarPartialDeriv
  simpa only [hj, ↓reduceDIte] using hj.choose_spec

/-- Pointwise Euclidean weak-$*$ gradient norm `|∇ f(x)| := (∑ j, ‖∂_j f(x)‖^2)^{1/2}`. -/
def weakStarGradNorm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (p : ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin n) → StrongDual ℝ V)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (∑ j : Fin n, ‖weakStarPartialDeriv Ω p f j x‖ ^ 2)

theorem weakStarGradNorm_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (Ω : Opens (EuclideanSpace ℝ (Fin n))) (p : ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin n) → StrongDual ℝ V) (x : EuclideanSpace ℝ (Fin n)) :
    weakStarGradNorm Ω p f x =
      Real.sqrt (∑ j : Fin n, ‖weakStarPartialDeriv Ω p f j x‖ ^ 2) := by
  unfold weakStarGradNorm; rfl

/-- The weak-$*$ Sobolev seminorm `‖f‖_{W^{1,p}_*} := ‖f‖_{L^p(Ω)} + ‖|∇ f|‖_{L^p(Ω)}`. -/
def weakStarSobolevSeminorm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (p : ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin n) → StrongDual ℝ V) : ℝ :=
  (eLpNorm f p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))).toReal +
    (eLpNorm (weakStarGradNorm Ω p f) p
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))).toReal

theorem weakStarSobolevSeminorm_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (Ω : Opens (EuclideanSpace ℝ (Fin n))) (p : ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin n) → StrongDual ℝ V) :
    weakStarSobolevSeminorm Ω p f =
      (eLpNorm f p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))).toReal +
        (eLpNorm (weakStarGradNorm Ω p f) p
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))).toReal := by
  unfold weakStarSobolevSeminorm; rfl

/-- When `Y` is separable and `1 ≤ p`, `weakStarGradNorm Ω p f` agrees a.e. on `Ω` with
`x ↦ √(∑ j, ‖fj j x‖^2)` for **any** choice of $L^p_*$ weak-$*$ partial derivatives `fj` of `f`. -/
theorem weakStarGradNorm_ae_eq_of_hasWeakStarPartialDeriv {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : EuclideanSpace ℝ (Fin n) → StrongDual ℝ Y} (hf : MemBochnerLp Ω p f)
    {fj : Fin n → EuclideanSpace ℝ (Fin n) → StrongDual ℝ Y}
    (hfj : ∀ j : Fin n, MemWeakStarLp Ω p (fj j) ∧ HasWeakStarPartialDeriv Ω f j (fj j)) :
    weakStarGradNorm Ω p f =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ Real.sqrt (∑ j : Fin n, ‖fj j x‖ ^ 2) := by
  have hmem : MemWeakStarSobolev Ω p f := ⟨hf, fun j ↦ ⟨fj j, hfj j⟩⟩
  have hae (j : Fin n) :
      weakStarPartialDeriv Ω p f j =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
        fj j := by
    obtain ⟨h1, h2⟩ := hmem.memWeakStarLp_and_hasWeakStarPartialDeriv j
    exact h2.ae_eq_of_separableSpace hp hf.memWeakStarLp h1 (hfj j).1 (hfj j).2
  filter_upwards [ae_all_iff.2 hae] with x hx
  rw [weakStarGradNorm_def]
  simp [hx]

end WeakStarSobolevDefs

/-! ### 4. Reshetnyak–Sobolev spaces $R^{1,p}(\Omega; V)$ and $R^{1,p}_*(\Omega; V^*)$ -/

section ReshetnyakDefs

variable {n : ℕ}

/-- A scalar function `g ∈ L^p(Ω)` is a **weak upper gradient** of `f : Ω → V` if for every
`vStar ∈ V*`, `|∇ ⟨vStar, f⟩(x)| ≤ ‖vStar‖ · g(x)` for a.e. `x ∈ Ω`. -/
def IsWeakUpperGradient {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (p : ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin n) → V) (g : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  MemLp g p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) ∧
    ∀ vStar : StrongDual ℝ V,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖scalarWeakGrad Ω (fun y ↦ vStar (f y)) x‖ ≤ ‖vStar‖ * g x

theorem isWeakUpperGradient_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (p : ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin n) → V) (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsWeakUpperGradient Ω p f g =
      (MemLp g p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) ∧
        ∀ vStar : StrongDual ℝ V,
          ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
            ‖scalarWeakGrad Ω (fun y ↦ vStar (f y)) x‖ ≤ ‖vStar‖ * g x) := by
  unfold IsWeakUpperGradient; rfl

@[simp, grind =]
theorem isWeakUpperGradient_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin n) → V} {g : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsWeakUpperGradient Ω p f g ↔
      MemLp g p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) ∧
        ∀ vStar : StrongDual ℝ V,
          ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
            ‖scalarWeakGrad Ω (fun y ↦ vStar (f y)) x‖ ≤ ‖vStar‖ * g x := by
  unfold IsWeakUpperGradient; rfl

/-- **Reshetnyak–Sobolev space $R^{1,p}(\Omega; V)$ membership**: `f ∈ L^p(Ω; V)`, `(A)`
`x ↦ vStar (f x)` lies in `W^{1,p}(Ω)` for every `vStar ∈ V*`, and `(B)` `f` admits a weak upper
gradient `g ∈ L^p(Ω)`. -/
def MemReshetnyakSobolev {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (p : ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin n) → V) : Prop :=
  MemBochnerLp Ω p f ∧
    (∀ vStar : StrongDual ℝ V, MemBochnerSobolev Ω p (fun x ↦ vStar (f x))) ∧
    ∃ g : EuclideanSpace ℝ (Fin n) → ℝ, IsWeakUpperGradient Ω p f g

theorem memReshetnyakSobolev_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (p : ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin n) → V) :
    MemReshetnyakSobolev Ω p f =
      (MemBochnerLp Ω p f ∧
        (∀ vStar : StrongDual ℝ V, MemBochnerSobolev Ω p (fun x ↦ vStar (f x))) ∧
        ∃ g : EuclideanSpace ℝ (Fin n) → ℝ, IsWeakUpperGradient Ω p f g) := by
  unfold MemReshetnyakSobolev; rfl

/-- The Reshetnyak–Sobolev space $R^{1,p}(\Omega; V)$ as a subset of
`EuclideanSpace ℝ (Fin n) → V`. -/
def reshetnyakSobolevSet (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (p : ℝ≥0∞) :
    Set (EuclideanSpace ℝ (Fin n) → V) :=
  {f | MemReshetnyakSobolev Ω p f}

@[simp, grind =]
theorem mem_reshetnyakSobolevSet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin n) → V} :
    f ∈ reshetnyakSobolevSet V Ω p ↔ MemReshetnyakSobolev Ω p f := by
  unfold reshetnyakSobolevSet; rfl

/-- The Reshetnyak–Sobolev seminorm `‖f‖_{R^{1,p}} := ‖f‖_{L^p(Ω)} + inf_g ‖g‖_{L^p(Ω)}` over
all weak upper gradients `g` of `f`. -/
def reshetnyakSobolevSeminorm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (p : ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin n) → V) : ℝ :=
  (eLpNorm f p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))).toReal +
    sInf ((fun g : EuclideanSpace ℝ (Fin n) → ℝ ↦
      (eLpNorm g p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))).toReal) ''
      {g | IsWeakUpperGradient Ω p f g})

theorem reshetnyakSobolevSeminorm_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (p : ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin n) → V) :
    reshetnyakSobolevSeminorm Ω p f =
      (eLpNorm f p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))).toReal +
        sInf ((fun g : EuclideanSpace ℝ (Fin n) → ℝ ↦
          (eLpNorm g p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))).toReal) ''
          {g | IsWeakUpperGradient Ω p f g}) := by
  unfold reshetnyakSobolevSeminorm; rfl

/-- A scalar function `g ∈ L^p(Ω)` is a **weak-$*$ upper gradient** of `f : Ω → V*` if for every
`v ∈ V`, `|∇ ⟨v, f⟩(x)| ≤ ‖v‖ · g(x)` for a.e. `x ∈ Ω`. -/
def IsWeakStarUpperGradient {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (p : ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin n) → StrongDual ℝ V)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  MemLp g p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) ∧
    ∀ v : V,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖scalarWeakGrad Ω (fun y ↦ f y v) x‖ ≤ ‖v‖ * g x

theorem isWeakStarUpperGradient_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (p : ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin n) → StrongDual ℝ V)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsWeakStarUpperGradient Ω p f g =
      (MemLp g p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) ∧
        ∀ v : V,
          ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
            ‖scalarWeakGrad Ω (fun y ↦ f y v) x‖ ≤ ‖v‖ * g x) := by
  unfold IsWeakStarUpperGradient; rfl

@[simp, grind =]
theorem isWeakStarUpperGradient_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin n) → StrongDual ℝ V}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsWeakStarUpperGradient Ω p f g ↔
      MemLp g p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) ∧
        ∀ v : V,
          ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
            ‖scalarWeakGrad Ω (fun y ↦ f y v) x‖ ≤ ‖v‖ * g x := by
  unfold IsWeakStarUpperGradient; rfl

/-- On any nontrivial normed space `V`, every weak-$*$ upper gradient `g` of `f` is almost
everywhere nonnegative on `Ω`. -/
theorem IsWeakStarUpperGradient.ae_nonneg {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Nontrivial V] {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin n) → StrongDual ℝ V} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : IsWeakStarUpperGradient Ω p f g) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))), 0 ≤ g x := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
  filter_upwards [hg.2 v] with x hx
  exact nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hx) hvn

/-- **Weak-$*$ Reshetnyak–Sobolev space $R^{1,p}_*(\Omega; V^*)$ membership**: `f ∈ L^p(Ω; V*)`,
`(A*)` `x ↦ f x v` lies in `W^{1,p}(Ω)` for every `v ∈ V`, and `(B*)` `f` admits a weak-$*$ upper
gradient `g ∈ L^p(Ω)`. -/
def MemReshetnyakWeakStarSobolev {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (p : ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin n) → StrongDual ℝ V) : Prop :=
  MemBochnerLp Ω p f ∧
    (∀ v : V, MemBochnerSobolev Ω p (fun x ↦ f x v)) ∧
    ∃ g : EuclideanSpace ℝ (Fin n) → ℝ, IsWeakStarUpperGradient Ω p f g

theorem memReshetnyakWeakStarSobolev_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (p : ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin n) → StrongDual ℝ V) :
    MemReshetnyakWeakStarSobolev Ω p f =
      (MemBochnerLp Ω p f ∧
        (∀ v : V, MemBochnerSobolev Ω p (fun x ↦ f x v)) ∧
        ∃ g : EuclideanSpace ℝ (Fin n) → ℝ, IsWeakStarUpperGradient Ω p f g) := by
  unfold MemReshetnyakWeakStarSobolev; rfl

/-- The weak-$*$ Reshetnyak–Sobolev space $R^{1,p}_*(\Omega; V^*)$ as a subset of
`EuclideanSpace ℝ (Fin n) → StrongDual ℝ V`. -/
def reshetnyakWeakStarSobolevSet (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (p : ℝ≥0∞) :
    Set (EuclideanSpace ℝ (Fin n) → StrongDual ℝ V) :=
  {f | MemReshetnyakWeakStarSobolev Ω p f}

@[simp, grind =]
theorem mem_reshetnyakWeakStarSobolevSet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin n) → StrongDual ℝ V} :
    f ∈ reshetnyakWeakStarSobolevSet V Ω p ↔ MemReshetnyakWeakStarSobolev Ω p f := by
  unfold reshetnyakWeakStarSobolevSet; rfl

/-- The weak-$*$ Reshetnyak–Sobolev seminorm
`‖f‖_{R^{1,p}_*} := ‖f‖_{L^p(Ω)} + inf_g ‖g‖_{L^p(Ω)}` over all weak-$*$ upper gradients `g`. -/
def reshetnyakWeakStarSobolevSeminorm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (p : ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin n) → StrongDual ℝ V) : ℝ :=
  (eLpNorm f p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))).toReal +
    sInf ((fun g : EuclideanSpace ℝ (Fin n) → ℝ ↦
      (eLpNorm g p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))).toReal) ''
      {g | IsWeakStarUpperGradient Ω p f g})

theorem reshetnyakWeakStarSobolevSeminorm_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (p : ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin n) → StrongDual ℝ V) :
    reshetnyakWeakStarSobolevSeminorm Ω p f =
      (eLpNorm f p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))).toReal +
        sInf ((fun g : EuclideanSpace ℝ (Fin n) → ℝ ↦
          (eLpNorm g p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))).toReal) ''
          {g | IsWeakStarUpperGradient Ω p f g}) := by
  unfold reshetnyakWeakStarSobolevSeminorm; rfl

/-- The image of weak upper gradients under `g ↦ ‖g‖_{L^p}` is bounded below by `0`. -/
theorem bddBelow_image_isWeakUpperGradient {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (p : ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin n) → V) :
    BddBelow ((fun g : EuclideanSpace ℝ (Fin n) → ℝ ↦
      (eLpNorm g p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))).toReal) ''
      {g | IsWeakUpperGradient Ω p f g}) :=
  ⟨0, by rintro _ ⟨_, _, rfl⟩; exact ENNReal.toReal_nonneg⟩

/-- The image of weak-$*$ upper gradients under `g ↦ ‖g‖_{L^p}` is bounded below by `0`. -/
theorem bddBelow_image_isWeakStarUpperGradient {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (Ω : Opens (EuclideanSpace ℝ (Fin n))) (p : ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin n) → StrongDual ℝ V) :
    BddBelow ((fun g : EuclideanSpace ℝ (Fin n) → ℝ ↦
      (eLpNorm g p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))).toReal) ''
      {g | IsWeakStarUpperGradient Ω p f g}) :=
  ⟨0, by rintro _ ⟨_, _, rfl⟩; exact ENNReal.toReal_nonneg⟩

end ReshetnyakDefs

end Papers.arxiv_2106_15449
