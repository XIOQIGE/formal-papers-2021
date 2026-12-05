module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Grohs, Lukas Liehr, "On
   foundational discretization barriers in STFT phase retrieval", arXiv:2111.02227,
   https://arxiv.org/abs/2111.02227, DOI: https://doi.org/10.1007/s00041-022-09935-5. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02227.ConjugateSpectrogram

/-!
# Discretization Barriers for STFT Phase Retrieval on Parallel Lines and Lattices

Section 1.1, Section 3.2, and Section 4.3 discretization barriers and infinite-dimensional
non-uniqueness cones for `arXiv:2111.02227`:

1. **Time-frequency shift invariance helpers (`Papers.arxiv_2111_02227`)**:
   global phase equivalence invariance under `Gabor.timeFreqShiftLp`
   (`lpPhaseEquiv_timeFreqShiftLp_iff`) and transfer of pointwise STFT magnitude equality from
   `parallelLines θ h` to `shiftedParallelLines z θ h`
   (`norm_stft_shiftedParallelLines_of_same_parallelLines`).
2. **Shifted parallel-line barrier (`Papers.arxiv_2111_02227`)**:
   construction of non-phase-equivalent signals with identical spectrograms on any shifted parallel
   lines `shiftedParallelLines z θ h` (`h > 0`) for every window `g ∈ L²(ℝ, ℂ)`
   (`exists_same_spectrogram_shiftedParallelLines`), failure of `IsStftUniquenessPair` on shifted
   and unshifted parallel lines (`not_isStftUniquenessPair_shiftedParallelLines`,
   `not_isStftUniquenessPair_parallelLines`), and failure of injectivity for the quotient forward
   operator `stftForwardMap` (`not_injective_stftForwardMap_shiftedParallelLines`).
3. **Shifted lattice barrier (`Papers.arxiv_2111_02227`)**:
   extension to arbitrary (invertible or singular) shifted planar lattices `shiftedLattice z L`
   (`exists_same_spectrogram_shiftedLattice_matrix`,
   `not_isStftUniquenessPair_shiftedLattice_matrix`), invertible shifted and unshifted lattices
   (`not_isStftUniquenessPair_shiftedLattice`, `not_isStftUniquenessPair_latticeSet`), and failure
   of quotient forward-map injectivity (`not_injective_stftForwardMap_shiftedLattice`).
4. **Infinite-dimensional non-uniqueness cones (`Papers.arxiv_2111_02227`)**:
   the fractional shift-invariant non-collinear cone `fractionalCone`, its positive-cone and
   infinite-dimensionality properties (`fractionalCone_isCone`,
   `fractionalCone_infiniteDimensional`), and twin-signal generation on shifted parallel lines and
   shifted lattices (`exists_twin_in_fractionalCone_parallelLines`,
   `exists_fractionalCone_for_shiftedLattice`).
5. **Positive deficiency of lattices & Gaussian witness (`Papers.arxiv_2111_02227`)**:
   strictly positive STFT phase-retrieval deficiency for every shifted and unshifted lattice
   (`pos_isStftDeficiency_shiftedLattice`, `pos_isStftDeficiency_latticeSet`) and an explicit
   barrier witness on `Gabor.gaussianWindowLp`, nonzero shift `(1, 2)`, and `L = 1`
   (`gaussian_shiftedLattice_barrier_witness`).

## Main declarations

- **Time-frequency shift helpers (`Papers.arxiv_2111_02227`)**: `lpPhaseEquiv_timeFreqShiftLp_iff`,
  `norm_stft_shiftedParallelLines_of_same_parallelLines`.
- **Parallel-line barrier (`Papers.arxiv_2111_02227`)**:
  `exists_same_spectrogram_shiftedParallelLines`,
  `not_isStftUniquenessPair_shiftedParallelLines`, `not_isStftUniquenessPair_parallelLines`,
  `not_injective_stftForwardMap_shiftedParallelLines`.
- **Lattice barrier (`Papers.arxiv_2111_02227`)**: `exists_same_spectrogram_shiftedLattice_matrix`,
  `not_isStftUniquenessPair_shiftedLattice_matrix`, `not_isStftUniquenessPair_shiftedLattice`,
  `not_isStftUniquenessPair_latticeSet`, `not_injective_stftForwardMap_shiftedLattice`.
- **Infinite-dimensional cones (`Papers.arxiv_2111_02227`)**: `fractionalCone`,
  `fractionalCone_def`,
  `mem_fractionalCone_iff`, `fractionalCone_isCone`, `fractionalCone_infiniteDimensional`,
  `exists_twin_in_fractionalCone_parallelLines`, `exists_fractionalCone_for_shiftedLattice`.
- **Deficiency, witnesses & cone counterexamples (`Papers.arxiv_2111_02227`)**:
  `pos_isStftDeficiency_shiftedLattice`, `pos_isStftDeficiency_latticeSet`,
  `gaussian_shiftedLattice_barrier_witness`, `fractionalCone_zero_eq_singleton`,
  `not_infiniteDimensional_fractionalCone_zero`, `no_inequiv_pair_in_fractionalCone_zero`,
  `norm_stft_asym_cone_ne`.

## Source correspondence

From `main.tex`:
- Section 1.1 (lines 213–215, `\label{thm:mmm}`): `not_isStftUniquenessPair_shiftedLattice`,
  `not_isStftUniquenessPair_latticeSet`, `not_injective_stftForwardMap_shiftedLattice`.
- Section 1.1 (lines 219–221, `\label{thm:2}`): `exists_same_spectrogram_shiftedParallelLines`,
  `not_isStftUniquenessPair_shiftedParallelLines`, `not_isStftUniquenessPair_parallelLines`,
  `not_injective_stftForwardMap_shiftedParallelLines`.
- Section 3.2 (lines 643–659, `\label{thm:main_parallel_lines}`):
  `lpPhaseEquiv_timeFreqShiftLp_iff`, `norm_stft_shiftedParallelLines_of_same_parallelLines`,
  `exists_same_spectrogram_shiftedParallelLines`, `not_isStftUniquenessPair_shiftedParallelLines`,
  `not_isStftUniquenessPair_parallelLines`, `not_injective_stftForwardMap_shiftedParallelLines`.
- Section 3.2 (lines 667–676, `\label{thm:main_lattice}`):
  `exists_same_spectrogram_shiftedLattice_matrix`, `not_isStftUniquenessPair_shiftedLattice`,
  `not_isStftUniquenessPair_latticeSet`, `not_injective_stftForwardMap_shiftedLattice`.
- Section 3.2 (lines 678–680, singular-`L` remark):
  `exists_same_spectrogram_shiftedLattice_matrix`,
  `not_isStftUniquenessPair_shiftedLattice_matrix`.
- Section 3.2 (lines 682–692, infinite-dimensional cone remark): `fractionalCone`,
  `fractionalCone_isCone`, `fractionalCone_infiniteDimensional`,
  `exists_twin_in_fractionalCone_parallelLines`, `exists_fractionalCone_for_shiftedLattice`,
  `fractionalCone_zero_eq_singleton`, `not_infiniteDimensional_fractionalCone_zero`,
  `no_inequiv_pair_in_fractionalCone_zero`, `norm_stft_asym_cone_ne`.
- Section 4.3 (line 840): `pos_isStftDeficiency_shiftedLattice`,
  `pos_isStftDeficiency_latticeSet`, `gaussian_shiftedLattice_barrier_witness`.

## Formalization notes

In `main.tex` (Section 3.2, lines 682–692), Remark 3.10 defines
`K_s^θ(z, g)` with unreflected generator `g` and omits the assumption `g ≠ 0`, asserting both
that `K_s^θ(z, g)` is infinite-dimensional for every `g ∈ L²(ℝ)` and that every `f₁ ∈ K_s^θ(z, g)`
admits an inequivalent twin `f₂ ∈ K_s^θ(z, g)` with identical spectrogram on `S` (or `P`). As
witnessed in Lean:
- At `g = 0`, `K_s^θ(z, 0) = {0}` has dimension `0` and admits no inequivalent pair `f₁ ≁ f₂`
  (`fractionalCone_zero_eq_singleton`, `not_infiniteDimensional_fractionalCone_zero`,
  `no_inequiv_pair_in_fractionalCone_zero`).
- For the asymmetric nonzero window `g₀ = h₀ + i h₁` (`Gabor.reflectLp g₀ ≠ g₀`), the conjugate
  synthesis `f₂ = (f₁)_×` in `fractionalCone 1 0 0 g₀` fails spectrogram equality with `f₁` at
  `(1, 0) ∈ latticeSet 1 ⊆ parallelLines 0 1` (`norm_stft_asym_cone_ne`).

The repaired theorems `fractionalCone_infiniteDimensional` (`u ≠ 0`) and
`exists_twin_in_fractionalCone_parallelLines` / `exists_fractionalCone_for_shiftedLattice`
(`g ≠ 0` and generator `Gabor.reflectLp g`, matching `\label{theorem:parallel_lines}`) hold without
restriction.
-/

public section
noncomputable section

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2111_02227

/-! ### 1. Time-frequency shift invariance helpers -/

/-- Time-frequency shifts preserve and reflect global phase equivalence `Gabor.LpPhaseEquiv`. -/
theorem lpPhaseEquiv_timeFreqShiftLp_iff (a b : ℝ) (f g : Lp ℂ 2 (volume : Measure ℝ)) :
    Gabor.LpPhaseEquiv (Gabor.timeFreqShiftLp a b f) (Gabor.timeFreqShiftLp a b g) ↔
      Gabor.LpPhaseEquiv f g := by
  rw [Gabor.timeFreqShiftLp_apply, Gabor.timeFreqShiftLp_apply,
    Gabor.lpPhaseEquiv_modulateLp_iff, Gabor.lpPhaseEquiv_translateLp_iff]

/-- Shifting two signals by `Gabor.timeFreqShiftLp z.1 z.2` transfers pointwise STFT magnitude
equality along `parallelLines θ h` to `shiftedParallelLines z θ h`. -/
theorem norm_stft_shiftedParallelLines_of_same_parallelLines
    {g f₁ f₂ : Lp ℂ 2 (volume : Measure ℝ)} (z : ℝ × ℝ) {θ h : ℝ}
    (heq : ∀ p ∈ parallelLines θ h,
      ‖Gabor.stft g f₁ p.1 p.2‖ = ‖Gabor.stft g f₂ p.1 p.2‖) :
    ∀ q ∈ shiftedParallelLines z θ h,
      ‖Gabor.stft g (Gabor.timeFreqShiftLp z.1 z.2 f₁) q.1 q.2‖ =
        ‖Gabor.stft g (Gabor.timeFreqShiftLp z.1 z.2 f₂) q.1 q.2‖ := by
  intro q hq
  rw [mem_shiftedParallelLines_iff] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  simp only [Prod.fst_add, Prod.snd_add, Gabor.norm_stft_timeFreqShiftLp]
  exact heq p hp

/-! ### 2. Shifted parallel-line discretization barrier -/

private lemma reflectLp_ne_zero {g : Lp ℂ 2 (volume : Measure ℝ)} (hg : g ≠ 0) :
    Gabor.reflectLp g ≠ 0 := fun hu0 ↦
  hg (Gabor.reflectLp.injective (by simpa only [map_zero] using hu0))

private lemma not_lpPhaseEquiv_zero_gaussianWindowLp :
    ¬ Gabor.LpPhaseEquiv (0 : Lp ℂ 2 (volume : Measure ℝ)) Gabor.gaussianWindowLp := by
  rw [Gabor.lpPhaseEquiv_iff]
  rintro ⟨φ, hφ⟩
  have hexp : Complex.exp (Complex.I * (φ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  rcases smul_eq_zero.mp hφ.symm with h0 | hg0
  · exact hexp h0
  · exact Gabor.gaussianWindowLp_ne_zero hg0

/-- For every window `g ∈ L²(ℝ, ℂ)`, shift `z : ℝ × ℝ`, angle `θ : ℝ`, and spacing `h > 0`,
there exist two non-phase-equivalent signals `f₁, f₂ ∈ L²(ℝ, ℂ)` whose STFT magnitudes with window
`g` agree pointwise on `shiftedParallelLines z θ h` and have equal spectrogram image sets. -/
theorem exists_same_spectrogram_shiftedParallelLines
    (g : Lp ℂ 2 (volume : Measure ℝ)) (z : ℝ × ℝ) (θ : ℝ) {h : ℝ} (hh : 0 < h) :
    ∃ f₁ f₂ : Lp ℂ 2 (volume : Measure ℝ),
      (∀ p ∈ shiftedParallelLines z θ h,
        ‖Gabor.stft g f₁ p.1 p.2‖ = ‖Gabor.stft g f₂ p.1 p.2‖) ∧
      (fun p : ℝ × ℝ ↦ ‖Gabor.stft g f₁ p.1 p.2‖) '' shiftedParallelLines z θ h =
        (fun p : ℝ × ℝ ↦ ‖Gabor.stft g f₂ p.1 p.2‖) '' shiftedParallelLines z θ h ∧
      ¬ Gabor.LpPhaseEquiv f₁ f₂ := by
  by_cases hg : g = 0
  · subst hg
    have heq : ∀ p ∈ shiftedParallelLines z θ h,
        ‖Gabor.stft (0 : Lp ℂ 2 (volume : Measure ℝ)) 0 p.1 p.2‖ =
          ‖Gabor.stft (0 : Lp ℂ 2 (volume : Measure ℝ)) Gabor.gaussianWindowLp p.1 p.2‖ := by
      intro p _
      rw [Gabor.stft_zero_left, Gabor.stft_zero_left]
    exact ⟨0, Gabor.gaussianWindowLp, heq, Set.image_congr heq,
      not_lpPhaseEquiv_zero_gaussianWindowLp⟩
  · let s : ℝ := 1 / h
    have hs : 0 < s := one_div_pos.mpr hh
    have hinv : 1 / s = h := one_div_one_div h
    let u : Lp ℂ 2 (volume : Measure ℝ) := Gabor.reflectLp g
    have hu : u ≠ 0 := reflectLp_ne_zero hg
    let h₁ := finsuppFractionalSynthesis s θ u twoPointNonCollinearFinsupp
    let h₂ := finsuppFractionalSynthesis s θ u (conjFinsupp twoPointNonCollinearFinsupp)
    have hspec := (parallelLines_spectr_eq_finsupp g hs θ twoPointNonCollinearFinsupp).1
    rw [hinv] at hspec
    have heq := norm_stft_shiftedParallelLines_of_same_parallelLines z hspec
    have hne_base : ¬ Gabor.LpPhaseEquiv h₁ h₂ :=
      not_lpPhaseEquiv_finsuppFractionalSynthesis hu hs θ
        twoPointNonCollinearFinsupp_isNonCollinearL2Seq
    have hne : ¬ Gabor.LpPhaseEquiv (Gabor.timeFreqShiftLp z.1 z.2 h₁)
        (Gabor.timeFreqShiftLp z.1 z.2 h₂) := by
      rwa [lpPhaseEquiv_timeFreqShiftLp_iff]
    exact ⟨Gabor.timeFreqShiftLp z.1 z.2 h₁, Gabor.timeFreqShiftLp z.1 z.2 h₂, heq,
      Set.image_congr heq, hne⟩

/-- No window `g ∈ L²(ℝ, ℂ)` forms an STFT phase-retrieval uniqueness pair with any shifted
parallel-line family `shiftedParallelLines z θ h` (`h > 0`). -/
theorem not_isStftUniquenessPair_shiftedParallelLines
    (g : Lp ℂ 2 (volume : Measure ℝ)) (z : ℝ × ℝ) (θ : ℝ) {h : ℝ} (hh : 0 < h) :
    ¬ IsStftUniquenessPair g (shiftedParallelLines z θ h) := by
  obtain ⟨f₁, f₂, heq, _, hne⟩ := exists_same_spectrogram_shiftedParallelLines g z θ hh
  exact (not_isStftUniquenessPair_of_same_spectrogram heq hne).1

/-- No window `g ∈ L²(ℝ, ℂ)` forms an STFT phase-retrieval uniqueness pair with any unshifted
parallel-line family `parallelLines θ h` (`h > 0`). -/
theorem not_isStftUniquenessPair_parallelLines
    (g : Lp ℂ 2 (volume : Measure ℝ)) (θ : ℝ) {h : ℝ} (hh : 0 < h) :
    ¬ IsStftUniquenessPair g (parallelLines θ h) := by
  simpa only [shiftedParallelLines_zero] using
    not_isStftUniquenessPair_shiftedParallelLines g 0 θ hh

/-- For every window `g ∈ L²(ℝ, ℂ)`, shift `z : ℝ × ℝ`, angle `θ : ℝ`, and spacing `h > 0`, the
quotient forward operator `stftForwardMap g (shiftedParallelLines z θ h)` is not injective. -/
theorem not_injective_stftForwardMap_shiftedParallelLines
    (g : Lp ℂ 2 (volume : Measure ℝ)) (z : ℝ × ℝ) (θ : ℝ) {h : ℝ} (hh : 0 < h) :
    ¬ Function.Injective (stftForwardMap g (shiftedParallelLines z θ h)) := by
  rw [← isStftUniquenessPair_iff_quotient_injective]
  exact not_isStftUniquenessPair_shiftedParallelLines g z θ hh

/-! ### 3. Shifted lattice discretization barrier -/

/-- For every window `g ∈ L²(ℝ, ℂ)`, shift `z : ℝ × ℝ`, and arbitrary (invertible or singular)
`2 × 2` real matrix `L`, there exist two non-phase-equivalent signals `f₁, f₂ ∈ L²(ℝ, ℂ)` whose
STFT magnitudes with window `g` agree pointwise on `shiftedLattice z L` and have equal spectrogram
image sets. -/
theorem exists_same_spectrogram_shiftedLattice_matrix
    (g : Lp ℂ 2 (volume : Measure ℝ)) (z : ℝ × ℝ) (L : Matrix (Fin 2) (Fin 2) ℝ) :
    ∃ f₁ f₂ : Lp ℂ 2 (volume : Measure ℝ),
      (∀ p ∈ shiftedLattice z L,
        ‖Gabor.stft g f₁ p.1 p.2‖ = ‖Gabor.stft g f₂ p.1 p.2‖) ∧
      (fun p : ℝ × ℝ ↦ ‖Gabor.stft g f₁ p.1 p.2‖) '' shiftedLattice z L =
        (fun p : ℝ × ℝ ↦ ‖Gabor.stft g f₂ p.1 p.2‖) '' shiftedLattice z L ∧
      ¬ Gabor.LpPhaseEquiv f₁ f₂ := by
  obtain ⟨θ, h, hh, hsub⟩ := exists_shiftedParallelLines_superset_shiftedLattice z L
  obtain ⟨f₁, f₂, heq, _, hne⟩ := exists_same_spectrogram_shiftedParallelLines g z θ hh
  have heq_lat : ∀ p ∈ shiftedLattice z L,
      ‖Gabor.stft g f₁ p.1 p.2‖ = ‖Gabor.stft g f₂ p.1 p.2‖ :=
    fun p hp ↦ heq p (hsub hp)
  exact ⟨f₁, f₂, heq_lat, Set.image_congr heq_lat, hne⟩

/-- No window `g ∈ L²(ℝ, ℂ)` forms an STFT phase-retrieval uniqueness pair with `shiftedLattice z L`
for any `2 × 2` real matrix `L` (including singular matrices). -/
theorem not_isStftUniquenessPair_shiftedLattice_matrix
    (g : Lp ℂ 2 (volume : Measure ℝ)) (z : ℝ × ℝ) (L : Matrix (Fin 2) (Fin 2) ℝ) :
    ¬ IsStftUniquenessPair g (shiftedLattice z L) := by
  obtain ⟨f₁, f₂, heq, _, hne⟩ := exists_same_spectrogram_shiftedLattice_matrix g z L
  exact (not_isStftUniquenessPair_of_same_spectrogram heq hne).1

/-- No window `g ∈ L²(ℝ, ℂ)` forms an STFT phase-retrieval uniqueness pair with any shifted
planar lattice `shiftedLattice z L` generated by `L : GL (Fin 2) ℝ`. -/
theorem not_isStftUniquenessPair_shiftedLattice
    (g : Lp ℂ 2 (volume : Measure ℝ)) (z : ℝ × ℝ) (L : GL (Fin 2) ℝ) :
    ¬ IsStftUniquenessPair g (shiftedLattice z (L : Matrix (Fin 2) (Fin 2) ℝ)) :=
  not_isStftUniquenessPair_shiftedLattice_matrix g z (L : Matrix (Fin 2) (Fin 2) ℝ)

/-- No window `g ∈ L²(ℝ, ℂ)` forms an STFT phase-retrieval uniqueness pair with any unshifted
planar lattice `latticeSet L` generated by `L : GL (Fin 2) ℝ`. -/
theorem not_isStftUniquenessPair_latticeSet
    (g : Lp ℂ 2 (volume : Measure ℝ)) (L : GL (Fin 2) ℝ) :
    ¬ IsStftUniquenessPair g (latticeSet (L : Matrix (Fin 2) (Fin 2) ℝ)) := by
  simpa only [shiftedLattice_zero] using not_isStftUniquenessPair_shiftedLattice g 0 L

/-- For every window `g ∈ L²(ℝ, ℂ)`, shift `z : ℝ × ℝ`, and invertible matrix `L : GL (Fin 2) ℝ`,
the quotient forward operator `stftForwardMap g (shiftedLattice z L)` is not injective. -/
theorem not_injective_stftForwardMap_shiftedLattice
    (g : Lp ℂ 2 (volume : Measure ℝ)) (z : ℝ × ℝ) (L : GL (Fin 2) ℝ) :
    ¬ Function.Injective
      (stftForwardMap g (shiftedLattice z (L : Matrix (Fin 2) (Fin 2) ℝ))) := by
  rw [← isStftUniquenessPair_iff_quotient_injective]
  exact not_isStftUniquenessPair_shiftedLattice g z L

/-! ### 4. Infinite-dimensional cones of non-uniqueness twins -/

/-- The shifted fractional-shift synthesis cone of signals
`Gabor.timeFreqShiftLp z.1 z.2 (finsuppFractionalSynthesis s θ u c)` over finitely supported
non-collinear sequences `c : ℤ →₀ ℂ` in `ℓ²_O(ℤ)`. -/
def fractionalCone (s θ : ℝ) (z : ℝ × ℝ) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    Set (Lp ℂ 2 (volume : Measure ℝ)) :=
  {f | ∃ c : ℤ →₀ ℂ, IsNonCollinearL2Seq c ∧
    f = Gabor.timeFreqShiftLp z.1 z.2 (finsuppFractionalSynthesis s θ u c)}

/-- Definitional unfolding of `fractionalCone`. -/
theorem fractionalCone_def (s θ : ℝ) (z : ℝ × ℝ) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    fractionalCone s θ z u =
      {f | ∃ c : ℤ →₀ ℂ, IsNonCollinearL2Seq c ∧
        f = Gabor.timeFreqShiftLp z.1 z.2 (finsuppFractionalSynthesis s θ u c)} := by rfl

/-- Membership characterization for `fractionalCone`. -/
@[simp, grind =]
theorem mem_fractionalCone_iff {s θ : ℝ} {z : ℝ × ℝ} {u f : Lp ℂ 2 (volume : Measure ℝ)} :
    f ∈ fractionalCone s θ z u ↔
      ∃ c : ℤ →₀ ℂ, IsNonCollinearL2Seq c ∧
        f = Gabor.timeFreqShiftLp z.1 z.2 (finsuppFractionalSynthesis s θ u c) := by rfl

private lemma real_smul_lp_eq_ofReal_smul (κ : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    κ • f = (κ : ℂ) • f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul κ f, Lp.coeFn_smul (κ : ℂ) f] with x h1 h2
  rw [h1, h2, Pi.smul_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]

/-- `fractionalCone s θ z u` is a positive cone in `L²(ℝ, ℂ)` (closed under scaling by any
positive real `κ > 0`). -/
theorem fractionalCone_isCone (s θ : ℝ) (z : ℝ × ℝ) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    ∀ ⦃κ : ℝ⦄, 0 < κ → ∀ ⦃f : Lp ℂ 2 (volume : Measure ℝ)⦄,
      f ∈ fractionalCone s θ z u → κ • f ∈ fractionalCone s θ z u := by
  intro κ hκ f hf
  rw [mem_fractionalCone_iff] at hf ⊢
  obtain ⟨c, hc, rfl⟩ := hf
  refine ⟨κ • c, ?_, ?_⟩
  · simpa only [Finsupp.coe_smul] using hc.smul_pos hκ
  · rw [real_smul_lp_eq_ofReal_smul, ← map_smul, finsuppFractionalSynthesis_smul_real]

private def coneWitnessFinsupp (n : ℕ) : ℤ →₀ ℂ :=
  Finsupp.single (0 : ℤ) (1 : ℂ) + Finsupp.single ((n : ℤ) + 1) Complex.I

private lemma coneWitnessFinsupp_apply (n : ℕ) (k : ℤ) :
    coneWitnessFinsupp n k =
      (if k = 0 then (1 : ℂ) else 0) + (if k = (n : ℤ) + 1 then Complex.I else 0) := by
  simp only [coneWitnessFinsupp, Finsupp.add_apply, Finsupp.single_apply]
  congr 1 <;> split_ifs <;> simp_all

private lemma coneWitnessFinsupp_isNonCollinearL2Seq (n : ℕ) :
    IsNonCollinearL2Seq (coneWitnessFinsupp n : ℤ → ℂ) := by
  rw [isNonCollinearL2Seq_iff]
  refine ⟨summable_of_ne_finset_zero (s := (coneWitnessFinsupp n).support) fun k hk ↦ ?_, ?_⟩
  · rw [Finsupp.notMem_support_iff.mp hk, norm_zero, sq_eq_zero_iff]
  · rw [isCollinearComplexMap_iff]
    rintro ⟨α, hα⟩
    obtain ⟨r₀, hr₀⟩ := hα 0
    obtain ⟨r₁, hr₁⟩ := hα ((n : ℤ) + 1)
    have h0 : (1 : ℂ) = Complex.exp (Complex.I * α) * r₀ := by
      have hne : (0 : ℤ) ≠ (n : ℤ) + 1 := by omega
      simpa [coneWitnessFinsupp_apply, hne] using hr₀
    have h1 : Complex.I = Complex.exp (Complex.I * α) * r₁ := by
      have hne : (n : ℤ) + 1 ≠ 0 := by omega
      simpa [coneWitnessFinsupp_apply, hne] using hr₁
    have hcross : (r₁ : ℂ) = (r₀ : ℂ) * Complex.I := by
      calc (r₁ : ℂ) = (1 : ℂ) * r₁ := (one_mul _).symm
        _ = (Complex.exp (Complex.I * α) * r₀) * r₁ := by rw [← h0]
        _ = (r₀ : ℂ) * (Complex.exp (Complex.I * α) * r₁) := by ring
        _ = (r₀ : ℂ) * Complex.I := by rw [← h1]
    have him := congrArg Complex.im hcross
    simp only [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      Complex.I_re, mul_one, zero_mul, add_zero] at him
    rw [← him, Complex.ofReal_zero, mul_zero] at h0
    exact one_ne_zero h0

private lemma finsuppFractionalSynthesis_coneWitnessFinsupp (s θ : ℝ)
    (u : Lp ℂ 2 (volume : Measure ℝ)) (n : ℕ) :
    finsuppFractionalSynthesis s θ u (coneWitnessFinsupp n) =
      Gabor.fractionalFourierShift (s * ((0 : ℤ) : ℝ)) θ u +
        Complex.I • Gabor.fractionalFourierShift (s * (((n : ℤ) + 1 : ℤ) : ℝ)) θ u := by
  have hsupp : (coneWitnessFinsupp n).support ⊆ ({0, (n : ℤ) + 1} : Finset ℤ) := by
    intro k hk
    rw [Finsupp.mem_support_iff, coneWitnessFinsupp_apply] at hk
    by_cases hk0 : k = 0
    · simp [hk0]
    · by_cases hk1 : k = (n : ℤ) + 1
      · simp [hk1]
      · exact False.elim (hk (by simp [hk0, hk1]))
  rw [finsuppFractionalSynthesis_def,
    Finsupp.sum_of_support_subset (coneWitnessFinsupp n) hsupp
      (fun k ck ↦ ck • Gabor.fractionalFourierShift (s * k) θ u) (fun _ _ ↦ zero_smul _ _),
    Finset.sum_pair (by omega : (0 : ℤ) ≠ (n : ℤ) + 1), coneWitnessFinsupp_apply,
    coneWitnessFinsupp_apply]
  have hne1 : (0 : ℤ) ≠ (n : ℤ) + 1 := by omega
  have hne2 : (n : ℤ) + 1 ≠ 0 := by omega
  simp [hne1, hne2]

private lemma linearIndependent_finsupp_coneWitness {s θ : ℝ} (hs : 0 < s)
    {u : Lp ℂ 2 (volume : Measure ℝ)} (hu : u ≠ 0) :
    LinearIndependent ℂ (fun n : ℕ ↦ finsuppFractionalSynthesis s θ u (coneWitnessFinsupp n)) := by
  let φ : ℤ → Lp ℂ 2 (volume : Measure ℝ) := fun k ↦ Gabor.fractionalFourierShift (s * k) θ u
  have hli : LinearIndependent ℂ φ :=
    Gabor.linearIndependent_fractionalFourierShift_scaled θ hu hs.ne'
  refine linearIndependent_iff'.mpr fun s₀ g hg m hm ↦ ?_
  let c : ℤ →₀ ℂ := Finsupp.single (0 : ℤ) (∑ n ∈ s₀, g n) +
    ∑ n ∈ s₀, Finsupp.single ((n : ℤ) + 1) (g n * Complex.I)
  have hlin : Finsupp.linearCombination ℂ φ c = 0 := by
    have hexp : Finsupp.linearCombination ℂ φ c =
        ∑ n ∈ s₀, g n • finsuppFractionalSynthesis s θ u (coneWitnessFinsupp n) := by
      dsimp only [c]
      rw [map_add, Finsupp.linearCombination_single, map_sum, Finset.sum_smul]
      have hrhs : ∑ n ∈ s₀, g n • finsuppFractionalSynthesis s θ u (coneWitnessFinsupp n) =
          ∑ n ∈ s₀, g n • φ 0 + ∑ n ∈ s₀, (g n * Complex.I) • φ ((n : ℤ) + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [finsuppFractionalSynthesis_coneWitnessFinsupp, smul_add, smul_smul]
      rw [hrhs]
      congr 1
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finsupp.linearCombination_single]
    rw [hexp, hg]
  have hc0 : c = 0 := (linearIndependent_iff.mp hli) c hlin
  have heval := DFunLike.congr_fun hc0 ((m : ℤ) + 1)
  have hsum_eval : ∀ t : Finset ℕ,
      (∑ n ∈ t, Finsupp.single ((n : ℤ) + 1) (g n * Complex.I)) ((m : ℤ) + 1) =
        ∑ n ∈ t, (Finsupp.single ((n : ℤ) + 1) (g n * Complex.I)) ((m : ℤ) + 1) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha _ => simp [Finset.sum_insert ha]
  simp only [c, Finsupp.add_apply, hsum_eval, Finsupp.single_apply,
    Finsupp.zero_apply] at heval
  have hcoord : ∀ n ∈ s₀,
      (if (n : ℤ) + 1 = (m : ℤ) + 1 then g n * Complex.I else 0) =
        if n = m then g m * Complex.I else 0 := fun n _ ↦ by
    by_cases hnm : n = m
    · subst hnm
      simp
    · have hne : (n : ℤ) + 1 ≠ (m : ℤ) + 1 := by omega
      simp [hne, hnm]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), zero_add,
    Finset.sum_congr rfl hcoord, Finset.sum_ite_eq'] at heval
  simp only [hm, ↓reduceIte] at heval
  exact (mul_eq_zero.mp heval).resolve_right Complex.I_ne_zero

/-- For any `s > 0`, `θ : ℝ`, `z : ℝ × ℝ`, and nonzero generator `u ∈ L²(ℝ, ℂ)`,
`fractionalCone s θ z u` is infinite-dimensional in the sense that it is not contained in any
finite-dimensional `ℂ`-subspace of `L²(ℝ, ℂ)`. -/
theorem fractionalCone_infiniteDimensional {s : ℝ} (hs : 0 < s) (θ : ℝ) (z : ℝ × ℝ)
    {u : Lp ℂ 2 (volume : Measure ℝ)} (hu : u ≠ 0) :
    ∀ V : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)), Module.Finite ℂ V →
      ¬ fractionalCone s θ z u ⊆ (V : Set (Lp ℂ 2 (volume : Measure ℝ))) := by
  intro V hV hsub
  have hli_shift : LinearIndependent ℂ (fun n : ℕ ↦
      Gabor.timeFreqShiftLp z.1 z.2 (finsuppFractionalSynthesis s θ u (coneWitnessFinsupp n))) :=
    (linearIndependent_finsupp_coneWitness hs hu).map'
      (Gabor.timeFreqShiftLp z.1 z.2).toLinearMap
      (LinearMap.ker_eq_bot.mpr (Gabor.timeFreqShiftLp z.1 z.2).injective)
  let v : ℕ → V := fun n ↦
    ⟨Gabor.timeFreqShiftLp z.1 z.2 (finsuppFractionalSynthesis s θ u (coneWitnessFinsupp n)),
      hsub (mem_fractionalCone_iff.mpr
        ⟨coneWitnessFinsupp n, coneWitnessFinsupp_isNonCollinearL2Seq n, rfl⟩)⟩
  have hv : LinearIndependent ℂ v := by
    refine linearIndependent_iff'.mpr fun s₀ g hg m hm ↦ ?_
    have hg' : ∑ n ∈ s₀, g n •
        Gabor.timeFreqShiftLp z.1 z.2 (finsuppFractionalSynthesis s θ u (coneWitnessFinsupp n)) =
        0 := by
      simpa only [v, Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero] using
        congrArg Subtype.val hg
    exact linearIndependent_iff'.mp hli_shift s₀ g hg' m hm
  exact Module.Finite.not_linearIndependent_of_infinite v hv

/-- For every nonzero window `g ∈ L²(ℝ, ℂ)`, shift `z : ℝ × ℝ`, angle `θ : ℝ`, and spacing
`h > 0`, every signal `f₁` in `fractionalCone (1 / h) θ z (Gabor.reflectLp g)` admits a twin `f₂`
in the same cone whose spectrogram with window `g` agrees with that of `f₁` on
`shiftedParallelLines z θ h` while `¬ Gabor.LpPhaseEquiv f₁ f₂`. -/
theorem exists_twin_in_fractionalCone_parallelLines
    {g : Lp ℂ 2 (volume : Measure ℝ)} (hg : g ≠ 0) (z : ℝ × ℝ) (θ : ℝ) {h : ℝ} (hh : 0 < h) :
    ∀ f₁ ∈ fractionalCone (1 / h) θ z (Gabor.reflectLp g),
      ∃ f₂ ∈ fractionalCone (1 / h) θ z (Gabor.reflectLp g),
        (∀ p ∈ shiftedParallelLines z θ h,
          ‖Gabor.stft g f₁ p.1 p.2‖ = ‖Gabor.stft g f₂ p.1 p.2‖) ∧
        (fun p : ℝ × ℝ ↦ ‖Gabor.stft g f₁ p.1 p.2‖) '' shiftedParallelLines z θ h =
          (fun p : ℝ × ℝ ↦ ‖Gabor.stft g f₂ p.1 p.2‖) '' shiftedParallelLines z θ h ∧
        ¬ Gabor.LpPhaseEquiv f₁ f₂ := by
  intro f₁ hf₁
  rw [mem_fractionalCone_iff] at hf₁
  obtain ⟨c, hc, rfl⟩ := hf₁
  let s : ℝ := 1 / h
  have hs : 0 < s := one_div_pos.mpr hh
  have hinv : 1 / s = h := one_div_one_div h
  let u : Lp ℂ 2 (volume : Measure ℝ) := Gabor.reflectLp g
  have hu : u ≠ 0 := reflectLp_ne_zero hg
  let h₂ := finsuppFractionalSynthesis s θ u (conjFinsupp c)
  let f₂ := Gabor.timeFreqShiftLp z.1 z.2 h₂
  have hf₂ : f₂ ∈ fractionalCone s θ z u :=
    mem_fractionalCone_iff.mpr ⟨conjFinsupp c, isNonCollinearL2Seq_conjFinsupp_iff.mpr hc, rfl⟩
  have hspec := (parallelLines_spectr_eq_finsupp g hs θ c).1
  rw [hinv] at hspec
  have heq := norm_stft_shiftedParallelLines_of_same_parallelLines z hspec
  have hne_base : ¬ Gabor.LpPhaseEquiv (finsuppFractionalSynthesis s θ u c) h₂ :=
    not_lpPhaseEquiv_finsuppFractionalSynthesis hu hs θ hc
  have hne : ¬ Gabor.LpPhaseEquiv
      (Gabor.timeFreqShiftLp z.1 z.2 (finsuppFractionalSynthesis s θ u c)) f₂ := by
    rwa [lpPhaseEquiv_timeFreqShiftLp_iff]
  exact ⟨f₂, hf₂, heq, Set.image_congr heq, hne⟩

/-- For every nonzero window `g ∈ L²(ℝ, ℂ)`, shift `z : ℝ × ℝ`, and arbitrary `2 × 2` real matrix
`L`, there exist `s > 0` and `θ : ℝ` such that `fractionalCone s θ z (Gabor.reflectLp g)` is an
infinite-dimensional positive cone in `L²(ℝ, ℂ)` where every element admits a non-phase-equivalent
twin in the same cone with identical spectrogram on `shiftedLattice z L`. -/
theorem exists_fractionalCone_for_shiftedLattice
    (g : Lp ℂ 2 (volume : Measure ℝ)) (hg : g ≠ 0) (z : ℝ × ℝ) (L : Matrix (Fin 2) (Fin 2) ℝ) :
    ∃ s : ℝ, 0 < s ∧ ∃ θ : ℝ,
      (∀ ⦃κ : ℝ⦄, 0 < κ → ∀ ⦃f : Lp ℂ 2 (volume : Measure ℝ)⦄,
        f ∈ fractionalCone s θ z (Gabor.reflectLp g) →
          κ • f ∈ fractionalCone s θ z (Gabor.reflectLp g)) ∧
      (∀ V : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)), Module.Finite ℂ V →
        ¬ fractionalCone s θ z (Gabor.reflectLp g) ⊆ (V : Set (Lp ℂ 2 (volume : Measure ℝ)))) ∧
      (∀ f₁ ∈ fractionalCone s θ z (Gabor.reflectLp g),
        ∃ f₂ ∈ fractionalCone s θ z (Gabor.reflectLp g),
          (∀ p ∈ shiftedLattice z L,
            ‖Gabor.stft g f₁ p.1 p.2‖ = ‖Gabor.stft g f₂ p.1 p.2‖) ∧
          (fun p : ℝ × ℝ ↦ ‖Gabor.stft g f₁ p.1 p.2‖) '' shiftedLattice z L =
            (fun p : ℝ × ℝ ↦ ‖Gabor.stft g f₂ p.1 p.2‖) '' shiftedLattice z L ∧
          ¬ Gabor.LpPhaseEquiv f₁ f₂) := by
  obtain ⟨θ, h, hh, hsub⟩ := exists_shiftedParallelLines_superset_shiftedLattice z L
  let s : ℝ := 1 / h
  have hs : 0 < s := one_div_pos.mpr hh
  have hu : Gabor.reflectLp g ≠ 0 := reflectLp_ne_zero hg
  refine ⟨s, hs, θ, fractionalCone_isCone s θ z (Gabor.reflectLp g),
    fractionalCone_infiniteDimensional hs θ z hu, fun f₁ hf₁ ↦ ?_⟩
  obtain ⟨f₂, hf₂, heq, _, hne⟩ := exists_twin_in_fractionalCone_parallelLines hg z θ hh f₁ hf₁
  have heq_lat : ∀ p ∈ shiftedLattice z L,
      ‖Gabor.stft g f₁ p.1 p.2‖ = ‖Gabor.stft g f₂ p.1 p.2‖ :=
    fun p hp ↦ heq p (hsub hp)
  exact ⟨f₂, hf₂, heq_lat, Set.image_congr heq_lat, hne⟩

/-! ### 5. Positive deficiency of lattices and Gaussian barrier witness -/

/-- Every shifted lattice `shiftedLattice z L` (`L : GL (Fin 2) ℝ`) has strictly positive STFT
phase-retrieval deficiency `0 < N` with respect to every window `g ∈ L²(ℝ, ℂ)`. -/
theorem pos_isStftDeficiency_shiftedLattice (g : Lp ℂ 2 (volume : Measure ℝ)) (z : ℝ × ℝ)
    (L : GL (Fin 2) ℝ) {N : WithTop ℕ}
    (hdef : IsStftDeficiency g (shiftedLattice z (L : Matrix (Fin 2) (Fin 2) ℝ)) N) :
    0 < N :=
  hdef.not_isStftUniquenessPair_of_pos (not_isStftUniquenessPair_shiftedLattice g z L)

/-- Every unshifted lattice `latticeSet L` (`L : GL (Fin 2) ℝ`) has strictly positive STFT
phase-retrieval deficiency `0 < N` with respect to every window `g ∈ L²(ℝ, ℂ)`. -/
theorem pos_isStftDeficiency_latticeSet (g : Lp ℂ 2 (volume : Measure ℝ)) (L : GL (Fin 2) ℝ)
    {N : WithTop ℕ}
    (hdef : IsStftDeficiency g (latticeSet (L : Matrix (Fin 2) (Fin 2) ℝ)) N) :
    0 < N :=
  hdef.not_isStftUniquenessPair_of_pos (not_isStftUniquenessPair_latticeSet g L)

/-- Concrete intended-domain barrier witness on `Gabor.gaussianWindowLp`, nonzero shift `(1, 2)`,
and `L = (1 : GL (Fin 2) ℝ)`: the shifted two-point fractional syntheses belong to
`fractionalCone 1 0 (1, 2) Gabor.gaussianWindowLp`, agree in STFT magnitude across
`shiftedLattice (1, 2) (1 : GL (Fin 2) ℝ)`, fail global phase equivalence, and certify both
non-uniqueness and strictly positive deficiency. -/
theorem gaussian_shiftedLattice_barrier_witness :
    let z : ℝ × ℝ := (1, 2)
    let L : GL (Fin 2) ℝ := 1
    let S := shiftedLattice z (L : Matrix (Fin 2) (Fin 2) ℝ)
    let K := fractionalCone 1 0 z Gabor.gaussianWindowLp
    let f₁ := Gabor.timeFreqShiftLp z.1 z.2
      (finsuppFractionalSynthesis 1 0 Gabor.gaussianWindowLp twoPointNonCollinearFinsupp)
    let f₂ := Gabor.timeFreqShiftLp z.1 z.2
      (finsuppFractionalSynthesis 1 0 Gabor.gaussianWindowLp
        (conjFinsupp twoPointNonCollinearFinsupp))
    z ≠ 0 ∧
      f₁ ∈ K ∧
      f₂ ∈ K ∧
      (∀ p ∈ S,
        ‖Gabor.stft Gabor.gaussianWindowLp f₁ p.1 p.2‖ =
          ‖Gabor.stft Gabor.gaussianWindowLp f₂ p.1 p.2‖) ∧
      (fun p : ℝ × ℝ ↦ ‖Gabor.stft Gabor.gaussianWindowLp f₁ p.1 p.2‖) '' S =
        (fun p : ℝ × ℝ ↦ ‖Gabor.stft Gabor.gaussianWindowLp f₂ p.1 p.2‖) '' S ∧
      ¬ Gabor.LpPhaseEquiv f₁ f₂ ∧
      ¬ IsStftUniquenessPair Gabor.gaussianWindowLp S ∧
      (∀ {N : WithTop ℕ}, IsStftDeficiency Gabor.gaussianWindowLp S N → 0 < N) := by
  intro z L S K f₁ f₂
  have hz : z ≠ 0 := by
    intro hz0
    have h1 := congrArg Prod.fst hz0
    norm_num [z] at h1
  have hf₁ : f₁ ∈ K :=
    mem_fractionalCone_iff.mpr
      ⟨twoPointNonCollinearFinsupp, twoPointNonCollinearFinsupp_isNonCollinearL2Seq, rfl⟩
  have hf₂ : f₂ ∈ K :=
    mem_fractionalCone_iff.mpr
      ⟨conjFinsupp twoPointNonCollinearFinsupp,
        isNonCollinearL2Seq_conjFinsupp_iff.mpr twoPointNonCollinearFinsupp_isNonCollinearL2Seq,
        rfl⟩
  have hsub : S ⊆ shiftedParallelLines z 0 1 := by
    intro q hq
    rw [mem_shiftedLattice_iff] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    rw [mem_latticeSet_iff] at hp
    obtain ⟨m, n, rfl⟩ := hp
    rw [mem_shiftedParallelLines_iff]
    refine ⟨_, ?_, rfl⟩
    rw [mem_parallelLines_iff]
    refine ⟨(m : ℝ), n, ?_⟩
    dsimp only [L]
    simp only [Units.val_one, Matrix.one_apply, Fin.isValue, zero_ne_one, ↓reduceIte,
      one_ne_zero, one_mul, zero_mul, add_zero, zero_add, Real.cos_zero, Real.sin_zero,
      mul_one, mul_zero, sub_zero]
  have hspec := (parallelLines_spectr_eq_finsupp Gabor.gaussianWindowLp one_pos 0
    twoPointNonCollinearFinsupp).1
  rw [Gabor.reflectLp_gaussianWindowLp, one_div_one] at hspec
  have heq_lines := norm_stft_shiftedParallelLines_of_same_parallelLines z hspec
  have heq : ∀ p ∈ S,
      ‖Gabor.stft Gabor.gaussianWindowLp f₁ p.1 p.2‖ =
        ‖Gabor.stft Gabor.gaussianWindowLp f₂ p.1 p.2‖ :=
    fun p hp ↦ heq_lines p (hsub hp)
  have hne_base : ¬ Gabor.LpPhaseEquiv
      (finsuppFractionalSynthesis 1 0 Gabor.gaussianWindowLp twoPointNonCollinearFinsupp)
      (finsuppFractionalSynthesis 1 0 Gabor.gaussianWindowLp
        (conjFinsupp twoPointNonCollinearFinsupp)) :=
    not_lpPhaseEquiv_finsuppFractionalSynthesis Gabor.gaussianWindowLp_ne_zero one_pos 0
      twoPointNonCollinearFinsupp_isNonCollinearL2Seq
  have hne : ¬ Gabor.LpPhaseEquiv f₁ f₂ := by
    dsimp only [f₁, f₂]
    rwa [lpPhaseEquiv_timeFreqShiftLp_iff]
  exact ⟨hz, hf₁, hf₂, heq, Set.image_congr heq, hne,
    not_isStftUniquenessPair_shiftedLattice Gabor.gaussianWindowLp z L,
    fun hdef ↦ pos_isStftDeficiency_shiftedLattice Gabor.gaussianWindowLp z L hdef⟩

/-- At the zero generator `u = 0`, `fractionalCone s θ z 0` collapses to the singleton `{0}`. -/
theorem fractionalCone_zero_eq_singleton (s θ : ℝ) (z : ℝ × ℝ) :
    fractionalCone s θ z 0 = {(0 : Lp ℂ 2 (volume : Measure ℝ))} := by
  ext f
  simp only [mem_fractionalCone_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨c, _, rfl⟩
    simp [finsuppFractionalSynthesis_def]
  · rintro rfl
    exact ⟨twoPointNonCollinearFinsupp, twoPointNonCollinearFinsupp_isNonCollinearL2Seq, by
      simp [finsuppFractionalSynthesis_def]⟩

/-- At `u = 0`, `fractionalCone s θ z 0` is contained in the 0-dimensional subspace `⊥`, so it is
not infinite-dimensional. -/
theorem not_infiniteDimensional_fractionalCone_zero (s θ : ℝ) (z : ℝ × ℝ) :
    ¬ ∀ V : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)), Module.Finite ℂ V →
      ¬ fractionalCone s θ z 0 ⊆ (V : Set (Lp ℂ 2 (volume : Measure ℝ))) := by
  push Not
  refine ⟨⊥, inferInstance, fun f hf ↦ ?_⟩
  rw [fractionalCone_zero_eq_singleton] at hf
  simp [hf]

/-- At `u = 0`, no element of `fractionalCone s θ z 0` admits a non-phase-equivalent partner in
`fractionalCone s θ z 0`. -/
theorem no_inequiv_pair_in_fractionalCone_zero (s θ : ℝ) (z : ℝ × ℝ) :
    ∀ f₁ ∈ fractionalCone s θ z 0,
      ¬ ∃ f₂ ∈ fractionalCone s θ z 0, ¬ Gabor.LpPhaseEquiv f₁ f₂ := by
  intro f₁ hf₁ ⟨f₂, hf₂, hne⟩
  rw [fractionalCone_zero_eq_singleton] at hf₁ hf₂
  subst hf₁
  subst hf₂
  exact hne (Gabor.lpPhaseEquiv_refl 0)

private lemma twoPoint_zero_synthesis (u : Lp ℂ 2 (volume : Measure ℝ)) (c : ℤ →₀ ℂ)
    (hsupp : c.support ⊆ ({-1, 1} : Finset ℤ)) :
    finsuppFractionalSynthesis 1 0 u c =
      c (-1) • Gabor.translateLp (-1) u + c 1 • Gabor.translateLp 1 u := by
  rw [finsuppFractionalSynthesis_def, Finsupp.sum,
    Finset.sum_subset hsupp fun k _ hk ↦ by
      rw [Finsupp.notMem_support_iff.mp hk, zero_smul],
    Finset.sum_pair (by omega)]
  simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one,
    Gabor.fractionalFourierShift_zero_order]

private lemma asym_twoPoint_normSq_diff (a b r : ℝ) :
    Complex.normSq ((1 - Complex.I) * ((a : ℂ) + (b : ℂ) * Complex.I) + (1 + Complex.I) * r) -
      Complex.normSq ((1 + Complex.I) * ((a : ℂ) + (b : ℂ) * Complex.I) + (1 - Complex.I) * r) =
      8 * r * b := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma asym_hermite_im_pos :
    let g₀ : Lp ℂ 2 (volume : Measure ℝ) :=
      Gabor.gaussianWindowLp + Complex.I • Gabor.hermiteWindowOneLp
    0 < (⟪Gabor.translateLp 1 g₀, Gabor.translateLp (-1) g₀⟫_ℂ).im := by
  intro g₀
  have him_int :
      (⟪Gabor.translateLp 1 g₀, Gabor.translateLp (-1) g₀⟫_ℂ).im =
        ∫ t : ℝ, (star ((Gabor.translateLp 1 g₀ : ℝ → ℂ) t) *
          (Gabor.translateLp (-1) g₀ : ℝ → ℂ) t).im := by
    rw [L2.inner_def]
    have hcomm := Complex.imCLM.integral_comp_comm
      (L2.integrable_inner (Gabor.translateLp 1 g₀) (Gabor.translateLp (-1) g₀))
    change Complex.imCLM (∫ a : ℝ, ⟪(Gabor.translateLp 1 g₀ : ℝ → ℂ) a,
        (Gabor.translateLp (-1) g₀ : ℝ → ℂ) a⟫_ℂ) =
      ∫ t : ℝ, Complex.imCLM (star ((Gabor.translateLp 1 g₀ : ℝ → ℂ) t) *
        (Gabor.translateLp (-1) g₀ : ℝ → ℂ) t)
    rw [← hcomm]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp only [Complex.imCLM_apply, RCLike.inner_apply, starRingEnd_apply, mul_comm]
  have htr1 : (⇑(Gabor.translateLp 1 g₀) : ℝ → ℂ) =ᵐ[volume]
      fun t : ℝ ↦ Gabor.gaussianWindow (t - 1) + Complex.I * Gabor.hermiteWindowOne (t - 1) := by
    have hg : Gabor.translateLp 1 g₀ =
        Gabor.translateLp 1 Gabor.gaussianWindowLp +
          Complex.I • Gabor.translateLp 1 Gabor.hermiteWindowOneLp := by
      simp only [g₀, map_add, map_smul]
    rw [hg]
    filter_upwards [Lp.coeFn_add (Gabor.translateLp 1 Gabor.gaussianWindowLp)
        (Complex.I • Gabor.translateLp 1 Gabor.hermiteWindowOneLp),
      Lp.coeFn_smul Complex.I (Gabor.translateLp 1 Gabor.hermiteWindowOneLp),
      Gabor.coeFn_translateLp_toLp 1 Gabor.memLp_two_gaussianWindow,
      Gabor.coeFn_translateLp_toLp 1 Gabor.memLp_two_hermiteWindowOne] with t hadd hsmul h0 h1
    rw [← Gabor.gaussianWindowLp_def] at h0
    rw [← Gabor.hermiteWindowOneLp_def] at h1
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, h0, h1,
      Gabor.translateFun_apply, Gabor.translateFun_apply]
  have htr_neg1 : (⇑(Gabor.translateLp (-1) g₀) : ℝ → ℂ) =ᵐ[volume]
      fun t : ℝ ↦ Gabor.gaussianWindow (t + 1) + Complex.I * Gabor.hermiteWindowOne (t + 1) := by
    have hg : Gabor.translateLp (-1) g₀ =
        Gabor.translateLp (-1) Gabor.gaussianWindowLp +
          Complex.I • Gabor.translateLp (-1) Gabor.hermiteWindowOneLp := by
      simp only [g₀, map_add, map_smul]
    rw [hg]
    filter_upwards [Lp.coeFn_add (Gabor.translateLp (-1) Gabor.gaussianWindowLp)
        (Complex.I • Gabor.translateLp (-1) Gabor.hermiteWindowOneLp),
      Lp.coeFn_smul Complex.I (Gabor.translateLp (-1) Gabor.hermiteWindowOneLp),
      Gabor.coeFn_translateLp_toLp (-1) Gabor.memLp_two_gaussianWindow,
      Gabor.coeFn_translateLp_toLp (-1) Gabor.memLp_two_hermiteWindowOne] with t hadd hsmul h0 h1
    rw [← Gabor.gaussianWindowLp_def] at h0
    rw [← Gabor.hermiteWindowOneLp_def] at h1
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, h0, h1,
      Gabor.translateFun_apply, Gabor.translateFun_apply, sub_neg_eq_add]
  have h2pow : (2 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (5 / 4 : ℝ) * 2 = (2 : ℝ) ^ (5 / 2 : ℝ) := by
    calc (2 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (5 / 4 : ℝ) * 2
        = (2 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (5 / 4 : ℝ) * (2 : ℝ) ^ (1 : ℝ) := by
          rw [Real.rpow_one]
      _ = (2 : ℝ) ^ (1 / 4 + 5 / 4 + 1 : ℝ) := by
          rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
      _ = (2 : ℝ) ^ (5 / 2 : ℝ) := by norm_num
  have hae_im :
      (fun t : ℝ ↦ (star ((Gabor.translateLp 1 g₀ : ℝ → ℂ) t) *
        (Gabor.translateLp (-1) g₀ : ℝ → ℂ) t).im) =ᵐ[volume]
      fun t : ℝ ↦ ((2 : ℝ) ^ (5 / 2 : ℝ) * Real.pi * Real.exp (-2 * Real.pi)) *
        Real.exp (-(2 * Real.pi) * t ^ 2) := by
    filter_upwards [htr1, htr_neg1] with t ht1 ht2
    rw [ht1, ht2]
    let a₀ : ℝ := (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-(Real.pi * (t - 1) ^ 2))
    let b₀ : ℝ := (2 : ℝ) ^ (5 / 4 : ℝ) * Real.pi * (t - 1) * Real.exp (-(Real.pi * (t - 1) ^ 2))
    let a₁ : ℝ := (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-(Real.pi * (t + 1) ^ 2))
    let b₁ : ℝ := (2 : ℝ) ^ (5 / 4 : ℝ) * Real.pi * (t + 1) * Real.exp (-(Real.pi * (t + 1) ^ 2))
    have hgw1 : Gabor.gaussianWindow (t - 1) = (a₀ : ℂ) := by
      simp [a₀, Gabor.gaussianWindow_apply]
    have hhw1 : Gabor.hermiteWindowOne (t - 1) = (b₀ : ℂ) := by
      simp [b₀, Gabor.hermiteWindowOne_apply]
    have hgw2 : Gabor.gaussianWindow (t + 1) = (a₁ : ℂ) := by
      simp [a₁, Gabor.gaussianWindow_apply]
    have hhw2 : Gabor.hermiteWindowOne (t + 1) = (b₁ : ℂ) := by
      simp [b₁, Gabor.hermiteWindowOne_apply]
    rw [hgw1, hhw1, hgw2, hhw2]
    have him_alg : (star ((a₀ : ℂ) + Complex.I * (b₀ : ℂ)) *
        ((a₁ : ℂ) + Complex.I * (b₁ : ℂ))).im = a₀ * b₁ - b₀ * a₁ := by
      simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
        Complex.mul_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.neg_re,
        Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [him_alg]
    have hexp_prod : Real.exp (-(Real.pi * (t - 1) ^ 2)) * Real.exp (-(Real.pi * (t + 1) ^ 2)) =
        Real.exp (-2 * Real.pi) * Real.exp (-(2 * Real.pi) * t ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    calc a₀ * b₁ - b₀ * a₁
        = ((2 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (5 / 4 : ℝ) * 2) * Real.pi *
            (Real.exp (-(Real.pi * (t - 1) ^ 2)) * Real.exp (-(Real.pi * (t + 1) ^ 2))) := by
          dsimp only [a₀, b₀, a₁, b₁]
          ring
      _ = (2 : ℝ) ^ (5 / 2 : ℝ) * Real.pi *
            (Real.exp (-2 * Real.pi) * Real.exp (-(2 * Real.pi) * t ^ 2)) := by
          rw [h2pow, hexp_prod]
      _ = ((2 : ℝ) ^ (5 / 2 : ℝ) * Real.pi * Real.exp (-2 * Real.pi)) *
            Real.exp (-(2 * Real.pi) * t ^ 2) := by ring
  rw [him_int, integral_congr_ae hae_im, integral_const_mul, integral_gaussian (2 * Real.pi)]
  have hpi : 0 < Real.pi / (2 * Real.pi) := by positivity
  have hconst : 0 < (2 : ℝ) ^ (5 / 2 : ℝ) * Real.pi * Real.exp (-2 * Real.pi) := by positivity
  exact mul_pos hconst (Real.sqrt_pos.mpr hpi)

/-- Asymmetric-window counterexample for the unreflected cone `K_1^0(0, g)` in the Section 3.2
remark (`main.tex`, lines 682–692): for the nonzero asymmetric window
`g₀ = Gabor.gaussianWindowLp + Complex.I • Gabor.hermiteWindowOneLp` (`Gabor.reflectLp g₀ ≠ g₀`),
the conjugate twin pair `f₁, f₂ ∈ fractionalCone 1 0 0 g₀` fails spectrogram equality at
`(1, 0) ∈ latticeSet 1 ⊆ parallelLines 0 1`. -/
theorem norm_stft_asym_cone_ne :
    let g₀ : Lp ℂ 2 (volume : Measure ℝ) :=
      Gabor.gaussianWindowLp + Complex.I • Gabor.hermiteWindowOneLp
    let f₁ := finsuppFractionalSynthesis 1 0 g₀ twoPointNonCollinearFinsupp
    let f₂ := finsuppFractionalSynthesis 1 0 g₀ (conjFinsupp twoPointNonCollinearFinsupp)
    g₀ ≠ 0 ∧
      Gabor.reflectLp g₀ ≠ g₀ ∧
      f₁ ∈ fractionalCone 1 0 0 g₀ ∧
      f₂ ∈ fractionalCone 1 0 0 g₀ ∧
      ((1 : ℝ), (0 : ℝ)) ∈ latticeSet (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      ((1 : ℝ), (0 : ℝ)) ∈ parallelLines 0 1 ∧
      ‖Gabor.stft g₀ f₁ 1 0‖ ≠ ‖Gabor.stft g₀ f₂ 1 0‖ := by
  intro g₀ f₁ f₂
  have hg₀_norm_sq : ‖g₀‖ ^ 2 = 1 + Real.pi := by
    have hinner : ⟪g₀, g₀⟫_ℂ = ((1 + Real.pi : ℝ) : ℂ) := by
      dsimp only [g₀]
      rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left,
        inner_smul_right, inner_smul_right, Gabor.inner_gaussianWindowLp_hermiteWindowOneLp,
        show ⟪Gabor.hermiteWindowOneLp, Gabor.gaussianWindowLp⟫_ℂ = 0 by
          rw [← inner_conj_symm, Gabor.inner_gaussianWindowLp_hermiteWindowOneLp, map_zero],
        inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, Gabor.norm_gaussianWindowLp,
        Gabor.norm_hermiteWindowOneLp]
      simp [← Complex.ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
      linear_combination -(Real.pi : ℂ) * Complex.I_sq
    have hc := congrArg Complex.re hinner
    rw [inner_self_eq_norm_sq_to_K] at hc
    simpa [← Complex.ofReal_pow] using hc
  have hg₀_ne : g₀ ≠ 0 := by
    intro h0
    rw [h0, norm_zero, zero_pow two_ne_zero] at hg₀_norm_sq
    linarith [Real.pi_pos]
  have hrefl_ne : Gabor.reflectLp g₀ ≠ g₀ := by
    intro heq
    have href : Gabor.reflectLp g₀ =
        Gabor.gaussianWindowLp - Complex.I • Gabor.hermiteWindowOneLp := by
      dsimp only [g₀]
      rw [map_add, map_smul, Gabor.reflectLp_gaussianWindowLp, Gabor.reflectLp_hermiteWindowOneLp,
        smul_neg, sub_eq_add_neg]
    rw [href] at heq
    dsimp only [g₀] at heq
    have hzero : (2 * Complex.I) • Gabor.hermiteWindowOneLp = 0 := by
      calc (2 * Complex.I) • Gabor.hermiteWindowOneLp
          = (Gabor.gaussianWindowLp + Complex.I • Gabor.hermiteWindowOneLp) -
              (Gabor.gaussianWindowLp - Complex.I • Gabor.hermiteWindowOneLp) := by
            rw [two_mul, add_smul]; abel
        _ = (Gabor.gaussianWindowLp + Complex.I • Gabor.hermiteWindowOneLp) -
              (Gabor.gaussianWindowLp + Complex.I • Gabor.hermiteWindowOneLp) := by rw [heq]
        _ = 0 := sub_self _
    rcases smul_eq_zero.mp hzero with h2I | hh1
    · exact mul_ne_zero two_ne_zero Complex.I_ne_zero h2I
    · exact Gabor.hermiteWindowOneLp_ne_zero hh1
  have hf₁_mem : f₁ ∈ fractionalCone 1 0 0 g₀ :=
    mem_fractionalCone_iff.mpr
      ⟨twoPointNonCollinearFinsupp, twoPointNonCollinearFinsupp_isNonCollinearL2Seq, by
        simp [f₁]⟩
  have hf₂_mem : f₂ ∈ fractionalCone 1 0 0 g₀ :=
    mem_fractionalCone_iff.mpr
      ⟨conjFinsupp twoPointNonCollinearFinsupp,
        isNonCollinearL2Seq_conjFinsupp_iff.mpr twoPointNonCollinearFinsupp_isNonCollinearL2Seq, by
        simp [f₂]⟩
  have hlat_mem : ((1 : ℝ), (0 : ℝ)) ∈ latticeSet (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [mem_latticeSet_iff]
    exact ⟨1, 0, by simp⟩
  have hpar_mem : ((1 : ℝ), (0 : ℝ)) ∈ parallelLines 0 1 := by
    rw [mem_parallelLines_iff]
    exact ⟨1, 0, by simp⟩
  have hsupp1 : twoPointNonCollinearFinsupp.support ⊆ ({-1, 1} : Finset ℤ) := by
    intro k hk
    rw [Finsupp.mem_support_iff, twoPointNonCollinearFinsupp_apply] at hk
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact hk (by simp [hnot.1, hnot.2])
  have hsupp2 : (conjFinsupp twoPointNonCollinearFinsupp).support ⊆ ({-1, 1} : Finset ℤ) := by
    intro k hk
    rw [Finsupp.mem_support_iff, conjFinsupp_apply, star_ne_zero] at hk
    exact hsupp1 (Finsupp.mem_support_iff.mpr hk)
  have hf1_exp : f₁ = (1 - Complex.I) • Gabor.translateLp (-1) g₀ +
      (1 + Complex.I) • Gabor.translateLp 1 g₀ := by
    dsimp only [f₁]
    rw [twoPoint_zero_synthesis g₀ twoPointNonCollinearFinsupp hsupp1]
    simp [twoPointNonCollinearFinsupp_apply]
  have hf2_exp : f₂ = (1 + Complex.I) • Gabor.translateLp (-1) g₀ +
      (1 - Complex.I) • Gabor.translateLp 1 g₀ := by
    dsimp only [f₂]
    rw [twoPoint_zero_synthesis g₀ (conjFinsupp twoPointNonCollinearFinsupp) hsupp2]
    simp [conjFinsupp_apply, twoPointNonCollinearFinsupp_apply, sub_eq_add_neg]
  let I_neg : ℂ := ⟪Gabor.translateLp 1 g₀, Gabor.translateLp (-1) g₀⟫_ℂ
  let I_pos : ℂ := ⟪Gabor.translateLp 1 g₀, Gabor.translateLp 1 g₀⟫_ℂ
  have hI_pos : I_pos = ((1 + Real.pi : ℝ) : ℂ) := by
    dsimp only [I_pos]
    rw [(Gabor.translateLp 1).inner_map_map, inner_self_eq_norm_sq_to_K]
    simpa only [Complex.coe_algebraMap, ← Complex.ofReal_pow] using
      congrArg ((↑) : ℝ → ℂ) hg₀_norm_sq
  have hstft1 : Gabor.stft g₀ f₁ 1 0 =
      (1 - Complex.I) * ((I_neg.re : ℂ) + (I_neg.im : ℂ) * Complex.I) +
        (1 + Complex.I) * (1 + Real.pi : ℝ) := by
    rw [hf1_exp, Gabor.stft_add_right, Gabor.stft_smul_right, Gabor.stft_smul_right,
      Gabor.stft_apply, Gabor.stft_apply, Gabor.timeFreqShiftLp_apply, Gabor.modulateLp_zero]
    change (1 - Complex.I) * I_neg + (1 + Complex.I) * I_pos = _
    rw [hI_pos, Complex.re_add_im I_neg]
  have hstft2 : Gabor.stft g₀ f₂ 1 0 =
      (1 + Complex.I) * ((I_neg.re : ℂ) + (I_neg.im : ℂ) * Complex.I) +
        (1 - Complex.I) * (1 + Real.pi : ℝ) := by
    rw [hf2_exp, Gabor.stft_add_right, Gabor.stft_smul_right, Gabor.stft_smul_right,
      Gabor.stft_apply, Gabor.stft_apply, Gabor.timeFreqShiftLp_apply, Gabor.modulateLp_zero]
    change (1 + Complex.I) * I_neg + (1 - Complex.I) * I_pos = _
    rw [hI_pos, Complex.re_add_im I_neg]
  have hdiff_sq : ‖Gabor.stft g₀ f₁ 1 0‖ ^ 2 - ‖Gabor.stft g₀ f₂ 1 0‖ ^ 2 =
      8 * (1 + Real.pi) * I_neg.im := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, hstft1, hstft2]
    exact asym_twoPoint_normSq_diff I_neg.re I_neg.im (1 + Real.pi)
  have hpos_diff : 0 < ‖Gabor.stft g₀ f₁ 1 0‖ ^ 2 - ‖Gabor.stft g₀ f₂ 1 0‖ ^ 2 := by
    rw [hdiff_sq]
    have him : 0 < I_neg.im := asym_hermite_im_pos
    have h1pi : 0 < 1 + Real.pi := by positivity
    positivity
  have hne_norm : ‖Gabor.stft g₀ f₁ 1 0‖ ≠ ‖Gabor.stft g₀ f₂ 1 0‖ := fun h ↦ by
    rw [h, sub_self] at hpos_diff
    exact lt_irrefl 0 hpos_diff
  exact ⟨hg₀_ne, hrefl_ne, hf₁_mem, hf₂_mem, hlat_mem, hpar_mem, hne_norm⟩

end Papers.arxiv_2111_02227
