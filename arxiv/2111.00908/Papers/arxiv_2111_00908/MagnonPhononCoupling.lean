module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tor Jonas Sjöstrand, Ferdi Aryasetiawan,
   "Magnon-phonon coupling from a crossing symmetric screened interaction", arXiv:2111.00908
   (v1), https://arxiv.org/abs/2111.00908. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Count
public import Papers.arxiv_2111_00908.Propagators
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Magnon-Phonon Coupling from the Crossing-Symmetric Screened Interaction

Phonon deformation of the longitudinal screened interaction, first-principles Wannier-screened
ionic force vertex, one-band Hubbard susceptibility contractions, exact bosonic Matsubara
summation, unique Baym-Mermin retarded analytic continuation, zero-temperature pure-emission
limit, and Goldstone-shift renormalization for Sjöstrand and Aryasetiawan (`arXiv:2111.00908v1`,
Sec. III.D). All results in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2111.00908».phononDressedWcLong`, `bandAvgElectronPhonon`, `screenedIonicForce`,
  `wannierScreenedForce`, `abInitioElectronPhonon`: phonon-dressed longitudinal screened
  interaction, momentum-averaged one-band electron-phonon coupling, real-space screened ionic
  Coulomb force, Bloch-Wannier force matrix element, and first-principles electron-phonon vertex.
* `Papers.«arxiv-2111.00908».oneBandBareVertex`, `transverseWc_from_hubbard`,
  `longitudinalWc_from_hubbard`, `matsubaraMagnonPhononCoupling`,
  `spinFlipSelfEnergyMatsubara_phononDressed`, `sum_spin_green_epVertex_eq_norm_sq`: one-band
  transverse and longitudinal Hubbard vertex contractions, exact decomposition of the spin-flip
  self-energy into local, electronic spin-plasmon, and magnon-phonon parts, and spin-channel
  norm-square factorization.
* `Papers.«arxiv-2111.00908».summable_fockMagnon_adiabaticPhonon_matsubara`,
  `matsubaraMagnonPhononCoupling_eq_sum_twoPoleKernel`,
  `twoPoleKernel_at_retarded_eq_retardedMagnonPhononKernel`,
  `retardedMagnonPhononKernel_unique_of_eq_matsubara`,
  `retardedMagnonPhononCoupling_count_eq_sum`, `retardedMagnonPhononCoupling_volume_eq`: exact
  $\mathbb{Z}$-Matsubara convolution, unique upper-half-plane retarded continuation, and
  finite-grid versus continuum Brillouin-zone representations.
* `Papers.«arxiv-2111.00908».zeroTempEmissionKernel`, `tendsto_retardedMagnonPhononKernel_atTop`,
  `retardedFockMagnon`, `retardedRenormMagnon`, `retardedRenormMagnon_eq_inv`,
  `goldstoneShiftedSelfEnergy`, `inv_retardedRenormMagnon_goldstone_zero_re`: zero-temperature
  pure phonon-emission limit ($\beta \to +\infty$), retarded Fock and Dyson-renormalized magnon
  propagators, and Goldstone-criterion self-energy shift.

## Source correspondence

* `arXiv:2111.00908v1`, Sec. III.D: phonon-dressed longitudinal screened interaction
  `\label{important}`, band-averaged electron-phonon coupling `\label{eqcool2}`, adiabatic phonon
  propagator `\label{phonon}`, first-principles Wannier-screened ionic force vertex
  `\label{neat}`, phonon-dressed Matsubara spin-flip self-energy `\label{najsestnew4}`, Fock
  magnon propagator `\label{magnon}`, retarded magnon-phonon coupling `\label{najsestnew5}`,
  zero-temperature emission limit, and Goldstone shift criterion.
-/

public section

namespace Papers.arxiv_2111_00908

open Matrix Complex MeasureTheory Filter
open scoped Topology

private lemma spin_eq_up_or_down (σ : Spin) : σ = spinUp ∨ σ = spinDown := by
  fin_cases σ
  · exact Or.inl spinUp_def.symm
  · exact Or.inr spinDown_def.symm

/-! ### 1. Phonon Deformation and First-Principles Electron-Phonon Vertex -/

/-- Phonon-dressed longitudinal screened interaction obtained by adding the single-branch
phonon-mediated interaction $g^\sigma_{\mathbf{q}} (g^{\sigma'}_{\mathbf{q}})^*
\mathcal{D}(\mathbf{q}, i\omega_n)$ to the electronic longitudinal correlation kernel
(`\label{important}`). -/
noncomputable def phononDressedWcLong {Q : Type*}
    (WcElec : Spin → Spin → Q → ℤ → ℂ) (g : Spin → Q → ℂ) (ωP : Q → ℝ) (β : ℝ)
    (σ₁ σ₂ : Spin) (q : Q) (n : ℤ) : ℂ :=
  WcElec σ₁ σ₂ q n +
    g σ₁ q * starRingEnd ℂ (g σ₂ q) *
      adiabaticPhononPropagator (ωP q) (Complex.matsubaraBosonFreq β n)

theorem phononDressedWcLong_def {Q : Type*}
    (WcElec : Spin → Spin → Q → ℤ → ℂ) (g : Spin → Q → ℂ) (ωP : Q → ℝ) (β : ℝ)
    (σ₁ σ₂ : Spin) (q : Q) (n : ℤ) :
    phononDressedWcLong WcElec g ωP β σ₁ σ₂ q n =
      WcElec σ₁ σ₂ q n +
        g σ₁ q * starRingEnd ℂ (g σ₂ q) *
          adiabaticPhononPropagator (ωP q) (Complex.matsubaraBosonFreq β n) :=
  (rfl)

@[simp]
theorem phononDressedWcLong_apply {Q : Type*}
    (WcElec : Spin → Spin → Q → ℤ → ℂ) (g : Spin → Q → ℂ) (ωP : Q → ℝ) (β : ℝ)
    (σ₁ σ₂ : Spin) (q : Q) (n : ℤ) :
    phononDressedWcLong WcElec g ωP β σ₁ σ₂ q n =
      WcElec σ₁ σ₂ q n +
        g σ₁ q * starRingEnd ℂ (g σ₂ q) *
          adiabaticPhononPropagator (ωP q) (Complex.matsubaraBosonFreq β n) :=
  (rfl)

/-- At zero electron-phonon coupling, `phononDressedWcLong` reduces to `WcElec`. -/
@[simp]
theorem phononDressedWcLong_zero_coupling {Q : Type*}
    (WcElec : Spin → Spin → Q → ℤ → ℂ) (ωP : Q → ℝ) (β : ℝ) :
    phononDressedWcLong WcElec 0 ωP β = WcElec := by
  ext σ₁ σ₂ q n; simp

/-- Brillouin-zone average of the intra-band electron-phonon matrix element over fermion momentum
$k \in Q$ (`\label{eqcool2}`). -/
noncomputable def bandAvgElectronPhonon {Q : Type*} [Fintype Q]
    (gFull : Spin → Q → Q → ℂ) (σ : Spin) (q : Q) : ℂ :=
  (Fintype.card Q : ℂ)⁻¹ * ∑ k : Q, gFull σ k q

theorem bandAvgElectronPhonon_def {Q : Type*} [Fintype Q]
    (gFull : Spin → Q → Q → ℂ) (σ : Spin) (q : Q) :
    bandAvgElectronPhonon gFull σ q = (Fintype.card Q : ℂ)⁻¹ * ∑ k : Q, gFull σ k q :=
  (rfl)

@[simp]
theorem bandAvgElectronPhonon_apply {Q : Type*} [Fintype Q]
    (gFull : Spin → Q → Q → ℂ) (σ : Spin) (q : Q) :
    bandAvgElectronPhonon gFull σ q = (Fintype.card Q : ℂ)⁻¹ * ∑ k : Q, gFull σ k q :=
  (rfl)

/-- On a nonempty finite Brillouin-zone grid, averaging a fermion-momentum-independent vertex
recovers that vertex identically. -/
theorem bandAvgElectronPhonon_const {Q : Type*} [Fintype Q] [Nonempty Q]
    (g₀ : Spin → Q → ℂ) (σ : Spin) (q : Q) :
    bandAvgElectronPhonon (fun s _ q' ↦ g₀ s q') σ q = g₀ σ q := by
  have hcard : (Fintype.card Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [bandAvgElectronPhonon_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    inv_mul_cancel_left₀ hcard]

/-- Real-space spin-dependent screened ionic Coulomb force exerted by the nucleus at equilibrium
displacement $\tau_0$ in lattice cell $T$ (`\label{neat}`). -/
noncomputable def screenedIonicForce
    (Sinv : Spin → Spin → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (τ₀ : EuclideanSpace ℝ (Fin 3)) (σ : Spin)
    (r T : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ∑ σ' : Spin, ∫ r' : EuclideanSpace ℝ (Fin 3),
    (Sinv σ σ' r r' / ‖r' - T - τ₀‖ ^ 3) • (r' - T - τ₀)

theorem screenedIonicForce_def
    (Sinv : Spin → Spin → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (τ₀ : EuclideanSpace ℝ (Fin 3)) (σ : Spin) (r T : EuclideanSpace ℝ (Fin 3)) :
    screenedIonicForce Sinv τ₀ σ r T =
      ∑ σ' : Spin, ∫ r' : EuclideanSpace ℝ (Fin 3),
        (Sinv σ σ' r r' / ‖r' - T - τ₀‖ ^ 3) • (r' - T - τ₀) :=
  (rfl)

/-- Lattice Fourier transform of the central-cell Wannier diagonal matrix elements of the screened
ionic force over a Bravais lattice index `Λ` (`\label{neat}`). -/
noncomputable def wannierScreenedForce {Λ : Type*}
    (Tvec : Λ → EuclideanSpace ℝ (Fin 3)) (w₀ : EuclideanSpace ℝ (Fin 3) → ℂ)
    (Fforce : Spin → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (σ : Spin) (q : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) : ℂ :=
  ∑' l : Λ,
    Complex.exp (Complex.I * (inner ℝ q (Tvec l) : ℂ)) *
      ∫ r : EuclideanSpace ℝ (Fin 3),
        starRingEnd ℂ (w₀ r) * ((Fforce σ r (Tvec l) j : ℝ) : ℂ) * w₀ r

theorem wannierScreenedForce_def {Λ : Type*}
    (Tvec : Λ → EuclideanSpace ℝ (Fin 3)) (w₀ : EuclideanSpace ℝ (Fin 3) → ℂ)
    (Fforce : Spin → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (σ : Spin) (q : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    wannierScreenedForce Tvec w₀ Fforce σ q j =
      ∑' l : Λ,
        Complex.exp (Complex.I * (inner ℝ q (Tvec l) : ℂ)) *
          ∫ r : EuclideanSpace ℝ (Fin 3),
            starRingEnd ℂ (w₀ r) * ((Fforce σ r (Tvec l) j : ℝ) : ℂ) * w₀ r :=
  (rfl)

/-- On a finite lattice supercell `[Fintype Λ]`, `wannierScreenedForce` reduces to a finite
sum. -/
theorem wannierScreenedForce_fintype {Λ : Type*} [Fintype Λ]
    (Tvec : Λ → EuclideanSpace ℝ (Fin 3)) (w₀ : EuclideanSpace ℝ (Fin 3) → ℂ)
    (Fforce : Spin → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (σ : Spin) (q : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    wannierScreenedForce Tvec w₀ Fforce σ q j =
      ∑ l : Λ,
        Complex.exp (Complex.I * (inner ℝ q (Tvec l) : ℂ)) *
          ∫ r : EuclideanSpace ℝ (Fin 3),
            starRingEnd ℂ (w₀ r) * ((Fforce σ r (Tvec l) j : ℝ) : ℂ) * w₀ r := by
  rw [wannierScreenedForce_def, tsum_fintype]

/-- Momentum-inversion conjugation identity $(\mathcal{F}^\sigma_{\mathbf{q}})^* =
\mathcal{F}^\sigma_{-\mathbf{q}}$ of the Bloch-Wannier screened force matrix elements. -/
theorem conj_wannierScreenedForce {Λ : Type*}
    (Tvec : Λ → EuclideanSpace ℝ (Fin 3)) (w₀ : EuclideanSpace ℝ (Fin 3) → ℂ)
    (Fforce : Spin → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (σ : Spin) (q : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    starRingEnd ℂ (wannierScreenedForce Tvec w₀ Fforce σ q j) =
      wannierScreenedForce Tvec w₀ Fforce σ (-q) j := by
  rw [wannierScreenedForce_def, wannierScreenedForce_def, Complex.conj_tsum]
  refine tsum_congr fun l ↦ ?_
  rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, inner_neg_left,
    Complex.ofReal_neg, neg_mul, mul_neg, ← integral_conj]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
  simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.conj_ofReal]
  ring

/-- First-principles one-band electron-phonon coupling $g^\sigma_{\mathbf{q}} =
(-Z / \sqrt{2 M \omega^{\mathrm{P}}_{\mathbf{q}}})\,
(\mathbf{e}^{\mathrm{P}}_{\mathbf{q}} \cdot \boldsymbol{\mathcal{F}}^\sigma_{\mathbf{q}})$
for a monatomic unit cell of atomic number $Z$ and ionic mass $M$ (`\label{neat}`). -/
noncomputable def abInitioElectronPhonon (Z M ωPq : ℝ) (ePol Fq : Fin 3 → ℂ) : ℂ :=
  ((-Z : ℝ) : ℂ) / (Real.sqrt (2 * M * ωPq) : ℂ) * ∑ j : Fin 3, ePol j * Fq j

theorem abInitioElectronPhonon_def (Z M ωPq : ℝ) (ePol Fq : Fin 3 → ℂ) :
    abInitioElectronPhonon Z M ωPq ePol Fq =
      ((-Z : ℝ) : ℂ) / (Real.sqrt (2 * M * ωPq) : ℂ) * ∑ j : Fin 3, ePol j * Fq j :=
  (rfl)

@[simp]
theorem abInitioElectronPhonon_apply (Z M ωPq : ℝ) (ePol Fq : Fin 3 → ℂ) :
    abInitioElectronPhonon Z M ωPq ePol Fq =
      ((-Z : ℝ) : ℂ) / (Real.sqrt (2 * M * ωPq) : ℂ) * ∑ j : Fin 3, ePol j * Fq j :=
  (rfl)

/-- For positive ionic mass $M > 0$ and phonon frequency $\omega^{\mathrm{P}}_{\mathbf{q}} > 0$,
the mass-frequency radicand $2 M \omega^{\mathrm{P}}_{\mathbf{q}}$ and its real square root in
`\label{neat}` are strictly positive and nonvanishing in $\mathbb{C}$. -/
theorem abInitioElectronPhonon_denom_pos {M ωPq : ℝ} (hM : 0 < M) (hω : 0 < ωPq) :
    0 < 2 * M * ωPq ∧ 0 < Real.sqrt (2 * M * ωPq) ∧ (Real.sqrt (2 * M * ωPq) : ℂ) ≠ 0 := by
  have hprod : 0 < 2 * M * ωPq := mul_pos (mul_pos two_pos hM) hω
  have hsqrt : 0 < Real.sqrt (2 * M * ωPq) := Real.sqrt_pos.mpr hprod
  exact ⟨hprod, hsqrt, Complex.ofReal_ne_zero.mpr hsqrt.ne'⟩

/-- Conjugation symmetry $(g^\sigma_{\mathbf{q}})^* = g^\sigma_{-\mathbf{q}}$ of
`abInitioElectronPhonon` when the polarization and screened-force vectors obey
$\mathbf{e}_{-\mathbf{q}} = \mathbf{e}_{\mathbf{q}}^*$ and
$\boldsymbol{\mathcal{F}}^\sigma_{-\mathbf{q}} =
(\boldsymbol{\mathcal{F}}^\sigma_{\mathbf{q}})^*$. -/
theorem conj_abInitioElectronPhonon (Z M ωPq : ℝ) {ePol ePolNeg Fq Fneg : Fin 3 → ℂ}
    (he : ∀ j, ePolNeg j = starRingEnd ℂ (ePol j))
    (hF : ∀ j, Fneg j = starRingEnd ℂ (Fq j)) :
    starRingEnd ℂ (abInitioElectronPhonon Z M ωPq ePol Fq) =
      abInitioElectronPhonon Z M ωPq ePolNeg Fneg := by
  rw [abInitioElectronPhonon_apply, abInitioElectronPhonon_apply, map_mul, map_div₀,
    Complex.conj_ofReal, Complex.conj_ofReal, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, he j, hF j]

/-- Momentum-reversal conjugation $(g^\sigma_{\mathbf{q}})^* = g^\sigma_{-\mathbf{q}}$ for the
first-principles electron-phonon vertex built directly from `wannierScreenedForce`. -/
theorem conj_abInitioElectronPhonon_wannier {Λ : Type*}
    (Z M ωPq : ℝ) {ePol ePolNeg : Fin 3 → ℂ}
    (he : ∀ j, ePolNeg j = starRingEnd ℂ (ePol j))
    (Tvec : Λ → EuclideanSpace ℝ (Fin 3)) (w₀ : EuclideanSpace ℝ (Fin 3) → ℂ)
    (Fforce : Spin → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (σ : Spin) (q : EuclideanSpace ℝ (Fin 3)) :
    starRingEnd ℂ
        (abInitioElectronPhonon Z M ωPq ePol (wannierScreenedForce Tvec w₀ Fforce σ q)) =
      abInitioElectronPhonon Z M ωPq ePolNeg (wannierScreenedForce Tvec w₀ Fforce σ (-q)) :=
  conj_abInitioElectronPhonon Z M ωPq he fun j ↦
    (conj_wannierScreenedForce Tvec w₀ Fforce σ q j).symm

/-! ### 2. One-Band Susceptibility Relations and Spin-Flip Decomposition -/

/-- First-iteration bare two-point spin interaction vertex
$\mathcal{V}^{\bullet\,\sigma_1 \sigma_2}_{\sigma_3 \sigma_4} =
2 \mathcal{U}^{\sigma_1 \sigma_2}_{\sigma_3 \sigma_4}$ of the local one-band Hubbard model
(`\label{eqU20}` and `\label{inter1}`). -/
noncomputable def oneBandBareVertex (U : ℂ) (σ₁ σ₂ σ₃ σ₄ : Spin) : ℂ :=
  2 * hubbardSpinVertex (fun _ : Unit ↦ U) () σ₁ σ₂ σ₃ σ₄

theorem oneBandBareVertex_def (U : ℂ) (σ₁ σ₂ σ₃ σ₄ : Spin) :
    oneBandBareVertex U σ₁ σ₂ σ₃ σ₄ =
      2 * hubbardSpinVertex (fun _ : Unit ↦ U) () σ₁ σ₂ σ₃ σ₄ :=
  (rfl)

/-- In the transverse spin-flip channel $(\downarrow\uparrow, \downarrow\uparrow)$, the bare
one-band vertex equals $-\mathcal{U}$ (`\label{inter1}`). -/
@[simp]
theorem oneBandBareVertex_transverse (U : ℂ) :
    oneBandBareVertex U spinDown spinUp spinDown spinUp = -U := by
  rw [oneBandBareVertex_def, hubbardSpinVertex_down_up_down_up]; ring

/-- In the longitudinal channel $(\sigma_1\sigma_1, \sigma_2\sigma_2)$, Pauli exclusion eliminates
equal-spin scattering ($\sigma_2 = \sigma_1$) while opposite-spin scattering ($\sigma_2 =
\bar{\sigma}_1$) carries amplitude $+\mathcal{U}$. -/
theorem oneBandBareVertex_longitudinal (U : ℂ) (σ₁ σ₂ : Spin) :
    oneBandBareVertex U σ₁ σ₁ σ₂ σ₂ = if σ₂ = spinBar σ₁ then U else 0 := by
  rcases spin_eq_up_or_down σ₁ with rfl | rfl <;>
    rcases spin_eq_up_or_down σ₂ with rfl | rfl <;>
    simp only [oneBandBareVertex_def, hubbardSpinVertex_self, hubbardSpinVertex_up_up_down_down,
      hubbardSpinVertex_down_down_up_up, spinBar_spinUp, spinBar_spinDown, spinUp_ne_spinDown,
      spinDown_ne_spinUp, ↓reduceIte, mul_zero] <;>
    ring

/-- Transverse screened-interaction relation
$\mathcal{W}_c^{\downarrow\uparrow,\downarrow\uparrow} = (-\mathcal{U})
r^{\downarrow\uparrow}_{\downarrow\uparrow} (-\mathcal{U}) = \mathcal{U}^2
r^{\downarrow\uparrow}_{\downarrow\uparrow}$ from $\mathcal{W}_c = \mathcal{V} r \mathcal{V}$ in
the one-band Hubbard model. -/
theorem transverseWc_from_hubbard (U rTrans : ℂ) :
    (-U) * rTrans * (-U) = U ^ 2 * rTrans := by
  ring

/-- Transverse screened-interaction contraction expressed directly through `oneBandBareVertex`. -/
theorem transverseWc_from_oneBandBareVertex (U rTrans : ℂ) :
    oneBandBareVertex U spinDown spinUp spinDown spinUp * rTrans *
        oneBandBareVertex U spinDown spinUp spinDown spinUp =
      U ^ 2 * rTrans := by
  rw [oneBandBareVertex_transverse]
  exact transverseWc_from_hubbard U rTrans

/-- Longitudinal screened-interaction relation
$\mathcal{W}_c^{\sigma_1\sigma_1,\sigma_2\sigma_2} = \sum_{\sigma_a,\sigma_b}
\mathcal{V}^{\sigma_1\sigma_1}_{\sigma_a\sigma_a} r^{\sigma_a\sigma_a}_{\sigma_b\sigma_b}
\mathcal{V}^{\sigma_b\sigma_b}_{\sigma_2\sigma_2} = \mathcal{U}^2
r^{\bar{\sigma}_1\bar{\sigma}_1}_{\bar{\sigma}_2\bar{\sigma}_2}$ from Pauli exclusion of
equal-spin Hubbard vertices. -/
theorem longitudinalWc_from_hubbard (U : ℂ) (rLong : Spin → Spin → ℂ) (σ₁ σ₂ : Spin) :
    (∑ σₐ : Spin, ∑ σ_b : Spin,
      (if σₐ = spinBar σ₁ then U else 0) * rLong σₐ σ_b *
        (if σ_b = spinBar σ₂ then U else 0)) =
      U ^ 2 * rLong (spinBar σ₁) (spinBar σ₂) := by
  rcases spin_eq_up_or_down σ₁ with rfl | rfl <;>
    rcases spin_eq_up_or_down σ₂ with rfl | rfl <;>
    simp only [sum_spin, spinBar_spinUp, spinBar_spinDown, spinUp_ne_spinDown,
      spinDown_ne_spinUp, ↓reduceIte, zero_mul, mul_zero, add_zero, zero_add] <;>
    ring

/-- Longitudinal screened-interaction contraction expressed directly through
`oneBandBareVertex`. -/
theorem longitudinalWc_from_oneBandBareVertex (U : ℂ) (rLong : Spin → Spin → ℂ)
    (σ₁ σ₂ : Spin) :
    (∑ σₐ : Spin, ∑ σ_b : Spin,
      oneBandBareVertex U σ₁ σ₁ σₐ σₐ * rLong σₐ σ_b *
        oneBandBareVertex U σ_b σ_b σ₂ σ₂) =
      U ^ 2 * rLong (spinBar σ₁) (spinBar σ₂) := by
  have hswap : ∀ σ_b : Spin, (σ₂ = spinBar σ_b) ↔ (σ_b = spinBar σ₂) := fun σ_b ↦
    ⟨fun h ↦ by rw [h, spinBar_spinBar], fun h ↦ by rw [h, spinBar_spinBar]⟩
  simp only [oneBandBareVertex_longitudinal, hswap]
  exact longitudinalWc_from_hubbard U rLong σ₁ σ₂

/-- Matsubara-space magnon-phonon coupling self-energy extracted from the phonon-dressed spin-flip
vertex (`\label{najsestnew4}`). -/
noncomputable def matsubaraMagnonPhononCoupling {Q : Type*} [AddGroup Q] [Fintype Q]
    (β U : ℝ) (Gbar : Spin → ℝ) (rTrans : Q → ℤ → ℂ) (g : Spin → Q → ℂ)
    (ωP : Q → ℝ) (k : Q) (m : ℤ) : ℂ :=
  -((U : ℂ) ^ 2 / ((Fintype.card Q : ℂ) * (β : ℂ))) *
    ∑ q : Q, ∑ σ₁ : Spin, ∑ σ₂ : Spin,
      (Gbar σ₁ : ℂ) * (Gbar σ₂ : ℂ) *
        ∑' n : ℤ, rTrans (k - q) (m - n) *
          (g σ₁ q * starRingEnd ℂ (g σ₂ q) *
            adiabaticPhononPropagator (ωP q) (Complex.matsubaraBosonFreq β n))

theorem matsubaraMagnonPhononCoupling_def {Q : Type*} [AddGroup Q] [Fintype Q]
    (β U : ℝ) (Gbar : Spin → ℝ) (rTrans : Q → ℤ → ℂ) (g : Spin → Q → ℂ)
    (ωP : Q → ℝ) (k : Q) (m : ℤ) :
    matsubaraMagnonPhononCoupling β U Gbar rTrans g ωP k m =
      -((U : ℂ) ^ 2 / ((Fintype.card Q : ℂ) * (β : ℂ))) *
        ∑ q : Q, ∑ σ₁ : Spin, ∑ σ₂ : Spin,
          (Gbar σ₁ : ℂ) * (Gbar σ₂ : ℂ) *
            ∑' n : ℤ, rTrans (k - q) (m - n) *
              (g σ₁ q * starRingEnd ℂ (g σ₂ q) *
                adiabaticPhononPropagator (ωP q) (Complex.matsubaraBosonFreq β n)) :=
  (rfl)

/-- Exact decomposition of the phonon-dressed Matsubara spin-flip self-energy into the modified
local term $-\mathcal{U}'_{\mathcal{D}}$, the electronic longitudinal spin-plasmon term, and the
magnon-phonon coupling `matsubaraMagnonPhononCoupling` (`\label{najsestnew4}`). -/
theorem spinFlipSelfEnergyMatsubara_phononDressed {Q : Type*} [AddGroup Q] [Fintype Q]
    (β U : ℝ) (U'D : ℂ) (Gbar : Spin → ℝ)
    (rTrans : Q → ℤ → ℂ) (rLong : Spin → Spin → Q → ℤ → ℂ)
    (g : Spin → Q → ℂ) (ωP : Q → ℝ) (k : Q) (m : ℤ)
    (hElec : ∀ q : Q, ∀ σ₁ σ₂ : Spin,
      Summable fun n : ℤ ↦ rTrans (k - q) (m - n) * rLong (spinBar σ₁) (spinBar σ₂) q n)
    (hPh : ∀ q : Q,
      Summable fun n : ℤ ↦ rTrans (k - q) (m - n) *
        adiabaticPhononPropagator (ωP q) (Complex.matsubaraBosonFreq β n)) :
    spinFlipSelfEnergyMatsubara β U'D Gbar
        (fun q l ↦ (U : ℂ) ^ 2 * rTrans q l)
        (phononDressedWcLong
          (fun σ₁ σ₂ q l ↦ (U : ℂ) ^ 2 * rLong (spinBar σ₁) (spinBar σ₂) q l)
          g ωP β)
        k m =
      -U'D -
        ((U : ℂ) ^ 2 / ((Fintype.card Q : ℂ) * (β : ℂ))) *
          (∑ q : Q, ∑ σ₁ : Spin, ∑ σ₂ : Spin,
            (Gbar σ₁ : ℂ) * (Gbar σ₂ : ℂ) *
              ∑' n : ℤ, rTrans (k - q) (m - n) *
                ((U : ℂ) ^ 2 * rLong (spinBar σ₁) (spinBar σ₂) q n)) +
        matsubaraMagnonPhononCoupling β U Gbar rTrans g ωP k m := by
  rw [spinFlipSelfEnergyMatsubara_def, matsubaraMagnonPhononCoupling_def]
  let E : Q → Spin → Spin → ℂ := fun q σ₁ σ₂ ↦
    ∑' n : ℤ, rTrans (k - q) (m - n) * ((U : ℂ) ^ 2 * rLong (spinBar σ₁) (spinBar σ₂) q n)
  let P : Q → Spin → Spin → ℂ := fun q σ₁ σ₂ ↦
    ∑' n : ℤ, rTrans (k - q) (m - n) *
      (g σ₁ q * starRingEnd ℂ (g σ₂ q) *
        adiabaticPhononPropagator (ωP q) (Complex.matsubaraBosonFreq β n))
  have hinner : ∀ (q : Q) (σ₁ σ₂ : Spin),
      (∑' n : ℤ, ((U : ℂ) ^ 2 * rTrans (k - q) (m - n)) *
        phononDressedWcLong
          (fun s₁ s₂ q' l ↦ (U : ℂ) ^ 2 * rLong (spinBar s₁) (spinBar s₂) q' l)
          g ωP β σ₁ σ₂ q n) =
        (U : ℂ) ^ 2 * (E q σ₁ σ₂ + P q σ₁ σ₂) := by
    intro q σ₁ σ₂
    have hs₁ : Summable fun n : ℤ ↦
        rTrans (k - q) (m - n) * ((U : ℂ) ^ 2 * rLong (spinBar σ₁) (spinBar σ₂) q n) := by
      simpa only [mul_left_comm] using (hElec q σ₁ σ₂).mul_left ((U : ℂ) ^ 2)
    have hs₂ : Summable fun n : ℤ ↦
        rTrans (k - q) (m - n) *
          (g σ₁ q * starRingEnd ℂ (g σ₂ q) *
            adiabaticPhononPropagator (ωP q) (Complex.matsubaraBosonFreq β n)) := by
      simpa only [mul_left_comm, mul_assoc] using
        (hPh q).mul_left (g σ₁ q * starRingEnd ℂ (g σ₂ q))
    have hrew :
        (fun n : ℤ ↦ ((U : ℂ) ^ 2 * rTrans (k - q) (m - n)) *
          phononDressedWcLong
            (fun s₁ s₂ q' l ↦ (U : ℂ) ^ 2 * rLong (spinBar s₁) (spinBar s₂) q' l)
            g ωP β σ₁ σ₂ q n) =
          fun n : ℤ ↦ (U : ℂ) ^ 2 *
            (rTrans (k - q) (m - n) * ((U : ℂ) ^ 2 * rLong (spinBar σ₁) (spinBar σ₂) q n) +
              rTrans (k - q) (m - n) *
                (g σ₁ q * starRingEnd ℂ (g σ₂ q) *
                  adiabaticPhononPropagator (ωP q) (Complex.matsubaraBosonFreq β n))) := by
      ext n; rw [phononDressedWcLong_apply]; ring
    rw [hrew, tsum_mul_left, hs₁.tsum_add hs₂]
  have hsum :
      (∑ q : Q, ∑ σ₁ : Spin, ∑ σ₂ : Spin,
        (Gbar σ₁ : ℂ) * (Gbar σ₂ : ℂ) *
          ∑' n : ℤ, ((U : ℂ) ^ 2 * rTrans (k - q) (m - n)) *
            phononDressedWcLong
              (fun s₁ s₂ q' l ↦ (U : ℂ) ^ 2 * rLong (spinBar s₁) (spinBar s₂) q' l)
              g ωP β σ₁ σ₂ q n) =
        (U : ℂ) ^ 2 * (∑ q : Q, ∑ σ₁ : Spin, ∑ σ₂ : Spin,
            (Gbar σ₁ : ℂ) * (Gbar σ₂ : ℂ) * E q σ₁ σ₂) +
          (U : ℂ) ^ 2 * (∑ q : Q, ∑ σ₁ : Spin, ∑ σ₂ : Spin,
            (Gbar σ₁ : ℂ) * (Gbar σ₂ : ℂ) * P q σ₁ σ₂) := by
    have hpt : ∀ (q : Q) (σ₁ σ₂ : Spin),
        (Gbar σ₁ : ℂ) * (Gbar σ₂ : ℂ) *
            (∑' n : ℤ, ((U : ℂ) ^ 2 * rTrans (k - q) (m - n)) *
              phononDressedWcLong
                (fun s₁ s₂ q' l ↦ (U : ℂ) ^ 2 * rLong (spinBar s₁) (spinBar s₂) q' l)
                g ωP β σ₁ σ₂ q n) =
          (U : ℂ) ^ 2 * ((Gbar σ₁ : ℂ) * (Gbar σ₂ : ℂ) * E q σ₁ σ₂) +
            (U : ℂ) ^ 2 * ((Gbar σ₁ : ℂ) * (Gbar σ₂ : ℂ) * P q σ₁ σ₂) := fun q σ₁ σ₂ ↦ by
      rw [hinner q σ₁ σ₂]; ring
    simp only [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  change -U'D - ((Fintype.card Q : ℂ) * (β : ℂ))⁻¹ * _ =
    -U'D - ((U : ℂ) ^ 2 / ((Fintype.card Q : ℂ) * (β : ℂ))) *
        (∑ q : Q, ∑ σ₁ : Spin, ∑ σ₂ : Spin, (Gbar σ₁ : ℂ) * (Gbar σ₂ : ℂ) * E q σ₁ σ₂) +
      -((U : ℂ) ^ 2 / ((Fintype.card Q : ℂ) * (β : ℂ))) *
        (∑ q : Q, ∑ σ₁ : Spin, ∑ σ₂ : Spin, (Gbar σ₁ : ℂ) * (Gbar σ₂ : ℂ) * P q σ₁ σ₂)
  rw [hsum, div_eq_mul_inv]
  ring

/-- Spin-channel factorization of the bilinear electron-phonon vertex weighted by the real local
Green's function averages $\overline{\mathcal{G}}_\sigma$ into the squared modulus
$|\overline{\mathcal{G}}_\uparrow g^\uparrow_{\mathbf{q}} +
\overline{\mathcal{G}}_\downarrow g^\downarrow_{\mathbf{q}}|^2$ (`\label{najsestnew5}`). -/
theorem sum_spin_green_epVertex_eq_norm_sq {Q : Type*}
    (Gbar : Spin → ℝ) (g : Spin → Q → ℂ) (q : Q) :
    (∑ σ₁ : Spin, ∑ σ₂ : Spin,
      (Gbar σ₁ : ℂ) * (Gbar σ₂ : ℂ) * (g σ₁ q * starRingEnd ℂ (g σ₂ q))) =
      ((‖(Gbar spinUp : ℂ) * g spinUp q + (Gbar spinDown : ℂ) * g spinDown q‖ ^ 2 : ℝ) : ℂ) := by
  set z : ℂ := (Gbar spinUp : ℂ) * g spinUp q + (Gbar spinDown : ℂ) * g spinDown q
  have hnorm : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
  rw [hnorm]
  simp only [z, sum_spin, map_add, map_mul, Complex.conj_ofReal]
  ring

/-- Factorization of the spin sum inside `matsubaraMagnonPhononCoupling` into the coherent spin
weight $|\overline{\mathcal{G}}_\uparrow g^\uparrow_{\mathbf{q}} +
\overline{\mathcal{G}}_\downarrow g^\downarrow_{\mathbf{q}}|^2$ multiplying the propagator
Matsubara convolution. -/
theorem matsubaraMagnonPhononCoupling_spin_factorized {Q : Type*} [AddGroup Q] [Fintype Q]
    (β U : ℝ) (Gbar : Spin → ℝ) (rTrans : Q → ℤ → ℂ) (g : Spin → Q → ℂ)
    (ωP : Q → ℝ) (k : Q) (m : ℤ) :
    matsubaraMagnonPhononCoupling β U Gbar rTrans g ωP k m =
      -((U : ℂ) ^ 2 / ((Fintype.card Q : ℂ) * (β : ℂ))) *
        ∑ q : Q,
          ((‖(Gbar spinUp : ℂ) * g spinUp q +
              (Gbar spinDown : ℂ) * g spinDown q‖ ^ 2 : ℝ) : ℂ) *
            ∑' n : ℤ, rTrans (k - q) (m - n) *
              adiabaticPhononPropagator (ωP q) (Complex.matsubaraBosonFreq β n) := by
  rw [matsubaraMagnonPhononCoupling_def]
  congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  let S : ℂ := ∑' n : ℤ, rTrans (k - q) (m - n) *
    adiabaticPhononPropagator (ωP q) (Complex.matsubaraBosonFreq β n)
  have htsum : ∀ σ₁ σ₂ : Spin,
      (Gbar σ₁ : ℂ) * (Gbar σ₂ : ℂ) *
          (∑' n : ℤ, rTrans (k - q) (m - n) *
            (g σ₁ q * starRingEnd ℂ (g σ₂ q) *
              adiabaticPhononPropagator (ωP q) (Complex.matsubaraBosonFreq β n))) =
        ((Gbar σ₁ : ℂ) * (Gbar σ₂ : ℂ) * (g σ₁ q * starRingEnd ℂ (g σ₂ q))) * S := by
    intro σ₁ σ₂
    have hpull :
        (∑' n : ℤ, rTrans (k - q) (m - n) *
          (g σ₁ q * starRingEnd ℂ (g σ₂ q) *
            adiabaticPhononPropagator (ωP q) (Complex.matsubaraBosonFreq β n))) =
          (g σ₁ q * starRingEnd ℂ (g σ₂ q)) * S := by
      simp only [S, ← tsum_mul_left]
      exact tsum_congr fun n ↦ by ring
    rw [hpull]; ring
  calc
    (∑ σ₁ : Spin, ∑ σ₂ : Spin,
        (Gbar σ₁ : ℂ) * (Gbar σ₂ : ℂ) *
          ∑' n : ℤ, rTrans (k - q) (m - n) *
            (g σ₁ q * starRingEnd ℂ (g σ₂ q) *
              adiabaticPhononPropagator (ωP q) (Complex.matsubaraBosonFreq β n)))
      = ∑ σ₁ : Spin, ∑ σ₂ : Spin,
          ((Gbar σ₁ : ℂ) * (Gbar σ₂ : ℂ) * (g σ₁ q * starRingEnd ℂ (g σ₂ q))) * S := by
        refine Finset.sum_congr rfl fun σ₁ _ ↦ Finset.sum_congr rfl fun σ₂ _ ↦ htsum σ₁ σ₂
    _ = (∑ σ₁ : Spin, ∑ σ₂ : Spin,
          (Gbar σ₁ : ℂ) * (Gbar σ₂ : ℂ) * (g σ₁ q * starRingEnd ℂ (g σ₂ q))) * S := by
        simp only [← Finset.sum_mul]
    _ = ((‖(Gbar spinUp : ℂ) * g spinUp q +
            (Gbar spinDown : ℂ) * g spinDown q‖ ^ 2 : ℝ) : ℂ) * S := by
        rw [sum_spin_green_epVertex_eq_norm_sq]

/-! ### 3. Exact Matsubara Summation, Retarded Continuation, Zero-T Limit, and Goldstone Shift -/

private lemma matsubara_denom_ne_zero {β ωPq ωMkq : ℝ} (hβ : 0 < β) {m : ℤ}
    (hm : m ≠ 0 ∨ ωPq ≠ ωMkq) :
    Complex.matsubaraBosonFreq β m + (ωPq : ℂ) - (ωMkq : ℂ) ≠ 0 := by
  rcases hm with hm0 | hne
  · exact Complex.matsubaraBosonFreq_add_sub_ne_zero_of_ne_zero hβ.ne' hm0 ωPq ωMkq
  · exact Complex.matsubaraBosonFreq_add_sub_ne_zero_of_ne hβ.ne' hne m

/-- Summability over $n \in \mathbb{Z}$ of the Fock-magnon and adiabatic-phonon Matsubara
convolution (`\label{phonon}` and `\label{magnon}`) for $\beta > 0$, positive mode energies, and
non-resonant external Matsubara index $m$. -/
theorem summable_fockMagnon_adiabaticPhonon_matsubara {Q : Type*} [AddGroup Q]
    {β : ℝ} (hβ : 0 < β) {ωP ωM : Q → ℝ} {k q : Q}
    (hωP : 0 < ωP q) (hωM : 0 < ωM (k - q)) {m : ℤ}
    (hm : m ≠ 0 ∨ ωP q ≠ ωM (k - q)) :
    Summable fun n : ℤ ↦
      fockMagnonPropagator (ωM (k - q)) (Complex.matsubaraBosonFreq β (m - n)) *
        adiabaticPhononPropagator (ωP q) (Complex.matsubaraBosonFreq β n) := by
  refine (Complex.summable_matsubaraBoson_convolution hβ hωM hωP
    (matsubara_denom_ne_zero hβ hm)).congr fun n ↦ ?_
  rw [fockMagnonPropagator_apply, Complex.matsubaraBosonFreq_sub, adiabaticPhononPropagator_apply]

/-- Mode-by-mode evaluation of the normalized Matsubara convolution of `fockMagnonPropagator` and
`adiabaticPhononPropagator` in terms of `Complex.twoPoleKernel`. -/
theorem tsum_fockMagnon_adiabaticPhonon_matsubara {Q : Type*} [AddGroup Q]
    {β : ℝ} (hβ : 0 < β) {ωP ωM : Q → ℝ} {k q : Q}
    (hωP : 0 < ωP q) (hωM : 0 < ωM (k - q)) {m : ℤ}
    (hm : m ≠ 0 ∨ ωP q ≠ ωM (k - q)) :
    -(β : ℂ)⁻¹ *
        (∑' n : ℤ,
          fockMagnonPropagator (ωM (k - q)) (Complex.matsubaraBosonFreq β (m - n)) *
            adiabaticPhononPropagator (ωP q) (Complex.matsubaraBosonFreq β n)) =
      Complex.twoPoleKernel
        (Real.boseDistribution β (ωP q) - Real.boseDistribution β (ωM (k - q)))
        (1 + Real.boseDistribution β (ωP q) + Real.boseDistribution β (ωM (k - q)))
        (ωM (k - q) - ωP q)
        (ωM (k - q) + ωP q)
        (Complex.matsubaraBosonFreq β m) := by
  have htsum :=
    Complex.tsum_matsubaraBoson_convolution hβ hωM hωP (matsubara_denom_ne_zero hβ hm)
  have heq :
      (∑' n : ℤ,
        fockMagnonPropagator (ωM (k - q)) (Complex.matsubaraBosonFreq β (m - n)) *
          adiabaticPhononPropagator (ωP q) (Complex.matsubaraBosonFreq β n)) =
        ∑' n : ℤ,
          (Complex.matsubaraBosonFreq β m - Complex.matsubaraBosonFreq β n - (ωM (k - q) : ℂ))⁻¹ *
            ((2 * (ωP q : ℂ)) / (Complex.matsubaraBosonFreq β n ^ 2 - (ωP q : ℂ) ^ 2)) :=
    tsum_congr fun n ↦ by
      rw [fockMagnonPropagator_apply, Complex.matsubaraBosonFreq_sub,
        adiabaticPhononPropagator_apply]
  rw [heq, htsum, Complex.twoPoleKernel_apply]
  push_cast
  have hd₁ :
      Complex.matsubaraBosonFreq β m - ((ωM (k - q) : ℂ) - (ωP q : ℂ)) =
        Complex.matsubaraBosonFreq β m + (ωP q : ℂ) - (ωM (k - q) : ℂ) := by ring
  have hd₂ :
      Complex.matsubaraBosonFreq β m - ((ωM (k - q) : ℂ) + (ωP q : ℂ)) =
        Complex.matsubaraBosonFreq β m - (ωP q : ℂ) - (ωM (k - q) : ℂ) := by ring
  rw [hd₁, hd₂]

/-- Exact evaluation of `matsubaraMagnonPhononCoupling` over $\mathbb{Z}$ when the transverse spin
susceptibility is the bare Fock magnon propagator `\label{magnon}`, yielding a Brillouin-zone sum
of two-pole meromorphic kernels with Bose-Einstein absorption and emission weights. -/
theorem matsubaraMagnonPhononCoupling_eq_sum_twoPoleKernel
    {Q : Type*} [AddGroup Q] [Fintype Q]
    {β : ℝ} (hβ : 0 < β) (U : ℝ) (Gbar : Spin → ℝ) (g : Spin → Q → ℂ)
    {ωP ωM : Q → ℝ} (hωP : ∀ q, 0 < ωP q) (hωM : ∀ q, 0 < ωM q)
    (k : Q) {m : ℤ} (hm : m ≠ 0 ∨ ∀ q, ωP q ≠ ωM (k - q)) :
    matsubaraMagnonPhononCoupling β U Gbar
        (fun q l ↦ fockMagnonPropagator (ωM q) (Complex.matsubaraBosonFreq β l))
        g ωP k m =
      ((U : ℂ) ^ 2 / (Fintype.card Q : ℂ)) *
        ∑ q : Q,
          ((‖(Gbar spinUp : ℂ) * g spinUp q +
              (Gbar spinDown : ℂ) * g spinDown q‖ ^ 2 : ℝ) : ℂ) *
            Complex.twoPoleKernel
              (Real.boseDistribution β (ωP q) - Real.boseDistribution β (ωM (k - q)))
              (1 + Real.boseDistribution β (ωP q) + Real.boseDistribution β (ωM (k - q)))
              (ωM (k - q) - ωP q)
              (ωM (k - q) + ωP q)
              (Complex.matsubaraBosonFreq β m) := by
  rw [matsubaraMagnonPhononCoupling_spin_factorized]
  have hpref :
      -((U : ℂ) ^ 2 / ((Fintype.card Q : ℂ) * (β : ℂ))) =
        ((U : ℂ) ^ 2 / (Fintype.card Q : ℂ)) * (-(β : ℂ)⁻¹) := by
    rw [← div_div, div_eq_mul_inv]; ring
  rw [hpref, mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hmq : m ≠ 0 ∨ ωP q ≠ ωM (k - q) := hm.imp id fun hall ↦ hall q
  rw [← mul_left_comm, tsum_fockMagnon_adiabaticPhonon_matsubara hβ (hωP q) (hωM (k - q)) hmq]

/-- Evaluating the Matsubara `Complex.twoPoleKernel` at the retarded upper-half-plane frequency
$z = \omega + i\eta$ yields `retardedMagnonPhononKernel` (`\label{najsestnew5}`). -/
theorem twoPoleKernel_at_retarded_eq_retardedMagnonPhononKernel (β ωP ωM ω η : ℝ) :
    Complex.twoPoleKernel
        (Real.boseDistribution β ωP - Real.boseDistribution β ωM)
        (1 + Real.boseDistribution β ωP + Real.boseDistribution β ωM)
        (ωM - ωP) (ωM + ωP)
        ((ω : ℂ) + Complex.I * (η : ℂ)) =
      retardedMagnonPhononKernel β ωP ωM ω η := by
  rw [Complex.twoPoleKernel_apply, retardedMagnonPhononKernel_def]
  push_cast
  have hd₁ :
      (ω : ℂ) + Complex.I * (η : ℂ) - ((ωM : ℂ) - (ωP : ℂ)) =
        (ω : ℂ) + (ωP : ℂ) - (ωM : ℂ) + Complex.I * (η : ℂ) := by ring
  have hd₂ :
      (ω : ℂ) + Complex.I * (η : ℂ) - ((ωM : ℂ) + (ωP : ℂ)) =
        (ω : ℂ) - (ωP : ℂ) - (ωM : ℂ) + Complex.I * (η : ℂ) := by ring
  rw [hd₁, hd₂]

/-- Unique Baym-Mermin upper-half-plane continuation per momentum mode $q$: any `twoPoleKernel`
with poles at $\omega^{\mathrm{M}}_{\mathbf{k} - \mathbf{q}} \mp \omega^{\mathrm{P}}_{\mathbf{q}}$
matching the exact Matsubara convolution at all positive bosonic Matsubara frequencies $m \ge 1$
must evaluate at $z = \omega + i\eta$ ($\eta > 0$) to `retardedMagnonPhononKernel`. -/
theorem retardedMagnonPhononKernel_unique_of_eq_matsubara
    {Q : Type*} [AddGroup Q] {β : ℝ} (hβ : 0 < β)
    {ωP ωM : Q → ℝ} {k q : Q} (hωP : 0 < ωP q) (hωM : 0 < ωM (k - q)) {A₁ A₂ : ℝ}
    (hm : ∀ m : ℤ, 1 ≤ m →
      Complex.twoPoleKernel A₁ A₂ (ωM (k - q) - ωP q) (ωM (k - q) + ωP q)
          (Complex.matsubaraBosonFreq β m) =
        -(β : ℂ)⁻¹ *
          ∑' n : ℤ,
            fockMagnonPropagator (ωM (k - q)) (Complex.matsubaraBosonFreq β (m - n)) *
              adiabaticPhononPropagator (ωP q) (Complex.matsubaraBosonFreq β n))
    (ω : ℝ) {η : ℝ} (hη : 0 < η) :
    Complex.twoPoleKernel A₁ A₂ (ωM (k - q) - ωP q) (ωM (k - q) + ωP q)
        ((ω : ℂ) + Complex.I * (η : ℂ)) =
      retardedMagnonPhononKernel β (ωP q) (ωM (k - q)) ω η := by
  have hE : ωM (k - q) - ωP q ≠ ωM (k - q) + ωP q := by linarith
  have hm' : ∀ m : ℤ, 1 ≤ m →
      Complex.twoPoleKernel A₁ A₂ (ωM (k - q) - ωP q) (ωM (k - q) + ωP q)
          (Complex.matsubaraBosonFreq β m) =
        Complex.twoPoleKernel
          (Real.boseDistribution β (ωP q) - Real.boseDistribution β (ωM (k - q)))
          (1 + Real.boseDistribution β (ωP q) + Real.boseDistribution β (ωM (k - q)))
          (ωM (k - q) - ωP q) (ωM (k - q) + ωP q)
          (Complex.matsubaraBosonFreq β m) := fun m hm1 ↦ by
    have hm0 : m ≠ 0 := by omega
    rw [hm m hm1, tsum_fockMagnon_adiabaticPhonon_matsubara hβ hωP hωM (Or.inl hm0)]
  rw [Complex.twoPoleKernel_retarded_eq_of_eq_on_matsubaraBosonFreq hβ hE hm' ω hη,
    twoPoleKernel_at_retarded_eq_retardedMagnonPhononKernel]

/-- On a finite Brillouin-zone grid `Q` equipped with counting measure `Measure.count` and
normalization `Fintype.card Q`, `retardedMagnonPhononCoupling` reduces to the discrete finite-grid
sum obtained by continuing `matsubaraMagnonPhononCoupling` (`\label{najsestnew5}`). -/
theorem retardedMagnonPhononCoupling_count_eq_sum
    {Q : Type*} [AddGroup Q] [Fintype Q] [MeasurableSpace Q] [MeasurableSingletonClass Q]
    (U β : ℝ) (Gbar : Spin → ℝ) (g : Spin → Q → ℂ)
    (ωP ωM : Q → ℝ) (k : Q) (ω η : ℝ) :
    retardedMagnonPhononCoupling Measure.count (Fintype.card Q) U β Gbar g ωP ωM k ω η =
      ((U : ℂ) ^ 2 / (Fintype.card Q : ℂ)) *
        ∑ q : Q,
          ((‖(Gbar spinUp : ℂ) * g spinUp q +
              (Gbar spinDown : ℂ) * g spinDown q‖ ^ 2 : ℝ) : ℂ) *
            retardedMagnonPhononKernel β (ωP q) (ωM (k - q)) ω η := by
  rw [retardedMagnonPhononCoupling_def, Complex.ofReal_natCast, MeasureTheory.integral_count]

/-- On a continuous Brillouin-zone measure space `(Q, volume)` of volume `ΩBZ`,
`retardedMagnonPhononCoupling` gives the exact continuum Brillouin-zone integral
(`\label{najsestnew5}`). -/
theorem retardedMagnonPhononCoupling_volume_eq
    {Q : Type*} [AddGroup Q] [MeasureSpace Q]
    (ΩBZ U β : ℝ) (Gbar : Spin → ℝ) (g : Spin → Q → ℂ)
    (ωP ωM : Q → ℝ) (k : Q) (ω η : ℝ) :
    retardedMagnonPhononCoupling volume ΩBZ U β Gbar g ωP ωM k ω η =
      ((U : ℂ) ^ 2 / (ΩBZ : ℂ)) *
        ∫ q : Q,
          ((‖(Gbar spinUp : ℂ) * g spinUp q +
              (Gbar spinDown : ℂ) * g spinDown q‖ ^ 2 : ℝ) : ℂ) *
            (((Real.boseDistribution β (ωP q) -
                  Real.boseDistribution β (ωM (k - q)) : ℝ) : ℂ) /
                ((ω : ℂ) + (ωP q : ℂ) - (ωM (k - q) : ℂ) + Complex.I * (η : ℂ)) +
              ((1 + Real.boseDistribution β (ωP q) +
                  Real.boseDistribution β (ωM (k - q)) : ℝ) : ℂ) /
                ((ω : ℂ) - (ωP q : ℂ) - (ωM (k - q) : ℂ) + Complex.I * (η : ℂ))) := by
  simp only [retardedMagnonPhononCoupling_def, retardedMagnonPhononKernel_def]

/-- Zero-temperature retarded pure phonon-emission kernel
$(\omega - \omega^{\mathrm{P}} - \omega^{\mathrm{M}} + i\eta)^{-1}$ surviving as $T \to 0$
($\beta \to +\infty$). -/
noncomputable def zeroTempEmissionKernel (ωP ωM ω η : ℝ) : ℂ :=
  ((ω : ℂ) - (ωP : ℂ) - (ωM : ℂ) + Complex.I * (η : ℂ))⁻¹

theorem zeroTempEmissionKernel_def (ωP ωM ω η : ℝ) :
    zeroTempEmissionKernel ωP ωM ω η =
      ((ω : ℂ) - (ωP : ℂ) - (ωM : ℂ) + Complex.I * (η : ℂ))⁻¹ :=
  (rfl)

@[simp]
theorem zeroTempEmissionKernel_apply (ωP ωM ω η : ℝ) :
    zeroTempEmissionKernel ωP ωM ω η =
      ((ω : ℂ) - (ωP : ℂ) - (ωM : ℂ) + Complex.I * (η : ℂ))⁻¹ :=
  (rfl)

/-- For $\eta > 0$, `zeroTempEmissionKernel` is strictly nonzero. -/
theorem zeroTempEmissionKernel_ne_zero (ωP ωM ω : ℝ) {η : ℝ} (hη : 0 < η) :
    zeroTempEmissionKernel ωP ωM ω η ≠ 0 := by
  rw [zeroTempEmissionKernel_apply]
  refine inv_ne_zero fun h0 ↦ ?_
  have him := congrArg Complex.im h0
  simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.zero_im] at him
  linarith

/-- Zero-temperature limit ($T \to 0 \iff \beta \to +\infty$): for $\omega^{\mathrm{P}} > 0$ and
$\omega^{\mathrm{M}} > 0$, the phonon-absorption term in `retardedMagnonPhononKernel` vanishes
and the full kernel converges to `zeroTempEmissionKernel`. -/
theorem tendsto_retardedMagnonPhononKernel_atTop
    {ωP ωM : ℝ} (hωP : 0 < ωP) (hωM : 0 < ωM) (ω η : ℝ) :
    Tendsto (fun β ↦ retardedMagnonPhononKernel β ωP ωM ω η) atTop
      (nhds (zeroTempEmissionKernel ωP ωM ω η)) := by
  have hbP := Real.tendsto_boseDistribution_atTop hωP
  have hbM := Real.tendsto_boseDistribution_atTop hωM
  have hsub : Tendsto (fun β ↦ Real.boseDistribution β ωP - Real.boseDistribution β ωM)
      atTop (nhds 0) := by
    rw [← sub_self (0 : ℝ)]; exact hbP.sub hbM
  have hadd : Tendsto (fun β ↦ 1 + Real.boseDistribution β ωP + Real.boseDistribution β ωM)
      atTop (nhds 1) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).add hbP).add hbM
    rwa [add_zero, add_zero] at h
  have hnum₁ :
      Tendsto (fun β ↦ ((Real.boseDistribution β ωP - Real.boseDistribution β ωM : ℝ) : ℂ))
        atTop (nhds 0) := by
    have h := (Complex.continuous_ofReal.tendsto 0).comp hsub
    rwa [Complex.ofReal_zero] at h
  have hnum₂ :
      Tendsto (fun β ↦ ((1 + Real.boseDistribution β ωP + Real.boseDistribution β ωM : ℝ) : ℂ))
        atTop (nhds 1) := by
    have h := (Complex.continuous_ofReal.tendsto 1).comp hadd
    rwa [Complex.ofReal_one] at h
  set D₁ : ℂ := (ω : ℂ) + (ωP : ℂ) - (ωM : ℂ) + Complex.I * (η : ℂ)
  set D₂ : ℂ := (ω : ℂ) - (ωP : ℂ) - (ωM : ℂ) + Complex.I * (η : ℂ)
  have hcomb := (hnum₁.div_const D₁).add (hnum₂.div_const D₂)
  rw [zero_div, zero_add, one_div, ← zeroTempEmissionKernel_apply] at hcomb
  exact hcomb.congr fun β ↦ (retardedMagnonPhononKernel_def β ωP ωM ω η).symm

/-- Retarded Fock magnon propagator ${r^r}^{\downarrow\uparrow}_{\downarrow\uparrow}(\mathbf{k},
\omega) = (\omega - \omega^{\mathrm{M}}_{\mathbf{k}} + i\eta)^{-1}$ obtained by analytically
continuing `\label{magnon}` via $i\omega_m \to \omega + i\eta$. -/
noncomputable def retardedFockMagnon (ωM ω η : ℝ) : ℂ :=
  fockMagnonPropagator ωM ((ω : ℂ) + Complex.I * (η : ℂ))

theorem retardedFockMagnon_def (ωM ω η : ℝ) :
    retardedFockMagnon ωM ω η = fockMagnonPropagator ωM ((ω : ℂ) + Complex.I * (η : ℂ)) :=
  (rfl)

@[simp]
theorem retardedFockMagnon_apply (ωM ω η : ℝ) :
    retardedFockMagnon ωM ω η = ((ω : ℂ) + Complex.I * (η : ℂ) - (ωM : ℂ))⁻¹ := by
  rw [retardedFockMagnon_def, fockMagnonPropagator_apply]

/-- Retarded Dyson-renormalized magnon propagator
${\mathcal{R}^r}^{\downarrow\uparrow}_{\downarrow\uparrow}(\mathbf{k}, \omega)$ obtained by
analytically continuing `\label{eqgreatnew2}`. -/
noncomputable def retardedRenormMagnon (ωM : ℝ) (Δr : ℂ) (ω η : ℝ) : ℂ :=
  renormSusceptRatio (retardedFockMagnon ωM ω η) Δr

theorem retardedRenormMagnon_def (ωM : ℝ) (Δr : ℂ) (ω η : ℝ) :
    retardedRenormMagnon ωM Δr ω η = renormSusceptRatio (retardedFockMagnon ωM ω η) Δr :=
  (rfl)

@[simp]
theorem retardedRenormMagnon_apply (ωM : ℝ) (Δr : ℂ) (ω η : ℝ) :
    retardedRenormMagnon ωM Δr ω η =
      retardedFockMagnon ωM ω η / (1 - retardedFockMagnon ωM ω η * Δr) := by
  rw [retardedRenormMagnon_def, renormSusceptRatio_apply]

/-- For positive broadening $\eta > 0$, the retarded Fock magnon denominator
$\omega - \omega^{\mathrm{M}} + i\eta$ has strictly positive imaginary part and never vanishes. -/
theorem retardedFockMagnon_denom_ne_zero (ωM ω : ℝ) {η : ℝ} (hη : 0 < η) :
    (ω : ℂ) - (ωM : ℂ) + Complex.I * (η : ℂ) ≠ 0 := by
  intro h0
  have him := congrArg Complex.im h0
  simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.zero_im] at him
  linarith

/-- Dyson inversion identity expressing `retardedRenormMagnon` as
$(\omega - \omega^{\mathrm{M}} + i\eta - \Delta^r)^{-1}$ whenever the bare retarded Fock
denominator is nonzero. -/
theorem retardedRenormMagnon_eq_inv {ωM ω η : ℝ} (Δr : ℂ)
    (hne : (ω : ℂ) - (ωM : ℂ) + Complex.I * (η : ℂ) ≠ 0) :
    retardedRenormMagnon ωM Δr ω η =
      ((ω : ℂ) - (ωM : ℂ) + Complex.I * (η : ℂ) - Δr)⁻¹ := by
  set D : ℂ := (ω : ℂ) - (ωM : ℂ) + Complex.I * (η : ℂ)
  have hD : (ω : ℂ) + Complex.I * (η : ℂ) - (ωM : ℂ) = D := by simp only [D]; ring
  have hinv_ne : D⁻¹ ≠ 0 := inv_ne_zero hne
  have hden : 1 - D⁻¹ * Δr = D⁻¹ * (D - Δr) := by rw [mul_sub, inv_mul_cancel₀ hne]
  rw [retardedRenormMagnon_apply, retardedFockMagnon_apply, hD, hden, div_mul_eq_div_div,
    div_self hinv_ne, one_div]

/-- For $\eta > 0$, `retardedRenormMagnon` unconditionally equals
$(\omega - \omega^{\mathrm{M}} + i\eta - \Delta^r)^{-1}$. -/
theorem retardedRenormMagnon_eq_inv_of_pos (ωM : ℝ) (Δr : ℂ) (ω : ℝ) {η : ℝ} (hη : 0 < η) :
    retardedRenormMagnon ωM Δr ω η =
      ((ω : ℂ) - (ωM : ℂ) + Complex.I * (η : ℂ) - Δr)⁻¹ :=
  retardedRenormMagnon_eq_inv Δr (retardedFockMagnon_denom_ne_zero ωM ω hη)

/-- Goldstone-shifted retarded magnon-phonon self-energy
$\Delta^r_{\mathrm{MP}}(\mathbf{k}, \omega) - \mathrm{Re}\,\Delta^r_{\mathrm{MP}}(\mathbf{0}, 0)$,
implementing the Goldstone criterion $\mathcal{U}'_{\mathcal{D}} =
\mathrm{Re}\,\Delta^r_{\mathrm{MP}}(\mathbf{0}, 0)$ so the renormalized acoustic magnon remains
gapless as $\mathbf{k} \to \mathbf{0}$. -/
def goldstoneShiftedSelfEnergy {Q : Type*} [Zero Q]
    (ΔMP : Q → ℝ → ℝ → ℂ) (k : Q) (ω η : ℝ) : ℂ :=
  ΔMP k ω η - ((ΔMP 0 0 η).re : ℂ)

theorem goldstoneShiftedSelfEnergy_def {Q : Type*} [Zero Q]
    (ΔMP : Q → ℝ → ℝ → ℂ) (k : Q) (ω η : ℝ) :
    goldstoneShiftedSelfEnergy ΔMP k ω η = ΔMP k ω η - ((ΔMP 0 0 η).re : ℂ) :=
  (rfl)

@[simp]
theorem goldstoneShiftedSelfEnergy_apply {Q : Type*} [Zero Q]
    (ΔMP : Q → ℝ → ℝ → ℂ) (k : Q) (ω η : ℝ) :
    goldstoneShiftedSelfEnergy ΔMP k ω η = ΔMP k ω η - ((ΔMP 0 0 η).re : ℂ) :=
  (rfl)

/-- At $(\mathbf{k} = \mathbf{0}, \omega = 0)$, the real part of `goldstoneShiftedSelfEnergy`
vanishes identically. -/
theorem goldstoneShiftedSelfEnergy_zero_re {Q : Type*} [Zero Q]
    (ΔMP : Q → ℝ → ℝ → ℂ) (η : ℝ) :
    (goldstoneShiftedSelfEnergy ΔMP 0 0 η).re = 0 := by
  simp [goldstoneShiftedSelfEnergy_apply]

/-- When the Fock magnon mode is gapless at the zone center ($\omega^{\mathrm{M}}_{\mathbf{0}} =
0$) and $\eta > 0$, the inverse Goldstone-shifted renormalized magnon propagator at $(\mathbf{k} =
\mathbf{0}, \omega = 0)$ is purely imaginary and equals
$i(\eta - \mathrm{Im}\,\Delta^r_{\mathrm{MP}}(\mathbf{0}, 0))$. -/
theorem inv_retardedRenormMagnon_goldstone_at_zero {Q : Type*} [Zero Q]
    {ωM : Q → ℝ} (hωM0 : ωM 0 = 0) (ΔMP : Q → ℝ → ℝ → ℂ) {η : ℝ} (hη : 0 < η) :
    (retardedRenormMagnon (ωM 0) (goldstoneShiftedSelfEnergy ΔMP 0 0 η) 0 η)⁻¹ =
      Complex.I * ((η - (ΔMP 0 0 η).im : ℝ) : ℂ) := by
  rw [retardedRenormMagnon_eq_inv_of_pos (ωM 0) _ 0 hη, inv_inv, hωM0,
    goldstoneShiftedSelfEnergy_apply]
  apply Complex.ext <;> simp

/-- Goldstone-criterion restoration: when $\omega^{\mathrm{M}}_{\mathbf{0}} = 0$ and $\eta > 0$,
the real part of the inverse renormalized magnon propagator at $(\mathbf{k} = \mathbf{0},
\omega = 0)$ vanishes identically. -/
theorem inv_retardedRenormMagnon_goldstone_zero_re {Q : Type*} [Zero Q]
    {ωM : Q → ℝ} (hωM0 : ωM 0 = 0) (ΔMP : Q → ℝ → ℝ → ℂ) {η : ℝ} (hη : 0 < η) :
    ((retardedRenormMagnon (ωM 0) (goldstoneShiftedSelfEnergy ΔMP 0 0 η) 0 η)⁻¹).re = 0 := by
  rw [inv_retardedRenormMagnon_goldstone_at_zero hωM0 ΔMP hη]
  simp

/-- Under causal retarded damping $\mathrm{Im}\,\Delta^r_{\mathrm{MP}}(\mathbf{0}, 0) \le 0$ and
$\eta > 0$, the Goldstone-shifted renormalized magnon propagator at $(\mathbf{0}, 0)$ for a
gapless Fock mode $\omega^{\mathrm{M}}_{\mathbf{0}} = 0$ is strictly nonzero and purely imaginary.
-/
theorem retardedRenormMagnon_goldstone_ne_zero_and_re_zero {Q : Type*} [Zero Q]
    {ωM : Q → ℝ} (hωM0 : ωM 0 = 0) {ΔMP : Q → ℝ → ℝ → ℂ} {η : ℝ} (hη : 0 < η)
    (hdamp : (ΔMP 0 0 η).im ≤ 0) :
    retardedRenormMagnon (ωM 0) (goldstoneShiftedSelfEnergy ΔMP 0 0 η) 0 η ≠ 0 ∧
      (retardedRenormMagnon (ωM 0) (goldstoneShiftedSelfEnergy ΔMP 0 0 η) 0 η).re = 0 := by
  have hinv := inv_retardedRenormMagnon_goldstone_at_zero hωM0 ΔMP hη
  have hpos : 0 < η - (ΔMP 0 0 η).im := by linarith
  have hrhs_ne : Complex.I * ((η - (ΔMP 0 0 η).im : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne')
  have hprop_eq :
      retardedRenormMagnon (ωM 0) (goldstoneShiftedSelfEnergy ΔMP 0 0 η) 0 η =
        (Complex.I * ((η - (ΔMP 0 0 η).im : ℝ) : ℂ))⁻¹ := by
    rw [← inv_inv (retardedRenormMagnon (ωM 0) (goldstoneShiftedSelfEnergy ΔMP 0 0 η) 0 η), hinv]
  refine ⟨by rw [hprop_eq]; exact inv_ne_zero hrhs_ne, ?_⟩
  rw [hprop_eq, mul_inv, Complex.inv_I, neg_mul, ← Complex.ofReal_inv]
  simp

end Papers.arxiv_2111_00908
