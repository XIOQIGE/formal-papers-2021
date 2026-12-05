module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tohru Koma, "Bose-Einstein Condensation for
   Lattice Bosons", arXiv:2106.00863 (v1), https://arxiv.org/abs/2106.00863. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00863.Defs
public import PaperLib.Analysis.Spectral.GroundStatePerturbation.Basic
public import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Momentum Fourier Modes, Dispersion, Complete BEC State, and Model Hamiltonians

Formalizes the Fourier-transformed bosonic operators $\hat{a}_k$ and $\hat{a}_k^\dagger$, the
inverse Fourier expansion, the tight-binding dispersion relation
$\mathcal{E}_k = \sum_{i=1}^d (1 - \cos k^{(i)})$, the complete Bose–Einstein condensation state
$\Phi_{\mathrm{BEC}}^{(N)} = (N!)^{-1/2} (\hat{a}_0^\dagger)^N |0\rangle$, the fixed-particle
constraint $\sum_x n_x \Psi = N \Psi$, and the nearest-neighbor Hamiltonian $H_g^{(N)}$ on both the
Fock core and the $N$-boson Hilbert sector from Tohru Koma,
*Bose-Einstein Condensation for Lattice Bosons* (`arXiv:2106.00863v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_00863.aMom`, `Papers.arxiv_2106_00863.aMomDag`,
  `Papers.arxiv_2106_00863.aSite_eq_sum_aMom`,
  `Papers.arxiv_2106_00863.aSiteDag_eq_sum_aMomDag`:
  Fourier-transformed momentum annihilation/creation operators and inverse Fourier expansion.
* `Papers.arxiv_2106_00863.momentumAngle`, `Papers.arxiv_2106_00863.dispersion`,
  `Papers.arxiv_2106_00863.dispersion_pos_iff_ne_zero`: discrete momentum angles, tight-binding
  dispersion $\mathcal{E}_k$, and strict positivity for $k \ne 0$.
* `Papers.arxiv_2106_00863.vacuumCore`, `Papers.arxiv_2106_00863.phiBECFock`,
  `Papers.arxiv_2106_00863.phiBECSector`, `Papers.arxiv_2106_00863.sectorToCore_phiBECSector`:
  Fock vacuum and complete BEC state on `FockCore` and `BosonSector`.
* `Papers.arxiv_2106_00863.totalNumberOp_eq_smul_iff_mem_range_sectorToCore`: equivalence between
  $\sum_{x \in \Lambda} n_x \Psi = N \Psi$ and membership in `BosonSector d L N`.
* `Papers.arxiv_2106_00863.kineticHamiltonianFock`,
  `Papers.arxiv_2106_00863.interactionSummandFock`,
  `Papers.arxiv_2106_00863.interactionHamiltonianFock`,
  `Papers.arxiv_2106_00863.hamiltonianFock`,
  `Papers.arxiv_2106_00863.kineticHamiltonianSector`,
  `Papers.arxiv_2106_00863.interactionHamiltonianSector`,
  `Papers.arxiv_2106_00863.hamiltonianSector`,
  `Papers.arxiv_2106_00863.modeNumberSector`:
  model Hamiltonians and momentum occupation operators on `FockCore` and `BosonSector`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2106.00863v1`),
`` (`main.tex:90–130`), including `` (`main.tex:90–94`),
the total particle constraint (`main.tex:102`), the Fourier transform and ``
(`main.tex:104–112`), the dispersion relation (`main.tex:118–120`), and the complete BEC state
(`main.tex:123–126`).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for the factor-of-$2$ dispersion
prefactor note on `main.tex:114–120` (`L ≥ 3`) and the $(N - 1)$ particle-number note on
`main.tex:235–239`.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_00863

open Complex SymmetricFock
open scoped BigOperators ComplexConjugate InnerProductSpace

/-! ### 1. Momentum Fourier Operators and Tight-Binding Dispersion -/

/-- Fourier-transformed annihilation operator
$\hat{a}_k := |\Lambda|^{-1/2} \sum_{x \in \Lambda} e^{-i k \cdot x} a_x$. -/
def aMom (d L : ℕ) [NeZero L] (k : LatticeSite d L) : Module.End ℂ (FockCore d L) :=
  (((Real.sqrt (Fintype.card (LatticeSite d L)) : ℝ) : ℂ)⁻¹) •
    ∑ x : LatticeSite d L, star (ZMod.piAddChar L k x) • aSite d L x

theorem aMom_def (d L : ℕ) [NeZero L] (k : LatticeSite d L) :
    aMom d L k =
      (((Real.sqrt (Fintype.card (LatticeSite d L)) : ℝ) : ℂ)⁻¹) •
        ∑ x : LatticeSite d L, star (ZMod.piAddChar L k x) • aSite d L x := by rfl

/-- Fourier-transformed creation operator
$\hat{a}_k^\dagger := |\Lambda|^{-1/2} \sum_{x \in \Lambda} e^{i k \cdot x} a_x^\dagger$. -/
def aMomDag (d L : ℕ) [NeZero L] (k : LatticeSite d L) : Module.End ℂ (FockCore d L) :=
  (((Real.sqrt (Fintype.card (LatticeSite d L)) : ℝ) : ℂ)⁻¹) •
    ∑ x : LatticeSite d L, (ZMod.piAddChar L k x) • aSiteDag d L x

theorem aMomDag_def (d L : ℕ) [NeZero L] (k : LatticeSite d L) :
    aMomDag d L k =
      (((Real.sqrt (Fintype.card (LatticeSite d L)) : ℝ) : ℂ)⁻¹) •
        ∑ x : LatticeSite d L, (ZMod.piAddChar L k x) • aSiteDag d L x := by rfl

/-- Identification of the Fourier annihilation operator `aMom d L k` with `annihilCore` along the
plane-wave basis state `momBasisVec d L k`. -/
theorem aMom_eq_annihilCore (d L : ℕ) [NeZero L] (k : LatticeSite d L) :
    aMom d L k = annihilCore (momBasisVec d L k) := by
  conv_rhs => rw [singleBoson_eq_sum_siteBasisVec (momBasisVec d L k)]
  rw [annihilCore_sum, aMom_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [annihilCore_smul, momBasisVec_apply, ZMod.piAddChar_symm L x k, map_mul, map_inv₀,
    Complex.conj_ofReal, RCLike.star_def, smul_smul, aSite_def]

/-- Identification of the Fourier creation operator `aMomDag d L k` with `createCore` along the
plane-wave basis state `momBasisVec d L k`. -/
theorem aMomDag_eq_createCore (d L : ℕ) [NeZero L] (k : LatticeSite d L) :
    aMomDag d L k = createCore (momBasisVec d L k) := by
  conv_rhs => rw [singleBoson_eq_sum_siteBasisVec (momBasisVec d L k)]
  rw [createCore_sum, aMomDag_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [createCore_smul, momBasisVec_apply, ZMod.piAddChar_symm L x k, smul_smul, aSiteDag_def]

theorem inner_aMomDag_left (d L : ℕ) [NeZero L] (k : LatticeSite d L) (Ψ Φ : FockCore d L) :
    ⟪aMomDag d L k Ψ, Φ⟫_ℂ = ⟪Ψ, aMom d L k Φ⟫_ℂ := by
  rw [aMomDag_eq_createCore, aMom_eq_annihilCore]
  exact inner_createCore_left (momBasisVec d L k) Ψ Φ

theorem commutator_aMom_aMomDag (d L : ℕ) [NeZero L] (k q : LatticeSite d L) :
    ⁅aMom d L k, aMomDag d L q⁆ = if k = q then 1 else 0 := by
  rw [Ring.lie_def, aMom_eq_annihilCore, aMomDag_eq_createCore, annihilCore_mul_createCore_sub,
    inner_momBasisVec]
  split_ifs <;> simp

private lemma repr_piFourierBasis_siteBasisVec {d L : ℕ} [NeZero L] (x k : LatticeSite d L) :
    (ZMod.piFourierBasis (Fin d) L).repr (siteBasisVec d L x) k =
      ((Real.sqrt (Fintype.card (LatticeSite d L)) : ℝ) : ℂ)⁻¹ *
        star (ZMod.piAddChar L k x) := by
  rw [OrthonormalBasis.repr_apply_apply, siteBasisVec_def, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_right, one_mul, ZMod.piFourierBasis_apply, map_mul, map_inv₀,
    Complex.conj_ofReal, ZMod.piAddChar_symm L x k, RCLike.star_def]

/-- Inverse Fourier expansion $a_x = |\Lambda|^{-1/2} \sum_k e^{i k \cdot x} \hat{a}_k$. -/
theorem aSite_eq_sum_aMom (d L : ℕ) [NeZero L] (x : LatticeSite d L) :
    aSite d L x =
      (((Real.sqrt (Fintype.card (LatticeSite d L)) : ℝ) : ℂ)⁻¹) •
        ∑ k : LatticeSite d L, (ZMod.piAddChar L k x) • aMom d L k := by
  have hexp := (ZMod.piFourierBasis (Fin d) L).sum_repr (siteBasisVec d L x)
  rw [aSite_def, ← hexp, annihilCore_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [annihilCore_smul, repr_piFourierBasis_siteBasisVec x k, map_mul, map_inv₀,
    Complex.conj_ofReal, RCLike.star_def, starRingEnd_self_apply, smul_smul, aMom_eq_annihilCore,
    momBasisVec_def]

/-- Inverse Fourier expansion
$a_x^\dagger = |\Lambda|^{-1/2} \sum_k e^{-i k \cdot x} \hat{a}_k^\dagger$. -/
theorem aSiteDag_eq_sum_aMomDag (d L : ℕ) [NeZero L] (x : LatticeSite d L) :
    aSiteDag d L x =
      (((Real.sqrt (Fintype.card (LatticeSite d L)) : ℝ) : ℂ)⁻¹) •
        ∑ k : LatticeSite d L, star (ZMod.piAddChar L k x) • aMomDag d L k := by
  have hexp := (ZMod.piFourierBasis (Fin d) L).sum_repr (siteBasisVec d L x)
  rw [aSiteDag_def, ← hexp, createCore_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [createCore_smul, repr_piFourierBasis_siteBasisVec x k, smul_smul, aMomDag_eq_createCore,
    momBasisVec_def]

/-- Discrete momentum angle $k^{(i)} = 2\pi m_i / L \in [0, 2\pi)$ of mode $m \in \Lambda$ along
lattice axis $i$. -/
def momentumAngle {d : ℕ} (L : ℕ) (k : LatticeSite d L) (i : Fin d) : ℝ :=
  2 * Real.pi * ((k i).val : ℝ) / (L : ℝ)

theorem momentumAngle_def {d : ℕ} (L : ℕ) (k : LatticeSite d L) (i : Fin d) :
    momentumAngle L k i = 2 * Real.pi * ((k i).val : ℝ) / (L : ℝ) := by rfl

@[simp] theorem momentumAngle_zero (d L : ℕ) (i : Fin d) :
    momentumAngle L (0 : LatticeSite d L) i = 0 := by
  simp [momentumAngle]

/-- Standard tight-binding lattice dispersion relation
$\mathcal{E}_k := \sum_{i=1}^d (1 - \cos k^{(i)})$. -/
def dispersion (d L : ℕ) (k : LatticeSite d L) : ℝ :=
  ∑ i : Fin d, (1 - Real.cos (momentumAngle L k i))

theorem dispersion_def (d L : ℕ) (k : LatticeSite d L) :
    dispersion d L k = ∑ i : Fin d, (1 - Real.cos (momentumAngle L k i)) := by rfl

@[simp] theorem dispersion_zero (d L : ℕ) :
    dispersion d L (0 : LatticeSite d L) = 0 := by
  simp [dispersion]

theorem dispersion_nonneg (d L : ℕ) (k : LatticeSite d L) :
    0 ≤ dispersion d L k :=
  Finset.sum_nonneg fun _ _ ↦ sub_nonneg.mpr (Real.cos_le_one _)

theorem exp_momentumAngle_eq_piAddChar {d : ℕ} (L : ℕ) [NeZero L] (k : LatticeSite d L)
    (i : Fin d) :
    Complex.exp (Complex.I * (momentumAngle L k i : ℂ)) =
      ZMod.piAddChar L k (Pi.single i 1) := by
  classical
  rw [ZMod.piAddChar_eq_exp, Finset.sum_eq_single i]
  · by_cases hL1 : L = 1
    · subst hL1
      have hk0 : (k i).val = 0 := Nat.lt_one_iff.mp (k i).val_lt
      simp [momentumAngle, hk0]
    · have h1 : ((Pi.single i 1 : LatticeSite d L) i).val = 1 := by
        rw [Pi.single_eq_same]; exact ZMod.val_one'' hL1
      rw [h1, mul_one, momentumAngle]
      push_cast
      ring_nf
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

theorem norm_one_sub_exp_I_sq (θ : ℝ) :
    ‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 = 2 * (1 - Real.cos θ) := by
  rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.cos_ofReal_re,
    Complex.mul_re, Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im,
    Complex.I_im, mul_one, sub_zero, add_zero, Complex.sub_im, Complex.one_im, Complex.add_im,
    Complex.cos_ofReal_im, Complex.mul_im, zero_add, zero_sub]
  have hsc := Real.cos_sq_add_sin_sq θ
  nlinarith

private lemma map_sum_addChar {G M : Type*} [AddCommMonoid G] [CommMonoid M] (χ : AddChar G M)
    {ι : Type*} (s : Finset ι) (f : ι → G) :
    χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, AddChar.map_add_eq_mul, ih, Finset.prod_insert ha]

/-- Strict positivity of the dispersion relation away from zero momentum:
$\mathcal{E}_k > 0 \iff k \ne 0$. -/
theorem dispersion_pos_iff_ne_zero {d L : ℕ} [NeZero L] (k : LatticeSite d L) :
    0 < dispersion d L k ↔ k ≠ 0 := by
  classical
  constructor
  · rintro hpos rfl
    simp at hpos
  · intro hk
    have hchar_ne : ZMod.piAddChar L k ≠ ZMod.piAddChar L 0 :=
      (ZMod.piAddChar_injective L).ne hk
    have hex : ∃ i : Fin d, ZMod.piAddChar L k (Pi.single i 1) ≠ 1 := by
      by_contra! hall
      apply hchar_ne
      ext x
      rw [ZMod.piAddChar_zero_left, AddChar.zero_apply]
      have hx : x = ∑ i : Fin d, (x i).val • Pi.single i (1 : ZMod L) := by
        ext j
        rw [Finset.sum_apply, Finset.sum_eq_single j]
        · rw [Pi.smul_apply, Pi.single_eq_same, nsmul_one, ZMod.natCast_zmod_val]
        · intro i _ hij; simp [Pi.single_eq_of_ne hij.symm]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [hx, map_sum_addChar (ZMod.piAddChar L k)]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      rw [AddChar.map_nsmul_eq_pow, hall i, one_pow]
    rcases hex with ⟨i, hki⟩
    have hterm_pos : 0 < 1 - Real.cos (momentumAngle L k i) := by
      have hsq : 0 < ‖(1 : ℂ) - Complex.exp (Complex.I * (momentumAngle L k i : ℂ))‖ ^ 2 := by
        rw [exp_momentumAngle_eq_piAddChar]
        exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hki.symm))
      rw [norm_one_sub_exp_I_sq] at hsq
      linarith
    rw [dispersion, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hrest : 0 ≤ ∑ j ∈ Finset.univ.erase i, (1 - Real.cos (momentumAngle L k j)) :=
      Finset.sum_nonneg fun _ _ ↦ sub_nonneg.mpr (Real.cos_le_one _)
    linarith

/-! ### 2. Vacuum, Complete BEC State, and Fixed-Particle-Number Constraint -/

/-- Fock vacuum $|0\rangle \in \mathcal{F}_{\mathrm{fin}}(\ell^2(\Lambda))$. -/
def vacuumCore (d L : ℕ) [NeZero L] : FockCore d L :=
  sectorToCore d L 0 (SymmetricFock.symPow 0 0)

theorem vacuumCore_def (d L : ℕ) [NeZero L] :
    vacuumCore d L = sectorToCore d L 0 (SymmetricFock.symPow 0 0) := by rfl

@[simp] theorem coe_vacuumCore (d L : ℕ) [NeZero L] :
    (vacuumCore d L : SymFock (SingleBosonSpace d L)) = SymmetricFock.vacuum := by
  rw [vacuumCore_def, sectorToCore_def, SymmetricFock.vacuum_def]

theorem norm_vacuumCore (d L : ℕ) [NeZero L] : ‖vacuumCore d L‖ = 1 := by
  rw [vacuumCore_def, LinearIsometry.norm_map, SymmetricFock.norm_symPow, pow_zero]

@[simp] theorem annihilCore_vacuumCore {d L : ℕ} [NeZero L] (f : SingleBosonSpace d L) :
    annihilCore f (vacuumCore d L) = 0 := by
  rw [vacuumCore_def, annihilCore_sectorToCore_zero]

@[simp] theorem aSite_vacuumCore (d L : ℕ) [NeZero L] (x : LatticeSite d L) :
    aSite d L x (vacuumCore d L) = 0 := by
  rw [aSite_def, annihilCore_vacuumCore]

/-- Every momentum annihilation operator $\hat{a}_k$ annihilates the vacuum $|0\rangle$. -/
@[simp] theorem aMom_vacuumCore (d L : ℕ) [NeZero L] (k : LatticeSite d L) :
    aMom d L k (vacuumCore d L) = 0 := by
  rw [aMom_eq_annihilCore, annihilCore_vacuumCore]

/-- Complete Bose–Einstein condensation state
$\Phi_{\mathrm{BEC}}^{(N)} := \frac{1}{\sqrt{N!}} (\hat{a}_0^\dagger)^N |0\rangle$ in
`FockCore d L`. -/
def phiBECFock (d L : ℕ) [NeZero L] (N : ℕ) : FockCore d L :=
  (((Real.sqrt (N.factorial : ℝ))⁻¹ : ℝ) : ℂ) • ((aMomDag d L 0 ^ N) (vacuumCore d L))

theorem phiBECFock_def (d L : ℕ) [NeZero L] (N : ℕ) :
    phiBECFock d L N =
      (((Real.sqrt (N.factorial : ℝ))⁻¹ : ℝ) : ℂ) •
        ((aMomDag d L 0 ^ N) (vacuumCore d L)) := by rfl

/-- Complete Bose–Einstein condensation state $\Phi_{\mathrm{BEC}}^{(N)} = \phi_0^{\otimes N}$ in
the $N$-boson Hilbert sector `BosonSector d L N`. -/
def phiBECSector (d L : ℕ) [NeZero L] (N : ℕ) : BosonSector d L N :=
  SymmetricFock.symPow N (momBasisVec d L 0)

theorem phiBECSector_def (d L : ℕ) [NeZero L] (N : ℕ) :
    phiBECSector d L N = SymmetricFock.symPow N (momBasisVec d L 0) := by rfl

theorem norm_phiBECSector (d L : ℕ) [NeZero L] (N : ℕ) :
    ‖phiBECSector d L N‖ = 1 := by
  rw [phiBECSector_def, SymmetricFock.norm_symPow, norm_momBasisVec, one_pow]

@[simp] theorem phiBECSector_ne_zero (d L : ℕ) [NeZero L] (N : ℕ) :
    phiBECSector d L N ≠ 0 := by
  intro h
  have hn := norm_phiBECSector d L N
  rw [h, norm_zero] at hn
  norm_num at hn

/-- Exact agreement between `sectorToCore d L N (phiBECSector d L N)` and the iterated creation
definition `phiBECFock d L N = (N!)^{-1/2} (â_0†)^N |0⟩`. -/
theorem sectorToCore_phiBECSector (d L : ℕ) [NeZero L] (N : ℕ) :
    sectorToCore d L N (phiBECSector d L N) = phiBECFock d L N := by
  have hiter : ∀ n : ℕ,
      (aMomDag d L 0 ^ n) (vacuumCore d L) =
        ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ) • sectorToCore d L n (phiBECSector d L n) := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, one_apply_eq_self, Nat.factorial_zero, Nat.cast_one, Real.sqrt_one,
        Complex.ofReal_one, one_smul, vacuumCore_def, phiBECSector_def,
        SymmetricFock.symPow_zero_eq_const (0 : SingleBosonSpace d L) (momBasisVec d L 0)]
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, aMomDag_eq_createCore,
        createCore_sectorToCore, phiBECSector_def, SymmetricFock.createSector_symPow_self,
        ← phiBECSector_def, map_smul, smul_smul]
      congr 1
      have hpos : (0 : ℝ) ≤ (m + 1 : ℝ) := by positivity
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        Real.sqrt_mul hpos, mul_comm (Real.sqrt ((m : ℝ) + 1))]
      exact (Complex.ofReal_mul _ _).symm
  rw [phiBECFock_def, hiter N, smul_smul]
  have hne : (Real.sqrt (N.factorial : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr N.factorial_pos)).ne'
  push_cast
  rw [inv_mul_cancel₀ hne, one_smul]

theorem norm_phiBECFock (d L : ℕ) [NeZero L] (N : ℕ) :
    ‖phiBECFock d L N‖ = 1 := by
  rw [← sectorToCore_phiBECSector, LinearIsometry.norm_map, norm_phiBECSector]

/-- Rank-one continuous linear operator $|u\rangle\langle f|$ on a Hilbert space. -/
def ketBraCLM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (u f : H) : H →L[ℂ] H :=
  (innerSL ℂ f).smulRight u

@[simp] theorem ketBraCLM_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u f g : H) :
    ketBraCLM u f g = ⟪f, g⟫_ℂ • u := by rfl

theorem createSector_comp_annihilSector_eq_dGammaSector {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (m : ℕ) (u f : H) :
    SymmetricFock.createSector m u ∘L SymmetricFock.annihilSector m f =
      SymmetricFock.dGammaSector (m + 1) (ketBraCLM u f) := by
  refine SymmetricFock.ext_symSector_clm fun g ↦ ?_
  have hpos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  let a : ℂ := ((Real.sqrt (m + 1 : ℝ) : ℝ) : ℂ)
  let b : ℂ := (((Real.sqrt (m + 1 : ℝ))⁻¹ : ℝ) : ℂ)
  have hne : a ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
  have hab : a * b = 1 := by dsimp [a, b]; push_cast; exact mul_inv_cancel₀ hne
  have hdir : ∀ (c : ℂ) (v : H),
      SymmetricFock.dirDerivSymPow (m + 1) g (c • v) =
        c • SymmetricFock.dirDerivSymPow (m + 1) g v := fun c v ↦ by
    have h1 := DFunLike.congr_fun (SymmetricFock.createSector_smul_vec m c v)
      (SymmetricFock.symPow m g)
    rw [smul_apply, SymmetricFock.createSector_symPow,
      SymmetricFock.createSector_symPow, smul_comm] at h1
    have h2 := congr_arg (a • ·) h1
    change a • (b • SymmetricFock.dirDerivSymPow (m + 1) g (c • v)) =
      a • (b • (c • SymmetricFock.dirDerivSymPow (m + 1) g v)) at h2
    rwa [smul_smul, smul_smul, hab, one_smul, one_smul] at h2
  rw [ContinuousLinearMap.comp_apply, SymmetricFock.annihilSector_symPow, map_smul,
    SymmetricFock.createSector_symPow, SymmetricFock.dGammaSector_symPow, ketBraCLM_apply,
    hdir, smul_smul, mul_assoc, mul_comm (⟪f, g⟫_ℂ) _, ← mul_assoc, hab, one_mul]

/-- Action of the total number operator $\sum_{x \in \Lambda} n_x$ on each $N$-boson sector:
$\left(\sum_x n_x\right) \iota_N(\psi) = N \, \iota_N(\psi)$. -/
theorem totalNumberOp_sectorToCore (d L : ℕ) [NeZero L] (N : ℕ) (ψ : BosonSector d L N) :
    totalNumberOp d L (sectorToCore d L N ψ) = (N : ℂ) • sectorToCore d L N ψ := by
  rw [totalNumberOp_def, LinearMap.sum_apply]
  cases N with
  | zero =>
    rw [Nat.cast_zero, zero_smul]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [numberSite_def, mul_apply_eq_comp, aSite_def, annihilCore_sectorToCore_zero, map_zero]
  | succ m =>
    have hpos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    let a : ℂ := ((Real.sqrt (m + 1 : ℝ) : ℝ) : ℂ)
    let b : ℂ := (((Real.sqrt (m + 1 : ℝ))⁻¹ : ℝ) : ℂ)
    have hne : a ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
    have hab : a * b = 1 := by dsimp [a, b]; push_cast; exact mul_inv_cancel₀ hne
    have hsum_id : ∑ x : LatticeSite d L,
        ketBraCLM (siteBasisVec d L x) (siteBasisVec d L x) =
          ContinuousLinearMap.id ℂ (SingleBosonSpace d L) := by
      ext f : 1
      rw [sum_apply, ContinuousLinearMap.id_apply]
      conv_rhs => rw [singleBoson_eq_sum_siteBasisVec f]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [ketBraCLM_apply, siteBasisVec_def, EuclideanSpace.basisFun_inner]
    have hdG_add : ∀ A B : SingleBosonSpace d L →L[ℂ] SingleBosonSpace d L,
        SymmetricFock.dGammaSector (m + 1) (A + B) =
          SymmetricFock.dGammaSector (m + 1) A + SymmetricFock.dGammaSector (m + 1) B := by
      intro A B
      refine SymmetricFock.ext_symSector_clm fun g ↦ ?_
      rw [add_apply, SymmetricFock.dGammaSector_symPow,
        SymmetricFock.dGammaSector_symPow, SymmetricFock.dGammaSector_symPow, add_apply]
      have h1 := DFunLike.congr_fun
        (SymmetricFock.createSector_add_vec m (A g) (B g)) (SymmetricFock.symPow m g)
      rw [add_apply, SymmetricFock.createSector_symPow,
        SymmetricFock.createSector_symPow, SymmetricFock.createSector_symPow, ← smul_add] at h1
      have h2 := congr_arg (a • ·) h1
      change a • (b • SymmetricFock.dirDerivSymPow (m + 1) g (A g + B g)) =
        a • (b • (SymmetricFock.dirDerivSymPow (m + 1) g (A g) +
          SymmetricFock.dirDerivSymPow (m + 1) g (B g))) at h2
      rwa [smul_smul, smul_smul, hab, one_smul, one_smul] at h2
    have hdG_sum : ∀ (s : Finset (LatticeSite d L)),
        ∑ x ∈ s, SymmetricFock.dGammaSector (m + 1)
          (ketBraCLM (siteBasisVec d L x) (siteBasisVec d L x)) =
        SymmetricFock.dGammaSector (m + 1)
          (∑ x ∈ s, ketBraCLM (siteBasisVec d L x) (siteBasisVec d L x)) := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty =>
        symm
        refine SymmetricFock.ext_symSector_clm fun g ↦ ?_
        rw [Finset.sum_empty, SymmetricFock.dGammaSector_symPow, zero_apply]
        have h0 := DFunLike.congr_fun
          (SymmetricFock.createSector_zero_vec (H := SingleBosonSpace d L) m)
          (SymmetricFock.symPow m g)
        rw [SymmetricFock.createSector_symPow, zero_apply] at h0
        have h2 := congr_arg (a • ·) h0
        change a • (b • SymmetricFock.dirDerivSymPow (m + 1) g 0) = a • 0 at h2
        rwa [smul_smul, hab, one_smul, smul_zero] at h2
      | insert x₀ s hx₀ ih =>
        rw [Finset.sum_insert hx₀, Finset.sum_insert hx₀, hdG_add, ih]
    have hterm : ∀ x : LatticeSite d L,
        numberSite d L x (sectorToCore d L (m + 1) ψ) =
          sectorToCore d L (m + 1)
            (SymmetricFock.dGammaSector (m + 1)
              (ketBraCLM (siteBasisVec d L x) (siteBasisVec d L x)) ψ) := fun x ↦ by
      rw [numberSite_def, mul_apply_eq_comp, aSite_def, aSiteDag_def,
        annihilCore_sectorToCore_succ, createCore_sectorToCore,
        ← ContinuousLinearMap.comp_apply, createSector_comp_annihilSector_eq_dGammaSector]
    simp_rw [hterm, ← map_sum, ← sum_apply, hdG_sum, hsum_id,
      SymmetricFock.dGammaSector_id, smul_apply, ContinuousLinearMap.id_apply, map_smul]

theorem totalNumberOp_sector_apply (d L : ℕ) [NeZero L] (Ψ : FockCore d L) (n : ℕ) :
    (totalNumberOp d L Ψ : SymFock (SingleBosonSpace d L)) n =
      (n : ℂ) • (Ψ : SymFock (SingleBosonSpace d L)) n := by
  classical
  have hdecomp : Ψ = ∑ m ∈ Ψ.2.toFinset, sectorToCore d L m (Ψ.1 m) := by
    apply Subtype.ext; refine lp.ext (funext fun k ↦ ?_)
    rw [Submodule.coe_sum, lp.coeFn_sum, Finset.sum_apply]
    by_cases hk : k ∈ Ψ.2.toFinset
    · rw [Finset.sum_eq_single k]
      · exact (sectorToCore_apply_same d L k (Ψ.1 k)).symm
      · intro m _ hmk; exact sectorToCore_apply_of_ne d L hmk.symm (Ψ.1 m)
      · intro hnot; exact absurd hk hnot
    · have hk0 : Ψ.1 k = 0 := by
        by_contra hne; exact hk (Ψ.2.mem_toFinset.mpr hne)
      rw [hk0]
      symm
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hmk : k ≠ m := fun h ↦ hk (h ▸ hm)
      exact sectorToCore_apply_of_ne d L hmk (Ψ.1 m)
  have hΨ : totalNumberOp d L Ψ =
      ∑ m ∈ Ψ.2.toFinset, (m : ℂ) • sectorToCore d L m (Ψ.1 m) := by
    conv_lhs => rw [hdecomp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ totalNumberOp_sectorToCore d L m (Ψ.1 m)
  rw [hΨ, Submodule.coe_sum, lp.coeFn_sum, Finset.sum_apply]
  by_cases hn : n ∈ Ψ.2.toFinset
  · rw [Finset.sum_eq_single n]
    · simp
    · intro m _ hmn
      simp [sectorToCore_apply_of_ne d L hmn.symm]
    · intro hnot; exact absurd hn hnot
  · have hn0 : Ψ.1 n = 0 := by
      by_contra hne; exact hn (Ψ.2.mem_toFinset.mpr hne)
    rw [hn0, smul_zero]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hnm : n ≠ m := fun h ↦ hn (h ▸ hm)
    simp [sectorToCore_apply_of_ne d L hnm]

/-- A finite-particle Fock vector satisfies the total boson number constraint
$\sum_{x \in \Lambda} n_x \Psi = N \Psi$ if and only if it belongs to the $N$-boson Hilbert sector
`BosonSector d L N`. -/
theorem totalNumberOp_eq_smul_iff_mem_range_sectorToCore (d L : ℕ) [NeZero L] (N : ℕ)
    (Ψ : FockCore d L) :
    totalNumberOp d L Ψ = (N : ℂ) • Ψ ↔ Ψ ∈ Set.range (sectorToCore d L N) := by
  constructor
  · intro h
    refine ⟨Ψ.1 N, Subtype.ext <| lp.ext <| funext fun m ↦ ?_⟩
    by_cases hmN : m = N
    · subst hmN; exact sectorToCore_apply_same d L m (Ψ.1 m)
    · rw [sectorToCore_apply_of_ne d L hmN]
      have hm := congr_arg (fun Φ : FockCore d L ↦ (Φ : SymFock (SingleBosonSpace d L)) m) h
      rw [totalNumberOp_sector_apply, Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply] at hm
      have hsub : ((m : ℂ) - (N : ℂ)) • Ψ.1 m = 0 := by
        rw [sub_smul, hm, sub_self]
      have hne : (m : ℂ) - (N : ℂ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hmN)
      exact ((smul_eq_zero.mp hsub).resolve_left hne).symm
  · rintro ⟨ψ, rfl⟩
    exact totalNumberOp_sectorToCore d L N ψ

/-! ### 3. Model Hamiltonians on `FockCore` and `BosonSector` -/

/-- Kinetic Hamiltonian
$H_0 = \frac{1}{2} \sum_{x, y \in \Lambda : |x - y| = 1} (a_x^\dagger - a_y^\dagger)(a_x - a_y)$
on `FockCore d L`. -/
def kineticHamiltonianFock (d L : ℕ) [NeZero L] : Module.End ℂ (FockCore d L) :=
  ((1 / 2 : ℝ) : ℂ) • ∑ p ∈ nearestNeighborPairs d L,
    (aSiteDag d L p.1 - aSiteDag d L p.2) * (aSite d L p.1 - aSite d L p.2)

theorem kineticHamiltonianFock_def (d L : ℕ) [NeZero L] :
    kineticHamiltonianFock d L =
      ((1 / 2 : ℝ) : ℂ) • ∑ p ∈ nearestNeighborPairs d L,
        (aSiteDag d L p.1 - aSiteDag d L p.2) * (aSite d L p.1 - aSite d L p.2) := by rfl

/-- Ordered-pair interaction summand
$n_x(n_x - 1) + n_x n_y - a_x^\dagger n_x a_y - a_y^\dagger n_x a_x$ on `FockCore d L`. -/
def interactionSummandFock (d L : ℕ) [NeZero L] (x y : LatticeSite d L) :
    Module.End ℂ (FockCore d L) :=
  numberSite d L x * (numberSite d L x - 1) + numberSite d L x * numberSite d L y -
    aSiteDag d L x * numberSite d L x * aSite d L y -
    aSiteDag d L y * numberSite d L x * aSite d L x

theorem interactionSummandFock_def (d L : ℕ) [NeZero L] (x y : LatticeSite d L) :
    interactionSummandFock d L x y =
      numberSite d L x * (numberSite d L x - 1) + numberSite d L x * numberSite d L y -
        aSiteDag d L x * numberSite d L x * aSite d L y -
        aSiteDag d L y * numberSite d L x * aSite d L x := by rfl

/-- Interaction Hamiltonian
$H_{\mathrm{int}} = g \sum_{x, y \in \Lambda : |x - y| = 1} [n_x(n_x - 1) + n_x n_y
- a_x^\dagger n_x a_y - a_y^\dagger n_x a_x]$ on `FockCore d L`. -/
def interactionHamiltonianFock (d L : ℕ) [NeZero L] (g : ℝ) : Module.End ℂ (FockCore d L) :=
  (g : ℂ) • ∑ p ∈ nearestNeighborPairs d L, interactionSummandFock d L p.1 p.2

theorem interactionHamiltonianFock_def (d L : ℕ) [NeZero L] (g : ℝ) :
    interactionHamiltonianFock d L g =
      (g : ℂ) • ∑ p ∈ nearestNeighborPairs d L, interactionSummandFock d L p.1 p.2 := by rfl

/-- Full nearest-neighbor lattice boson Hamiltonian $H_g = H_0 + H_{\mathrm{int}}$ on
`FockCore d L`, combining nearest-neighbor hopping and two-body interaction sums. -/
def hamiltonianFock (d L : ℕ) [NeZero L] (g : ℝ) : Module.End ℂ (FockCore d L) :=
  ((1 / 2 : ℝ) : ℂ) • ∑ p ∈ nearestNeighborPairs d L,
      (aSiteDag d L p.1 - aSiteDag d L p.2) * (aSite d L p.1 - aSite d L p.2) +
    (g : ℂ) • ∑ p ∈ nearestNeighborPairs d L,
      (numberSite d L p.1 * (numberSite d L p.1 - 1) + numberSite d L p.1 * numberSite d L p.2 -
        aSiteDag d L p.1 * numberSite d L p.1 * aSite d L p.2 -
        aSiteDag d L p.2 * numberSite d L p.1 * aSite d L p.1)

theorem hamiltonianFock_def (d L : ℕ) [NeZero L] (g : ℝ) :
    hamiltonianFock d L g = kineticHamiltonianFock d L + interactionHamiltonianFock d L g := by rfl

theorem interactionHamiltonianFock_eq_sub (d L : ℕ) [NeZero L] (g : ℝ) :
    interactionHamiltonianFock d L g = hamiltonianFock d L g - kineticHamiltonianFock d L :=
  eq_sub_of_add_eq' (hamiltonianFock_def d L g).symm

/-- Single-mode occupation operator $a^\dagger(f) a(f)$ on the $N$-boson Hilbert sector
`BosonSector d L N`. -/
def waveNumberSector {d L : ℕ} [NeZero L] (N : ℕ) (f : SingleBosonSpace d L) :
    BosonSector d L N →L[ℂ] BosonSector d L N :=
  match N with
  | 0 => 0
  | m + 1 => SymmetricFock.createSector m f ∘L SymmetricFock.annihilSector m f

@[simp] theorem waveNumberSector_zero {d L : ℕ} [NeZero L] (f : SingleBosonSpace d L) :
    waveNumberSector 0 f = 0 := by rfl

@[simp] theorem waveNumberSector_succ {d L : ℕ} [NeZero L] (m : ℕ) (f : SingleBosonSpace d L) :
    waveNumberSector (m + 1) f =
      SymmetricFock.createSector m f ∘L SymmetricFock.annihilSector m f := by rfl

theorem sectorToCore_waveNumberSector {d L : ℕ} [NeZero L] (N : ℕ) (f : SingleBosonSpace d L)
    (ψ : BosonSector d L N) :
    sectorToCore d L N (waveNumberSector N f ψ) =
      (createCore f * annihilCore f) (sectorToCore d L N ψ) := by
  cases N with
  | zero => simp [mul_apply_eq_comp]
  | succ m => simp [mul_apply_eq_comp]

/-- Momentum occupation operator $\hat{a}_k^\dagger \hat{a}_k$ on `BosonSector d L N`. -/
def modeNumberSector (d L : ℕ) [NeZero L] (N : ℕ) (k : LatticeSite d L) :
    BosonSector d L N →L[ℂ] BosonSector d L N :=
  waveNumberSector N (momBasisVec d L k)

theorem modeNumberSector_def (d L : ℕ) [NeZero L] (N : ℕ) (k : LatticeSite d L) :
    modeNumberSector d L N k = waveNumberSector N (momBasisVec d L k) := by rfl

theorem sectorToCore_modeNumberSector (d L : ℕ) [NeZero L] (N : ℕ) (k : LatticeSite d L)
    (ψ : BosonSector d L N) :
    sectorToCore d L N (modeNumberSector d L N k ψ) =
      (aMomDag d L k * aMom d L k) (sectorToCore d L N ψ) := by
  rw [modeNumberSector_def, aMomDag_eq_createCore, aMom_eq_annihilCore]
  exact sectorToCore_waveNumberSector N (momBasisVec d L k) ψ

/-- Site occupation operator $n_x = a_x^\dagger a_x$ restricted to `BosonSector d L N`. -/
def siteNumberSector (d L : ℕ) [NeZero L] (N : ℕ) (x : LatticeSite d L) :
    BosonSector d L N →L[ℂ] BosonSector d L N :=
  waveNumberSector N (siteBasisVec d L x)

theorem siteNumberSector_def (d L : ℕ) [NeZero L] (N : ℕ) (x : LatticeSite d L) :
    siteNumberSector d L N x = waveNumberSector N (siteBasisVec d L x) := by rfl

theorem sectorToCore_siteNumberSector (d L : ℕ) [NeZero L] (N : ℕ) (x : LatticeSite d L)
    (ψ : BosonSector d L N) :
    sectorToCore d L N (siteNumberSector d L N x ψ) =
      numberSite d L x (sectorToCore d L N ψ) := by
  rw [siteNumberSector_def, numberSite_def, aSiteDag_def, aSite_def]
  exact sectorToCore_waveNumberSector N (siteBasisVec d L x) ψ

theorem modeNumberSector_symPow_self (d L : ℕ) [NeZero L] (N : ℕ) (k : LatticeSite d L) :
    modeNumberSector d L N k (SymmetricFock.symPow N (momBasisVec d L k)) =
      (N : ℂ) • SymmetricFock.symPow N (momBasisVec d L k) := by
  cases N with
  | zero => simp [modeNumberSector_def]
  | succ m =>
    rw [modeNumberSector_def, waveNumberSector_succ, ContinuousLinearMap.comp_apply,
      SymmetricFock.annihilSector_symPow, inner_momBasisVec,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one, map_smul,
      SymmetricFock.createSector_symPow_self, smul_smul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by positivity)]
    push_cast; rfl

/-- Complete condensation in zero momentum: $\hat{a}_0^\dagger \hat{a}_0 \Phi_{\mathrm{BEC}}^{(N)}
= N \Phi_{\mathrm{BEC}}^{(N)}$ on `BosonSector d L N`. -/
@[simp] theorem modeNumberSector_zero_phiBECSector (d L : ℕ) [NeZero L] (N : ℕ) :
    modeNumberSector d L N 0 (phiBECSector d L N) = (N : ℂ) • phiBECSector d L N := by
  rw [phiBECSector_def, modeNumberSector_symPow_self]

/-- Complete condensation in zero momentum: $\hat{a}_0^\dagger \hat{a}_0 \Phi_{\mathrm{BEC}}^{(N)}
= N \Phi_{\mathrm{BEC}}^{(N)}$ on `FockCore d L`. -/
theorem aMomDag_mul_aMom_zero_phiBECFock (d L : ℕ) [NeZero L] (N : ℕ) :
    (aMomDag d L 0 * aMom d L 0) (phiBECFock d L N) = (N : ℂ) • phiBECFock d L N := by
  rw [← sectorToCore_phiBECSector, ← sectorToCore_modeNumberSector,
    modeNumberSector_zero_phiBECSector, map_smul]

/-- Kinetic Hamiltonian $H_0^{(N)}$ restricted to the $N$-boson Hilbert sector
`BosonSector d L N`. -/
def kineticHamiltonianSector (d L : ℕ) [NeZero L] (N : ℕ) :
    BosonSector d L N →L[ℂ] BosonSector d L N :=
  ((1 / 2 : ℝ) : ℂ) • ∑ p ∈ nearestNeighborPairs d L,
    waveNumberSector N (siteBasisVec d L p.1 - siteBasisVec d L p.2)

theorem kineticHamiltonianSector_def (d L : ℕ) [NeZero L] (N : ℕ) :
    kineticHamiltonianSector d L N =
      ((1 / 2 : ℝ) : ℂ) • ∑ p ∈ nearestNeighborPairs d L,
        waveNumberSector N (siteBasisVec d L p.1 - siteBasisVec d L p.2) := by rfl

theorem sectorToCore_kineticHamiltonianSector (d L : ℕ) [NeZero L] (N : ℕ)
    (ψ : BosonSector d L N) :
    sectorToCore d L N (kineticHamiltonianSector d L N ψ) =
      kineticHamiltonianFock d L (sectorToCore d L N ψ) := by
  rw [kineticHamiltonianSector_def, kineticHamiltonianFock_def, smul_apply,
    LinearMap.smul_apply, map_smul, sum_apply, LinearMap.sum_apply, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hdiff : siteBasisVec d L p.1 - siteBasisVec d L p.2 =
      siteBasisVec d L p.1 + (-1 : ℂ) • siteBasisVec d L p.2 := by
    simp [sub_eq_add_neg]
  rw [sectorToCore_waveNumberSector, hdiff, createCore_add, createCore_smul, annihilCore_add,
    annihilCore_smul]
  simp [aSite_def, aSiteDag_def, sub_eq_add_neg]

/-- Factored two-body interaction summand $(a_x^\dagger - a_y^\dagger) n_x (a_x - a_y)$ on the
$N$-boson Hilbert sector `BosonSector d L N`. -/
def interactionPairSector (d L : ℕ) [NeZero L] (N : ℕ) (x y : LatticeSite d L) :
    BosonSector d L N →L[ℂ] BosonSector d L N :=
  match N with
  | 0 => 0
  | 1 => 0
  | m + 2 =>
    let B := SymmetricFock.annihilSector m (siteBasisVec d L x) ∘L
      SymmetricFock.annihilSector (m + 1) (siteBasisVec d L x - siteBasisVec d L y)
    B.adjoint ∘L B

@[simp] theorem interactionPairSector_zero (d L : ℕ) [NeZero L] (x y : LatticeSite d L) :
    interactionPairSector d L 0 x y = 0 := by rfl

@[simp] theorem interactionPairSector_one (d L : ℕ) [NeZero L] (x y : LatticeSite d L) :
    interactionPairSector d L 1 x y = 0 := by rfl

theorem interactionPairSector_succ_succ (d L : ℕ) [NeZero L] (m : ℕ) (x y : LatticeSite d L) :
    interactionPairSector d L (m + 2) x y =
      (SymmetricFock.annihilSector m (siteBasisVec d L x) ∘L
        SymmetricFock.annihilSector (m + 1) (siteBasisVec d L x - siteBasisVec d L y)).adjoint ∘L
      (SymmetricFock.annihilSector m (siteBasisVec d L x) ∘L
        SymmetricFock.annihilSector (m + 1) (siteBasisVec d L x - siteBasisVec d L y)) := by rfl

/-- Interaction Hamiltonian $H_{\mathrm{int}}^{(N)}$ on `BosonSector d L N`. -/
def interactionHamiltonianSector (d L : ℕ) [NeZero L] (N : ℕ) (g : ℝ) :
    BosonSector d L N →L[ℂ] BosonSector d L N :=
  (g : ℂ) • ∑ p ∈ nearestNeighborPairs d L, interactionPairSector d L N p.1 p.2

theorem interactionHamiltonianSector_def (d L : ℕ) [NeZero L] (N : ℕ) (g : ℝ) :
    interactionHamiltonianSector d L N g =
      (g : ℂ) • ∑ p ∈ nearestNeighborPairs d L, interactionPairSector d L N p.1 p.2 := by rfl

/-- Full nearest-neighbor lattice boson Hamiltonian $H_g^{(N)} = H_0^{(N)} + H_{\mathrm{int}}^{(N)}$
on the $N$-boson Hilbert sector `BosonSector d L N`. -/
def hamiltonianSector (d L : ℕ) [NeZero L] (N : ℕ) (g : ℝ) :
    BosonSector d L N →L[ℂ] BosonSector d L N :=
  kineticHamiltonianSector d L N + interactionHamiltonianSector d L N g

theorem hamiltonianSector_def (d L : ℕ) [NeZero L] (N : ℕ) (g : ℝ) :
    hamiltonianSector d L N g =
      kineticHamiltonianSector d L N + interactionHamiltonianSector d L N g := by rfl

end Papers.arxiv_2106_00863

end
