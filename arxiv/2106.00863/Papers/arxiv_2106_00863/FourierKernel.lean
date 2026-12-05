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

public import Papers.arxiv_2106_00863.LocalInteraction

/-!
# Translation-Invariant Fourier-Kernel Models, Zero-Mode Identity, and Bose–Hubbard Limit

Formalizes the translation-invariant Fourier-kernel interaction class
$C_x = \sum_{y \in \Lambda} K(x - y) a_y$ and its BEC ground-state uniqueness when
$\hat{K}(0) = 0$, the zero-momentum mode isolation, the repaired $(N - 1)/|\Lambda|$ zero-momentum
occupation identity together with genuine-carrier counterexamples to the literal $N/|\Lambda|$
prefactor, and the standard on-site Bose–Hubbard specialization $\hat{K} \equiv 1$ from Tohru Koma,
*Bose-Einstein Condensation for Lattice Bosons* (`arXiv:2106.00863v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_00863.fourierKernel`, `Papers.arxiv_2106_00863.fourierKernel_eq_piIDFT`,
  `Papers.arxiv_2106_00863.piDFT_fourierKernel`,
  `Papers.arxiv_2106_00863.sum_fourierKernel_sub`:
  Fourier convolution kernel $K$ and identification with `ZMod.piIDFT`.
* `Papers.arxiv_2106_00863.kernelAnnihil`, `Papers.arxiv_2106_00863.kernelCreate`,
  `Papers.arxiv_2106_00863.kernelInteractionFock`,
  `Papers.arxiv_2106_00863.kernelInteractionSector`,
  `Papers.arxiv_2106_00863.kernelHamiltonianFock`,
  `Papers.arxiv_2106_00863.kernelHamiltonianSector`,
  `Papers.arxiv_2106_00863.kernelAnnihil_eq_sum_aMom`,
  `Papers.arxiv_2106_00863.kernelModel_isSimpleGroundState`,
  `Papers.arxiv_2106_00863.kernelModel_fock_constrained`,
  `Papers.arxiv_2106_00863.kernelHamiltonianSector_nonvacuous`:
  momentum-space expansion of $C_x$, uniqueness of the complete BEC ground state when
  $\hat{K}(0) = 0$, and joint intended-domain non-vacuity.
* `Papers.arxiv_2106_00863.kernelAnnihil_eq_zero_mode_add_nonzero`,
  `Papers.arxiv_2106_00863.sum_zero_mode_siteNumber_eq_totalNumber`,
  `Papers.arxiv_2106_00863.sum_zero_mode_siteNumber_apply_of_totalNumber`,
  `Papers.arxiv_2106_00863.sum_zero_mode_siteNumber_apply_of_im_zero`,
  `Papers.arxiv_2106_00863.zero_mode_siteNumber_ne_N_div_card_of_pos`,
  `Papers.arxiv_2106_00863.zero_mode_siteNumber_ne_N_div_card`:
  zero-momentum isolation, sharp $(N - 1)/|\Lambda|$ evaluation on the $N$-boson subspace, and
  counterexamples to the literal $N/|\Lambda|$ prefactor.
* `Papers.arxiv_2106_00863.fourierKernel_const_one`,
  `Papers.arxiv_2106_00863.kernelAnnihil_const_one`,
  `Papers.arxiv_2106_00863.kernelCreate_const_one`,
  `Papers.arxiv_2106_00863.kernelInteractionFock_const_one_numberSite`,
  `Papers.arxiv_2106_00863.sectorToCore_kernelInteractionSector_const_one`:
  specialization $\hat{K} \equiv 1$ recovering $K(x - y) = \delta_{x,y}$ and the standard on-site
  Bose–Hubbard interaction $g \sum_{x \in \Lambda} n_x(n_x - 1)$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2106.00863v1`),
`` (`main.tex:210–255`), including ``, ``, and
`(3.5)` (`main.tex:210–225`), `(3.6)`–`(3.7)` (`main.tex:226–244`), and `(3.8)`
(`main.tex:245–252`).

## Formalization Notes

In `main.tex:235–239` (display `(3.7)`), evaluating
$\sum_{x \in \Lambda} |\Lambda|^{-1} |\hat{K}(0)|^2 \hat{a}_0^\dagger n_x \hat{a}_0$ on an
$N$-boson vector $\Psi$ satisfying $\sum_x n_x \Psi = N \Psi$ yields
$((N - 1) / |\Lambda|) |\hat{K}(0)|^2 \hat{a}_0^\dagger \hat{a}_0 \Psi$ rather than
$(N / |\Lambda|) (\hat{K}(0))^2 \hat{a}_0^\dagger \hat{a}_0 \Psi$, because $\hat{a}_0$ maps an
$N$-boson vector into the $(N - 1)$-boson sector before $\sum_x n_x$ acts; see
`README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_00863

open Complex SymmetricFock
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace

/-! ### 1. Translation-Invariant Fourier-Kernel Interaction Class and BEC Uniqueness -/

private lemma end_mul_apply {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (f g : Module.End ℂ M) (x : M) : (f * g) x = f (g x) := rfl

private lemma card_latticeSite_eq_pow (d L : ℕ) [NeZero L] :
    (Fintype.card (LatticeSite d L) : ℂ) = (L : ℂ) ^ Fintype.card (Fin d) := by
  have hcard : Fintype.card (LatticeSite d L) = L ^ Fintype.card (Fin d) := by
    rw [Fintype.card_fun, ZMod.card L]
  exact_mod_cast hcard

/-- Position-space interaction kernel
$K(z) = |\Lambda|^{-1} \sum_{k \in \Lambda} \hat{K}(k) e^{i k \cdot z}$ obtained from a
momentum-space profile $\hat{K} : \Lambda \to \mathbb{C}$. -/
def fourierKernel (d L : ℕ) [NeZero L] (kHat : LatticeSite d L → ℂ) (z : LatticeSite d L) : ℂ :=
  (Fintype.card (LatticeSite d L) : ℂ)⁻¹ *
    ∑ k : LatticeSite d L, kHat k * ZMod.piAddChar L k z

theorem fourierKernel_def (d L : ℕ) [NeZero L] (kHat : LatticeSite d L → ℂ)
    (z : LatticeSite d L) :
    fourierKernel d L kHat z =
      (Fintype.card (LatticeSite d L) : ℂ)⁻¹ *
        ∑ k : LatticeSite d L, kHat k * ZMod.piAddChar L k z := by rfl

/-- Exact agreement between `fourierKernel d L kHat` and the discrete torus inverse Fourier
transform `ZMod.piIDFT kHat`. -/
theorem fourierKernel_eq_piIDFT (d L : ℕ) [NeZero L] (kHat : LatticeSite d L → ℂ)
    (z : LatticeSite d L) : fourierKernel d L kHat z = ZMod.piIDFT kHat z := by
  rw [fourierKernel_def, ZMod.piIDFT_apply_sum, card_latticeSite_eq_pow d L]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [ZMod.piAddChar_symm L k z]

/-- Discrete torus Fourier inversion for `fourierKernel`: $\mathcal{F}(K) = \hat{K}$. -/
@[simp] theorem piDFT_fourierKernel (d L : ℕ) [NeZero L] (kHat : LatticeSite d L → ℂ) :
    ZMod.piDFT (fourierKernel d L kHat) = kHat := by
  have hfun : fourierKernel d L kHat = ZMod.piIDFT kHat :=
    funext (fourierKernel_eq_piIDFT d L kHat)
  rw [hfun, ZMod.piDFT_piIDFT]

/-- Translation-shifted lattice sum $\sum_{y \in \Lambda} K(x - y) = \hat{K}(0)$. -/
theorem sum_fourierKernel_sub (d L : ℕ) [NeZero L] (kHat : LatticeSite d L → ℂ)
    (x : LatticeSite d L) : ∑ y : LatticeSite d L, fourierKernel d L kHat (x - y) = kHat 0 := by
  rw [← Equiv.sum_comp (Equiv.subLeft x)]
  have hdft := congr_fun (piDFT_fourierKernel d L kHat) 0
  rw [ZMod.piDFT_apply] at hdft
  simpa [Equiv.subLeft_apply, ZMod.piAddChar_zero_left] using hdft

/-- Convolution annihilation operator $C_x = \sum_{y \in \Lambda} K(x - y) \, a_y$ on
`FockCore d L`. -/
def kernelAnnihil (d L : ℕ) [NeZero L] (kHat : LatticeSite d L → ℂ) (x : LatticeSite d L) :
    Module.End ℂ (FockCore d L) :=
  ∑ y : LatticeSite d L, fourierKernel d L kHat (x - y) • aSite d L y

theorem kernelAnnihil_def (d L : ℕ) [NeZero L] (kHat : LatticeSite d L → ℂ)
    (x : LatticeSite d L) :
    kernelAnnihil d L kHat x =
      ∑ y : LatticeSite d L, fourierKernel d L kHat (x - y) • aSite d L y := by rfl

private lemma kernelAnnihil_eq_localComboAnnihil (d L : ℕ) [NeZero L]
    (kHat : LatticeSite d L → ℂ) (x : LatticeSite d L) :
    kernelAnnihil d L kHat x =
      localComboAnnihil d L Finset.univ (fun _ y ↦ y)
        (fun u y ↦ fourierKernel d L kHat (u - y)) x := by
  rw [kernelAnnihil_def, localComboAnnihil_def]

/-- Formal adjoint convolution creation operator
$C_x^\dagger = \sum_{y \in \Lambda} \overline{K(x - y)} \, a_y^\dagger$ on `FockCore d L`. -/
def kernelCreate (d L : ℕ) [NeZero L] (kHat : LatticeSite d L → ℂ) (x : LatticeSite d L) :
    Module.End ℂ (FockCore d L) :=
  ∑ y : LatticeSite d L, conj (fourierKernel d L kHat (x - y)) • aSiteDag d L y

theorem kernelCreate_def (d L : ℕ) [NeZero L] (kHat : LatticeSite d L → ℂ)
    (x : LatticeSite d L) :
    kernelCreate d L kHat x =
      ∑ y : LatticeSite d L, conj (fourierKernel d L kHat (x - y)) • aSiteDag d L y := by rfl

private lemma kernelCreate_eq_localComboCreate (d L : ℕ) [NeZero L]
    (kHat : LatticeSite d L → ℂ) (x : LatticeSite d L) :
    kernelCreate d L kHat x =
      localComboCreate d L Finset.univ (fun _ y ↦ y)
        (fun u y ↦ fourierKernel d L kHat (u - y)) x := by
  rw [kernelCreate_def, localComboCreate_def]

theorem inner_kernelCreate_left (d L : ℕ) [NeZero L] (kHat : LatticeSite d L → ℂ)
    (x : LatticeSite d L) (Ψ Φ : FockCore d L) :
    ⟪kernelCreate d L kHat x Ψ, Φ⟫_ℂ = ⟪Ψ, kernelAnnihil d L kHat x Φ⟫_ℂ := by
  rw [kernelCreate_eq_localComboCreate, kernelAnnihil_eq_localComboAnnihil]
  exact inner_localComboCreate_left d L Finset.univ (fun _ y ↦ y)
    (fun u y ↦ fourierKernel d L kHat (u - y)) x Ψ Φ

/-- Fourier-kernel interaction Hamiltonian
$H_{\mathrm{int}} = g \sum_{x \in \Lambda} C_x^\dagger A_x C_x$ on `FockCore d L`. -/
def kernelInteractionFock (d L : ℕ) [NeZero L] (kHat : LatticeSite d L → ℂ)
    (A : LatticeSite d L → Module.End ℂ (FockCore d L)) (g : ℝ) : Module.End ℂ (FockCore d L) :=
  (g : ℂ) • ∑ x : LatticeSite d L, kernelCreate d L kHat x * A x * kernelAnnihil d L kHat x

theorem kernelInteractionFock_def (d L : ℕ) [NeZero L] (kHat : LatticeSite d L → ℂ)
    (A : LatticeSite d L → Module.End ℂ (FockCore d L)) (g : ℝ) :
    kernelInteractionFock d L kHat A g =
      (g : ℂ) • ∑ x : LatticeSite d L,
        kernelCreate d L kHat x * A x * kernelAnnihil d L kHat x := by rfl

private lemma kernelInteractionFock_eq_extendedInteractionFock (d L : ℕ) [NeZero L]
    (kHat : LatticeSite d L → ℂ) (A : LatticeSite d L → Module.End ℂ (FockCore d L)) (g : ℝ) :
    kernelInteractionFock d L kHat A g =
      extendedInteractionFock d L Finset.univ (fun _ y ↦ y)
        (fun u y ↦ fourierKernel d L kHat (u - y)) A g := by
  rw [kernelInteractionFock_def, extendedInteractionFock_def]; congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [kernelCreate_eq_localComboCreate, kernelAnnihil_eq_localComboAnnihil]

/-- Fourier-kernel full Hamiltonian $H_g = H_0 + g \sum_{x \in \Lambda} C_x^\dagger A_x C_x$ on
`FockCore d L`. -/
def kernelHamiltonianFock (d L : ℕ) [NeZero L] (kHat : LatticeSite d L → ℂ)
    (A : LatticeSite d L → Module.End ℂ (FockCore d L)) (g : ℝ) : Module.End ℂ (FockCore d L) :=
  kineticHamiltonianFock d L + kernelInteractionFock d L kHat A g

theorem kernelHamiltonianFock_def (d L : ℕ) [NeZero L] (kHat : LatticeSite d L → ℂ)
    (A : LatticeSite d L → Module.End ℂ (FockCore d L)) (g : ℝ) :
    kernelHamiltonianFock d L kHat A g =
      kineticHamiltonianFock d L + kernelInteractionFock d L kHat A g := by rfl

/-- Fourier-kernel interaction Hamiltonian restricted to `BosonSector d L N`. -/
def kernelInteractionSector (d L : ℕ) [NeZero L] (kHat : LatticeSite d L → ℂ) (N : ℕ)
    (A : ∀ n : ℕ, LatticeSite d L → BosonSector d L n →L[ℂ] BosonSector d L n) (g : ℝ) :
    BosonSector d L N →L[ℂ] BosonSector d L N :=
  extendedInteractionSector d L Finset.univ (fun _ y ↦ y)
    (fun u y ↦ fourierKernel d L kHat (u - y)) N A g

theorem kernelInteractionSector_def (d L : ℕ) [NeZero L] (kHat : LatticeSite d L → ℂ) (N : ℕ)
    (A : ∀ n : ℕ, LatticeSite d L → BosonSector d L n →L[ℂ] BosonSector d L n) (g : ℝ) :
    kernelInteractionSector d L kHat N A g =
      extendedInteractionSector d L Finset.univ (fun _ y ↦ y)
        (fun u y ↦ fourierKernel d L kHat (u - y)) N A g := by rfl

@[simp] theorem kernelInteractionSector_zero (d L : ℕ) [NeZero L] (kHat : LatticeSite d L → ℂ)
    (A : ∀ n : ℕ, LatticeSite d L → BosonSector d L n →L[ℂ] BosonSector d L n) (g : ℝ) :
    kernelInteractionSector d L kHat 0 A g = 0 := by
  rw [kernelInteractionSector_def, extendedInteractionSector_zero]

theorem kernelInteractionSector_succ (d L : ℕ) [NeZero L] (kHat : LatticeSite d L → ℂ) (m : ℕ)
    (A : ∀ n : ℕ, LatticeSite d L → BosonSector d L n →L[ℂ] BosonSector d L n) (g : ℝ) :
    kernelInteractionSector d L kHat (m + 1) A g =
      (g : ℂ) • ∑ x : LatticeSite d L,
        (SymmetricFock.annihilSector m (localComboWave d L Finset.univ (fun _ y ↦ y)
          (fun u y ↦ fourierKernel d L kHat (u - y)) x)).adjoint ∘L A m x ∘L
        SymmetricFock.annihilSector m (localComboWave d L Finset.univ (fun _ y ↦ y)
          (fun u y ↦ fourierKernel d L kHat (u - y)) x) := by
  rw [kernelInteractionSector_def, extendedInteractionSector_succ]

/-- Fourier-kernel full Hamiltonian $H_g^{(N)} = H_0^{(N)} + H_{\mathrm{int}}^{(N)}$ on
`BosonSector d L N`. -/
def kernelHamiltonianSector (d L : ℕ) [NeZero L] (kHat : LatticeSite d L → ℂ) (N : ℕ)
    (A : ∀ n : ℕ, LatticeSite d L → BosonSector d L n →L[ℂ] BosonSector d L n) (g : ℝ) :
    BosonSector d L N →L[ℂ] BosonSector d L N :=
  kineticHamiltonianSector d L N + kernelInteractionSector d L kHat N A g

theorem kernelHamiltonianSector_def (d L : ℕ) [NeZero L] (kHat : LatticeSite d L → ℂ) (N : ℕ)
    (A : ∀ n : ℕ, LatticeSite d L → BosonSector d L n →L[ℂ] BosonSector d L n) (g : ℝ) :
    kernelHamiltonianSector d L kHat N A g =
      kineticHamiltonianSector d L N + kernelInteractionSector d L kHat N A g := by rfl

theorem sectorToCore_kernelInteractionSector (d L : ℕ) [NeZero L] (kHat : LatticeSite d L → ℂ)
    {A : ∀ n : ℕ, LatticeSite d L → BosonSector d L n →L[ℂ] BosonSector d L n}
    {AFock : LatticeSite d L → Module.End ℂ (FockCore d L)}
    (hA : ∀ n (x : LatticeSite d L) (φ : BosonSector d L n),
      sectorToCore d L n (A n x φ) = AFock x (sectorToCore d L n φ))
    (N : ℕ) (g : ℝ) (ψ : BosonSector d L N) :
    sectorToCore d L N (kernelInteractionSector d L kHat N A g ψ) =
      kernelInteractionFock d L kHat AFock g (sectorToCore d L N ψ) := by
  rw [kernelInteractionSector_def, kernelInteractionFock_eq_extendedInteractionFock]
  exact sectorToCore_extendedInteractionSector d L Finset.univ _ _ hA N g ψ

theorem sectorToCore_kernelHamiltonianSector (d L : ℕ) [NeZero L] (kHat : LatticeSite d L → ℂ)
    {A : ∀ n : ℕ, LatticeSite d L → BosonSector d L n →L[ℂ] BosonSector d L n}
    {AFock : LatticeSite d L → Module.End ℂ (FockCore d L)}
    (hA : ∀ n (x : LatticeSite d L) (φ : BosonSector d L n),
      sectorToCore d L n (A n x φ) = AFock x (sectorToCore d L n φ))
    (N : ℕ) (g : ℝ) (ψ : BosonSector d L N) :
    sectorToCore d L N (kernelHamiltonianSector d L kHat N A g ψ) =
      kernelHamiltonianFock d L kHat AFock g (sectorToCore d L N ψ) := by
  rw [kernelHamiltonianSector_def, kernelHamiltonianFock_def, add_apply, LinearMap.add_apply,
    map_add, sectorToCore_kineticHamiltonianSector,
    sectorToCore_kernelInteractionSector d L kHat hA]

private lemma sum_fourierKernel_mul_piAddChar (d L : ℕ) [NeZero L]
    (kHat : LatticeSite d L → ℂ) (x k : LatticeSite d L) :
    ∑ y : LatticeSite d L, fourierKernel d L kHat (x - y) * ZMod.piAddChar L k y =
      kHat k * ZMod.piAddChar L k x := by
  rw [← Equiv.sum_comp (Equiv.subLeft x)]
  have hchar (z : LatticeSite d L) :
      ZMod.piAddChar L k (x - z) = ZMod.piAddChar L k x * star (ZMod.piAddChar L k z) := by
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, ZMod.piAddChar_symm L k (-z),
      ← ZMod.star_piAddChar L z k, ZMod.piAddChar_symm L z k]
  calc ∑ z : LatticeSite d L,
        fourierKernel d L kHat (x - Equiv.subLeft x z) * ZMod.piAddChar L k (Equiv.subLeft x z)
      = (∑ z : LatticeSite d L, star (ZMod.piAddChar L k z) * fourierKernel d L kHat z) *
          ZMod.piAddChar L k x := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [Equiv.subLeft_apply, sub_sub_cancel, hchar z]; ring
    _ = kHat k * ZMod.piAddChar L k x := by rw [← ZMod.piDFT_apply, piDFT_fourierKernel]

/-- Momentum-space representation of the convolution annihilation operator:
$C_x = |\Lambda|^{-1/2} \sum_k \hat{K}(k) e^{i k \cdot x} \hat{a}_k$. -/
theorem kernelAnnihil_eq_sum_aMom (d L : ℕ) [NeZero L]
    (kHat : LatticeSite d L → ℂ) (x : LatticeSite d L) :
    kernelAnnihil d L kHat x =
      (((Real.sqrt (Fintype.card (LatticeSite d L)) : ℝ) : ℂ)⁻¹) •
        ∑ k : LatticeSite d L, (kHat k * ZMod.piAddChar L k x) • aMom d L k := by
  let c : ℂ := ((Real.sqrt (Fintype.card (LatticeSite d L)) : ℝ) : ℂ)⁻¹
  rw [kernelAnnihil_def]
  calc ∑ y : LatticeSite d L, fourierKernel d L kHat (x - y) • aSite d L y
      = ∑ y : LatticeSite d L, c • ∑ k : LatticeSite d L,
          (fourierKernel d L kHat (x - y) * ZMod.piAddChar L k y) • aMom d L k := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [aSite_eq_sum_aMom d L y, smul_comm, Finset.smul_sum]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ smul_smul _ _ _
    _ = c • ∑ k : LatticeSite d L,
          (∑ y : LatticeSite d L, fourierKernel d L kHat (x - y) * ZMod.piAddChar L k y) •
            aMom d L k := by
        rw [← Finset.smul_sum, Finset.sum_comm]
        congr 1; refine Finset.sum_congr rfl fun k _ ↦ by rw [Finset.sum_smul]
    _ = c • ∑ k : LatticeSite d L, (kHat k * ZMod.piAddChar L k x) • aMom d L k := by
        congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [sum_fourierKernel_mul_piAddChar d L kHat x k]

/-- Positivity of `kernelInteractionFock` for $g \ge 0$ and $A_x \ge 0$. -/
theorem kernelInteractionFock_nonneg (d L : ℕ) [NeZero L] (kHat : LatticeSite d L → ℂ)
    {A : LatticeSite d L → Module.End ℂ (FockCore d L)} {g : ℝ}
    (hg : 0 ≤ g) (hA : ∀ x : LatticeSite d L, 0 ≤ A x) :
    0 ≤ kernelInteractionFock d L kHat A g := by
  rw [kernelInteractionFock_eq_extendedInteractionFock]
  exact extendedInteractionFock_nonneg d L Finset.univ _ _ hg hA

/-- Positivity of `kernelInteractionSector` for $g \ge 0$ and $A_x \ge 0$. -/
theorem kernelInteractionSector_nonneg (d L : ℕ) [NeZero L] (kHat : LatticeSite d L → ℂ) (N : ℕ)
    {A : ∀ n : ℕ, LatticeSite d L → BosonSector d L n →L[ℂ] BosonSector d L n} {g : ℝ}
    (hg : 0 ≤ g) (hA : ∀ n (x : LatticeSite d L), 0 ≤ A n x) :
    0 ≤ kernelInteractionSector d L kHat N A g := by
  rw [kernelInteractionSector_def]
  exact extendedInteractionSector_nonneg d L Finset.univ _ _ N hg hA

/-- When $\hat{K}(0) = 0$, the Fourier-kernel annihilation operator $C_x$ annihilates
$\Phi_{\mathrm{BEC}}^{(N)}$ on `FockCore d L`. -/
theorem kernelAnnihil_phiBECFock_of_zero (d L : ℕ) [NeZero L]
    (kHat : LatticeSite d L → ℂ) (x : LatticeSite d L) (N : ℕ) (hk0 : kHat 0 = 0) :
    kernelAnnihil d L kHat x (phiBECFock d L N) = 0 := by
  rw [kernelAnnihil_eq_localComboAnnihil]
  refine localComboAnnihil_phiBECFock d L Finset.univ _ _ x N ?_
  rw [sum_fourierKernel_sub, hk0]

/-- When $\hat{K}(0) = 0$, `kernelInteractionFock` annihilates $\Phi_{\mathrm{BEC}}^{(N)}$. -/
theorem kernelInteractionFock_phiBECFock_of_zero (d L : ℕ) [NeZero L]
    (kHat : LatticeSite d L → ℂ) (A : LatticeSite d L → Module.End ℂ (FockCore d L))
    (g : ℝ) (N : ℕ) (hk0 : kHat 0 = 0) :
    kernelInteractionFock d L kHat A g (phiBECFock d L N) = 0 := by
  rw [kernelInteractionFock_eq_extendedInteractionFock]
  refine extendedInteractionFock_phiBECFock d L Finset.univ _ _ A g N fun x ↦ ?_
  rw [sum_fourierKernel_sub, hk0]

/-- When $\hat{K}(0) = 0$, `kernelInteractionSector` annihilates $\Phi_{\mathrm{BEC}}^{(N)}$ on
`BosonSector d L N`. -/
theorem kernelInteractionSector_phiBECSector_of_zero (d L : ℕ) [NeZero L]
    (kHat : LatticeSite d L → ℂ) (N : ℕ)
    (A : ∀ n : ℕ, LatticeSite d L → BosonSector d L n →L[ℂ] BosonSector d L n)
    (g : ℝ) (hk0 : kHat 0 = 0) :
    kernelInteractionSector d L kHat N A g (phiBECSector d L N) = 0 := by
  rw [kernelInteractionSector_def]
  refine extendedInteractionSector_phiBECSector d L Finset.univ _ _ N A g fun x ↦ ?_
  rw [sum_fourierKernel_sub, hk0]

/-- Ground-state energy zero for the Fourier-kernel interaction model when $\hat{K}(0) = 0$. -/
theorem kernelModel_groundEnergy (d L : ℕ) [NeZero L] (kHat : LatticeSite d L → ℂ) (N : ℕ)
    {A : ∀ n : ℕ, LatticeSite d L → BosonSector d L n →L[ℂ] BosonSector d L n} {g : ℝ}
    (hg : 0 ≤ g) (hA : ∀ n (x : LatticeSite d L), 0 ≤ A n x) (hk0 : kHat 0 = 0) :
    (((kernelHamiltonianSector d L kHat N A g : BosonSector d L N →L[ℂ] BosonSector d L N) :
        BosonSector d L N →ₗ[ℂ] BosonSector d L N).toPMap ⊤).groundEnergy = 0 :=
  kernelHamiltonianSector_def d L kHat N A g ▸
    groundEnergy_kinetic_add_of_nonneg d L N
      (kernelInteractionSector_nonneg d L kHat N hg hA)
      (kernelInteractionSector_phiBECSector_of_zero d L kHat N A g hk0)

/-- For the Fourier-kernel interaction model with $\hat{K}(0) = 0$, $g \ge 0$, and $A_x \ge 0$,
the complete BEC state $\Phi_{\mathrm{BEC}}^{(N)}$ is the unique (simple) ground state of
$H_0^{(N)} + g \sum_{x \in \Lambda} C_x^\dagger A_x C_x$. -/
theorem kernelModel_isSimpleGroundState (d L : ℕ) [NeZero L] (kHat : LatticeSite d L → ℂ) (N : ℕ)
    {A : ∀ n : ℕ, LatticeSite d L → BosonSector d L n →L[ℂ] BosonSector d L n} {g : ℝ}
    (hg : 0 ≤ g) (hA : ∀ n (x : LatticeSite d L), 0 ≤ A n x) (hk0 : kHat 0 = 0) :
    (((kernelHamiltonianSector d L kHat N A g : BosonSector d L N →L[ℂ] BosonSector d L N) :
        BosonSector d L N →ₗ[ℂ] BosonSector d L N).toPMap ⊤).IsSimpleGroundState
      ⟨phiBECSector d L N, trivial⟩ :=
  kernelHamiltonianSector_def d L kHat N A g ▸
    isSimpleGroundState_kinetic_add_of_nonneg d L N
      (kernelInteractionSector_nonneg d L kHat N hg hA)
      (kernelInteractionSector_phiBECSector_of_zero d L kHat N A g hk0)

theorem kernelModel_ker_eq_span (d L : ℕ) [NeZero L] (kHat : LatticeSite d L → ℂ) (N : ℕ)
    {A : ∀ n : ℕ, LatticeSite d L → BosonSector d L n →L[ℂ] BosonSector d L n} {g : ℝ}
    (hg : 0 ≤ g) (hA : ∀ n (x : LatticeSite d L), 0 ≤ A n x) (hk0 : kHat 0 = 0) :
    LinearMap.ker (kernelHamiltonianSector d L kHat N A g :
        BosonSector d L N →ₗ[ℂ] BosonSector d L N) =
      Submodule.span ℂ {phiBECSector d L N} := by
  ext ψ; rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, kernelHamiltonianSector_def]
  exact kinetic_add_eq_zero_iff_mem_span d L N
    (kernelInteractionSector_nonneg d L kHat N hg hA)
    (kernelInteractionSector_phiBECSector_of_zero d L kHat N A g hk0) ψ

/-- Fock-core formulation of BEC ground-state uniqueness for `kernelHamiltonianFock` under the
$N$-boson constraint $\sum_x n_x \Psi = N \Psi$ when $\hat{K}(0) = 0$. -/
theorem kernelModel_fock_constrained (d L : ℕ) [NeZero L] (kHat : LatticeSite d L → ℂ) (N : ℕ)
    {A : LatticeSite d L → Module.End ℂ (FockCore d L)} {g : ℝ}
    (hg : 0 ≤ g) (hA : ∀ x : LatticeSite d L, 0 ≤ A x) (hk0 : kHat 0 = 0)
    (Ψ : FockCore d L) (hN : totalNumberOp d L Ψ = (N : ℂ) • Ψ) :
    0 ≤ (⟪Ψ, kernelHamiltonianFock d L kHat A g Ψ⟫_ℂ).re ∧
      ((⟪Ψ, kernelHamiltonianFock d L kHat A g Ψ⟫_ℂ).re = 0 ↔
        ∃ c : ℂ, Ψ = c • phiBECFock d L N) ∧
      (‖Ψ‖ = 1 → ((⟪Ψ, kernelHamiltonianFock d L kHat A g Ψ⟫_ℂ).re = 0 ↔
        ∃ u : Circle, Ψ = (u : ℂ) • phiBECFock d L N)) :=
  kernelHamiltonianFock_def d L kHat A g ▸
    fock_constrained_kinetic_add_of_nonneg d L N
      (kernelInteractionFock_nonneg d L kHat hg hA)
      (kernelInteractionFock_phiBECFock_of_zero d L kHat A g N hk0) Ψ hN

/-- Joint intended-domain non-vacuity for `kernelModel_isSimpleGroundState`: across all
$d \ge 1, L \ge 2, N \ge 2, g > 0$, there exists a momentum profile $\hat{K}$ with $\hat{K}(0) = 0$
and positive local operators $A_x = n_x \ge 0$ such that the Fourier-kernel interaction is nonzero
and an orthogonal unit excited state has strictly positive total energy. -/
theorem kernelHamiltonianSector_nonvacuous {d L N : ℕ} [NeZero L] (hd : 1 ≤ d) (hL : 2 ≤ L)
    (hN : 2 ≤ N) {g : ℝ} (hg : 0 < g) :
    ∃ kHat : LatticeSite d L → ℂ, kHat 0 = 0 ∧
      kernelInteractionSector d L kHat N (siteNumberSector d L) g ≠ 0 ∧
      ∃ ψ : BosonSector d L N, ‖ψ‖ = 1 ∧ ⟪phiBECSector d L N, ψ⟫_ℂ = 0 ∧
        0 < (⟪ψ, kernelHamiltonianSector d L kHat N (siteNumberSector d L) g ψ⟫_ℂ).re := by
  let i₀ : Fin d := ⟨0, hd⟩
  let e₀ : LatticeSite d L := Pi.single i₀ 1
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by
    have hv := congr_arg ZMod.val (show (1 : ZMod L) = 0 by simpa [e₀] using congr_fun h0 i₀)
    rw [ZMod.val_one'' (by omega), ZMod.val_zero] at hv; omega
  let kHat : LatticeSite d L → ℂ := fun k ↦ 1 - ZMod.piAddChar L k e₀
  have hk0 : kHat 0 = 0 := by simp [kHat]
  obtain ⟨_, _, ψ_exc, hψ_norm, hψ_orth, _⟩ := hamiltonianSector_nonvacuous hd hL hN hg
  refine ⟨kHat, hk0, ?_, ψ_exc, hψ_norm, hψ_orth, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = m + 2 := ⟨N - 2, by omega⟩
    intro hzero
    let ψ_loc : BosonSector d L (m + 2) := SymmetricFock.symPow (m + 2) (siteBasisVec d L 0)
    have hcore0 : kernelInteractionFock d L kHat (numberSite d L) g
        (sectorToCore d L (m + 2) ψ_loc) = 0 := by
      rw [← sectorToCore_kernelInteractionSector d L kHat (sectorToCore_siteNumberSector d L),
        hzero, zero_apply, map_zero]
    have hann_diff : ∀ x : LatticeSite d L,
        kernelAnnihil d L kHat x = aSite d L x - aSite d L (x + e₀) := fun x ↦ by
      rw [kernelAnnihil_eq_sum_aMom, aSite_eq_sum_aMom, aSite_eq_sum_aMom, ← smul_sub,
        ← Finset.sum_sub_distrib]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← sub_smul]; congr 1; dsimp [kHat]
      rw [AddChar.map_add_eq_mul, ZMod.piAddChar_symm L k e₀, ZMod.piAddChar_symm L e₀ k]; ring
    have hcre_diff : ∀ x : LatticeSite d L,
        kernelCreate d L kHat x = aSiteDag d L x - aSiteDag d L (x + e₀) := fun x ↦ by
      ext Φ : 1; refine ext_inner_right ℂ fun Ξ ↦ ?_
      rw [inner_kernelCreate_left, hann_diff, LinearMap.sub_apply, LinearMap.sub_apply,
        inner_sub_left, inner_sub_right, inner_aSiteDag_left, inner_aSiteDag_left]
    have hterm_eq : ∀ x : LatticeSite d L,
        (kernelCreate d L kHat x * numberSite d L x * kernelAnnihil d L kHat x)
          (sectorToCore d L (m + 2) ψ_loc) =
          sectorToCore d L (m + 2) (interactionPairSector d L (m + 2) x (x + e₀) ψ_loc) :=
      fun x ↦ by
        have hxy : x ≠ x + e₀ := fun h ↦ he₀_ne (add_left_cancel ((add_zero x).trans h)).symm
        rw [sectorToCore_interactionPairSector d L (m + 2) hxy,
          interactionSummandFock_eq_factored d L hxy, hann_diff, hcre_diff, numberSite_def]
        simp only [end_mul_apply]
    have hsum_sec : sectorToCore d L (m + 2)
        ((g : ℂ) • (∑ x : LatticeSite d L,
          interactionPairSector d L (m + 2) x (x + e₀)) ψ_loc) = 0 := by
      rw [← hcore0, kernelInteractionFock_def, LinearMap.smul_apply, LinearMap.sum_apply,
        map_smul, sum_apply, map_sum]; congr 1
      exact Finset.sum_congr rfl fun x _ ↦ (hterm_eq x).symm
    have hsec0 : ((g : ℂ) • ∑ x : LatticeSite d L,
        interactionPairSector d L (m + 2) x (x + e₀)) ψ_loc = 0 :=
      (sectorToCore d L (m + 2)).injective (by simpa [smul_apply] using hsum_sec)
    let B := SymmetricFock.annihilSector m (siteBasisVec d L 0) ∘L
      SymmetricFock.annihilSector (m + 1) (siteBasisVec d L 0 - siteBasisVec d L e₀)
    have hB_apply : B ψ_loc =
        (((Real.sqrt (m + 1 + 1 : ℝ) : ℝ) : ℂ) * ((Real.sqrt (m + 1 : ℝ) : ℝ) : ℂ)) •
          SymmetricFock.symPow m (siteBasisVec d L 0) := by
      dsimp [B, ψ_loc]; rw [SymmetricFock.annihilSector_symPow, inner_sub_left,
        inner_siteBasisVec, inner_siteBasisVec, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h he₀_ne), sub_zero, mul_one, map_smul,
        SymmetricFock.annihilSector_symPow, inner_siteBasisVec,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one, smul_smul]; push_cast; rfl
    have hB_ne : B ψ_loc ≠ 0 := by
      rw [hB_apply]; refine smul_ne_zero (mul_ne_zero
        (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')
        (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')) fun hs0 ↦ ?_
      have hn : ‖SymmetricFock.symPow m (siteBasisVec d L 0)‖ = 1 := by simp
      rw [hs0, norm_zero] at hn; norm_num at hn
    have hpair0_pos : 0 < (⟪ψ_loc, interactionPairSector d L (m + 2) 0 e₀ ψ_loc⟫_ℂ).re := by
      rw [interactionPairSector_succ_succ]
      change 0 < (⟪ψ_loc, (B.adjoint ∘L B) ψ_loc⟫_ℂ).re
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
        inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
        Complex.ofReal_re]; exact sq_pos_of_pos (norm_pos_iff.mpr hB_ne)
    have hsum_pos : 0 < (⟪ψ_loc, ((g : ℂ) • ∑ x : LatticeSite d L,
        interactionPairSector d L (m + 2) x (x + e₀)) ψ_loc⟫_ℂ).re := by
      rw [smul_apply, inner_smul_right, Complex.re_ofReal_mul]; refine mul_pos hg ?_
      rw [sum_apply, inner_sum, Complex.re_sum,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : LatticeSite d L)), zero_add]
      have hrest : 0 ≤ ∑ x ∈ Finset.univ.erase (0 : LatticeSite d L),
          (⟪ψ_loc, interactionPairSector d L (m + 2) x (x + e₀) ψ_loc⟫_ℂ).re :=
        Finset.sum_nonneg fun x _ ↦
          (ContinuousLinearMap.nonneg_iff_isPositive.mp
            (interactionPairSector_nonneg d L (m + 2) x (x + e₀))).re_inner_nonneg_right ψ_loc
      linarith
    rw [hsec0, inner_zero_right, Complex.zero_re] at hsum_pos; exact lt_irrefl 0 hsum_pos
  · have hψ_not_span : ψ_exc ∉ Submodule.span ℂ {phiBECSector d L N} := fun hmem ↦ by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      have h0 := hψ_orth; rw [← hc, inner_smul_right, inner_self_eq_norm_sq_to_K,
        norm_phiBECSector] at h0; simp only [one_pow, RCLike.ofReal_one, mul_one] at h0
      rw [h0, zero_smul] at hc; rw [← hc, norm_zero] at hψ_norm; norm_num at hψ_norm
    have hnn : 0 ≤ kernelHamiltonianSector d L kHat N (siteNumberSector d L) g :=
      kernelHamiltonianSector_def d L kHat N (siteNumberSector d L) g ▸
        add_nonneg (kineticHamiltonianSector_nonneg d L N)
          (kernelInteractionSector_nonneg d L kHat N hg.le (siteNumberSector_nonneg d L))
    refine lt_of_le_of_ne ((ContinuousLinearMap.nonneg_iff_isPositive.mp hnn).re_inner_nonneg_right
      ψ_exc) (Ne.symm fun h0 ↦ hψ_not_span ?_)
    rw [kernelHamiltonianSector_def] at h0
    exact (re_inner_kinetic_add_eq_zero_iff_mem_span d L N
      (kernelInteractionSector_nonneg d L kHat N hg.le (siteNumberSector_nonneg d L))
      (kernelInteractionSector_phiBECSector_of_zero d L kHat N _ g hk0) ψ_exc).mp h0

/-! ### 2. Zero-Momentum Isolation, Repaired Occupation Identity, and Bose–Hubbard Limit -/

/-- Decomposition of $C_x$ into its $k = 0$ condensate mode and $k \ne 0$ excited modes:
$C_x = |\Lambda|^{-1/2} \hat{K}(0) \hat{a}_0
+ |\Lambda|^{-1/2} \sum_{k \ne 0} \hat{K}(k) e^{i k \cdot x} \hat{a}_k$. -/
theorem kernelAnnihil_eq_zero_mode_add_nonzero (d L : ℕ) [NeZero L]
    (kHat : LatticeSite d L → ℂ) (x : LatticeSite d L) :
    kernelAnnihil d L kHat x =
      (((Real.sqrt (Fintype.card (LatticeSite d L)) : ℝ) : ℂ)⁻¹ * kHat 0) • aMom d L 0 +
        (((Real.sqrt (Fintype.card (LatticeSite d L)) : ℝ) : ℂ)⁻¹) •
          ∑ k ∈ Finset.univ.erase 0, (kHat k * ZMod.piAddChar L k x) • aMom d L k := by
  rw [kernelAnnihil_eq_sum_aMom,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : LatticeSite d L)),
    ZMod.piAddChar_zero_left, AddChar.zero_apply, mul_one, smul_add, smul_smul]

/-- Operator sum identity for the zero-momentum site-number contribution:
$\sum_{x \in \Lambda} |\Lambda|^{-1} |\hat{K}(0)|^2 \hat{a}_0^\dagger n_x \hat{a}_0
= |\Lambda|^{-1} |\hat{K}(0)|^2 \hat{a}_0^\dagger (\sum_{x \in \Lambda} n_x) \hat{a}_0$. -/
theorem sum_zero_mode_siteNumber_eq_totalNumber (d L : ℕ) [NeZero L]
    (kHat : LatticeSite d L → ℂ) :
    ∑ x : LatticeSite d L,
        ((Fintype.card (LatticeSite d L) : ℂ)⁻¹ * (Complex.normSq (kHat 0) : ℂ)) •
          (aMomDag d L 0 * numberSite d L x * aMom d L 0) =
      ((Fintype.card (LatticeSite d L) : ℂ)⁻¹ * (Complex.normSq (kHat 0) : ℂ)) •
        (aMomDag d L 0 * totalNumberOp d L * aMom d L 0) := by
  rw [← Finset.smul_sum, totalNumberOp_def, Finset.mul_sum, Finset.sum_mul]

private lemma aMomDag_totalNumberOp_aMom_apply_of_totalNumber (d L : ℕ) [NeZero L]
    (N : ℕ) {Ψ : FockCore d L} (hΨ : totalNumberOp d L Ψ = (N : ℂ) • Ψ) :
    (aMomDag d L 0 * totalNumberOp d L * aMom d L 0) Ψ =
      ((N : ℂ) - 1) • ((aMomDag d L 0 * aMom d L 0) Ψ) := by
  rcases (totalNumberOp_eq_smul_iff_mem_range_sectorToCore d L N Ψ).mp hΨ with ⟨ψ, rfl⟩
  cases N with
  | zero => simp [aMom_eq_annihilCore]
  | succ m =>
    rw [end_mul_apply, end_mul_apply, end_mul_apply, aMom_eq_annihilCore,
      annihilCore_sectorToCore_succ, totalNumberOp_sectorToCore, map_smul]
    congr 1; push_cast; ring

/-- Sharp repaired $(N - 1)/|\Lambda|$ zero-momentum identity on any $N$-boson vector $\Psi$
satisfying $\left(\sum_{x \in \Lambda} n_x\right) \Psi = N \Psi$. -/
theorem sum_zero_mode_siteNumber_apply_of_totalNumber (d L : ℕ) [NeZero L]
    (kHat : LatticeSite d L → ℂ) (N : ℕ) {Ψ : FockCore d L}
    (hΨ : totalNumberOp d L Ψ = (N : ℂ) • Ψ) :
    (∑ x : LatticeSite d L,
        ((Fintype.card (LatticeSite d L) : ℂ)⁻¹ * (Complex.normSq (kHat 0) : ℂ)) •
          (aMomDag d L 0 * numberSite d L x * aMom d L 0)) Ψ =
      ((((N : ℂ) - 1) / (Fintype.card (LatticeSite d L) : ℂ)) *
        (Complex.normSq (kHat 0) : ℂ)) • ((aMomDag d L 0 * aMom d L 0) Ψ) := by
  rw [sum_zero_mode_siteNumber_eq_totalNumber, LinearMap.smul_apply,
    aMomDag_totalNumberOp_aMom_apply_of_totalNumber d L N hΨ, smul_smul]
  congr 1; rw [div_eq_mul_inv]; ring

/-- Real-$\hat{K}(0)$ specialization of `sum_zero_mode_siteNumber_apply_of_totalNumber`, where
$(\hat{K}(0))^2 = |\hat{K}(0)|^2$. -/
theorem sum_zero_mode_siteNumber_apply_of_im_zero (d L : ℕ) [NeZero L]
    (kHat : LatticeSite d L → ℂ) (hk : (kHat 0).im = 0) (N : ℕ) {Ψ : FockCore d L}
    (hΨ : totalNumberOp d L Ψ = (N : ℂ) • Ψ) :
    (∑ x : LatticeSite d L,
        ((Fintype.card (LatticeSite d L) : ℂ)⁻¹ * (kHat 0) ^ 2) •
          (aMomDag d L 0 * numberSite d L x * aMom d L 0)) Ψ =
      ((((N : ℂ) - 1) / (Fintype.card (LatticeSite d L) : ℂ)) * (kHat 0) ^ 2) •
        ((aMomDag d L 0 * aMom d L 0) Ψ) := by
  have hre : kHat 0 = ((kHat 0).re : ℂ) := by apply Complex.ext <;> simp [hk]
  have hsq : (kHat 0) ^ 2 = (Complex.normSq (kHat 0) : ℂ) := by
    rw [hre, Complex.normSq_ofReal]; push_cast; ring
  simp_rw [hsq]; exact sum_zero_mode_siteNumber_apply_of_totalNumber d L kHat N hΨ

/-- General disproof across all $d, L \ge 1$, $N \ge 1$, and real nonzero $\hat{K}(0) \ne 0$: on
the normalized $N$-boson state $\Phi_{\mathrm{BEC}}^{(N)}$ satisfying $\sum_x n_x \Psi = N \Psi$,
the zero-momentum site-number sum strictly differs from the literal $N / |\Lambda|$ formula. -/
theorem zero_mode_siteNumber_ne_N_div_card_of_pos (d L : ℕ) [NeZero L] {N : ℕ} (hN : 1 ≤ N)
    {kHat : LatticeSite d L → ℂ} (hk_im : (kHat 0).im = 0) (hk_ne : kHat 0 ≠ 0) :
    (∑ x : LatticeSite d L,
        ((Fintype.card (LatticeSite d L) : ℂ)⁻¹ * (kHat 0) ^ 2) •
          (aMomDag d L 0 * numberSite d L x * aMom d L 0)) (phiBECFock d L N) ≠
      (((N : ℂ) / (Fintype.card (LatticeSite d L) : ℂ)) * (kHat 0) ^ 2) •
        ((aMomDag d L 0 * aMom d L 0) (phiBECFock d L N)) := by
  intro hEq
  have htot : totalNumberOp d L (phiBECFock d L N) = (N : ℂ) • phiBECFock d L N := by
    rw [← sectorToCore_phiBECSector, totalNumberOp_sectorToCore]
  have hLHS := sum_zero_mode_siteNumber_apply_of_im_zero d L kHat hk_im N htot
  rw [hLHS, aMomDag_mul_aMom_zero_phiBECFock, smul_smul, smul_smul] at hEq
  have hsub : ((((N : ℂ) / (Fintype.card (LatticeSite d L) : ℂ)) * (kHat 0) ^ 2 * (N : ℂ)) -
      ((((N : ℂ) - 1) / (Fintype.card (LatticeSite d L) : ℂ)) * (kHat 0) ^ 2 * (N : ℂ))) •
      phiBECFock d L N = 0 := by rw [sub_smul, hEq, sub_self]
  have hphi_ne : phiBECFock d L N ≠ 0 := fun h0 ↦ by
    have hn := norm_phiBECFock d L N; rw [h0, norm_zero] at hn; norm_num at hn
  have hscalar0 := (smul_eq_zero.mp hsub).resolve_right hphi_ne
  have hsimp : (((N : ℂ) / (Fintype.card (LatticeSite d L) : ℂ)) * (kHat 0) ^ 2 * (N : ℂ)) -
      ((((N : ℂ) - 1) / (Fintype.card (LatticeSite d L) : ℂ)) * (kHat 0) ^ 2 * (N : ℂ)) =
      (N : ℂ) * (Fintype.card (LatticeSite d L) : ℂ)⁻¹ * (kHat 0) ^ 2 := by
    simp only [div_eq_mul_inv]; ring
  rw [hsimp] at hscalar0
  have hcard_ne : (Fintype.card (LatticeSite d L) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hcard_ne) (pow_ne_zero 2 hk_ne)
    hscalar0

/-- Concrete multi-boson counterexample ($d = 1, L = 3, N = 2, \hat{K} \equiv 1$,
$\Psi = \Phi_{\mathrm{BEC}}^{(2)}$) showing that the literal $N / |\Lambda|$ prefactor fails on the
normalized $2$-boson BEC state satisfying $\sum_x n_x \Psi = 2 \Psi$. -/
theorem zero_mode_siteNumber_ne_N_div_card :
    let kHat : LatticeSite 1 3 → ℂ := fun _ ↦ 1
    (∑ x : LatticeSite 1 3,
        ((Fintype.card (LatticeSite 1 3) : ℂ)⁻¹ * (kHat 0) ^ 2) •
          (aMomDag 1 3 0 * numberSite 1 3 x * aMom 1 3 0)) (phiBECFock 1 3 2) ≠
      (((2 : ℂ) / (Fintype.card (LatticeSite 1 3) : ℂ)) * (kHat 0) ^ 2) •
        ((aMomDag 1 3 0 * aMom 1 3 0) (phiBECFock 1 3 2)) := by
  intro kHat
  exact zero_mode_siteNumber_ne_N_div_card_of_pos 1 3 (N := 2) (by omega) (by simp [kHat])
    (by simp [kHat])

/-- For $\hat{K} \equiv 1$, the difference kernel satisfies $K(x - y) = \delta_{x,y}$. -/
theorem fourierKernel_const_one (d L : ℕ) [NeZero L] (x y : LatticeSite d L) :
    fourierKernel d L (fun _ ↦ 1) (x - y) = if x = y then 1 else 0 := by
  have hdft : (fun _ : LatticeSite d L ↦ (1 : ℂ)) = ZMod.piDFT (⇑(siteBasisVec d L 0)) := by
    funext m; rw [siteBasisVec_def, ZMod.piDFT_basisFun_zero]
  rw [fourierKernel_eq_piIDFT, hdft, ZMod.piIDFT_piDFT, siteBasisVec_apply]; simp [sub_eq_zero]

/-- For $\hat{K} \equiv 1$, the convolution annihilation operator reduces to $C_x = a_x$. -/
theorem kernelAnnihil_const_one (d L : ℕ) [NeZero L] (x : LatticeSite d L) :
    kernelAnnihil d L (fun _ ↦ 1) x = aSite d L x := by
  rw [kernelAnnihil_def, Finset.sum_eq_single x]
  · rw [fourierKernel_const_one]; simp
  · intro y _ hyx; rw [fourierKernel_const_one]; split_ifs with hxy
    · exact absurd hxy.symm hyx
    · exact zero_smul _ _
  · intro hx; exact absurd (Finset.mem_univ x) hx

/-- For $\hat{K} \equiv 1$, the convolution creation operator reduces to
$C_x^\dagger = a_x^\dagger$. -/
theorem kernelCreate_const_one (d L : ℕ) [NeZero L] (x : LatticeSite d L) :
    kernelCreate d L (fun _ ↦ 1) x = aSiteDag d L x := by
  rw [kernelCreate_def, Finset.sum_eq_single x]
  · rw [fourierKernel_const_one]; simp
  · intro y _ hyx; rw [fourierKernel_const_one]; split_ifs with hxy
    · exact absurd hxy.symm hyx
    · rw [map_zero, zero_smul]
  · intro hx; exact absurd (Finset.mem_univ x) hx

private lemma aSiteDag_mul_numberSite_mul_aSite (d L : ℕ) [NeZero L] (x : LatticeSite d L) :
    aSiteDag d L x * numberSite d L x * aSite d L x =
      numberSite d L x * (numberSite d L x - 1) := by
  have hcomm := commutator_aSite_aSiteDag d L x x
  simp only [Ring.lie_def, ↓reduceIte, ← numberSite_def] at hcomm
  have hsub : aSite d L x * aSiteDag d L x - 1 = numberSite d L x := by
    rw [eq_add_of_sub_eq hcomm, add_sub_cancel_left]
  calc aSiteDag d L x * numberSite d L x * aSite d L x
      = aSiteDag d L x * ((aSite d L x * aSiteDag d L x - 1) * aSite d L x) := by
        rw [hsub, mul_assoc]
    _ = aSiteDag d L x * (aSite d L x * aSiteDag d L x * aSite d L x - aSite d L x) := by
        rw [sub_mul, one_mul]
    _ = (aSiteDag d L x * aSite d L x) * (aSiteDag d L x * aSite d L x) -
          aSiteDag d L x * aSite d L x := by rw [mul_sub, ← mul_assoc, ← mul_assoc, ← mul_assoc]
    _ = numberSite d L x * (numberSite d L x - 1) := by rw [← numberSite_def, mul_sub, mul_one]

/-- Standard on-site Bose–Hubbard specialization: when $\hat{K} \equiv 1$ and $A_x = n_x$,
the Fourier-kernel interaction Hamiltonian equals $g \sum_{x \in \Lambda} n_x (n_x - 1)$. -/
theorem kernelInteractionFock_const_one_numberSite (d L : ℕ) [NeZero L] (g : ℝ) :
    kernelInteractionFock d L (fun _ ↦ 1) (numberSite d L) g =
      (g : ℂ) • ∑ x : LatticeSite d L, numberSite d L x * (numberSite d L x - 1) := by
  rw [kernelInteractionFock_def]; congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [kernelCreate_const_one, kernelAnnihil_const_one, aSiteDag_mul_numberSite_mul_aSite]

/-- Sector intertwining for the on-site Bose–Hubbard specialization $\hat{K} \equiv 1$,
$A_x = n_x$. -/
theorem sectorToCore_kernelInteractionSector_const_one (d L : ℕ) [NeZero L] (N : ℕ) (g : ℝ)
    (ψ : BosonSector d L N) :
    sectorToCore d L N (kernelInteractionSector d L (fun _ ↦ 1) N (siteNumberSector d L) g ψ) =
      ((g : ℂ) • ∑ x : LatticeSite d L, numberSite d L x * (numberSite d L x - 1))
        (sectorToCore d L N ψ) := by
  rw [sectorToCore_kernelInteractionSector d L (fun _ ↦ 1) (sectorToCore_siteNumberSector d L),
    kernelInteractionFock_const_one_numberSite]

end Papers.arxiv_2106_00863

end
