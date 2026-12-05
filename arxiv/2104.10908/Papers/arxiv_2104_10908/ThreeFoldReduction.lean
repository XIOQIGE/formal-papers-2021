module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ana Silva, Eitan Ben Av, and Efi Efrati,
   "Explicit, time-reversible and symplectic integrator for Hamiltonians in isotropic uniformly
   curved geometries", arXiv:2104.10908v1 (2021-04-22), https://arxiv.org/abs/2104.10908.
   Original paper copyright (c) 2021 Ana Silva, Eitan Ben Av, and Efi Efrati, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legalcode:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import Papers.arxiv_2104_10908.SphericalHamiltonian

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Three-Fold Symmetric Reduction and Reduced Lagrangian Mechanics

Formalizes the first half of Supplementary Material Section II (`Finding an explicit solution`) of
Ana Silva, Eitan Ben Av, and Efi Efrati, *Explicit, time-reversible and symplectic integrator for
Hamiltonians in isotropic uniformly curved geometries* (`arXiv:2104.10908v1`), in Lean under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2104_10908.threeFoldTheta`, `Papers.arxiv_2104_10908.threeFoldPhi`,
  `Papers.arxiv_2104_10908.reducedPotential`,
  `Papers.arxiv_2104_10908.chordalDist_threeFold`,
  `Papers.arxiv_2104_10908.geodesicDist_threeFold`,
  `Papers.arxiv_2104_10908.benchmarkPairTerm_threeFold`,
  `Papers.arxiv_2104_10908.benchmarkH3_threeFold`: $\mathbb{Z}_3$-symmetric three-mass
  ansatz, chordal and geodesic distance reductions, and northern-hemisphere potential reduction.
* `Papers.arxiv_2104_10908.hasDerivAt_benchmarkH3_update_phi_threeFold`,
  `Papers.arxiv_2104_10908.hasDerivAt_benchmarkH3_update_theta_threeFold`: partial-derivative
  symmetry $\partial_{\varphi_i} H_3 = 0$ and $\partial_{\theta_i} H_3 = 2 V'(\theta)$ on the
  $\mathbb{Z}_3$-symmetric manifold.
* `Papers.arxiv_2104_10908.reducedLagrangian`, `Papers.arxiv_2104_10908.reducedAngMom`,
  `Papers.arxiv_2104_10908.reducedEnergy`, `Papers.arxiv_2104_10908.transformedPotential`,
  `Papers.arxiv_2104_10908.eulerLagrange_colatitude_iff`,
  `Papers.arxiv_2104_10908.hasDerivAt_firstIntegral_eq_zero`,
  `Papers.arxiv_2104_10908.firstIntegral_eq_reducedEnergy_sub_sq`,
  `Papers.arxiv_2104_10908.sq_deriv_cos_eq_transformed`: reduced Lagrangian mechanics,
  first integral, energy identification, and $\psi = \cos\theta$ transformation.

## Source correspondence

* `SBAE21_mai+SM.tex`, Supplementary Material Section II
  (`Finding an explicit solution`): `threeFoldTheta`, `threeFoldPhi`, `reducedPotential`,
  `chordalDist_threeFold`, `geodesicDist_threeFold`, `benchmarkPairTerm_threeFold`,
  `benchmarkH3_threeFold`, `hasDerivAt_benchmarkH3_update_phi_threeFold`,
  `hasDerivAt_benchmarkH3_update_theta_threeFold`, `reducedLagrangian`, `reducedAngMom`,
  `reducedEnergy`, `transformedPotential`, `eulerLagrange_colatitude_iff`,
  `hasDerivAt_firstIntegral_eq_zero`, `firstIntegral_eq_reducedEnergy_sub_sq`,
  `sq_deriv_cos_eq_transformed`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2104_10908

private lemma hasDerivAt_sq_real' (x : ℝ) : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
  simpa [sq] using ((hasDerivAt_id' x).fun_mul (hasDerivAt_id' x)).congr_deriv (by ring)

/-! ### 1. Three-Fold $\mathbb{Z}_3$-Symmetric Three-Mass Reduction -/

/-- Three-fold symmetric colatitude vector $(\theta, \theta, \theta)$ for three particles. -/
def threeFoldTheta (θ : ℝ) : Fin 3 → ℝ := fun _ ↦ θ

theorem threeFoldTheta_def (θ : ℝ) : threeFoldTheta θ = fun _ ↦ θ := rfl

@[simp, grind =] theorem threeFoldTheta_apply (θ : ℝ) (i : Fin 3) : threeFoldTheta θ i = θ := rfl

/-- Three-fold $\mathbb{Z}_3$-symmetric azimuthal vector
$(\varphi, \varphi + 2\pi / 3, \varphi + 4\pi / 3)$ for three particles. -/
noncomputable def threeFoldPhi (φ : ℝ) : Fin 3 → ℝ :=
  ![φ, φ + 2 * Real.pi / 3, φ + 4 * Real.pi / 3]

theorem threeFoldPhi_def (φ : ℝ) :
    threeFoldPhi φ = ![φ, φ + 2 * Real.pi / 3, φ + 4 * Real.pi / 3] := rfl

@[simp, grind =] theorem threeFoldPhi_zero (φ : ℝ) : threeFoldPhi φ 0 = φ := rfl

@[simp, grind =] theorem threeFoldPhi_one (φ : ℝ) :
    threeFoldPhi φ 1 = φ + 2 * Real.pi / 3 := rfl

@[simp, grind =] theorem threeFoldPhi_two (φ : ℝ) :
    threeFoldPhi φ 2 = φ + 4 * Real.pi / 3 := rfl

/-- Reduced one-dimensional colatitude potential
$V(\theta) = (\cos\theta - \cos\theta_0)^2 / \sin^2\theta$. -/
noncomputable def reducedPotential (θ₀ θ : ℝ) : ℝ :=
  (Real.cos θ - Real.cos θ₀) ^ 2 / Real.sin θ ^ 2

theorem reducedPotential_def (θ₀ θ : ℝ) :
    reducedPotential θ₀ θ = (Real.cos θ - Real.cos θ₀) ^ 2 / Real.sin θ ^ 2 := rfl

@[simp, grind =] theorem reducedPotential_self (θ : ℝ) : reducedPotential θ θ = 0 := by
  simp [reducedPotential_def]

theorem reducedPotential_nonneg (θ₀ θ : ℝ) : 0 ≤ reducedPotential θ₀ θ :=
  div_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Explicit derivative of `reducedPotential θ₀` away from the poles ($\sin\theta \neq 0$):
$V'(\theta) = 2 (\cos\theta - \cos\theta_0)(\cos\theta_0 \cos\theta - 1) / \sin^3\theta$. -/
theorem hasDerivAt_reducedPotential {θ : ℝ} (hsin : Real.sin θ ≠ 0) (θ₀ : ℝ) :
    HasDerivAt (reducedPotential θ₀)
      (2 * (Real.cos θ - Real.cos θ₀) * (Real.cos θ₀ * Real.cos θ - 1) / Real.sin θ ^ 3) θ := by
  rw [show reducedPotential θ₀ = fun θ' ↦ ((Real.cos θ' - Real.cos θ₀) / Real.sin θ') ^ 2 by
    ext θ'; rw [reducedPotential_def, div_pow]]
  have hq : HasDerivAt (fun θ' ↦ (Real.cos θ' - Real.cos θ₀) / Real.sin θ')
      ((Real.cos θ₀ * Real.cos θ - 1) / Real.sin θ ^ 2) θ :=
    (((Real.hasDerivAt_cos θ).sub_const (Real.cos θ₀)).div (Real.hasDerivAt_sin θ) hsin).congr_deriv
      (by field_simp [hsin]; linear_combination -Real.sin_sq_add_cos_sq θ)
  exact ((hasDerivAt_sq_real' _).comp θ hq).congr_deriv (by field_simp [hsin])

/-- Explicit `deriv` formula for `reducedPotential θ₀` away from the poles ($\sin\theta \neq 0$). -/
theorem deriv_reducedPotential {θ : ℝ} (hsin : Real.sin θ ≠ 0) (θ₀ : ℝ) :
    deriv (reducedPotential θ₀) θ =
      2 * (Real.cos θ - Real.cos θ₀) * (Real.cos θ₀ * Real.cos θ - 1) / Real.sin θ ^ 3 :=
  (hasDerivAt_reducedPotential hsin θ₀).deriv

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]; ring

private lemma cos_threeFoldPhi_sub (φ : ℝ) {i j : Fin 3} (hij : i ≠ j) :
    Real.cos (threeFoldPhi φ i - threeFoldPhi φ j) = -1 / 2 := by
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    threeFoldPhi_zero, threeFoldPhi_one, threeFoldPhi_two]
  · exact absurd rfl hij
  · rw [show φ - (φ + 2 * Real.pi / 3) = -(2 * Real.pi / 3) by ring, Real.cos_neg,
      cos_two_pi_div_three]
  · rw [show φ - (φ + 4 * Real.pi / 3) = 2 * Real.pi / 3 - 2 * Real.pi by ring,
      Real.cos_sub_two_pi, cos_two_pi_div_three]
  · rw [show φ + 2 * Real.pi / 3 - φ = 2 * Real.pi / 3 by ring, cos_two_pi_div_three]
  · exact absurd rfl hij
  · rw [show φ + 2 * Real.pi / 3 - (φ + 4 * Real.pi / 3) = -(2 * Real.pi / 3) by ring,
      Real.cos_neg, cos_two_pi_div_three]
  · rw [show φ + 4 * Real.pi / 3 - φ = -(2 * Real.pi / 3) + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_neg, cos_two_pi_div_three]
  · rw [show φ + 4 * Real.pi / 3 - (φ + 2 * Real.pi / 3) = 2 * Real.pi / 3 by ring,
      cos_two_pi_div_three]
  · exact absurd rfl hij

private lemma sum_sin_threeFoldPhi_sub (φ : ℝ) (i : Fin 3) :
    ∑ j ∈ Finset.univ.erase i, Real.sin (threeFoldPhi φ i - threeFoldPhi φ j) = 0 := by
  have hfull : ∑ j : Fin 3, Real.sin (threeFoldPhi φ i - threeFoldPhi φ j) = 0 := by
    rw [Fin.sum_univ_three]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      threeFoldPhi_zero, threeFoldPhi_one, threeFoldPhi_two, sub_self, Real.sin_zero]
    · rw [show φ - (φ + 2 * Real.pi / 3) = -(2 * Real.pi / 3) by ring,
        show φ - (φ + 4 * Real.pi / 3) = 2 * Real.pi / 3 - 2 * Real.pi by ring,
        Real.sin_sub_two_pi, Real.sin_neg]; ring
    · rw [show φ + 2 * Real.pi / 3 - φ = 2 * Real.pi / 3 by ring,
        show φ + 2 * Real.pi / 3 - (φ + 4 * Real.pi / 3) = -(2 * Real.pi / 3) by ring,
        Real.sin_neg]; ring
    · rw [show φ + 4 * Real.pi / 3 - φ = -(2 * Real.pi / 3) + 2 * Real.pi by ring,
        show φ + 4 * Real.pi / 3 - (φ + 2 * Real.pi / 3) = 2 * Real.pi / 3 by ring,
        Real.sin_add_two_pi, Real.sin_neg]; ring
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_self, Real.sin_zero, zero_add] at hfull
  exact hfull

/-- On the three-fold $\mathbb{Z}_3$-symmetric configuration with $\theta \in (0, \pi)$ and $0 < R$,
every distinct pair $i \neq j$ has Euclidean chordal distance $L^{3D} = \sqrt{3} R \sin\theta$. -/
theorem chordalDist_threeFold {R θ : ℝ} (hR : 0 < R) (hθ : θ ∈ Set.Ioo 0 Real.pi)
    (φ : ℝ) {i j : Fin 3} (hij : i ≠ j) :
    chordalDist R θ (threeFoldPhi φ i) θ (threeFoldPhi φ j) = Real.sqrt 3 * R * Real.sin θ := by
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  refine (sq_eq_sq₀ (chordalDist_nonneg _ _ _ _ _) (by positivity)).mp ?_
  rw [chordalDist_sq, inner_sphereUnitVec, cos_threeFoldPhi_sub φ hij, mul_pow, mul_pow,
    Real.sq_sqrt (by positivity)]
  linear_combination -2 * R ^ 2 * Real.sin_sq_add_cos_sq θ

/-- Strict domain bound $|(\sqrt{3} / 2) \sin\theta| < 1$ for all $\theta \in \mathbb{R}$, guarding
`Real.arcsin` away from its branch endpoints $\pm 1$. -/
theorem abs_sqrt_three_div_two_mul_sin_lt_one (θ : ℝ) :
    |(Real.sqrt 3 / 2) * Real.sin θ| < 1 := by
  have hsqrt : Real.sqrt 3 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [abs_mul, abs_of_nonneg (by positivity)]
  calc
    Real.sqrt 3 / 2 * |Real.sin θ| ≤ Real.sqrt 3 / 2 * 1 := by gcongr; exact Real.abs_sin_le_one θ
    _ < 1 := by linarith

/-- On the three-fold $\mathbb{Z}_3$-symmetric configuration with $\theta \in (0, \pi)$ and $0 < R$,
every distinct pair $i \neq j$ has spherical geodesic distance
$L^S = 2 R \arcsin((\sqrt{3} / 2) \sin\theta)$. -/
theorem geodesicDist_threeFold {R θ : ℝ} (hR : 0 < R) (hθ : θ ∈ Set.Ioo 0 Real.pi)
    (φ : ℝ) {i j : Fin 3} (hij : i ≠ j) :
    geodesicDist R θ (threeFoldPhi φ i) θ (threeFoldPhi φ j) =
      2 * R * Real.arcsin (Real.sqrt 3 / 2 * Real.sin θ) := by
  have hR_ne : R ≠ 0 := hR.ne'
  rw [geodesicDist_def, chordalDist_threeFold hR hθ φ hij]; congr 2; field_simp [hR_ne]

/-- For northern-hemisphere colatitudes $\theta \in (0, \pi / 2]$ and $0 < R$, every distinct
$\mathbb{Z}_3$-symmetric pair interaction reduces to `reducedPotential θ₀ θ`. -/
theorem benchmarkPairTerm_threeFold {R θ : ℝ} (hR : 0 < R) (hθ : θ ∈ Set.Ioc 0 (Real.pi / 2))
    (θ₀ φ : ℝ) {i j : Fin 3} (hij : i ≠ j) :
    benchmarkPairTerm θ₀ R θ (threeFoldPhi φ i) θ (threeFoldPhi φ j) = reducedPotential θ₀ θ := by
  have hθ_Ioo : θ ∈ Set.Ioo 0 Real.pi := ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩
  have hcos_nonneg : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hR_ne : R ≠ 0 := hR.ne'
  have hsqrt3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hratio : 2 * Real.sin (geodesicDist R θ (threeFoldPhi φ i) θ (threeFoldPhi φ j) / (2 * R)) /
      Real.sqrt 3 = Real.sin θ := by
    rw [sin_geodesicDist_div_two_mul hR, chordalDist_threeFold hR hθ_Ioo φ hij]
    field_simp [hR_ne, hsqrt3]
  rw [benchmarkPairTerm_def, hratio,
    show 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 by linear_combination -Real.sin_sq_add_cos_sq θ,
    Real.sqrt_sq hcos_nonneg, div_pow, reducedPotential_def]

/-- For northern-hemisphere colatitudes $\theta \in (0, \pi / 2]$ and $0 < R$, the full three-body
interaction energy `benchmarkH3` on the $\mathbb{Z}_3$-symmetric manifold equals
$6\,\mathrm{reducedPotential}(\theta_0, \theta)$. -/
theorem benchmarkH3_threeFold {R θ : ℝ} (hR : 0 < R) (hθ : θ ∈ Set.Ioc 0 (Real.pi / 2))
    (θ₀ φ : ℝ) :
    benchmarkH3 θ₀ R (threeFoldTheta θ) (threeFoldPhi φ) = 6 * reducedPotential θ₀ θ := by
  have hsum : ∀ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
      benchmarkPairTerm θ₀ R θ (threeFoldPhi φ i) θ (threeFoldPhi φ j) =
        2 * reducedPotential θ₀ θ := fun i ↦ by
    rw [Finset.sum_congr rfl fun j hj ↦
      benchmarkPairTerm_threeFold hR hθ θ₀ φ (Finset.mem_erase.mp hj).1.symm,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]; norm_num
  rw [benchmarkH3_def]; simp only [threeFoldTheta_apply, hsum, Finset.sum_const, Finset.card_fin]
  ring

private noncomputable def pairPotOfInner (θ₀ s : ℝ) : ℝ :=
  (Real.sqrt (1 - (2 / 3 : ℝ) * (1 - s)) - Real.cos θ₀) ^ 2 / ((2 / 3 : ℝ) * (1 - s))

private lemma benchmarkPairTerm_eq_pairPotOfInner {R : ℝ} (hR : 0 < R) (θ₀ θ₁ φ₁ θ₂ φ₂ : ℝ) :
    benchmarkPairTerm θ₀ R θ₁ φ₁ θ₂ φ₂ =
      pairPotOfInner θ₀ ⟪sphereUnitVec θ₁ φ₁, sphereUnitVec θ₂ φ₂⟫_ℝ := by
  rw [benchmarkPairTerm_def, div_pow, sq_two_mul_sin_geodesicDist_div_sqrt_three hR, pairPotOfInner]

private lemma hasDerivAt_pairPotOfInner (θ₀ : ℝ) {s : ℝ} (hs : s ∈ Set.Ioo (-1 / 2) 1) :
    let u := (2 / 3 : ℝ) * (1 - s)
    let c := Real.sqrt (1 - u)
    HasDerivAt (pairPotOfInner θ₀)
      (2 * (c - Real.cos θ₀) * (1 - c * Real.cos θ₀) / (3 * c * u ^ 2)) s := by
  dsimp only
  set u : ℝ := (2 / 3 : ℝ) * (1 - s); set c : ℝ := Real.sqrt (1 - u)
  have hu_pos : 0 < u := by dsimp [u]; linarith [hs.2]
  have h1u_pos : 0 < 1 - u := by dsimp [u]; linarith [hs.1]
  have hc_ne : c ≠ 0 := (Real.sqrt_pos.mpr h1u_pos).ne'
  have hu_ne : u ≠ 0 := hu_pos.ne'
  have hc_sq : c ^ 2 = 1 - u := Real.sq_sqrt h1u_pos.le
  have hdu : HasDerivAt (fun x : ℝ ↦ (2 / 3 : ℝ) * (1 - x)) (-2 / 3) s := by
    simpa using (((hasDerivAt_id' s).const_sub 1).const_mul (2 / 3 : ℝ)).congr_deriv (by ring)
  have hd1u : HasDerivAt (fun x : ℝ ↦ 1 - (2 / 3 : ℝ) * (1 - x)) (2 / 3) s := by
    simpa using (hdu.const_sub 1).congr_deriv (by ring)
  have hdc : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 - (2 / 3 : ℝ) * (1 - x))) (1 / (3 * c)) s :=
    (hd1u.sqrt h1u_pos.ne').congr_deriv (by change (2 / 3 : ℝ) / (2 * c) = 1 / (3 * c); field_simp)
  have hdsub := hdc.sub_const (Real.cos θ₀)
  have hdnum : HasDerivAt (fun x ↦ (Real.sqrt (1 - (2 / 3 : ℝ) * (1 - x)) - Real.cos θ₀) ^ 2)
      (2 * (c - Real.cos θ₀) * (1 / (3 * c))) s := by
    simpa [sq] using (hdsub.fun_mul hdsub).congr_deriv (by ring)
  refine (hdnum.div hdu hu_ne).congr_deriv ?_
  calc
    (2 * (c - Real.cos θ₀) * (1 / (3 * c)) * ((2 / 3 : ℝ) * (1 - s)) -
        (c - Real.cos θ₀) ^ 2 * (-2 / 3)) / ((2 / 3 : ℝ) * (1 - s)) ^ 2
      = 2 * (c - Real.cos θ₀) * (u + c * (c - Real.cos θ₀)) / (3 * c * u ^ 2) := by
          change (_ * u - _) / u ^ 2 = _; field_simp [hc_ne, hu_ne]; ring
    _ = 2 * (c - Real.cos θ₀) * (1 - c * Real.cos θ₀) / (3 * c * u ^ 2) := by
          rw [show u + c * (c - Real.cos θ₀) = 1 - c * Real.cos θ₀ by linear_combination hc_sq]

private lemma benchmarkH3_eq_two_mul_sum_add {M : ℕ} (θ₀ R : ℝ) (θ φ : Fin M → ℝ) (i : Fin M) :
    benchmarkH3 θ₀ R θ φ =
      2 * ∑ j ∈ Finset.univ.erase i, benchmarkPairTerm θ₀ R (θ i) (φ i) (θ j) (φ j) +
        ∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase a).erase i,
          benchmarkPairTerm θ₀ R (θ a) (φ a) (θ b) (φ b) := by
  rw [benchmarkH3_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hsplit : ∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase a,
        benchmarkPairTerm θ₀ R (θ a) (φ a) (θ b) (φ b) =
      ∑ a ∈ Finset.univ.erase i, (benchmarkPairTerm θ₀ R (θ i) (φ i) (θ a) (φ a) +
        ∑ b ∈ (Finset.univ.erase a).erase i,
          benchmarkPairTerm θ₀ R (θ a) (φ a) (θ b) (φ b)) :=
    Finset.sum_congr rfl fun a ha ↦ by
      have hi := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ha).1.symm, Finset.mem_univ i⟩
      rw [← Finset.add_sum_erase _ _ hi, benchmarkPairTerm_comm θ₀ R (θ a) (φ a) (θ i) (φ i)]
  rw [hsplit, Finset.sum_add_distrib]; ring

private lemma threeFold_inner_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    1 - (3 / 2 : ℝ) * Real.sin θ ^ 2 ∈ Set.Ioo (-1 / 2) 1 := by
  have hsin_sq_pos : 0 < Real.sin θ ^ 2 :=
    sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos]))
  have hcos_sq_pos : 0 < Real.cos θ ^ 2 :=
    sq_pos_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)
  exact ⟨by linarith [Real.sin_sq_add_cos_sq θ], by linarith⟩

/-- Azimuthal partial-derivative symmetry on the $\mathbb{Z}_3$-manifold: for
$\theta \in (0, \pi / 2)$, $\varphi \in \mathbb{R}$, $0 < R$, and every particle $i$, the partial
derivative $\partial_{\varphi_i} H_3$ vanishes identically. -/
theorem hasDerivAt_benchmarkH3_update_phi_threeFold {R θ : ℝ} (hR : 0 < R)
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) (θ₀ φ : ℝ) (i : Fin 3) :
    HasDerivAt
      (fun φ_i ↦ benchmarkH3 θ₀ R (threeFoldTheta θ) (Function.update (threeFoldPhi φ) i φ_i))
      0 (threeFoldPhi φ i) := by
  set s₀ : ℝ := 1 - (3 / 2 : ℝ) * Real.sin θ ^ 2
  set g' : ℝ := 2 * (Real.sqrt (1 - (2 / 3 : ℝ) * (1 - s₀)) - Real.cos θ₀) *
      (1 - Real.sqrt (1 - (2 / 3 : ℝ) * (1 - s₀)) * Real.cos θ₀) /
    (3 * Real.sqrt (1 - (2 / 3 : ℝ) * (1 - s₀)) * ((2 / 3 : ℝ) * (1 - s₀)) ^ 2)
  have hg : HasDerivAt (pairPotOfInner θ₀) g' s₀ :=
    hasDerivAt_pairPotOfInner θ₀ (threeFold_inner_mem_Ioo hθ)
  have hfun : (fun φ_i ↦ benchmarkH3 θ₀ R (threeFoldTheta θ)
        (Function.update (threeFoldPhi φ) i φ_i)) =
      fun φ_i ↦ 2 * ∑ j ∈ Finset.univ.erase i,
          pairPotOfInner θ₀ (Real.sin θ ^ 2 * Real.cos (φ_i - threeFoldPhi φ j) + Real.cos θ ^ 2) +
        ∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase a).erase i,
          benchmarkPairTerm θ₀ R θ (threeFoldPhi φ a) θ (threeFoldPhi φ b) := by
    ext φ_i
    rw [benchmarkH3_eq_two_mul_sum_add θ₀ R (threeFoldTheta θ)
      (Function.update (threeFoldPhi φ) i φ_i) i]
    congr 1
    · congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [threeFoldTheta_apply, threeFoldTheta_apply, Function.update_self,
        Function.update_of_ne (Finset.mem_erase.mp hj).1, benchmarkPairTerm_eq_pairPotOfInner hR,
        inner_sphereUnitVec]; ring_nf
    · exact Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ by
        rw [threeFoldTheta_apply, threeFoldTheta_apply,
          Function.update_of_ne (Finset.mem_erase.mp ha).1,
          Function.update_of_ne (Finset.mem_erase.mp hb).1]
  rw [hfun]
  have hsum : HasDerivAt (fun φ_i ↦ ∑ j ∈ Finset.univ.erase i, pairPotOfInner θ₀
        (Real.sin θ ^ 2 * Real.cos (φ_i - threeFoldPhi φ j) + Real.cos θ ^ 2))
      (∑ j ∈ Finset.univ.erase i,
        g' * -(Real.sin θ ^ 2 * Real.sin (threeFoldPhi φ i - threeFoldPhi φ j)))
      (threeFoldPhi φ i) := HasDerivAt.fun_sum fun j hj ↦ by
    have hs_eq : Real.sin θ ^ 2 * Real.cos (threeFoldPhi φ i - threeFoldPhi φ j) +
        Real.cos θ ^ 2 = s₀ := by
      rw [cos_threeFoldPhi_sub φ (Finset.mem_erase.mp hj).1.symm]
      dsimp [s₀]; linear_combination Real.sin_sq_add_cos_sq θ
    have hd_in : HasDerivAt (fun φ_i ↦ Real.sin θ ^ 2 * Real.cos (φ_i - threeFoldPhi φ j) +
          Real.cos θ ^ 2)
        (-(Real.sin θ ^ 2 * Real.sin (threeFoldPhi φ i - threeFoldPhi φ j)))
        (threeFoldPhi φ i) :=
      ((((hasDerivAt_id' _).sub_const _).cos.const_mul (Real.sin θ ^ 2)).add_const _).congr_deriv
        (by ring)
    have hg_at : HasDerivAt (pairPotOfInner θ₀) g'
        (Real.sin θ ^ 2 * Real.cos (threeFoldPhi φ i - threeFoldPhi φ j) + Real.cos θ ^ 2) := by
      rw [hs_eq]; exact hg
    exact hg_at.comp (threeFoldPhi φ i) hd_in
  refine ((hsum.const_mul 2).add_const _).congr_deriv ?_
  have hfactor : ∑ j ∈ Finset.univ.erase i,
      g' * -(Real.sin θ ^ 2 * Real.sin (threeFoldPhi φ i - threeFoldPhi φ j)) =
      -(g' * Real.sin θ ^ 2) *
        ∑ j ∈ Finset.univ.erase i, Real.sin (threeFoldPhi φ i - threeFoldPhi φ j) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfactor, sum_sin_threeFoldPhi_sub, mul_zero, mul_zero]

/-- Colatitude partial-derivative reduction on the $\mathbb{Z}_3$-manifold: for
$\theta \in (0, \pi / 2)$, $\varphi \in \mathbb{R}$, $0 < R$, and every particle $i$, the partial
derivative $\partial_{\theta_i} H_3$ equals $2 V'(\theta)$. -/
theorem hasDerivAt_benchmarkH3_update_theta_threeFold {R θ : ℝ} (hR : 0 < R)
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) (θ₀ φ : ℝ) (i : Fin 3) :
    HasDerivAt
      (fun θ_i ↦ benchmarkH3 θ₀ R (Function.update (threeFoldTheta θ) i θ_i) (threeFoldPhi φ))
      (2 * deriv (reducedPotential θ₀) θ) θ := by
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  set s₀ : ℝ := 1 - (3 / 2 : ℝ) * Real.sin θ ^ 2
  have hu_eq : (2 / 3 : ℝ) * (1 - s₀) = Real.sin θ ^ 2 := by dsimp [s₀]; ring
  have hc_eq : Real.sqrt (1 - (2 / 3 : ℝ) * (1 - s₀)) = Real.cos θ := by
    rw [hu_eq, show 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 by
      linear_combination -Real.sin_sq_add_cos_sq θ, Real.sqrt_sq hcos_pos.le]
  set g' : ℝ := 2 * (Real.cos θ - Real.cos θ₀) * (1 - Real.cos θ * Real.cos θ₀) /
    (3 * Real.cos θ * (Real.sin θ ^ 2) ^ 2)
  have hg : HasDerivAt (pairPotOfInner θ₀) g' s₀ :=
    (hasDerivAt_pairPotOfInner θ₀ (threeFold_inner_mem_Ioo hθ)).congr_deriv
      (by dsimp only [g']; rw [hc_eq, hu_eq])
  have hfun : (fun θ_i ↦ benchmarkH3 θ₀ R (Function.update (threeFoldTheta θ) i θ_i)
        (threeFoldPhi φ)) =
      fun θ_i ↦ 2 * ∑ j ∈ Finset.univ.erase i,
          pairPotOfInner θ₀ (Real.sin θ_i * Real.sin θ *
            Real.cos (threeFoldPhi φ i - threeFoldPhi φ j) + Real.cos θ_i * Real.cos θ) +
        ∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase a).erase i,
          benchmarkPairTerm θ₀ R θ (threeFoldPhi φ a) θ (threeFoldPhi φ b) := by
    ext θ_i
    rw [benchmarkH3_eq_two_mul_sum_add θ₀ R (Function.update (threeFoldTheta θ) i θ_i)
      (threeFoldPhi φ) i]
    congr 1
    · congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Function.update_self, Function.update_of_ne (Finset.mem_erase.mp hj).1,
        threeFoldTheta_apply, benchmarkPairTerm_eq_pairPotOfInner hR, inner_sphereUnitVec]
    · exact Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ by
        rw [Function.update_of_ne (Finset.mem_erase.mp ha).1,
          Function.update_of_ne (Finset.mem_erase.mp hb).1, threeFoldTheta_apply,
          threeFoldTheta_apply]
  rw [hfun]
  have hsum : HasDerivAt (fun θ_i ↦ ∑ j ∈ Finset.univ.erase i, pairPotOfInner θ₀
        (Real.sin θ_i * Real.sin θ * Real.cos (threeFoldPhi φ i - threeFoldPhi φ j) +
          Real.cos θ_i * Real.cos θ))
      (∑ _j ∈ Finset.univ.erase i, g' * (-(3 / 2 : ℝ) * Real.sin θ * Real.cos θ)) θ :=
    HasDerivAt.fun_sum fun j hj ↦ by
      have hcos_ij := cos_threeFoldPhi_sub φ (Finset.mem_erase.mp hj).1.symm
      have hs_eq : Real.sin θ * Real.sin θ * Real.cos (threeFoldPhi φ i - threeFoldPhi φ j) +
          Real.cos θ * Real.cos θ = s₀ := by
        rw [hcos_ij]; dsimp [s₀]; linear_combination Real.sin_sq_add_cos_sq θ
      have hd_in : HasDerivAt (fun θ_i ↦ Real.sin θ_i * Real.sin θ *
            Real.cos (threeFoldPhi φ i - threeFoldPhi φ j) + Real.cos θ_i * Real.cos θ)
          (-(3 / 2 : ℝ) * Real.sin θ * Real.cos θ) θ :=
        (((((Real.hasDerivAt_sin θ).mul_const (Real.sin θ)).mul_const _).fun_add
          ((Real.hasDerivAt_cos θ).mul_const (Real.cos θ)))).congr_deriv (by rw [hcos_ij]; ring)
      have hg_at : HasDerivAt (pairPotOfInner θ₀) g'
          (Real.sin θ * Real.sin θ * Real.cos (threeFoldPhi φ i - threeFoldPhi φ j) +
            Real.cos θ * Real.cos θ) := by rw [hs_eq]; exact hg
      exact hg_at.comp θ hd_in
  refine ((HasDerivAt.const_mul 2 hsum).add_const _).congr_deriv ?_
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
    deriv_reducedPotential hsin_pos.ne' θ₀]
  dsimp [g']
  have hsin_ne : Real.sin θ ≠ 0 := hsin_pos.ne'
  have hcos_ne : Real.cos θ ≠ 0 := hcos_pos.ne'
  norm_num; field_simp [hsin_ne, hcos_ne]; ring

/-! ### 2. Reduced Lagrangian Mechanics and First Integrals -/

/-- Reduced two-degree-of-freedom Lagrangian
$\mathcal{L} = \dot{\theta}^2 + \sin^2\theta\,\dot{\varphi}^2 - V(\theta)$ of the
$\mathbb{Z}_3$-symmetric three-mass spherical system. -/
noncomputable def reducedLagrangian (θ₀ θ θDot φDot : ℝ) : ℝ :=
  θDot ^ 2 + Real.sin θ ^ 2 * φDot ^ 2 - reducedPotential θ₀ θ

theorem reducedLagrangian_def (θ₀ θ θDot φDot : ℝ) :
    reducedLagrangian θ₀ θ θDot φDot =
      θDot ^ 2 + Real.sin θ ^ 2 * φDot ^ 2 - reducedPotential θ₀ θ := rfl

/-- Conserved reduced angular momentum $L = \sin^2\theta\,\dot{\varphi}$. -/
noncomputable def reducedAngMom (θ φDot : ℝ) : ℝ := Real.sin θ ^ 2 * φDot

theorem reducedAngMom_def (θ φDot : ℝ) : reducedAngMom θ φDot = Real.sin θ ^ 2 * φDot := rfl

/-- Reduced mechanical energy
$E_0 = \dot{\theta}^2 + \sin^2\theta\,\dot{\varphi}^2 + V(\theta)$. -/
noncomputable def reducedEnergy (θ₀ θ θDot φDot : ℝ) : ℝ :=
  θDot ^ 2 + Real.sin θ ^ 2 * φDot ^ 2 + reducedPotential θ₀ θ

theorem reducedEnergy_def (θ₀ θ θDot φDot : ℝ) :
    reducedEnergy θ₀ θ θDot φDot =
      θDot ^ 2 + Real.sin θ ^ 2 * φDot ^ 2 + reducedPotential θ₀ θ := rfl

/-- Transformed quadratic potential $U(\psi) = (\psi - \psi_0)^2$ in the variable
$\psi = \cos\theta$. -/
def transformedPotential (ψ₀ ψ : ℝ) : ℝ := (ψ - ψ₀) ^ 2

theorem transformedPotential_def (ψ₀ ψ : ℝ) : transformedPotential ψ₀ ψ = (ψ - ψ₀) ^ 2 := rfl

/-- Exact polynomialization identity $U(\cos\theta) = V(\theta)\sin^2\theta$ away from the poles
($\sin\theta \neq 0$). -/
theorem transformedPotential_cos {θ : ℝ} (hsin : Real.sin θ ≠ 0) (θ₀ : ℝ) :
    transformedPotential (Real.cos θ₀) (Real.cos θ) = reducedPotential θ₀ θ * Real.sin θ ^ 2 := by
  rw [transformedPotential_def, reducedPotential_def, div_mul_cancel₀ _ (pow_ne_zero 2 hsin)]

/-- Equivalence between the Supplementary Material colatitude Euler–Lagrange equation
$2 \sin(\theta)^{-2} \cot(\theta) L^2 - V'(\theta) - 2 \ddot{\theta} = 0$ and the explicit
second-order ODE for $\theta(t)$ when $\theta(t) \in (0, \pi)$ and $\dot{\theta}$ is differentiable
at $t$. -/
theorem eulerLagrange_colatitude_iff {θ : ℝ → ℝ} {θ₀ L t : ℝ}
    (hθ : θ t ∈ Set.Ioo 0 Real.pi) (hθ2 : DifferentiableAt ℝ (deriv θ) t) :
    2 * (Real.sin (θ t))⁻¹ ^ 2 * Real.cot (θ t) * L ^ 2 -
        deriv (reducedPotential θ₀) (θ t) - 2 * deriv (deriv θ) t = 0 ↔
      HasDerivAt (deriv θ)
        (L ^ 2 * Real.cos (θ t) / Real.sin (θ t) ^ 3 -
          (1 / 2 : ℝ) * deriv (reducedPotential θ₀) (θ t)) t := by
  have hsin_ne : Real.sin (θ t) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have hcot_term : 2 * (Real.sin (θ t))⁻¹ ^ 2 * Real.cot (θ t) * L ^ 2 =
      2 * (L ^ 2 * Real.cos (θ t) / Real.sin (θ t) ^ 3) := by
    rw [Real.cot_eq_cos_div_sin]; field_simp [hsin_ne]
  exact ⟨fun hel ↦ hθ2.hasDerivAt.congr_deriv (by rw [hcot_term] at hel; linarith),
    fun hd ↦ by rw [hcot_term, hd.deriv]; ring⟩

/-- First integral of the colatitude Euler–Lagrange ODE: along any curve with
$\theta(t) \in (0, \pi)$ satisfying the colatitude ODE, the quantity
$V(\theta(t)) + L^2 \cot^2(\theta(t)) + \dot{\theta}(t)^2$ has zero time derivative at $t$. -/
theorem hasDerivAt_firstIntegral_eq_zero {θ : ℝ → ℝ} {θ₀ L t : ℝ}
    (hθ : θ t ∈ Set.Ioo 0 Real.pi) (hθ1 : DifferentiableAt ℝ θ t)
    (hode : HasDerivAt (deriv θ)
      (L ^ 2 * Real.cos (θ t) / Real.sin (θ t) ^ 3 -
        (1 / 2 : ℝ) * deriv (reducedPotential θ₀) (θ t)) t) :
    HasDerivAt
      (fun s ↦ reducedPotential θ₀ (θ s) + L ^ 2 * Real.cot (θ s) ^ 2 + deriv θ s ^ 2) 0 t := by
  have hsin_ne : Real.sin (θ t) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have hdV := (hasDerivAt_reducedPotential hsin_ne θ₀).differentiableAt.hasDerivAt.comp t
    hθ1.hasDerivAt
  have hdcot : HasDerivAt Real.cot (-1 / Real.sin (θ t) ^ 2) (θ t) := by
    rw [show Real.cot = fun x ↦ Real.cos x / Real.sin x from funext Real.cot_eq_cos_div_sin]
    refine ((Real.hasDerivAt_cos (θ t)).div (Real.hasDerivAt_sin (θ t)) hsin_ne).congr_deriv ?_
    field_simp [hsin_ne]; linear_combination -Real.sin_sq_add_cos_sq (θ t)
  have hdcot2 := (((hasDerivAt_sq_real' (Real.cot (θ t))).comp (θ t) hdcot).comp t
    hθ1.hasDerivAt).const_mul (L ^ 2)
  have hdθ2 := (hasDerivAt_sq_real' (deriv θ t)).comp t hode
  refine ((hdV.fun_add hdcot2).fun_add hdθ2).congr_deriv ?_
  rw [Real.cot_eq_cos_div_sin]; field_simp [hsin_ne]; ring

/-- Identification of the first integral
$c_1 = V(\theta) + L^2 (\sin^{-2}\theta - 1) + \dot{\theta}^2$ with $E_0 - L^2$ under
angular-momentum conservation $\sin^2\theta\,\dot{\varphi} = L$. -/
theorem firstIntegral_eq_reducedEnergy_sub_sq {θ φ : ℝ → ℝ} {θ₀ L t : ℝ}
    (hθ : θ t ∈ Set.Ioo 0 Real.pi) (hL : reducedAngMom (θ t) (deriv φ t) = L) :
    reducedPotential θ₀ (θ t) + L ^ 2 * Real.cot (θ t) ^ 2 + deriv θ t ^ 2 =
      reducedPotential θ₀ (θ t) + L ^ 2 * ((Real.sin (θ t) ^ 2)⁻¹ - 1) + deriv θ t ^ 2 ∧
    reducedPotential θ₀ (θ t) + L ^ 2 * ((Real.sin (θ t) ^ 2)⁻¹ - 1) + deriv θ t ^ 2 =
      reducedEnergy θ₀ (θ t) (deriv θ t) (deriv φ t) - L ^ 2 := by
  have hsin_ne : Real.sin (θ t) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have hcot_sq : Real.cot (θ t) ^ 2 = (Real.sin (θ t) ^ 2)⁻¹ - 1 := by
    rw [Real.cot_eq_cos_div_sin, div_pow, inv_eq_one_div,
      show Real.cos (θ t) ^ 2 = 1 - Real.sin (θ t) ^ 2 by
        linear_combination Real.sin_sq_add_cos_sq (θ t)]
    field_simp [hsin_ne]
  refine ⟨by rw [hcot_sq], ?_⟩
  rw [reducedEnergy_def, ← hL, reducedAngMom_def]; field_simp [hsin_ne]; ring

/-- Transformed first-order ODE for $\psi(t) := \cos(\theta(t))$:
$\dot{\psi}(t)^2 = E_0 - L^2 - E_0 \psi(t)^2 - U(\psi(t))$. -/
theorem sq_deriv_cos_eq_transformed {θ φ : ℝ → ℝ} {θ₀ L E₀ t : ℝ}
    (hθ : θ t ∈ Set.Ioo 0 Real.pi) (hθ1 : DifferentiableAt ℝ θ t)
    (hL : reducedAngMom (θ t) (deriv φ t) = L)
    (hE : reducedEnergy θ₀ (θ t) (deriv θ t) (deriv φ t) = E₀) :
    let ψ := fun s ↦ Real.cos (θ s)
    (deriv ψ t) ^ 2 =
      E₀ - L ^ 2 - E₀ * (ψ t) ^ 2 - transformedPotential (Real.cos θ₀) (ψ t) := by
  dsimp only
  have hsin_ne : Real.sin (θ t) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have hdψ : HasDerivAt (fun s ↦ Real.cos (θ s)) (-Real.sin (θ t) * deriv θ t) t :=
    (Real.hasDerivAt_cos (θ t)).comp t hθ1.hasDerivAt
  rw [hdψ.deriv, transformedPotential_cos hsin_ne θ₀, ← hE, ← hL, reducedEnergy_def,
    reducedAngMom_def]
  linear_combination (deriv θ t ^ 2 + Real.sin (θ t) ^ 2 * deriv φ t ^ 2 +
    reducedPotential θ₀ (θ t)) * Real.sin_sq_add_cos_sq (θ t)

end Papers.arxiv_2104_10908
