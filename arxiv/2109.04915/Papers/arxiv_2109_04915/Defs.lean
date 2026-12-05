module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michiel van den Berg, Andrea Malchiodi, "On
   some variational problems involving capacity, torsional rigidity, perimeter and measure",
   arXiv:2109.04915 (v2), https://arxiv.org/abs/2109.04915, DOI:
   https://doi.org/10.1515/acv-2021-0076. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.LogarithmicCapacity.Ellipse
public import PaperLib.Analysis.PDE.DirichletCapacity.WholeSpace
public import PaperLib.Analysis.Spectral.TorsionalRigidity.Ellipsoid
public import PaperLib.Geometry.Convex.InradiusPerimeter
public import PaperLib.Geometry.ConvexBoundary.ConvexPerimeter
public import TauCeti.Analysis.BoundedVariation.Perimeter

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.BoundedVariation.Convex

/-!
# Core Definitions and Admissible Classes (`arXiv:2109.04915v2`)

Defines the geometric and analytic functionals studied in van den Berg and Malchiodi (2022):
torsional rigidity `T_paper`, Newtonian capacity `newtonCap`, logarithmic capacity `logCap`,
perimeter `perim`, the variational quotients `G`, `H`, `G_alpha`, `H_alpha`, ellipsoid
eccentricity, and the admissible domain classes (`IsAdmissibleConvex`, `IsOpenEllipsoid`,
`IsBall`, `IsInApproxEllipsoidClass`, `g_eps`, `h_eps`), together with monotonicity and
positivity properties.
-/

open MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal

namespace Papers.arxiv_2109_04915

public section

noncomputable section

/-! ### 1. Dimension Constants -/

/-- Lebesgue measure `ω_d` of the unit ball in `ℝ^d`. -/
def omega (d : ℕ) : ℝ :=
  volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)

theorem omega_def (d : ℕ) :
    omega d = volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by rfl

theorem omega_pos (d : ℕ) : 0 < omega d := by
  rw [omega_def, measureReal_def]
  exact ENNReal.toReal_pos
    (isOpen_ball.measure_pos volume ⟨0, mem_ball_self zero_lt_one⟩).ne' measure_ball_lt_top.ne

theorem omega_eq_pi_gamma {d : ℕ} (hd : 1 ≤ d) :
    omega d = Real.pi ^ ((d : ℝ) / 2) / Real.Gamma (((d : ℝ) + 2) / 2) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [omega_def, measureReal_def, EuclideanSpace.volume_ball, ENNReal.ofReal_one, one_pow,
    one_mul, ENNReal.toReal_ofReal (by positivity)]
  simp only [Fintype.card_fin]
  have hpi : √Real.pi ^ d = Real.pi ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    congr 1; ring
  rw [hpi, show (d : ℝ) / 2 + 1 = ((d : ℝ) + 2) / 2 by ring]

theorem omega_two : omega 2 = Real.pi := by
  rw [omega_def, measureReal_def, EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_one, one_pow,
    one_mul, ENNReal.toReal_ofReal Real.pi_pos.le]

/-- Torsional rigidity `τ_d` of the unit ball in `ℝ^d`. -/
def tau (d : ℕ) : ℝ := omega d / ((d : ℝ) * ((d : ℝ) + 2))

theorem tau_def (d : ℕ) : tau d = omega d / ((d : ℝ) * ((d : ℝ) + 2)) := by rfl

theorem tau_pos {d : ℕ} (hd : 1 ≤ d) : 0 < tau d := by
  rw [tau_def]
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  exact div_pos (omega_pos d) (by positivity)

/-- Newtonian capacity `κ_d` of the closed unit ball in `ℝ^d` (`d ≥ 3`). -/
def kappa (d : ℕ) : ℝ := (d : ℝ) * ((d : ℝ) - 2) * omega d

theorem kappa_def (d : ℕ) : kappa d = (d : ℝ) * ((d : ℝ) - 2) * omega d := by rfl

theorem kappa_pos {d : ℕ} (hd : 3 ≤ d) : 0 < kappa d := by
  rw [kappa_def]
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  exact mul_pos (mul_pos (by linarith) (by linarith)) (omega_pos d)

theorem kappa_eq_pi_gamma {d : ℕ} (hd : 3 ≤ d) :
    kappa d = 4 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma (((d : ℝ) - 2) / 2) := by
  rw [kappa_def, omega_def, four_mul_pi_div_gamma_eq_newtonianUnitCap hd]

/-! ### 2. Torsional Rigidity, Capacities, and Perimeter -/

/-- Paper convention for torsional rigidity (`T(Ω) = (1/4) * TauCeti.PDE.torsionalRigidity Ω`). -/
def T_paper {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) : ℝ :=
  (4 : ℝ)⁻¹ * TauCeti.PDE.torsionalRigidity Ω

theorem T_paper_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    T_paper Ω = (4 : ℝ)⁻¹ * TauCeti.PDE.torsionalRigidity Ω := by rfl

theorem T_paper_nonneg {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) : 0 ≤ T_paper Ω :=
  mul_nonneg (by norm_num) (TauCeti.PDE.torsionalRigidity_nonneg Ω)

theorem T_paper_pos {d : ℕ} [NeZero d] (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) : 0 < T_paper Ω :=
  mul_pos (by norm_num) (TauCeti.PDE.torsionalRigidity_pos hbdd hne)

theorem T_paper_mono {d : ℕ} [NeZero d] {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin d))}
    (hsub : Ω₁ ≤ Ω₂) (hΩ₂ : Bornology.IsBounded (Ω₂ : Set (EuclideanSpace ℝ (Fin d)))) :
    T_paper Ω₁ ≤ T_paper Ω₂ :=
  mul_le_mul_of_nonneg_left (TauCeti.PDE.torsionalRigidity_mono hsub hΩ₂) (by norm_num)

/-- Newtonian capacity in `ℝ^d` (`d ≥ 3`). -/
def newtonCap {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  (MeasureTheory.dirichletCapacity (volume : Measure (EuclideanSpace ℝ (Fin d))) K ⊤).toReal

theorem newtonCap_def {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) :
    newtonCap K =
      (MeasureTheory.dirichletCapacity (volume : Measure (EuclideanSpace ℝ (Fin d))) K ⊤).toReal :=
  by rfl

theorem newtonCap_nonneg {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) : 0 ≤ newtonCap K :=
  ENNReal.toReal_nonneg

theorem newtonCap_mono {d : ℕ} {K₁ K₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hK : K₁ ⊆ K₂) (hK₂ : Bornology.IsBounded K₂) :
    newtonCap K₁ ≤ newtonCap K₂ :=
  ENNReal.toReal_mono (MeasureTheory.dirichletCapacity_lt_top_of_isBounded hK₂).ne
    (MeasureTheory.dirichletCapacity_mono_left volume hK ⊤)

/-- Planar logarithmic capacity transferred to `EuclideanSpace ℝ (Fin 2)`. -/
def logCap (K : Set (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  Complex.logCapacity (Complex.euclideanFinTwoEquivComplex '' K)

theorem logCap_def (K : Set (EuclideanSpace ℝ (Fin 2))) :
    logCap K = Complex.logCapacity (Complex.euclideanFinTwoEquivComplex '' K) := by rfl

theorem logCap_nonneg (K : Set (EuclideanSpace ℝ (Fin 2))) : 0 ≤ logCap K :=
  Complex.logCapacity_nonneg _

theorem logCap_closure (K : Set (EuclideanSpace ℝ (Fin 2))) :
    logCap (closure K) = logCap K := by
  have himg : Complex.euclideanFinTwoEquivComplex '' closure K =
      closure (Complex.euclideanFinTwoEquivComplex '' K) :=
    Complex.euclideanFinTwoEquivComplex.toHomeomorph.image_closure K
  rw [logCap_def, logCap_def, himg, Complex.logCapacity_closure]

theorem logCap_mono {K₁ K₂ : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : K₁ ⊆ K₂) (hK₂ : Bornology.IsBounded K₂) : logCap K₁ ≤ logCap K₂ :=
  Complex.logCapacity_mono (Set.image_mono hK)
    (Complex.euclideanFinTwoEquivComplex.lipschitzWith.isBounded_image hK₂)

/-- Euclidean perimeter `P(Ω)` in `ℝ^d`. -/
def perim {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  (TauCeti.perimeter volume ⊤ Ω).toReal

theorem perim_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    perim Ω = (TauCeti.perimeter volume ⊤ Ω).toReal := by rfl

theorem perim_nonneg {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) : 0 ≤ perim Ω :=
  ENNReal.toReal_nonneg

theorem perim_convex_mono {d : ℕ} {K L : Set (EuclideanSpace ℝ (Fin d))}
    (hK : Convex ℝ K) (hKL : K ⊆ L) (hL_meas : NullMeasurableSet L volume)
    (hL_fin : volume L ≠ ∞) (hL_per : TauCeti.perimeter volume ⊤ L ≠ ∞) :
    perim K ≤ perim L :=
  ENNReal.toReal_mono hL_per (Convex.perimeter_le_of_subset hK hKL hL_meas hL_fin)

/-! ### 3. Variational Functionals and Admissible Classes -/

/-- Variational functional `G(Ω) = T(Ω) * cap(closure Ω) / |Ω|^2` (`(e18)`). -/
def G {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) : ℝ :=
  T_paper Ω * newtonCap (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) /
    volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ 2

theorem G_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    G Ω = T_paper Ω * newtonCap (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) /
      volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ 2 := by rfl

theorem G_nonneg {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) : 0 ≤ G Ω :=
  div_nonneg (mul_nonneg (T_paper_nonneg Ω) (newtonCap_nonneg _)) (sq_nonneg _)

/-- Planar variational functional `H(Ω) = T(Ω)^{1/2} * cap(closure Ω) / |Ω|^{3/2}` (`(e64)`). -/
def H (Ω : Opens (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  Real.sqrt (T_paper Ω) * logCap (closure (Ω : Set (EuclideanSpace ℝ (Fin 2)))) /
    volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) ^ ((3 : ℝ) / 2)

theorem H_def (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    H Ω = Real.sqrt (T_paper Ω) * logCap (closure (Ω : Set (EuclideanSpace ℝ (Fin 2)))) /
      volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) ^ ((3 : ℝ) / 2) := by rfl

theorem H_nonneg (Ω : Opens (EuclideanSpace ℝ (Fin 2))) : 0 ≤ H Ω :=
  div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (logCap_nonneg _))
    (Real.rpow_nonneg measureReal_nonneg _)

/-- Interpolating perimeter-measure functional `G_α(Ω)` (`(e79)`) for `d ≥ 3`. -/
def G_alpha {d : ℕ} (α : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin d))) : ℝ :=
  T_paper Ω * newtonCap (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) /
    (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ α *
      perim (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ ((d : ℝ) * (2 - α) / ((d : ℝ) - 1)))

theorem G_alpha_def {d : ℕ} (α : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    G_alpha α Ω = T_paper Ω * newtonCap (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) /
      (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ α *
        perim (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ ((d : ℝ) * (2 - α) / ((d : ℝ) - 1))) := by
  rfl

theorem G_alpha_nonneg {d : ℕ} (α : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    0 ≤ G_alpha α Ω :=
  div_nonneg (mul_nonneg (T_paper_nonneg Ω) (newtonCap_nonneg _))
    (mul_nonneg (Real.rpow_nonneg measureReal_nonneg _) (Real.rpow_nonneg (perim_nonneg _) _))

/-- Planar interpolating perimeter-measure functional `H_α(Ω)` (`(e92)`). -/
def H_alpha (α : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  Real.sqrt (T_paper Ω) * logCap (closure (Ω : Set (EuclideanSpace ℝ (Fin 2)))) /
    (volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) ^ α *
      perim (Ω : Set (EuclideanSpace ℝ (Fin 2))) ^ (3 - 2 * α))

theorem H_alpha_def (α : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    H_alpha α Ω = Real.sqrt (T_paper Ω) * logCap (closure (Ω : Set (EuclideanSpace ℝ (Fin 2)))) /
      (volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) ^ α *
        perim (Ω : Set (EuclideanSpace ℝ (Fin 2))) ^ (3 - 2 * α)) := by rfl

theorem H_alpha_nonneg (α : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin 2))) : 0 ≤ H_alpha α Ω :=
  div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (logCap_nonneg _))
    (mul_nonneg (Real.rpow_nonneg measureReal_nonneg _) (Real.rpow_nonneg (perim_nonneg _) _))

/-- Ellipsoid eccentricity `C(a)` (`(e30)`), invariant under coordinate permutations. -/
def ellipsoidEccentricity {d : ℕ} [NeZero d] (a : Fin d → ℝ) : ℝ :=
  ((d : ℝ) - 1)⁻¹ * (∑ i : Fin d, (Finset.univ.sup' Finset.univ_nonempty a / a i) ^ 2 - 1)

theorem ellipsoidEccentricity_def {d : ℕ} [NeZero d] (a : Fin d → ℝ) :
    ellipsoidEccentricity a =
      ((d : ℝ) - 1)⁻¹ * (∑ i : Fin d, (Finset.univ.sup' Finset.univ_nonempty a / a i) ^ 2 - 1) :=
  by rfl

/-- Admissible nonempty open bounded convex domains in `ℝ^d`. -/
def IsAdmissibleConvex {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Prop :=
  (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty ∧
    Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
    Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin d)))

theorem isAdmissibleConvex_iff {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    IsAdmissibleConvex Ω ↔
      (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty ∧
        Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
        Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin d))) := by rfl

/-- Collection `𝔈_d` of open ellipsoids in `ℝ^d` (rigid motions of axis-aligned ellipsoids). -/
def IsOpenEllipsoid {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d)) (a : Fin d → ℝ),
    (∀ i, 0 < a i) ∧ Ω = TorsionalRigidity.mapOpens g (TorsionalRigidity.openEllipsoidOpen a)

theorem isOpenEllipsoid_iff {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    IsOpenEllipsoid Ω ↔
      ∃ (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d)) (a : Fin d → ℝ),
        (∀ i, 0 < a i) ∧
          Ω = TorsionalRigidity.mapOpens g (TorsionalRigidity.openEllipsoidOpen a) := by rfl

theorem IsOpenEllipsoid.isAdmissibleConvex {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpenEllipsoid Ω) : IsAdmissibleConvex Ω := by
  rcases hΩ with ⟨g, a, ha, rfl⟩
  exact ⟨TorsionalRigidity.nonempty_mapOpens g (TorsionalRigidity.nonempty_openEllipsoidOpen a),
    TorsionalRigidity.isBounded_mapOpens g (TorsionalRigidity.isBounded_openEllipsoidOpen ha),
    TorsionalRigidity.convex_mapOpens g (TorsionalRigidity.convex_openEllipsoidOpen a)⟩

/-- Open Euclidean ball predicate. -/
def IsBall {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ (x₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r ∧ Ω = TauCeti.PDE.ballOpen x₀ r

theorem isBall_iff {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    IsBall Ω ↔
      ∃ (x₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r ∧ Ω = TauCeti.PDE.ballOpen x₀ r := by rfl

theorem IsBall.isOpenEllipsoid {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} (hΩ : IsBall Ω) :
    IsOpenEllipsoid Ω := by
  rcases hΩ with ⟨x₀, r, hr, rfl⟩
  refine ⟨AffineIsometryEquiv.vaddConst ℝ x₀, fun _ ↦ r, fun _ ↦ hr, ?_⟩
  ext y
  simp only [SetLike.mem_coe, TauCeti.PDE.mem_ballOpen, TorsionalRigidity.mem_mapOpens,
    TorsionalRigidity.mem_openEllipsoidOpen, Metric.mem_ball, dist_eq_norm]
  have hv : (AffineIsometryEquiv.vaddConst ℝ x₀).symm y = y - x₀ := by
    simp [sub_eq_add_neg]
  rw [hv, ← sq_lt_sq₀ (norm_nonneg _) hr.le, EuclideanSpace.norm_sq_eq]
  simp_rw [Real.norm_eq_abs, sq_abs, div_pow, ← Finset.sum_div, div_lt_one (sq_pos_of_pos hr)]

theorem IsBall.isAdmissibleConvex {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} (hΩ : IsBall Ω) :
    IsAdmissibleConvex Ω :=
  hΩ.isOpenEllipsoid.isAdmissibleConvex

/-- Class `𝔈_d(ε)` of open convex sets with measure `ω_d` contained in an ellipsoid of measure
at most `ω_d (1 + ε)` (`(e42)`). -/
def IsInApproxEllipsoidClass {d : ℕ} (ε : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Prop :=
  Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
    volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) = omega d ∧
    ∃ E : Opens (EuclideanSpace ℝ (Fin d)),
      IsOpenEllipsoid E ∧ volume.real (E : Set (EuclideanSpace ℝ (Fin d))) ≤ omega d * (1 + ε) ∧
      Ω ≤ E

theorem isInApproxEllipsoidClass_iff {d : ℕ} (ε : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    IsInApproxEllipsoidClass ε Ω ↔
      Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
        volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) = omega d ∧
        ∃ E : Opens (EuclideanSpace ℝ (Fin d)),
          IsOpenEllipsoid E ∧
          volume.real (E : Set (EuclideanSpace ℝ (Fin d))) ≤ omega d * (1 + ε) ∧ Ω ≤ E := by rfl

theorem IsInApproxEllipsoidClass.isAdmissibleConvex {d : ℕ} {ε : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (hΩ : IsInApproxEllipsoidClass ε Ω) :
    IsAdmissibleConvex Ω := by
  rcases hΩ with ⟨hconv, hvol, E, hE, _, hΩE⟩
  have hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.1 hemp, measureReal_empty] at hvol
    linarith [omega_pos d]
  exact ⟨hne, hE.isAdmissibleConvex.2.1.subset hΩE, hconv⟩

theorem ballOpen_one_mem_approxEllipsoidClass {d : ℕ} {ε : ℝ} (hε : 0 ≤ ε) :
    IsInApproxEllipsoidClass ε (TauCeti.PDE.ballOpen (d := d) 0 1) := by
  refine ⟨by rw [TauCeti.PDE.coe_ballOpen]; exact convex_ball 0 1,
    by rw [TauCeti.PDE.coe_ballOpen, ← omega_def], TauCeti.PDE.ballOpen 0 1,
    IsBall.isOpenEllipsoid ⟨0, 1, zero_lt_one, rfl⟩, ?_, le_rfl⟩
  rw [TauCeti.PDE.coe_ballOpen, ← omega_def]
  exact le_mul_of_one_le_right (omega_pos d).le (by linarith)

/-- Supremum `𝔤_d(ε)` of `G` over `𝔈_d(ε)` (`(e44)`). -/
def g_eps {d : ℕ} (ε : ℝ) : ℝ :=
  sSup {x : ℝ | ∃ Ω : Opens (EuclideanSpace ℝ (Fin d)), IsInApproxEllipsoidClass ε Ω ∧ G Ω = x}

theorem g_eps_def {d : ℕ} (ε : ℝ) :
    g_eps (d := d) ε =
      sSup {x : ℝ | ∃ Ω : Opens (EuclideanSpace ℝ (Fin d)),
        IsInApproxEllipsoidClass ε Ω ∧ G Ω = x} := by rfl

/-- Supremum `𝔥(ε)` of `H` over `𝔈_2(ε)` (`(e70)`). -/
def h_eps (ε : ℝ) : ℝ :=
  sSup {x : ℝ | ∃ Ω : Opens (EuclideanSpace ℝ (Fin 2)), IsInApproxEllipsoidClass ε Ω ∧ H Ω = x}

theorem h_eps_def (ε : ℝ) :
    h_eps ε =
      sSup {x : ℝ | ∃ Ω : Opens (EuclideanSpace ℝ (Fin 2)),
        IsInApproxEllipsoidClass ε Ω ∧ H Ω = x} := by rfl

end

end

end Papers.arxiv_2109_04915
