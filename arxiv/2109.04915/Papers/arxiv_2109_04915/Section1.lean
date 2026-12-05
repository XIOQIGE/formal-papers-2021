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

public import PaperLib.Analysis.PDE.DirichletCapacity.Isoperimetric
public import PaperLib.Analysis.SobolevSymmetrization.PolyaSzego
public import Papers.arxiv_2109_04915.BasicProperties

import PaperLib.Analysis.Sobolev.FinitePerimeter
import PaperLib.Analysis.Spectral.TorsionalRigidity.QuantitativeSaintVenant
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.Analysis.BoundedVariation.Submodularity

/-!
# Section 1: Basic Inequalities, John's Ellipsoid, and Unboundedness (`arXiv:2109.04915v2`)

Formalizes the Section 1 preliminaries of van den Berg and Malchiodi (2022):
- de Saint-Venant inequality `(e8)`, its repaired normalized form `(e9)`, and a
  counterexample for the literal exponent `(d + 2) / 2` printed at `main.tex:222`.
- Newtonian capacity isoperimetric inequality `(e16)`--`(e17)`.
- John's ellipsoid sandwiching `(e21)` for open bounded convex sets.
- Unboundedness of `G` `(e19a)`, `H`, `G_α`, and `H_α` (`main.tex:286`) without convexity.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators ENNReal Pointwise

namespace Papers.arxiv_2109_04915

public section

noncomputable section

/-! ### 1. de Saint-Venant Inequality `(e8)` and Repair of `main.tex:222` -/

/-- **de Saint-Venant inequality `(e8)`**: `T(Ω) ≤ T(B^*)` where `B^*` is the symmetrized ball
of the same Lebesgue measure. -/
theorem e8_saintVenant_symmetrizedBall {d : ℕ} [NeZero d]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ∞) :
    T_paper Ω ≤ T_paper (TauCeti.symmetrizedBallOpens volume Ω) := by
  rw [T_paper_def, T_paper_def]
  exact mul_le_mul_of_nonneg_left
    (PaperLib.TorsionalRigidity.torsionalRigidity_le_symmetrizedBallOpens_of_volume_ne_top hΩ)
    (by norm_num)

private lemma T_paper_le_saintVenant_volume {d : ℕ} [NeZero d]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ∞) :
    T_paper Ω ≤ (tau d / omega d ^ (((d : ℝ) + 2) / d)) *
      volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ (((d : ℝ) + 2) / d) := by
  have hle := e8_saintVenant_symmetrizedBall hΩ
  rw [T_paper_def (TauCeti.symmetrizedBallOpens volume Ω),
    PaperLib.TorsionalRigidity.torsionalRigidity_symmetrizedBallOpens hΩ, ← omega_def] at hle
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have h1 : omega d ≠ 0 := (omega_pos d).ne'
  have h2 : omega d ^ ((2 : ℝ) / d) ≠ 0 := (Real.rpow_pos_of_pos (omega_pos d) _).ne'
  have hcoef :
      (4 : ℝ)⁻¹ * (4 * omega d ^ (-(2 / (d : ℝ))) / ((d : ℝ) * ((d : ℝ) + 2))) =
        tau d / omega d ^ (((d : ℝ) + 2) / d) := by
    rw [tau_def, show ((d : ℝ) + 2) / d = 1 + (2 : ℝ) / d by field_simp [hd0.ne'],
      Real.rpow_add (omega_pos d), Real.rpow_one, Real.rpow_neg (omega_pos d).le]
    field_simp [hd0.ne', h1, h2]
  rwa [← mul_assoc, hcoef] at hle

/-- **Normalized de Saint-Venant inequality** (repaired `(e9)` at `main.tex:222`):
`T(Ω) / |Ω|^{(d+2)/d} ≤ τ_d / ω_d^{(d+2)/d} = (d (d+2) ω_d^{2/d})⁻¹`. -/
theorem saintVenant_normalized_repaired {d : ℕ} [NeZero d]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ∞) :
    T_paper Ω / volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ (((d : ℝ) + 2) / d) ≤
      tau d / omega d ^ (((d : ℝ) + 2) / d) := by
  by_cases hvol0 : volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) = 0
  · have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
    have hexp : (((d : ℝ) + 2) / d) ≠ 0 := by positivity
    rw [hvol0, Real.zero_rpow hexp, div_zero]
    exact div_nonneg (tau_pos (NeZero.pos d)).le (Real.rpow_nonneg (omega_pos d).le _)
  · have hvol_pos : 0 < volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
      lt_of_le_of_ne measureReal_nonneg (Ne.symm hvol0)
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hvol_pos _)).2 (T_paper_le_saintVenant_volume hΩ)

/-- **de Saint-Venant inequality `(e8)` with any equal-volume ball**: if `B` is an open ball with
`|B| = |Ω|`, then `T(Ω) ≤ T(B)`. -/
theorem e8_saintVenant {d : ℕ} [NeZero d] {Ω B : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ∞)
    (hB : IsBall B)
    (hvol : volume.real (B : Set (EuclideanSpace ℝ (Fin d))) =
      volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    T_paper Ω ≤ T_paper B := by
  rcases (isBall_iff B).1 hB with ⟨x₀, r, hr, rfl⟩
  have hT_B : T_paper (TauCeti.PDE.ballOpen x₀ r) =
      (tau d / omega d ^ (((d : ℝ) + 2) / d)) *
        volume.real (TauCeti.PDE.ballOpen x₀ r : Set (EuclideanSpace ℝ (Fin d))) ^
          (((d : ℝ) + 2) / d) := by
    have hvol_B : volume.real (TauCeti.PDE.ballOpen x₀ r : Set (EuclideanSpace ℝ (Fin d))) =
        r ^ d * omega d := by
      rw [TauCeti.PDE.coe_ballOpen, measureReal_def, Measure.addHaar_ball volume x₀ hr.le,
        finrank_euclideanSpace_fin, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg hr.le _), omega_def, measureReal_def]
    rw [T_paper_ballOpen x₀ hr, hvol_B, Real.mul_rpow (pow_nonneg hr.le _) (omega_pos d).le,
      ← Real.rpow_natCast r d, ← Real.rpow_mul hr.le]
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    rw [show (d : ℝ) * (((d : ℝ) + 2) / d) = ((d + 2 : ℕ) : ℝ) by
      rw [Nat.cast_add, Nat.cast_ofNat]; field_simp [hd0], Real.rpow_natCast]
    have hne : omega d ^ (((d : ℝ) + 2) / d) ≠ 0 := (Real.rpow_pos_of_pos (omega_pos d) _).ne'
    field_simp [hne]
  rw [hvol] at hT_B
  linarith [hT_B, T_paper_le_saintVenant_volume hΩ]

/-- **Counterexample for `main.tex:222`**: the literal printed exponent `(d + 2) / 2` in
`T(Ω) / |Ω|^{(d+2)/2} ≤ τ_d / ω_d^{(d+2)/d}` fails for every `d ≥ 3` on small balls `B_R`. -/
theorem main_tex_line_222_counterexample {d : ℕ} (hd : 3 ≤ d) :
    ∃ R : ℝ, 0 < R ∧
      tau d / omega d ^ (((d : ℝ) + 2) / d) <
        T_paper (TauCeti.PDE.ballOpen (0 : EuclideanSpace ℝ (Fin d)) R) /
          volume.real (TauCeti.PDE.ballOpen (0 : EuclideanSpace ℝ (Fin d)) R :
            Set (EuclideanSpace ℝ (Fin d))) ^ (((d : ℝ) + 2) / 2) := by
  have : NeZero d := ⟨by omega⟩
  let A : ℝ := omega d ^ (((d : ℝ) + 2) / 2) / omega d ^ (((d : ℝ) + 2) / d)
  have hA : 0 < A := div_pos (Real.rpow_pos_of_pos (omega_pos d) _)
    (Real.rpow_pos_of_pos (omega_pos d) _)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * A) (by norm_num : (1 : ℝ) < 2)
  let R : ℝ := (2 : ℝ)⁻¹ ^ n
  have hR : 0 < R := pow_pos (by norm_num) n
  refine ⟨R, hR, ?_⟩
  have hvol_R : volume.real (TauCeti.PDE.ballOpen (0 : EuclideanSpace ℝ (Fin d)) R :
      Set (EuclideanSpace ℝ (Fin d))) = R ^ d * omega d := by
    rw [TauCeti.PDE.coe_ballOpen, measureReal_def, Measure.addHaar_ball volume 0 hR.le,
      finrank_euclideanSpace_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hR.le _), omega_def, measureReal_def]
  rw [T_paper_ballOpen 0 hR, hvol_R, Real.mul_rpow (pow_nonneg hR.le _) (omega_pos d).le,
    ← Real.rpow_natCast R d, ← Real.rpow_mul hR.le]
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hexp_pos : 1 ≤ ((d : ℝ) + 2) * ((d : ℝ) - 2) / 2 := by nlinarith
  have hR_inv : R⁻¹ = (2 : ℝ) ^ n := by simp [R]
  have hpow_ge : 2 * A < (R⁻¹) ^ (((d : ℝ) + 2) * ((d : ℝ) - 2) / 2) := by
    rw [hR_inv]
    have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    exact lt_of_lt_of_le hn (by simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le h2ge1 hexp_pos)
  have hrpow_id : R ^ (d + 2) / R ^ ((d : ℝ) * (((d : ℝ) + 2) / 2)) =
      (R⁻¹) ^ (((d : ℝ) + 2) * ((d : ℝ) - 2) / 2) := by
    rw [← Real.rpow_natCast R (d + 2), Real.inv_rpow hR.le, ← Real.rpow_neg hR.le,
      ← Real.rpow_sub hR]
    congr 1; push_cast; ring
  have htau_pos : 0 < tau d := tau_pos (by omega)
  have hom_pos : 0 < omega d ^ (((d : ℝ) + 2) / 2) := Real.rpow_pos_of_pos (omega_pos d) _
  have homd_pos : 0 < omega d ^ (((d : ℝ) + 2) / d) := Real.rpow_pos_of_pos (omega_pos d) _
  calc tau d / omega d ^ (((d : ℝ) + 2) / d)
      = (tau d / omega d ^ (((d : ℝ) + 2) / 2)) * A := by
          dsimp only [A]; field_simp [hom_pos.ne', homd_pos.ne']
    _ < (tau d / omega d ^ (((d : ℝ) + 2) / 2)) * (R⁻¹) ^ (((d : ℝ) + 2) * ((d : ℝ) - 2) / 2) :=
          mul_lt_mul_of_pos_left (lt_trans (by linarith) hpow_ge) (div_pos htau_pos hom_pos)
    _ = (tau d / omega d ^ (((d : ℝ) + 2) / 2)) *
          (R ^ (d + 2) / R ^ ((d : ℝ) * (((d : ℝ) + 2) / 2))) := by rw [hrpow_id]
    _ = (R ^ (d + 2) * tau d) /
          (R ^ ((d : ℝ) * (((d : ℝ) + 2) / 2)) * omega d ^ (((d : ℝ) + 2) / 2)) := by
          field_simp [hom_pos.ne']

/-! ### 2. Capacity Isoperimetric Inequality `(e16)`--`(e17)` and John's Ellipsoid `(e21)` -/

/-- **Newtonian capacity isoperimetric inequality `(e17)`**: for compact `K ⊆ ℝ^d` (`d ≥ 3`),
`(κ_d / ω_d^{(d-2)/d}) |K|^{(d-2)/d} ≤ cap(K)`. -/
theorem e17_newtonCap_isoperimetric {d : ℕ} (hd : 3 ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) :
    (kappa d / omega d ^ (((d : ℝ) - 2) / d)) * volume.real K ^ (((d : ℝ) - 2) / d) ≤
      newtonCap K := by
  have hineq := MeasureTheory.newtonianCap_isoperimetric_volume_real hd hK
  rw [← newtonCap_def, ← omega_def] at hineq
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hcoef : kappa d / omega d ^ (((d : ℝ) - 2) / d) =
      (d : ℝ) * ((d : ℝ) - 2) * omega d ^ ((2 : ℝ) / d) := by
    rw [kappa_def, show ((d : ℝ) - 2) / d = 1 - (2 : ℝ) / d by field_simp,
      Real.rpow_sub (omega_pos d), Real.rpow_one]
    have h1 : omega d ≠ 0 := (omega_pos d).ne'
    have h2 : omega d ^ ((2 : ℝ) / d) ≠ 0 := (Real.rpow_pos_of_pos (omega_pos d) _).ne'
    field_simp [h1, h2]
  rwa [hcoef]

/-- **Newtonian capacity isoperimetric inequality `(e16)`**: `cap(K^*) ≤ cap(K)` where `K^*` is
any closed ball with `|K^*| = |K|`. -/
theorem e16_newtonCap_isoperimetric_ball {d : ℕ} (hd : 3 ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r)
    (hvol : volume.real (Metric.closedBall x₀ r) = volume.real K) :
    newtonCap (Metric.closedBall x₀ r) ≤ newtonCap K := by
  have hvol_B : volume.real (Metric.closedBall x₀ r) = r ^ d * omega d := by
    rw [measureReal_def, Measure.addHaar_closedBall volume x₀ hr, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr _), omega_def, measureReal_def]
  have hK_rpow : volume.real K ^ (((d : ℝ) - 2) / d) =
      r ^ (d - 2) * omega d ^ (((d : ℝ) - 2) / d) := by
    rw [← hvol, hvol_B, Real.mul_rpow (pow_nonneg hr _) (omega_pos d).le,
      ← Real.rpow_natCast r d, ← Real.rpow_mul hr]
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    rw [show (d : ℝ) * (((d : ℝ) - 2) / d) = ((d - 2 : ℕ) : ℝ) by
      rw [Nat.cast_sub (by omega : 2 ≤ d), Nat.cast_ofNat]; field_simp [hd0], Real.rpow_natCast]
  calc newtonCap (Metric.closedBall x₀ r) = r ^ (d - 2) * kappa d := newtonCap_closedBall hd x₀ hr
    _ = (kappa d / omega d ^ (((d : ℝ) - 2) / d)) * volume.real K ^ (((d : ℝ) - 2) / d) := by
        rw [hK_rpow]
        have hne : omega d ^ (((d : ℝ) - 2) / d) ≠ 0 := (Real.rpow_pos_of_pos (omega_pos d) _).ne'
        field_simp [hne]
    _ ≤ newtonCap K := e17_newtonCap_isoperimetric hd hK

/-- **John's ellipsoid sandwiching `(e21)`**: every nonempty open bounded convex set `Ω` in `ℝ^d`
contains an ellipsoid `E(d⁻¹ a)` and lies in `E(a)` (after rigid motion), with `a` antitone. -/
theorem e21_john_ellipsoid {d : ℕ} [NeZero d] {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsAdmissibleConvex Ω) :
    ∃ (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d)) (a : Fin d → ℝ),
      (∀ i, 0 < a i) ∧ Antitone a ∧
      TorsionalRigidity.mapOpens g (TorsionalRigidity.openEllipsoidOpen ((d : ℝ)⁻¹ • a)) ≤ Ω ∧
      Ω ≤ TorsionalRigidity.mapOpens g (TorsionalRigidity.openEllipsoidOpen a) := by
  obtain ⟨hΩ_ne, hΩ_bdd, hΩ_conv⟩ := (isAdmissibleConvex_iff Ω).1 hΩ
  obtain ⟨g, a, ha_pos, ha_anti, h_in, h_out⟩ :=
    Convex.exists_affineIsometryEquiv_john_ellipsoid Ω.isOpen hΩ_bdd hΩ_conv hΩ_ne
  refine ⟨g, a, ha_pos, ha_anti, ?_, ?_⟩
  · intro x hx
    rw [TorsionalRigidity.mem_mapOpens, TorsionalRigidity.mem_openEllipsoidOpen] at hx
    refine h_in ⟨g.symm x, ?_, g.apply_symm_apply x⟩
    rwa [Convex.mem_openEllipsoid]
  · intro x hx
    rw [TorsionalRigidity.mem_mapOpens, TorsionalRigidity.mem_openEllipsoidOpen]
    obtain ⟨y, hy, hyx⟩ := h_out hx
    rw [Convex.mem_openEllipsoid] at hy
    simpa [← hyx] using hy

/-! ### 3. Unboundedness without Convexity: `(e19a)` and `main.tex:286` -/

private lemma exists_separated_balls_domain {d : ℕ} (hd : 3 ≤ d) (β : ℝ) (_hβ_pos : 0 < β)
    (k : ℕ) (hk : 1 ≤ k) (D : ℝ) (hD : 2 ≤ D) :
    ∃ (x : Fin k → EuclideanSpace ℝ (Fin d)) (Ω : Opens (EuclideanSpace ℝ (Fin d))),
      (∀ i j, i ≠ j → D ≤ ‖x i - x j‖) ∧
      (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty ∧
      Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
      TauCeti.PDE.ballOpen (x ⟨0, hk⟩) 1 ≤ Ω ∧
      closure (Ω : Set (EuclideanSpace ℝ (Fin d))) =
        ⋃ j : Fin k, Metric.closedBall (x j) (((j.1 : ℝ) + 1) ^ (-β)) ∧
      volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) ≤
        omega d * ∑ j : Fin k, ((j.1 : ℝ) + 1) ^ (-β * d) ∧
      TauCeti.perimeter volume ⊤ (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ∞ ∧
      perim (Ω : Set (EuclideanSpace ℝ (Fin d))) ≤
        (d : ℝ) * omega d * ∑ j : Fin k, ((j.1 : ℝ) + 1) ^ (-β * ((d : ℝ) - 1)) := by
  have : NeZero d := ⟨by omega⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let x : Fin k → EuclideanSpace ℝ (Fin d) := fun j ↦ ((j.1 : ℝ) * D) • e₀
  let r : Fin k → ℝ := fun j ↦ ((j.1 : ℝ) + 1) ^ (-β)
  have hr_pos : ∀ j, 0 < r j := fun j ↦ Real.rpow_pos_of_pos (by positivity) _
  let Ω : Opens (EuclideanSpace ℝ (Fin d)) :=
    ⟨⋃ j : Fin k, Metric.ball (x j) (r j), isOpen_iUnion fun _ ↦ isOpen_ball⟩
  have hsep : ∀ i j : Fin k, i ≠ j → D ≤ ‖x i - x j‖ := fun i j hij ↦ by
    have hdiff : x i - x j = (((i.1 : ℝ) - (j.1 : ℝ)) * D) • e₀ := by
      dsimp only [x]; rw [← sub_smul]; congr 1; ring
    rw [hdiff, norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ D)]
    have h1 : (1 : ℝ) ≤ |(i.1 : ℝ) - (j.1 : ℝ)| := by
      have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hle : (i.1 : ℝ) + 1 ≤ j.1 := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have hle : (j.1 : ℝ) + 1 ≤ i.1 := by exact_mod_cast hlt
        rw [abs_of_nonneg (by linarith)]; linarith
    nlinarith
  have hball0 : TauCeti.PDE.ballOpen (x ⟨0, hk⟩) 1 ≤ Ω := by
    intro y hy
    rw [TauCeti.PDE.mem_ballOpen] at hy
    refine Set.mem_iUnion.2 ⟨⟨0, hk⟩, ?_⟩
    simpa [r] using hy
  have hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty :=
    ⟨x ⟨0, hk⟩, hball0 (by rw [TauCeti.PDE.mem_ballOpen]; exact mem_ball_self zero_lt_one)⟩
  have hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    Bornology.isBounded_iUnion.2 fun _ ↦ isBounded_ball
  have hcl : closure (Ω : Set (EuclideanSpace ℝ (Fin d))) =
      ⋃ j : Fin k, Metric.closedBall (x j) (r j) := by
    refine le_antisymm ?_ ?_
    · refine (isClosed_iUnion_of_finite fun _ ↦ isClosed_closedBall).closure_subset_iff.2 ?_
      exact iUnion_mono fun j ↦ subset_closure.trans (closure_ball (x j) (hr_pos j).ne').le
    · refine iUnion_subset fun j ↦ ?_
      rw [← closure_ball (x j) (hr_pos j).ne']
      exact closure_mono (subset_iUnion (fun i ↦ Metric.ball (x i) (r i)) j)
  have hU : (Ω : Set (EuclideanSpace ℝ (Fin d))) =
      ⋃ j ∈ (Finset.univ : Finset (Fin k)), Metric.ball (x j) (r j) := by
    change (⋃ j : Fin k, Metric.ball (x j) (r j)) = _
    simp only [Finset.mem_univ, iUnion_true]
  have hvol : volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) ≤
      omega d * ∑ j : Fin k, ((j.1 : ℝ) + 1) ^ (-β * d) := by
    have h1 : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≤
        ∑ j : Fin k, volume (Metric.ball (x j) (r j)) := by
      rw [hU]
      exact measure_biUnion_finset_le Finset.univ fun j ↦ Metric.ball (x j) (r j)
    have h2 : volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) ≤
        ∑ j : Fin k, volume.real (Metric.ball (x j) (r j)) := by
      rw [measureReal_def]
      calc (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal
          ≤ (∑ j : Fin k, volume (Metric.ball (x j) (r j))).toReal :=
            ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun _ _ ↦ measure_ball_lt_top.ne) h1
        _ = ∑ j : Fin k, volume.real (Metric.ball (x j) (r j)) :=
            ENNReal.toReal_sum fun _ _ ↦ measure_ball_lt_top.ne
    have hball_vol : ∀ j : Fin k,
        volume.real (Metric.ball (x j) (r j)) = omega d * ((j.1 : ℝ) + 1) ^ (-β * d) := by
      intro j
      rw [measureReal_def, Measure.addHaar_ball volume (x j) (hr_pos j).le,
        finrank_euclideanSpace_fin, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg (hr_pos j).le _), ← measureReal_def, ← omega_def,
        mul_comm _ (omega d)]
      congr 1
      rw [← Real.rpow_natCast (r j) d]
      dsimp only [r]
      rw [← Real.rpow_mul (by positivity)]
    simpa only [hball_vol, ← Finset.mul_sum] using h2
  have hper_union : TauCeti.perimeter volume ⊤ (Ω : Set (EuclideanSpace ℝ (Fin d))) ≤
      ∑ j : Fin k, TauCeti.perimeter volume ⊤ (Metric.ball (x j) (r j)) := by
    rw [hU]
    exact TauCeti.perimeter_biUnion_finset_le (μ := volume) (⊤ : Opens _) Finset.univ
      (fun j ↦ Metric.ball (x j) (r j)) fun _ _ ↦ isOpen_ball.measurableSet.nullMeasurableSet
  have hfin_ball : ∀ j ∈ (Finset.univ : Finset (Fin k)),
      TauCeti.perimeter volume ⊤ (Metric.ball (x j) (r j)) ≠ ⊤ := fun j _ ↦ by
    rw [TauCeti.perimeter_ball (hr_pos j)]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top)
      measure_ball_lt_top.ne
  have hper_top : TauCeti.perimeter volume ⊤ (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ∞ :=
    (lt_of_le_of_lt hper_union (ENNReal.sum_lt_top.2 fun j hj ↦ (hfin_ball j hj).lt_top)).ne
  have hper : perim (Ω : Set (EuclideanSpace ℝ (Fin d))) ≤
      (d : ℝ) * omega d * ∑ j : Fin k, ((j.1 : ℝ) + 1) ^ (-β * ((d : ℝ) - 1)) := by
    have h2 : perim (Ω : Set (EuclideanSpace ℝ (Fin d))) ≤
        ∑ j : Fin k, perim (Metric.ball (x j) (r j)) := by
      rw [perim_def]
      calc (TauCeti.perimeter volume ⊤ (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal
          ≤ (∑ j : Fin k, TauCeti.perimeter volume ⊤ (Metric.ball (x j) (r j))).toReal :=
            ENNReal.toReal_mono (ENNReal.sum_ne_top.2 hfin_ball) hper_union
        _ = ∑ j : Fin k, perim (Metric.ball (x j) (r j)) := by
            simp_rw [perim_def]; exact ENNReal.toReal_sum hfin_ball
    have hball_per : ∀ j : Fin k, perim (Metric.ball (x j) (r j)) =
        (d : ℝ) * omega d * ((j.1 : ℝ) + 1) ^ (-β * ((d : ℝ) - 1)) := by
      intro j
      rw [perim_ball (x j) (hr_pos j), mul_right_comm]
      congr 1
      rw [← Real.rpow_natCast (r j) (d - 1)]
      dsimp only [r]
      rw [← Real.rpow_mul (by positivity), Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    simpa only [hball_per, ← Finset.mul_sum] using h2
  exact ⟨x, Ω, hsep, hne, hbdd, hball0, hcl, hvol, hper_top, hper⟩

/-- **Unboundedness of `G` and `G_α` without convexity (`(e19a)` and `main.tex:286`)**: for
`d ≥ 3` and `0 ≤ α ≤ 2`, `G_α` (and in particular `G = G_2`) is unbounded above on the class of
nonempty open bounded sets in `ℝ^d`. -/
theorem unbounded_G_alpha_without_convexity {d : ℕ} (hd : 3 ≤ d) {α : ℝ}
    (hα0 : 0 ≤ α) (hα2 : α ≤ 2) (M : ℝ) :
    ∃ Ω : Opens (EuclideanSpace ℝ (Fin d)),
      (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty ∧
      Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
      M < G_alpha α Ω := by
  have : NeZero d := ⟨by omega⟩
  let β : ℝ := ((d : ℝ) - 3 / 2)⁻¹
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hβ_pos : 0 < β := inv_pos.2 (by linarith)
  have hβ_per : 1 < β * ((d : ℝ) - 1) := by
    rw [one_lt_inv_mul₀ (by linarith)]; linarith
  have hβ_vol : 1 < β * d := lt_of_lt_of_le hβ_per (mul_le_mul_of_nonneg_left (by linarith)
    hβ_pos.le)
  have hβ_cap : β * ((d : ℝ) - 2) < 1 := by
    rw [inv_mul_lt_one₀ (by linarith)]; linarith
  have hsum_V : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-β * d)) := by
    have hs := (Real.summable_nat_rpow_inv.2 hβ_vol).comp_injective Nat.succ_injective
    refine hs.congr fun n ↦ ?_
    simp [Real.rpow_neg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1), neg_mul]
  have hsum_P : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-β * ((d : ℝ) - 1))) := by
    have hs := (Real.summable_nat_rpow_inv.2 hβ_per).comp_injective Nat.succ_injective
    refine hs.congr fun n ↦ ?_
    simp [Real.rpow_neg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1), neg_mul]
  let SV : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) ^ (-β * d)
  let SP : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) ^ (-β * ((d : ℝ) - 1))
  have hSV_pos : 0 < SV :=
    lt_of_lt_of_le (by simp) (Summable.le_tsum hsum_V 0 fun _ _ ↦ Real.rpow_nonneg
      (by positivity) _)
  have hSP_pos : 0 < SP :=
    lt_of_lt_of_le (by simp) (Summable.le_tsum hsum_P 0 fun _ _ ↦ Real.rpow_nonneg
      (by positivity) _)
  let denomUB : ℝ := (omega d * SV) ^ α * ((d : ℝ) * omega d * SP) ^
      ((d : ℝ) * (2 - α) / ((d : ℝ) - 1))
  have hdenomUB_pos : 0 < denomUB := by
    exact mul_pos (Real.rpow_pos_of_pos (mul_pos (omega_pos d) hSV_pos) _)
      (Real.rpow_pos_of_pos (mul_pos (mul_pos (by positivity) (omega_pos d)) hSP_pos) _)
  let coef : ℝ := tau d * kappa d / 2 / denomUB
  have hcoef_pos : 0 < coef := div_pos (half_pos (mul_pos (tau_pos (by omega)) (kappa_pos hd)))
    hdenomUB_pos
  have hdiv : Tendsto (fun k : ℕ ↦ ∑ j ∈ Finset.range k, ((j : ℝ) + 1)⁻¹) atTop atTop := by
    simpa only [one_div] using Real.tendsto_sum_range_one_div_nat_succ_atTop
  have hdiv_scaled : Tendsto (fun k : ℕ ↦ coef * ∑ j ∈ Finset.range k, ((j : ℝ) + 1)⁻¹)
      atTop atTop := Tendsto.const_mul_atTop hcoef_pos hdiv
  obtain ⟨k, hk_gt, hk1⟩ := ((tendsto_atTop.1 hdiv_scaled (max M 1 + 1)).and
    (eventually_ge_atTop 1)).exists
  let r : Fin k → ℝ := fun j ↦ ((j.1 : ℝ) + 1) ^ (-β)
  have hr_pos : ∀ j, 0 < r j := fun j ↦ Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨D₀, hD₀_pos, hD₀_sep⟩ := MeasureTheory.exists_sep_near_additive_dirichletCapacity_balls
    hd r hr_pos (by norm_num : (0 : ℝ) < 1 / 2)
  let D : ℝ := max D₀ 2
  obtain ⟨x, Ω, hsep, hne, hbdd, hball0, hcl, hvol_ub, hper_top, hper_ub⟩ :=
    exists_separated_balls_domain hd β hβ_pos k hk1 D (le_max_right D₀ 2)
  refine ⟨Ω, hne, hbdd, ?_⟩
  have hT_lb : tau d ≤ T_paper Ω := by
    have h1 := T_paper_mono hball0 hbdd
    rwa [T_paper_ballOpen (x ⟨0, hk1⟩) zero_lt_one, one_pow, one_mul] at h1
  have hcap_lb : (1 / 2 : ℝ) * kappa d * ∑ j : Fin k, ((j.1 : ℝ) + 1)⁻¹ ≤
      newtonCap (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    have hsep' := hD₀_sep x fun i j hij ↦ (le_max_left D₀ 2).trans (hsep i j hij)
    rw [hcl]
    simp_rw [← newtonCap_def, newtonCap_closedBall hd _ (hr_pos _).le] at hsep'
    have hsum_term : ∑ j : Fin k, ((j.1 : ℝ) + 1)⁻¹ ≤
        ∑ j : Fin k, r j ^ (d - 2) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      dsimp only [r]
      rw [← Real.rpow_natCast _ (d - 2), ← Real.rpow_mul (by positivity),
        Nat.cast_sub (by omega : 2 ≤ d), Nat.cast_ofNat, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ (j.1 : ℝ) + 1)
        (by linarith)
    calc (1 / 2 : ℝ) * kappa d * ∑ j : Fin k, ((j.1 : ℝ) + 1)⁻¹
        ≤ (1 / 2 : ℝ) * kappa d * ∑ j : Fin k, r j ^ (d - 2) :=
          mul_le_mul_of_nonneg_left hsum_term (mul_pos (by norm_num) (kappa_pos hd)).le
      _ = (1 - 1 / 2) * ∑ j : Fin k, r j ^ (d - 2) * kappa d := by
          rw [← Finset.sum_mul]; ring
      _ ≤ newtonCap (⋃ j : Fin k, Metric.closedBall (x j) (r j)) := hsep'
  have hvol_pos : 0 < volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    have h1 : omega d ≤ volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
      have hsub : (TauCeti.PDE.ballOpen (x ⟨0, hk1⟩) 1 : Set (EuclideanSpace ℝ (Fin d))) ⊆
          (Ω : Set (EuclideanSpace ℝ (Fin d))) := hball0
      have hm := measureReal_mono hsub (hbdd.measure_lt_top (μ := volume)).ne
      rwa [TauCeti.PDE.coe_ballOpen, measureReal_def,
        (volume : Measure (EuclideanSpace ℝ (Fin d))).addHaar_ball (x ⟨0, hk1⟩) zero_le_one,
        one_pow, ENNReal.ofReal_one, one_mul, ← measureReal_def, ← omega_def] at hm
    exact lt_of_lt_of_le (omega_pos d) h1
  have hvol_le : volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) ≤ omega d * SV :=
    hvol_ub.trans (mul_le_mul_of_nonneg_left (by
      calc ∑ j : Fin k, ((j.1 : ℝ) + 1) ^ (-β * d)
          = ∑ j ∈ Finset.range k, ((j : ℝ) + 1) ^ (-β * d) := by
            rw [← Fin.sum_univ_eq_sum_range]
        _ ≤ SV := hsum_V.sum_le_tsum _ fun _ _ ↦ Real.rpow_nonneg (by positivity) _)
      (omega_pos d).le)
  have hper_pos : 0 < perim (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    have hiso := perim_isoperimetric hbdd hne hper_top
    exact lt_of_lt_of_le (mul_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos (omega_pos d) _))
      (Real.rpow_pos_of_pos hvol_pos _)) hiso
  have hper_le : perim (Ω : Set (EuclideanSpace ℝ (Fin d))) ≤ (d : ℝ) * omega d * SP :=
    hper_ub.trans (mul_le_mul_of_nonneg_left (by
      calc ∑ j : Fin k, ((j.1 : ℝ) + 1) ^ (-β * ((d : ℝ) - 1))
          = ∑ j ∈ Finset.range k, ((j : ℝ) + 1) ^ (-β * ((d : ℝ) - 1)) := by
            rw [← Fin.sum_univ_eq_sum_range]
        _ ≤ SP := hsum_P.sum_le_tsum _ fun _ _ ↦ Real.rpow_nonneg (by positivity) _)
      (mul_pos hd_pos (omega_pos d)).le)
  have hdenom_pos : 0 < volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ α *
      perim (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ ((d : ℝ) * (2 - α) / ((d : ℝ) - 1)) :=
    mul_pos (Real.rpow_pos_of_pos hvol_pos _) (Real.rpow_pos_of_pos hper_pos _)
  have hdenom_le : volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ α *
      perim (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ ((d : ℝ) * (2 - α) / ((d : ℝ) - 1)) ≤
      denomUB := by
    refine mul_le_mul (Real.rpow_le_rpow hvol_pos.le hvol_le hα0)
      (Real.rpow_le_rpow hper_pos.le hper_le (div_nonneg (mul_nonneg hd_pos.le (by linarith))
        (by linarith)))
      (Real.rpow_nonneg hper_pos.le _) (Real.rpow_nonneg (mul_pos (omega_pos d) hSV_pos).le _)
  have hsum_eq : ∑ j : Fin k, ((j.1 : ℝ) + 1)⁻¹ =
      ∑ j ∈ Finset.range k, ((j : ℝ) + 1)⁻¹ :=
    Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ ((j : ℝ) + 1)⁻¹) k
  have hcoef_lt : max M 1 < (tau d * (1 / 2 * kappa d * ∑ j : Fin k, ((j.1 : ℝ) + 1)⁻¹)) /
      denomUB := by
    rw [hsum_eq]
    calc max M 1 < max M 1 + 1 := lt_add_one _
      _ ≤ coef * ∑ j ∈ Finset.range k, ((j : ℝ) + 1)⁻¹ := hk_gt
      _ = (tau d * (1 / 2 * kappa d * ∑ j ∈ Finset.range k, ((j : ℝ) + 1)⁻¹)) / denomUB := by
          dsimp only [coef]; ring
  refine lt_of_lt_of_le (lt_of_le_of_lt (le_max_left M 1) hcoef_lt) ?_
  rw [G_alpha_def]
  have hcap_nn : 0 ≤ 1 / 2 * kappa d * ∑ j : Fin k, ((j.1 : ℝ) + 1)⁻¹ :=
    mul_nonneg (mul_pos (by norm_num) (kappa_pos hd)).le
      (Finset.sum_nonneg fun _ _ ↦ by positivity)
  exact div_le_div₀ (mul_nonneg (T_paper_nonneg Ω) (newtonCap_nonneg _))
    (mul_le_mul hT_lb hcap_lb hcap_nn (T_paper_nonneg Ω)) hdenom_pos hdenom_le

/-- **Unboundedness of `G` without convexity (`(e19a)`)**: for `d ≥ 3`, `G` is unbounded above on
nonempty open bounded sets in `ℝ^d`. -/
theorem e19a_unbounded_G_without_convexity {d : ℕ} (hd : 3 ≤ d) (M : ℝ) :
    ∃ Ω : Opens (EuclideanSpace ℝ (Fin d)),
      (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty ∧
      Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
      M < G Ω := by
  obtain ⟨Ω, hne, hbdd, hlt⟩ :=
    unbounded_G_alpha_without_convexity hd (α := 2) (by norm_num) le_rfl M
  refine ⟨Ω, hne, hbdd, ?_⟩
  simpa only [G_alpha_def, G_def, sub_self, mul_zero, zero_div, Real.rpow_zero, mul_one,
    Real.rpow_two] using hlt

private lemma image_closedBall_finTwoEquiv (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} :
    Complex.euclideanFinTwoEquivComplex '' Metric.closedBall c r =
      Metric.closedBall (Complex.euclideanFinTwoEquivComplex c) r := by
  ext z
  simp only [Set.mem_image, Metric.mem_closedBall, dist_eq_norm]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [← map_sub, Complex.euclideanFinTwoEquivComplex.norm_map]
  · intro hz
    refine ⟨Complex.euclideanFinTwoEquivComplex.symm z, ?_,
      Complex.euclideanFinTwoEquivComplex.apply_symm_apply z⟩
    rwa [← Complex.euclideanFinTwoEquivComplex.norm_map, map_sub,
      Complex.euclideanFinTwoEquivComplex.apply_symm_apply]

/-- **Unboundedness of `H` and `H_α` without convexity (`main.tex:286`)**: for any `α : ℝ`,
`H_α` (and `H`) is unbounded above on nonempty open bounded sets in `ℝ²`. -/
theorem unbounded_H_alpha_without_convexity (α M : ℝ) :
    ∃ Ω : Opens (EuclideanSpace ℝ (Fin 2)),
      (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty ∧
      Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
      M < H_alpha α Ω := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hpi2 : (0 : ℝ) < 2 * Real.pi := by positivity
  have h4pi : (0 : ℝ) < 4 * Real.pi := by positivity
  have h2sqrt : (0 : ℝ) < 2 * Real.sqrt 2 * Real.pi := by positivity
  let denomUB : ℝ := (2 * Real.pi) ^ α * (4 * Real.pi) ^ (3 - 2 * α) +
    (2 * Real.pi) ^ α * (2 * Real.sqrt 2 * Real.pi) ^ (3 - 2 * α)
  have hdenomUB_pos : 0 < denomUB := add_pos
    (mul_pos (Real.rpow_pos_of_pos hpi2 _) (Real.rpow_pos_of_pos h4pi _))
    (mul_pos (Real.rpow_pos_of_pos hpi2 _) (Real.rpow_pos_of_pos h2sqrt _))
  let c : ℝ := Real.sqrt (tau 2) / denomUB
  have hc_pos : 0 < c := div_pos (Real.sqrt_pos.2 (tau_pos (by omega))) hdenomUB_pos
  let R : ℝ := max 3 (2 * ((max M 1) / c) ^ 2 + 1)
  have hR3 : 3 ≤ R := le_max_left 3 _
  let x₁ : EuclideanSpace ℝ (Fin 2) := 0
  let x₂ : EuclideanSpace ℝ (Fin 2) := R • e₀
  let Ω : Opens (EuclideanSpace ℝ (Fin 2)) :=
    ⟨Metric.ball x₁ 1 ∪ Metric.ball x₂ 1, isOpen_ball.union isOpen_ball⟩
  have hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
    ⟨x₁, Or.inl (mem_ball_self zero_lt_one)⟩
  have hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
    isBounded_ball.union isBounded_ball
  refine ⟨Ω, hne, hbdd, ?_⟩
  have hT_lb : Real.sqrt (tau 2) ≤ Real.sqrt (T_paper Ω) := by
    refine Real.sqrt_le_sqrt ?_
    have hsub : TauCeti.PDE.ballOpen x₁ 1 ≤ Ω := fun y hy ↦
      Or.inl (TauCeti.PDE.mem_ballOpen.1 hy)
    have h1 := T_paper_mono hsub hbdd
    rwa [T_paper_ballOpen x₁ zero_lt_one, one_pow, one_mul] at h1
  have hcap_lb : Real.sqrt (R / 2) ≤ logCap (closure (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := by
    have hcl : closure (Ω : Set (EuclideanSpace ℝ (Fin 2))) =
        Metric.closedBall x₁ 1 ∪ Metric.closedBall x₂ 1 := by
      rw [show (Ω : Set (EuclideanSpace ℝ (Fin 2))) = Metric.ball x₁ 1 ∪ Metric.ball x₂ 1 from rfl,
        closure_union, closure_ball x₁ one_ne_zero, closure_ball x₂ one_ne_zero]
    rw [hcl, logCap_def, Set.image_union, image_closedBall_finTwoEquiv x₁,
      image_closedBall_finTwoEquiv x₂]
    have hdist : ‖Complex.euclideanFinTwoEquivComplex x₁ -
        Complex.euclideanFinTwoEquivComplex x₂‖ = R := by
      rw [← map_sub, Complex.euclideanFinTwoEquivComplex.norm_map]
      simp [x₁, x₂, norm_smul, he₀, Real.norm_of_nonneg (by linarith : 0 ≤ R)]
    have h2le : 2 ≤ ‖Complex.euclideanFinTwoEquivComplex x₁ -
        Complex.euclideanFinTwoEquivComplex x₂‖ := by rw [hdist]; linarith
    simpa only [hdist] using Complex.sqrt_norm_sub_div_two_le_logCapacity_closedBall_union h2le
  have hdisj : Disjoint (Metric.ball x₁ 1) (Metric.ball x₂ 1) := by
    rw [Set.disjoint_iff]
    intro y ⟨hy1, hy2⟩
    rw [Metric.mem_ball, dist_eq_norm] at hy1 hy2
    have hdx : ‖x₁ - x₂‖ ≤ ‖y - x₁‖ + ‖y - x₂‖ := by
      have : x₁ - x₂ = (y - x₂) - (y - x₁) := by abel
      rw [this]; exact (norm_sub_le _ _).trans_eq (add_comm _ _)
    have hnorm : ‖x₁ - x₂‖ = R := by
      simp [x₁, x₂, norm_smul, he₀, Real.norm_of_nonneg (by linarith : 0 ≤ R)]
    linarith
  have hvol_eq : volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) = 2 * Real.pi := by
    rw [show (Ω : Set (EuclideanSpace ℝ (Fin 2))) = Metric.ball x₁ 1 ∪ Metric.ball x₂ 1 from rfl,
      measureReal_def, measure_union hdisj isOpen_ball.measurableSet, ENNReal.toReal_add
      measure_ball_lt_top.ne measure_ball_lt_top.ne]
    have hb1 : (volume (Metric.ball x₁ 1)).toReal = Real.pi := by
      rw [Measure.addHaar_ball volume x₁ zero_le_one, finrank_euclideanSpace_fin,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num), one_pow, one_mul,
        ← measureReal_def, ← omega_def, omega_two]
    have hb2 : (volume (Metric.ball x₂ 1)).toReal = Real.pi := by
      rw [Measure.addHaar_ball volume x₂ zero_le_one, finrank_euclideanSpace_fin,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num), one_pow, one_mul,
        ← measureReal_def, ← omega_def, omega_two]
    rw [hb1, hb2]; ring
  have hper_le : perim (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≤ 4 * Real.pi := by
    have h1 := TauCeti.perimeter_union_le (μ := volume)
      (Ω := (⊤ : Opens (EuclideanSpace ℝ (Fin 2))))
      (isOpen_ball : IsOpen (Metric.ball x₁ 1)).measurableSet.nullMeasurableSet
      (isOpen_ball : IsOpen (Metric.ball x₂ 1)).measurableSet.nullMeasurableSet
    have hfin1 : TauCeti.perimeter volume ⊤ (Metric.ball x₁ 1) ≠ ⊤ := by
      rw [TauCeti.perimeter_ball zero_lt_one]
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        ENNReal.ofReal_ne_top) measure_ball_lt_top.ne
    have hfin2 : TauCeti.perimeter volume ⊤ (Metric.ball x₂ 1) ≠ ⊤ := by
      rw [TauCeti.perimeter_ball zero_lt_one]
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        ENNReal.ofReal_ne_top) measure_ball_lt_top.ne
    have h2 : perim (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≤
        perim (Metric.ball x₁ 1) + perim (Metric.ball x₂ 1) := by
      rw [perim_def, perim_def, perim_def, ← ENNReal.toReal_add hfin1 hfin2]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin1, hfin2⟩) h1
    rw [perim_ball x₁ zero_lt_one, perim_ball x₂ zero_lt_one, omega_two] at h2
    norm_num at h2; linarith
  have hper_ge : 2 * Real.sqrt 2 * Real.pi ≤ perim (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
    have hfin : TauCeti.perimeter volume ⊤ (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤ := by
      have h1 := TauCeti.perimeter_union_le (μ := volume)
        (Ω := (⊤ : Opens (EuclideanSpace ℝ (Fin 2))))
        (isOpen_ball : IsOpen (Metric.ball x₁ 1)).measurableSet.nullMeasurableSet
        (isOpen_ball : IsOpen (Metric.ball x₂ 1)).measurableSet.nullMeasurableSet
      refine (lt_of_le_of_lt h1 (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)).ne <;>
        · rw [TauCeti.perimeter_ball zero_lt_one]
          exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _)
            ENNReal.ofReal_lt_top) measure_ball_lt_top
    have hiso := perim_isoperimetric hbdd hne hfin
    rw [omega_two, hvol_eq] at hiso
    have hpow : (2 : ℝ) * Real.pi ^ ((2 : ℝ)⁻¹) * (2 * Real.pi) ^ (1 - (2 : ℝ)⁻¹) =
        2 * Real.sqrt 2 * Real.pi := by
      rw [show (1 : ℝ) - (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← one_div (2 : ℝ),
        Real.mul_rpow (by norm_num) Real.pi_pos.le,
        ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
      calc 2 * Real.sqrt Real.pi * (Real.sqrt 2 * Real.sqrt Real.pi)
          = 2 * Real.sqrt 2 * (Real.sqrt Real.pi * Real.sqrt Real.pi) := by ring
        _ = 2 * Real.sqrt 2 * Real.pi := by rw [Real.mul_self_sqrt Real.pi_pos.le]
    linarith
  have hdenom_ub : volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) ^ α *
      perim (Ω : Set (EuclideanSpace ℝ (Fin 2))) ^ (3 - 2 * α) ≤ denomUB := by
    rw [hvol_eq]; dsimp only [denomUB]
    by_cases hexp : 0 ≤ 3 - 2 * α
    · have h1 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hper_le hexp)
        (Real.rpow_nonneg hpi2.le α)
      exact h1.trans (le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg hpi2.le _)
        (Real.rpow_nonneg h2sqrt.le _)))
    · have hexp' : 3 - 2 * α ≤ 0 := le_of_not_ge hexp
      have h1 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos h2sqrt hper_ge hexp')
        (Real.rpow_nonneg hpi2.le α)
      exact h1.trans (le_add_of_nonneg_left (mul_nonneg (Real.rpow_nonneg hpi2.le _)
        (Real.rpow_nonneg h4pi.le _)))
  have hdenom_pos : 0 < volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) ^ α *
      perim (Ω : Set (EuclideanSpace ℝ (Fin 2))) ^ (3 - 2 * α) := by
    rw [hvol_eq]
    exact mul_pos (Real.rpow_pos_of_pos hpi2 α)
      (Real.rpow_pos_of_pos (lt_of_lt_of_le h2sqrt hper_ge) _)
  have hR_lb : max M 1 / c < Real.sqrt (R / 2) := by
    have h1 : ((max M 1) / c) ^ 2 < R / 2 := by
      have hle : 2 * ((max M 1) / c) ^ 2 + 1 ≤ R := le_max_right 3 _
      linarith
    exact Real.lt_sqrt_of_sq_lt h1
  have hM_lt : max M 1 < c * Real.sqrt (R / 2) := by
    rw [mul_comm]; exact (div_lt_iff₀ hc_pos).1 hR_lb
  rw [H_alpha_def]
  calc M ≤ max M 1 := le_max_left M 1
    _ < c * Real.sqrt (R / 2) := hM_lt
    _ ≤ (Real.sqrt (T_paper Ω) * logCap (closure (Ω : Set (EuclideanSpace ℝ (Fin 2))))) /
          (volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) ^ α *
            perim (Ω : Set (EuclideanSpace ℝ (Fin 2))) ^ (3 - 2 * α)) := by
        dsimp only [c]
        rw [div_mul_eq_mul_div]
        exact div_le_div₀ (mul_nonneg (Real.sqrt_nonneg _) (logCap_nonneg _))
          (mul_le_mul hT_lb hcap_lb (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          hdenom_pos hdenom_ub

/-- **Unboundedness of `H` without convexity (`main.tex:286`)**: `H` is unbounded above on
nonempty open bounded sets in `ℝ²`. -/
theorem unbounded_H_without_convexity (M : ℝ) :
    ∃ Ω : Opens (EuclideanSpace ℝ (Fin 2)),
      (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty ∧
      Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
      M < H Ω := by
  obtain ⟨Ω, hne, hbdd, hlt⟩ := unbounded_H_alpha_without_convexity ((3 : ℝ) / 2) M
  refine ⟨Ω, hne, hbdd, ?_⟩
  simpa only [H_alpha_def, H_def, show (3 : ℝ) - 2 * ((3 : ℝ) / 2) = 0 by norm_num, Real.rpow_zero,
    mul_one] using hlt

end

end

end Papers.arxiv_2109_04915
