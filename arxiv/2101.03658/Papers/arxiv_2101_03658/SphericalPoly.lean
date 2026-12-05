module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanting Lu, Heping Wang, "Approximation and
   quadrature by weighted least squares polynomials on the sphere", arXiv:2101.03658,
   https://arxiv.org/abs/2101.03658. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MvPolynomial.SphereSobolev
public import PaperLib.Analysis.MvPolynomial.ZonalHarmonicGeneral
public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical

/-!
# Spherical Polynomials, Reproducing Kernels, and Orthogonal Projections

Formalizes Section 1 (preliminaries on $\mathbb{S}^d$, $\Pi_n^d$, $d_n$, $S_n$, $E_n$) and the
polynomial/kernel part of Subsection 2.1 (spherical harmonic dimension $N(d,\ell)$, Gegenbauer
addition formula, telescoping
$E_n(x,y) = (C_n^{\lambda+1} + C_{n-1}^{\lambda+1})(\langle x, y \rangle)$,
and $E_n(x,x)$ asymptotics (2.01)) of Wanting Lu and Heping Wang, arXiv:2101.03658.

## Main declarations

* `Papers.arxiv_2101_03658.Sphere`, `Papers.arxiv_2101_03658.sphereMeasure`
* `Papers.arxiv_2101_03658.spherePolySubmodule`, `Papers.arxiv_2101_03658.spherePolyLpSubmodule`
* `Papers.arxiv_2101_03658.finrank_spherePolySubmodule_eq_gamma`
* `Papers.arxiv_2101_03658.reproducingKernel`,
  `Papers.arxiv_2101_03658.reproducingKernel_eq_sum_gegenbauer`
* `Papers.arxiv_2101_03658.reproducingKernel_eq_gegenbauer_succ_add`
* `Papers.arxiv_2101_03658.reproducingKernel_diag_bounds`
* `Papers.arxiv_2101_03658.sphereProjFun`, `Papers.arxiv_2101_03658.sphereProjCont`,
  `Papers.arxiv_2101_03658.sphereProjOp`, `Papers.arxiv_2101_03658.sphereProjLp`
-/

public section

noncomputable section

namespace Papers.arxiv_2101_03658

open MeasureTheory Metric MvPolynomial Polynomial Set TauCeti TauCeti.Probability
open scoped ENNReal Nat RealInnerProductSpace Topology

/-! ### 1. Unit sphere, normalized surface measure, and spherical polynomials `Π_n^d` -/

/-- The unit sphere `𝕊^d ⊂ ℝ^{d+1}`. -/
abbrev Sphere (d : ℕ) : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1

/-- Normalized rotationally invariant surface measure `σ` on `𝕊^d` (`∫ 1 dσ = 1`). -/
abbrev sphereMeasure (d : ℕ) : Measure (Sphere d) :=
  TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))

/-- `L²` inner product `⟨f, g⟩ = ∫ x, f x * g x ∂σ` on functions on `𝕊^d`. -/
def sphereL2Inner (d : ℕ) (f g : Sphere d → ℝ) : ℝ :=
  ∫ x : Sphere d, f x * g x ∂sphereMeasure d

theorem sphereL2Inner_def (d : ℕ) (f g : Sphere d → ℝ) :
    sphereL2Inner d f g = ∫ x : Sphere d, f x * g x ∂sphereMeasure d := (rfl)

@[simp]
theorem sphereL2Inner_apply (d : ℕ) (f g : Sphere d → ℝ) :
    sphereL2Inner d f g = ∫ x : Sphere d, f x * g x ∂sphereMeasure d := (rfl)

/-- `L²` squared norm `‖f‖₂² = ∫ x, |f x|² ∂σ`. -/
def sphereL2NormSq (d : ℕ) (f : Sphere d → ℝ) : ℝ :=
  ∫ x : Sphere d, (f x) ^ 2 ∂sphereMeasure d

theorem sphereL2NormSq_def (d : ℕ) (f : Sphere d → ℝ) :
    sphereL2NormSq d f = ∫ x : Sphere d, (f x) ^ 2 ∂sphereMeasure d := (rfl)

theorem sphereL2NormSq_eq_inner (d : ℕ) (f : Sphere d → ℝ) :
    sphereL2NormSq d f = sphereL2Inner d f f := by
  simp only [sphereL2NormSq_def, sphereL2Inner_def, sq]

theorem sphereL2NormSq_nonneg (d : ℕ) (f : Sphere d → ℝ) : 0 ≤ sphereL2NormSq d f :=
  integral_nonneg fun _ ↦ sq_nonneg _

theorem sphereL2Inner_comm (d : ℕ) (f g : Sphere d → ℝ) :
    sphereL2Inner d f g = sphereL2Inner d g f :=
  integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)

theorem sphereL2Inner_cont_eq_inner_toLp (d : ℕ) (f g : C(Sphere d, ℝ)) :
    sphereL2Inner d f g =
      ⟪ContinuousMap.toLp 2 (sphereMeasure d) ℝ f,
        ContinuousMap.toLp 2 (sphereMeasure d) ℝ g⟫ := by
  rw [L2.inner_def, sphereL2Inner_def]
  refine integral_congr_ae ?_
  filter_upwards [f.coeFn_toAEEqFun (sphereMeasure d),
    g.coeFn_toAEEqFun (sphereMeasure d)] with x hx hy
  simp [hx, hy, mul_comm]

theorem sphereL2NormSq_cont_eq_norm_sq_toLp (d : ℕ) (f : C(Sphere d, ℝ)) :
    sphereL2NormSq d f = ‖ContinuousMap.toLp 2 (sphereMeasure d) ℝ f‖ ^ 2 := by
  rw [sphereL2NormSq_eq_inner, sphereL2Inner_cont_eq_inner_toLp, real_inner_self_eq_norm_sq]

/-- Space `Π_n^d ⊂ C(𝕊^d, ℝ)` of spherical polynomials of degree at most `n`. -/
def spherePolySubmodule (d n : ℕ) : Submodule ℝ C(Sphere d, ℝ) :=
  ⨆ (ℓ : ℕ) (_ : ℓ ≤ n), MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) ℓ

theorem spherePolySubmodule_def (d n : ℕ) :
    spherePolySubmodule d n =
      ⨆ (ℓ : ℕ) (_ : ℓ ≤ n), MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) ℓ := (rfl)

/-- Characterization of `Π_n^d` as restrictions of polynomials of total degree `≤ n`. -/
theorem mem_spherePolySubmodule_iff {d n : ℕ} {f : C(Sphere d, ℝ)} :
    f ∈ spherePolySubmodule d n ↔
      ∃ p : MvPolynomial (Fin (d + 1)) ℝ, p.totalDegree ≤ n ∧ MvPolynomial.sphereEval p = f := by
  constructor
  · intro hf
    let W : Submodule ℝ C(Sphere d, ℝ) :=
      { carrier := {g | ∃ p : MvPolynomial (Fin (d + 1)) ℝ,
          p.totalDegree ≤ n ∧ MvPolynomial.sphereEval p = g}
        zero_mem' := ⟨0, by simp, by simp⟩
        add_mem' := by
          rintro _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
          exact ⟨p + q, (MvPolynomial.totalDegree_add p q).trans (max_le hp hq), map_add _ _ _⟩
        smul_mem' := by
          rintro c _ ⟨p, hp, rfl⟩
          exact ⟨c • p, (MvPolynomial.totalDegree_smul_le c p).trans hp, map_smul _ _ _⟩ }
    have hle : spherePolySubmodule d n ≤ W := by
      refine iSup₂_le fun ℓ hℓ g hg ↦ ?_
      rcases MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hg with ⟨p, hp, rfl⟩
      have hhom := (MvPolynomial.mem_harmonicSubmodule_iff.mp hp).1
      exact ⟨p, hhom.totalDegree_le.trans hℓ, rfl⟩
    exact hle hf
  · rintro ⟨p, hp, rfl⟩
    exact MvPolynomial.sphereEval_mem_biSup_sphericalHarmonicSubmodule hp

theorem mem_spherePolySubmodule_of_mem_harmonic {d n ℓ : ℕ} (hℓ : ℓ ≤ n)
    {Y : C(Sphere d, ℝ)} (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) ℓ) :
    Y ∈ spherePolySubmodule d n :=
  Submodule.mem_iSup_of_mem ℓ (Submodule.mem_iSup_of_mem hℓ hY)

theorem one_mem_spherePolySubmodule (d n : ℕ) : (1 : C(Sphere d, ℝ)) ∈ spherePolySubmodule d n :=
  mem_spherePolySubmodule_iff.mpr ⟨1, by simp, by simp⟩

theorem spherePolySubmodule_mono {d m n : ℕ} (hmn : m ≤ n) :
    spherePolySubmodule d m ≤ spherePolySubmodule d n :=
  iSup₂_le fun ℓ hℓ ↦ le_iSup₂_of_le ℓ (hℓ.trans hmn) le_rfl

theorem mul_mem_spherePolySubmodule {d m n : ℕ} {f g : C(Sphere d, ℝ)}
    (hf : f ∈ spherePolySubmodule d m) (hg : g ∈ spherePolySubmodule d n) :
    f * g ∈ spherePolySubmodule d (m + n) := by
  rcases mem_spherePolySubmodule_iff.mp hf with ⟨p, hp, rfl⟩
  rcases mem_spherePolySubmodule_iff.mp hg with ⟨q, hq, rfl⟩
  exact mem_spherePolySubmodule_iff.mpr
    ⟨p * q, (MvPolynomial.totalDegree_mul p q).trans (Nat.add_le_add hp hq), map_mul _ _ _⟩

instance instFiniteDimensionalSpherePolySubmodule (d n : ℕ) :
    FiniteDimensional ℝ (spherePolySubmodule d n) := by
  have : spherePolySubmodule d n =
      (Finset.range (n + 1)).sup (MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1))) := by
    rw [spherePolySubmodule_def, Finset.sup_eq_iSup]
    refine le_antisymm (iSup₂_le fun ℓ hℓ ↦ ?_) (iSup₂_le fun ℓ hℓ ↦ ?_)
    · exact le_iSup₂_of_le ℓ (Finset.mem_range.mpr (Nat.lt_succ_of_le hℓ)) le_rfl
    · exact le_iSup₂_of_le ℓ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)) le_rfl
  rw [this]
  infer_instance

/-- Space `Π_n^d` embedded inside `L²(sphereMeasure d)`. -/
def spherePolyLpSubmodule (d n : ℕ) : Submodule ℝ (Lp ℝ 2 (sphereMeasure d)) :=
  ⨆ (ℓ : ℕ) (_ : ℓ ≤ n), MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) ℓ

theorem spherePolyLpSubmodule_def (d n : ℕ) :
    spherePolyLpSubmodule d n =
      ⨆ (ℓ : ℕ) (_ : ℓ ≤ n), MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) ℓ := (rfl)

theorem spherePolyLpSubmodule_eq_map (d n : ℕ) :
    spherePolyLpSubmodule d n =
      (spherePolySubmodule d n).map
        (ContinuousMap.toLp 2 (sphereMeasure d) ℝ).toLinearMap := by
  rw [spherePolyLpSubmodule_def, spherePolySubmodule_def, Submodule.map_iSup]
  refine iSup_congr fun ℓ ↦ ?_
  rw [Submodule.map_iSup]
  rfl

/-- Linear equivalence `Π_n^d ≃ₗ[ℝ] L²(Π_n^d)`. -/
def spherePolyEquivLp (d n : ℕ) : spherePolySubmodule d n ≃ₗ[ℝ] spherePolyLpSubmodule d n :=
  (Submodule.equivMapOfInjective _
    (ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) (sphereMeasure d)) _).trans
    (LinearEquiv.ofEq _ _ (spherePolyLpSubmodule_eq_map d n).symm)

@[simp]
theorem coe_spherePolyEquivLp_apply (d n : ℕ) (p : spherePolySubmodule d n) :
    (spherePolyEquivLp d n p : Lp ℝ 2 (sphereMeasure d)) =
      ContinuousMap.toLp 2 (sphereMeasure d) ℝ (p : C(Sphere d, ℝ)) := (rfl)

instance instFiniteDimensionalSpherePolyLpSubmodule (d n : ℕ) :
    FiniteDimensional ℝ (spherePolyLpSubmodule d n) :=
  Module.Finite.equiv (spherePolyEquivLp d n)

instance instCompleteSpaceSpherePolyLpSubmodule (d n : ℕ) :
    CompleteSpace (spherePolyLpSubmodule d n) :=
  FiniteDimensional.completeSpace ℝ _

private lemma finrank_spherePolyLpSubmodule_eq_sum (d m : ℕ) :
    Module.finrank ℝ (spherePolyLpSubmodule d m) =
      ∑ ℓ ∈ Finset.range (m + 1),
        Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) ℓ) := by
  let V := MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1))
  induction m with
  | zero =>
    have h0 : spherePolyLpSubmodule d 0 = V 0 := by
      rw [spherePolyLpSubmodule_def]
      exact le_antisymm
        (iSup₂_le fun ℓ hℓ ↦ by
          obtain rfl : ℓ = 0 := by omega
          change V 0 ≤ V 0
          exact le_rfl)
        (le_iSup₂_of_le 0 le_rfl le_rfl)
    rw [h0, Finset.range_one, Finset.sum_singleton]
  | succ m ih =>
    have hsplit : spherePolyLpSubmodule d (m + 1) =
        spherePolyLpSubmodule d m ⊔ V (m + 1) := by
      rw [spherePolyLpSubmodule_def, spherePolyLpSubmodule_def]
      refine le_antisymm (iSup₂_le fun ℓ hℓ ↦ ?_) (sup_le ?_ ?_)
      · rcases Nat.le_succ_iff.mp hℓ with hm | rfl
        · exact le_sup_of_le_left (le_iSup₂_of_le ℓ hm le_rfl)
        · exact le_sup_right
      · exact iSup₂_le fun ℓ hℓ ↦ le_iSup₂_of_le ℓ (hℓ.trans (Nat.le_succ m)) le_rfl
      · exact le_iSup₂_of_le (m + 1) le_rfl le_rfl
    have hdisj : Disjoint (spherePolyLpSubmodule d m) (V (m + 1)) := by
      rw [disjoint_iff]
      refine le_antisymm ?_ bot_le
      intro x hx
      rcases Submodule.mem_inf.mp hx with ⟨hx1, hx2⟩
      let W : Submodule ℝ (Lp ℝ 2 (sphereMeasure d)) :=
        { carrier := {u | ⟪u, x⟫ = 0}
          zero_mem' := by simp
          add_mem' := fun {u v} hu hv ↦ by
            change ⟪u + v, x⟫ = 0
            rw [inner_add_left, hu, hv, add_zero]
          smul_mem' := fun c {u} hu ↦ by
            change ⟪c • u, x⟫ = 0
            rw [inner_smul_left, hu, mul_zero] }
      have hleW : spherePolyLpSubmodule d m ≤ W := by
        rw [spherePolyLpSubmodule_def]
        refine iSup₂_le fun ℓ hℓ u hu ↦ ?_
        exact MvPolynomial.orthogonalFamily_sphericalHarmonicLpSubmodule
          (by omega : ℓ ≠ m + 1) ⟨u, hu⟩ ⟨x, hx2⟩
      have hxx : ⟪x, x⟫ = 0 := hleW hx1
      rw [Submodule.mem_bot]
      exact inner_self_eq_zero.mp hxx
    have hfin_add := Submodule.finrank_sup_add_finrank_inf_eq
      (spherePolyLpSubmodule d m) (V (m + 1))
    rw [hdisj.eq_bot, finrank_bot, add_zero] at hfin_add
    rw [hsplit, hfin_add, ih]
    conv_rhs => rw [Finset.sum_range_succ]

/-- Direct-sum dimension formula `dim Π_n^d = ∑_{ℓ=0}^n dim ℋ_ℓ^d`. -/
theorem spherePolySubmodule_directSum_finrank (d n : ℕ) :
    Module.finrank ℝ (spherePolySubmodule d n) =
      ∑ ℓ ∈ Finset.range (n + 1),
        Module.finrank ℝ (MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) ℓ) := by
  rw [(spherePolyEquivLp d n).finrank_eq, finrank_spherePolyLpSubmodule_eq_sum d n]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  exact (MvPolynomial.sphericalHarmonicEquivLp (σ := Fin (d + 1)) ℓ).symm.finrank_eq

/-- Explicit dimension `N(d, ℓ) = dim ℋ_ℓ^d` from Subsection 2.1. -/
theorem finrank_harmonic_eq_choose {d : ℕ} (hd : 2 ≤ d) (ℓ : ℕ) :
    (Module.finrank ℝ (MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) ℓ) : ℝ) =
      if ℓ = 0 then 1
      else (2 * (ℓ : ℝ) + (d : ℝ) - 1) * ((ℓ + d - 2).choose ℓ : ℝ) / ((d : ℝ) - 1) := by
  have hd1 : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  rw [MvPolynomial.finrank_sphericalHarmonicSubmodule]
  have hrec := MvPolynomial.finrank_harmonicSubmodule_fin_succ hd ℓ
  have hnat : ((d - 1 : ℕ) : ℝ) *
      (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ ℓ) : ℝ) =
      ((2 * ℓ + d - 1 : ℕ) : ℝ) * (((ℓ + d - 2).choose ℓ : ℕ) : ℝ) := by
    exact_mod_cast hrec
  rcases ℓ with _ | ℓ
  · simp only [↓reduceIte]
    have h0 : Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ 0) = 1 := by
      rw [MvPolynomial.finrank_harmonicSubmodule_of_le_one (by omega), Nat.multichoose_zero_right]
    rw [h0, Nat.cast_one]
  · simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_sub (by omega : 1 ≤ 2 * (ℓ + 1) + d)] at hnat
    push_cast at hnat ⊢
    field_simp [hd1]
    linarith

/-- Telescoping binomial identity: `∑_{ℓ=0}^n dim ℋ_ℓ^d = C(n+d, d) + C(n+d-1, d)`. -/
theorem finrank_spherePolySubmodule_eq_choose {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    Module.finrank ℝ (spherePolySubmodule d n) =
      (n + d).choose d + (n + d - 1).choose d := by
  rw [spherePolySubmodule_directSum_finrank]
  induction n with
  | zero =>
    rw [Finset.range_one, Finset.sum_singleton, MvPolynomial.finrank_sphericalHarmonicSubmodule,
      MvPolynomial.finrank_harmonicSubmodule_of_le_one (by omega), Nat.multichoose_zero_right]
    simp only [Nat.zero_add, Nat.choose_self]
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.add_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hstep : Module.finrank ℝ (MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) (n + 1)) =
        (n + d).choose (d - 1) + (n + d - 1).choose (d - 1) := by
      rw [MvPolynomial.finrank_sphericalHarmonicSubmodule]
      have hrec := MvPolynomial.finrank_harmonicSubmodule_fin_succ hd (n + 1)
      have hsymm : (n + 1 + d - 2).choose (n + 1) = (n + d - 1).choose (d - 2) := by
        rw [show n + 1 + d - 2 = n + d - 1 by omega, ← Nat.choose_symm (by omega),
          show n + d - 1 - (n + 1) = d - 2 by omega]
      have h1 : (n + d) * (n + d - 1).choose (d - 2) = (n + d).choose (d - 1) * (d - 1) := by
        have hc := Nat.add_one_mul_choose_eq (n + d - 1) (d - 2)
        rw [show n + d - 1 + 1 = n + d by omega, show d - 2 + 1 = d - 1 by omega] at hc
        exact hc
      have h2 : (n + 1) * (n + d - 1).choose (d - 2) =
          (n + d - 1).choose (d - 1) * (d - 1) := by
        have hc := Nat.choose_succ_right_eq (n + d - 1) (d - 2)
        rw [show d - 2 + 1 = d - 1 by omega, show n + d - 1 - (d - 2) = n + 1 by omega] at hc
        linarith
      have hsum_nat : (d - 1) * ((n + d).choose (d - 1) + (n + d - 1).choose (d - 1)) =
          (2 * (n + 1) + d - 1) * (n + 1 + d - 2).choose (n + 1) := by
        rw [hsymm]
        have hlin : (d - 1) * ((n + d).choose (d - 1) + (n + d - 1).choose (d - 1)) =
            (n + d).choose (d - 1) * (d - 1) + (n + d - 1).choose (d - 1) * (d - 1) := by ring
        rw [hlin, ← h1, ← h2]
        have hcoeff : 2 * (n + 1) + d - 1 = (n + d) + (n + 1) := by omega
        rw [hcoeff]; ring
      exact Nat.mul_left_cancel (by omega : 0 < d - 1) (hrec.trans hsum_nat.symm)
    rw [hstep]
    have hp1 : (n + 1 + d).choose d = (n + d).choose (d - 1) + (n + d).choose d := by
      have h := Nat.choose_succ_succ (n + d) (d - 1)
      rwa [show (n + d).succ = n + 1 + d by omega, show (d - 1).succ = d by omega] at h
    have hp2 : (n + 1 + d - 1).choose d =
        (n + d - 1).choose (d - 1) + (n + d - 1).choose d := by
      have h := Nat.choose_succ_succ (n + d - 1) (d - 1)
      rwa [show (n + d - 1).succ = n + 1 + d - 1 by omega, show (d - 1).succ = d by omega] at h
    rw [hp1, hp2]; ring

/-- Closed-form Gamma dimension formula `d_n = ((2n + d) * Γ(n + d)) / (Γ(d + 1) * Γ(n + 1))`. -/
theorem finrank_spherePolySubmodule_eq_gamma {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    (Module.finrank ℝ (spherePolySubmodule d n) : ℝ) =
      ((2 * (n : ℝ) + (d : ℝ)) * Real.Gamma ((n : ℝ) + (d : ℝ))) /
        (Real.Gamma ((d : ℝ) + 1) * Real.Gamma ((n : ℝ) + 1)) := by
  rw [finrank_spherePolySubmodule_eq_choose hd n, Nat.cast_add]
  have h1 : ((n + d).choose d : ℝ) =
      Real.Gamma ((n : ℝ) + (d : ℝ) + 1) /
        (Real.Gamma ((d : ℝ) + 1) * Real.Gamma ((n : ℝ) + 1)) := by
    rw [Nat.cast_choose ℝ (by omega : d ≤ n + d)]
    have ha : (((n + d)! : ℕ) : ℝ) = Real.Gamma ((n : ℝ) + (d : ℝ) + 1) := by
      rw [← Real.Gamma_nat_eq_factorial]; push_cast; ring_nf
    have hb : ((d ! : ℕ) : ℝ) = Real.Gamma ((d : ℝ) + 1) := by
      rw [← Real.Gamma_nat_eq_factorial]
    have hc : (((n + d - d)! : ℕ) : ℝ) = Real.Gamma ((n : ℝ) + 1) := by
      rw [show n + d - d = n by omega, ← Real.Gamma_nat_eq_factorial]
    rw [ha, hb, hc]
  have h2 : ((n + d - 1).choose d : ℝ) =
      (n : ℝ) * Real.Gamma ((n : ℝ) + (d : ℝ)) /
        (Real.Gamma ((d : ℝ) + 1) * Real.Gamma ((n : ℝ) + 1)) := by
    rcases n with _ | n
    · rw [Nat.zero_add, Nat.choose_eq_zero_of_lt (by omega)]; simp
    · rw [Nat.cast_choose ℝ (by omega : d ≤ n + 1 + d - 1)]
      have ha : (((n + 1 + d - 1)! : ℕ) : ℝ) = Real.Gamma (((n + 1 : ℕ) : ℝ) + (d : ℝ)) := by
        rw [show n + 1 + d - 1 = n + d by omega, ← Real.Gamma_nat_eq_factorial]
        push_cast; ring_nf
      have hb : ((d ! : ℕ) : ℝ) = Real.Gamma ((d : ℝ) + 1) := by
        rw [← Real.Gamma_nat_eq_factorial]
      have hc : (((n + 1 + d - 1 - d)! : ℕ) : ℝ) = Real.Gamma ((n : ℝ) + 1) := by
        rw [show n + 1 + d - 1 - d = n by omega, ← Real.Gamma_nat_eq_factorial]
      have hgn : Real.Gamma (((n + 1 : ℕ) : ℝ) + 1) =
          ((n + 1 : ℕ) : ℝ) * Real.Gamma ((n : ℝ) + 1) := by
        rw [show ((n + 1 : ℕ) : ℝ) + 1 = ((n : ℝ) + 1) + 1 by push_cast; ring,
          Real.Gamma_add_one (by positivity)]; push_cast; ring
      rw [ha, hb, hc, hgn]
      have hG1 : Real.Gamma ((d : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
      have hG2 : Real.Gamma ((n : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hG1, hG2, hn1]
  have hnd_ne : (n : ℝ) + (d : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hGd : Real.Gamma ((n : ℝ) + (d : ℝ) + 1) =
      ((n : ℝ) + (d : ℝ)) * Real.Gamma ((n : ℝ) + (d : ℝ)) :=
    Real.Gamma_add_one hnd_ne
  rw [h1, h2, hGd]
  have hG1 : Real.Gamma ((d : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hG2 : Real.Gamma ((n : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp [hG1, hG2]; ring

theorem finrank_spherePolySubmodule_pos (d n : ℕ) :
    0 < Module.finrank ℝ (spherePolySubmodule d n) := by
  rw [spherePolySubmodule_directSum_finrank, Finset.sum_range_succ']
  refine Nat.add_pos_right _ ?_
  rw [MvPolynomial.finrank_sphericalHarmonicSubmodule,
    MvPolynomial.finrank_harmonicSubmodule_of_le_one (by omega), Nat.multichoose_zero_right]
  exact Nat.zero_lt_one

theorem one_le_finrank_spherePolySubmodule (d n : ℕ) :
    1 ≤ Module.finrank ℝ (spherePolySubmodule d n) :=
  finrank_spherePolySubmodule_pos d n

/-! ### 2. Reproducing kernel `E_n(x, y)` and orthogonal projection `S_n` -/

/-- Reproducing kernel `E_n(x, y) = ∑_{ℓ=0}^n Z_ℓ(x, y)` of `Π_n^d`. -/
def reproducingKernel (d n : ℕ) (x y : Sphere d) : ℝ :=
  ∑ ℓ ∈ Finset.range (n + 1), (MvPolynomial.zonalHarmonic ℓ x : C(Sphere d, ℝ)) y

theorem reproducingKernel_def (d n : ℕ) (x y : Sphere d) :
    reproducingKernel d n x y =
      ∑ ℓ ∈ Finset.range (n + 1), (MvPolynomial.zonalHarmonic ℓ x : C(Sphere d, ℝ)) y := (rfl)

@[simp]
theorem reproducingKernel_apply (d n : ℕ) (x y : Sphere d) :
    reproducingKernel d n x y =
      ∑ ℓ ∈ Finset.range (n + 1), (MvPolynomial.zonalHarmonic ℓ x : C(Sphere d, ℝ)) y := (rfl)

theorem reproducingKernel_symm (d n : ℕ) (x y : Sphere d) :
    reproducingKernel d n x y = reproducingKernel d n y x := by
  simp only [reproducingKernel_apply]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  exact MvPolynomial.zonalHarmonic_symm ℓ x y

/-- Continuous function `reproducingKernel d n · y` on `𝕊^d`. -/
def reproducingKernelCont (d n : ℕ) (y : Sphere d) : C(Sphere d, ℝ) :=
  ∑ ℓ ∈ Finset.range (n + 1), (MvPolynomial.zonalHarmonic ℓ y : C(Sphere d, ℝ))

@[simp]
theorem reproducingKernelCont_apply (d n : ℕ) (y x : Sphere d) :
    reproducingKernelCont d n y x = reproducingKernel d n x y := by
  simp only [reproducingKernelCont, ContinuousMap.coe_sum, Finset.sum_apply,
    reproducingKernel_apply]
  refine Finset.sum_congr rfl fun ℓ _ ↦ MvPolynomial.zonalHarmonic_symm ℓ y x

theorem continuous_reproducingKernel_uncurry (d n : ℕ) :
    Continuous (fun p : Sphere d × Sphere d ↦ reproducingKernel d n p.1 p.2) := by
  have : (fun p : Sphere d × Sphere d ↦ reproducingKernel d n p.1 p.2) =
      fun p ↦ ∑ ℓ ∈ Finset.range (n + 1),
        (MvPolynomial.zonalHarmonic ℓ p.1 : C(Sphere d, ℝ)) p.2 := by
    ext p; rfl
  rw [this]
  refine continuous_finsetSum _ fun ℓ _ ↦ ?_
  rcases lt_or_ge d 2 with hd | hd
  · have hz : ∀ x y : Sphere d,
        (MvPolynomial.zonalHarmonic ℓ x : C(Sphere d, ℝ)) y =
          ∑ j : Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) ℓ)),
            ((MvPolynomial.sphericalHarmonicEquivLp ℓ).symm
              (stdOrthonormalBasis ℝ _ j) : C(Sphere d, ℝ)) y *
              ((MvPolynomial.sphericalHarmonicEquivLp ℓ).symm
                (stdOrthonormalBasis ℝ _ j) : C(Sphere d, ℝ)) x := fun x y ↦
      MvPolynomial.zonalHarmonic_apply_eq_sum_orthonormalBasis ℓ _ x y
    simp_rw [hz]
    refine continuous_finsetSum _ fun j _ ↦ ?_
    exact (Continuous.comp (ContinuousMap.continuous _) continuous_snd).mul
      (Continuous.comp (ContinuousMap.continuous _) continuous_fst)
  · have hz : ∀ p : Sphere d × Sphere d,
        (MvPolynomial.zonalHarmonic ℓ p.1 : C(Sphere d, ℝ)) p.2 =
          ((2 * (ℓ : ℝ) + (d : ℝ) - 1) / ((d : ℝ) - 1)) *
            (Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 1) / 2) ℓ).eval
              ⟪(p.1 : EuclideanSpace ℝ (Fin (d + 1))),
                (p.2 : EuclideanSpace ℝ (Fin (d + 1)))⟫ := fun p ↦
      MvPolynomial.zonalHarmonic_fin_succ_apply hd ℓ p.1 p.2
    simp_rw [hz]
    fun_prop

theorem reproducingKernelCont_mem (d n : ℕ) (y : Sphere d) :
    reproducingKernelCont d n y ∈ spherePolySubmodule d n := by
  refine Submodule.sum_mem _ fun ℓ hℓ ↦ ?_
  exact mem_spherePolySubmodule_of_mem_harmonic (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ))
    (MvPolynomial.zonalHarmonic ℓ y).2

private lemma integral_reproducingKernelCont_mul (d n : ℕ) (y : Sphere d)
    {q : C(Sphere d, ℝ)} (hq : q ∈ spherePolySubmodule d n) :
    ∫ u : Sphere d, reproducingKernelCont d n y u * q u ∂sphereMeasure d = q y := by
  let W : Submodule ℝ C(Sphere d, ℝ) :=
    { carrier := {q | ∫ u : Sphere d, reproducingKernelCont d n y u * q u ∂sphereMeasure d = q y}
      zero_mem' := by simp
      add_mem' := by
        intro q₁ q₂ hq₁ hq₂
        change ∫ u, reproducingKernelCont d n y u * (q₁ u + q₂ u) ∂sphereMeasure d = q₁ y + q₂ y
        simp_rw [mul_add]
        have hi₁ : Integrable (fun u ↦ reproducingKernelCont d n y u * q₁ u)
            (sphereMeasure d) :=
          ((reproducingKernelCont d n y).continuous.mul
            q₁.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hi₂ : Integrable (fun u ↦ reproducingKernelCont d n y u * q₂ u)
            (sphereMeasure d) :=
          ((reproducingKernelCont d n y).continuous.mul
            q₂.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        rw [integral_add hi₁ hi₂, hq₁, hq₂]
      smul_mem' := by
        intro c q hq
        change ∫ u, reproducingKernelCont d n y u * (c * q u) ∂sphereMeasure d = c * q y
        have : (fun u ↦ reproducingKernelCont d n y u * (c * q u)) =
            fun u ↦ c * (reproducingKernelCont d n y u * q u) := funext fun _ ↦ by ring
        rw [this, integral_const_mul, hq] }
  have hle : spherePolySubmodule d n ≤ W := by
    refine iSup₂_le fun m hm q hq ↦ ?_
    change ∫ u, reproducingKernelCont d n y u * q u ∂sphereMeasure d = q y
    simp only [reproducingKernelCont, ContinuousMap.coe_sum, Finset.sum_apply, Finset.sum_mul]
    rw [integral_finsetSum (Finset.range (n + 1))
      (f := fun ℓ u ↦ (MvPolynomial.zonalHarmonic ℓ y : C(Sphere d, ℝ)) u * q u) fun ℓ _ ↦
      (((MvPolynomial.zonalHarmonic ℓ y : C(Sphere d, ℝ)).continuous).mul
        q.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
    have hterm (ℓ : ℕ) :
        ∫ u, (MvPolynomial.zonalHarmonic ℓ y : C(Sphere d, ℝ)) u * q u ∂sphereMeasure d =
          if ℓ = m then q y else 0 := by
      split_ifs with hℓm
      · subst hℓm; exact MvPolynomial.integral_zonalHarmonic_mul ℓ y ⟨q, hq⟩
      · rcases MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp
            (MvPolynomial.zonalHarmonic ℓ y).2 with ⟨P, hP, hPq⟩
        rcases MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hq with ⟨Q, hQ, hQq⟩
        rw [← hPq, ← hQq]
        exact MvPolynomial.integral_sphereEval_mul_uniformSphereMeasure_eq_zero_of_ne hP hQ hℓm
    rw [Finset.sum_congr rfl fun ℓ _ ↦ hterm ℓ]
    rw [Finset.sum_ite_eq']
    simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hm)]
  exact hle hq

theorem reproducing_property {d n : ℕ} {p : C(Sphere d, ℝ)} (hp : p ∈ spherePolySubmodule d n)
    (x : Sphere d) :
    ∫ y : Sphere d, p y * reproducingKernel d n x y ∂sphereMeasure d = p x := by
  have h := integral_reproducingKernelCont_mul d n x hp
  refine (integral_congr_ae (ae_of_all _ fun y ↦ ?_)).trans h
  rw [reproducingKernelCont_apply, reproducingKernel_symm, mul_comm]

theorem reproducingKernel_eq_sum_onb {J : Type*} [Fintype J] (d n : ℕ)
    (b : OrthonormalBasis J ℝ (spherePolyLpSubmodule d n)) (x y : Sphere d) :
    reproducingKernel d n x y =
      ∑ j : J, ((spherePolyEquivLp d n).symm (b j) : C(Sphere d, ℝ)) x *
        ((spherePolyEquivLp d n).symm (b j) : C(Sphere d, ℝ)) y := by
  let K : spherePolySubmodule d n := ⟨reproducingKernelCont d n y, reproducingKernelCont_mem d n y⟩
  have hrep (p : spherePolySubmodule d n) :
      ⟪spherePolyEquivLp d n K, spherePolyEquivLp d n p⟫ = (p : C(Sphere d, ℝ)) y := by
    rw [Submodule.coe_inner, coe_spherePolyEquivLp_apply, coe_spherePolyEquivLp_apply,
      ← sphereL2Inner_cont_eq_inner_toLp, sphereL2Inner_def]
    exact integral_reproducingKernelCont_mul d n y p.2
  have hsum := congrArg (spherePolyEquivLp d n).symm (b.sum_repr' (spherePolyEquivLp d n K))
  rw [LinearEquiv.symm_apply_apply, map_sum] at hsum
  have hev := congrArg (fun q : spherePolySubmodule d n ↦ (q : C(Sphere d, ℝ)) x) hsum
  simp only [Submodule.coe_sum, ContinuousMap.sum_apply, map_smul, Submodule.coe_smul_of_tower,
    ContinuousMap.smul_apply, smul_eq_mul] at hev
  rw [← reproducingKernelCont_apply, ← hev]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_comm, ← (spherePolyEquivLp d n).apply_symm_apply (b j), hrep,
    (spherePolyEquivLp d n).symm_apply_apply, mul_comm]

theorem reproducingKernel_eq_sum_gegenbauer {d : ℕ} (hd : 2 ≤ d) (n : ℕ) (x y : Sphere d) :
    reproducingKernel d n x y =
      ∑ ℓ ∈ Finset.range (n + 1),
        (((ℓ : ℝ) + (((d : ℝ) - 1) / 2)) / (((d : ℝ) - 1) / 2)) *
          (Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 1) / 2) ℓ).eval
            ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
              (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by
  simp only [reproducingKernel_apply]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [MvPolynomial.zonalHarmonic_fin_succ_apply hd ℓ x y]
  have hd1 : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  field_simp [hd1]; ring

private lemma gegenbauer_core_of_shift_real (lam : ℝ) (k : ℕ)
    (hA1 : Polynomial.C (((k + 1 : ℕ) : ℝ) + lam) * Polynomial.gegenbauerPoly ℝ lam (k + 1) =
      Polynomial.C lam * (Polynomial.gegenbauerPoly ℝ (lam + 1) (k + 1) -
        if k + 1 < 2 then 0 else Polynomial.gegenbauerPoly ℝ (lam + 1) (k + 1 - 2)))
    (hB0 : Polynomial.C ((k : ℝ) + 2 * lam) * Polynomial.gegenbauerPoly ℝ lam k =
      Polynomial.C (2 * lam) * (Polynomial.gegenbauerPoly ℝ (lam + 1) k -
        if k = 0 then 0 else Polynomial.X * Polynomial.gegenbauerPoly ℝ (lam + 1) (k - 1))) :
    Polynomial.C ((k : ℝ) + 2) * Polynomial.gegenbauerPoly ℝ lam (k + 2) =
      Polynomial.C (2 * lam) *
        (Polynomial.X * Polynomial.gegenbauerPoly ℝ (lam + 1) (k + 1) -
          Polynomial.gegenbauerPoly ℝ (lam + 1) k) := by
  have hrec := Polynomial.gegenbauerPoly_recurrence ℝ lam k
  rw [Polynomial.smul_eq_C_mul] at hrec
  have hstep : Polynomial.C (2 * ((k : ℝ) + 1 + lam)) * Polynomial.X *
      Polynomial.gegenbauerPoly ℝ lam (k + 1) =
      Polynomial.C 2 * Polynomial.X *
        (Polynomial.C (((k + 1 : ℕ) : ℝ) + lam) * Polynomial.gegenbauerPoly ℝ lam (k + 1)) := by
    simp only [Nat.cast_add, Nat.cast_one, map_mul, map_add, map_ofNat, map_one]; ring
  rw [hrec, hstep, hA1, hB0]
  rcases k with _ | k'
  · simp only [Nat.zero_add, show (1 : ℕ) < 2 by omega, ↓reduceIte, sub_zero,
      Polynomial.gegenbauerPoly_zero, map_mul, map_ofNat]; ring
  · simp only [show ¬(k' + 1 + 1 < 2) by omega, ↓reduceIte,
      show k' + 1 + 1 - 2 = k' by omega, Nat.succ_ne_zero,
      show k' + 1 - 1 = k' by omega, map_mul, map_ofNat]; ring

private lemma gegenbauer_shift_identities_real (lam : ℝ) (n : ℕ) :
    (Polynomial.C ((n : ℝ) + lam) * Polynomial.gegenbauerPoly ℝ lam n =
      Polynomial.C lam * (Polynomial.gegenbauerPoly ℝ (lam + 1) n -
        if n < 2 then 0 else Polynomial.gegenbauerPoly ℝ (lam + 1) (n - 2))) ∧
    (Polynomial.C ((n : ℝ) + 2 * lam) * Polynomial.gegenbauerPoly ℝ lam n =
      Polynomial.C (2 * lam) * (Polynomial.gegenbauerPoly ℝ (lam + 1) n -
        if n = 0 then 0 else Polynomial.X * Polynomial.gegenbauerPoly ℝ (lam + 1) (n - 1))) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => constructor <;> simp
    | 1 =>
      constructor
      · simp only [Nat.cast_one, show (1 : ℕ) < 2 by omega, ↓reduceIte, sub_zero,
          Polynomial.gegenbauerPoly_one, map_add, map_mul, map_ofNat, map_one]; ring
      · simp only [Nat.cast_one, Nat.one_ne_zero, ↓reduceIte, Nat.sub_self,
          Polynomial.gegenbauerPoly_one, Polynomial.gegenbauerPoly_zero, mul_one,
          map_add, map_mul, map_ofNat, map_one]; ring
    | k + 2 =>
      have hn2 : (Polynomial.C ((k : ℝ) + 2) : ℝ[X]) ≠ 0 := by
        rw [Ne, Polynomial.C_eq_zero]; positivity
      have hrec1 := Polynomial.gegenbauerPoly_recurrence ℝ (lam + 1) k
      rw [Polynomial.smul_eq_C_mul] at hrec1
      have hcore := gegenbauer_core_of_shift_real lam k
        (ih (k + 1) (by omega)).1 (ih k (by omega)).2
      constructor
      · simp only [show ¬(k + 2 < 2) by omega, ↓reduceIte, Nat.add_sub_cancel,
          show ((k + 2 : ℕ) : ℝ) + lam = (k : ℝ) + 2 + lam by push_cast; ring]
        apply mul_left_cancel₀ hn2
        have hdiff : Polynomial.C ((k : ℝ) + 2) *
            (Polynomial.gegenbauerPoly ℝ (lam + 1) (k + 2) -
              Polynomial.gegenbauerPoly ℝ (lam + 1) k) =
            Polynomial.C (2 * ((k : ℝ) + 2 + lam)) *
              (Polynomial.X * Polynomial.gegenbauerPoly ℝ (lam + 1) (k + 1) -
                Polynomial.gegenbauerPoly ℝ (lam + 1) k) := by
          rw [mul_sub, hrec1]
          simp only [map_mul, map_add, map_ofNat, map_one]; ring
        simp only [map_mul, map_add, map_ofNat] at hcore hdiff ⊢
        linear_combination
          (Polynomial.C (k : ℝ) + 2 + Polynomial.C lam) * hcore - Polynomial.C lam * hdiff
      · simp only [Nat.succ_ne_zero, ↓reduceIte, show k + 2 - 1 = k + 1 by omega,
          show ((k + 2 : ℕ) : ℝ) + 2 * lam = (k : ℝ) + 2 + 2 * lam by push_cast; ring]
        apply mul_left_cancel₀ hn2
        have hdiff : Polynomial.C ((k : ℝ) + 2) *
            (Polynomial.gegenbauerPoly ℝ (lam + 1) (k + 2) -
              Polynomial.X * Polynomial.gegenbauerPoly ℝ (lam + 1) (k + 1)) =
            Polynomial.C ((k : ℝ) + 2 + 2 * lam) *
              (Polynomial.X * Polynomial.gegenbauerPoly ℝ (lam + 1) (k + 1) -
                Polynomial.gegenbauerPoly ℝ (lam + 1) k) := by
          rw [mul_sub, hrec1]
          simp only [map_mul, map_add, map_ofNat, map_one]; ring
        linear_combination
          Polynomial.C ((k : ℝ) + 2 + 2 * lam) * hcore - Polynomial.C (2 * lam) * hdiff

private lemma gegenbauer_sum_coeff_identity (lam : ℝ) (n : ℕ) :
    Polynomial.C ((n : ℝ) + lam) * Polynomial.gegenbauerPoly ℝ lam n =
      Polynomial.C lam * (Polynomial.gegenbauerPoly ℝ (lam + 1) n -
        if n < 2 then 0 else Polynomial.gegenbauerPoly ℝ (lam + 1) (n - 2)) :=
  (gegenbauer_shift_identities_real lam n).1

private lemma telescoping_sub_two_sum (f : ℕ → ℝ) (n : ℕ) :
    ∑ ℓ ∈ Finset.range (n + 1), (f ℓ - if ℓ < 2 then 0 else f (ℓ - 2)) =
      f n + if n = 0 then 0 else f (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rcases n with _ | k
    · simp; ring
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        show ¬(k + 2 < 2) by omega, show k + 2 - 2 = k by omega]
      ring

/-- Closed form `E_n(x, y) = (C_n^{λ+1} + C_{n-1}^{λ+1})(⟨x, y⟩)` for `λ = (d - 1)/2`, `n ≥ 1`. -/
theorem reproducingKernel_eq_gegenbauer_succ_add {d : ℕ} (hd : 2 ≤ d) (n : ℕ)
    (x y : Sphere d) :
    reproducingKernel d n x y =
      let lam : ℝ := ((d : ℝ) - 1) / 2
      let t : ℝ := ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
        (y : EuclideanSpace ℝ (Fin (d + 1)))⟫
      (Polynomial.gegenbauerPoly ℝ (lam + 1) n).eval t +
        if n = 0 then 0 else (Polynomial.gegenbauerPoly ℝ (lam + 1) (n - 1)).eval t := by
  dsimp only
  rw [reproducingKernel_eq_sum_gegenbauer hd n x y]
  set lam : ℝ := ((d : ℝ) - 1) / 2
  set t : ℝ := ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫
  have hlam : lam ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp [lam]; linarith
  have hterm (ℓ : ℕ) :
      (((ℓ : ℝ) + lam) / lam) * (Polynomial.gegenbauerPoly ℝ lam ℓ).eval t =
        (Polynomial.gegenbauerPoly ℝ (lam + 1) ℓ).eval t -
          if ℓ < 2 then 0 else (Polynomial.gegenbauerPoly ℝ (lam + 1) (ℓ - 2)).eval t := by
    have hid := congrArg (Polynomial.eval t) (gegenbauer_sum_coeff_identity lam ℓ)
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub] at hid
    split_ifs at hid ⊢ with hℓ
    · simp only [Polynomial.eval_zero, sub_zero] at hid ⊢
      calc (((ℓ : ℝ) + lam) / lam) * (Polynomial.gegenbauerPoly ℝ lam ℓ).eval t
          = (((ℓ : ℝ) + lam) * (Polynomial.gegenbauerPoly ℝ lam ℓ).eval t) / lam := by ring
        _ = (lam * (Polynomial.gegenbauerPoly ℝ (lam + 1) ℓ).eval t) / lam := by rw [hid]
        _ = (Polynomial.gegenbauerPoly ℝ (lam + 1) ℓ).eval t := by field_simp [hlam]
    · calc (((ℓ : ℝ) + lam) / lam) * (Polynomial.gegenbauerPoly ℝ lam ℓ).eval t
          = (((ℓ : ℝ) + lam) * (Polynomial.gegenbauerPoly ℝ lam ℓ).eval t) / lam := by ring
        _ = (lam * ((Polynomial.gegenbauerPoly ℝ (lam + 1) ℓ).eval t -
            (Polynomial.gegenbauerPoly ℝ (lam + 1) (ℓ - 2)).eval t)) / lam := by rw [hid]
        _ = (Polynomial.gegenbauerPoly ℝ (lam + 1) ℓ).eval t -
            (Polynomial.gegenbauerPoly ℝ (lam + 1) (ℓ - 2)).eval t := by field_simp [hlam]
  simp_rw [hterm]
  exact telescoping_sub_two_sum (fun ℓ ↦ (Polynomial.gegenbauerPoly ℝ (lam + 1) ℓ).eval t) n

theorem reproducingKernel_self_eq_finrank (d n : ℕ) (x : Sphere d) :
    reproducingKernel d n x x = (Module.finrank ℝ (spherePolySubmodule d n) : ℝ) := by
  rw [reproducingKernel_apply, spherePolySubmodule_directSum_finrank, Nat.cast_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [MvPolynomial.zonalHarmonic_apply_self, MvPolynomial.finrank_sphericalHarmonicSubmodule]

theorem abs_reproducingKernel_le_finrank (d n : ℕ) (x y : Sphere d) :
    |reproducingKernel d n x y| ≤ (Module.finrank ℝ (spherePolySubmodule d n) : ℝ) := by
  rw [reproducingKernel_apply, spherePolySubmodule_directSum_finrank, Nat.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ _ ↦ ?_)
  rw [MvPolynomial.finrank_sphericalHarmonicSubmodule]
  exact MvPolynomial.abs_zonalHarmonic_apply_le ℓ x y

/-- Equation (2.01): `E_n(x, x) ≍ (n + 1)^d` for all `d ≥ 2`, `n : ℕ`. -/
theorem reproducingKernel_diag_bounds {d : ℕ} (hd : 2 ≤ d) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ (n : ℕ) (x : Sphere d),
      c₁ * ((n : ℝ) + 1) ^ d ≤ reproducingKernel d n x x ∧
        reproducingKernel d n x x ≤ c₂ * ((n : ℝ) + 1) ^ d := by
  refine ⟨1 / (d ! : ℝ), by positivity, 2 * ((d : ℝ) + 1) ^ d / (d ! : ℝ), by positivity, ?_⟩
  intro n x
  rw [reproducingKernel_self_eq_finrank, finrank_spherePolySubmodule_eq_choose hd n, Nat.cast_add]
  have hprod : ((n + d).choose d * d ! : ℕ) = ∏ i ∈ Finset.range d, (n + 1 + i) := by
    have hdesc := Nat.descFactorial_eq_factorial_mul_choose (n + d) d
    rw [mul_comm, Nat.descFactorial_eq_prod_range] at hdesc
    rw [← hdesc, ← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi' : i < d := Finset.mem_range.mp hi
    omega
  have hprodR : ((n + d).choose d : ℝ) * (d ! : ℝ) =
      ∏ i ∈ Finset.range d, ((n : ℝ) + 1 + (i : ℝ)) := by
    have h := congrArg (Nat.cast : ℕ → ℝ) hprod
    push_cast at h ⊢
    exact h
  have hfac_pos : (0 : ℝ) < (d ! : ℝ) := by positivity
  have hlow_nat : (n + 1) ^ d ≤ ∏ i ∈ Finset.range d, (n + 1 + i) := by
    calc (n + 1) ^ d
        = ∏ _i ∈ Finset.range d, (n + 1) := by simp
      _ ≤ ∏ i ∈ Finset.range d, (n + 1 + i) := Finset.prod_le_prod fun i _ ↦ by omega
  have hhigh_nat : ∏ i ∈ Finset.range d, (n + 1 + i) ≤ ((d + 1) * (n + 1)) ^ d := by
    calc ∏ i ∈ Finset.range d, (n + 1 + i)
        ≤ ∏ _i ∈ Finset.range d, ((d + 1) * (n + 1)) := by
          refine Finset.prod_le_prod fun i hi ↦ ?_
          have hid : i ≤ d := (Finset.mem_range.mp hi).le
          nlinarith
      _ = ((d + 1) * (n + 1)) ^ d := by simp
  have hlow_prod : ((n : ℝ) + 1) ^ d ≤ ∏ i ∈ Finset.range d, ((n : ℝ) + 1 + (i : ℝ)) := by
    have hle : (((n + 1) ^ d : ℕ) : ℝ) ≤ ((∏ i ∈ Finset.range d, (n + 1 + i) : ℕ) : ℝ) := by
      exact_mod_cast hlow_nat
    push_cast at hle
    exact hle
  have hhigh_prod : ∏ i ∈ Finset.range d, ((n : ℝ) + 1 + (i : ℝ)) ≤
      (((d : ℝ) + 1) * ((n : ℝ) + 1)) ^ d := by
    have hle : ((∏ i ∈ Finset.range d, (n + 1 + i) : ℕ) : ℝ) ≤
        ((((d + 1) * (n + 1)) ^ d : ℕ) : ℝ) := by
      exact_mod_cast hhigh_nat
    push_cast at hle
    exact hle
  have hch_low : (1 / (d ! : ℝ)) * ((n : ℝ) + 1) ^ d ≤ ((n + d).choose d : ℝ) := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hfac_pos, hprodR]
    exact hlow_prod
  have hch_high : ((n + d).choose d : ℝ) ≤ ((d : ℝ) + 1) ^ d / (d ! : ℝ) * ((n : ℝ) + 1) ^ d := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hfac_pos, hprodR]
    calc ∏ i ∈ Finset.range d, ((n : ℝ) + 1 + (i : ℝ))
        ≤ (((d : ℝ) + 1) * ((n : ℝ) + 1)) ^ d := hhigh_prod
      _ = ((d : ℝ) + 1) ^ d * ((n : ℝ) + 1) ^ d := mul_pow _ _ _
  have hle_prev : ((n + d - 1).choose d : ℝ) ≤ ((n + d).choose d : ℝ) := by
    exact_mod_cast Nat.choose_le_choose d (by omega : n + d - 1 ≤ n + d)
  constructor
  · linarith [Nat.cast_nonneg (α := ℝ) ((n + d - 1).choose d)]
  · calc ((n + d).choose d : ℝ) + ((n + d - 1).choose d : ℝ)
        ≤ 2 * ((n + d).choose d : ℝ) := by linarith
      _ ≤ 2 * (((d : ℝ) + 1) ^ d / (d ! : ℝ) * ((n : ℝ) + 1) ^ d) := by linarith
      _ = 2 * ((d : ℝ) + 1) ^ d / (d ! : ℝ) * ((n : ℝ) + 1) ^ d := by ring

/-- Equation (2.01) for `n ≥ 1`: `c₁ * n^d ≤ E_n(x, x) ≤ c₂ * n^d`. -/
theorem reproducingKernel_diag_bounds_pos {d : ℕ} (hd : 2 ≤ d) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ x : Sphere d,
      c₁ * (n : ℝ) ^ d ≤ reproducingKernel d n x x ∧
        reproducingKernel d n x x ≤ c₂ * (n : ℝ) ^ d := by
  rcases reproducingKernel_diag_bounds hd with ⟨c₁, hc₁, c₂, hc₂, h⟩
  refine ⟨c₁, hc₁, c₂ * 2 ^ d, by positivity, fun {n} hn x ↦ ?_⟩
  rcases h n x with ⟨hlo, hhi⟩
  have hn1 : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hn2 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hpow1 : (n : ℝ) ^ d ≤ ((n : ℝ) + 1) ^ d :=
    pow_le_pow_left₀ (by positivity) hn1 d
  have hpow2 : ((n : ℝ) + 1) ^ d ≤ 2 ^ d * (n : ℝ) ^ d := by
    calc ((n : ℝ) + 1) ^ d ≤ (2 * (n : ℝ)) ^ d := pow_le_pow_left₀ (by positivity) hn2 d
      _ = 2 ^ d * (n : ℝ) ^ d := mul_pow _ _ _
  exact ⟨(mul_le_mul_of_nonneg_left hpow1 hc₁.le).trans hlo,
    hhi.trans (by nlinarith [mul_le_mul_of_nonneg_left hpow2 hc₂.le])⟩

/-! ### 3. Orthogonal projection `S_n` on `L²(𝕊^d)` and `C(𝕊^d)` -/

/-- Integral kernel operator `(S_n f)(x) = ∫ y, f y * E_n(x, y) ∂σ`. -/
def sphereProjFun (d n : ℕ) (f : Sphere d → ℝ) (x : Sphere d) : ℝ :=
  ∫ y : Sphere d, f y * reproducingKernel d n x y ∂sphereMeasure d

theorem sphereProjFun_def (d n : ℕ) (f : Sphere d → ℝ) (x : Sphere d) :
    sphereProjFun d n f x =
      ∫ y : Sphere d, f y * reproducingKernel d n x y ∂sphereMeasure d := (rfl)

@[simp]
theorem sphereProjFun_apply (d n : ℕ) (f : Sphere d → ℝ) (x : Sphere d) :
    sphereProjFun d n f x =
      ∫ y : Sphere d, f y * reproducingKernel d n x y ∂sphereMeasure d := (rfl)

private lemma sphereProjFun_eq_sum_onb {J : Type*} [Fintype J] (d n : ℕ)
    (b : OrthonormalBasis J ℝ (spherePolyLpSubmodule d n))
    {f : Sphere d → ℝ} (hf : Integrable f (sphereMeasure d)) (x : Sphere d) :
    sphereProjFun d n f x =
      ∑ j : J, (∫ y : Sphere d,
        f y * ((spherePolyEquivLp d n).symm (b j) : C(Sphere d, ℝ)) y ∂sphereMeasure d) *
          ((spherePolyEquivLp d n).symm (b j) : C(Sphere d, ℝ)) x := by
  rw [sphereProjFun_apply]
  simp_rw [reproducingKernel_eq_sum_onb d n b x, Finset.mul_sum]
  have hint (j : J) : Integrable (fun y : Sphere d ↦
      f y * (((spherePolyEquivLp d n).symm (b j) : C(Sphere d, ℝ)) x *
        ((spherePolyEquivLp d n).symm (b j) : C(Sphere d, ℝ)) y)) (sphereMeasure d) := by
    let g : C(Sphere d, ℝ) :=
      ((spherePolyEquivLp d n).symm (b j) : C(Sphere d, ℝ)) x •
        ((spherePolyEquivLp d n).symm (b j) : C(Sphere d, ℝ))
    have hfun : (fun y : Sphere d ↦
        f y * (((spherePolyEquivLp d n).symm (b j) : C(Sphere d, ℝ)) x *
          ((spherePolyEquivLp d n).symm (b j) : C(Sphere d, ℝ)) y)) =
        fun y ↦ g y * f y := funext fun y ↦ by simp [g]; ring
    rw [hfun]
    exact hf.bdd_mul g.continuous.aestronglyMeasurable
      (ae_of_all _ fun y ↦ g.norm_coe_le_norm y)
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfac : (fun y : Sphere d ↦
      f y * (((spherePolyEquivLp d n).symm (b j) : C(Sphere d, ℝ)) x *
        ((spherePolyEquivLp d n).symm (b j) : C(Sphere d, ℝ)) y)) =
      fun y ↦ ((spherePolyEquivLp d n).symm (b j) : C(Sphere d, ℝ)) x *
        (f y * ((spherePolyEquivLp d n).symm (b j) : C(Sphere d, ℝ)) y) :=
    funext fun _ ↦ by ring
  rw [hfac, integral_const_mul, mul_comm]

/-- Continuous spherical polynomial projection `S_n f ∈ Π_n^d` for any `σ`-integrable `f`. -/
def sphereProjContOfIntegrable (d n : ℕ) {f : Sphere d → ℝ}
    (_hf : Integrable f (sphereMeasure d)) : spherePolySubmodule d n :=
  let b := stdOrthonormalBasis ℝ (spherePolyLpSubmodule d n)
  ∑ j, (∫ y : Sphere d, f y * ((spherePolyEquivLp d n).symm (b j) : C(Sphere d, ℝ)) y
      ∂sphereMeasure d) • (spherePolyEquivLp d n).symm (b j)

@[simp]
theorem sphereProjContOfIntegrable_apply (d n : ℕ) {f : Sphere d → ℝ}
    (hf : Integrable f (sphereMeasure d)) (x : Sphere d) :
    ((sphereProjContOfIntegrable d n hf : spherePolySubmodule d n) : C(Sphere d, ℝ)) x =
      sphereProjFun d n f x := by
  let b := stdOrthonormalBasis ℝ (spherePolyLpSubmodule d n)
  rw [sphereProjFun_eq_sum_onb d n b hf x]
  simp [sphereProjContOfIntegrable, b]

/-- Continuous orthogonal projection `S_n f : C(𝕊^d, ℝ)` for `f : C(𝕊^d, ℝ)`. -/
def sphereProjCont (d n : ℕ) (f : C(Sphere d, ℝ)) : C(Sphere d, ℝ) :=
  (sphereProjContOfIntegrable d n
    (f.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) : spherePolySubmodule d n)

@[simp]
theorem sphereProjCont_apply (d n : ℕ) (f : C(Sphere d, ℝ)) (x : Sphere d) :
    sphereProjCont d n f x = sphereProjFun d n f x :=
  sphereProjContOfIntegrable_apply d n _ x

theorem sphereProjCont_mem (d n : ℕ) (f : C(Sphere d, ℝ)) :
    sphereProjCont d n f ∈ spherePolySubmodule d n :=
  (sphereProjContOfIntegrable d n _).2

theorem sphereProjCont_of_mem {d n : ℕ} {p : C(Sphere d, ℝ)} (hp : p ∈ spherePolySubmodule d n) :
    sphereProjCont d n p = p := by
  ext x
  rw [sphereProjCont_apply, sphereProjFun_apply]
  exact reproducing_property hp x

theorem continuous_reproducingKernel_right (d n : ℕ) (x : Sphere d) :
    Continuous (fun y : Sphere d ↦ reproducingKernel d n x y) :=
  (reproducingKernelCont d n x).continuous.congr fun y ↦ by
    rw [reproducingKernelCont_apply, reproducingKernel_symm]

theorem abs_sphereProjCont_le (d n : ℕ) (f : C(Sphere d, ℝ)) (x : Sphere d) :
    |sphereProjCont d n f x| ≤ (Module.finrank ℝ (spherePolySubmodule d n) : ℝ) * ‖f‖ := by
  rw [sphereProjCont_apply, sphereProjFun_apply]
  have hk_cont : Continuous (fun y : Sphere d ↦ reproducingKernel d n x y) :=
    continuous_reproducingKernel_right d n x
  have hint : Integrable (fun y : Sphere d ↦ f y * reproducingKernel d n x y) (sphereMeasure d) :=
    (f.continuous.mul hk_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hle : (fun y : Sphere d ↦ ‖f y * reproducingKernel d n x y‖) ≤
      fun _ ↦ (Module.finrank ℝ (spherePolySubmodule d n) : ℝ) * ‖f‖ := by
    intro y
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, mul_comm]
    exact mul_le_mul (abs_reproducingKernel_le_finrank d n x y) (f.norm_coe_le_norm y)
      (abs_nonneg _) (Nat.cast_nonneg _)
  refine (integral_mono hint.norm
    (integrable_const ((Module.finrank ℝ (spherePolySubmodule d n) : ℝ) * ‖f‖)) hle).trans ?_
  simp [probReal_univ]

private def sphereProjLM (d n : ℕ) : C(Sphere d, ℝ) →ₗ[ℝ] C(Sphere d, ℝ) where
  toFun := sphereProjCont d n
  map_add' f g := by
    ext x
    simp only [sphereProjCont_apply, sphereProjFun_apply, ContinuousMap.add_apply, add_mul]
    have hk_cont : Continuous (fun y : Sphere d ↦ reproducingKernel d n x y) :=
      continuous_reproducingKernel_right d n x
    have hf : Integrable (fun y : Sphere d ↦ f y * reproducingKernel d n x y)
        (sphereMeasure d) :=
      (f.continuous.mul hk_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hg : Integrable (fun y : Sphere d ↦ g y * reproducingKernel d n x y)
        (sphereMeasure d) :=
      (g.continuous.mul hk_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    exact integral_add hf hg
  map_smul' c f := by
    ext x
    simp only [sphereProjCont_apply, sphereProjFun_apply, ContinuousMap.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    have hmul : (fun y : Sphere d ↦ (c * f y) * reproducingKernel d n x y) =
        fun y ↦ c * (f y * reproducingKernel d n x y) := funext fun _ ↦ by ring
    rw [hmul, integral_const_mul]

private lemma sphereProjLM_bound (d n : ℕ) (f : C(Sphere d, ℝ)) :
    ‖sphereProjLM d n f‖ ≤ (Module.finrank ℝ (spherePolySubmodule d n) : ℝ) * ‖f‖ := by
  change ‖sphereProjCont d n f‖ ≤ _
  exact (ContinuousMap.norm_le (sphereProjCont d n f)
    (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg f))).mpr fun x ↦
      (Real.norm_eq_abs _).symm ▸ abs_sphereProjCont_le d n f x

/-- Bounded linear operator `S_n : C(𝕊^d, ℝ) →L[ℝ] C(𝕊^d, ℝ)`. -/
def sphereProjOp (d n : ℕ) : C(Sphere d, ℝ) →L[ℝ] C(Sphere d, ℝ) :=
  (sphereProjLM d n).mkContinuous (Module.finrank ℝ (spherePolySubmodule d n) : ℝ)
    (sphereProjLM_bound d n)

@[simp]
theorem sphereProjOp_apply (d n : ℕ) (f : C(Sphere d, ℝ)) :
    sphereProjOp d n f = sphereProjCont d n f := by
  rw [sphereProjOp, LinearMap.mkContinuous_apply]
  rfl

theorem sphereProjOp_idem (d n : ℕ) (f : C(Sphere d, ℝ)) :
    sphereProjOp d n (sphereProjOp d n f) = sphereProjOp d n f := by
  rw [sphereProjOp_apply, sphereProjOp_apply]
  exact sphereProjCont_of_mem (sphereProjCont_mem d n f)

/-- Orthogonal projection `S_n : L²(𝕊^d) →L[ℝ] L²(𝕊^d)` onto `Π_n^d`. -/
def sphereProjLp (d n : ℕ) : Lp ℝ 2 (sphereMeasure d) →L[ℝ] Lp ℝ 2 (sphereMeasure d) :=
  MvPolynomial.spherePolyProj (Fin (d + 1)) n

theorem sphereProjLp_def (d n : ℕ) :
    sphereProjLp d n = MvPolynomial.spherePolyProj (Fin (d + 1)) n := (rfl)

theorem toLp_sphereProjContOfIntegrable_eq_sphereProjLp (d n : ℕ)
    (f : Lp ℝ 2 (sphereMeasure d)) :
    ContinuousMap.toLp 2 (sphereMeasure d) ℝ
        ((sphereProjContOfIntegrable d n
          ((Lp.memLp f).integrable one_le_two) : spherePolySubmodule d n) : C(Sphere d, ℝ)) =
      sphereProjLp d n f := by
  let hint : Integrable (f : Sphere d → ℝ) (sphereMeasure d) := (Lp.memLp f).integrable one_le_two
  let pC : C(Sphere d, ℝ) :=
    ((sphereProjContOfIntegrable d n hint : spherePolySubmodule d n) : C(Sphere d, ℝ))
  let lhs : Lp ℝ 2 (sphereMeasure d) := ContinuousMap.toLp 2 (sphereMeasure d) ℝ pC
  have hlhs_mem : lhs ∈ spherePolyLpSubmodule d n := by
    rw [spherePolyLpSubmodule_eq_map]
    exact Submodule.mem_map_of_mem (sphereProjContOfIntegrable d n hint).2
  have hrhs_mem : sphereProjLp d n f ∈ spherePolyLpSubmodule d n :=
    MvPolynomial.spherePolyProj_mem n f
  have hinner_eq : ∀ q ∈ spherePolyLpSubmodule d n,
      ⟪lhs, q⟫ = ⟪sphereProjLp d n f, q⟫ := by
    intro q hq
    have hlhs_q : ∀ w ∈ spherePolyLpSubmodule d n, ⟪lhs, w⟫ = ⟪f, w⟫ := by
      intro w hw
      rw [spherePolyLpSubmodule_eq_map] at hw
      rcases hw with ⟨g, hg, rfl⟩
      change ⟪ContinuousMap.toLp 2 (sphereMeasure d) ℝ pC,
          ContinuousMap.toLp 2 (sphereMeasure d) ℝ g⟫ =
        ⟪f, ContinuousMap.toLp 2 (sphereMeasure d) ℝ g⟫
      rw [← sphereL2Inner_cont_eq_inner_toLp, sphereL2Inner_def]
      have hpC (x : Sphere d) :
          pC x = ∫ y : Sphere d, f y * reproducingKernel d n x y ∂sphereMeasure d :=
        sphereProjContOfIntegrable_apply d n hint x
      simp_rw [hpC]
      have hmul_in (x : Sphere d) :
          (∫ y : Sphere d, f y * reproducingKernel d n x y ∂sphereMeasure d) * g x =
            ∫ y : Sphere d, f y * (g x * reproducingKernel d n x y) ∂sphereMeasure d := by
        rw [← integral_mul_const]
        refine integral_congr_ae (ae_of_all _ fun y ↦ by ring)
      simp_rw [hmul_in]
      have hF_int : Integrable (fun xy : Sphere d × Sphere d ↦
          f xy.2 * (g xy.1 * reproducingKernel d n xy.1 xy.2))
          ((sphereMeasure d).prod (sphereMeasure d)) := by
        let G : Sphere d × Sphere d → ℝ := fun xy ↦ g xy.1 * reproducingKernel d n xy.1 xy.2
        have hGcont : Continuous G :=
          (g.continuous.comp continuous_fst).mul (continuous_reproducingKernel_uncurry d n)
        have hfsnd : Integrable (fun xy : Sphere d × Sphere d ↦ f xy.2)
            ((sphereMeasure d).prod (sphereMeasure d)) :=
          hint.comp_snd (sphereMeasure d)
        have hG_bdd : ∀ᵐ xy ∂((sphereMeasure d).prod (sphereMeasure d)),
            ‖G xy‖ ≤ ‖g‖ * (Module.finrank ℝ (spherePolySubmodule d n) : ℝ) := by
          refine ae_of_all _ fun xy ↦ ?_
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (g.norm_coe_le_norm xy.1) (abs_reproducingKernel_le_finrank d n _ _)
            (abs_nonneg _) (norm_nonneg g)
        have hprod := hfsnd.bdd_mul hGcont.aestronglyMeasurable hG_bdd
        refine hprod.congr (ae_of_all _ fun xy ↦ by dsimp [G]; ring)
      rw [MeasureTheory.integral_integral_swap hF_int]
      have hrhs_f : ⟪f, ContinuousMap.toLp 2 (sphereMeasure d) ℝ g⟫ =
          ∫ y : Sphere d, f y * g y ∂sphereMeasure d := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [g.coeFn_toAEEqFun (sphereMeasure d)] with y hy
        simp [hy, mul_comm]
      rw [hrhs_f]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      have hfac : (fun x : Sphere d ↦ f y * (g x * reproducingKernel d n x y)) =
          fun x ↦ f y * (g x * reproducingKernel d n y x) := by
        funext x; rw [reproducingKernel_symm]
      rw [hfac, integral_const_mul, reproducing_property hg y]
    have hrhs_q : ∀ w ∈ spherePolyLpSubmodule d n, ⟪sphereProjLp d n f, w⟫ = ⟪f, w⟫ := by
      let W : Submodule ℝ (Lp ℝ 2 (sphereMeasure d)) :=
        { carrier := {w | ⟪sphereProjLp d n f, w⟫ = ⟪f, w⟫}
          zero_mem' := by simp
          add_mem' := fun {u v} hu hv ↦ by
            change ⟪sphereProjLp d n f, u + v⟫ = ⟪f, u + v⟫
            rw [inner_add_right, inner_add_right, hu, hv]
          smul_mem' := fun c {u} hu ↦ by
            change ⟪sphereProjLp d n f, c • u⟫ = ⟪f, c • u⟫
            rw [inner_smul_right, inner_smul_right, hu] }
      have hle : spherePolyLpSubmodule d n ≤ W := by
        refine iSup₂_le fun ℓ hℓ w hw ↦ ?_
        change ⟪sphereProjLp d n f, w⟫ = ⟪f, w⟫
        rw [sphereProjLp_def, MvPolynomial.spherePolyProj_apply, sum_inner]
        have hterm (m : ℕ) (_ : m ∈ Finset.range (n + 1)) :
            ⟪MvPolynomial.sphereHarmonicProj (Fin (d + 1)) m f, w⟫ =
              if m = ℓ then ⟪f, w⟫ else 0 := by
          rw [MvPolynomial.inner_sphereHarmonicProj_left]
          split_ifs with hml
          · subst hml; rw [MvPolynomial.sphereHarmonicProj_of_mem hw]
          · rw [MvPolynomial.sphereHarmonicProj_of_mem_of_ne hml hw, inner_zero_right]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hℓ)]
      exact fun w hw ↦ hle hw
    rw [hlhs_q q hq, hrhs_q q hq]
  have hdiff_zero : ⟪lhs - sphereProjLp d n f, lhs - sphereProjLp d n f⟫ = 0 := by
    rw [inner_sub_left, sub_eq_zero]
    exact hinner_eq _ ((spherePolyLpSubmodule d n).sub_mem hlhs_mem hrhs_mem)
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hdiff_zero)

theorem toLp_sphereProjCont_eq_sphereProjLp (d n : ℕ) (f : C(Sphere d, ℝ)) :
    ContinuousMap.toLp 2 (sphereMeasure d) ℝ (sphereProjCont d n f) =
      sphereProjLp d n (ContinuousMap.toLp 2 (sphereMeasure d) ℝ f) := by
  have h1 := toLp_sphereProjContOfIntegrable_eq_sphereProjLp d n
    (ContinuousMap.toLp 2 (sphereMeasure d) ℝ f)
  rw [← h1]
  congr 1
  ext x
  rw [sphereProjCont_apply, sphereProjContOfIntegrable_apply, sphereProjFun_apply,
    sphereProjFun_apply]
  refine integral_congr_ae ?_
  filter_upwards [f.coeFn_toAEEqFun (sphereMeasure d)] with y hy
  simp [hy]

theorem sphereProjFun_ae_eq_sphereProjLp (d n : ℕ) (f : Lp ℝ 2 (sphereMeasure d)) :
    ((sphereProjLp d n f : Lp ℝ 2 (sphereMeasure d)) : Sphere d → ℝ) =ᵐ[sphereMeasure d]
      sphereProjFun d n f := by
  have h := toLp_sphereProjContOfIntegrable_eq_sphereProjLp d n f
  filter_upwards [ContinuousMap.coeFn_toAEEqFun (sphereMeasure d)
    ((sphereProjContOfIntegrable d n
      ((Lp.memLp f).integrable one_le_two) : spherePolySubmodule d n) : C(Sphere d, ℝ))]
    with x hx
  have hx' := congrFun (congrArg (fun g : Lp ℝ 2 (sphereMeasure d) ↦ (g : Sphere d → ℝ)) h.symm) x
  rw [hx']
  simpa using hx

theorem norm_sq_eq_norm_sub_sphereProjLp_sq_add (d n : ℕ) (f : Lp ℝ 2 (sphereMeasure d)) :
    ‖f‖ ^ 2 = ‖f - sphereProjLp d n f‖ ^ 2 + ‖sphereProjLp d n f‖ ^ 2 :=
  MvPolynomial.norm_sq_eq_norm_sub_spherePolyProj_sq_add n f

theorem sphereProjLp_idem (d n : ℕ) (f : Lp ℝ 2 (sphereMeasure d)) :
    sphereProjLp d n (sphereProjLp d n f) = sphereProjLp d n f :=
  MvPolynomial.spherePolyProj_idem n f

theorem sphereProjLp_eq_self_of_mem {d n : ℕ} {p : C(Sphere d, ℝ)}
    (hp : p ∈ spherePolySubmodule d n) :
    sphereProjLp d n (ContinuousMap.toLp 2 (sphereMeasure d) ℝ p) =
      ContinuousMap.toLp 2 (sphereMeasure d) ℝ p := by
  rw [← toLp_sphereProjCont_eq_sphereProjLp, sphereProjCont_of_mem hp]

end Papers.arxiv_2101_03658
