module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Kassen, Aaron Barrett, Varun
   Shankar, Aaron L. Fogelson, "Immersed boundary simulations of cell-cell interactions in whole
   blood", arXiv:2108.09396, https://arxiv.org/abs/2108.09396, DOI:
   https://doi.org/10.1016/j.jcp.2022.111499. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
public import PaperLib.NumericalAnalysis.Approximation.Kernel
public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.SaddleSystem
public import Papers.arxiv_2108_09396.SurfaceRBF

/-!
# Spherical-Harmonic RBF Surface Reconstruction and Operators (`arXiv:2108.09396`)

Formalization under standard Lean axioms of the ambient polynomial unisolvency obstruction on `S²`,
the `(m + 1) ^ 2`-dimensional space `sphericalHarmonicsUpTo m` (`36` for degree-`5` RBCs and `1`
for degree-`0` platelets), strict conditional positive definiteness of signed polyharmonic splines
on `S²`, non-vacuous spherical harmonic unisolvency on `S²` for every `m`, invertibility of the
spherical RBF saddle-point system, exact nodal interpolation and spherical harmonic reproduction,
and discrete surface operator matrices (`rbf-interpolation.tex`). Source discrepancies: None.
-/

public section

open Function Matrix MeasureTheory Metric TauCeti.Probability
open scoped InnerProductSpace Matrix MvPolynomial

namespace Papers.arxiv_2108_09396

local notation "S²" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-! ### 1. Ambient Polynomial Obstruction on $S^2$ -/

/-- No node family on `S²` is unisolvent for `RadialBasis.euclideanPolySubspace 3 deg` when
`2 ≤ deg`, since `‖z‖² - 1` is nonzero on `ℝ³` yet vanishes identically on `S²`. -/
theorem not_isPolyUnisolventOn_sphere {deg : ℕ} (hdeg : 2 ≤ deg) {ι : Type*}
    {x : ι → EuclideanSpace ℝ (Fin 3)} (hsph : ∀ i, x i ∈ S²) :
    ¬ RadialBasis.IsPolyUnisolventOn 3 deg x := by
  intro huni
  let W2 := RadialBasis.euclideanPolySubspace 3 2
  let p : EuclideanSpace ℝ (Fin 3) → ℝ := RadialBasis.euclideanMonomial 3 ![2, 0, 0] +
    RadialBasis.euclideanMonomial 3 ![0, 2, 0] + RadialBasis.euclideanMonomial 3 ![0, 0, 2] -
    fun _ ↦ 1
  have hp_mem : p ∈ RadialBasis.euclideanPolySubspace 3 deg :=
    RadialBasis.monotone_euclideanPolySubspace 3 hdeg <| W2.sub_mem
      (W2.add_mem (W2.add_mem (RadialBasis.euclideanMonomial_mem_euclideanPolySubspace (by decide))
        (RadialBasis.euclideanMonomial_mem_euclideanPolySubspace (by decide)))
        (RadialBasis.euclideanMonomial_mem_euclideanPolySubspace (by decide)))
      (RadialBasis.const_mem_euclideanPolySubspace 3 2 1)
  have hp_val (z : EuclideanSpace ℝ (Fin 3)) : p z = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 - 1 := by
    change RadialBasis.euclideanMonomial 3 ![2, 0, 0] z +
      RadialBasis.euclideanMonomial 3 ![0, 2, 0] z +
      RadialBasis.euclideanMonomial 3 ![0, 0, 2] z - 1 = _
    simp [RadialBasis.euclideanMonomial_def, Fin.prod_univ_three]
  have hp_van (i : ι) : p (x i) = 0 := by
    have hx := hsph i; rw [Metric.mem_sphere, dist_zero_right] at hx
    have hnorm := congrArg (· ^ 2) hx
    rw [one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hnorm
    simp only [Real.norm_eq_abs, sq_abs] at hnorm; rw [hp_val]; linarith
  have hp0 := congrFun (huni p hp_mem hp_van) 0; rw [hp_val] at hp0; simp at hp0

/-! ### 2. Spherical Harmonic Subspace `sphericalHarmonicsUpTo m` of Dimension `(m + 1) ^ 2` -/

/-- Sum of spherical harmonic band dimensions `∑ k ∈ range (m + 1), (2 * k + 1) = (m + 1) ^ 2`. -/
theorem sum_sphericalHarmonicDim (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), (2 * k + 1) = (m + 1) ^ 2 := by
  induction m with | zero => simp | succ m ih => rw [Finset.sum_range_succ, ih]; ring

/-- Subspace of real-valued functions on $S^2$ spanned by spherical harmonics of degree `≤ m`. -/
noncomputable def sphericalHarmonicsUpTo (m : ℕ) : Submodule ℝ (S² → ℝ) :=
  (⨆ k ≤ m, MvPolynomial.sphericalHarmonicSubmodule (Fin 3) k).map (ContinuousMap.coeFnLinearMap ℝ)
/-- Definitional formula for `sphericalHarmonicsUpTo`. -/
theorem sphericalHarmonicsUpTo_def (m : ℕ) : sphericalHarmonicsUpTo m =
    (⨆ k ≤ m, MvPolynomial.sphericalHarmonicSubmodule (Fin 3) k).map
      (ContinuousMap.coeFnLinearMap ℝ) := by rfl
@[simp, grind =]
theorem mem_sphericalHarmonicsUpTo_iff {m : ℕ} {f : S² → ℝ} : f ∈ sphericalHarmonicsUpTo m ↔
    ∃ g ∈ ⨆ k ≤ m, MvPolynomial.sphericalHarmonicSubmodule (Fin 3) k, (g : S² → ℝ) = f := by
  rw [sphericalHarmonicsUpTo_def, Submodule.mem_map]; rfl

private theorem finrank_harmonicSubmodule_fin3 (k : ℕ) :
    Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin 3) ℝ k) = 2 * k + 1 := by
  have hmult (j : ℕ) : Nat.multichoose 3 j = (j + 2) * (j + 1) / 2 := by
    rw [Nat.multichoose_eq, show 3 + j - 1 = j + 2 by omega, Nat.choose_symm_add]
    simpa [Nat.add_comm] using show (j + 2).choose 2 = (j + 2) * (j + 1) / 2 by
      rw [Nat.choose_two_right]; simp
  rcases k with _ | _ | e
  · rw [MvPolynomial.finrank_harmonicSubmodule_of_le_one (by omega), Fintype.card_fin, hmult 0]
  · rw [MvPolynomial.finrank_harmonicSubmodule_of_le_one (by omega), Fintype.card_fin, hmult 1]
  · rw [MvPolynomial.finrank_harmonicSubmodule_add_two, Fintype.card_fin, hmult (e + 2), hmult e]
    have heven : 2 ∣ (e + 2) * (e + 1) := by
      rcases Nat.even_or_odd e with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · exact ⟨(q + 1) * (2 * q + 1), by ring⟩
      · exact ⟨(2 * q + 3) * (q + 1), by ring⟩
    have : (e + 2 + 2) * (e + 2 + 1) = (e + 2) * (e + 1) + 2 * (2 * (e + 2) + 1) := by ring
    omega

private lemma biSup_le_succ {α : Type*} [CompleteLattice α] (f : ℕ → α) (m : ℕ) :
    (⨆ k ≤ m + 1, f k) = (⨆ k ≤ m, f k) ⊔ f (m + 1) := by
  refine le_antisymm (iSup₂_le fun k hk ↦ ?_) (sup_le
    (iSup₂_le fun k hk ↦ le_iSup₂_of_le k (Nat.le_succ_of_le hk) le_rfl)
    (le_iSup₂_of_le (m + 1) le_rfl le_rfl))
  rcases Nat.of_le_succ hk with hle | rfl
  · exact le_sup_of_le_left (le_iSup₂_of_le k hle le_rfl)
  · exact le_sup_right

private lemma finiteDimensional_biSup_sphericalHarmonicLp (m : ℕ) :
    FiniteDimensional ℝ ↥(⨆ k ≤ m, MvPolynomial.sphericalHarmonicLpSubmodule (Fin 3) k) := by
  induction m with
  | zero => rw [show (⨆ k ≤ 0, MvPolynomial.sphericalHarmonicLpSubmodule (Fin 3) k) =
      MvPolynomial.sphericalHarmonicLpSubmodule (Fin 3) 0 by simp]; infer_instance
  | succ m _ => rw [biSup_le_succ]; exact Submodule.finiteDimensional_sup _ _

private lemma finrank_biSup_sphericalHarmonicLp (m : ℕ) : Module.finrank ℝ
    ↥(⨆ k ≤ m, MvPolynomial.sphericalHarmonicLpSubmodule (Fin 3) k) = (m + 1) ^ 2 := by
  induction m with
  | zero => rw [show (⨆ k ≤ 0, MvPolynomial.sphericalHarmonicLpSubmodule (Fin 3) k) =
      MvPolynomial.sphericalHarmonicLpSubmodule (Fin 3) 0 by simp,
      MvPolynomial.finrank_sphericalHarmonicLpSubmodule, finrank_harmonicSubmodule_fin3]; norm_num
  | succ m ih =>
    have := finiteDimensional_biSup_sphericalHarmonicLp m; rw [biSup_le_succ]
    have horth := MvPolynomial.orthogonalFamily_sphericalHarmonicLpSubmodule (σ := Fin 3)
    have hle : (⨆ k ≤ m, MvPolynomial.sphericalHarmonicLpSubmodule (Fin 3) k) ≤
        (MvPolynomial.sphericalHarmonicLpSubmodule (Fin 3) (m + 1))ᗮ :=
      iSup₂_le fun k (hk : k ≤ m) y hy ↦ (Submodule.mem_orthogonal _ y).mpr fun z hz ↦
        horth (by omega) ⟨z, hz⟩ ⟨y, hy⟩
    have hinf : (⨆ k ≤ m, MvPolynomial.sphericalHarmonicLpSubmodule (Fin 3) k) ⊓
        MvPolynomial.sphericalHarmonicLpSubmodule (Fin 3) (m + 1) = ⊥ := by
      refine (Submodule.eq_bot_iff _).mpr fun x ⟨hxL, hxR⟩ ↦ ?_
      have hself : ⟪x, x⟫_ℝ = 0 := (Submodule.mem_orthogonal _ x).mp (hle hxL) x hxR
      exact inner_self_eq_zero.mp hself
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq
      (⨆ k ≤ m, MvPolynomial.sphericalHarmonicLpSubmodule (Fin 3) k)
      (MvPolynomial.sphericalHarmonicLpSubmodule (Fin 3) (m + 1))
    rw [hinf, finrank_bot, add_zero, ih, MvPolynomial.finrank_sphericalHarmonicLpSubmodule,
      finrank_harmonicSubmodule_fin3] at hsum; rw [hsum]; ring

private noncomputable def sphericalHarmonicsUpToEquivLp (m : ℕ) : sphericalHarmonicsUpTo m ≃ₗ[ℝ]
    ↥(⨆ k ≤ m, MvPolynomial.sphericalHarmonicLpSubmodule (Fin 3) k) := by
  let L := (ContinuousMap.toLp (E := ℝ) 2
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) ℝ).toLinearMap
  have hinj_lp : Function.Injective L := ContinuousMap.toLp_injective (p := 2) (E := ℝ) (𝕜 := ℝ) _
  have hinj_coe : Function.Injective (ContinuousMap.coeFnLinearMap ℝ (α := S²) (M := ℝ)) :=
    DFunLike.coe_injective
  have hmap : (⨆ k ≤ m, MvPolynomial.sphericalHarmonicSubmodule (Fin 3) k).map L =
      ⨆ k ≤ m, MvPolynomial.sphericalHarmonicLpSubmodule (Fin 3) k := by
    rw [Submodule.map_iSup]; refine iSup_congr fun k ↦ ?_; rw [Submodule.map_iSup]
    exact iSup_congr fun _ ↦ (MvPolynomial.sphericalHarmonicLpSubmodule_def (Fin 3) k).symm
  exact (LinearEquiv.ofEq _ _ (sphericalHarmonicsUpTo_def m)).trans <|
    (Submodule.equivMapOfInjective _ hinj_coe _).symm.trans <|
      (Submodule.equivMapOfInjective _ hinj_lp _).trans (LinearEquiv.ofEq _ _ hmap)

/-- `sphericalHarmonicsUpTo m` is finite-dimensional over `ℝ`. -/
scoped instance instFiniteDimensionalSphericalHarmonicsUpTo (m : ℕ) :
    FiniteDimensional ℝ (sphericalHarmonicsUpTo m) :=
  have := finiteDimensional_biSup_sphericalHarmonicLp m
  Module.Finite.equiv (sphericalHarmonicsUpToEquivLp m).symm
/-- **Dimension of spherical harmonics up to degree `m` on $S^2$**: `(m + 1) ^ 2`. -/
theorem finrank_sphericalHarmonicsUpTo (m : ℕ) :
    Module.finrank ℝ (sphericalHarmonicsUpTo m) = (m + 1) ^ 2 :=
  (sphericalHarmonicsUpToEquivLp m).finrank_eq.trans (finrank_biSup_sphericalHarmonicLp m)

/-- Fifth-order spherical harmonics used for RBC reconstruction span a `36`-dimensional space. -/
theorem finrank_sphericalHarmonicsUpTo_five : Module.finrank ℝ (sphericalHarmonicsUpTo 5) = 36 := by
  rw [finrank_sphericalHarmonicsUpTo]; norm_num

/-- Zeroth-order (constant) spherical harmonics for platelet reconstruction have dimension `1`. -/
theorem finrank_sphericalHarmonicsUpTo_zero : Module.finrank ℝ (sphericalHarmonicsUpTo 0) = 1 := by
  rw [finrank_sphericalHarmonicsUpTo]; norm_num

/-! ### 3. Strict Conditional Positive Definiteness on $S^2$ -/

private lemma restrict_euclideanPoly_mem_sphericalHarmonicsUpTo {m : ℕ}
    {P : EuclideanSpace ℝ (Fin 3) → ℝ} (hP : P ∈ RadialBasis.euclideanPolySubspace 3 m) :
    (fun u : S² ↦ P u.1) ∈ sphericalHarmonicsUpTo m := by
  rw [RadialBasis.euclideanPolySubspace_def] at hP
  induction hP using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨α, rfl⟩ := hf
    let q : MvPolynomial (Fin 3) ℝ := MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α.1) 1
    have hdeg : q.totalDegree ≤ m := by
      rw [MvPolynomial.totalDegree_monomial _ one_ne_zero, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      exact α.2
    refine mem_sphericalHarmonicsUpTo_iff.mpr ⟨MvPolynomial.sphereEval q,
      MvPolynomial.sphereEval_mem_biSup_sphericalHarmonicSubmodule (σ := Fin 3) hdeg, ?_⟩
    ext u; change MvPolynomial.sphereEval q u = RadialBasis.euclideanMonomial 3 α.1 u.1
    rw [MvPolynomial.sphereEval_apply, RadialBasis.euclideanMonomial_def]; dsimp only [q]
    rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]; rfl
  | zero => exact (sphericalHarmonicsUpTo m).zero_mem
  | add _ _ _ _ hf hg => exact (sphericalHarmonicsUpTo m).add_mem hf hg
  | smul c _ _ hf => exact (sphericalHarmonicsUpTo m).smul_mem c hf

/-- **Strict conditional positive definiteness of signed polyharmonic splines on $S^2$** with
respect to `sphericalHarmonicsUpTo m` for `0 < ℓ` and `ℓ / 2 ≤ m`. -/
theorem isStrictlyCPD_sphere_signedPolyharmonicKernel {ℓ m : ℕ} (hℓ : 0 < ℓ) (hm : ℓ / 2 ≤ m) :
    Matrix.IsStrictlyCPD (sphericalHarmonicsUpTo m)
      (fun u v : S² ↦ RadialBasis.signedPolyharmonicKernel ℓ u.1 v.1) := by
  rw [Matrix.isStrictlyCPD_iff]
  have hcpd := Matrix.isStrictlyCPD_iff.mp
    (RadialBasis.isStrictlyCPD_signedPolyharmonicKernel (d := 3) hℓ hm)
  exact ⟨fun u v ↦ RadialBasis.signedPolyharmonicKernel_symm ℓ u.1 v.1,
    fun N x hx c hc hann ↦ hcpd.2 N (fun j ↦ (x j).1) (Subtype.val_injective.comp hx) c hc
      fun P hP ↦ hann (fun u ↦ P u.1) (restrict_euclideanPoly_mem_sphericalHarmonicsUpTo hP)⟩

/-- The red-blood-cell polyharmonic spline spherical kernel `φ(‖u - v‖) = ‖u - v‖⁷` on $S^2$. -/
noncomputable def rbcSphereKernel (u v : S²) : ℝ := ‖u.1 - v.1‖ ^ 7
/-- Definitional formula for `rbcSphereKernel`. -/
theorem rbcSphereKernel_def : rbcSphereKernel = fun u v : S² ↦ ‖u.1 - v.1‖ ^ 7 := by rfl
@[simp, grind =]
theorem rbcSphereKernel_apply (u v : S²) : rbcSphereKernel u v = ‖u.1 - v.1‖ ^ 7 := by rfl

/-- `rbcSphereKernel` coincides with `signedPolyharmonicKernel 7` restricted to $S^2$. -/
theorem rbcSphereKernel_eq_signedPolyharmonicKernel (u v : S²) :
    rbcSphereKernel u v = RadialBasis.signedPolyharmonicKernel 7 u.1 v.1 := by
  rw [rbcSphereKernel_apply, RadialBasis.signedPolyharmonicKernel_def,
    RadialBasis.polyharmonicKernel_def, RadialBasis.polyharmonicProfile_of_odd (by decide)]
  norm_num

/-- **Strict conditional positive definiteness of the RBC kernel `r^7` on $S^2$** (`7 / 2 ≤ 5`). -/
theorem isStrictlyCPD_rbcSphereKernel :
    Matrix.IsStrictlyCPD (sphericalHarmonicsUpTo 5) rbcSphereKernel := by
  rw [show rbcSphereKernel = fun u v ↦ RadialBasis.signedPolyharmonicKernel 7 u.1 v.1 from by
    ext u v; exact rbcSphereKernel_eq_signedPolyharmonicKernel u v]
  exact isStrictlyCPD_sphere_signedPolyharmonicKernel (by decide) (by decide)

/-- **Strict conditional positive definiteness of `-‖u - v‖` on $S^2$** (`1 / 2 ≤ 0`). -/
theorem isStrictlyCPD_neg_chordal_constants :
    Matrix.IsStrictlyCPD (sphericalHarmonicsUpTo 0) (fun u v : S² ↦ -‖u.1 - v.1‖) := by
  have hfun : (fun u v : S² ↦ -‖u.1 - v.1‖) =
      fun u v ↦ RadialBasis.signedPolyharmonicKernel 1 u.1 v.1 := by
    ext u v; rw [RadialBasis.signedPolyharmonicKernel_def, RadialBasis.polyharmonicKernel_def,
      RadialBasis.polyharmonicProfile_of_odd odd_one]; norm_num
  rw [hfun]; exact isStrictlyCPD_sphere_signedPolyharmonicKernel zero_lt_one le_rfl

/-! ### 4. Spherical Harmonic Unisolvency and Non-Vacuity on $S^2$ -/

/-- A node family `x : ι → S²` is unisolvent for `sphericalHarmonicsUpTo m` if the only function
in `sphericalHarmonicsUpTo m` vanishing at every node `x k` is `0`. -/
def IsSphericalHarmonicUnisolvent (m : ℕ) {ι : Type*} (x : ι → S²) : Prop :=
  ∀ p ∈ sphericalHarmonicsUpTo m, (∀ k, p (x k) = 0) → p = 0
/-- Definitional formula for `IsSphericalHarmonicUnisolvent`. -/
theorem isSphericalHarmonicUnisolvent_def (m : ℕ) {ι : Type*} (x : ι → S²) :
    IsSphericalHarmonicUnisolvent m x ↔
      ∀ p ∈ sphericalHarmonicsUpTo m, (∀ k, p (x k) = 0) → p = 0 := by rfl
@[simp, grind =]
theorem isSphericalHarmonicUnisolvent_iff {m : ℕ} {ι : Type*} {x : ι → S²} :
    IsSphericalHarmonicUnisolvent m x ↔
      ∀ p ∈ sphericalHarmonicsUpTo m, (∀ k, p (x k) = 0) → p = 0 := by rfl

private lemma exists_finset_finrank_inf_ker_eval {Ω : Type*}
    (W : Submodule ℝ (Ω → ℝ)) [FiniteDimensional ℝ W] :
    ∀ n ≤ Module.finrank ℝ W, ∃ s : Finset Ω, s.card = n ∧
      Module.finrank ℝ ↥(W ⊓ ⨅ y ∈ s, LinearMap.ker (LinearMap.proj y : (Ω → ℝ) →ₗ[ℝ] ℝ)) =
        Module.finrank ℝ W - n := by
  classical
  intro n hn; induction n with
  | zero =>
    refine ⟨∅, by simp, ?_⟩; rw [show (⨅ y ∈ (∅ : Finset Ω),
      LinearMap.ker (LinearMap.proj y : (Ω → ℝ) →ₗ[ℝ] ℝ)) = ⊤ by simp, inf_top_eq, Nat.sub_zero]
  | succ n ih =>
    obtain ⟨s, hcard, hdim⟩ := ih (Nat.le_of_succ_le hn)
    set K : Submodule ℝ (Ω → ℝ) := W ⊓ ⨅ y ∈ s, LinearMap.ker (LinearMap.proj y : (Ω → ℝ) →ₗ[ℝ] ℝ)
    have : FiniteDimensional ℝ K := Submodule.finiteDimensional_inf_left W _
    obtain ⟨⟨p, hpK⟩, hp_ne⟩ :=
      (Module.finrank_pos_iff_exists_ne_zero (R := ℝ)).mp (by omega : 0 < Module.finrank ℝ K)
    obtain ⟨y, hy⟩ : ∃ y : Ω, p y ≠ 0 := Function.ne_iff.mp (Subtype.coe_ne_coe.mpr hp_ne)
    have hy_not : y ∉ s := fun hys ↦
      hy ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hpK.2 y) hys)
    refine ⟨insert y s, (Finset.card_insert_of_notMem hy_not).trans (congrArg (· + 1) hcard), ?_⟩
    let φ : K →ₗ[ℝ] ℝ := (LinearMap.proj y : (Ω → ℝ) →ₗ[ℝ] ℝ).domRestrict K
    have hφ_surj : Function.Surjective φ := fun r ↦ ⟨(r / p y) • ⟨p, hpK⟩, div_mul_cancel₀ r hy⟩
    have hrange : Module.finrank ℝ (LinearMap.range φ) = 1 := by
      rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Module.finrank_self]
    have hker_eq : Module.finrank ℝ (LinearMap.ker φ) =
        Module.finrank ℝ ↥(K ⊓ LinearMap.ker (LinearMap.proj y : (Ω → ℝ) →ₗ[ℝ] ℝ)) :=
      LinearEquiv.finrank_eq
        { toFun := fun v ↦ ⟨v.1.1, v.1.2, v.2⟩, invFun := fun w ↦ ⟨⟨w.1, w.2.1⟩, w.2.2⟩,
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    have hrn := LinearMap.finrank_range_add_finrank_ker φ; rw [hrange, hker_eq] at hrn
    have hins : (W ⊓ ⨅ z ∈ insert y s, LinearMap.ker (LinearMap.proj z : (Ω → ℝ) →ₗ[ℝ] ℝ)) =
        K ⊓ LinearMap.ker (LinearMap.proj y : (Ω → ℝ) →ₗ[ℝ] ℝ) := by
      rw [Finset.iInf_insert, inf_left_comm, inf_comm (LinearMap.ker _), inf_assoc]
    rw [hins]; omega

/-- **Non-vacuity of spherical harmonic unisolvency on $S^2$**: for every degree `m : ℕ`, there
exist `(m + 1) ^ 2` pairwise distinct points on `S²` unisolvent for `sphericalHarmonicsUpTo m`. -/
theorem exists_isSphericalHarmonicUnisolvent_sphere (m : ℕ) :
    ∃ x : Fin ((m + 1) ^ 2) → S², Function.Injective x ∧ IsSphericalHarmonicUnisolvent m x := by
  classical
  have hdim_W := finrank_sphericalHarmonicsUpTo m
  obtain ⟨s, hcard, hfin0⟩ := exists_finset_finrank_inf_ker_eval (sphericalHarmonicsUpTo m)
    ((m + 1) ^ 2) (le_of_eq hdim_W.symm)
  rw [hdim_W, Nat.sub_self] at hfin0
  have : FiniteDimensional ℝ ↥(sphericalHarmonicsUpTo m ⊓
      ⨅ y ∈ s, LinearMap.ker (LinearMap.proj y : (S² → ℝ) →ₗ[ℝ] ℝ)) :=
    Submodule.finiteDimensional_inf_left _ _
  have hbot := Submodule.finrank_eq_zero.mp hfin0
  let e : s ≃ Fin ((m + 1) ^ 2) := s.equivFinOfCardEq hcard
  refine ⟨fun k ↦ (e.symm k).1, fun j k hjk ↦ e.symm.injective (Subtype.ext hjk), ?_⟩
  rw [isSphericalHarmonicUnisolvent_iff]; intro p hp hvan
  have hmem : p ∈ sphericalHarmonicsUpTo m ⊓
      ⨅ y ∈ s, LinearMap.ker (LinearMap.proj y : (S² → ℝ) →ₗ[ℝ] ℝ) :=
    ⟨hp, (Submodule.mem_iInf _).mpr fun y ↦ (Submodule.mem_iInf _).mpr fun hy ↦ by
      simpa [LinearMap.mem_ker] using hvan (e ⟨y, hy⟩)⟩
  rwa [hbot, Submodule.mem_bot] at hmem

/-! ### 5. Spherical RBF Saddle System, Interpolant, and Discrete Linear Surface Operators -/

section SaddleAndOperators
variable {m : ℕ} {ι κ ν : Type*}

/-- Spherical harmonic basis evaluation matrix `P_{k, i} = b_i(x_k)`. -/
noncomputable def sphericalPolyEvalMatrix (b : Module.Basis κ ℝ (sphericalHarmonicsUpTo m))
    (x : ι → S²) : Matrix ι κ ℝ := Matrix.of fun k i ↦ (b i).1 (x k)
/-- Definitional formula for `sphericalPolyEvalMatrix`. -/
theorem sphericalPolyEvalMatrix_def (b : Module.Basis κ ℝ (sphericalHarmonicsUpTo m))
    (x : ι → S²) : sphericalPolyEvalMatrix b x = Matrix.of fun k i ↦ (b i).1 (x k) := by rfl
@[simp, grind =]
theorem sphericalPolyEvalMatrix_apply (b : Module.Basis κ ℝ (sphericalHarmonicsUpTo m))
    (x : ι → S²) (k : ι) (i : κ) : sphericalPolyEvalMatrix b x k i = (b i).1 (x k) := by rfl

private lemma basis_eval_sum [Fintype κ] (b : Module.Basis κ ℝ (sphericalHarmonicsUpTo m))
    {p : S² → ℝ} (hp : p ∈ sphericalHarmonicsUpTo m) (u : S²) :
    p u = ∑ i, (b i).1 u * b.repr ⟨p, hp⟩ i := by
  have h1 := congrFun (congrArg Subtype.val (b.sum_repr ⟨p, hp⟩).symm) u
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at h1; rw [h1]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- **Full-column-rank characterization of spherical harmonic unisolvency**. -/
theorem isSphericalHarmonicUnisolvent_iff_mulVec_injective [Fintype κ]
    (b : Module.Basis κ ℝ (sphericalHarmonicsUpTo m)) (x : ι → S²) :
    IsSphericalHarmonicUnisolvent m x ↔
      Function.Injective (sphericalPolyEvalMatrix b x).mulVec := by
  rw [isSphericalHarmonicUnisolvent_iff, ← Matrix.coe_mulVecLin, ← LinearMap.ker_eq_bot,
    Submodule.eq_bot_iff]
  constructor
  · intro huni d hd; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hd
    let q : sphericalHarmonicsUpTo m := b.equivFun.symm d
    have hqd : b.repr q = Finsupp.equivFunOnFinite.symm d := by
      ext i; exact congrFun (b.equivFun.apply_symm_apply d) i
    have hvan (k : ι) : q.1 (x k) = 0 := by
      have hqval : q.1 (x k) = ∑ i, (b i).1 (x k) * d i := by
        rw [basis_eval_sum b q.2 (x k), hqd]; rfl
      simpa [Matrix.mulVec, dotProduct, sphericalPolyEvalMatrix_apply, ← hqval] using congrFun hd k
    have hq0 : q = 0 := Submodule.coe_eq_zero.mp (huni q.1 q.2 hvan)
    exact (b.equivFun.apply_symm_apply d).symm.trans ((congrArg b.equivFun hq0).trans (map_zero _))
  · intro hinj p hp hvan
    have hd : Matrix.mulVecLin (sphericalPolyEvalMatrix b x) (b.repr ⟨p, hp⟩) = 0 := by
      ext k; simp [Matrix.mulVec, dotProduct, sphericalPolyEvalMatrix_apply,
        ← basis_eval_sum b hp (x k), hvan k]
    have hrepr := (b.sum_repr ⟨p, hp⟩).symm
    rw [hinj _ hd] at hrepr; simpa using congrArg Subtype.val hrepr

/-- Symmetric block saddle-point matrix `[[Φ, P], [Pᵀ, 0]]` on $S^2$. -/
noncomputable def sphericalRBFSaddleMatrix (Φ : S² → S² → ℝ)
    (b : Module.Basis κ ℝ (sphericalHarmonicsUpTo m)) (x : ι → S²) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  Matrix.fromBlocks (Matrix.of fun k j ↦ Φ (x k) (x j)) (sphericalPolyEvalMatrix b x)
    (sphericalPolyEvalMatrix b x)ᵀ 0
/-- Definitional formula for `sphericalRBFSaddleMatrix`. -/
theorem sphericalRBFSaddleMatrix_def (Φ : S² → S² → ℝ)
    (b : Module.Basis κ ℝ (sphericalHarmonicsUpTo m)) (x : ι → S²) :
    sphericalRBFSaddleMatrix Φ b x = Matrix.fromBlocks (Matrix.of fun k j ↦ Φ (x k) (x j))
      (sphericalPolyEvalMatrix b x) (sphericalPolyEvalMatrix b x)ᵀ 0 := by rfl
@[simp, grind =]
theorem sphericalRBFSaddleMatrix_apply (Φ : S² → S² → ℝ)
    (b : Module.Basis κ ℝ (sphericalHarmonicsUpTo m)) (x : ι → S²) (r s : ι ⊕ κ) :
    sphericalRBFSaddleMatrix Φ b x r s = Matrix.fromBlocks (Matrix.of fun k j ↦ Φ (x k) (x j))
      (sphericalPolyEvalMatrix b x) (sphericalPolyEvalMatrix b x)ᵀ 0 r s := by rfl

/-- Symmetry of `sphericalRBFSaddleMatrix` for every symmetric spherical kernel `Φ`. -/
theorem isSymm_sphericalRBFSaddleMatrix {Φ : S² → S² → ℝ} (hΦ : ∀ u v, Φ u v = Φ v u)
    (b : Module.Basis κ ℝ (sphericalHarmonicsUpTo m)) (x : ι → S²) :
    (sphericalRBFSaddleMatrix Φ b x).IsSymm := by
  rw [sphericalRBFSaddleMatrix_def]
  refine Matrix.IsSymm.fromBlocks ?_ rfl Matrix.isSymm_zero; ext k j; exact hΦ (x j) (x k)

private lemma mulVec_sphericalRBFSaddleMatrix_eq [Fintype ι] [Fintype κ] (Φ : S² → S² → ℝ)
    (b : Module.Basis κ ℝ (sphericalHarmonicsUpTo m)) (x : ι → S²) (v : ι ⊕ κ → ℝ) :
    sphericalRBFSaddleMatrix Φ b x *ᵥ v = Sum.elim
      (fun k ↦ ∑ j, Φ (x k) (x j) * v (Sum.inl j) + ∑ i, (b i).1 (x k) * v (Sum.inr i))
      (fun i ↦ ∑ j, (b i).1 (x j) * v (Sum.inl j)) := by
  rw [sphericalRBFSaddleMatrix_def, show v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) from by
    ext r; cases r <;> rfl, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero]
  ext r; cases r <;> simp [Matrix.mulVec, dotProduct, sphericalPolyEvalMatrix_apply]

section InvertibleSaddle
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private lemma isUnit_sphericalRBFSaddleMatrix_of_cpd_or_neg {Φ : S² → S² → ℝ}
    (hcpd : Matrix.IsStrictlyCPD (sphericalHarmonicsUpTo m) Φ ∨
      Matrix.IsStrictlyCPD (sphericalHarmonicsUpTo m) (fun u v ↦ -Φ u v))
    (b : Module.Basis κ ℝ (sphericalHarmonicsUpTo m)) {x : ι → S²} (hx : Function.Injective x) :
    IsUnit (sphericalRBFSaddleMatrix Φ b x) ↔ IsSphericalHarmonicUnisolvent m x := by
  rw [← Matrix.mulVec_injective_iff_isUnit, isSphericalHarmonicUnisolvent_iff_mulVec_injective b x,
    ← Matrix.coe_mulVecLin, ← Matrix.coe_mulVecLin, ← LinearMap.ker_eq_bot,
    ← LinearMap.ker_eq_bot, Submodule.eq_bot_iff, Submodule.eq_bot_iff]
  constructor
  · intro hker d hd; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hd
    refine congrArg (· ∘ Sum.inr) (hker (Sum.elim 0 d) ?_)
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, mulVec_sphericalRBFSaddleMatrix_eq]
    ext r; cases r with
    | inl k => simpa [Matrix.mulVec, dotProduct, sphericalPolyEvalMatrix_apply] using congrFun hd k
    | inr _ => simp
  · intro hinj v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, mulVec_sphericalRBFSaddleMatrix_eq] at hv
    let c : ι → ℝ := v ∘ Sum.inl; let d : κ → ℝ := v ∘ Sum.inr
    have hv1 (k : ι) : ∑ j, Φ (x k) (x j) * c j + ∑ i, (b i).1 (x k) * d i = 0 :=
      congrFun hv (Sum.inl k)
    have hv2 (i : κ) : ∑ j, (b i).1 (x j) * c j = 0 := congrFun hv (Sum.inr i)
    have hc : c = 0 := by
      by_contra hc_ne
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hc_ne; have : Nonempty ι := ⟨j₀⟩
      obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := ι))
      let ef : Fin (N + 1) ≃ ι := (hN ▸ Fintype.equivFin ι).symm
      have hann (p : S² → ℝ) (hp : p ∈ sphericalHarmonicsUpTo m) :
          ∑ r, (c ∘ ef) r * p ((x ∘ ef) r) = 0 := by
        dsimp only [Function.comp_apply]; rw [ef.sum_comp (fun j ↦ c j * p (x j))]
        calc ∑ j, c j * p (x j)
            = ∑ j, ∑ i, c j * ((b i).1 (x j) * b.repr ⟨p, hp⟩ i) :=
              Finset.sum_congr rfl fun j _ ↦ by rw [basis_eval_sum b hp (x j), Finset.mul_sum]
          _ = ∑ i, b.repr ⟨p, hp⟩ i * ∑ j, (b i).1 (x j) * c j := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
          _ = 0 := by simp [hv2]
      have hquad0 : ∑ k, ∑ j, c k * c j * Φ (x k) (x j) = 0 := by
        have h0 : ∑ k, c k * (∑ j, Φ (x k) (x j) * c j + ∑ i, (b i).1 (x k) * d i) = 0 := by
          simp [hv1]
        have hexp : ∑ k, c k * (∑ j, Φ (x k) (x j) * c j + ∑ i, (b i).1 (x k) * d i) =
            (∑ k, ∑ j, c k * c j * Φ (x k) (x j)) + ∑ i, d i * ∑ k, (b i).1 (x k) * c k := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]; congr 1
          · exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
          · rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hexp] at h0; simpa [hv2] using h0
      have hcef_ne : c ∘ ef ≠ 0 := fun h0 ↦ hj₀ (by simpa using congrFun h0 (ef.symm j₀))
      have hquad_ef : ∑ r, ∑ s, (c ∘ ef) r * (c ∘ ef) s * Φ ((x ∘ ef) r) ((x ∘ ef) s) = 0 := by
        dsimp only [Function.comp_apply]; rw [Finset.sum_congr rfl fun r _ ↦
          ef.sum_comp (fun j ↦ c (ef r) * c j * Φ (x (ef r)) (x j)),
          ef.sum_comp (fun k ↦ ∑ j, c k * c j * Φ (x k) (x j)), hquad0]
      rcases hcpd with hpos | hneg
      · linarith [(Matrix.isStrictlyCPD_iff.mp hpos).2 N (x ∘ ef) (hx.comp ef.injective)
          (c ∘ ef) hcef_ne hann]
      · have hgt := (Matrix.isStrictlyCPD_iff.mp hneg).2 N (x ∘ ef) (hx.comp ef.injective)
          (c ∘ ef) hcef_ne hann
        simp only [mul_neg, Finset.sum_neg_distrib] at hgt; linarith
    have hd : d = 0 := hinj d <| by
      ext k; have hk := hv1 k; rw [hc] at hk
      simpa [Matrix.mulVec, dotProduct, sphericalPolyEvalMatrix_apply] using hk
    ext r; cases r with | inl k => exact congrFun hc k | inr i => exact congrFun hd i

/-- **Invertibility characterization of `sphericalRBFSaddleMatrix`** for strictly CPD `Φ`. -/
theorem isUnit_sphericalRBFSaddleMatrix_iff {Φ : S² → S² → ℝ}
    (hΦ : Matrix.IsStrictlyCPD (sphericalHarmonicsUpTo m) Φ)
    (b : Module.Basis κ ℝ (sphericalHarmonicsUpTo m)) {x : ι → S²} (hx : Function.Injective x) :
    IsUnit (sphericalRBFSaddleMatrix Φ b x) ↔ IsSphericalHarmonicUnisolvent m x :=
  isUnit_sphericalRBFSaddleMatrix_of_cpd_or_neg (Or.inl hΦ) b hx
/-- Sign-flipped companion of `isUnit_sphericalRBFSaddleMatrix_iff` when `-Φ` is strictly CPD. -/
theorem isUnit_sphericalRBFSaddleMatrix_neg_iff {Φ : S² → S² → ℝ}
    (hΦ : Matrix.IsStrictlyCPD (sphericalHarmonicsUpTo m) (fun u v ↦ -Φ u v))
    (b : Module.Basis κ ℝ (sphericalHarmonicsUpTo m)) {x : ι → S²} (hx : Function.Injective x) :
    IsUnit (sphericalRBFSaddleMatrix Φ b x) ↔ IsSphericalHarmonicUnisolvent m x :=
  isUnit_sphericalRBFSaddleMatrix_of_cpd_or_neg (Or.inr hΦ) b hx

/-- Coefficient vector `(c, d)` solving `sphericalRBFSaddleMatrix Φ b x *ᵥ (c, d) = (ψ ∘ x, 0)`. -/
noncomputable def sphericalRBFCoeffs (Φ : S² → S² → ℝ)
    (b : Module.Basis κ ℝ (sphericalHarmonicsUpTo m)) (x : ι → S²) (ψ : S² → ℝ) : ι ⊕ κ → ℝ :=
  (sphericalRBFSaddleMatrix Φ b x)⁻¹ *ᵥ Sum.elim (fun k ↦ ψ (x k)) 0
/-- Definitional formula for `sphericalRBFCoeffs`. -/
theorem sphericalRBFCoeffs_def (Φ : S² → S² → ℝ) (b : Module.Basis κ ℝ (sphericalHarmonicsUpTo m))
    (x : ι → S²) (ψ : S² → ℝ) : sphericalRBFCoeffs Φ b x ψ =
      (sphericalRBFSaddleMatrix Φ b x)⁻¹ *ᵥ Sum.elim (fun k ↦ ψ (x k)) 0 := by rfl
@[simp, grind =]
theorem sphericalRBFCoeffs_apply (Φ : S² → S² → ℝ) (b : Module.Basis κ ℝ (sphericalHarmonicsUpTo m))
    (x : ι → S²) (ψ : S² → ℝ) (r : ι ⊕ κ) : sphericalRBFCoeffs Φ b x ψ r =
      ((sphericalRBFSaddleMatrix Φ b x)⁻¹ *ᵥ Sum.elim (fun k ↦ ψ (x k)) 0) r := by rfl

/-- Spherical-harmonic RBF interpolant `s(u) = ∑ k, c_k Φ(u, x_k) + ∑ i, d_i b_i(u)` on $S^2$. -/
noncomputable def sphericalRBFInterpolant (Φ : S² → S² → ℝ)
    (b : Module.Basis κ ℝ (sphericalHarmonicsUpTo m)) (x : ι → S²) (ψ : S² → ℝ) (u : S²) : ℝ :=
  (∑ k, sphericalRBFCoeffs Φ b x ψ (Sum.inl k) * Φ u (x k)) +
    ∑ i, sphericalRBFCoeffs Φ b x ψ (Sum.inr i) * (b i).1 u
/-- Definitional formula for `sphericalRBFInterpolant`. -/
theorem sphericalRBFInterpolant_def (Φ : S² → S² → ℝ)
    (b : Module.Basis κ ℝ (sphericalHarmonicsUpTo m)) (x : ι → S²) (ψ : S² → ℝ) :
    sphericalRBFInterpolant Φ b x ψ = fun u ↦
      (∑ k, sphericalRBFCoeffs Φ b x ψ (Sum.inl k) * Φ u (x k)) +
        ∑ i, sphericalRBFCoeffs Φ b x ψ (Sum.inr i) * (b i).1 u := by rfl
@[simp, grind =]
theorem sphericalRBFInterpolant_apply (Φ : S² → S² → ℝ)
    (b : Module.Basis κ ℝ (sphericalHarmonicsUpTo m)) (x : ι → S²) (ψ : S² → ℝ) (u : S²) :
    sphericalRBFInterpolant Φ b x ψ u = (∑ k, sphericalRBFCoeffs Φ b x ψ (Sum.inl k) * Φ u (x k)) +
      ∑ i, sphericalRBFCoeffs Φ b x ψ (Sum.inr i) * (b i).1 u := by rfl

private lemma sphericalRBFSaddleMatrix_mulVec_coeffs {Φ : S² → S² → ℝ}
    {b : Module.Basis κ ℝ (sphericalHarmonicsUpTo m)} {x : ι → S²}
    (hunit : IsUnit (sphericalRBFSaddleMatrix Φ b x)) (ψ : S² → ℝ) :
    sphericalRBFSaddleMatrix Φ b x *ᵥ sphericalRBFCoeffs Φ b x ψ =
      Sum.elim (fun k ↦ ψ (x k)) 0 := by
  rw [sphericalRBFCoeffs_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]

/-- **Exact nodal interpolation**: `sphericalRBFInterpolant Φ b x ψ (x k) = ψ (x k)`. -/
theorem sphericalRBFInterpolant_node {Φ : S² → S² → ℝ}
    {b : Module.Basis κ ℝ (sphericalHarmonicsUpTo m)} {x : ι → S²}
    (hunit : IsUnit (sphericalRBFSaddleMatrix Φ b x)) (ψ : S² → ℝ) (k : ι) :
    sphericalRBFInterpolant Φ b x ψ (x k) = ψ (x k) := by
  have hsys := congrFun (sphericalRBFSaddleMatrix_mulVec_coeffs hunit ψ) (Sum.inl k)
  rw [mulVec_sphericalRBFSaddleMatrix_eq] at hsys; simp only [Sum.elim_inl] at hsys
  rw [sphericalRBFInterpolant_apply, ← hsys]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- **Spherical harmonic moment constraints**: `∑ k, c_k b_i(x_k) = 0` for all `i : κ`. -/
theorem sum_sphericalRBFCoeffs_mul_basis_eq_zero {Φ : S² → S² → ℝ}
    {b : Module.Basis κ ℝ (sphericalHarmonicsUpTo m)} {x : ι → S²}
    (hunit : IsUnit (sphericalRBFSaddleMatrix Φ b x)) (ψ : S² → ℝ) (i : κ) :
    ∑ k, sphericalRBFCoeffs Φ b x ψ (Sum.inl k) * (b i).1 (x k) = 0 := by
  have hsys := congrFun (sphericalRBFSaddleMatrix_mulVec_coeffs hunit ψ) (Sum.inr i)
  rw [mulVec_sphericalRBFSaddleMatrix_eq] at hsys; simp only [Sum.elim_inr, Pi.zero_apply] at hsys
  rw [← hsys]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- **Exact spherical harmonic reproduction**: `sphericalRBFInterpolant Φ b x p u = p u`. -/
theorem sphericalRBFInterpolant_eq_of_mem {Φ : S² → S² → ℝ}
    {b : Module.Basis κ ℝ (sphericalHarmonicsUpTo m)} {x : ι → S²}
    (hunit : IsUnit (sphericalRBFSaddleMatrix Φ b x)) {p : S² → ℝ}
    (hp : p ∈ sphericalHarmonicsUpTo m) (u : S²) :
    sphericalRBFInterpolant Φ b x p u = p u := by
  have hsol : sphericalRBFSaddleMatrix Φ b x *ᵥ Sum.elim (0 : ι → ℝ) (b.repr ⟨p, hp⟩) =
      Sum.elim (fun k ↦ p (x k)) (0 : κ → ℝ) := by
    rw [mulVec_sphericalRBFSaddleMatrix_eq]; ext r; cases r with
    | inl k => simpa using (basis_eval_sum b hp (x k)).symm | inr _ => simp
  have hcoeff : sphericalRBFCoeffs Φ b x p = Sum.elim (0 : ι → ℝ) (b.repr ⟨p, hp⟩) :=
    (Matrix.mulVec_injective_iff_isUnit.mpr hunit) <|
      (sphericalRBFSaddleMatrix_mulVec_coeffs hunit p).trans hsol.symm
  rw [sphericalRBFInterpolant_apply, hcoeff, basis_eval_sum b hp u]
  simp only [Sum.elim_inl, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, Sum.elim_inr]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Discrete linear surface operator matrix `L_{j, k} = ([LΦ  LP] * M⁻¹)_{j, Sum.inl k}`. -/
noncomputable def discreteRBFMatrix (M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) (LΦ : ν → ι → ℝ)
    (LP : ν → κ → ℝ) : Matrix ν ι ℝ :=
  Matrix.of fun j k ↦ ((Matrix.of fun r s ↦ Sum.elim (LΦ r) (LP r) s) * M⁻¹) j (Sum.inl k)
/-- Definitional formula for `discreteRBFMatrix`. -/
theorem discreteRBFMatrix_def (M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) (LΦ : ν → ι → ℝ) (LP : ν → κ → ℝ) :
    discreteRBFMatrix M LΦ LP = Matrix.of fun j k ↦
      ((Matrix.of fun r s ↦ Sum.elim (LΦ r) (LP r) s) * M⁻¹) j (Sum.inl k) := by rfl
@[simp, grind =]
theorem discreteRBFMatrix_apply (M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) (LΦ : ν → ι → ℝ) (LP : ν → κ → ℝ)
    (j : ν) (k : ι) : discreteRBFMatrix M LΦ LP j k =
      ((Matrix.of fun r s ↦ Sum.elim (LΦ r) (LP r) s) * M⁻¹) j (Sum.inl k) := by rfl

/-- **Discrete linear operator identity**: `discreteRBFMatrix M LΦ LP *ᵥ ψ = LΦ *ᵥ c + LP *ᵥ d`. -/
theorem discreteRBFMatrix_mulVec_eq {M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hM : IsUnit M)
    (LΦ : ν → ι → ℝ) (LP : ν → κ → ℝ) {ψ c : ι → ℝ} {d : κ → ℝ}
    (hsol : M *ᵥ Sum.elim c d = Sum.elim ψ 0) :
    discreteRBFMatrix M LΦ LP *ᵥ ψ = Matrix.of LΦ *ᵥ c + Matrix.of LP *ᵥ d := by
  let Laug : Matrix ν (ι ⊕ κ) ℝ := Matrix.of fun r s ↦ Sum.elim (LΦ r) (LP r) s
  have hcd : Sum.elim c d = M⁻¹ *ᵥ Sum.elim ψ 0 := by
    have hmul := congrArg (M⁻¹ *ᵥ ·) hsol
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hM),
      Matrix.one_mulVec] at hmul
  have hRHS : Matrix.of LΦ *ᵥ c + Matrix.of LP *ᵥ d = Laug *ᵥ Sum.elim c d := by
    ext j; simp [Laug, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hLHS : discreteRBFMatrix M LΦ LP *ᵥ ψ = (Laug * M⁻¹) *ᵥ Sum.elim ψ 0 := by
    ext j; simp [Laug, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, discreteRBFMatrix_apply]
  rw [hLHS, hRHS, hcd, Matrix.mulVec_mulVec]

/-- **Action of a linear surface operator on `sphericalRBFInterpolant`**. -/
theorem discreteRBFMatrix_mulVec_interpolant {Φ : S² → S² → ℝ}
    {b : Module.Basis κ ℝ (sphericalHarmonicsUpTo m)} {x : ι → S²}
    (hunit : IsUnit (sphericalRBFSaddleMatrix Φ b x)) (L : (S² → ℝ) →ₗ[ℝ] (ν → ℝ)) (ψ : S² → ℝ) :
    discreteRBFMatrix (sphericalRBFSaddleMatrix Φ b x)
        (fun j k ↦ L (fun u ↦ Φ u (x k)) j) (fun j i ↦ L (b i).1 j) *ᵥ (fun k ↦ ψ (x k)) =
      L (sphericalRBFInterpolant Φ b x ψ) := by
  let c : ι → ℝ := sphericalRBFCoeffs Φ b x ψ ∘ Sum.inl
  let d : κ → ℝ := sphericalRBFCoeffs Φ b x ψ ∘ Sum.inr
  have hsol : sphericalRBFSaddleMatrix Φ b x *ᵥ Sum.elim c d = Sum.elim (fun k ↦ ψ (x k)) 0 := by
    rw [show Sum.elim c d = sphericalRBFCoeffs Φ b x ψ from by ext r; cases r <;> rfl]
    exact sphericalRBFSaddleMatrix_mulVec_coeffs hunit ψ
  rw [discreteRBFMatrix_mulVec_eq hunit _ _ hsol, show sphericalRBFInterpolant Φ b x ψ =
    (∑ k, c k • (fun u ↦ Φ u (x k))) + ∑ i, d i • (b i).1 from by
      ext u; simp [sphericalRBFInterpolant_apply, c, d], map_add, map_sum, map_sum]
  ext j; simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply,
    map_smul, Pi.smul_apply, smul_eq_mul]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

end InvertibleSaddle
end SaddleAndOperators
end Papers.arxiv_2108_09396
