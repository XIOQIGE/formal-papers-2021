module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wojciech Kryński, "The Schwarzian
   derivative and Euler--Lagrange equations", arXiv:2112.08712 (v1),
   https://arxiv.org/abs/2112.08712, DOI: https://doi.org/10.1016/j.geomphys.2022.104665.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.ProjectiveEmbeddings.RationalNormalCurve
public import Papers.arxiv_2112_08712.ProjectiveCurves

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-!
# Classification of Projective Tangent Curves of Fourth-Order Schwarzian Solutions

This module completes the projective classification of the canonical field of curves in the
projective tangent bundle $P(T\mathcal{M})$ of the fourth-order Euler–Lagrange solution space
$\mathcal{M} = J^3(\mathbb{R}, \mathbb{R}) / X_F$ according to the sign of the Schwarzian
derivative $S(u)$, together with the $\partial_q$ versus $\partial_r$ hyperplane counterexample,
for §2.3 of Wojciech Kryński, *The Schwarzian derivative and Euler–Lagrange equations*
(`arXiv:2112.08712v1`) under standard Lean axioms.

## Main declarations

- `negSchwarzianAffineVec`, `negSchwarzianModelCurve`, `posSchwarzianAffineVec`,
  `posSchwarzianModelCurve`, `affineChartPoint`: canonical homogeneous model curves
  $t \mapsto [e^{-t} : t : -e^t : 1]$ and $t \mapsto [t - \sin t : \cos t : t + \sin t : 1]$ in
  $\mathbb{P}(\mathbb{R}^4)$ and the standard affine chart $t \mapsto [1 : t]$ on
  $\mathbb{P}(\mathbb{R}^2)$ for `Projectivization.rationalNormalCurve ℝ 3`.
- `exp_regular_eulerLagrange4_on_univ`, `tan_regular_eulerLagrange4_on_Ioo`,
  `id_regular_eulerLagrange4_on_univ`,
  `fundamentalProjCurve_exp_equiv_negSchwarzianModelCurve`,
  `fundamentalProjCurve_tan_equiv_posSchwarzianModelCurve`,
  `fundamentalProjCurve_id_equiv_rationalNormalCurve`: explicit projective equivalences of
  `fundamentalProjCurve` at the model solutions $u = \exp$, $u = \tan$, and $u = \mathrm{id}$ via
  osculating-hyperplane projective duality.
- `fundamentalProjCurve_equiv_of_schwarzian_neg`,
  `fundamentalProjCurve_equiv_of_schwarzian_pos`,
  `fundamentalProjCurve_equiv_of_schwarzian_eq_zero`,
  `wunschmann_and_projective_tangent_curves_classification`,
  `projective_tangent_curve_trichotomy`: complete classification of the generalized Wünschmann
  invariants and projective tangent curves on every open convex interval $I \subseteq \mathbb{R}$.
- `partialQProjCurve`, `partialQProjCurve_subspace_eq_map_span`,
  `partialQ_projCurve_not_equiv_rationalNormalCurve`: the $\partial_q$-generated curve in
  $\mathbb{P}(T_u \mathcal{M})$ and proof that at $u = \mathrm{id}$ ($S(u) = 0$) it lies in a
  proper hyperplane, fails $4$-general position, and is not projectively equivalent to the
  degree-$3$ rational normal curve.

## Source correspondence

- §2.3, Theorem 2.4 (`lines 187–206`) and Proof (`lines 218–227`):
  `negSchwarzianAffineVec`, `negSchwarzianModelCurve`, `posSchwarzianAffineVec`,
  `posSchwarzianModelCurve`, `affineChartPoint`, `exp_regular_eulerLagrange4_on_univ`,
  `tan_regular_eulerLagrange4_on_Ioo`, `id_regular_eulerLagrange4_on_univ`,
  `fundamentalProjCurve_exp_equiv_negSchwarzianModelCurve`,
  `fundamentalProjCurve_tan_equiv_posSchwarzianModelCurve`,
  `fundamentalProjCurve_id_equiv_rationalNormalCurve`,
  `fundamentalProjCurve_equiv_of_schwarzian_neg`,
  `fundamentalProjCurve_equiv_of_schwarzian_pos`,
  `fundamentalProjCurve_equiv_of_schwarzian_eq_zero`,
  `wunschmann_and_projective_tangent_curves_classification`,
  `projective_tangent_curve_trichotomy`.
- §2.3, Proof of Theorem 2.4 (`line 210`): `partialQProjCurve`,
  `partialQProjCurve_subspace_eq_map_span`, `partialQ_projCurve_not_equiv_rationalNormalCurve`.

## Formalization Notes

In `main.tex` (`arXiv:2112.08712v1`, §2.3, `line 210`), the vertical
line bundle generating the projective tangent curves of the fourth-order ODE is written as
$\pi_*(\mathrm{span}(\partial_q))$ instead of $\pi_*(\mathrm{span}(\partial_r))$. Whereas the top
vertical fiber generator $\partial_r$ (`fundamentalProjCurve`) yields the osculating-hyperplane
dual curves of Theorem 2.4(a)–(c), `partialQ_projCurve_not_equiv_rationalNormalCurve` proves that
at $u = \mathrm{id}$ ($S(u) = 0$) the $\partial_q$-curve `partialQProjCurve` consists entirely of
quadratic polynomials $x \mapsto (x - t)^2 / 2$, fails `Projectivization.InGeneralPosition 4`, and
cannot be mapped by any linear isomorphism onto the degree-$3$ rational normal curve; see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2112_08712

open Filter Set Topology
open scoped LinearAlgebra.Projectivization

section CanonicalModelCurves

/-- Homogeneous affine-chart vector $t \mapsto (e^{-t}, t, -e^t, 1) \in \mathbb{R}^4$ lifting the
canonical negative-Schwarzian space curve $t \mapsto (e^{-t}, t, -e^t)$. -/
noncomputable def negSchwarzianAffineVec (t : ℝ) : Fin 4 → ℝ :=
  ![Real.exp (-t), t, -Real.exp t, 1]

/-- Defining formula for `negSchwarzianAffineVec`. -/
theorem negSchwarzianAffineVec_def (t : ℝ) :
    negSchwarzianAffineVec t = ![Real.exp (-t), t, -Real.exp t, 1] := by rfl

/-- Coordinate evaluation of `negSchwarzianAffineVec`. -/
@[simp, grind =]
theorem negSchwarzianAffineVec_apply (t : ℝ) (i : Fin 4) :
    negSchwarzianAffineVec t i = (![Real.exp (-t), t, -Real.exp t, 1] : Fin 4 → ℝ) i := by rfl

/-- For every $t \in \mathbb{R}$, the homogeneous lift `negSchwarzianAffineVec t` is nonzero. -/
theorem negSchwarzianAffineVec_ne_zero (t : ℝ) : negSchwarzianAffineVec t ≠ 0 := by
  intro h; have h3 := congrFun h 3; norm_num [negSchwarzianAffineVec] at h3

/-- Canonical negative-Schwarzian projective curve $t \mapsto [e^{-t} : t : -e^t : 1]$ in
$\mathbb{P}(\mathbb{R}^4)$. -/
noncomputable def negSchwarzianModelCurve (t : ℝ) : ℙ ℝ (Fin 4 → ℝ) :=
  Projectivization.mk ℝ (negSchwarzianAffineVec t) (negSchwarzianAffineVec_ne_zero t)

/-- Defining formula for `negSchwarzianModelCurve`. -/
theorem negSchwarzianModelCurve_def (t : ℝ) :
    negSchwarzianModelCurve t =
      Projectivization.mk ℝ (negSchwarzianAffineVec t) (negSchwarzianAffineVec_ne_zero t) := by rfl

/-- Global injectivity of `negSchwarzianModelCurve` on $\mathbb{R}$. -/
theorem negSchwarzianModelCurve_injective : Function.Injective negSchwarzianModelCurve := by
  intro t₁ t₂ h
  rw [negSchwarzianModelCurve_def, negSchwarzianModelCurve_def] at h
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mp h
  have ha3 : a = 1 := by simpa using congrFun ha 3
  simpa [ha3] using (congrFun ha 1).symm

/-- Homogeneous affine-chart vector $t \mapsto (t - \sin t, \cos t, t + \sin t, 1) \in
\mathbb{R}^4$ lifting the canonical positive-Schwarzian space curve
$t \mapsto (t - \sin t, \cos t, t + \sin t)$. -/
noncomputable def posSchwarzianAffineVec (t : ℝ) : Fin 4 → ℝ :=
  ![t - Real.sin t, Real.cos t, t + Real.sin t, 1]

/-- Defining formula for `posSchwarzianAffineVec`. -/
theorem posSchwarzianAffineVec_def (t : ℝ) :
    posSchwarzianAffineVec t = ![t - Real.sin t, Real.cos t, t + Real.sin t, 1] := by rfl

/-- Coordinate evaluation of `posSchwarzianAffineVec`. -/
@[simp, grind =]
theorem posSchwarzianAffineVec_apply (t : ℝ) (i : Fin 4) :
    posSchwarzianAffineVec t i =
      (![t - Real.sin t, Real.cos t, t + Real.sin t, 1] : Fin 4 → ℝ) i := by rfl

/-- For every $t \in \mathbb{R}$, the homogeneous lift `posSchwarzianAffineVec t` is nonzero. -/
theorem posSchwarzianAffineVec_ne_zero (t : ℝ) : posSchwarzianAffineVec t ≠ 0 := by
  intro h; have h3 := congrFun h 3; norm_num [posSchwarzianAffineVec] at h3

/-- Canonical positive-Schwarzian projective curve
$t \mapsto [t - \sin t : \cos t : t + \sin t : 1]$ in $\mathbb{P}(\mathbb{R}^4)$. -/
noncomputable def posSchwarzianModelCurve (t : ℝ) : ℙ ℝ (Fin 4 → ℝ) :=
  Projectivization.mk ℝ (posSchwarzianAffineVec t) (posSchwarzianAffineVec_ne_zero t)

/-- Defining formula for `posSchwarzianModelCurve`. -/
theorem posSchwarzianModelCurve_def (t : ℝ) :
    posSchwarzianModelCurve t =
      Projectivization.mk ℝ (posSchwarzianAffineVec t) (posSchwarzianAffineVec_ne_zero t) := by rfl

/-- Global injectivity of `posSchwarzianModelCurve` on $\mathbb{R}$. -/
theorem posSchwarzianModelCurve_injective : Function.Injective posSchwarzianModelCurve := by
  intro t₁ t₂ h
  rw [posSchwarzianModelCurve_def, posSchwarzianModelCurve_def] at h
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mp h
  have ha3 : a = 1 := by simpa using congrFun ha 3
  have h0 : t₂ - Real.sin t₂ = t₁ - Real.sin t₁ := by simpa [ha3] using congrFun ha 0
  have h2 : t₂ + Real.sin t₂ = t₁ + Real.sin t₁ := by simpa [ha3] using congrFun ha 2
  linarith

/-- Standard affine chart $t \mapsto [1 : t]$ embedding $\mathbb{R}$ into the real projective line
$\mathbb{P}(\mathbb{R}^2)$. -/
noncomputable def affineChartPoint (t : ℝ) : ℙ ℝ (Fin 2 → ℝ) :=
  Projectivization.mk ℝ ![1, t] (fun h ↦ one_ne_zero (α := ℝ) (congrFun h 0))

/-- Defining formula for `affineChartPoint`. -/
theorem affineChartPoint_def (t : ℝ) :
    affineChartPoint t =
      Projectivization.mk ℝ ![1, t] (fun h ↦ one_ne_zero (α := ℝ) (congrFun h 0)) := by rfl

/-- Global injectivity of the affine chart `affineChartPoint` on $\mathbb{R}$. -/
theorem affineChartPoint_injective : Function.Injective affineChartPoint := by
  intro t₁ t₂ h
  rw [affineChartPoint_def, affineChartPoint_def] at h
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℝ ![1, t₁] ![1, t₂] _ _).mp h
  have ha0 : a = 1 := by simpa using congrFun ha 0
  simpa [ha0] using (congrFun ha 1).symm

end CanonicalModelCurves

section BasisAndOsculatingHelpers

private lemma contDiffAt_iteratedDeriv {f : ℝ → ℝ} {t : ℝ} {n k m : ℕ}
    (hf : ContDiffAt ℝ (n : WithTop ℕ∞) f t) (hkm : k + m ≤ n) :
    ContDiffAt ℝ (m : WithTop ℕ∞) (iteratedDeriv k f) t := by
  induction k generalizing f n with
  | zero => simpa using hf.of_le (Nat.cast_le.mpr (by omega))
  | succ k ih =>
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0); rw [iteratedDeriv_succ']
    exact ih (n := n') (hf.derivWithin (m := (n' : WithTop ℕ∞)) (by exact_mod_cast le_rfl))
      (by omega)

private lemma hasDerivAt_iteratedDeriv {f : ℝ → ℝ} {t : ℝ} {n k : ℕ}
    (hf : ContDiffAt ℝ (n : WithTop ℕ∞) f t) (hk : k + 1 ≤ n) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t := by
  rw [iteratedDeriv_succ]
  exact ((contDiffAt_iteratedDeriv hf hk).differentiableAt (by norm_num)).hasDerivAt

private lemma hasDerivAt_deriv {f : ℝ → ℝ} {t : ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ (n : WithTop ℕ∞) f t) (hn : 2 ≤ n) :
    HasDerivAt (deriv f) (iteratedDeriv 2 f t) t := by
  simpa only [iteratedDeriv_one] using hasDerivAt_iteratedDeriv hf (k := 1) hn

private lemma mk_congr {V : Type*} [AddCommGroup V] [Module ℝ V] {v w : V}
    (hv : v ≠ 0) (hw : w ≠ 0) (h : v = w) :
    Projectivization.mk ℝ v hv = Projectivization.mk ℝ w hw := by
  subst h; rfl

private lemma fin4_eq_zero {c : Fin 4 → ℝ} (h0 : c 0 = 0) (h1 : c 1 = 0) (h2 : c 2 = 0)
    (h3 : c 3 = 0) : c = 0 := by
  ext i; fin_cases i <;> simp [h0, h1, h2, h3]

private lemma zero_jet3_of_eq_zero_on_open {I : Set ℝ} (hI_open : IsOpen I) {g : ℝ → ℝ}
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hg : ∀ t ∈ I, g t = 0) :
    g t₀ = 0 ∧ deriv g t₀ = 0 ∧ iteratedDeriv 2 g t₀ = 0 ∧ iteratedDeriv 3 g t₀ = 0 := by
  have hev : g =ᶠ[𝓝 t₀] (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [hI_open.mem_nhds ht₀] with τ hτ; exact hg τ hτ
  refine ⟨hg t₀ ht₀, ?_, ?_, ?_⟩
  · rw [hev.deriv_eq, deriv_const]
  · rw [hev.iteratedDeriv_eq 2]; simp
  · rw [hev.iteratedDeriv_eq 3]; simp

private lemma deriv_and_iteratedDeriv_two_sum_mul {Φ : ℝ → Fin 4 → ℝ} {t : ℝ}
    (hΦ : ∀ i : Fin 4, ContDiffAt ℝ 2 (fun τ ↦ Φ τ i) t) (c : Fin 4 → ℝ) :
    deriv (fun τ ↦ ∑ i : Fin 4, c i * Φ τ i) t =
        ∑ i : Fin 4, c i * deriv (fun τ ↦ Φ τ i) t ∧
      iteratedDeriv 2 (fun τ ↦ ∑ i : Fin 4, c i * Φ τ i) t =
        ∑ i : Fin 4, c i * iteratedDeriv 2 (fun τ ↦ Φ τ i) t := by
  have hev : ∀ᶠ τ in 𝓝 t, ∀ i : Fin 4, ContDiffAt ℝ 2 (fun s ↦ Φ s i) τ :=
    Filter.eventually_all.mpr fun i ↦ (hΦ i).eventually (by norm_num)
  have hd1 : deriv (fun τ ↦ ∑ i : Fin 4, c i * Φ τ i) =ᶠ[𝓝 t]
      fun τ ↦ ∑ i : Fin 4, c i * deriv (fun s ↦ Φ s i) τ :=
    hev.mono fun τ hτ ↦
      (HasDerivAt.fun_sum fun i _ ↦
        (((hτ i).differentiableAt (by norm_num)).hasDerivAt).const_mul (c i)).deriv
  refine ⟨hd1.eq_of_nhds, ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1.deriv_eq]
  exact (HasDerivAt.fun_sum fun i _ ↦
    (hasDerivAt_deriv (hΦ i) (n := 2) (by norm_num)).const_mul (c i)).deriv

private lemma sum_mul_jet3_eq_zero_of_eq_zero_on_open {I : Set ℝ} (hI_open : IsOpen I)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) {Ψ : ℝ → Fin 4 → ℝ}
    (hΨ : ∀ i : Fin 4, ContDiffAt ℝ 3 (fun τ ↦ Ψ τ i) t₀) {c : Fin 4 → ℝ}
    (hc : ∀ t ∈ I, ∑ i : Fin 4, c i * Ψ t i = 0) :
    (∑ i : Fin 4, c i * Ψ t₀ i = 0) ∧
      (∑ i : Fin 4, c i * deriv (fun τ ↦ Ψ τ i) t₀ = 0) ∧
      (∑ i : Fin 4, c i * iteratedDeriv 2 (fun τ ↦ Ψ τ i) t₀ = 0) ∧
      (∑ i : Fin 4, c i * iteratedDeriv 3 (fun τ ↦ Ψ τ i) t₀ = 0) := by
  obtain ⟨hj0, hj1, hj2, hj3⟩ :=
    zero_jet3_of_eq_zero_on_open hI_open ht₀ (g := fun τ ↦ ∑ i : Fin 4, c i * Ψ τ i) hc
  have hev3 : ∀ᶠ τ in 𝓝 t₀, ∀ i : Fin 4, ContDiffAt ℝ 3 (fun s ↦ Ψ s i) τ :=
    Filter.eventually_all.mpr fun i ↦ (hΨ i).eventually (by norm_num)
  have hd2_ev : iteratedDeriv 2 (fun τ ↦ ∑ i : Fin 4, c i * Ψ τ i) =ᶠ[𝓝 t₀]
      fun τ ↦ ∑ i : Fin 4, c i * iteratedDeriv 2 (fun s ↦ Ψ s i) τ :=
    hev3.mono fun τ hτ ↦
      (deriv_and_iteratedDeriv_two_sum_mul (fun i ↦ (hτ i).of_le (by norm_num)) c).2
  obtain ⟨hd1_t, hd2_t⟩ :=
    deriv_and_iteratedDeriv_two_sum_mul (fun i ↦ (hΨ i).of_le (by norm_num)) c
  have hd3_t : iteratedDeriv 3 (fun τ ↦ ∑ i : Fin 4, c i * Ψ τ i) t₀ =
      ∑ i : Fin 4, c i * iteratedDeriv 3 (fun s ↦ Ψ s i) t₀ := by
    rw [iteratedDeriv_succ, hd2_ev.deriv_eq]
    exact (HasDerivAt.fun_sum fun i _ ↦
      (hasDerivAt_iteratedDeriv (hΨ i) (n := 3) (k := 2) (by norm_num)).const_mul (c i)).deriv
  exact ⟨hj0, hd1_t.symm.trans hj1, hd2_t.symm.trans hj2, hd3_t.symm.trans hj3⟩

private noncomputable def basisSolEquiv {I : Set ℝ} (hI_ne : I.Nonempty) (hI_conv : Convex ℝ I)
    (hI_open : IsOpen I) {u : ℝ → ℝ} (hu : ∀ t ∈ I, ContDiffAt ℝ 4 u t)
    (hp : ∀ t ∈ I, deriv u t ≠ 0) (hel : ∀ t ∈ I, SatisfiesEulerLagrange4At u t)
    (Φ : ℝ → Fin 4 → ℝ) (hΦ_cd : ∀ (i : Fin 4) (t : ℝ), t ∈ I → ContDiffAt ℝ 4 (fun τ ↦ Φ τ i) t)
    (hΦ_sol : ∀ (i : Fin 4) (t : ℝ), t ∈ I → SatisfiesLinearizedEL4At u (fun τ ↦ Φ τ i) t)
    (hΦ_inj : ∀ c : Fin 4 → ℝ, (∀ t ∈ I, ∑ i : Fin 4, c i * Φ t i = 0) → c = 0) :
    (Fin 4 → ℝ) ≃ₗ[ℝ] LinearizedSolSpace I u := by
  let bVec : Fin 4 → LinearizedSolSpace I u := fun i ↦
    ⟨fun x : I ↦ Φ x.1 i, mem_linearizedSolSpace_iff.mpr fun t ht ↦ by
      have hev := extendZero_domRestrict_eventuallyEq hI_open (fun τ ↦ Φ τ i) ht
      refine ⟨(hΦ_cd i t ht).congr_of_eventuallyEq hev, ?_⟩
      simp only [satisfiesLinearizedEL4At_iff, linearizedEL4RHS_def, hev.deriv_eq,
        hev.iteratedDeriv_eq 2, hev.iteratedDeriv_eq 3, hev.iteratedDeriv_eq 4]
      simpa only [satisfiesLinearizedEL4At_iff, linearizedEL4RHS_def] using hΦ_sol i t ht⟩
  let M : (Fin 4 → ℝ) →ₗ[ℝ] LinearizedSolSpace I u :=
    { toFun := fun c ↦ ∑ i : Fin 4, c i • bVec i
      map_add' := fun c d ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c ↦ by simp [mul_smul, Finset.smul_sum] }
  have hM_inj : Function.Injective M := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    refine hΦ_inj c fun t ht ↦ ?_
    simpa [M, bVec] using congrFun (congrArg Subtype.val hc) ⟨t, ht⟩
  obtain ⟨hfin, hdim⟩ := finrank_linearizedSolSpace hI_ne hI_conv hI_open hu hp hel
  have hsurj : Function.Surjective M :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_fin_fun, hdim])).mp hM_inj
  exact LinearEquiv.ofBijective M ⟨hM_inj, hsurj⟩

private lemma basisSolEquiv_eval {I : Set ℝ} (hI_ne : I.Nonempty) (hI_conv : Convex ℝ I)
    (hI_open : IsOpen I) {u : ℝ → ℝ} (hu : ∀ t ∈ I, ContDiffAt ℝ 4 u t)
    (hp : ∀ t ∈ I, deriv u t ≠ 0) (hel : ∀ t ∈ I, SatisfiesEulerLagrange4At u t)
    (Φ : ℝ → Fin 4 → ℝ) (hΦ_cd : ∀ (i : Fin 4) (t : ℝ), t ∈ I → ContDiffAt ℝ 4 (fun τ ↦ Φ τ i) t)
    (hΦ_sol : ∀ (i : Fin 4) (t : ℝ), t ∈ I → SatisfiesLinearizedEL4At u (fun τ ↦ Φ τ i) t)
    (hΦ_inj : ∀ c : Fin 4 → ℝ, (∀ t ∈ I, ∑ i : Fin 4, c i * Φ t i = 0) → c = 0)
    (c : Fin 4 → ℝ) (x : I) :
    ((basisSolEquiv hI_ne hI_conv hI_open hu hp hel Φ hΦ_cd hΦ_sol hΦ_inj) c).1 x =
      ∑ i : Fin 4, c i * Φ x.1 i := by
  simp [basisSolEquiv]

private lemma mapEquiv_symm_trans_fundamentalProjCurve {I : Set ℝ} (hI_conv : Convex ℝ I)
    (hI_open : IsOpen I) {u : ℝ → ℝ} (hu : ∀ t ∈ I, ContDiffAt ℝ 4 u t)
    (hp : ∀ t ∈ I, deriv u t ≠ 0) (hel : ∀ t ∈ I, SatisfiesEulerLagrange4At u t)
    (e : (Fin 4 → ℝ) ≃ₗ[ℝ] LinearizedSolSpace I u) (L : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ))
    (Φ : ℝ → Fin 4 → ℝ) (t : I)
    (hΦ_cd : ∀ i : Fin 4, ContDiffAt ℝ 2 (fun τ ↦ Φ τ i) t.1)
    (he_eval : ∀ (c : Fin 4 → ℝ) (x : I), (e c).1 x = ∑ i : Fin 4, c i * Φ x.1 i)
    {c w : Fin 4 → ℝ} (hw : w ≠ 0) (hosc : IsOsculatingDualVec Φ t.1 c) (hL : L c = w) :
    Projectivization.mapEquiv (e.symm.trans L) (fundamentalProjCurve hI_conv hI_open hu hp hel t) =
      Projectivization.mk ℝ w hw := by
  have hc : c ≠ 0 := (isOsculatingDualVec_iff.mp hosc).1
  have hmk :
      Projectivization.mapEquiv e (Projectivization.mk ℝ c hc) =
        fundamentalProjCurve hI_conv hI_open hu hp hel t :=
    (mapEquiv_mk_eq_fundamentalProjCurve_iff_osculating hI_conv hI_open hu hp hel e Φ t
      hΦ_cd he_eval hc).mpr hosc
  rw [← hmk, Projectivization.mapEquiv_trans]
  change Projectivization.mapEquiv L
      ((Projectivization.mapEquiv e).symm
        (Projectivization.mapEquiv e (Projectivization.mk ℝ c hc))) =
    Projectivization.mk ℝ w hw
  rw [Equiv.symm_apply_apply, Projectivization.mapEquiv_mk]
  exact mk_congr _ hw hL

private lemma isOsculatingDualVec_mul_deriv_iff {u : ℝ → ℝ} {Ψ : ℝ → Fin 4 → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ 3 u t) (hpt : deriv u t ≠ 0)
    (hΨ : ∀ i : Fin 4, ContDiffAt ℝ 2 (fun τ ↦ Ψ τ i) t) (c : Fin 4 → ℝ) :
    IsOsculatingDualVec (fun τ i ↦ deriv u τ * Ψ τ i) t c ↔ IsOsculatingDualVec Ψ t c := by
  let Φ : ℝ → Fin 4 → ℝ := fun τ i ↦ deriv u τ * Ψ τ i
  let η : ℝ → ℝ := fun τ ↦ ∑ i : Fin 4, c i * Ψ τ i
  have hΦ_cd : ∀ i : Fin 4, ContDiffAt ℝ 2 (fun τ ↦ Φ τ i) t := fun i ↦
    (hu.derivWithin (m := 2) (by norm_num)).mul (hΨ i)
  have hη_cd : ContDiffAt ℝ 2 η t :=
    ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul (hΨ i)
  obtain ⟨hsum_Ψ1, hsum_Ψ2⟩ := deriv_and_iteratedDeriv_two_sum_mul hΨ c
  obtain ⟨hsum_Φ1, hsum_Φ2⟩ := deriv_and_iteratedDeriv_two_sum_mul hΦ_cd c
  have hg_eq : (fun τ ↦ ∑ i : Fin 4, c i * Φ τ i) = fun τ ↦ deriv u τ * η τ := by
    ext τ; dsimp only [Φ, η]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hleib1 : deriv (fun τ ↦ deriv u τ * η τ) =ᶠ[𝓝 t]
      fun τ ↦ iteratedDeriv 2 u τ * η τ + deriv u τ * deriv η τ :=
    ((hu.eventually (by norm_num)).and (hη_cd.eventually (by norm_num))).mono
      fun τ ⟨huτ, hητ⟩ ↦ ((hasDerivAt_deriv huτ (n := 3) (by norm_num)).fun_mul
        ((hητ.differentiableAt (by norm_num)).hasDerivAt)).deriv
  have hleib2 : iteratedDeriv 2 (fun τ ↦ deriv u τ * η τ) t =
      iteratedDeriv 3 u t * η t + 2 * iteratedDeriv 2 u t * deriv η t +
        deriv u t * iteratedDeriv 2 η t := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hleib1.deriv_eq]
    have h1 := (hasDerivAt_iteratedDeriv hu (n := 3) (k := 2) (by norm_num)).fun_mul
      ((hη_cd.differentiableAt (by norm_num)).hasDerivAt)
    have h2 := (hasDerivAt_deriv hu (n := 3) (by norm_num)).fun_mul
      (hasDerivAt_deriv hη_cd (n := 2) (by norm_num))
    rw [(h1.fun_add h2).deriv]; ring
  rw [isOsculatingDualVec_iff, isOsculatingDualVec_iff, ← hsum_Φ1, ← hsum_Φ2,
    ← hsum_Ψ1, ← hsum_Ψ2, hg_eq, hleib1.eq_of_nhds, hleib2]
  have h0_eq : (∑ i : Fin 4, c i * Φ t i) = deriv u t * η t := congrFun hg_eq t
  change (c ≠ 0 ∧ (∑ i : Fin 4, c i * Φ t i = 0) ∧
      iteratedDeriv 2 u t * η t + deriv u t * deriv η t = 0 ∧
      iteratedDeriv 3 u t * η t + 2 * iteratedDeriv 2 u t * deriv η t +
        deriv u t * iteratedDeriv 2 η t = 0) ↔
    (c ≠ 0 ∧ η t = 0 ∧ deriv η t = 0 ∧ iteratedDeriv 2 η t = 0)
  rw [h0_eq]
  constructor
  · rintro ⟨hc, hp0, hp1, hp2⟩
    have hη0 : η t = 0 := (mul_eq_zero.mp hp0).resolve_left hpt
    have hη1 : deriv η t = 0 := by
      rw [hη0, mul_zero, zero_add] at hp1; exact (mul_eq_zero.mp hp1).resolve_left hpt
    have hη2 : iteratedDeriv 2 η t = 0 := by
      rw [hη0, hη1] at hp2; simp only [mul_zero, add_zero, zero_add] at hp2
      exact (mul_eq_zero.mp hp2).resolve_left hpt
    exact ⟨hc, hη0, hη1, hη2⟩
  · rintro ⟨hc, hη0, hη1, hη2⟩
    exact ⟨hc, by rw [hη0, mul_zero], by rw [hη0, hη1]; ring, by rw [hη0, hη1, hη2]; ring⟩

private noncomputable def expDualLinearEquiv : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun z := ![z 2, (1 / 2 : ℝ) * z 0, z 3, -(1 / 2 : ℝ) * z 1]
  map_add' y z := by ext i; fin_cases i <;> simp <;> ring
  map_smul' a z := by ext i; fin_cases i <;> simp <;> ring
  invFun w := ![2 * w 1, -2 * w 3, w 0, w 2]
  left_inv z := by ext i; fin_cases i <;> simp
  right_inv w := by ext i; fin_cases i <;> simp

private noncomputable def tanDualLinearEquiv : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun z := ![-z 3, -(1 / 2 : ℝ) * z 0, -z 2, (1 / 2 : ℝ) * z 1]
  map_add' y z := by ext i; fin_cases i <;> simp <;> ring
  map_smul' a z := by ext i; fin_cases i <;> simp <;> ring
  invFun w := ![-2 * w 1, 2 * w 3, -w 2, -w 0]
  left_inv z := by ext i; fin_cases i <;> simp
  right_inv w := by ext i; fin_cases i <;> simp

private noncomputable def idDualLinearEquiv : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun z := ![z 0, -(1 / 3 : ℝ) * z 1, (1 / 3 : ℝ) * z 2, -z 3]
  map_add' y z := by ext i; fin_cases i <;> simp <;> ring
  map_smul' a z := by ext i; fin_cases i <;> simp <;> ring
  invFun w := ![w 0, -3 * w 1, 3 * w 2, -w 3]
  left_inv z := by ext i; fin_cases i <;> simp
  right_inv w := by ext i; fin_cases i <;> simp

private noncomputable def posGaugeDualLinearEquiv : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun z := ![-z 0 - z 2, -z 3, -z 0 + z 2, z 1]
  map_add' y z := by ext i; fin_cases i <;> simp <;> ring
  map_smul' a z := by ext i; fin_cases i <;> simp <;> ring
  invFun w := ![-(w 0 + w 2) / 2, w 3, (w 2 - w 0) / 2, -w 1]
  left_inv z := by ext i; fin_cases i <;> simp
  right_inv w := by ext i; fin_cases i <;> simp <;> ring

private lemma inGeneralPosition_four_rationalNormalCurve_comp {ι : Type*}
    {q : ι → ℙ ℝ (Fin 2 → ℝ)} (hq : Function.Injective q) :
    Projectivization.InGeneralPosition 4 (Projectivization.rationalNormalCurve ℝ 3 ∘ q) := by
  intro s hs
  let e : Fin s.card ≃ s := s.equivFin.symm
  let p : Fin s.card → ℙ ℝ (Fin 4 → ℝ) :=
    fun k ↦ Projectivization.rationalNormalCurve ℝ 3 (q (e k).1)
  have hp_mem : ∀ k, p k ∈ Set.range (Projectivization.rationalNormalCurve ℝ 3) :=
    fun k ↦ ⟨q (e k).1, rfl⟩
  have hp_inj : Function.Injective p :=
    (Projectivization.rationalNormalCurve_injective (K := ℝ) (by decide : 1 ≤ 3)).comp
      (hq.comp (Subtype.val_injective.comp e.injective))
  have hli : LinearIndependent ℝ (fun k : Fin s.card ↦ (p k).rep) :=
    Projectivization.linearIndependent_rep_of_injOn_range_rationalNormalCurve hs hp_mem hp_inj
  refine Projectivization.independent_iff.mpr ?_
  convert hli.comp e.symm e.symm.injective using 1
  ext x; simp [p]

end BasisAndOsculatingHelpers

section ModelSolutionProjectiveEquivalence

/-- Global regularity, nonvanishing derivative, Euler–Lagrange criticality, and Schwarzian value
$-1 / 2$ of the model curve $u = \exp$ on $\mathbb{R}$. -/
theorem exp_regular_eulerLagrange4_on_univ :
    (∀ t ∈ (Set.univ : Set ℝ), ContDiffAt ℝ 4 Real.exp t) ∧
      (∀ t ∈ (Set.univ : Set ℝ), deriv Real.exp t ≠ 0) ∧
      (∀ t ∈ (Set.univ : Set ℝ), SatisfiesEulerLagrange4At Real.exp t) ∧
      (∀ t : ℝ, Dynamics.schwarzian Real.exp t = -(1 / 2 : ℝ)) :=
  ⟨fun _ _ ↦ Real.contDiff_exp.contDiffAt,
    fun t _ ↦ by rw [Real.deriv_exp]; exact Real.exp_ne_zero t,
    fun t _ ↦ satisfiesEulerLagrange4At_exp t, schwarzian_exp⟩

/-- Regularity, nonvanishing derivative, Euler–Lagrange criticality, and Schwarzian value $2$ of
the model curve $u = \tan$ on $(-\pi / 2, \pi / 2)$. -/
theorem tan_regular_eulerLagrange4_on_Ioo :
    (∀ t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), ContDiffAt ℝ 4 Real.tan t) ∧
      (∀ t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), deriv Real.tan t ≠ 0) ∧
      (∀ t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), SatisfiesEulerLagrange4At Real.tan t) ∧
      (∀ t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), Dynamics.schwarzian Real.tan t = 2) := by
  have htan_eq : Real.tan = moebiusTanCurve 1 0 0 1 1 := by ext τ; simp [moebiusTanCurve_apply]
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [htan_eq]
    exact (contDiffAt_moebiusTanCurve (by simpa using (Real.cos_pos_of_mem_Ioo ht).ne')
      (by norm_num)).of_le (by simp)
  · rw [htan_eq]
    exact deriv_moebiusTanCurve_ne_zero one_ne_zero (by norm_num)
      (by simpa using (Real.cos_pos_of_mem_Ioo ht).ne') (by norm_num)
  · rw [htan_eq]
    exact satisfiesEulerLagrange4At_moebiusTanCurve one_ne_zero (by norm_num)
      (by simpa using (Real.cos_pos_of_mem_Ioo ht).ne') (by norm_num)
  · rw [htan_eq]
    simpa using schwarzian_moebiusTanCurve (A := 1) (B := 0) (C := 0) (D := 1) (ω := 1) (t := t)
      one_ne_zero (by norm_num) (by simpa using (Real.cos_pos_of_mem_Ioo ht).ne') (by norm_num)

/-- Global regularity, nonvanishing derivative, Euler–Lagrange criticality, and vanishing
Schwarzian of the model curve $u = \mathrm{id}$ on $\mathbb{R}$. -/
theorem id_regular_eulerLagrange4_on_univ :
    (∀ t ∈ (Set.univ : Set ℝ), ContDiffAt ℝ 4 (id : ℝ → ℝ) t) ∧
      (∀ t ∈ (Set.univ : Set ℝ), deriv (id : ℝ → ℝ) t ≠ 0) ∧
      (∀ t ∈ (Set.univ : Set ℝ), SatisfiesEulerLagrange4At id t) ∧
      (∀ t : ℝ, Dynamics.schwarzian (id : ℝ → ℝ) t = 0) := by
  have hid_eq : (id : ℝ → ℝ) = moebiusLinCurve 1 0 0 1 := by ext τ; simp [moebiusLinCurve_apply]
  refine ⟨fun _ _ ↦ contDiffAt_id, fun t _ ↦ by rw [deriv_id]; exact one_ne_zero,
    fun t _ ↦ ?_, fun t ↦ ?_⟩
  · rw [hid_eq]; exact satisfiesEulerLagrange4At_moebiusLinCurve (by norm_num) (by norm_num)
  · rw [hid_eq]; exact schwarzian_moebiusLinCurve (by norm_num)

/-- At the negative-Schwarzian model solution $u = \exp$ on $\mathbb{R}$ ($S(\exp) = -1 / 2 < 0$),
a linear isomorphism $E \colon T_{\exp} \mathcal{M} \simeq_{\mathbb{R}} \mathbb{R}^4$ maps
`fundamentalProjCurve` pointwise and in range onto `negSchwarzianModelCurve`. -/
theorem fundamentalProjCurve_exp_equiv_negSchwarzianModelCurve :
    ∃ E : LinearizedSolSpace Set.univ Real.exp ≃ₗ[ℝ] (Fin 4 → ℝ),
      (∀ t : ℝ,
        Projectivization.mapEquiv E
            (fundamentalProjCurve convex_univ isOpen_univ
              exp_regular_eulerLagrange4_on_univ.1
              exp_regular_eulerLagrange4_on_univ.2.1
              exp_regular_eulerLagrange4_on_univ.2.2.1 ⟨t, trivial⟩) =
          negSchwarzianModelCurve t) ∧
      Set.range
          (Projectivization.mapEquiv E ∘
            fundamentalProjCurve convex_univ isOpen_univ
              exp_regular_eulerLagrange4_on_univ.1
              exp_regular_eulerLagrange4_on_univ.2.1
              exp_regular_eulerLagrange4_on_univ.2.2.1) =
        Set.range negSchwarzianModelCurve := by
  have hΦ_cd : ∀ (i : Fin 4) (t : ℝ), t ∈ (Set.univ : Set ℝ) →
      ContDiffAt ℝ 4 (fun τ ↦ expModelBasisCurve τ i) t := fun i t _ ↦ by
    fin_cases i <;> simp only [expModelBasisCurve_def, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] <;> fun_prop
  have hΦ_sol : ∀ (i : Fin 4) (t : ℝ), t ∈ (Set.univ : Set ℝ) →
      SatisfiesLinearizedEL4At Real.exp (fun τ ↦ expModelBasisCurve τ i) t := fun i t _ ↦ by
    fin_cases i
    · simpa [expModelBasisCurve_def, expLinSol_def] using
        satisfiesLinearizedEL4At_expLinSol 1 0 0 0 t
    · simpa [expModelBasisCurve_def, expLinSol_def, mul_assoc] using
        satisfiesLinearizedEL4At_expLinSol 0 1 0 0 t
    · simpa [expModelBasisCurve_def, expLinSol_def] using
        satisfiesLinearizedEL4At_expLinSol 0 0 1 0 t
    · simpa [expModelBasisCurve_def, expLinSol_def] using
        satisfiesLinearizedEL4At_expLinSol 0 0 0 1 t
  have hΦ_inj : ∀ c : Fin 4 → ℝ,
      (∀ t ∈ (Set.univ : Set ℝ), ∑ i : Fin 4, c i * expModelBasisCurve t i = 0) → c = 0 := by
    intro c hc
    let g : ℝ → ℝ := expLinSol (c 0) (c 1) (c 2) (c 3)
    have hg_eq : ∀ τ, g τ = ∑ i : Fin 4, c i * expModelBasisCurve τ i := fun τ ↦ by
      simp only [g, expLinSol_apply, Fin.sum_univ_four, Fin.isValue, expModelBasisCurve_def,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]; ring
    obtain ⟨hj0, hj1, hj2, hj3⟩ := zero_jet3_of_eq_zero_on_open isOpen_univ (t₀ := 0) trivial
      (fun τ hτ ↦ (hg_eq τ).trans (hc τ hτ))
    have hd1 : deriv g = fun τ ↦
        (c 0 + c 1 + c 1 * τ) * Real.exp τ + 2 * c 2 * Real.exp (2 * τ) := by
      ext τ; dsimp only [g]; rw [expLinSol_def]
      exact ((((((Real.hasDerivAt_exp τ).const_mul (c 0)).fun_add
        (((hasDerivAt_id' τ).const_mul (c 1)).fun_mul (Real.hasDerivAt_exp τ))).fun_add
        ((((hasDerivAt_id' τ).const_mul 2).exp).const_mul (c 2))).fun_add
        (hasDerivAt_const τ (c 3))).congr_deriv (by ring)).deriv
    have hd2 : iteratedDeriv 2 g = fun τ ↦
        (c 0 + 2 * c 1 + c 1 * τ) * Real.exp τ + 4 * c 2 * Real.exp (2 * τ) := by
      ext τ; rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
      exact ((((((hasDerivAt_const τ (c 0 + c 1)).fun_add
        ((hasDerivAt_id' τ).const_mul (c 1))).fun_mul (Real.hasDerivAt_exp τ)).fun_add
        ((((hasDerivAt_id' τ).const_mul 2).exp).const_mul (2 * c 2)))).congr_deriv
        (by ring)).deriv
    have hd3 : iteratedDeriv 3 g 0 = c 0 + 3 * c 1 + 8 * c 2 := by
      rw [iteratedDeriv_succ, hd2]
      rw [(((((hasDerivAt_const (0 : ℝ) (c 0 + 2 * c 1)).fun_add
        ((hasDerivAt_id' 0).const_mul (c 1))).fun_mul (Real.hasDerivAt_exp 0)).fun_add
        ((((hasDerivAt_id' 0).const_mul 2).exp).const_mul (4 * c 2)))).deriv]; simp; ring
    have he0 : c 0 + c 2 + c 3 = 0 := by simpa [g, expLinSol_apply] using hj0
    have he1 : c 0 + c 1 + 2 * c 2 = 0 := by rw [hd1] at hj1; simpa using hj1
    have he2 : c 0 + 2 * c 1 + 4 * c 2 = 0 := by rw [hd2] at hj2; simpa using hj2
    have he3 : c 0 + 3 * c 1 + 8 * c 2 = 0 := hd3.symm.trans hj3
    exact fin4_eq_zero (by linarith) (by linarith) (by linarith) (by linarith)
  let e := basisSolEquiv ⟨0, trivial⟩ convex_univ isOpen_univ
    exp_regular_eulerLagrange4_on_univ.1 exp_regular_eulerLagrange4_on_univ.2.1
    exp_regular_eulerLagrange4_on_univ.2.2.1 expModelBasisCurve hΦ_cd hΦ_sol hΦ_inj
  refine ⟨e.symm.trans expDualLinearEquiv, ?_⟩
  have hpt : ∀ t : ℝ, Projectivization.mapEquiv (e.symm.trans expDualLinearEquiv)
      (fundamentalProjCurve convex_univ isOpen_univ exp_regular_eulerLagrange4_on_univ.1
        exp_regular_eulerLagrange4_on_univ.2.1 exp_regular_eulerLagrange4_on_univ.2.2.1
        ⟨t, trivial⟩) = negSchwarzianModelCurve t := fun t ↦ by
    rw [negSchwarzianModelCurve_def]
    refine mapEquiv_symm_trans_fundamentalProjCurve convex_univ isOpen_univ _ _ _ e
      expDualLinearEquiv expModelBasisCurve ⟨t, trivial⟩
      (fun i ↦ (hΦ_cd i t trivial).of_le (by norm_num))
      (basisSolEquiv_eval ⟨0, trivial⟩ convex_univ isOpen_univ _ _ _ expModelBasisCurve
        hΦ_cd hΦ_sol hΦ_inj)
      (negSchwarzianAffineVec_ne_zero t) (isOsculatingDualVec_expModelBasisCurve t) ?_
    ext i; fin_cases i <;> simp [expDualLinearEquiv]
  refine ⟨hpt, ?_⟩
  ext p; constructor
  · rintro ⟨⟨t, _⟩, rfl⟩; exact ⟨t, (hpt t).symm⟩
  · rintro ⟨t, rfl⟩; exact ⟨⟨t, trivial⟩, hpt t⟩

/-- At the positive-Schwarzian model solution $u = \tan$ on $(-\pi / 2, \pi / 2)$
($S(\tan) = 2 > 0$), a linear isomorphism $E \colon T_{\tan} \mathcal{M} \simeq_{\mathbb{R}}
\mathbb{R}^4$ maps `fundamentalProjCurve` at every $t \in (-\pi / 2, \pi / 2)$ to
`posSchwarzianModelCurve (2 * t)`. -/
theorem fundamentalProjCurve_tan_equiv_posSchwarzianModelCurve :
    ∃ E : LinearizedSolSpace (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) Real.tan ≃ₗ[ℝ]
        (Fin 4 → ℝ),
      ∀ t : Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
        Projectivization.mapEquiv E
            (fundamentalProjCurve (convex_Ioo _ _) isOpen_Ioo
              tan_regular_eulerLagrange4_on_Ioo.1
              tan_regular_eulerLagrange4_on_Ioo.2.1
              tan_regular_eulerLagrange4_on_Ioo.2.2.1 t) =
          posSchwarzianModelCurve (2 * t.1) := by
  let I : Set ℝ := Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)
  have h0_mem : (0 : ℝ) ∈ I := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hΦ_cd : ∀ (i : Fin 4) (t : ℝ), t ∈ I →
      ContDiffAt ℝ 4 (fun τ ↦ tanModelBasisCurve τ i) t := fun i t ht ↦ by
    have hcos : Real.cos t ≠ 0 := (Real.cos_pos_of_mem_Ioo ht).ne'
    have htan : ContDiffAt ℝ 4 Real.tan t := tan_regular_eulerLagrange4_on_Ioo.1 t ht
    fin_cases i <;> simp only [tanModelBasisCurve_def, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    · exact htan
    · fun_prop (disch := exact pow_ne_zero 2 hcos)
    · exact htan.pow 2
    · exact contDiffAt_const
  have hΦ_sol : ∀ (i : Fin 4) (t : ℝ), t ∈ I →
      SatisfiesLinearizedEL4At Real.tan (fun τ ↦ tanModelBasisCurve τ i) t := fun i t ht ↦ by
    have hcos : Real.cos t ≠ 0 := (Real.cos_pos_of_mem_Ioo ht).ne'
    fin_cases i
    · simpa [tanModelBasisCurve_def, tanLinSol_def] using
        satisfiesLinearizedEL4At_tanLinSol 1 0 0 0 hcos
    · simpa [tanModelBasisCurve_def, tanLinSol_def] using
        satisfiesLinearizedEL4At_tanLinSol 0 1 0 0 hcos
    · simpa [tanModelBasisCurve_def, tanLinSol_def] using
        satisfiesLinearizedEL4At_tanLinSol 0 0 1 0 hcos
    · simpa [tanModelBasisCurve_def, tanLinSol_def] using
        satisfiesLinearizedEL4At_tanLinSol 0 0 0 1 hcos
  have hΦ_inj : ∀ c : Fin 4 → ℝ,
      (∀ t ∈ I, ∑ i : Fin 4, c i * tanModelBasisCurve t i = 0) → c = 0 := by
    intro c hc
    let η : ℝ → ℝ := fun τ ↦
      (c 0 / 2) * Real.sin (2 * τ) + c 1 * τ +
        ((c 3 - c 2) / 2) * Real.cos (2 * τ) + (c 2 + c 3) / 2
    have hη_zero : ∀ τ ∈ I, η τ = 0 := fun τ hτ ↦ by
      have hcτ : Real.cos τ ≠ 0 := (Real.cos_pos_of_mem_Ioo hτ).ne'
      have hsum := hc τ hτ
      simp only [Fin.sum_univ_four, Fin.isValue, tanModelBasisCurve_def, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons, Real.tan_eq_sin_div_cos] at hsum
      have hmul : Real.cos τ ^ 2 *
          (c 0 * (Real.sin τ / Real.cos τ) + c 1 * (τ / Real.cos τ ^ 2) +
            c 2 * (Real.sin τ / Real.cos τ) ^ 2 + c 3 * 1) = 0 := by
        rw [hsum, mul_zero]
      have hid : η τ = Real.cos τ ^ 2 *
          (c 0 * (Real.sin τ / Real.cos τ) + c 1 * (τ / Real.cos τ ^ 2) +
            c 2 * (Real.sin τ / Real.cos τ) ^ 2 + c 3 * 1) := by
        dsimp only [η]; rw [Real.sin_two_mul, Real.cos_two_mul']
        have hsq := Real.sin_sq_add_cos_sq τ
        field_simp [hcτ]; linear_combination -(c 2 + c 3) * hsq
      exact hid.trans hmul
    obtain ⟨hj0, hj1, hj2, hj3⟩ := zero_jet3_of_eq_zero_on_open isOpen_Ioo h0_mem hη_zero
    have hsin : ∀ z : ℝ, HasDerivAt (fun τ ↦ Real.sin (2 * τ)) (2 * Real.cos (2 * z)) z :=
      fun z ↦ (((hasDerivAt_id' z).const_mul (2 : ℝ)).sin).congr_deriv (by ring)
    have hcos2 : ∀ z : ℝ, HasDerivAt (fun τ ↦ Real.cos (2 * τ)) (-2 * Real.sin (2 * z)) z :=
      fun z ↦ (((hasDerivAt_id' z).const_mul (2 : ℝ)).cos).congr_deriv (by ring)
    have hd1 : deriv η = fun τ ↦
        c 0 * Real.cos (2 * τ) + c 1 - (c 3 - c 2) * Real.sin (2 * τ) := by
      ext τ; dsimp only [η]
      exact ((((((hsin τ).const_mul (c 0 / 2)).fun_add ((hasDerivAt_id' τ).const_mul (c 1))).fun_add
        ((hcos2 τ).const_mul ((c 3 - c 2) / 2))).fun_add
        (hasDerivAt_const τ ((c 2 + c 3) / 2))).congr_deriv (by ring)).deriv
    have hd2 : iteratedDeriv 2 η = fun τ ↦
        -2 * c 0 * Real.sin (2 * τ) - 2 * (c 3 - c 2) * Real.cos (2 * τ) := by
      ext τ; rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
      exact (((((hcos2 τ).const_mul (c 0)).fun_add (hasDerivAt_const τ (c 1))).fun_sub
        ((hsin τ).const_mul (c 3 - c 2))).congr_deriv (by ring)).deriv
    have hd3 : iteratedDeriv 3 η 0 = -4 * c 0 := by
      rw [iteratedDeriv_succ, hd2]
      rw [((((hsin 0).const_mul (-2 * c 0)).fun_sub
        ((hcos2 0).const_mul (2 * (c 3 - c 2))))).deriv]; simp; ring
    have he0 : c 3 = 0 := by dsimp only [η] at hj0; simp at hj0; linarith
    have he1 : c 0 + c 1 = 0 := by rw [hd1] at hj1; simp at hj1; linarith
    have he2 : -2 * (c 3 - c 2) = 0 := by rw [hd2] at hj2; simpa using hj2
    have he3 : -4 * c 0 = 0 := hd3.symm.trans hj3
    exact fin4_eq_zero (by linarith) (by linarith) (by linarith) he0
  let e := basisSolEquiv ⟨0, h0_mem⟩ (convex_Ioo _ _) isOpen_Ioo
    tan_regular_eulerLagrange4_on_Ioo.1 tan_regular_eulerLagrange4_on_Ioo.2.1
    tan_regular_eulerLagrange4_on_Ioo.2.2.1 tanModelBasisCurve hΦ_cd hΦ_sol hΦ_inj
  refine ⟨e.symm.trans tanDualLinearEquiv, fun t ↦ ?_⟩
  rw [posSchwarzianModelCurve_def]
  refine mapEquiv_symm_trans_fundamentalProjCurve (convex_Ioo _ _) isOpen_Ioo _ _ _ e
    tanDualLinearEquiv tanModelBasisCurve t
    (fun i ↦ (hΦ_cd i t.1 t.2).of_le (by norm_num))
    (basisSolEquiv_eval ⟨0, h0_mem⟩ (convex_Ioo _ _) isOpen_Ioo _ _ _ tanModelBasisCurve
      hΦ_cd hΦ_sol hΦ_inj)
    (posSchwarzianAffineVec_ne_zero (2 * t.1))
    (isOsculatingDualVec_tanModelBasisCurve (Real.cos_pos_of_mem_Ioo t.2).ne') ?_
  ext i; fin_cases i <;> simp [tanDualLinearEquiv]

/-- At the zero-Schwarzian model solution $u = \mathrm{id}$ on $\mathbb{R}$ ($S(\mathrm{id}) = 0$),
a linear isomorphism $E \colon T_{\mathrm{id}} \mathcal{M} \simeq_{\mathbb{R}} \mathbb{R}^4$ maps
`fundamentalProjCurve` at every $t \in \mathbb{R}$ onto the affine chart
`Projectivization.rationalNormalCurve ℝ 3 (affineChartPoint t)` of the degree-$3$ rational normal
curve. -/
theorem fundamentalProjCurve_id_equiv_rationalNormalCurve :
    ∃ E : LinearizedSolSpace Set.univ id ≃ₗ[ℝ] (Fin 4 → ℝ),
      ∀ t : ℝ,
        Projectivization.mapEquiv E
            (fundamentalProjCurve convex_univ isOpen_univ
              id_regular_eulerLagrange4_on_univ.1
              id_regular_eulerLagrange4_on_univ.2.1
              id_regular_eulerLagrange4_on_univ.2.2.1 ⟨t, trivial⟩) =
          Projectivization.rationalNormalCurve ℝ 3 (affineChartPoint t) := by
  have hΦ_cd : ∀ (i : Fin 4) (t : ℝ), t ∈ (Set.univ : Set ℝ) →
      ContDiffAt ℝ 4 (fun τ ↦ idModelBasisCurve τ i) t := fun i t _ ↦ by
    fin_cases i <;> simp only [idModelBasisCurve_def, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] <;> fun_prop
  have hΦ_sol : ∀ (i : Fin 4) (t : ℝ), t ∈ (Set.univ : Set ℝ) →
      SatisfiesLinearizedEL4At id (fun τ ↦ idModelBasisCurve τ i) t := fun i t _ ↦ by
    fin_cases i
    · simpa [idModelBasisCurve_def, idLinSol_def] using
        satisfiesLinearizedEL4At_idLinSol 1 0 0 0 t
    · simpa [idModelBasisCurve_def, idLinSol_def] using
        satisfiesLinearizedEL4At_idLinSol 0 1 0 0 t
    · simpa [idModelBasisCurve_def, idLinSol_def] using
        satisfiesLinearizedEL4At_idLinSol 0 0 1 0 t
    · simpa [idModelBasisCurve_def, idLinSol_def] using
        satisfiesLinearizedEL4At_idLinSol 0 0 0 1 t
  have hΦ_inj : ∀ c : Fin 4 → ℝ,
      (∀ t ∈ (Set.univ : Set ℝ), ∑ i : Fin 4, c i * idModelBasisCurve t i = 0) → c = 0 := by
    intro c hc
    have h0 := hc 0 trivial
    have h1 := hc 1 trivial
    have hm1 := hc (-1) trivial
    have h2 := hc 2 trivial
    simp only [Fin.sum_univ_four, Fin.isValue, idModelBasisCurve_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons] at h0 h1 hm1 h2
    exact fin4_eq_zero (by linarith) (by linarith) (by linarith) (by linarith)
  let e := basisSolEquiv ⟨0, trivial⟩ convex_univ isOpen_univ
    id_regular_eulerLagrange4_on_univ.1 id_regular_eulerLagrange4_on_univ.2.1
    id_regular_eulerLagrange4_on_univ.2.2.1 idModelBasisCurve hΦ_cd hΦ_sol hΦ_inj
  refine ⟨e.symm.trans idDualLinearEquiv, fun t ↦ ?_⟩
  rw [affineChartPoint_def, Projectivization.rationalNormalCurve_mk]
  refine mapEquiv_symm_trans_fundamentalProjCurve convex_univ isOpen_univ _ _ _ e
    idDualLinearEquiv idModelBasisCurve ⟨t, trivial⟩
    (fun i ↦ (hΦ_cd i t trivial).of_le (by norm_num))
    (basisSolEquiv_eval ⟨0, trivial⟩ convex_univ isOpen_univ _ _ _ idModelBasisCurve
      hΦ_cd hΦ_sol hΦ_inj)
    (Projectivization.rationalNormalMonomials_ne_zero 3
      (fun h ↦ one_ne_zero (α := ℝ) (congrFun h 0)))
    (isOsculatingDualVec_idModelBasisCurve t) ?_
  ext i; fin_cases i <;> simp [idDualLinearEquiv, Projectivization.rationalNormalMonomials_apply]

end ModelSolutionProjectiveEquivalence

section GeneralProjectiveClassification

private lemma iteratedDeriv_id_and_const (s : ℝ) :
    deriv (fun r : ℝ ↦ r) s = 1 ∧
      iteratedDeriv 2 (fun r : ℝ ↦ r) s = 0 ∧
      iteratedDeriv 3 (fun r : ℝ ↦ r) s = 0 ∧
      iteratedDeriv 2 (fun _ : ℝ ↦ (1 : ℝ)) s = 0 ∧
      iteratedDeriv 3 (fun _ : ℝ ↦ (1 : ℝ)) s = 0 := by
  have hd2 : iteratedDeriv 2 (fun r : ℝ ↦ r) = fun _ ↦ 0 := by
    ext r; rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (fun τ : ℝ ↦ τ) = fun _ ↦ 1 by ext; exact deriv_id _, deriv_const]
  exact ⟨deriv_id s, congrFun hd2 s, by rw [iteratedDeriv_succ, hd2, deriv_const],
    by simp [iteratedDeriv_succ], by simp [iteratedDeriv_succ]⟩

private lemma scaledUnitBasis_properties {I : Set ℝ} (hI_open : IsOpen I) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    {Ψ₀ : ℝ → Fin 4 → ℝ} (hΨ₀_sm : ∀ i : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun s ↦ Ψ₀ s i))
    {σ κ ω : ℝ} (hω_ne : ω ≠ 0) (hω_sq : ω ^ 2 * σ + 2 * κ = 0)
    (hΨ₀_ode : ∀ (i : Fin 4) (s : ℝ),
      iteratedDeriv 4 (fun r ↦ Ψ₀ r i) s = σ * iteratedDeriv 2 (fun r ↦ Ψ₀ r i) s)
    (hΨ₀_inj : ∀ (s₀ : ℝ) (c : Fin 4 → ℝ),
      (∑ i : Fin 4, c i * Ψ₀ s₀ i = 0) →
      (∑ i : Fin 4, c i * deriv (fun s ↦ Ψ₀ s i) s₀ = 0) →
      (∑ i : Fin 4, c i * iteratedDeriv 2 (fun s ↦ Ψ₀ s i) s₀ = 0) →
      (∑ i : Fin 4, c i * iteratedDeriv 3 (fun s ↦ Ψ₀ s i) s₀ = 0) → c = 0) :
    (∀ i : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun τ ↦ Ψ₀ (ω * τ) i)) ∧
      (∀ (i : Fin 4) (t : ℝ),
        iteratedDeriv 4 (fun τ ↦ Ψ₀ (ω * τ) i) t +
          2 * κ * iteratedDeriv 2 (fun τ ↦ Ψ₀ (ω * τ) i) t = 0) ∧
      (∀ c : Fin 4 → ℝ, (∀ t ∈ I, ∑ i : Fin 4, c i * Ψ₀ (ω * t) i = 0) → c = 0) ∧
      (∀ (t : ℝ) (c : Fin 4 → ℝ),
        IsOsculatingDualVec Ψ₀ (ω * t) c → IsOsculatingDualVec (fun τ ↦ Ψ₀ (ω * τ)) t c) := by
  have hsm : ∀ i : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun τ ↦ Ψ₀ (ω * τ) i) := fun i ↦
    (hΨ₀_sm i).comp (by fun_prop)
  have hcomp : ∀ (n : ℕ) (i : Fin 4) (t : ℝ),
      iteratedDeriv n (fun τ ↦ Ψ₀ (ω * τ) i) t =
        ω ^ n * iteratedDeriv n (fun s ↦ Ψ₀ s i) (ω * t) := fun n i t ↦
    congrFun (iteratedDeriv_comp_const_mul ((hΨ₀_sm i).of_le (by simp)) ω) t
  have hcomp1 : ∀ (i : Fin 4) (t : ℝ),
      deriv (fun τ ↦ Ψ₀ (ω * τ) i) t = ω * deriv (fun s ↦ Ψ₀ s i) (ω * t) := fun i t ↦ by
    simpa [iteratedDeriv_one] using hcomp 1 i t
  refine ⟨hsm, fun i t ↦ ?_, fun c hc ↦ ?_, fun t c hosc ↦ ?_⟩
  · rw [hcomp 4 i t, hcomp 2 i t, hΨ₀_ode i (ω * t)]
    linear_combination (ω ^ 2 * iteratedDeriv 2 (fun s ↦ Ψ₀ s i) (ω * t)) * hω_sq
  · obtain ⟨hj0, hj1, hj2, hj3⟩ := sum_mul_jet3_eq_zero_of_eq_zero_on_open hI_open ht₀
      (fun i ↦ (hsm i).contDiffAt.of_le (by simp)) hc
    simp only [hcomp1] at hj1
    simp only [hcomp 2] at hj2
    simp only [hcomp 3] at hj3
    have hs1 : ∑ i : Fin 4, c i * deriv (fun s ↦ Ψ₀ s i) (ω * t₀) = 0 :=
      (mul_eq_zero.mp (show ω * ∑ i : Fin 4, c i * deriv (fun s ↦ Ψ₀ s i) (ω * t₀) = 0 by
        rw [Finset.mul_sum]; convert hj1 using 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
      ).resolve_left hω_ne
    have hs2 : ∑ i : Fin 4, c i * iteratedDeriv 2 (fun s ↦ Ψ₀ s i) (ω * t₀) = 0 :=
      (mul_eq_zero.mp
        (show ω ^ 2 * ∑ i : Fin 4, c i * iteratedDeriv 2 (fun s ↦ Ψ₀ s i) (ω * t₀) = 0 by
          rw [Finset.mul_sum]; convert hj2 using 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
      ).resolve_left (pow_ne_zero 2 hω_ne)
    have hs3 : ∑ i : Fin 4, c i * iteratedDeriv 3 (fun s ↦ Ψ₀ s i) (ω * t₀) = 0 :=
      (mul_eq_zero.mp
        (show ω ^ 3 * ∑ i : Fin 4, c i * iteratedDeriv 3 (fun s ↦ Ψ₀ s i) (ω * t₀) = 0 by
          rw [Finset.mul_sum]; convert hj3 using 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
      ).resolve_left (pow_ne_zero 3 hω_ne)
    exact hΨ₀_inj (ω * t₀) c hj0 hs1 hs2 hs3
  · obtain ⟨hc, ho0, ho1, ho2⟩ := isOsculatingDualVec_iff.mp hosc
    rw [isOsculatingDualVec_iff]
    refine ⟨hc, ho0, ?_, ?_⟩
    · simp only [hcomp1]
      calc ∑ i : Fin 4, c i * (ω * deriv (fun s ↦ Ψ₀ s i) (ω * t))
        _ = ω * ∑ i : Fin 4, c i * deriv (fun s ↦ Ψ₀ s i) (ω * t) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = 0 := by rw [ho1, mul_zero]
    · simp only [hcomp 2]
      calc ∑ i : Fin 4, c i * (ω ^ 2 * iteratedDeriv 2 (fun s ↦ Ψ₀ s i) (ω * t))
        _ = ω ^ 2 * ∑ i : Fin 4, c i * iteratedDeriv 2 (fun s ↦ Ψ₀ s i) (ω * t) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = 0 := by rw [ho2, mul_zero]

private noncomputable def negUnitBasis (s : ℝ) : Fin 4 → ℝ :=
  ![1, s, Real.exp s, Real.exp (-s)]

private noncomputable def posUnitBasis (s : ℝ) : Fin 4 → ℝ :=
  ![1, s, Real.cos s, Real.sin s]

private noncomputable def gaugeSolEquiv {I : Set ℝ} (hI_ne : I.Nonempty) (hI_conv : Convex ℝ I)
    (hI_open : IsOpen I) {u : ℝ → ℝ} (hu : ∀ t ∈ I, ContDiffAt ℝ 4 u t)
    (hp : ∀ t ∈ I, deriv u t ≠ 0) (hel : ∀ t ∈ I, SatisfiesEulerLagrange4At u t)
    {κ : ℝ} (hS : ∀ t ∈ I, Dynamics.schwarzian u t = κ)
    (Ψ : ℝ → Fin 4 → ℝ) (hΨ_sm : ∀ i : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun τ ↦ Ψ τ i))
    (hΨ_ode : ∀ (i : Fin 4) (t : ℝ),
      iteratedDeriv 4 (fun τ ↦ Ψ τ i) t + 2 * κ * iteratedDeriv 2 (fun τ ↦ Ψ τ i) t = 0)
    (hΨ_inj : ∀ c : Fin 4 → ℝ, (∀ t ∈ I, ∑ i : Fin 4, c i * Ψ t i = 0) → c = 0) :
    (Fin 4 → ℝ) ≃ₗ[ℝ] LinearizedSolSpace I u := by
  have hu_top := contDiffAt_top_of_satisfiesEulerLagrange4 hI_ne hI_conv hI_open hu hp hel
  refine basisSolEquiv hI_ne hI_conv hI_open hu hp hel (fun τ i ↦ deriv u τ * Ψ τ i)
    (fun i t ht ↦ ?_) (fun i t ht ↦ ?_) (fun c hc ↦ ?_)
  · exact (((hu_top t ht).of_le (by simp : (5 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).derivWithin
      (m := 4) (by norm_num)).mul ((hΨ_sm i).contDiffAt.of_le (by simp))
  · rw [satisfiesLinearizedEL4At_mul_deriv_iff hI_conv hI_open ht hu hp hel
      ((hΨ_sm i).contDiffAt.of_le (by simp)), hS t ht]
    exact hΨ_ode i t
  · refine hΨ_inj c fun t ht ↦ (mul_eq_zero.mp ?_).resolve_left (hp t ht)
    rw [Finset.mul_sum]
    convert hc t ht using 1
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Negative-Schwarzian projective tangent curve classification**: for any $C^4$ regular
solution $u$ of the fourth-order Euler–Lagrange equation on an open convex set $I \subseteq
\mathbb{R}$ with $S(u)(t_0) < 0$ at some $t_0 \in I$, there exist $\omega > 0$ and a linear
isomorphism $E \colon T_u \mathcal{M} \simeq_{\mathbb{R}} \mathbb{R}^4$ sending
`fundamentalProjCurve` at every $t \in I$ to `negSchwarzianModelCurve (ω * t)`. -/
theorem fundamentalProjCurve_equiv_of_schwarzian_neg {I : Set ℝ} (hI_conv : Convex ℝ I)
    (hI_open : IsOpen I) {u : ℝ → ℝ} (hu : ∀ t ∈ I, ContDiffAt ℝ 4 u t)
    (hp : ∀ t ∈ I, deriv u t ≠ 0) (hel : ∀ t ∈ I, SatisfiesEulerLagrange4At u t)
    (hS_neg : ∃ t ∈ I, Dynamics.schwarzian u t < 0) :
    ∃ ω > 0, ∃ E : LinearizedSolSpace I u ≃ₗ[ℝ] (Fin 4 → ℝ),
      ∀ t : I, Projectivization.mapEquiv E (fundamentalProjCurve hI_conv hI_open hu hp hel t) =
        negSchwarzianModelCurve (ω * t.1) := by
  obtain ⟨t₀, ht₀, hκ⟩ := hS_neg
  set κ := Dynamics.schwarzian u t₀
  set ω := Real.sqrt (-2 * κ)
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr (by linarith)
  have hS_const : ∀ t ∈ I, Dynamics.schwarzian u t = κ := fun t ht ↦
    schwarzian_is_first_integral hI_conv hI_open hu hp hel t ht t₀ ht₀
  have hΨ₀_sm : ∀ i : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun s ↦ negUnitBasis s i) := fun i ↦ by
    fin_cases i <;> simp only [negUnitBasis, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] <;> fun_prop
  have hexp_neg : ∀ n s,
      iteratedDeriv n (fun r : ℝ ↦ Real.exp (-r)) s = (-1 : ℝ) ^ n * Real.exp (-s) := fun n s ↦ by
    rw [show (fun r : ℝ ↦ Real.exp (-r)) = fun r : ℝ ↦ Real.exp ((-1 : ℝ) * r) by ext; simp]
    have h := congrFun (iteratedDeriv_comp_const_mul (n := n) Real.contDiff_exp (-1 : ℝ)) s
    simpa [iteratedDeriv_eq_iterate, Real.iter_deriv_exp] using h
  obtain ⟨hΨ_sm, hΨ_ode, hΨ_inj, hΨ_osc_scale⟩ := scaledUnitBasis_properties hI_open ht₀ hΨ₀_sm
    hω_pos.ne' (σ := 1) (by rw [Real.sq_sqrt (by linarith)]; ring)
    (fun i s ↦ by
      fin_cases i <;> simp only [negUnitBasis, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      · simp [iteratedDeriv_succ]
      · simp [iteratedDeriv_succ, show deriv (fun r : ℝ ↦ r) = fun _ ↦ 1 by ext; exact deriv_id _]
      · simp [iteratedDeriv_eq_iterate, Real.iter_deriv_exp]
      · rw [hexp_neg 4 s, hexp_neg 2 s]; ring)
    (fun s₀ c hj0 hj1 hj2 hj3 ↦ by
      obtain ⟨hd1_id, hd2_id, hd3_id, hd2_one, hd3_one⟩ := iteratedDeriv_id_and_const s₀
      simp only [Fin.sum_univ_four, Fin.isValue, negUnitBasis, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons, deriv_const, hd1_id, Real.deriv_exp,
        show deriv (fun s : ℝ ↦ Real.exp (-s)) s₀ = -Real.exp (-s₀) by simpa using hexp_neg 1 s₀,
        hd2_one, hd3_one, hd2_id, hd3_id,
        show iteratedDeriv 2 Real.exp s₀ = Real.exp s₀ by
          rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp],
        show iteratedDeriv 3 Real.exp s₀ = Real.exp s₀ by
          rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp],
        hexp_neg 2 s₀, hexp_neg 3 s₀] at hj0 hj1 hj2 hj3
      have hc2 : c 2 = 0 := (mul_eq_zero.mp (show c 2 * Real.exp s₀ = 0 by linarith)).resolve_right
        (Real.exp_ne_zero _)
      have hc3 : c 3 = 0 := (mul_eq_zero.mp (show c 3 * Real.exp (-s₀) = 0 by linarith)
        ).resolve_right (Real.exp_ne_zero _)
      rw [hc2, hc3] at hj0 hj1
      have hc1 : c 1 = 0 := by linarith
      rw [hc1] at hj0
      exact fin4_eq_zero (by linarith) hc1 hc2 hc3)
  let e := gaugeSolEquiv ⟨t₀, ht₀⟩ hI_conv hI_open hu hp hel hS_const
    (fun τ ↦ negUnitBasis (ω * τ)) hΨ_sm hΨ_ode hΨ_inj
  refine ⟨ω, hω_pos, e.symm.trans expDualLinearEquiv, fun t ↦ ?_⟩
  have hmul_exp : (fun s i ↦ deriv Real.exp s * negUnitBasis s i) = expModelBasisCurve := by
    ext s i; fin_cases i <;> simp only [negUnitBasis, expModelBasisCurve_def, Real.deriv_exp,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons]
    · exact mul_one _
    · exact mul_comm _ _
    · rw [← Real.exp_add]; congr 1; ring
    · rw [← Real.exp_add]; simp
  have hosc_unit : IsOsculatingDualVec negUnitBasis (ω * t.1)
      ![2 * (ω * t.1), -2, Real.exp (-(ω * t.1)), -Real.exp (ω * t.1)] := by
    refine (isOsculatingDualVec_mul_deriv_iff (u := Real.exp) Real.contDiff_exp.contDiffAt
      (by rw [Real.deriv_exp]; exact Real.exp_ne_zero _)
      (fun i ↦ (hΨ₀_sm i).contDiffAt.of_le (by simp)) _).mp ?_
    rw [hmul_exp]
    exact isOsculatingDualVec_expModelBasisCurve (ω * t.1)
  have hu3 : ContDiffAt ℝ 3 u t.1 := (hu t.1 t.2).of_le (by norm_num)
  have hosc := (isOsculatingDualVec_mul_deriv_iff hu3 (hp t.1 t.2)
    (fun i ↦ (hΨ_sm i).contDiffAt.of_le (by simp)) _).mpr (hΨ_osc_scale t.1 _ hosc_unit)
  rw [negSchwarzianModelCurve_def]
  refine mapEquiv_symm_trans_fundamentalProjCurve hI_conv hI_open hu hp hel e expDualLinearEquiv
    (fun τ i ↦ deriv u τ * negUnitBasis (ω * τ) i) t
    (fun i ↦ (hu3.derivWithin (m := 2) (by norm_num)).mul ((hΨ_sm i).contDiffAt.of_le (by simp)))
    (fun c x ↦ by simp [e, gaugeSolEquiv, basisSolEquiv])
    (negSchwarzianAffineVec_ne_zero (ω * t.1)) hosc ?_
  ext i; fin_cases i <;> simp [expDualLinearEquiv]

/-- **Positive-Schwarzian projective tangent curve classification**: for any $C^4$ regular
solution $u$ of the fourth-order Euler–Lagrange equation on an open convex set $I \subseteq
\mathbb{R}$ with $0 < S(u)(t_0)$ at some $t_0 \in I$, there exist $\omega > 0$ and a linear
isomorphism $E \colon T_u \mathcal{M} \simeq_{\mathbb{R}} \mathbb{R}^4$ sending
`fundamentalProjCurve` at every $t \in I$ to `posSchwarzianModelCurve (ω * t)`. -/
theorem fundamentalProjCurve_equiv_of_schwarzian_pos {I : Set ℝ} (hI_conv : Convex ℝ I)
    (hI_open : IsOpen I) {u : ℝ → ℝ} (hu : ∀ t ∈ I, ContDiffAt ℝ 4 u t)
    (hp : ∀ t ∈ I, deriv u t ≠ 0) (hel : ∀ t ∈ I, SatisfiesEulerLagrange4At u t)
    (hS_pos : ∃ t ∈ I, 0 < Dynamics.schwarzian u t) :
    ∃ ω > 0, ∃ E : LinearizedSolSpace I u ≃ₗ[ℝ] (Fin 4 → ℝ),
      ∀ t : I, Projectivization.mapEquiv E (fundamentalProjCurve hI_conv hI_open hu hp hel t) =
        posSchwarzianModelCurve (ω * t.1) := by
  obtain ⟨t₀, ht₀, hκ⟩ := hS_pos
  set κ := Dynamics.schwarzian u t₀
  set ω := Real.sqrt (2 * κ)
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr (by linarith)
  have hS_const : ∀ t ∈ I, Dynamics.schwarzian u t = κ := fun t ht ↦
    schwarzian_is_first_integral hI_conv hI_open hu hp hel t ht t₀ ht₀
  have hΨ₀_sm : ∀ i : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun s ↦ posUnitBasis s i) := fun i ↦ by
    fin_cases i <;> simp only [posUnitBasis, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] <;> fun_prop
  have hd2_cos : iteratedDeriv 2 Real.cos = -Real.cos := by
    simp [Real.iteratedDeriv_even_cos 1]
  have hd2_sin : iteratedDeriv 2 Real.sin = -Real.sin := by
    simp [Real.iteratedDeriv_even_sin 1]
  obtain ⟨hΨ_sm, hΨ_ode, hΨ_inj, hΨ_osc_scale⟩ := scaledUnitBasis_properties hI_open ht₀ hΨ₀_sm
    hω_pos.ne' (σ := -1) (by rw [Real.sq_sqrt (by linarith)]; ring)
    (fun i s ↦ by
      fin_cases i <;> simp only [posUnitBasis, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      · simp [iteratedDeriv_succ]
      · simp [iteratedDeriv_succ, show deriv (fun r : ℝ ↦ r) = fun _ ↦ 1 by ext; exact deriv_id _]
      · have h4 : iteratedDeriv 4 Real.cos = Real.cos := by
          simp [Real.iteratedDeriv_even_cos 2]
        rw [h4, hd2_cos]; simp
      · have h4 : iteratedDeriv 4 Real.sin = Real.sin := by
          simp [Real.iteratedDeriv_even_sin 2]
        rw [h4, hd2_sin]; simp)
    (fun s₀ c hj0 hj1 hj2 hj3 ↦ by
      obtain ⟨hd1_id, hd2_id, hd3_id, hd2_one, hd3_one⟩ := iteratedDeriv_id_and_const s₀
      have hd3_cos : iteratedDeriv 3 Real.cos s₀ = Real.sin s₀ := by
        rw [show (3 : ℕ) = 2 + 1 from rfl, Real.iteratedDeriv_add_one_cos 2, hd2_sin]; simp
      have hd3_sin : iteratedDeriv 3 Real.sin s₀ = -Real.cos s₀ := by
        rw [show (3 : ℕ) = 2 + 1 from rfl, Real.iteratedDeriv_add_one_sin 2, hd2_cos]; simp
      simp only [Fin.sum_univ_four, Fin.isValue, posUnitBasis, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons, deriv_const, hd1_id, Real.deriv_cos, Real.deriv_sin,
        hd2_one, hd3_one, hd2_id, hd3_id, hd2_cos, hd2_sin, hd3_cos, hd3_sin,
        Pi.neg_apply] at hj0 hj1 hj2 hj3
      have hsq := Real.sin_sq_add_cos_sq s₀
      have hc2 : c 2 = 0 := by
        linear_combination -Real.cos s₀ * hj2 + Real.sin s₀ * hj3 - c 2 * hsq
      have hc3 : c 3 = 0 := by
        linear_combination -Real.sin s₀ * hj2 - Real.cos s₀ * hj3 - c 3 * hsq
      rw [hc2, hc3] at hj0 hj1
      have hc1 : c 1 = 0 := by linarith
      rw [hc1] at hj0
      exact fin4_eq_zero (by linarith) hc1 hc2 hc3)
  let e := gaugeSolEquiv ⟨t₀, ht₀⟩ hI_conv hI_open hu hp hel hS_const
    (fun τ ↦ posUnitBasis (ω * τ)) hΨ_sm hΨ_ode hΨ_inj
  refine ⟨ω, hω_pos, e.symm.trans posGaugeDualLinearEquiv, fun t ↦ ?_⟩
  let s := ω * t.1
  have hosc_unit : IsOsculatingDualVec posUnitBasis s ![-s, 1, Real.sin s, -Real.cos s] := by
    have hc_ne : (![-s, 1, Real.sin s, -Real.cos s] : Fin 4 → ℝ) ≠ 0 := by
      intro h; have := congrFun h 1; norm_num at this
    obtain ⟨hd1_id, hd2_id, _, hd2_one, _⟩ := iteratedDeriv_id_and_const s
    have hsq := Real.sin_sq_add_cos_sq s
    rw [isOsculatingDualVec_iff]
    refine ⟨hc_ne, ?_, ?_, ?_⟩
    · simp only [Fin.sum_univ_four, Fin.isValue, posUnitBasis, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons]; ring
    · simp only [Fin.sum_univ_four, Fin.isValue, posUnitBasis, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons, deriv_const, hd1_id, Real.deriv_cos, Real.deriv_sin]
      linear_combination -hsq
    · simp only [Fin.sum_univ_four, Fin.isValue, posUnitBasis, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons, hd2_one, hd2_id, hd2_cos, hd2_sin, Pi.neg_apply]; ring
  have hu3 : ContDiffAt ℝ 3 u t.1 := (hu t.1 t.2).of_le (by norm_num)
  have hosc := (isOsculatingDualVec_mul_deriv_iff hu3 (hp t.1 t.2)
    (fun i ↦ (hΨ_sm i).contDiffAt.of_le (by simp)) _).mpr (hΨ_osc_scale t.1 _ hosc_unit)
  rw [posSchwarzianModelCurve_def]
  refine mapEquiv_symm_trans_fundamentalProjCurve hI_conv hI_open hu hp hel e
    posGaugeDualLinearEquiv (fun τ i ↦ deriv u τ * posUnitBasis (ω * τ) i) t
    (fun i ↦ (hu3.derivWithin (m := 2) (by norm_num)).mul ((hΨ_sm i).contDiffAt.of_le (by simp)))
    (fun c x ↦ by simp [e, gaugeSolEquiv, basisSolEquiv])
    (posSchwarzianAffineVec_ne_zero s) hosc ?_
  ext i; fin_cases i <;> simp [posGaugeDualLinearEquiv, s]

/-- **Zero-Schwarzian projective tangent curve classification**: for any $C^4$ regular solution
$u$ of the fourth-order Euler–Lagrange equation on an open convex set $I \subseteq \mathbb{R}$
with $S(u)(t_0) = 0$ at some $t_0 \in I$, there exists a linear isomorphism
$E \colon T_u \mathcal{M} \simeq_{\mathbb{R}} \mathbb{R}^4$ sending `fundamentalProjCurve` at
every $t \in I$ to `Projectivization.rationalNormalCurve ℝ 3 (affineChartPoint t)`, and
`fundamentalProjCurve` is in $4$-general position. -/
theorem fundamentalProjCurve_equiv_of_schwarzian_eq_zero {I : Set ℝ} (hI_conv : Convex ℝ I)
    (hI_open : IsOpen I) {u : ℝ → ℝ} (hu : ∀ t ∈ I, ContDiffAt ℝ 4 u t)
    (hp : ∀ t ∈ I, deriv u t ≠ 0) (hel : ∀ t ∈ I, SatisfiesEulerLagrange4At u t)
    (hS_zero : ∃ t ∈ I, Dynamics.schwarzian u t = 0) :
    ∃ E : LinearizedSolSpace I u ≃ₗ[ℝ] (Fin 4 → ℝ),
      (∀ t : I, Projectivization.mapEquiv E (fundamentalProjCurve hI_conv hI_open hu hp hel t) =
        Projectivization.rationalNormalCurve ℝ 3 (affineChartPoint t.1)) ∧
      Projectivization.InGeneralPosition 4 (fundamentalProjCurve hI_conv hI_open hu hp hel) := by
  obtain ⟨t₀, ht₀, hκ⟩ := hS_zero
  have hS_const : ∀ t ∈ I, Dynamics.schwarzian u t = 0 := fun t ht ↦
    (schwarzian_is_first_integral hI_conv hI_open hu hp hel t ht t₀ ht₀).trans hκ
  have hΨ_sm : ∀ i : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun τ ↦ idModelBasisCurve τ i) := fun i ↦ by
    fin_cases i <;> simp only [idModelBasisCurve_def, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] <;> fun_prop
  have hΨ_ode : ∀ (i : Fin 4) (t : ℝ),
      iteratedDeriv 4 (fun τ ↦ idModelBasisCurve τ i) t +
        2 * (0 : ℝ) * iteratedDeriv 2 (fun τ ↦ idModelBasisCurve τ i) t = 0 := fun i t ↦ by
    simp only [mul_zero, zero_mul, add_zero, ← satisfiesLinearizedEL4At_id_iff]
    fin_cases i
    · simpa [idModelBasisCurve_def, idLinSol_def] using satisfiesLinearizedEL4At_idLinSol 1 0 0 0 t
    · simpa [idModelBasisCurve_def, idLinSol_def] using satisfiesLinearizedEL4At_idLinSol 0 1 0 0 t
    · simpa [idModelBasisCurve_def, idLinSol_def] using satisfiesLinearizedEL4At_idLinSol 0 0 1 0 t
    · simpa [idModelBasisCurve_def, idLinSol_def] using satisfiesLinearizedEL4At_idLinSol 0 0 0 1 t
  have hΨ_inj : ∀ c : Fin 4 → ℝ,
      (∀ t ∈ I, ∑ i : Fin 4, c i * idModelBasisCurve t i = 0) → c = 0 := by
    intro c hc
    let η : ℝ → ℝ := idLinSol (c 0) (c 1) (c 2) (c 3)
    have hη_eq : ∀ τ, η τ = ∑ i : Fin 4, c i * idModelBasisCurve τ i := fun τ ↦ by
      simp only [η, idLinSol_apply, Fin.sum_univ_four, Fin.isValue, idModelBasisCurve_def,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]; ring
    obtain ⟨hj0, hj1, hj2, hj3⟩ := zero_jet3_of_eq_zero_on_open hI_open ht₀
      (fun τ hτ ↦ (hη_eq τ).trans (hc τ hτ))
    have hd1 : deriv η = fun τ ↦ 3 * c 0 * τ ^ 2 + 2 * c 1 * τ + c 2 := by
      ext τ; dsimp only [η]; rw [idLinSol_def]
      exact ((((((hasDerivAt_pow 3 τ).const_mul (c 0)).fun_add
        ((hasDerivAt_pow 2 τ).const_mul (c 1))).fun_add
        ((hasDerivAt_id' τ).const_mul (c 2))).fun_add
        (hasDerivAt_const τ (c 3))).congr_deriv (by ring)).deriv
    have hd2 : iteratedDeriv 2 η = fun τ ↦ 6 * c 0 * τ + 2 * c 1 := by
      ext τ; rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
      exact ((((((hasDerivAt_pow 2 τ).const_mul (3 * c 0)).fun_add
        ((hasDerivAt_id' τ).const_mul (2 * c 1))).fun_add
        (hasDerivAt_const τ (c 2)))).congr_deriv (by ring)).deriv
    have hd3 : iteratedDeriv 3 η t₀ = 6 * c 0 := by
      rw [iteratedDeriv_succ, hd2]
      exact ((((hasDerivAt_id' t₀).const_mul (6 * c 0)).fun_add
        (hasDerivAt_const t₀ (2 * c 1))).congr_deriv (by ring)).deriv
    have hc0 : c 0 = 0 := by linarith [hd3.symm.trans hj3]
    have hc1 : c 1 = 0 := by rw [hd2, hc0] at hj2; linarith
    have hc2 : c 2 = 0 := by rw [hd1, hc0, hc1] at hj1; linarith
    have hc3 : c 3 = 0 := by
      dsimp only [η] at hj0; rw [idLinSol_apply, hc0, hc1, hc2] at hj0; linarith
    exact fin4_eq_zero hc0 hc1 hc2 hc3
  let e := gaugeSolEquiv ⟨t₀, ht₀⟩ hI_conv hI_open hu hp hel hS_const
    idModelBasisCurve hΨ_sm hΨ_ode hΨ_inj
  let E : LinearizedSolSpace I u ≃ₗ[ℝ] (Fin 4 → ℝ) := e.symm.trans idDualLinearEquiv
  have hpt : ∀ t : I, Projectivization.mapEquiv E
      (fundamentalProjCurve hI_conv hI_open hu hp hel t) =
        Projectivization.rationalNormalCurve ℝ 3 (affineChartPoint t.1) := fun t ↦ by
    have hu3 : ContDiffAt ℝ 3 u t.1 := (hu t.1 t.2).of_le (by norm_num)
    have hosc := (isOsculatingDualVec_mul_deriv_iff hu3 (hp t.1 t.2)
      (fun i ↦ (hΨ_sm i).contDiffAt.of_le (by simp)) _).mpr
        (isOsculatingDualVec_idModelBasisCurve t.1)
    rw [affineChartPoint_def, Projectivization.rationalNormalCurve_mk]
    refine mapEquiv_symm_trans_fundamentalProjCurve hI_conv hI_open hu hp hel e idDualLinearEquiv
      (fun τ i ↦ deriv u τ * idModelBasisCurve τ i) t
      (fun i ↦ (hu3.derivWithin (m := 2) (by norm_num)).mul ((hΨ_sm i).contDiffAt.of_le (by simp)))
      (fun c x ↦ by simp [e, gaugeSolEquiv, basisSolEquiv])
      (Projectivization.rationalNormalMonomials_ne_zero 3
        (fun h ↦ one_ne_zero (α := ℝ) (congrFun h 0))) hosc ?_
    ext i; fin_cases i <;> simp [idDualLinearEquiv, Projectivization.rationalNormalMonomials_apply]
  refine ⟨E, hpt, ?_⟩
  rw [← Projectivization.inGeneralPosition_mapEquiv_comp_iff E]
  have hcomp : Projectivization.mapEquiv E ∘ fundamentalProjCurve hI_conv hI_open hu hp hel =
      Projectivization.rationalNormalCurve ℝ 3 ∘ (fun t : I ↦ affineChartPoint t.1) := by
    ext t; exact hpt t
  rw [hcomp]
  exact inGeneralPosition_four_rationalNormalCurve_comp
    (affineChartPoint_injective.comp Subtype.val_injective)

/-- **Generalized Wünschmann invariants and projective tangent curve classification**: along any
$C^4$ regular solution $u$ of the fourth-order Euler–Lagrange equation on an open convex set
$I \subseteq \mathbb{R}$, the generalized Wünschmann invariants satisfy $W_1 = 0$ and
$W_0 = -\frac{36}{100} S(u)^2$, and the canonical curve `fundamentalProjCurve` in
$\mathbb{P}(T_u \mathcal{M})$ is projectively equivalent to `negSchwarzianModelCurve` when
$S(u) < 0$, to `posSchwarzianModelCurve` when $S(u) > 0$, and to the degree-$3$ rational normal
curve `Projectivization.rationalNormalCurve ℝ 3` when $S(u) = 0$. -/
theorem wunschmann_and_projective_tangent_curves_classification {I : Set ℝ}
    (hI_conv : Convex ℝ I) (hI_open : IsOpen I) {u : ℝ → ℝ}
    (hu : ∀ t ∈ I, ContDiffAt ℝ 4 u t) (hp : ∀ t ∈ I, deriv u t ≠ 0)
    (hel : ∀ t ∈ I, SatisfiesEulerLagrange4At u t) :
    (∀ t ∈ I, wunschmannW1 eulerLagrangeJetRHS (jet3Prolong u t) = 0) ∧
      (∀ t ∈ I, wunschmannW0 eulerLagrangeJetRHS (jet3Prolong u t) =
        -(36 / 100 : ℝ) * Dynamics.schwarzian u t ^ 2) ∧
      ((∃ t ∈ I, Dynamics.schwarzian u t < 0) →
        ∃ ω > 0, ∃ E : LinearizedSolSpace I u ≃ₗ[ℝ] (Fin 4 → ℝ),
          ∀ t : I, Projectivization.mapEquiv E
            (fundamentalProjCurve hI_conv hI_open hu hp hel t) =
              negSchwarzianModelCurve (ω * t.1)) ∧
      ((∃ t ∈ I, 0 < Dynamics.schwarzian u t) →
        ∃ ω > 0, ∃ E : LinearizedSolSpace I u ≃ₗ[ℝ] (Fin 4 → ℝ),
          ∀ t : I, Projectivization.mapEquiv E
            (fundamentalProjCurve hI_conv hI_open hu hp hel t) =
              posSchwarzianModelCurve (ω * t.1)) ∧
      ((∃ t ∈ I, Dynamics.schwarzian u t = 0) →
        ∃ E : LinearizedSolSpace I u ≃ₗ[ℝ] (Fin 4 → ℝ),
          (∀ t : I, Projectivization.mapEquiv E
            (fundamentalProjCurve hI_conv hI_open hu hp hel t) =
              Projectivization.rationalNormalCurve ℝ 3 (affineChartPoint t.1)) ∧
          Projectivization.InGeneralPosition 4
            (fundamentalProjCurve hI_conv hI_open hu hp hel)) :=
  ⟨fun t ht ↦ wunschmannW1_prolong_eulerLagrange (hp t ht),
    fun t ht ↦ wunschmannW0_prolong_eulerLagrange (hp t ht),
    fundamentalProjCurve_equiv_of_schwarzian_neg hI_conv hI_open hu hp hel,
    fundamentalProjCurve_equiv_of_schwarzian_pos hI_conv hI_open hu hp hel,
    fundamentalProjCurve_equiv_of_schwarzian_eq_zero hI_conv hI_open hu hp hel⟩

/-- **Projective tangent curve trichotomy**: on any nonempty open convex set
$I \subseteq \mathbb{R}$, every $C^4$ regular solution $u$ of the fourth-order Euler–Lagrange
equation falls into one of the three constant-Schwarzian projective curve classes (`S < 0`,
`S > 0`, or `S = 0`). -/
theorem projective_tangent_curve_trichotomy {I : Set ℝ} (hI_ne : I.Nonempty)
    (hI_conv : Convex ℝ I) (hI_open : IsOpen I) {u : ℝ → ℝ}
    (hu : ∀ t ∈ I, ContDiffAt ℝ 4 u t) (hp : ∀ t ∈ I, deriv u t ≠ 0)
    (hel : ∀ t ∈ I, SatisfiesEulerLagrange4At u t) :
    ((∀ t ∈ I, Dynamics.schwarzian u t < 0) ∧
        ∃ ω > 0, ∃ E : LinearizedSolSpace I u ≃ₗ[ℝ] (Fin 4 → ℝ),
          ∀ t : I, Projectivization.mapEquiv E
            (fundamentalProjCurve hI_conv hI_open hu hp hel t) =
              negSchwarzianModelCurve (ω * t.1)) ∨
      ((∀ t ∈ I, 0 < Dynamics.schwarzian u t) ∧
        ∃ ω > 0, ∃ E : LinearizedSolSpace I u ≃ₗ[ℝ] (Fin 4 → ℝ),
          ∀ t : I, Projectivization.mapEquiv E
            (fundamentalProjCurve hI_conv hI_open hu hp hel t) =
              posSchwarzianModelCurve (ω * t.1)) ∨
      ((∀ t ∈ I, Dynamics.schwarzian u t = 0) ∧
        ∃ E : LinearizedSolSpace I u ≃ₗ[ℝ] (Fin 4 → ℝ),
          (∀ t : I, Projectivization.mapEquiv E
            (fundamentalProjCurve hI_conv hI_open hu hp hel t) =
              Projectivization.rationalNormalCurve ℝ 3 (affineChartPoint t.1)) ∧
          Projectivization.InGeneralPosition 4
            (fundamentalProjCurve hI_conv hI_open hu hp hel)) := by
  obtain ⟨t₀, ht₀⟩ := hI_ne
  have hS_const : ∀ t ∈ I, Dynamics.schwarzian u t = Dynamics.schwarzian u t₀ := fun t ht ↦
    schwarzian_is_first_integral hI_conv hI_open hu hp hel t ht t₀ ht₀
  rcases lt_trichotomy (Dynamics.schwarzian u t₀) 0 with hneg | hzero | hpos
  · exact Or.inl ⟨fun t ht ↦ (hS_const t ht).symm ▸ hneg,
      fundamentalProjCurve_equiv_of_schwarzian_neg hI_conv hI_open hu hp hel ⟨t₀, ht₀, hneg⟩⟩
  · exact Or.inr (Or.inr ⟨fun t ht ↦ (hS_const t ht).trans hzero,
      fundamentalProjCurve_equiv_of_schwarzian_eq_zero hI_conv hI_open hu hp hel
        ⟨t₀, ht₀, hzero⟩⟩)
  · exact Or.inr (Or.inl ⟨fun t ht ↦ (hS_const t ht).symm ▸ hpos,
      fundamentalProjCurve_equiv_of_schwarzian_pos hI_conv hI_open hu hp hel ⟨t₀, ht₀, hpos⟩⟩)

end GeneralProjectiveClassification

section PartialQCounterexample

/-- The projective curve $t \mapsto \mathbb{P}(\pi_*(\mathrm{span}(\partial_q|_{j^3 u(t)})))$ in
$\mathbb{P}(T_u \mathcal{M})$ generated by the second-derivative coordinate vector $\partial_q$. -/
noncomputable def partialQProjCurve {I : Set ℝ} (hI_conv : Convex ℝ I) (hI_open : IsOpen I)
    {u : ℝ → ℝ} (hu : ∀ t ∈ I, ContDiffAt ℝ 4 u t) (hp : ∀ t ∈ I, deriv u t ≠ 0)
    (hel : ∀ t ∈ I, SatisfiesEulerLagrange4At u t) (t : I) :
    ℙ ℝ (LinearizedSolSpace I u) :=
  Projectivization.mk ℝ (quotientTangentProj hI_conv hI_open hu hp hel t jetVecQ)
    (quotientTangentProj_jetVecQ_ne_zero hI_conv hI_open hu hp hel t)

/-- Defining formula for `partialQProjCurve`. -/
theorem partialQProjCurve_def {I : Set ℝ} (hI_conv : Convex ℝ I) (hI_open : IsOpen I)
    {u : ℝ → ℝ} (hu : ∀ t ∈ I, ContDiffAt ℝ 4 u t) (hp : ∀ t ∈ I, deriv u t ≠ 0)
    (hel : ∀ t ∈ I, SatisfiesEulerLagrange4At u t) (t : I) :
    partialQProjCurve hI_conv hI_open hu hp hel t =
      Projectivization.mk ℝ (quotientTangentProj hI_conv hI_open hu hp hel t jetVecQ)
        (quotientTangentProj_jetVecQ_ne_zero hI_conv hI_open hu hp hel t) := by rfl

/-- The $1$-dimensional subspace represented by `partialQProjCurve` at $t$ equals
$\pi_*(\mathrm{span}(\partial_q))$. -/
theorem partialQProjCurve_subspace_eq_map_span {I : Set ℝ} (hI_conv : Convex ℝ I)
    (hI_open : IsOpen I) {u : ℝ → ℝ} (hu : ∀ t ∈ I, ContDiffAt ℝ 4 u t)
    (hp : ∀ t ∈ I, deriv u t ≠ 0) (hel : ∀ t ∈ I, SatisfiesEulerLagrange4At u t) (t : I) :
    (partialQProjCurve hI_conv hI_open hu hp hel t).submodule =
      Submodule.map (quotientTangentProj hI_conv hI_open hu hp hel t) (ℝ ∙ jetVecQ) := by
  rw [partialQProjCurve_def, Projectivization.submodule_mk, Submodule.map_span,
    Set.image_singleton]

private noncomputable def idPartialQSol (t : ℝ) : LinearizedSolSpace Set.univ id :=
  ⟨fun x : (Set.univ : Set ℝ) ↦ idLinSol 0 (1 / 2) (-t) ((1 / 2) * t ^ 2) x.1,
    mem_linearizedSolSpace_iff.mpr fun τ hτ ↦ by
      have hev := extendZero_domRestrict_eventuallyEq isOpen_univ
        (idLinSol 0 (1 / 2) (-t) ((1 / 2) * t ^ 2)) hτ
      refine ⟨((by rw [idLinSol_def]; fun_prop :
          ContDiffAt ℝ 4 (idLinSol 0 (1 / 2) (-t) ((1 / 2) * t ^ 2)) τ)).congr_of_eventuallyEq hev,
        ?_⟩
      simp only [satisfiesLinearizedEL4At_iff, linearizedEL4RHS_def, hev.deriv_eq,
        hev.iteratedDeriv_eq 2, hev.iteratedDeriv_eq 3, hev.iteratedDeriv_eq 4]
      simpa only [satisfiesLinearizedEL4At_iff, linearizedEL4RHS_def] using
        satisfiesLinearizedEL4At_idLinSol 0 (1 / 2) (-t) ((1 / 2) * t ^ 2) τ⟩

private lemma idPartialQSol_derivs (t τ : ℝ) :
    deriv (extendZero Set.univ (idPartialQSol t).1) τ = τ - t ∧
      iteratedDeriv 2 (extendZero Set.univ (idPartialQSol t).1) τ = 1 ∧
      iteratedDeriv 3 (extendZero Set.univ (idPartialQSol t).1) τ = 0 := by
  let g : ℝ → ℝ := idLinSol 0 (1 / 2) (-t) ((1 / 2) * t ^ 2)
  have hev := extendZero_domRestrict_eventuallyEq isOpen_univ g (Set.mem_univ τ)
  have hd1 : deriv g = fun s ↦ s - t := by
    ext s; dsimp only [g]; rw [idLinSol_def]
    exact ((((((hasDerivAt_pow 3 s).const_mul 0).fun_add
      ((hasDerivAt_pow 2 s).const_mul (1 / 2))).fun_add
      ((hasDerivAt_id' s).const_mul (-t))).fun_add
      (hasDerivAt_const s ((1 / 2) * t ^ 2))).congr_deriv (by ring)).deriv
  have hd2 : iteratedDeriv 2 g = fun _ ↦ 1 := by
    ext s; rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    exact (((hasDerivAt_id' s).sub_const t).congr_deriv (by ring)).deriv
  have hd3 : iteratedDeriv 3 g τ = 0 := by rw [iteratedDeriv_succ, hd2, deriv_const]
  change deriv (extendZero Set.univ (fun x : (Set.univ : Set ℝ) ↦ g x.1)) τ = τ - t ∧
    iteratedDeriv 2 (extendZero Set.univ (fun x : (Set.univ : Set ℝ) ↦ g x.1)) τ = 1 ∧
    iteratedDeriv 3 (extendZero Set.univ (fun x : (Set.univ : Set ℝ) ↦ g x.1)) τ = 0
  rw [hev.deriv_eq, hev.iteratedDeriv_eq 2, hev.iteratedDeriv_eq 3, hd1, hd2, hd3]
  exact ⟨rfl, rfl, rfl⟩

private lemma quotientTangentProj_id_jetVecQ_eq (t : ℝ) :
    quotientTangentProj convex_univ isOpen_univ id_regular_eulerLagrange4_on_univ.1
        id_regular_eulerLagrange4_on_univ.2.1 id_regular_eulerLagrange4_on_univ.2.2.1
        ⟨t, trivial⟩ jetVecQ =
      idPartialQSol t := by
  apply (jet3LinearEquiv convex_univ isOpen_univ id_regular_eulerLagrange4_on_univ.1
    id_regular_eulerLagrange4_on_univ.2.1 id_regular_eulerLagrange4_on_univ.2.2.1
    ⟨t, trivial⟩).injective
  rw [jet3LinearEquiv_apply, jet3EvalMap_quotientTangentProj_jetVecQ, jet3LinearEquiv_apply,
    jet3EvalMap_apply]
  obtain ⟨hd1, hd2, hd3⟩ := idPartialQSol_derivs t t
  have h0 : (idPartialQSol t).1 ⟨t, trivial⟩ = 0 := by
    dsimp only [idPartialQSol]; rw [idLinSol_apply]; ring
  ext i; fin_cases i <;> simp [h0, hd1, hd2, hd3]

/-- **Hyperplane degeneracy of $\pi_*(\mathrm{span}(\partial_q))$ at $u = \mathrm{id}$**:
at the zero-Schwarzian solution $u = \mathrm{id}$ on $\mathbb{R}$, the curve
$\gamma_q(t) = \mathbb{P}(\pi_*(\mathrm{span}(\partial_q|_{j^3 \mathrm{id}(t)})))$
(1) fails $4$-general position in $\mathbb{P}(T_{\mathrm{id}} \mathcal{M})$,
(2) admits no linear isomorphism $E \colon T_{\mathrm{id}} \mathcal{M} \simeq_{\mathbb{R}}
\mathbb{R}^4$ and injective reparametrization $\sigma \colon \mathbb{R} \to
\mathbb{P}(\mathbb{R}^2)$ onto `Projectivization.rationalNormalCurve ℝ 3 ∘ σ`, and
(3) never has projective image equal to `Set.range (Projectivization.rationalNormalCurve ℝ 3)`. -/
theorem partialQ_projCurve_not_equiv_rationalNormalCurve :
    let γ_q := partialQProjCurve convex_univ isOpen_univ
      id_regular_eulerLagrange4_on_univ.1
      id_regular_eulerLagrange4_on_univ.2.1
      id_regular_eulerLagrange4_on_univ.2.2.1
    ¬ Projectivization.InGeneralPosition 4 γ_q ∧
      (¬ ∃ (E : LinearizedSolSpace Set.univ id ≃ₗ[ℝ] (Fin 4 → ℝ))
          (σ : ℝ → ℙ ℝ (Fin 2 → ℝ)),
        Function.Injective σ ∧
          ∀ t : ℝ, Projectivization.mapEquiv E (γ_q ⟨t, trivial⟩) =
            Projectivization.rationalNormalCurve ℝ 3 (σ t)) ∧
      (∀ E : LinearizedSolSpace Set.univ id ≃ₗ[ℝ] (Fin 4 → ℝ),
        Set.range (Projectivization.mapEquiv E ∘ γ_q) ≠
          Set.range (Projectivization.rationalNormalCurve ℝ 3)) := by
  intro γ_q
  have hnot_gp : ¬ Projectivization.InGeneralPosition 4 γ_q := by
    classical
    intro hgp
    let s : Finset (Set.univ : Set ℝ) :=
      {⟨0, trivial⟩, ⟨1, trivial⟩, ⟨2, trivial⟩, ⟨3, trivial⟩}
    have hs_card : s.card ≤ 4 := by
      refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      exact le_of_eq (Finset.card_singleton _)
    let pts : Fin 4 → s :=
      ![⟨⟨0, trivial⟩, by simp [s]⟩, ⟨⟨1, trivial⟩, by simp [s]⟩,
        ⟨⟨2, trivial⟩, by simp [s]⟩, ⟨⟨3, trivial⟩, by simp [s]⟩]
    have hpts_inj : Function.Injective pts := by
      intro i j hij
      have hval : ((pts i).1 : ℝ) = ((pts j).1 : ℝ) := congrArg (fun z : s ↦ (z.1 : ℝ)) hij
      fin_cases i <;> fin_cases j <;> simp [pts] at hval <;> rfl
    have hli_rep : LinearIndependent ℝ (fun k : Fin 4 ↦ (γ_q (pts k).1).rep) :=
      Projectivization.independent_iff.mp ((hgp s hs_card).comp_injective hpts_inj)
    let v : Fin 4 → LinearizedSolSpace Set.univ id :=
      ![idPartialQSol 0, idPartialQSol 1, idPartialQSol 2, idPartialQSol 3]
    have hv_eq : ∀ k : Fin 4,
        quotientTangentProj convex_univ isOpen_univ id_regular_eulerLagrange4_on_univ.1
          id_regular_eulerLagrange4_on_univ.2.1 id_regular_eulerLagrange4_on_univ.2.2.1
          (pts k).1 jetVecQ = v k := fun k ↦ by
      fin_cases k <;> exact quotientTangentProj_id_jetVecQ_eq _
    have hunit : ∀ k : Fin 4, ∃ u : ℝˣ, (u : ℝ) • v k = (γ_q (pts k).1).rep := fun k ↦ by
      have hv_ne : v k ≠ 0 := hv_eq k ▸
        quotientTangentProj_jetVecQ_ne_zero convex_univ isOpen_univ _ _ _ (pts k).1
      have hmk : γ_q (pts k).1 = Projectivization.mk ℝ (v k) hv_ne := by
        dsimp only [γ_q]; rw [partialQProjCurve_def]; exact mk_congr _ hv_ne (hv_eq k)
      simpa [hmk, Units.smul_def] using Projectivization.exists_smul_eq_mk_rep ℝ (v k) hv_ne
    choose u hu_eq using hunit
    have hli_v : LinearIndependent ℝ v := by
      convert hli_rep.units_smul u⁻¹ using 1
      ext k; simp [← hu_eq k, Units.smul_def]
    have hrel : ∑ k : Fin 4, (![1, -3, 3, -1] k : ℝ) • v k = 0 := by
      ext x
      simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        Submodule.coe_add, Submodule.coe_smul_of_tower, Submodule.coe_zero, Pi.add_apply,
        Pi.smul_apply, Pi.zero_apply, smul_eq_mul, v, idPartialQSol, idLinSol_apply]
      ring
    have hc0 := (Fintype.linearIndependent_iff.mp hli_v) ![1, -3, 3, -1] hrel 0
    norm_num at hc0
  refine ⟨hnot_gp, ?_, ?_⟩
  · rintro ⟨E, σ, hσ_inj, hE⟩
    apply hnot_gp
    rw [← Projectivization.inGeneralPosition_mapEquiv_comp_iff E]
    have hcomp : Projectivization.mapEquiv E ∘ γ_q =
        Projectivization.rationalNormalCurve ℝ 3 ∘ (fun t : (Set.univ : Set ℝ) ↦ σ t.1) := by
      ext ⟨t, _⟩; exact hE t
    rw [hcomp]
    exact inGeneralPosition_four_rationalNormalCurve_comp (hσ_inj.comp Subtype.val_injective)
  · intro E hrange
    let φ : LinearizedSolSpace Set.univ id →ₗ[ℝ] ℝ :=
      (LinearMap.proj (3 : Fin 4)).comp (jet3EvalMap Set.univ id ⟨0, trivial⟩)
    let ψ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ := φ.comp E.symm.toLinearMap
    have hφ_idPartialQ : ∀ t : ℝ, φ (idPartialQSol t) = 0 := fun t ↦ by
      simp only [φ, LinearMap.comp_apply, LinearMap.proj_apply, jet3EvalMap_apply, Fin.isValue,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      exact (idPartialQSol_derivs t 0).2.2
    have hψ_vanish : ∀ (z : Fin 4 → ℝ) (hz : z ≠ 0),
        Projectivization.mk ℝ z hz ∈ Set.range (Projectivization.rationalNormalCurve ℝ 3) →
        ψ z = 0 := by
      intro z hz hmem
      rw [← hrange] at hmem
      rcases hmem with ⟨⟨t, _⟩, ht_eq⟩
      have hEz_ne : E (idPartialQSol t) ≠ 0 := by
        rw [← quotientTangentProj_id_jetVecQ_eq t]
        exact E.map_ne_zero_iff.mpr
          (quotientTangentProj_jetVecQ_ne_zero convex_univ isOpen_univ _ _ _ _)
      have hmk_E : Projectivization.mapEquiv E (γ_q ⟨t, trivial⟩) =
          Projectivization.mk ℝ (E (idPartialQSol t)) hEz_ne := by
        dsimp only [γ_q]; rw [partialQProjCurve_def, Projectivization.mapEquiv_mk]
        exact mk_congr _ hEz_ne (congrArg E (quotientTangentProj_id_jetVecQ_eq t))
      rw [Function.comp_apply, hmk_E] at ht_eq
      obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mp ht_eq.symm
      rw [← ha, map_smul, smul_eq_mul, show ψ (E (idPartialQSol t)) = 0 by simp [ψ, hφ_idPartialQ],
        mul_zero]
    have hψ_mon : ∀ s : ℝ, ψ (Projectivization.rationalNormalMonomials 3 ![1, s]) = 0 :=
      fun s ↦ hψ_vanish _ (Projectivization.rationalNormalMonomials_ne_zero 3
          (fun h ↦ one_ne_zero (α := ℝ) (congrFun h 0)))
        ⟨affineChartPoint s, by rw [affineChartPoint_def, Projectivization.rationalNormalCurve_mk]⟩
    have hψ_inf : ψ (Pi.single (Fin.last 3) (1 : ℝ)) = 0 :=
      hψ_vanish _ (by simp) ⟨Projectivization.mk ℝ ![0, 1]
          (fun h ↦ one_ne_zero (α := ℝ) (congrFun h 1)),
        Projectivization.rationalNormalCurve_mk_zero_one 3⟩
    have hpi_sum : ∀ z : Fin 4 → ℝ, ψ z = ∑ j : Fin 4, z j * ψ (Pi.single j 1) := fun z ↦ by
      conv_lhs => rw [show z = ∑ j : Fin 4, z j • Pi.single j (1 : ℝ) by
        ext k; simp [Pi.single_apply]]
      simp [map_sum, map_smul]
    have hm0 := hψ_mon 0
    have hm1 := hψ_mon 1
    have hmm1 := hψ_mon (-1)
    rw [hpi_sum, Fin.sum_univ_four] at hm0 hm1 hmm1
    simp only [Projectivization.rationalNormalMonomials_apply, Fin.isValue, Fin.val_zero,
      Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hm0 hm1 hmm1
    have he3 : ψ (Pi.single 3 1) = 0 := hψ_inf
    have he0 : ψ (Pi.single 0 1) = 0 := by norm_num at hm0; exact hm0
    have he2 : ψ (Pi.single 2 1) = 0 := by norm_num [he0, he3] at hm1 hmm1; linarith
    have he1 : ψ (Pi.single 1 1) = 0 := by norm_num [he0, he2, he3] at hm1; linarith
    let wR := quotientTangentProj convex_univ isOpen_univ id_regular_eulerLagrange4_on_univ.1
      id_regular_eulerLagrange4_on_univ.2.1 id_regular_eulerLagrange4_on_univ.2.2.1
      ⟨0, trivial⟩ jetVecR
    have hφ_wR : φ wR = 1 := by
      change (jet3EvalMap Set.univ id ⟨0, trivial⟩ wR) 3 = 1
      rw [jet3EvalMap_quotientTangentProj_jetVecR]; rfl
    have hψ_EwR : ψ (E wR) = 1 := by simp [ψ, hφ_wR]
    rw [hpi_sum, Fin.sum_univ_four, he0, he1, he2, he3] at hψ_EwR
    norm_num at hψ_EwR

end PartialQCounterexample

end Papers.arxiv_2112_08712
