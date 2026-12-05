module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhyeok Byeon, Seung-Yeal Ha, Hansol Park,
   "Asymptotic interplay of states and adapted coupling gains in the Lohe hermitian sphere
   model", arXiv:2101.03450 (v1), https://arxiv.org/abs/2101.03450. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2101_03450.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2101_03450.BasicProperties
import Papers.arxiv_2101_03450.Existence
import Papers.arxiv_2101_03450.ODETools

/-!
# Genuine-Carrier Counterexamples to Unrepaired Statements in `arXiv:2101.03450v1`

Explicit classical counterexamples on `EuclideanSpace ℂ (Fin 2)` (`N = 2`, `d = 1`) under all
standing model assumptions (`γ₀, γ₁, μ₀, μ₁ > 0`, `Ωᴴ = -Ω`, `‖z_j(0)‖ = 1`, `κ_{ij}(0) > 0`),
established under standard Lean axioms.

## Main declarations

- `counterexample_lemma2_1_symm_without_law_symm`: Lemma 2.1(2) fails when the nonnegative
  coupling laws `Γ₀, Γ₁` are not symmetric on the hermitian unit sphere.
- `counterexample_lemma2_3_splitting_without_unitary_inv`: Lemma 2.3 fails when the symmetric
  nonnegative coupling laws `Γ₀, Γ₁` are not invariant under the unitary free flow `exp (t • Ω)`.
- `counterexample_prop5_1_antiHebbian_no_exp_decay`: Proposition 5.1 fails under its literal
  reference to the anti-Hebbian perturbed system `(5.2)` (`\eqref{E-2}`), even when all parameter,
  initial-data, and global upper-gain hypotheses hold.

## Source correspondence

- `arXiv:2101.03450v1`, `main.tex`:
  - Lemma 2.1(2) (`L2.1`, lines 264–271)
  - Lemma 2.3 (`L2.3`, lines 333–355)
  - Proposition 5.1 (`P5.1`, lines 1961–1985)

## Formalization Notes

See `README.md#formalization-notes` for mathematical commentary and references to the
repaired statements in `BasicProperties.lean` and `AsympSLHebbian.lean`.
-/

public section

namespace Papers.arxiv_2101_03450

open Filter Matrix Set Topology
open scoped ComplexConjugate InnerProductSpace Matrix

section BasisHelpers

private lemma forall_fin2 {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i := by
  intro i
  fin_cases i
  · exact h0
  · exact h1

private lemma ext_fin2 {u v : EuclideanSpace ℂ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by
  ext α
  revert α
  exact forall_fin2 h0 h1

private noncomputable def basisE0 : EuclideanSpace ℂ (Fin 2) :=
  EuclideanSpace.single 0 (1 : ℂ)

private noncomputable def basisE1 : EuclideanSpace ℂ (Fin 2) :=
  EuclideanSpace.single 1 (1 : ℂ)

private lemma basisE0_zero : basisE0 0 = 1 := by simp [basisE0, EuclideanSpace.single]
private lemma basisE0_one : basisE0 1 = 0 := by simp [basisE0, EuclideanSpace.single]
private lemma basisE1_zero : basisE1 0 = 0 := by simp [basisE1, EuclideanSpace.single]
private lemma basisE1_one : basisE1 1 = 1 := by simp [basisE1, EuclideanSpace.single]

private noncomputable def linComb (a b : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  (a : ℂ) • basisE0 + (b : ℂ) • basisE1

private lemma linComb_zero (a b : ℝ) : linComb a b 0 = (a : ℂ) := by
  simp [linComb, basisE0_zero, basisE1_zero]

private lemma linComb_one (a b : ℝ) : linComb a b 1 = (b : ℂ) := by
  simp [linComb, basisE0_one, basisE1_one]

private lemma norm_sq_linComb (a b : ℝ) : ‖linComb a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, linComb_zero, linComb_one,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]

private lemma norm_linComb_eq_one {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) : ‖linComb a b‖ = 1 := by
  nlinarith [(norm_sq_linComb a b).trans h, norm_nonneg (linComb a b)]

private lemma norm_basisE0 : ‖basisE0‖ = 1 := by
  rw [show basisE0 = linComb 1 0 by simp [linComb]]
  exact norm_linComb_eq_one (by norm_num)

private lemma inner_linComb (a₁ b₁ a₂ b₂ : ℝ) :
    inner ℂ (linComb a₁ b₁) (linComb a₂ b₂) = ((a₁ * a₂ + b₁ * b₂ : ℝ) : ℂ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, linComb_zero, linComb_one,
    Complex.star_def, Complex.conj_ofReal]
  push_cast
  ring

private lemma hasDerivAt_ofReal {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ (f s : ℂ)) (f' : ℂ) t := by
  change HasDerivAt (fun s ↦ Complex.ofRealCLM (f s)) (Complex.ofRealCLM f') t
  exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hf

private lemma hasDerivAt_linComb {a b : ℝ → ℝ} {a' b' t : ℝ}
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun s ↦ linComb (a s) (b s)) (linComb a' b') t :=
  ((hasDerivAt_ofReal ha).smul_const basisE0).add ((hasDerivAt_ofReal hb).smul_const basisE1)

private lemma hasDerivAt_exp_neg (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
  simpa using (hasDerivAt_id' t).neg.exp

end BasisHelpers

section CounterexampleLemma21

/-- Counterexample showing that symmetry preservation for `κ` and `λ` in `IsLHSSol` fails without
sphere-restricted symmetry of `Γ₀` and `Γ₁`: on `N = 2, d = 1` with `Ω = 0`,
`γ₀ = γ₁ = μ₀ = μ₁ = 1`, unit-norm antipodal stationary states, strictly positive symmetric
initial coupling gains `κ_{ij}(0) = λ_{ij}(0) = 1`, and smooth nonnegative coupling laws
`Γ₀(u, v) = Γ₁(u, v) = ‖u - e₀‖²`, symmetry of both `κ` and `λ` breaks for `t > 0`. -/
theorem counterexample_lemma2_1_symm_without_law_symm :
    ∃ (Ω : Matrix (Fin 2) (Fin 2) ℂ)
      (γ₀ γ₁ μ₀ μ₁ : ℝ)
      (Γ₀ Γ₁ : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2) → ℝ)
      (z : Fin 2 → ℝ → EuclideanSpace ℂ (Fin 2))
      (κ lam : Fin 2 → Fin 2 → ℝ → ℝ),
      Ωᴴ = -Ω ∧
      (0 < γ₀ ∧ 0 < γ₁ ∧ 0 < μ₀ ∧ 0 < μ₁) ∧
      (∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → 0 ≤ Γ₀ u v ∧ 0 ≤ Γ₁ u v) ∧
      IsLHSSol Ω γ₀ γ₁ μ₀ μ₁ Γ₀ Γ₁ z κ lam ∧
      (∀ i : Fin 2, ‖z i 0‖ = 1) ∧
      (∀ i j : Fin 2, 0 < κ i j 0 ∧ 0 < lam i j 0) ∧
      (∀ i j : Fin 2, κ i j 0 = κ j i 0 ∧ lam i j 0 = lam j i 0) ∧
      (∃ t > 0, κ 0 1 t ≠ κ 1 0 t ∧ lam 0 1 t ≠ lam 1 0 t) := by
  let Ω : Matrix (Fin 2) (Fin 2) ℂ := 0
  let Γ : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2) → ℝ :=
    fun u _ ↦ ‖u - basisE0‖ ^ 2
  let z : Fin 2 → ℝ → EuclideanSpace ℂ (Fin 2) :=
    fun i _ ↦ if i = 0 then basisE0 else -basisE0
  let κ : Fin 2 → Fin 2 → ℝ → ℝ :=
    fun i _ t ↦ if i = 0 then Real.exp (-t) else 4 - 3 * Real.exp (-t)
  have hnorm_neg : ‖-basisE0‖ = 1 := by rw [norm_neg, norm_basisE0]
  have hΓ0 : ∀ v, Γ basisE0 v = 0 := fun _ ↦ by simp [Γ]
  have hΓ1 : ∀ v, Γ (-basisE0) v = 4 := by
    intro v
    have htwo : -basisE0 - basisE0 = (-2 : ℂ) • basisE0 :=
      ext_fin2 (by simp [basisE0_zero]; ring) (by simp [basisE0_one])
    rw [show Γ (-basisE0) v = ‖-basisE0 - basisE0‖ ^ 2 from rfl, htwo, norm_smul, norm_basisE0]
    norm_num
  have hκ_deriv : ∀ j k : Fin 2, ∀ t > 0,
      HasDerivAt (κ j k) (-1 * κ j k t + 1 * Γ (z j t) (z k t)) t := by
    refine forall_fin2 (fun k t _ ↦ ?_) (fun k t _ ↦ ?_)
    · change HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-1 * Real.exp (-t) + 1 * Γ basisE0 (z k t)) t
      rw [hΓ0 (z k t)]
      exact (hasDerivAt_exp_neg t).congr_deriv (by ring)
    · change HasDerivAt (fun s : ℝ ↦ 4 - 3 * Real.exp (-s))
        (-1 * (4 - 3 * Real.exp (-t)) + 1 * Γ (-basisE0) (z k t)) t
      rw [hΓ1 (z k t)]
      exact ((hasDerivAt_const t (4 : ℝ)).sub ((hasDerivAt_exp_neg t).const_mul 3)
        ).congr_deriv (by ring)
  have hκ_cont : ∀ j k : Fin 2, ContinuousOn (κ j k) (Ici 0) :=
    forall_fin2 (fun _ ↦ (Real.continuous_exp.comp continuous_neg).continuousOn)
      (fun _ ↦ continuousOn_const.sub
        (continuousOn_const.mul (Real.continuous_exp.comp continuous_neg).continuousOn))
  refine ⟨Ω, 1, 1, 1, 1, Γ, Γ, z, κ, κ, by simp [Ω], by norm_num,
    fun _ _ _ _ ↦ ⟨sq_nonneg _, sq_nonneg _⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isLHSSol_iff]
    refine ⟨fun _ ↦ continuousOn_const, hκ_cont, hκ_cont, ?_, hκ_deriv, hκ_deriv⟩
    intro j t _
    have hrhs : lhsStateRHS Ω (fun i ↦ z i t) (fun i k ↦ κ i k t) (fun i k ↦ κ i k t) j = 0 := by
      rw [lhsStateRHS_def]
      simp only [Ω, map_zero, LinearMap.zero_apply, zero_add]
      have h1 : ∑ k : Fin 2, (κ j k t : ℂ) •
          (inner ℂ (z j t) (z j t) • z k t - inner ℂ (z k t) (z j t) • z j t) = 0 := by
        fin_cases j <;> simp [Fin.sum_univ_two, z, inner_neg_left, inner_neg_right]
      have h2 : ∑ k : Fin 2, (κ j k t : ℂ) •
          ((inner ℂ (z j t) (z k t) - inner ℂ (z k t) (z j t)) • z j t) = 0 := by
        fin_cases j <;> simp [Fin.sum_univ_two, z, inner_neg_left, inner_neg_right]
      rw [h1, h2]
      simp
    rw [hrhs]
    exact hasDerivAt_const t _
  · exact forall_fin2 norm_basisE0 hnorm_neg
  · exact forall_fin2 (fun _ ↦ by simp [κ]) (fun _ ↦ by simp [κ]; norm_num)
  · refine forall_fin2 (forall_fin2 (by simp [κ]) (by simp [κ]; norm_num))
      (forall_fin2 (by simp [κ]; norm_num) (by simp [κ]))
  · refine ⟨1, one_pos, ?_⟩
    have hlt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hne : Real.exp (-1 : ℝ) ≠ 4 - 3 * Real.exp (-1 : ℝ) := by linarith
    exact ⟨hne, hne⟩

end CounterexampleLemma21

section CounterexampleLemma23

private noncomputable def splitOmega : Matrix (Fin 2) (Fin 2) ℂ :=
  Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)

private lemma splitOmega_skew : splitOmegaᴴ = -splitOmega := by
  ext α β
  fin_cases α <;> fin_cases β <;> simp [splitOmega]

private lemma exp_smul_splitOmega (t : ℝ) :
    NormedSpace.exp (t • splitOmega) =
      Complex.exp (Complex.I * (t : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  open scoped Matrix.Norms.Operator in
  ext α β
  let evalCLM : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℂ :=
    (Matrix.entryLinearMap ℝ ℂ α β).mkContinuous 1 fun A ↦ by
      simpa using Matrix.norm_apply_le_linfty_opNorm A α β
  let g : ℝ → ℂ := fun s ↦
    Complex.exp (-(Complex.I * (s : ℂ))) * NormedSpace.exp (s • splitOmega) α β
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ -(Complex.I * (r : ℂ))) (-Complex.I) s :=
      ((hasDerivAt_ofReal (hasDerivAt_id' s)).const_mul Complex.I).neg.congr_deriv (by simp)
    have h2 : HasDerivAt (fun r : ℝ ↦ Complex.exp (-(Complex.I * (r : ℂ))))
        (Complex.exp (-(Complex.I * (s : ℂ))) * (-Complex.I)) s := h1.cexp
    have h3 : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • splitOmega) α β)
        ((NormedSpace.exp (s • splitOmega) * splitOmega) α β) s :=
      evalCLM.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_const (𝕂 := ℝ) splitOmega s)
    have hmul : (NormedSpace.exp (s • splitOmega) * splitOmega) α β =
        NormedSpace.exp (s • splitOmega) α β * Complex.I := by
      simp [splitOmega, mul_comm]
    rw [hmul] at h3
    exact (h2.mul h3).congr_deriv (by ring)
  have hg_const : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
      (fun s ↦ (hg_deriv s).deriv) t 0
  have hg0 : g 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) α β := by simp [g, NormedSpace.exp_zero]
  have hprod : Complex.exp (Complex.I * (t : ℂ)) * g t =
      NormedSpace.exp (t • splitOmega) α β := by
    dsimp [g]; rw [← mul_assoc, ← Complex.exp_add]; simp
  rw [← hprod, hg_const, hg0]
  simp

private lemma toLpLin_exp_splitOmega (t : ℝ) (u : EuclideanSpace ℂ (Fin 2)) :
    Matrix.toLpLin 2 2 (NormedSpace.exp (t • splitOmega)) u =
      Complex.exp (Complex.I * (t : ℂ)) • u := by
  simp [exp_smul_splitOmega]

private noncomputable def splitAngle (K : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.pi / 4 - Real.arctan (Real.exp (-K t))

private lemma splitAngle_zero {K : ℝ → ℝ} (hK0 : K 0 = 0) : splitAngle K 0 = 0 := by
  simp [splitAngle, hK0, Real.arctan_one]

private lemma cos_two_splitAngle (K : ℝ → ℝ) (t : ℝ) :
    Real.cos (2 * splitAngle K t) =
      2 * Real.exp (-K t) / (1 + Real.exp (-K t) ^ 2) := by
  set y : ℝ := Real.exp (-K t)
  have harg : 2 * splitAngle K t = Real.pi / 2 - 2 * Real.arctan y := by
    dsimp [splitAngle, y]; ring
  rw [harg, Real.cos_pi_div_two_sub, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  have hpos : 0 < 1 + y ^ 2 := by positivity
  calc 2 * (y / √(1 + y ^ 2)) * (1 / √(1 + y ^ 2))
      = 2 * y / (√(1 + y ^ 2) * √(1 + y ^ 2)) := by ring
    _ = 2 * y / (1 + y ^ 2) := by rw [Real.mul_self_sqrt hpos.le]

private lemma hasDerivAt_splitAngle {K κf : ℝ → ℝ} {t : ℝ} (hK : HasDerivAt K (κf t) t) :
    HasDerivAt (splitAngle K) ((κf t / 2) * Real.cos (2 * splitAngle K t)) t := by
  refine ((hasDerivAt_const t (Real.pi / 4)).sub hK.neg.exp.arctan).congr_deriv ?_
  dsimp only [Pi.neg_apply]
  rw [cos_two_splitAngle]
  ring

private noncomputable def splitWave (K : ℝ → ℝ) (j : Fin 2) (t : ℝ) :
    EuclideanSpace ℂ (Fin 2) :=
  if j = 0 then linComb (splitAngle K t).cos (splitAngle K t).sin
  else linComb (splitAngle K t).sin (splitAngle K t).cos

private lemma norm_splitWave (K : ℝ → ℝ) (j : Fin 2) (t : ℝ) : ‖splitWave K j t‖ = 1 := by
  revert j
  exact forall_fin2 (norm_linComb_eq_one (Real.cos_sq_add_sin_sq _))
    (norm_linComb_eq_one (by linarith [Real.cos_sq_add_sin_sq (splitAngle K t)]))

private lemma inner_splitWave_symm (K : ℝ → ℝ) (i j : Fin 2) (t : ℝ) :
    inner ℂ (splitWave K i t) (splitWave K j t) =
      inner ℂ (splitWave K j t) (splitWave K i t) := by
  revert i j
  refine forall_fin2 (forall_fin2 rfl ?_) (forall_fin2 ?_ rfl) <;>
    · simp only [splitWave, Fin.isValue, ↓reduceIte, one_ne_zero, inner_linComb]
      ring_nf

private lemma splitWave_proj_zero (φ : ℝ) :
    linComb φ.sin φ.cos - inner ℂ (linComb φ.sin φ.cos) (linComb φ.cos φ.sin) •
        linComb φ.cos φ.sin =
      (Real.cos (2 * φ) : ℂ) • linComb (-φ.sin) φ.cos := by
  rw [inner_linComb, Real.cos_two_mul']
  refine ext_fin2 ?_ ?_ <;> simp only [PiLp.sub_apply, PiLp.smul_apply, linComb_zero,
    linComb_one, smul_eq_mul]
  · exact_mod_cast (by linear_combination -φ.sin * Real.cos_sq_add_sin_sq φ :
      φ.sin - (φ.sin * φ.cos + φ.cos * φ.sin) * φ.cos = (φ.cos ^ 2 - φ.sin ^ 2) * (-φ.sin))
  · exact_mod_cast (by linear_combination -φ.cos * Real.cos_sq_add_sin_sq φ :
      φ.cos - (φ.sin * φ.cos + φ.cos * φ.sin) * φ.sin = (φ.cos ^ 2 - φ.sin ^ 2) * φ.cos)

private lemma splitWave_proj_one (φ : ℝ) :
    linComb φ.cos φ.sin - inner ℂ (linComb φ.cos φ.sin) (linComb φ.sin φ.cos) •
        linComb φ.sin φ.cos =
      (Real.cos (2 * φ) : ℂ) • linComb φ.cos (-φ.sin) := by
  rw [inner_linComb, Real.cos_two_mul']
  refine ext_fin2 ?_ ?_ <;> simp only [PiLp.sub_apply, PiLp.smul_apply, linComb_zero,
    linComb_one, smul_eq_mul]
  · exact_mod_cast (by linear_combination -φ.cos * Real.cos_sq_add_sin_sq φ :
      φ.cos - (φ.cos * φ.sin + φ.sin * φ.cos) * φ.sin = (φ.cos ^ 2 - φ.sin ^ 2) * φ.cos)
  · exact_mod_cast (by linear_combination -φ.sin * Real.cos_sq_add_sin_sq φ :
      φ.sin - (φ.cos * φ.sin + φ.sin * φ.cos) * φ.cos = (φ.cos ^ 2 - φ.sin ^ 2) * (-φ.sin))

private lemma hasDerivAt_splitWave {K κf : ℝ → ℝ} (lam : Fin 2 → Fin 2 → ℝ) (j : Fin 2) {t : ℝ}
    (hK : HasDerivAt K (κf t) t) :
    HasDerivAt (splitWave K j)
      (nonlinearFlowStateRHS (fun i ↦ splitWave K i t) (fun _ _ ↦ κf t) lam j) t := by
  set φ : ℝ → ℝ := splitAngle K
  set φ' : ℝ := (κf t / 2) * Real.cos (2 * φ t)
  have hφ : HasDerivAt φ φ' t := hasDerivAt_splitAngle hK
  have hrot : ∀ j' : Fin 2, ∑ k : Fin 2, (lam j' k : ℂ) •
      ((inner ℂ (splitWave K j' t) (splitWave K k t) -
        inner ℂ (splitWave K k t) (splitWave K j' t)) • splitWave K j' t) = 0 := fun j' ↦
    Finset.sum_eq_zero fun k _ ↦ by rw [inner_splitWave_symm, sub_self, zero_smul, smul_zero]
  revert j
  refine forall_fin2 ?_ ?_
  · refine (hasDerivAt_linComb hφ.cos hφ.sin).congr_deriv ?_
    rw [nonlinearFlowStateRHS_def, hrot 0, smul_zero, add_zero, Fin.sum_univ_two]
    simp only [splitWave, Fin.isValue, ↓reduceIte, one_ne_zero]
    rw [inner_self_eq_one_of_norm_eq_one (norm_linComb_eq_one (Real.cos_sq_add_sin_sq _)),
      one_smul, sub_self, smul_zero, zero_add, splitWave_proj_zero]
    refine ext_fin2 ?_ ?_ <;> simp [φ, φ', linComb_zero, linComb_one] <;> ring
  · refine (hasDerivAt_linComb hφ.sin hφ.cos).congr_deriv ?_
    rw [nonlinearFlowStateRHS_def, hrot 1, smul_zero, add_zero, Fin.sum_univ_two]
    simp only [splitWave, Fin.isValue, one_ne_zero, ↓reduceIte]
    rw [inner_self_eq_one_of_norm_eq_one
        (norm_linComb_eq_one (by linarith [Real.cos_sq_add_sin_sq (splitAngle K t)])),
      one_smul, sub_self, smul_zero, add_zero, splitWave_proj_one]
    refine ext_fin2 ?_ ?_ <;> simp [φ, φ', linComb_zero, linComb_one] <;> ring

private noncomputable def reNormSqLaw (u v : EuclideanSpace ℂ (Fin 2)) : ℝ :=
  (u 0).re ^ 2 + (u 1).re ^ 2 + (v 0).re ^ 2 + (v 1).re ^ 2

private lemma reNormSqLaw_splitWave (K : ℝ → ℝ) (i j : Fin 2) (t : ℝ) :
    reNormSqLaw (splitWave K i t) (splitWave K j t) = 2 := by
  have h1 : ∀ l : Fin 2, (splitWave K l t 0).re ^ 2 + (splitWave K l t 1).re ^ 2 = 1 :=
    forall_fin2
      (by simp only [splitWave, ↓reduceIte, linComb_zero, linComb_one, Complex.ofReal_re]
          exact Real.cos_sq_add_sin_sq _)
      (by simp only [splitWave, one_ne_zero, ↓reduceIte, linComb_zero, linComb_one,
            Complex.ofReal_re]
          linarith [Real.cos_sq_add_sin_sq (splitAngle K t)])
  dsimp [reNormSqLaw]
  linarith [h1 i, h1 j]

private lemma reNormSqLaw_exp_splitWave (K : ℝ → ℝ) (i j : Fin 2) (t : ℝ) :
    reNormSqLaw (Complex.exp (Complex.I * (t : ℂ)) • splitWave K i t)
      (Complex.exp (Complex.I * (t : ℂ)) • splitWave K j t) = 2 * Real.cos t ^ 2 := by
  have hexp_re : (Complex.exp (Complex.I * (t : ℂ))).re = Real.cos t := by
    rw [mul_comm, Complex.exp_ofReal_mul_I_re]
  have h1 : ∀ l : Fin 2,
      ((Complex.exp (Complex.I * (t : ℂ)) • splitWave K l t) 0).re ^ 2 +
        ((Complex.exp (Complex.I * (t : ℂ)) • splitWave K l t) 1).re ^ 2 = Real.cos t ^ 2 :=
    forall_fin2
      (by simp only [splitWave, ↓reduceIte, PiLp.smul_apply, smul_eq_mul, linComb_zero,
            linComb_one, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
            sub_zero, hexp_re]
          linear_combination t.cos ^ 2 * Real.cos_sq_add_sin_sq (splitAngle K t))
      (by simp only [splitWave, one_ne_zero, ↓reduceIte, PiLp.smul_apply, smul_eq_mul,
            linComb_zero, linComb_one, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            mul_zero, sub_zero, hexp_re]
          linear_combination t.cos ^ 2 * Real.cos_sq_add_sin_sq (splitAngle K t))
  rw [reNormSqLaw]
  linarith [h1 i, h1 j]

/-- Counterexample showing that solution splitting between `IsLHSSol` and `IsNonlinearFlowSol`
fails without unitary `exp (t • Ω)`-invariance of `Γ₀, Γ₁`: on `N = 2, d = 1` with `Ω = i I₂`
(`Ωᴴ = -Ω`), `γ₀ = γ₁ = μ₀ = μ₁ = 1`, orthogonal unit initial states `z_0(0) = e₀, z_1(0) = e₁`,
strictly positive symmetric initial coupling gains `κ_{ij}(0) = λ_{ij}(0) = 1`, and smooth
symmetric nonnegative coupling laws `Γ₀(u, v) = (Re u₀)² + (Re u₁)² + (Re v₀)² + (Re v₁)²`,
`Γ₁ = 0`:
(1) pulling `(z, κ, λ)` back along `exp ((-t) • Ω)` does not satisfy `IsNonlinearFlowSol`;
(2) a classical `IsNonlinearFlowSol` `(w_nl, κ_nl, λ_nl)` with the same initial data exists, and
pushing it forward along `exp (t • Ω)` does not satisfy `IsLHSSol`; and
(3) no `IsNonlinearFlowSol` `(w', κ', λ')` with the same initial data satisfies
`z_j(t) = exp (t • Ω) w'_j(t)` for all `t > 0`. -/
theorem counterexample_lemma2_3_splitting_without_unitary_inv :
    ∃ (Ω : Matrix (Fin 2) (Fin 2) ℂ)
      (γ₀ γ₁ μ₀ μ₁ : ℝ)
      (Γ₀ Γ₁ : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2) → ℝ)
      (z : Fin 2 → ℝ → EuclideanSpace ℂ (Fin 2))
      (κ lam : Fin 2 → Fin 2 → ℝ → ℝ)
      (w_nl : Fin 2 → ℝ → EuclideanSpace ℂ (Fin 2))
      (κ_nl lam_nl : Fin 2 → Fin 2 → ℝ → ℝ),
      Ωᴴ = -Ω ∧
      (0 < γ₀ ∧ 0 < γ₁ ∧ 0 < μ₀ ∧ 0 < μ₁) ∧
      (∀ u v, 0 ≤ Γ₀ u v ∧ 0 ≤ Γ₁ u v) ∧
      (∀ u v, Γ₀ u v = Γ₀ v u ∧ Γ₁ u v = Γ₁ v u) ∧
      IsLHSSol Ω γ₀ γ₁ μ₀ μ₁ Γ₀ Γ₁ z κ lam ∧
      (∀ i : Fin 2, ‖z i 0‖ = 1) ∧
      (∀ i j : Fin 2, 0 < κ i j 0 ∧ 0 < lam i j 0) ∧
      (∀ i j : Fin 2, κ i j 0 = κ j i 0 ∧ lam i j 0 = lam j i 0) ∧
      ¬ IsNonlinearFlowSol γ₀ γ₁ μ₀ μ₁ Γ₀ Γ₁
          (fun j t ↦ Matrix.toLpLin 2 2 (NormedSpace.exp ((-t) • Ω)) (z j t)) κ lam ∧
      IsNonlinearFlowSol γ₀ γ₁ μ₀ μ₁ Γ₀ Γ₁ w_nl κ_nl lam_nl ∧
      (∀ j : Fin 2, w_nl j 0 = z j 0) ∧
      (∀ i j : Fin 2, κ_nl i j 0 = κ i j 0 ∧ lam_nl i j 0 = lam i j 0) ∧
      ¬ IsLHSSol Ω γ₀ γ₁ μ₀ μ₁ Γ₀ Γ₁
          (fun j t ↦ Matrix.toLpLin 2 2 (NormedSpace.exp (t • Ω)) (w_nl j t)) κ_nl lam_nl ∧
      (∀ (w' : Fin 2 → ℝ → EuclideanSpace ℂ (Fin 2))
         (κ' lam' : Fin 2 → Fin 2 → ℝ → ℝ),
        IsNonlinearFlowSol γ₀ γ₁ μ₀ μ₁ Γ₀ Γ₁ w' κ' lam' →
        (∀ j : Fin 2, w' j 0 = z j 0) →
        (∀ i j : Fin 2, κ' i j 0 = κ i j 0) →
        (∀ i j : Fin 2, lam' i j 0 = lam i j 0) →
        ∃ j : Fin 2, ∃ t > 0,
          z j t ≠ Matrix.toLpLin 2 2 (NormedSpace.exp (t • Ω)) (w' j t)) := by
  let κf : ℝ → ℝ := fun t ↦ 1 + (Real.cos (2 * t) + 2 * Real.sin (2 * t) - Real.exp (-t)) / 5
  let Kf : ℝ → ℝ := fun t ↦ t + (Real.sin (2 * t) / 2 - Real.cos (2 * t) + Real.exp (-t)) / 5
  let κf_nl : ℝ → ℝ := fun t ↦ 2 - Real.exp (-t)
  let Kf_nl : ℝ → ℝ := fun t ↦ 2 * t + Real.exp (-t) - 1
  let w_lhs : Fin 2 → ℝ → EuclideanSpace ℂ (Fin 2) := splitWave Kf
  let z : Fin 2 → ℝ → EuclideanSpace ℂ (Fin 2) :=
    fun j t ↦ Complex.exp (Complex.I * (t : ℂ)) • w_lhs j t
  let κ : Fin 2 → Fin 2 → ℝ → ℝ := fun _ _ t ↦ κf t
  let lam : Fin 2 → Fin 2 → ℝ → ℝ := fun _ _ t ↦ Real.exp (-t)
  let w_nl : Fin 2 → ℝ → EuclideanSpace ℂ (Fin 2) := splitWave Kf_nl
  let κ_nl : Fin 2 → Fin 2 → ℝ → ℝ := fun _ _ t ↦ κf_nl t
  have hKf0 : Kf 0 = 0 := by simp [Kf]
  have hKf_nl0 : Kf_nl 0 = 0 := by simp [Kf_nl]
  have h2t_d : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := fun t ↦
    ((hasDerivAt_id' t).const_mul 2).congr_deriv (by ring)
  have hKf_deriv : ∀ t : ℝ, HasDerivAt Kf (κf t) t := fun t ↦
    ((hasDerivAt_id' t).add
      ((((h2t_d t).sin.div_const 2).sub (h2t_d t).cos).add (hasDerivAt_exp_neg t) |>.div_const 5)
      ).congr_deriv (by dsimp [κf]; ring)
  have hKf_nl_deriv : ∀ t : ℝ, HasDerivAt Kf_nl (κf_nl t) t := fun t ↦
    (((h2t_d t).add (hasDerivAt_exp_neg t)).sub_const 1).congr_deriv (by dsimp [κf_nl]; ring)
  have hκf_deriv : ∀ t : ℝ, HasDerivAt κf (-1 * κf t + 1 * (2 * Real.cos t ^ 2)) t := fun t ↦
    ((hasDerivAt_const t (1 : ℝ)).add
      ((((h2t_d t).cos.add ((h2t_d t).sin.const_mul 2)).sub (hasDerivAt_exp_neg t)).div_const 5)
      ).congr_deriv (by dsimp [κf]; rw [Real.cos_two_mul]; ring)
  have hκf_nl_deriv : ∀ t : ℝ, HasDerivAt κf_nl (-1 * κf_nl t + 1 * 2) t := fun t ↦
    ((hasDerivAt_const t (2 : ℝ)).sub (hasDerivAt_exp_neg t)).congr_deriv (by dsimp [κf_nl]; ring)
  have hlam_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.exp (-s))
      (-1 * Real.exp (-t) + 1 * 0) t := fun t ↦ (hasDerivAt_exp_neg t).congr_deriv (by ring)
  have hw_lhs_deriv : ∀ j t, HasDerivAt (w_lhs j)
      (nonlinearFlowStateRHS (fun i ↦ w_lhs i t) (fun _ _ ↦ κf t) (fun _ _ ↦ Real.exp (-t)) j) t :=
    fun j t ↦ hasDerivAt_splitWave (fun _ _ ↦ Real.exp (-t)) j (hKf_deriv t)
  have hw_nl_deriv : ∀ j t, HasDerivAt (w_nl j)
      (nonlinearFlowStateRHS (fun i ↦ w_nl i t)
        (fun _ _ ↦ κf_nl t) (fun _ _ ↦ Real.exp (-t)) j) t :=
    fun j t ↦ hasDerivAt_splitWave (fun _ _ ↦ Real.exp (-t)) j (hKf_nl_deriv t)
  have hz_eq_exp : ∀ j t,
      z j t = Matrix.toLpLin 2 2 (NormedSpace.exp (t • splitOmega)) (w_lhs j t) :=
    fun j t ↦ (toLpLin_exp_splitOmega t (w_lhs j t)).symm
  have hpull_eq : ∀ j t,
      Matrix.toLpLin 2 2 (NormedSpace.exp ((-t) • splitOmega)) (z j t) = w_lhs j t := fun j t ↦ by
    rw [hz_eq_exp j t, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, neg_smul,
      exp_neg_smul_mul_exp_smul, Matrix.toLpLin_one, LinearMap.id_apply]
  have hz_sol : IsLHSSol splitOmega 1 1 1 1 reNormSqLaw (fun _ _ ↦ 0) z κ lam := by
    rw [isLHSSol_iff]
    have hexp_c : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ)))
        (Complex.I * Complex.exp (Complex.I * (t : ℂ))) t := fun t ↦
      ((hasDerivAt_ofReal (hasDerivAt_id' t)).const_mul Complex.I).cexp.congr_deriv
        (by simp [mul_comm])
    have hz_d : ∀ j t, HasDerivAt (z j)
        (lhsStateRHS splitOmega (fun i ↦ z i t) (fun i k ↦ κ i k t) (fun i k ↦ lam i k t) j) t := by
      intro j t
      refine ((hexp_c t).smul (hw_lhs_deriv j t)).congr_deriv ?_
      have hunit := exp_smul_skewHermitian_unitary splitOmega_skew t
      have hznorm : ‖z j t‖ = 1 := by
        rw [hz_eq_exp j t, norm_toLpLin_unitary hunit, norm_splitWave]
      have hip : ∀ a b : Fin 2, inner ℂ (z a t) (z b t) = inner ℂ (w_lhs a t) (w_lhs b t) :=
        fun a b ↦ by rw [hz_eq_exp a t, hz_eq_exp b t, inner_toLpLin_unitary hunit]
      have hΩz : Matrix.toLpLin 2 2 splitOmega (z j t) =
          (Complex.I * Complex.exp (Complex.I * (t : ℂ))) • w_lhs j t := by
        simp [z, splitOmega, smul_smul, mul_comm]
      rw [add_comm, lhsStateRHS_def, inner_self_eq_one_of_norm_eq_one hznorm,
        nonlinearFlowStateRHS_def, hΩz, smul_add, add_assoc]
      congr 1; congr 1
      · rw [smul_comm, Finset.smul_sum]; congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [one_smul, hip k j, smul_comm, smul_sub, smul_comm (Complex.exp _) _ (w_lhs j t)]
      · rw [smul_comm, Finset.smul_sum]; congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hip j k, hip k j, smul_comm, smul_comm (Complex.exp _) _ (w_lhs j t)]
    refine ⟨fun j ↦ continuous_iff_continuousAt.mpr (fun t ↦ (hz_d j t).continuousAt)
        |>.continuousOn,
      fun _ _ ↦ continuous_iff_continuousAt.mpr (fun t ↦ (hκf_deriv t).continuousAt)
        |>.continuousOn,
      fun _ _ ↦ (Real.continuous_exp.comp continuous_neg).continuousOn,
      fun j t _ ↦ hz_d j t,
      fun j k t _ ↦ by rw [reNormSqLaw_exp_splitWave Kf j k t]; exact hκf_deriv t,
      fun _ _ t _ ↦ hlam_deriv t⟩
  have hwnl_sol : IsNonlinearFlowSol 1 1 1 1 reNormSqLaw (fun _ _ ↦ 0) w_nl κ_nl lam := by
    rw [isNonlinearFlowSol_iff]
    refine ⟨fun j ↦ continuous_iff_continuousAt.mpr (fun t ↦ (hw_nl_deriv j t).continuousAt)
        |>.continuousOn,
      fun _ _ ↦ continuous_iff_continuousAt.mpr (fun t ↦ (hκf_nl_deriv t).continuousAt)
        |>.continuousOn,
      fun _ _ ↦ (Real.continuous_exp.comp continuous_neg).continuousOn,
      fun j t _ ↦ hw_nl_deriv j t,
      fun j k t _ ↦ by rw [reNormSqLaw_splitWave Kf_nl j k t]; exact hκf_nl_deriv t,
      fun _ _ t _ ↦ hlam_deriv t⟩
  refine ⟨splitOmega, 1, 1, 1, 1, reNormSqLaw, fun _ _ ↦ 0, z, κ, lam, w_nl, κ_nl, lam,
    splitOmega_skew, by norm_num,
    fun _ _ ↦ ⟨by dsimp [reNormSqLaw]; positivity, le_rfl⟩,
    fun _ _ ↦ ⟨by dsimp [reNormSqLaw]; ring, rfl⟩,
    hz_sol,
    fun i ↦ by simp [z, w_lhs, norm_splitWave],
    fun _ _ ↦ by simp [κ, κf, lam],
    fun _ _ ↦ by simp [κ, lam], ?_, hwnl_sol,
    forall_fin2 (by simp [z, w_lhs, w_nl, splitWave, splitAngle_zero hKf0, splitAngle_zero hKf_nl0])
      (by simp [z, w_lhs, w_nl, splitWave, splitAngle_zero hKf0, splitAngle_zero hKf_nl0]),
    fun _ _ ↦ by simp [κ, κf, κ_nl, κf_nl]; norm_num, ?_, ?_⟩
  · intro hbad
    rw [isNonlinearFlowSol_iff] at hbad
    have hd1 := hbad.2.2.2.2.1 0 1 (Real.pi / 2) (by positivity)
    rw [hpull_eq 0 (Real.pi / 2), hpull_eq 1 (Real.pi / 2),
      reNormSqLaw_splitWave Kf 0 1 (Real.pi / 2)] at hd1
    have hd2 := hκf_deriv (Real.pi / 2)
    rw [Real.cos_pi_div_two] at hd2
    have heq := hd1.unique hd2
    dsimp [κ] at heq
    linarith
  · intro hbad
    rw [isLHSSol_iff] at hbad
    have hd1 := hbad.2.2.2.2.1 0 1 (Real.pi / 2) (by positivity)
    rw [toLpLin_exp_splitOmega, toLpLin_exp_splitOmega,
      reNormSqLaw_exp_splitWave Kf_nl 0 1 (Real.pi / 2), Real.cos_pi_div_two] at hd1
    have heq := hd1.unique (hκf_nl_deriv (Real.pi / 2))
    dsimp [κ_nl] at heq
    linarith
  · intro w' κ' lam' hw'_sol _ hκ'0 _
    by_contra h_all
    push Not at h_all
    have ht_pos : (0 : ℝ) < Real.pi / 2 := by positivity
    have hw'_eq_all : ∀ j : Fin 2, ∀ s > 0, w' j s = w_lhs j s := fun j s hs ↦ by
      have h1 := congr_arg (Matrix.toLpLin 2 2 (NormedSpace.exp ((-s) • splitOmega))) (h_all j s hs)
      rw [hpull_eq j s, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, neg_smul,
        exp_neg_smul_mul_exp_smul, Matrix.toLpLin_one, LinearMap.id_apply] at h1
      exact h1.symm
    have hw'_eq_ev : w' 0 =ᶠ[𝓝 (Real.pi / 2)] w_lhs 0 := by
      filter_upwards [Ioi_mem_nhds ht_pos] with s hs using hw'_eq_all 0 s hs
    rw [isNonlinearFlowSol_iff] at hw'_sol
    obtain ⟨_, hκ'_cont, _, hw'_deriv, hκ'_deriv, _⟩ := hw'_sol
    have hκ'_closed : κ' 0 1 (Real.pi / 2) = 2 - Real.exp (-(Real.pi / 2)) := by
      have hode := linear_ode_eq_exp (y := fun r ↦ κ' 0 1 r - 2) (γ := 1)
        ((hκ'_cont 0 1).sub continuousOn_const)
        (fun r hr ↦ by
          have hd := (hκ'_deriv 0 1 r hr).sub_const 2
          rw [hw'_eq_all 0 r hr, hw'_eq_all 1 r hr, reNormSqLaw_splitWave Kf 0 1 r] at hd
          exact hd.congr_deriv (by ring)) (Real.pi / 2) ht_pos.le
      have h0 : κ' 0 1 0 = 1 := by rw [hκ'0 0 1]; simp [κ, κf]
      have hneg : -1 * (Real.pi / 2) = -(Real.pi / 2) := by ring
      rw [h0, hneg] at hode
      linarith
    have hd_w1 := (hw'_deriv 0 (Real.pi / 2) ht_pos).congr_of_eventuallyEq hw'_eq_ev.symm
    have hrhs_eq := hd_w1.unique (hw_lhs_deriv 0 (Real.pi / 2))
    rw [show (fun i ↦ w' i (Real.pi / 2)) = fun i ↦ w_lhs i (Real.pi / 2) from
      funext fun i ↦ hw'_eq_all i (Real.pi / 2) ht_pos] at hrhs_eq
    have hrot : ∀ g : Fin 2 → ℝ, ∑ k : Fin 2, (g k : ℂ) •
        ((inner ℂ (w_lhs 0 (Real.pi / 2)) (w_lhs k (Real.pi / 2)) -
          inner ℂ (w_lhs k (Real.pi / 2)) (w_lhs 0 (Real.pi / 2))) • w_lhs 0 (Real.pi / 2)) = 0 :=
      fun _ ↦ Finset.sum_eq_zero fun k _ ↦ by rw [inner_splitWave_symm, sub_self, zero_smul,
        smul_zero]
    rw [nonlinearFlowStateRHS_def, nonlinearFlowStateRHS_def, hrot (fun k ↦ lam' 0 k (Real.pi / 2)),
      hrot (fun _ ↦ Real.exp (-(Real.pi / 2))), smul_zero, add_zero, add_zero, Fin.sum_univ_two,
      Fin.sum_univ_two] at hrhs_eq
    simp only [w_lhs, splitWave, Fin.isValue, ↓reduceIte, one_ne_zero] at hrhs_eq
    rw [inner_self_eq_one_of_norm_eq_one (norm_linComb_eq_one (Real.cos_sq_add_sin_sq _)),
      one_smul, sub_self, smul_zero, zero_add, smul_zero, zero_add, splitWave_proj_zero] at hrhs_eq
    set φ₀ : ℝ := splitAngle Kf (Real.pi / 2)
    have hproj := congr_arg (fun u ↦ (inner ℂ (linComb (-φ₀.sin) φ₀.cos) u).re) hrhs_eq
    simp only [inner_smul_right, inner_linComb] at hproj
    rw [show (-φ₀.sin) * (-φ₀.sin) + φ₀.cos * φ₀.cos = 1 by
      linarith [Real.cos_sq_add_sin_sq φ₀]] at hproj
    simp only [Complex.ofReal_one, mul_one] at hproj
    have hcos_pos : 0 < Real.cos (2 * φ₀) := by rw [cos_two_splitAngle]; positivity
    have hcast : ∀ r : ℝ, (((2 : ℕ) : ℂ)⁻¹ * ((r : ℂ) * (Real.cos (2 * φ₀) : ℂ))).re =
        (r / 2) * Real.cos (2 * φ₀) := fun r ↦ by
      rw [show ((2 : ℕ) : ℂ)⁻¹ = ((1 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
      ring
    have hre_eq : (κ' 0 1 (Real.pi / 2) / 2) * Real.cos (2 * φ₀) =
        (κf (Real.pi / 2) / 2) * Real.cos (2 * φ₀) := by
      linarith [hproj, hcast (κ' 0 1 (Real.pi / 2)), hcast (κf (Real.pi / 2))]
    have hκ_eq : κ' 0 1 (Real.pi / 2) = κf (Real.pi / 2) := by
      have hmul := mul_right_cancel₀ hcos_pos.ne' hre_eq
      linarith
    rw [hκ'_closed] at hκ_eq
    dsimp [κf] at hκ_eq
    rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi, Real.sin_pi] at hκ_eq
    have hexp_lt : Real.exp (-(Real.pi / 2)) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
    linarith

end CounterexampleLemma23

section CounterexampleProp51

/-- Counterexample showing that exponential diameter decay fails for `IsAsympSLSol` with
`antiHebbianLaw` under the exact parameter, initial-data, and uniform upper-gain hypotheses that
yield exponential decay for `hebbianLaw`: on `N = 2, d = 1` with `γ = 1, μ = 4`, `λ̃⁰ = 0`,
`κ_m = 3/2, κ_M = 2`, initial gains `κ_{ij}(0) = 7/4`, and unit-norm initial states with
`stateDiamSqHalf (z · 0) = 1/32`, a global classical solution of `IsAsympSLSol γ μ antiHebbianLaw`
exists and satisfies every parameter, initial-data, and global upper bound `κ_{ij}(t) ≤ κ_M`
hypothesis, yet exponential decay of `stateDiamSqHalf (z · t)` fails. -/
theorem counterexample_prop5_1_antiHebbian_no_exp_decay :
    ∃ (γ μ lamTilde0 κm κM : ℝ)
      (z : Fin 2 → ℝ → EuclideanSpace ℂ (Fin 2))
      (κ lamTilde : Fin 2 → Fin 2 → ℝ → ℝ),
      (0 < γ ∧ 0 < μ ∧ 0 < κm ∧ 0 < κM) ∧
      IsAsympSLSol γ μ antiHebbianLaw (fun _ _ ↦ 0) z κ lamTilde ∧
      (∀ j : Fin 2, ‖z j 0‖ = 1) ∧
      (∀ i j : Fin 2, 0 < κ i j 0) ∧
      (∀ i j : Fin 2, lamTilde i j 0 = lamTilde0) ∧
      (∀ t > 0, ∀ i j : Fin 2, lamTilde i j t = 0) ∧
      κM / 2 + 2 * |lamTilde0| < κm ∧
      κm ≤ (2 * μ / γ) * ((κM - κm + 2 * |lamTilde0|) / κM) ∧
      (∀ i j : Fin 2, κm < κ i j 0) ∧
      stateDiamSqHalf (fun j ↦ z j 0) < (2 * κm - 4 * |lamTilde0|) / κM - 1 ∧
      (∀ t ≥ 0, ∀ i j : Fin 2, κ i j t ≤ κM) ∧
      ¬ ∃ D₂ > 0, ∃ D₃ > 0, ∀ t > 0,
          stateDiamSqHalf (fun j ↦ z j t) ≤ D₂ * Real.exp (-D₃ * t) := by
  let a : ℝ := 31 / 32
  let b : ℝ := Real.sqrt (1 - a ^ 2)
  have hb_sq : b ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (by dsimp [a]; norm_num)
  let z0 : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
    fun j ↦ if j = 0 then linComb 1 0 else linComb a b
  have hz0_norm : ∀ j : Fin 2, ‖z0 j‖ = 1 :=
    forall_fin2 (norm_linComb_eq_one (by norm_num)) (norm_linComb_eq_one (by linarith [hb_sq]))
  have hD0_pair : pairDistSqHalf z0 0 1 = 1 / 32 := by
    rw [pairDistSqHalf_eq_one_sub_rePair (hz0_norm 0) (hz0_norm 1), rePair_apply,
      show z0 0 = linComb 1 0 from rfl, show z0 1 = linComb a b from rfl, inner_linComb]
    simp [a]; norm_num
  have hD0_diam : stateDiamSqHalf z0 = 1 / 32 := by
    refine le_antisymm ?_ (hD0_pair ▸ pairDistSqHalf_le_stateDiamSqHalf z0 0 1)
    rw [stateDiamSqHalf_le_iff]
    refine forall_fin2 (forall_fin2 (by simp [pairDistSqHalf_apply]) hD0_pair.le)
      (forall_fin2 ?_ (by simp [pairDistSqHalf_apply]))
    rw [pairDistSqHalf_apply, norm_sub_rev, ← pairDistSqHalf_apply]; exact hD0_pair.le
  obtain ⟨z, κ, lamTilde, hsol, hz_init, hκ_init, hlam_init⟩ :=
    exists_isAsympSLSol_antiHebbian (N := 2) (d := 1) (γ := 1) (μ := 4)
      one_pos (by norm_num) z0 hz0_norm (fun _ _ ↦ 7 / 4) (fun _ _ ↦ 0)
  have hz0 : ∀ j : Fin 2, ‖z j 0‖ = 1 := fun j ↦ by rw [hz_init j]; exact hz0_norm j
  have hnorm : ∀ j : Fin 2, ∀ t ≥ 0, ‖z j t‖ = 1 := norm_eq_one_of_isAsympSLSol hsol hz0
  have hκ_pos : ∀ i j : Fin 2, ∀ t ≥ 0, 0 < κ i j t :=
    kappa_pos_of_isAsympSLSol hsol hz0 (by norm_num)
      (fun u v _ _ ↦ antiHebbianLaw_nonneg u v) (fun i j ↦ by rw [hκ_init i j]; norm_num)
  obtain ⟨hz_cont, hκ_cont, hlam_cont, _, hκ_deriv, hlam_deriv⟩ :=
    (isAsympSLSol_iff _ _ _ _ _ _ _).mp hsol
  have hlam_zero : ∀ t ≥ 0, ∀ i j : Fin 2, lamTilde i j t = 0 := fun t ht i j ↦ by
    have hode := linear_ode_eq_exp (γ := 1) (hlam_cont i j)
      (fun s hs ↦ (hlam_deriv i j s hs).congr_deriv (by ring)) t ht
    rw [hlam_init i j, zero_mul] at hode; exact hode
  have hκ_symm : ∀ t ≥ 0, κ 1 0 t = κ 0 1 t := fun t ht ↦ by
    have hode := linear_ode_eq_exp (y := fun s ↦ κ 1 0 s - κ 0 1 s) (γ := 1)
      ((hκ_cont 1 0).sub (hκ_cont 0 1)) (fun s hs ↦ ((hκ_deriv 1 0 s hs).sub
        (hκ_deriv 0 1 s hs)).congr_deriv (by rw [antiHebbianLaw_symm (z 1 s) (z 0 s)]; ring)) t ht
    rw [hκ_init 1 0, hκ_init 0 1, sub_self, zero_mul] at hode; exact sub_eq_zero.mp hode
  let D : ℝ → ℝ := fun t ↦ pairDistSqHalf (fun l ↦ z l t) 0 1
  have hD_cont : ContinuousOn D (Ici 0) := by
    have hpow : ContinuousOn (fun t ↦ ‖z 0 t - z 1 t‖ ^ 2 / 2) (Ici 0) :=
      ((continuous_pow 2).comp_continuousOn ((hz_cont 0).sub (hz_cont 1)).norm).div_const 2
    simpa only [D, pairDistSqHalf_apply] using hpow
  have hD0 : D 0 = 1 / 32 := by
    simp only [D, show (fun l ↦ z l 0) = z0 from funext hz_init]; exact hD0_pair
  have hD_deriv : ∀ t > 0, HasDerivAt D (-κ 0 1 t * (2 - D t) * D t) t := fun t ht ↦ by
    refine (hasDerivAt_pairDistSqHalf_asympSL hsol hz0 0 1 ht).congr_deriv ?_
    have h10 : pairDistSqHalf (fun l ↦ z l t) 1 0 = D t := by
      simp only [D, pairDistSqHalf_apply, norm_sub_rev]
    have hdiag : ∀ l : Fin 2, pairDistSqHalf (fun m ↦ z m t) l l = 0 :=
      fun _ ↦ by simp [pairDistSqHalf_apply]
    simp only [Fin.sum_univ_two, Fin.isValue, hlam_zero t ht.le, zero_mul, add_zero, mul_zero,
      hκ_symm t ht.le, h10, hdiag 0, hdiag 1]
    dsimp [D]; ring
  have hD_anti : AntitoneOn D (Ici 0) := by
    refine antitoneOn_Ici_of_hasDerivAt_nonpos hD_cont hD_deriv fun t ht ↦ ?_
    have hle2 : D t ≤ 2 := by
      simp only [D, pairDistSqHalf_apply]
      linarith [norm_sub_sq_le_four (hnorm 0 t ht.le) (hnorm 1 t ht.le)]
    have hprod_nn : 0 ≤ κ 0 1 t * ((2 - D t) * D t) :=
      mul_nonneg (hκ_pos 0 1 t ht.le).le (mul_nonneg (by linarith) (pairDistSqHalf_nonneg _ 0 1))
    linarith [show -κ 0 1 t * (2 - D t) * D t = -(κ 0 1 t * ((2 - D t) * D t)) by ring]
  have hκ_upper : ∀ t ≥ 0, ∀ i j : Fin 2, κ i j t ≤ 2 := fun t ht i j ↦ by
    have hup := linear_ode_const_upper (γ := 1) (C := 1 / 4) one_ne_zero (hκ_cont i j)
      (fun s hs ↦ hκ_deriv i j s hs) (fun s hs ↦ by
        have hDs : D s ≤ 1 / 32 := hD0 ▸ hD_anti (mem_Ici.mpr le_rfl) hs.le hs.le
        simp only [D, pairDistSqHalf_apply] at hDs
        have hΓ : ∀ a b : Fin 2, antiHebbianLaw (z a s) (z b s) ≤ 1 / 16 :=
          forall_fin2 (forall_fin2 (by simp [antiHebbianLaw_apply])
              (by rw [antiHebbianLaw_apply]; linarith))
            (forall_fin2 (by rw [antiHebbianLaw_apply, norm_sub_rev]; linarith)
              (by simp [antiHebbianLaw_apply]))
        linarith [hΓ i j]) t ht
    rw [hκ_init i j] at hup
    nlinarith [Real.exp_pos (-1 * t), Real.exp_le_one_iff.mpr (by linarith : -1 * t ≤ 0)]
  refine ⟨1, 4, 0, 3 / 2, 2, z, κ, lamTilde, by norm_num, hsol, hz0,
    fun i j ↦ by rw [hκ_init i j]; norm_num, hlam_init, fun t ht i j ↦ hlam_zero t ht.le i j,
    by norm_num, by norm_num, fun i j ↦ by rw [hκ_init i j]; norm_num,
    by rw [show (fun j ↦ z j 0) = z0 from funext hz_init, hD0_diam]; norm_num, hκ_upper, ?_⟩
  rintro ⟨D₂, hD₂, D₃, hD₃, hexp_decay⟩
  let Φ : ℝ → ℝ := fun t ↦ -κ 0 1 t - (8 * D₂ / D₃) * Real.exp (-D₃ * t)
  let Φ' : ℝ → ℝ := fun t ↦ κ 0 1 t - 8 * D t + 8 * D₂ * Real.exp (-D₃ * t)
  have hΦ_cont : ContinuousOn Φ (Ici 0) := (hκ_cont 0 1).neg.sub
    (continuousOn_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)
      ).continuousOn)
  have hΦ_deriv : ∀ t > 0, HasDerivAt Φ (Φ' t) t := fun t ht ↦ by
    have hd1 : HasDerivAt (κ 0 1) (-κ 0 1 t + 8 * D t) t := (hκ_deriv 0 1 t ht).congr_deriv
      (by simp only [D, pairDistSqHalf_apply, antiHebbianLaw_apply]; ring)
    have hexp : HasDerivAt (fun s ↦ Real.exp (-D₃ * s)) (Real.exp (-D₃ * t) * (-D₃)) t :=
      (((hasDerivAt_id' t).const_mul (-D₃)).exp).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun s ↦ (8 * D₂ / D₃) * Real.exp (-D₃ * s))
        (-8 * D₂ * Real.exp (-D₃ * t)) t :=
      (hexp.const_mul (8 * D₂ / D₃)).congr_deriv (by field_simp [hD₃.ne'])
    exact (hd1.neg.sub hd2).congr_deriv (by dsimp [Φ']; ring)
  let Ψ : ℝ → ℝ := fun t ↦ Real.exp (2 * Φ t) * D t
  have hΨ_cont : ContinuousOn Ψ (Ici 0) :=
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hΦ_cont)).mul hD_cont
  have hΨ_mono : MonotoneOn Ψ (Ici 0) := by
    refine monotoneOn_Ici_of_hasDerivAt_nonneg hΨ_cont
      (fun t ht ↦ (((hΦ_deriv t ht).const_mul 2).exp).mul (hD_deriv t ht)) fun t ht ↦ ?_
    have hDt_le : D t ≤ D₂ * Real.exp (-D₃ * t) :=
      (pairDistSqHalf_le_stateDiamSqHalf (fun j ↦ z j t) 0 1).trans (hexp_decay t ht)
    have hΦ'_ge : κ 0 1 t ≤ Φ' t := by dsimp [Φ']; linarith
    have hinner_nn : 0 ≤ 2 * Φ' t * D t + (-κ 0 1 t * (2 - D t) * D t) := by
      have h1 : 0 ≤ D t := pairDistSqHalf_nonneg _ 0 1
      have h2 : 0 < κ 0 1 t := hκ_pos 0 1 t ht.le
      have hsq : 0 ≤ κ 0 1 t * D t ^ 2 := by positivity
      nlinarith
    rw [show Real.exp (2 * Φ t) * (2 * Φ' t) * D t +
        Real.exp (2 * Φ t) * (-κ 0 1 t * (2 - D t) * D t) =
        Real.exp (2 * Φ t) * (2 * Φ' t * D t + (-κ 0 1 t * (2 - D t) * D t)) by ring]
    exact mul_nonneg (Real.exp_pos _).le hinner_nn
  set c : ℝ := Ψ 0
  have hc_pos : 0 < c := by dsimp [c, Ψ]; rw [hD0]; positivity
  let T : ℝ := (D₂ / c + 1) / D₃
  have hT_pos : 0 < T := by positivity
  have hc_le_ΨT : c ≤ Ψ T := hΨ_mono (mem_Ici.mpr le_rfl) hT_pos.le hT_pos.le
  have hΦT_neg : 2 * Φ T < 0 := by
    dsimp [Φ]
    have h2 : 0 < (8 * D₂ / D₃) * Real.exp (-D₃ * T) := by positivity
    linarith [hκ_pos 0 1 T hT_pos.le]
  have hΨT_le_DT : Ψ T ≤ D T := by
    dsimp [Ψ]
    nlinarith [Real.exp_le_one_iff.mpr hΦT_neg.le, pairDistSqHalf_nonneg (fun l ↦ z l T) 0 1]
  have hc_le_exp : c ≤ D₂ * Real.exp (-D₃ * T) := hc_le_ΨT.trans (hΨT_le_DT.trans
    ((pairDistSqHalf_le_stateDiamSqHalf (fun j ↦ z j T) 0 1).trans (hexp_decay T hT_pos)))
  have hprod_le : c * Real.exp (D₃ * T) ≤ D₂ := by
    calc c * Real.exp (D₃ * T)
        ≤ (D₂ * Real.exp (-D₃ * T)) * Real.exp (D₃ * T) :=
          mul_le_mul_of_nonneg_right hc_le_exp (Real.exp_pos _).le
      _ = D₂ := by rw [mul_assoc, ← Real.exp_add, show -D₃ * T + D₃ * T = 0 by ring, Real.exp_zero,
          mul_one]
  have hDT : D₃ * T = D₂ / c + 1 := by dsimp [T]; exact mul_div_cancel₀ _ hD₃.ne'
  have hlin_growth : D₂ / c + 2 ≤ Real.exp (D₃ * T) := by linarith [Real.add_one_le_exp (D₃ * T)]
  have hcontra : D₂ + 2 * c ≤ c * Real.exp (D₃ * T) := by
    calc D₂ + 2 * c = c * (D₂ / c + 2) := by field_simp [hc_pos.ne']
      _ ≤ c * Real.exp (D₃ * T) := mul_le_mul_of_nonneg_left hlin_growth hc_pos.le
  linarith

end CounterexampleProp51

end Papers.arxiv_2101_03450
