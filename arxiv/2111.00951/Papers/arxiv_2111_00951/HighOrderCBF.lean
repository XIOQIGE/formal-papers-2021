module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Freire, Xiangru Xu, "Flatness-based
   Quadcopter Trajectory Planning and Tracking with Continuous-time Safety Guarantees",
   arXiv:2111.00951 (v1), https://arxiv.org/abs/2111.00951, DOI:
   https://doi.org/10.1109/TCST.2023.3250954. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_00951.QuadcopterModel
public import Papers.arxiv_2111_00951.SafetyTrackingQP
public import PaperLib.Analysis.ODE.LyapunovComparison
public import Mathlib.Algebra.Polynomial.Coeff

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FinCases

/-!
# Time-Varying High-Order Control Barrier Functions (`Section II.C`)

This module formalizes Section II.C of Freire and Xu (`arXiv:2111.00951v1`):

1. **Modified Lie derivatives and relative degree**: `modLieDerivStep`, `modLieDeriv`
   (`\bar L_f^i h`), `lieDeriv` (`L_g \varphi`), and `HasRelativeDegree` for a time-varying
   control-affine system `\dot x = f(t, x) + g(t, x) u` (`\eqref{eqn:controlsys}`).
2. **High-order CBFs (`Definition 2`) and forward invariance (`Lemma`)**: characteristic
polynomial `charPolyOfRoots`, `cbfPolyCoeffs`, `cbfEta`,
   `HasNonnegSup` (faithfully capturing `\sup_{u \in U} \ge 0` without `sSup` junk values),
   admissible input set `cbfAdmissibleSet` (`\mathcal{K}_h(t, x)`), `IsHighOrderCBF`,
   lifted barrier functions `nuFunc` (`\eqref{liftedh}`), polynomial sum expansion `nuFunc_eq_sum`,
   and `highOrderCBF_invariant` proved via backward induction and
   `ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul`.
3. **Order-2 double-integrator instantiation (`Section V`)**: instantiation of `HasRelativeDegree`
   and `IsHighOrderCBF` on `(doubleIntF, doubleIntG q)` for `hUpper` and `hLower`, and exact
   coincidence `mem_cbfFeasibleSet_iff_admissibleSets` with `cbfFeasibleSet`.
-/

@[expose] public section

open Real Set
open scoped Polynomial

namespace Papers.arxiv_2111_00951

/-! ### 1. Modified Lie Derivatives and Relative Degree -/

/-- One step of the time-varying modified Lie derivative `(\partial/\partial t + L_f) \varphi`
along `f` on `ℝ × (Fin n → ℝ)`. -/
noncomputable def modLieDerivStep {n : ℕ}
    (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (φ : ℝ → (Fin n → ℝ) → ℝ) (t : ℝ) (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ (Function.uncurry φ) (t, x) (1, f t x)

theorem modLieDerivStep_def {n : ℕ}
    (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (φ : ℝ → (Fin n → ℝ) → ℝ) (t : ℝ) (x : Fin n → ℝ) :
    modLieDerivStep f φ t x = fderiv ℝ (Function.uncurry φ) (t, x) (1, f t x) := rfl

/-- Iterated time-varying modified Lie derivative `\bar L_f^i h = (\partial/\partial t + L_f)^i h`.
-/
noncomputable def modLieDeriv {n : ℕ}
    (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (h : ℝ → (Fin n → ℝ) → ℝ) : ℕ → ℝ → (Fin n → ℝ) → ℝ
  | 0 => h
  | i + 1 => modLieDerivStep f (modLieDeriv f h i)

@[simp] theorem modLieDeriv_zero {n : ℕ}
    (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (h : ℝ → (Fin n → ℝ) → ℝ) :
    modLieDeriv f h 0 = h := rfl

@[simp] theorem modLieDeriv_succ {n : ℕ}
    (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (h : ℝ → (Fin n → ℝ) → ℝ) (i : ℕ) :
    modLieDeriv f h (i + 1) = modLieDerivStep f (modLieDeriv f h i) := rfl

/-- Spatial Lie derivative `L_g \varphi(t, x) = (\partial \varphi/\partial x)(t, x) g(t, x)`. -/
noncomputable def lieDeriv {n : ℕ}
    (g : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (φ : ℝ → (Fin n → ℝ) → ℝ) (t : ℝ) (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ (Function.uncurry φ) (t, x) (0, g t x)

theorem lieDeriv_def {n : ℕ}
    (g : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (φ : ℝ → (Fin n → ℝ) → ℝ) (t : ℝ) (x : Fin n → ℝ) :
    lieDeriv g φ t x = fderiv ℝ (Function.uncurry φ) (t, x) (0, g t x) := rfl

theorem lieDeriv_eq_fderiv_space {n : ℕ}
    {g : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {φ : ℝ → (Fin n → ℝ) → ℝ}
    {t : ℝ} {x : Fin n → ℝ}
    (hdiff : DifferentiableAt ℝ (Function.uncurry φ) (t, x)) :
    lieDeriv g φ t x = fderiv ℝ (φ t) x (g t x) := by
  have hcomp : HasFDerivAt (fun y ↦ φ t y)
      ((fderiv ℝ (Function.uncurry φ) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ (Fin n → ℝ)))
      x :=
    hdiff.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
  rw [lieDeriv_def, hcomp.fderiv]
  rfl

/-- Well-defined global relative degree `r ≥ 1` of `h` for `\dot x = f(t, x) + g(t, x) u`:
`h` is `C^r` (in the sense that `\bar L_f^j h` is differentiable for `j < r`),
`L_g \bar L_f^j h = 0` for `j < r - 1`, and `L_g \bar L_f^{r-1} h ≠ 0`. -/
structure HasRelativeDegree {n : ℕ}
    (f g : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (h : ℝ → (Fin n → ℝ) → ℝ) (r : ℕ) : Prop where
  hpos : 0 < r
  hdiff : ∀ j < r, Differentiable ℝ (Function.uncurry (modLieDeriv f h j))
  hzero : ∀ j < r - 1, ∀ (t : ℝ) (x : Fin n → ℝ), lieDeriv g (modLieDeriv f h j) t x = 0
  hne : ∀ (t : ℝ) (x : Fin n → ℝ), lieDeriv g (modLieDeriv f h (r - 1)) t x ≠ 0

/-! ### 2. High-Order CBF (`Definition 2`) and Forward Invariance (`Lemma thm:zcbf`) -/

/-- Characteristic polynomial `p_0^r(\lambda) = \prod_{j=0}^{r-1} (\lambda + \lambda_j)`. -/
noncomputable def charPolyOfRoots (r : ℕ) (lam : Fin r → ℝ) : ℝ[X] :=
  ∏ j : Fin r, (Polynomial.X + Polynomial.C (lam j))

theorem charPolyOfRoots_def (r : ℕ) (lam : Fin r → ℝ) :
    charPolyOfRoots r lam = ∏ j : Fin r, (Polynomial.X + Polynomial.C (lam j)) := rfl

/-- Prefix polynomial `\prod_{j < k} (X + \lambda_j)` used in `nuFunc_eq_sum`. -/
noncomputable def prefixPoly (r : ℕ) (lam : Fin r → ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | k + 1 =>
      let l : ℝ := if hk : k < r then lam ⟨k, hk⟩ else 0
      prefixPoly r lam k * (Polynomial.X + Polynomial.C l)

@[simp] theorem prefixPoly_zero (r : ℕ) (lam : Fin r → ℝ) : prefixPoly r lam 0 = 1 := rfl

@[simp] theorem prefixPoly_succ (r : ℕ) (lam : Fin r → ℝ) (k : ℕ) :
    prefixPoly r lam (k + 1) =
      prefixPoly r lam k * (Polynomial.X + Polynomial.C (if hk : k < r then lam ⟨k, hk⟩ else 0)) :=
  rfl

private lemma prefixPoly_eq_prod {r : ℕ} (lam : Fin r → ℝ) :
    ∀ k (hk : k ≤ r),
      prefixPoly r lam k =
        ∏ j : Fin k, (Polynomial.X + Polynomial.C (lam ⟨j.1, lt_of_lt_of_le j.2 hk⟩))
  | 0, _ => by simp
  | k + 1, hk => by
      have hk' : k ≤ r := Nat.le_of_succ_le hk
      have hk_lt : k < r := hk
      rw [prefixPoly_succ, Fin.prod_univ_castSucc, prefixPoly_eq_prod lam k hk']
      simp [hk_lt]

theorem prefixPoly_top_eq_charPolyOfRoots (r : ℕ) (lam : Fin r → ℝ) :
    prefixPoly r lam r = charPolyOfRoots r lam := by
  rw [prefixPoly_eq_prod lam r le_rfl, charPolyOfRoots_def]

private lemma coeff_prefixPoly_gt {r : ℕ} (lam : Fin r → ℝ) :
    ∀ k m, k < m → (prefixPoly r lam k).coeff m = 0
  | 0, m, hm => by
      rw [prefixPoly_zero, Polynomial.coeff_one]
      simp [Nat.ne_of_gt hm]
  | k + 1, 0, hm => by omega
  | k + 1, m + 1, hm => by
      rw [prefixPoly_succ, mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_X,
        Polynomial.coeff_mul_C, coeff_prefixPoly_gt lam k m (by omega),
        coeff_prefixPoly_gt lam k (m + 1) (by omega)]
      ring

private lemma coeff_prefixPoly_self {r : ℕ} (lam : Fin r → ℝ) :
    ∀ k, (prefixPoly r lam k).coeff k = 1
  | 0 => by simp
  | k + 1 => by
      rw [prefixPoly_succ, mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_X,
        Polynomial.coeff_mul_C, coeff_prefixPoly_self lam k,
        coeff_prefixPoly_gt lam k (k + 1) (Nat.lt_succ_self k)]
      ring

theorem coeff_charPolyOfRoots_top (r : ℕ) (lam : Fin r → ℝ) :
    (charPolyOfRoots r lam).coeff r = 1 := by
  rw [← prefixPoly_top_eq_charPolyOfRoots, coeff_prefixPoly_self]

/-- Coefficient vector `a = (a_1, \dots, a_r)^T \in \mathbb{R}^r` of
`p_0^r(\lambda) = \lambda^r + a_1 \lambda^{r-1} + \dots + a_r`. -/
noncomputable def cbfPolyCoeffs (r : ℕ) (lam : Fin r → ℝ) (m : Fin r) : ℝ :=
  (charPolyOfRoots r lam).coeff (r - 1 - m.1)

theorem cbfPolyCoeffs_def (r : ℕ) (lam : Fin r → ℝ) (m : Fin r) :
    cbfPolyCoeffs r lam m = (charPolyOfRoots r lam).coeff (r - 1 - m.1) := rfl

/-- Stack vector `\eta(t, x) = (\bar L_f^{r-1} h, \dots, h)^T \in \mathbb{R}^r`
(`Definition 2`). -/
noncomputable def cbfEta {n : ℕ} (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (h : ℝ → (Fin n → ℝ) → ℝ) (r : ℕ) (t : ℝ) (x : Fin n → ℝ) (m : Fin r) : ℝ :=
  modLieDeriv f h (r - 1 - m.1) t x

theorem cbfEta_def {n : ℕ} (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (h : ℝ → (Fin n → ℝ) → ℝ) (r : ℕ) (t : ℝ) (x : Fin n → ℝ) (m : Fin r) :
    cbfEta f h r t x m = modLieDeriv f h (r - 1 - m.1) t x := rfl

/-- Scalar CBF condition expression
`L_g \bar L_f^{r-1} h(t, x) u + \bar L_f^r h(t, x) + a^T \eta(t, x)` in `\eqref{ineq:ZCBF2}`. -/
noncomputable def cbfConditionVal {n : ℕ} (f g : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (h : ℝ → (Fin n → ℝ) → ℝ) (r : ℕ) (lam : Fin r → ℝ)
    (t : ℝ) (x : Fin n → ℝ) (u : ℝ) : ℝ :=
  lieDeriv g (modLieDeriv f h (r - 1)) t x * u + modLieDeriv f h r t x +
    ∑ m : Fin r, cbfPolyCoeffs r lam m * cbfEta f h r t x m

theorem cbfConditionVal_def {n : ℕ} (f g : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (h : ℝ → (Fin n → ℝ) → ℝ) (r : ℕ) (lam : Fin r → ℝ)
    (t : ℝ) (x : Fin n → ℝ) (u : ℝ) :
    cbfConditionVal f g h r lam t x u =
      lieDeriv g (modLieDeriv f h (r - 1)) t x * u + modLieDeriv f h r t x +
        ∑ m : Fin r, cbfPolyCoeffs r lam m * cbfEta f h r t x m := rfl

/-- Admissible input set `\mathcal{K}_h(t, x) = \{u \in U \mid cbfConditionVal \ge 0\}`. -/
def cbfAdmissibleSet {n : ℕ} (f g : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (h : ℝ → (Fin n → ℝ) → ℝ) (U : Set ℝ) (r : ℕ) (lam : Fin r → ℝ)
    (t : ℝ) (x : Fin n → ℝ) : Set ℝ :=
  {u ∈ U | 0 ≤ cbfConditionVal f g h r lam t x u}

@[simp] theorem mem_cbfAdmissibleSet_iff {n : ℕ} (f g : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (h : ℝ → (Fin n → ℝ) → ℝ) (U : Set ℝ) (r : ℕ) (lam : Fin r → ℝ)
    (t : ℝ) (x : Fin n → ℝ) (u : ℝ) :
    u ∈ cbfAdmissibleSet f g h U r lam t x ↔
      u ∈ U ∧ 0 ≤ cbfConditionVal f g h r lam t x u := Iff.rfl

/-- Exact real supremum condition `\sup S \ge 0` in `[-\infty, +\infty]`, avoiding Lean's
totalization `sSup \emptyset = 0` and `sSup Set.univ = 0`. -/
def HasNonnegSup (S : Set ℝ) : Prop :=
  S.Nonempty ∧ (BddAbove S → 0 ≤ sSup S)

theorem hasNonnegSup_iff_forall_lt (S : Set ℝ) :
    HasNonnegSup S ↔ ∀ ε > 0, ∃ y ∈ S, -ε < y := by
  constructor
  · rintro ⟨hne, hsup⟩ ε hε
    by_cases hbdd : BddAbove S
    · have hlt : -ε < sSup S := by linarith [hsup hbdd]
      exact (lt_csSup_iff hbdd hne).mp hlt
    · rw [not_bddAbove_iff] at hbdd
      exact hbdd (-ε)
  · intro h
    obtain ⟨y₀, hy₀, _⟩ := h 1 zero_lt_one
    refine ⟨⟨y₀, hy₀⟩, fun hbdd ↦ ?_⟩
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨y, hyS, hy⟩ := h ε hε
    have hys : y ≤ sSup S := le_csSup hbdd hyS
    linarith

theorem hasNonnegSup_of_mem {S : Set ℝ} {y : ℝ} (hy : y ∈ S) (hy0 : 0 ≤ y) :
    HasNonnegSup S :=
  ⟨⟨y, hy⟩, fun hbdd ↦ hy0.trans (le_csSup hbdd hy)⟩

theorem bddAbove_cbf_sup_nonneg_of_nonempty {n : ℕ}
    (f g : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (h : ℝ → (Fin n → ℝ) → ℝ)
    (U : Set ℝ) (r : ℕ) (lam : Fin r → ℝ) (t : ℝ) (x : Fin n → ℝ)
    (hne : (cbfAdmissibleSet f g h U r lam t x).Nonempty)
    (hbdd : BddAbove (cbfConditionVal f g h r lam t x '' U)) :
    0 ≤ sSup (cbfConditionVal f g h r lam t x '' U) := by
  obtain ⟨u, huU, hu0⟩ := hne
  exact hu0.trans (le_csSup hbdd ⟨u, huU, rfl⟩)

/-- **Definition 2**: `h` of relative degree `r` is a high-order CBF on
`U` with negative polynomial roots `-\lambda_j < 0` (`0 < \lambda_j`) if `\eqref{ineq:ZCBF2}`
holds for all `t \ge 0` and `x \in \mathbb{R}^n`. -/
structure IsHighOrderCBF {n : ℕ} (f g : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (h : ℝ → (Fin n → ℝ) → ℝ) (U : Set ℝ) (r : ℕ) (lam : Fin r → ℝ) : Prop where
  hrel : HasRelativeDegree f g h r
  hlam : ∀ j : Fin r, 0 < lam j
  hsup : ∀ t ≥ 0, ∀ x : Fin n → ℝ,
    HasNonnegSup (cbfConditionVal f g h r lam t x '' U)

/-- Unconstrained control `U = Set.univ` plus relative degree `r` always yields nonempty
admissible set `\mathcal{K}_h(t, x)` and hence `HasNonnegSup`. -/
theorem nonempty_cbfAdmissibleSet_of_hasRelativeDegree_univ {n : ℕ}
    {f g : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {h : ℝ → (Fin n → ℝ) → ℝ} {r : ℕ}
    (hrel : HasRelativeDegree f g h r) (lam : Fin r → ℝ) (t : ℝ) (x : Fin n → ℝ) :
    (cbfAdmissibleSet f g h Set.univ r lam t x).Nonempty := by
  let c : ℝ := lieDeriv g (modLieDeriv f h (r - 1)) t x
  let b : ℝ := modLieDeriv f h r t x + ∑ m : Fin r, cbfPolyCoeffs r lam m * cbfEta f h r t x m
  have hc : c ≠ 0 := hrel.hne t x
  refine ⟨-(b / c), trivial, ?_⟩
  rw [cbfConditionVal_def]
  have hzero : c * -(b / c) + b = 0 := by field_simp [hc]; ring
  dsimp only [c, b] at hzero
  linarith

/-- Lifted CBF sequence `\nu_k` in `\eqref{liftedh}`: `\nu_0 = h`,
`\nu_{k+1} = (\partial/\partial t + L_f + \lambda_k) \nu_k`. -/
noncomputable def nuFunc {n : ℕ} (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (h : ℝ → (Fin n → ℝ) → ℝ) (r : ℕ) (lam : Fin r → ℝ) :
    ℕ → ℝ → (Fin n → ℝ) → ℝ
  | 0 => h
  | k + 1 => fun t x ↦
      let l : ℝ := if hk : k < r then lam ⟨k, hk⟩ else 0
      modLieDerivStep f (nuFunc f h r lam k) t x + l * nuFunc f h r lam k t x

@[simp] theorem nuFunc_zero {n : ℕ} (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (h : ℝ → (Fin n → ℝ) → ℝ) (r : ℕ) (lam : Fin r → ℝ) :
    nuFunc f h r lam 0 = h := rfl

private lemma nuFunc_succ_of_lt {n : ℕ} (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (h : ℝ → (Fin n → ℝ) → ℝ) {r : ℕ} (lam : Fin r → ℝ) {k : ℕ} (hk : k < r)
    (t : ℝ) (x : Fin n → ℝ) :
    nuFunc f h r lam (k + 1) t x =
      modLieDerivStep f (nuFunc f h r lam k) t x + lam ⟨k, hk⟩ * nuFunc f h r lam k t x := by
  simp [nuFunc, hk]

private lemma hasFDerivAt_sum_mul {n : ℕ}
    {c : ℕ → ℝ} {φ : ℕ → ℝ → (Fin n → ℝ) → ℝ}
    {t : ℝ} {x : Fin n → ℝ} (s : Finset ℕ)
    (hd : ∀ j ∈ s, DifferentiableAt ℝ (Function.uncurry (φ j)) (t, x)) :
    HasFDerivAt (fun p : ℝ × (Fin n → ℝ) ↦ ∑ j ∈ s, c j * Function.uncurry (φ j) p)
      (∑ j ∈ s, c j • fderiv ℝ (Function.uncurry (φ j)) (t, x)) (t, x) := by
  exact HasFDerivAt.fun_sum fun j hj ↦ (hd j hj).hasFDerivAt.const_mul (c j)

/-- Polynomial expansion of `\nu_k` for `k \le r`:
`\nu_k(t, x) = \sum_{j=0}^k (\mathrm{prefixPoly}\; r\; \lambda\; k)_j \bar L_f^j h(t, x)`. -/
theorem nuFunc_eq_sum {n : ℕ} {f g : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {h : ℝ → (Fin n → ℝ) → ℝ} {r : ℕ} (hrel : HasRelativeDegree f g h r)
    (lam : Fin r → ℝ) :
    ∀ k ≤ r, ∀ (t : ℝ) (x : Fin n → ℝ),
      nuFunc f h r lam k t x =
        ∑ j ∈ Finset.range (k + 1), (prefixPoly r lam k).coeff j * modLieDeriv f h j t x
  | 0, _, t, x => by simp
  | k + 1, hk, t, x => by
      have hk_le : k ≤ r := Nat.le_of_succ_le hk
      have hk_lt : k < r := hk
      have ih_fun : Function.uncurry (nuFunc f h r lam k) =
          fun p : ℝ × (Fin n → ℝ) ↦
            ∑ j ∈ Finset.range (k + 1),
              (prefixPoly r lam k).coeff j * Function.uncurry (modLieDeriv f h j) p := by
        ext ⟨s, y⟩
        exact nuFunc_eq_sum hrel lam k hk_le s y
      have hd_terms : ∀ j ∈ Finset.range (k + 1),
          DifferentiableAt ℝ (Function.uncurry (modLieDeriv f h j)) (t, x) := fun j hj ↦
        hrel.hdiff j (lt_of_lt_of_le (Finset.mem_range.mp hj) hk) (t, x)
      have hfderiv_nu := hasFDerivAt_sum_mul (Finset.range (k + 1)) hd_terms (c := fun j ↦
        (prefixPoly r lam k).coeff j)
      have hstep : modLieDerivStep f (nuFunc f h r lam k) t x =
          ∑ j ∈ Finset.range (k + 1),
            (prefixPoly r lam k).coeff j * modLieDeriv f h (j + 1) t x := by
        rw [modLieDerivStep_def, ih_fun, hfderiv_nu.fderiv]
        simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rfl
      have hnu_k := nuFunc_eq_sum hrel lam k hk_le t x
      let l : ℝ := lam ⟨k, hk_lt⟩
      have hnu_val := nuFunc_succ_of_lt f h lam hk_lt t x
      rw [hnu_val, hstep, hnu_k, Finset.mul_sum]
      have hrhs : ∑ j ∈ Finset.range (k + 2),
            (prefixPoly r lam (k + 1)).coeff j * modLieDeriv f h j t x =
          (∑ j ∈ Finset.range (k + 1),
            (prefixPoly r lam k).coeff j * modLieDeriv f h (j + 1) t x) +
          ∑ j ∈ Finset.range (k + 1),
            l * ((prefixPoly r lam k).coeff j * modLieDeriv f h j t x) := by
        rw [Finset.sum_range_succ']
        have hhead : (prefixPoly r lam (k + 1)).coeff 0 = (prefixPoly r lam k).coeff 0 * l := by
          rw [prefixPoly_succ]
          simp only [hk_lt, ↓reduceDIte, mul_add, Polynomial.coeff_add,
            Polynomial.coeff_mul_X_zero, zero_add, Polynomial.coeff_mul_C]
          rfl
        have htail : ∀ j ∈ Finset.range (k + 1),
            (prefixPoly r lam (k + 1)).coeff (j + 1) * modLieDeriv f h (j + 1) t x =
              (prefixPoly r lam k).coeff j * modLieDeriv f h (j + 1) t x +
              l * ((prefixPoly r lam k).coeff (j + 1) * modLieDeriv f h (j + 1) t x) := by
          intro j _
          rw [prefixPoly_succ]
          simp only [hk_lt, ↓reduceDIte, mul_add, Polynomial.coeff_add,
            Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]
          change ((prefixPoly r lam k).coeff j + (prefixPoly r lam k).coeff (j + 1) * l) *
              modLieDeriv f h (j + 1) t x = _
          ring
        rw [hhead, Finset.sum_congr rfl htail, Finset.sum_add_distrib]
        have hzero : l * ((prefixPoly r lam k).coeff (k + 1) * modLieDeriv f h (k + 1) t x) =
            0 := by
          rw [coeff_prefixPoly_gt lam k (k + 1) (Nat.lt_succ_self k), zero_mul, mul_zero]
        have hshift : ∑ j ∈ Finset.range (k + 1),
              l * ((prefixPoly r lam k).coeff j * modLieDeriv f h j t x) =
            (∑ j ∈ Finset.range k,
              l * ((prefixPoly r lam k).coeff (j + 1) * modLieDeriv f h (j + 1) t x)) +
              l * ((prefixPoly r lam k).coeff 0 * modLieDeriv f h 0 t x) :=
          Finset.sum_range_succ'
            (fun j ↦ l * ((prefixPoly r lam k).coeff j * modLieDeriv f h j t x)) k
        have hshift2 : ∑ j ∈ Finset.range (k + 1),
              l * ((prefixPoly r lam k).coeff (j + 1) * modLieDeriv f h (j + 1) t x) =
            ∑ j ∈ Finset.range k,
              l * ((prefixPoly r lam k).coeff (j + 1) * modLieDeriv f h (j + 1) t x) := by
          rw [Finset.sum_range_succ, hzero, add_zero]
        rw [hshift, hshift2]
        ring
      exact hrhs.symm

private lemma continuousOn_sum_range {s : Set ℝ} {φ : ℕ → ℝ → ℝ} :
    ∀ m : ℕ, (∀ j < m, ContinuousOn (φ j) s) →
      ContinuousOn (fun t ↦ ∑ j ∈ Finset.range m, φ j t) s
  | 0, _ => by simp [continuousOn_const]
  | m + 1, h => by
      simp only [Finset.sum_range_succ]
      exact (continuousOn_sum_range m fun j hj ↦ h j (Nat.lt_succ_of_lt hj)).add
        (h m (Nat.lt_succ_self m))

private lemma continuousOn_nuFunc_comp {n : ℕ}
    {f g : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {h : ℝ → (Fin n → ℝ) → ℝ} {r : ℕ}
    (hrel : HasRelativeDegree f g h r) (lam : Fin r → ℝ) {k : ℕ} (hk : k < r)
    {x : ℝ → Fin n → ℝ} (hx_c : ContinuousOn x (Set.Ici 0)) :
    ContinuousOn (fun s ↦ nuFunc f h r lam k s (x s)) (Set.Ici 0) := by
  have heq : (fun s ↦ nuFunc f h r lam k s (x s)) =
      fun s ↦ ∑ j ∈ Finset.range (k + 1),
        (prefixPoly r lam k).coeff j * Function.uncurry (modLieDeriv f h j) (s, x s) :=
    funext fun s ↦ nuFunc_eq_sum hrel lam k hk.le s (x s)
  rw [heq]
  refine continuousOn_sum_range (k + 1) fun j hj ↦ ?_
  have hj_lt : j < r := lt_of_lt_of_le hj hk
  have hcomp : ContinuousOn (fun s ↦ Function.uncurry (modLieDeriv f h j) (s, x s)) (Set.Ici 0) :=
    (hrel.hdiff j hj_lt).continuous.comp_continuousOn (continuousOn_id.prodMk hx_c)
  exact continuousOn_const.mul hcomp

private lemma hasDerivWithinAt_nuFunc_comp {n : ℕ}
    {f g : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {h : ℝ → (Fin n → ℝ) → ℝ} {r : ℕ}
    (hrel : HasRelativeDegree f g h r) (lam : Fin r → ℝ) {k : ℕ} (hk : k < r)
    {x : ℝ → Fin n → ℝ} {u : ℝ → (Fin n → ℝ) → ℝ} {t : ℝ}
    (hx_d : HasDerivWithinAt x (f t (x t) + u t (x t) • g t (x t)) (Set.Ici t) t) :
    HasDerivWithinAt (fun s ↦ nuFunc f h r lam k s (x s))
      (modLieDerivStep f (nuFunc f h r lam k) t (x t) +
        u t (x t) * (∑ j ∈ Finset.range (k + 1),
          (prefixPoly r lam k).coeff j * lieDeriv g (modLieDeriv f h j) t (x t)))
      (Set.Ici t) t := by
  have heq : (fun s ↦ nuFunc f h r lam k s (x s)) =
      fun s ↦ ∑ j ∈ Finset.range (k + 1),
        (prefixPoly r lam k).coeff j * Function.uncurry (modLieDeriv f h j) (s, x s) :=
    funext fun s ↦ nuFunc_eq_sum hrel lam k hk.le s (x s)
  have hpath : HasDerivWithinAt (fun s : ℝ ↦ (s, x s))
      (1, f t (x t) + u t (x t) • g t (x t)) (Set.Ici t) t :=
    (hasDerivWithinAt_id t (Set.Ici t)).prodMk hx_d
  have hterm : ∀ j ∈ Finset.range (k + 1),
      HasDerivWithinAt (fun s ↦ (prefixPoly r lam k).coeff j *
        Function.uncurry (modLieDeriv f h j) (s, x s))
        ((prefixPoly r lam k).coeff j * (modLieDeriv f h (j + 1) t (x t) +
          u t (x t) * lieDeriv g (modLieDeriv f h j) t (x t))) (Set.Ici t) t := fun j hj ↦ by
    have hj_lt : j < r := lt_of_lt_of_le (Finset.mem_range.mp hj) hk
    have hd := (hrel.hdiff j hj_lt (t, x t)).hasFDerivAt.comp_hasDerivWithinAt t hpath
    refine (hd.const_mul ((prefixPoly r lam k).coeff j)).congr_deriv ?_
    have hsplit : (1, f t (x t) + u t (x t) • g t (x t)) =
        ((1, f t (x t)) + u t (x t) • (0, g t (x t)) : ℝ × (Fin n → ℝ)) := by
      ext <;> simp
    rw [hsplit, ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul, smul_eq_mul]
    rfl
  have hsum := HasDerivWithinAt.fun_sum hterm
  have ih_fun : Function.uncurry (nuFunc f h r lam k) =
      fun p : ℝ × (Fin n → ℝ) ↦
        ∑ j ∈ Finset.range (k + 1),
          (prefixPoly r lam k).coeff j * Function.uncurry (modLieDeriv f h j) p := by
    ext ⟨s, y⟩
    exact nuFunc_eq_sum hrel lam k hk.le s y
  have hfderiv_nu := hasFDerivAt_sum_mul (Finset.range (k + 1)) (fun j hj ↦
    hrel.hdiff j (lt_of_lt_of_le (Finset.mem_range.mp hj) hk) (t, x t))
    (c := fun j ↦ (prefixPoly r lam k).coeff j)
  have hstep : modLieDerivStep f (nuFunc f h r lam k) t (x t) =
      ∑ j ∈ Finset.range (k + 1),
        (prefixPoly r lam k).coeff j * modLieDeriv f h (j + 1) t (x t) := by
    rw [modLieDerivStep_def, ih_fun, hfderiv_nu.fderiv]
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  rw [heq]
  refine hsum.congr_deriv ?_
  rw [hstep, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma nuFunc_top_eq_cbfConditionVal {n : ℕ}
    {f g : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {h : ℝ → (Fin n → ℝ) → ℝ} {r : ℕ}
    (hrel : HasRelativeDegree f g h r) (lam : Fin r → ℝ) (t : ℝ) (x : Fin n → ℝ) (u : ℝ) :
    modLieDerivStep f (nuFunc f h r lam (r - 1)) t x +
      lam ⟨r - 1, Nat.sub_lt hrel.hpos Nat.one_pos⟩ * nuFunc f h r lam (r - 1) t x +
      u * (∑ j ∈ Finset.range r,
        (prefixPoly r lam (r - 1)).coeff j * lieDeriv g (modLieDeriv f h j) t x) =
      cbfConditionVal f g h r lam t x u := by
  have hr_pos : 0 < r := hrel.hpos
  have hr_sub : r - 1 + 1 = r := Nat.sub_add_cancel hr_pos
  have hnu_r : modLieDerivStep f (nuFunc f h r lam (r - 1)) t x +
      lam ⟨r - 1, Nat.sub_lt hr_pos Nat.one_pos⟩ * nuFunc f h r lam (r - 1) t x =
      nuFunc f h r lam r t x := by
    rw [← nuFunc_succ_of_lt f h lam (Nat.sub_lt hr_pos Nat.one_pos) t x]
    exact congrArg (fun k ↦ nuFunc f h r lam k t x) hr_sub
  have hnu_r_sum : nuFunc f h r lam r t x =
      modLieDeriv f h r t x + ∑ m : Fin r, cbfPolyCoeffs r lam m * cbfEta f h r t x m := by
    rw [nuFunc_eq_sum hrel lam r le_rfl t x, Finset.sum_range_succ,
      prefixPoly_top_eq_charPolyOfRoots, coeff_charPolyOfRoots_top, one_mul]
    have hsum_rev : ∑ m : Fin r, cbfPolyCoeffs r lam m * cbfEta f h r t x m =
        ∑ j ∈ Finset.range r, (charPolyOfRoots r lam).coeff j * modLieDeriv f h j t x := by
      simp only [cbfPolyCoeffs_def, cbfEta_def]
      rw [← Fin.sum_univ_eq_sum_range (fun j ↦ (charPolyOfRoots r lam).coeff j *
        modLieDeriv f h j t x)]
      exact Fintype.sum_equiv Fin.revPerm _ _ fun m ↦ by
        simp only [Fin.revPerm_apply, Fin.val_rev]
        congr 2 <;> omega
    rw [hsum_rev, add_comm]
  have hu_sum : ∑ j ∈ Finset.range r,
      (prefixPoly r lam (r - 1)).coeff j * lieDeriv g (modLieDeriv f h j) t x =
      lieDeriv g (modLieDeriv f h (r - 1)) t x := by
    have hsum : ∑ j ∈ Finset.range r,
          (prefixPoly r lam (r - 1)).coeff j * lieDeriv g (modLieDeriv f h j) t x =
        (∑ j ∈ Finset.range (r - 1),
          (prefixPoly r lam (r - 1)).coeff j * lieDeriv g (modLieDeriv f h j) t x) +
        (prefixPoly r lam (r - 1)).coeff (r - 1) * lieDeriv g (modLieDeriv f h (r - 1)) t x := by
      rw [← Finset.sum_range_succ]
      exact congrArg (fun m ↦ ∑ j ∈ Finset.range m,
        (prefixPoly r lam (r - 1)).coeff j * lieDeriv g (modLieDeriv f h j) t x) hr_sub.symm
    have hz : ∑ j ∈ Finset.range (r - 1),
        (prefixPoly r lam (r - 1)).coeff j * lieDeriv g (modLieDeriv f h j) t x = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [hrel.hzero j (Finset.mem_range.mp hj) t x, mul_zero]
    rw [hsum, hz, zero_add, coeff_prefixPoly_self, one_mul]
  rw [hnu_r, hnu_r_sum, hu_sum, cbfConditionVal_def]
  ring

/-- **Lemma 1**: Under `IsHighOrderCBF`, if all initial lifted functions
`\nu_k(0, x_0) \ge 0` (`k = 0, \dots, r - 1`) and a trajectory `x : [0, \infty) \to \mathbb{R}^n`
follows a controller `u(t, x(t)) \in \mathcal{K}_h(t, x(t))`, then `\nu_k(t, x(t)) \ge 0` for
all `k < r` and `t \ge 0`, and in particular `h(t, x(t)) \ge 0` for all `t \ge 0`. -/
theorem highOrderCBF_invariant {n r : ℕ}
    {f g : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {h : ℝ → (Fin n → ℝ) → ℝ}
    {U : Set ℝ} {lam : Fin r → ℝ}
    (hcbf : IsHighOrderCBF f g h U r lam)
    {x : ℝ → Fin n → ℝ} {u : ℝ → (Fin n → ℝ) → ℝ}
    (hx_c : ContinuousOn x (Set.Ici 0))
    (hx_d : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt x (f t (x t) + u t (x t) • g t (x t)) (Set.Ici t) t)
    (hu_mem : ∀ t ∈ Set.Ici (0 : ℝ), u t (x t) ∈ cbfAdmissibleSet f g h U r lam t (x t))
    (hinit : ∀ k : Fin r, 0 ≤ nuFunc f h r lam k.1 0 (x 0)) :
    (∀ k : Fin r, ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ nuFunc f h r lam k.1 t (x t)) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ h t (x t)) := by
  have hrel := hcbf.hrel
  have hr_pos : 0 < r := hrel.hpos
  have hback : ∀ m : ℕ, m < r → ∀ t ∈ Set.Ici (0 : ℝ),
      0 ≤ nuFunc f h r lam (r - 1 - m) t (x t) := by
    intro m
    induction m with
    | zero =>
        intro hm t ht
        let k0 := r - 1
        have hk0_lt : k0 < r := Nat.sub_lt hr_pos Nat.one_pos
        let V : ℝ → ℝ := fun s ↦ -nuFunc f h r lam k0 s (x s)
        let l := lam ⟨k0, hk0_lt⟩
        let V' : ℝ → ℝ := fun s ↦ -(modLieDerivStep f (nuFunc f h r lam k0) s (x s) +
          u s (x s) * (∑ j ∈ Finset.range (k0 + 1),
            (prefixPoly r lam k0).coeff j * lieDeriv g (modLieDeriv f h j) s (x s)))
        have hV_c : ContinuousOn V (Set.Ici 0) :=
          (continuousOn_nuFunc_comp hrel lam hk0_lt hx_c).neg
        have hV_d : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt V (V' s) (Set.Ici s) s :=
          fun s hs ↦ (hasDerivWithinAt_nuFunc_comp hrel lam hk0_lt (hx_d s hs)).neg
        have hV_le : ∀ s ∈ Set.Ici (0 : ℝ), V' s ≤ -l * V s := fun s hs ↦ by
          have hcond := (mem_cbfAdmissibleSet_iff f g h U r lam s (x s) (u s (x s))).mp
            (hu_mem s hs) |>.2
          have hid : modLieDerivStep f (nuFunc f h r lam k0) s (x s) +
              l * nuFunc f h r lam k0 s (x s) +
              u s (x s) * (∑ j ∈ Finset.range (k0 + 1),
                (prefixPoly r lam k0).coeff j * lieDeriv g (modLieDeriv f h j) s (x s)) =
              cbfConditionVal f g h r lam s (x s) (u s (x s)) := by
            have hk1 : k0 + 1 = r := Nat.sub_add_cancel hr_pos
            simpa only [hk1] using nuFunc_top_eq_cbfConditionVal hrel lam s (x s) (u s (x s))
          dsimp only [V', V]
          linarith
        have hode := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hV_c hV_d hV_le ht
        have h0 : V 0 ≤ 0 := by
          dsimp only [V]
          linarith [hinit ⟨k0, hk0_lt⟩]
        have hrhs : V 0 * Real.exp (-l * (t - 0)) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg h0 (Real.exp_pos _).le
        dsimp only [V, k0, Nat.sub_zero] at hode hrhs ⊢
        linarith
    | succ m ih =>
        intro hm t ht
        have hm_prev : m < r := Nat.lt_of_succ_lt hm
        have ih_prev : ∀ s ∈ Set.Ici (0 : ℝ), 0 ≤ nuFunc f h r lam (r - 1 - m) s (x s) :=
          ih hm_prev
        let k := r - 1 - (m + 1)
        have hk_lt : k < r := by omega
        have hk_succ : k + 1 = r - 1 - m := by omega
        have hk1_lt : k + 1 < r := by omega
        let V : ℝ → ℝ := fun s ↦ -nuFunc f h r lam k s (x s)
        let l := lam ⟨k, hk_lt⟩
        let V' : ℝ → ℝ := fun s ↦ -(modLieDerivStep f (nuFunc f h r lam k) s (x s) +
          u s (x s) * (∑ j ∈ Finset.range (k + 1),
            (prefixPoly r lam k).coeff j * lieDeriv g (modLieDeriv f h j) s (x s)))
        have hV_c : ContinuousOn V (Set.Ici 0) :=
          (continuousOn_nuFunc_comp hrel lam hk_lt hx_c).neg
        have hV_d : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt V (V' s) (Set.Ici s) s :=
          fun s hs ↦ (hasDerivWithinAt_nuFunc_comp hrel lam hk_lt (hx_d s hs)).neg
        have hV_le : ∀ s ∈ Set.Ici (0 : ℝ), V' s ≤ -l * V s := fun s hs ↦ by
          have hz_sum : ∑ j ∈ Finset.range (k + 1),
              (prefixPoly r lam k).coeff j * lieDeriv g (modLieDeriv f h j) s (x s) = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              have hj_lt : j < r - 1 := by
                have := Finset.mem_range.mp hj
                omega
              rw [hrel.hzero j hj_lt s (x s), mul_zero]
          have hnu_next : 0 ≤ nuFunc f h r lam (k + 1) s (x s) := hk_succ ▸ ih_prev s hs
          have hnu_eq : nuFunc f h r lam (k + 1) s (x s) =
              modLieDerivStep f (nuFunc f h r lam k) s (x s) + l * nuFunc f h r lam k s (x s) := by
            simp [nuFunc, hk_lt, l]
          dsimp only [V', V]
          rw [hz_sum, mul_zero, add_zero]
          linarith
        have hode := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hV_c hV_d hV_le ht
        have h0 : V 0 ≤ 0 := by
          dsimp only [V]
          linarith [hinit ⟨k, hk_lt⟩]
        have hrhs : V 0 * Real.exp (-l * (t - 0)) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg h0 (Real.exp_pos _).le
        dsimp only [V, k] at hode hrhs ⊢
        linarith
  have hall : ∀ k : Fin r, ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ nuFunc f h r lam k.1 t (x t) := by
    intro ⟨k, hk⟩ t ht
    have hm : r - 1 - k < r := by omega
    have hres := hback (r - 1 - k) hm t ht
    have hidx : r - 1 - (r - 1 - k) = k := by omega
    rwa [hidx] at hres
  exact ⟨hall, fun t ht ↦ by simpa only [nuFunc_zero] using hall ⟨0, hr_pos⟩ t ht⟩

/-! ### 3. Order-2 Double-Integrator Instantiation (`Section V`) -/

/-- Double-integrator drift vector field `f(t, z) = A z` (`\eqref{lin_sys}`). -/
def doubleIntF (_ : ℝ) (z : Fin 6 → ℝ) : Fin 6 → ℝ :=
  Matrix.mulVec doubleIntA z

/-- Double-integrator `q`-th axis input vector field `g_q(t, z) = B e_q` (`\eqref{lin_sys}`). -/
def doubleIntG (q : Fin 3) (_ : ℝ) (_ : Fin 6 → ℝ) : Fin 6 → ℝ :=
  fun i ↦ doubleIntB i q

private def coordProjCLM {n : ℕ} (k : Fin n) : (Fin n → ℝ) →L[ℝ] ℝ :=
  { toFun := fun x ↦ x k
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    cont := continuous_apply k }

@[simp] private theorem coordProjCLM_apply {n : ℕ} (k : Fin n) (x : Fin n → ℝ) :
    coordProjCLM k x = x k := rfl

private theorem doubleIntA_apply (i j : Fin 6) :
    doubleIntA i j = if i.1 + 3 = j.1 then 1 else 0 := rfl

private theorem doubleIntB_apply (i : Fin 6) (q : Fin 3) :
    doubleIntB i q = if i.1 = q.1 + 3 then 1 else 0 := rfl

private theorem doubleIntF_apply_lt (z : Fin 6 → ℝ) (q : Fin 3) :
    doubleIntF 0 z ⟨q.1, by omega⟩ = z ⟨q.1 + 3, by omega⟩ := by
  dsimp only [doubleIntF, Matrix.mulVec, dotProduct]
  rw [Fin.sum_univ_six]
  fin_cases q <;> simp [doubleIntA_apply]

private theorem doubleIntF_apply_vel (z : Fin 6 → ℝ) (q : Fin 3) :
    doubleIntF 0 z ⟨q.1 + 3, by omega⟩ = 0 := by
  dsimp only [doubleIntF, Matrix.mulVec, dotProduct]
  rw [Fin.sum_univ_six]
  fin_cases q <;> simp [doubleIntA_apply]

private theorem doubleIntG_apply_pos (q : Fin 3) :
    doubleIntG q 0 0 ⟨q.1, by omega⟩ = 0 := by
  fin_cases q <;> simp [doubleIntG, doubleIntB_apply]

private theorem doubleIntG_apply_vel (q : Fin 3) :
    doubleIntG q 0 0 ⟨q.1 + 3, by omega⟩ = 1 := by
  fin_cases q <;> simp [doubleIntG, doubleIntB_apply]

private theorem reducedPos_eq_coord (z : Fin 6 → ℝ) (q : Fin 3) :
    reducedPos z q = z ⟨q.1, by omega⟩ := by
  fin_cases q <;> rfl

private theorem reducedVel_eq_coord (z : Fin 6 → ℝ) (q : Fin 3) :
    reducedVel z q = z ⟨q.1 + 3, by omega⟩ := by
  fin_cases q <;> rfl

private theorem hasDerivAt_vec3_coord {f : ℝ → Vec3} {f' : Vec3} {t : ℝ}
    (hf : HasDerivAt f f' t) (q : Fin 3) :
    HasDerivAt (fun s ↦ f s q) (f' q) t :=
  (EuclideanSpace.proj q : Vec3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hf

private theorem hasFDerivAt_affine_time_coord {α : ℝ → ℝ} {α' : ℝ}
    {c sgn : ℝ} (k : Fin 6) {t : ℝ} {z : Fin 6 → ℝ}
    (hα : HasDerivAt α α' t) :
    HasFDerivAt (fun p : ℝ × (Fin 6 → ℝ) ↦ c + sgn * (α p.1 - p.2 k))
      (sgn • ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) α').comp
        (ContinuousLinearMap.fst ℝ ℝ (Fin 6 → ℝ)) -
        (coordProjCLM k).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 6 → ℝ)))) (t, z) := by
  have ht : HasFDerivAt (fun p : ℝ × (Fin 6 → ℝ) ↦ α p.1)
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) α').comp
        (ContinuousLinearMap.fst ℝ ℝ (Fin 6 → ℝ))) (t, z) :=
    hα.hasFDerivAt.comp (t, z) hasFDerivAt_fst
  have hz : HasFDerivAt (fun p : ℝ × (Fin 6 → ℝ) ↦ p.2 k)
      ((coordProjCLM k).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 6 → ℝ))) (t, z) :=
    (coordProjCLM k).hasFDerivAt.comp (t, z) hasFDerivAt_snd
  exact ((ht.sub hz).const_mul sgn).const_add c

private theorem fderiv_affine_time_coord_doubleInt {α : ℝ → ℝ} {α' : ℝ}
    (c sgn : ℝ) (k : Fin 6) (t : ℝ) (z : Fin 6 → ℝ) (hα : HasDerivAt α α' t) :
    (∀ v : Fin 6 → ℝ, fderiv ℝ (fun p : ℝ × (Fin 6 → ℝ) ↦ c + sgn * (α p.1 - p.2 k)) (t, z)
      (1, v) = sgn * (α' - v k)) ∧
    (∀ v : Fin 6 → ℝ, fderiv ℝ (fun p : ℝ × (Fin 6 → ℝ) ↦ c + sgn * (α p.1 - p.2 k)) (t, z)
      (0, v) = -(sgn * v k)) := by
  have hf := (hasFDerivAt_affine_time_coord (c := c) (sgn := sgn) k (z := z) hα).fderiv
  constructor <;> intro v <;> rw [hf] <;> simp

/-- Order-2 relative degree and `IsHighOrderCBF` instantiation for
`hUpper` (`\delta + r^{ref}_q - r_q`) along `(doubleIntF, doubleIntG q)`. -/
theorem hUpper_isHighOrderCBF {δ : ℝ} {rRef rRef' rRef'' : ℝ → Vec3}
    (hr1 : ∀ t, HasDerivAt rRef (rRef' t) t) (hr2 : ∀ t, HasDerivAt rRef' (rRef'' t) t)
    (q : Fin 3) {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) :
    IsHighOrderCBF doubleIntF (doubleIntG q) (hUpper δ rRef q) Set.univ 2 ![lam₁, lam₂] := by
  have huncurry0 : Function.uncurry (modLieDeriv doubleIntF (hUpper δ rRef q) 0) =
      fun p : ℝ × (Fin 6 → ℝ) ↦ δ + 1 * (rRef p.1 q - p.2 ⟨q.1, by omega⟩) := by
    ext ⟨t, z⟩
    simp [hUpper_def, reducedPos_eq_coord, add_sub_assoc]
  have hdiff0 : Differentiable ℝ (Function.uncurry (modLieDeriv doubleIntF (hUpper δ rRef q) 0)) :=
    fun ⟨t, z⟩ ↦ by
      rw [huncurry0]
      exact (hasFDerivAt_affine_time_coord (c := δ) (sgn := 1) ⟨q.1, by omega⟩
        (hasDerivAt_vec3_coord (hr1 t) q)).differentiableAt
  have hmod1 : modLieDeriv doubleIntF (hUpper δ rRef q) 1 =
      fun t z ↦ rRef' t q - z ⟨q.1 + 3, by omega⟩ := by
    ext t z
    rw [modLieDeriv_succ, modLieDerivStep_def, huncurry0]
    have hval := (fderiv_affine_time_coord_doubleInt δ 1 ⟨q.1, by omega⟩ t z
      (hasDerivAt_vec3_coord (hr1 t) q)).1 (doubleIntF t z)
    rw [hval, show doubleIntF t z = doubleIntF 0 z from rfl, doubleIntF_apply_lt, one_mul]
  have huncurry1 : Function.uncurry (modLieDeriv doubleIntF (hUpper δ rRef q) 1) =
      fun p : ℝ × (Fin 6 → ℝ) ↦ 0 + 1 * (rRef' p.1 q - p.2 ⟨q.1 + 3, by omega⟩) := by
    ext ⟨t, z⟩
    rw [Function.uncurry_apply_pair, hmod1]
    ring
  have hdiff1 : Differentiable ℝ (Function.uncurry (modLieDeriv doubleIntF (hUpper δ rRef q) 1)) :=
    fun ⟨t, z⟩ ↦ by
      rw [huncurry1]
      exact (hasFDerivAt_affine_time_coord (c := 0) (sgn := 1) ⟨q.1 + 3, by omega⟩
        (hasDerivAt_vec3_coord (hr2 t) q)).differentiableAt
  have hzero0 : ∀ (t : ℝ) (z : Fin 6 → ℝ),
      lieDeriv (doubleIntG q) (modLieDeriv doubleIntF (hUpper δ rRef q) 0) t z = 0 := by
    intro t z
    rw [lieDeriv_def, huncurry0]
    have hval := (fderiv_affine_time_coord_doubleInt δ 1 ⟨q.1, by omega⟩ t z
      (hasDerivAt_vec3_coord (hr1 t) q)).2 (doubleIntG q t z)
    rw [hval, show doubleIntG q t z = doubleIntG q 0 0 from rfl, doubleIntG_apply_pos]
    ring
  have hne1 : ∀ (t : ℝ) (z : Fin 6 → ℝ),
      lieDeriv (doubleIntG q) (modLieDeriv doubleIntF (hUpper δ rRef q) 1) t z ≠ 0 := by
    intro t z
    rw [lieDeriv_def, huncurry1]
    have hval := (fderiv_affine_time_coord_doubleInt 0 1 ⟨q.1 + 3, by omega⟩ t z
      (hasDerivAt_vec3_coord (hr2 t) q)).2 (doubleIntG q t z)
    rw [hval, show doubleIntG q t z = doubleIntG q 0 0 from rfl, doubleIntG_apply_vel]
    norm_num
  have hrel : HasRelativeDegree doubleIntF (doubleIntG q) (hUpper δ rRef q) 2 :=
    { hpos := by decide
      hdiff := fun j hj ↦ by
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
        · exact hdiff0
        · exact hdiff1
      hzero := fun j hj ↦ by
        obtain rfl : j = 0 := by omega
        exact hzero0
      hne := hne1 }
  refine ⟨hrel, fun j ↦ by fin_cases j <;> assumption, fun t _ x ↦ ?_⟩
  obtain ⟨u, huU, hu0⟩ :=
    nonempty_cbfAdmissibleSet_of_hasRelativeDegree_univ hrel ![lam₁, lam₂] t x
  exact hasNonnegSup_of_mem ⟨u, huU, rfl⟩ hu0

/-- Order-2 relative degree and `IsHighOrderCBF` instantiation for
`hLower` (`\delta + r_q - r^{ref}_q`) along `(doubleIntF, doubleIntG q)`. -/
theorem hLower_isHighOrderCBF {δ : ℝ} {rRef rRef' rRef'' : ℝ → Vec3}
    (hr1 : ∀ t, HasDerivAt rRef (rRef' t) t) (hr2 : ∀ t, HasDerivAt rRef' (rRef'' t) t)
    (q : Fin 3) {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) :
    IsHighOrderCBF doubleIntF (doubleIntG q) (hLower δ rRef q) Set.univ 2 ![lam₁, lam₂] := by
  have huncurry0 : Function.uncurry (modLieDeriv doubleIntF (hLower δ rRef q) 0) =
      fun p : ℝ × (Fin 6 → ℝ) ↦ δ + (-1) * (rRef p.1 q - p.2 ⟨q.1, by omega⟩) := by
    ext ⟨t, z⟩
    simp only [modLieDeriv_zero, Function.uncurry_apply_pair, hLower_def, reducedPos_eq_coord]
    ring
  have hdiff0 : Differentiable ℝ (Function.uncurry (modLieDeriv doubleIntF (hLower δ rRef q) 0)) :=
    fun ⟨t, z⟩ ↦ by
      rw [huncurry0]
      exact (hasFDerivAt_affine_time_coord (c := δ) (sgn := -1) ⟨q.1, by omega⟩
        (hasDerivAt_vec3_coord (hr1 t) q)).differentiableAt
  have hmod1 : modLieDeriv doubleIntF (hLower δ rRef q) 1 =
      fun t z ↦ z ⟨q.1 + 3, by omega⟩ - rRef' t q := by
    ext t z
    rw [modLieDeriv_succ, modLieDerivStep_def, huncurry0]
    have hval := (fderiv_affine_time_coord_doubleInt δ (-1) ⟨q.1, by omega⟩ t z
      (hasDerivAt_vec3_coord (hr1 t) q)).1 (doubleIntF t z)
    rw [hval, show doubleIntF t z = doubleIntF 0 z from rfl, doubleIntF_apply_lt]
    ring
  have huncurry1 : Function.uncurry (modLieDeriv doubleIntF (hLower δ rRef q) 1) =
      fun p : ℝ × (Fin 6 → ℝ) ↦ 0 + (-1) * (rRef' p.1 q - p.2 ⟨q.1 + 3, by omega⟩) := by
    ext ⟨t, z⟩
    rw [Function.uncurry_apply_pair, hmod1]
    ring
  have hdiff1 : Differentiable ℝ (Function.uncurry (modLieDeriv doubleIntF (hLower δ rRef q) 1)) :=
    fun ⟨t, z⟩ ↦ by
      rw [huncurry1]
      exact (hasFDerivAt_affine_time_coord (c := 0) (sgn := -1) ⟨q.1 + 3, by omega⟩
        (hasDerivAt_vec3_coord (hr2 t) q)).differentiableAt
  have hzero0 : ∀ (t : ℝ) (z : Fin 6 → ℝ),
      lieDeriv (doubleIntG q) (modLieDeriv doubleIntF (hLower δ rRef q) 0) t z = 0 := by
    intro t z
    rw [lieDeriv_def, huncurry0]
    have hval := (fderiv_affine_time_coord_doubleInt δ (-1) ⟨q.1, by omega⟩ t z
      (hasDerivAt_vec3_coord (hr1 t) q)).2 (doubleIntG q t z)
    rw [hval, show doubleIntG q t z = doubleIntG q 0 0 from rfl, doubleIntG_apply_pos]
    ring
  have hne1 : ∀ (t : ℝ) (z : Fin 6 → ℝ),
      lieDeriv (doubleIntG q) (modLieDeriv doubleIntF (hLower δ rRef q) 1) t z ≠ 0 := by
    intro t z
    rw [lieDeriv_def, huncurry1]
    have hval := (fderiv_affine_time_coord_doubleInt 0 (-1) ⟨q.1 + 3, by omega⟩ t z
      (hasDerivAt_vec3_coord (hr2 t) q)).2 (doubleIntG q t z)
    rw [hval, show doubleIntG q t z = doubleIntG q 0 0 from rfl, doubleIntG_apply_vel]
    norm_num
  have hrel : HasRelativeDegree doubleIntF (doubleIntG q) (hLower δ rRef q) 2 :=
    { hpos := by decide
      hdiff := fun j hj ↦ by
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
        · exact hdiff0
        · exact hdiff1
      hzero := fun j hj ↦ by
        obtain rfl : j = 0 := by omega
        exact hzero0
      hne := hne1 }
  refine ⟨hrel, fun j ↦ by fin_cases j <;> assumption, fun t _ x ↦ ?_⟩
  obtain ⟨u, huU, hu0⟩ :=
    nonempty_cbfAdmissibleSet_of_hasRelativeDegree_univ hrel ![lam₁, lam₂] t x
  exact hasNonnegSup_of_mem ⟨u, huU, rfl⟩ hu0

/-- Exact coincidence of `cbfFeasibleSet` (`\eqref{CBF_QP}`) with the Section II.C admissible input
sets `\mathcal{K}_{h_{\overline{q}}} \cap \mathcal{K}_{h_{\underline{q}}}` for `q = 0, 1, 2`. -/
theorem mem_cbfFeasibleSet_iff_admissibleSets {a₁ a₂ δ lam₁ lam₂ : ℝ}
    (hsum : lam₁ + lam₂ = a₁) (hprod : lam₁ * lam₂ = a₂)
    {rRef rRef' rRef'' : ℝ → Vec3}
    (hr1 : ∀ t, HasDerivAt rRef (rRef' t) t) (hr2 : ∀ t, HasDerivAt rRef' (rRef'' t) t)
    (t : ℝ) (z : Fin 6 → ℝ) (μ : Vec3) :
    μ ∈ cbfFeasibleSet a₁ a₂ δ rRef rRef' rRef'' t z ↔
      ∀ q : Fin 3,
        μ q ∈ cbfAdmissibleSet doubleIntF (doubleIntG q) (hUpper δ rRef q)
          Set.univ 2 ![lam₁, lam₂] t z ∧
        μ q ∈ cbfAdmissibleSet doubleIntF (doubleIntG q) (hLower δ rRef q)
          Set.univ 2 ![lam₁, lam₂] t z := by
  have hc0 : cbfPolyCoeffs 2 ![lam₁, lam₂] 0 = a₁ := by
    rw [cbfPolyCoeffs_def, charPolyOfRoots_def, Fin.prod_univ_two]
    simp only [Fin.isValue, Fin.val_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.reduceSub,
      Nat.sub_zero]
    rw [add_mul, mul_add, mul_add, Polynomial.coeff_add, Polynomial.coeff_add,
      Polynomial.coeff_add, ← sq, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X,
      mul_comm Polynomial.X (Polynomial.C lam₂), Polynomial.coeff_C_mul_X,
      ← Polynomial.C_mul, Polynomial.coeff_C]
    norm_num; linarith
  have hc1 : cbfPolyCoeffs 2 ![lam₁, lam₂] 1 = a₂ := by
    rw [cbfPolyCoeffs_def, charPolyOfRoots_def, Fin.prod_univ_two]
    simp only [Fin.isValue, Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.reduceSub,
      Nat.sub_self]
    rw [add_mul, mul_add, mul_add, Polynomial.coeff_add, Polynomial.coeff_add,
      Polynomial.coeff_add, ← sq, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X,
      mul_comm Polynomial.X (Polynomial.C lam₂), Polynomial.coeff_C_mul_X,
      ← Polynomial.C_mul, Polynomial.coeff_C]
    norm_num; linarith
  have hu_val : ∀ q : Fin 3,
      cbfConditionVal doubleIntF (doubleIntG q) (hUpper δ rRef q) 2 ![lam₁, lam₂] t z (μ q) =
        -(μ q) + rRef'' t q + a₁ * (rRef' t q - reducedVel z q) +
          a₂ * (δ + rRef t q - reducedPos z q) := fun q ↦ by
    have huncurry0 : Function.uncurry (modLieDeriv doubleIntF (hUpper δ rRef q) 0) =
        fun p : ℝ × (Fin 6 → ℝ) ↦ δ + 1 * (rRef p.1 q - p.2 ⟨q.1, by omega⟩) := by
      ext ⟨s, y⟩
      simp [hUpper_def, reducedPos_eq_coord, add_sub_assoc]
    have hmod1 : ∀ s y, modLieDeriv doubleIntF (hUpper δ rRef q) 1 s y =
        rRef' s q - y ⟨q.1 + 3, by omega⟩ := fun s y ↦ by
      rw [modLieDeriv_succ, modLieDerivStep_def, huncurry0]
      have hval := (fderiv_affine_time_coord_doubleInt δ 1 ⟨q.1, by omega⟩ s y
        (hasDerivAt_vec3_coord (hr1 s) q)).1 (doubleIntF s y)
      rw [hval, show doubleIntF s y = doubleIntF 0 y from rfl, doubleIntF_apply_lt, one_mul]
    have huncurry1 : Function.uncurry (modLieDeriv doubleIntF (hUpper δ rRef q) 1) =
        fun p : ℝ × (Fin 6 → ℝ) ↦ 0 + 1 * (rRef' p.1 q - p.2 ⟨q.1 + 3, by omega⟩) := by
      ext ⟨s, y⟩
      rw [Function.uncurry_apply_pair, hmod1 s y]
      ring
    have hlg : lieDeriv (doubleIntG q) (modLieDeriv doubleIntF (hUpper δ rRef q) 1) t z = -1 := by
      rw [lieDeriv_def, huncurry1]
      have hval := (fderiv_affine_time_coord_doubleInt 0 1 ⟨q.1 + 3, by omega⟩ t z
        (hasDerivAt_vec3_coord (hr2 t) q)).2 (doubleIntG q t z)
      rw [hval, show doubleIntG q t z = doubleIntG q 0 0 from rfl, doubleIntG_apply_vel]
      ring
    have hmod2 : modLieDeriv doubleIntF (hUpper δ rRef q) 2 t z = rRef'' t q := by
      rw [modLieDeriv_succ, modLieDerivStep_def, huncurry1]
      have hval := (fderiv_affine_time_coord_doubleInt 0 1 ⟨q.1 + 3, by omega⟩ t z
        (hasDerivAt_vec3_coord (hr2 t) q)).1 (doubleIntF t z)
      rw [hval, show doubleIntF t z = doubleIntF 0 z from rfl, doubleIntF_apply_vel]
      ring
    rw [cbfConditionVal_def, Fin.sum_univ_two, hlg, hmod2, hc0, hc1]
    simp only [cbfEta_def, Nat.reduceSub, Fin.val_zero, Fin.val_one, Nat.sub_zero,
      modLieDeriv_zero, hmod1, hUpper_def, reducedPos_eq_coord, reducedVel_eq_coord]
    ring
  have hl_val : ∀ q : Fin 3,
      cbfConditionVal doubleIntF (doubleIntG q) (hLower δ rRef q) 2 ![lam₁, lam₂] t z (μ q) =
        μ q - rRef'' t q + a₁ * (reducedVel z q - rRef' t q) +
          a₂ * (δ + reducedPos z q - rRef t q) := fun q ↦ by
    have huncurry0 : Function.uncurry (modLieDeriv doubleIntF (hLower δ rRef q) 0) =
        fun p : ℝ × (Fin 6 → ℝ) ↦ δ + (-1) * (rRef p.1 q - p.2 ⟨q.1, by omega⟩) := by
      ext ⟨s, y⟩
      simp only [modLieDeriv_zero, Function.uncurry_apply_pair, hLower_def, reducedPos_eq_coord]
      ring
    have hmod1 : ∀ s y, modLieDeriv doubleIntF (hLower δ rRef q) 1 s y =
        y ⟨q.1 + 3, by omega⟩ - rRef' s q := fun s y ↦ by
      rw [modLieDeriv_succ, modLieDerivStep_def, huncurry0]
      have hval := (fderiv_affine_time_coord_doubleInt δ (-1) ⟨q.1, by omega⟩ s y
        (hasDerivAt_vec3_coord (hr1 s) q)).1 (doubleIntF s y)
      rw [hval, show doubleIntF s y = doubleIntF 0 y from rfl, doubleIntF_apply_lt]
      ring
    have huncurry1 : Function.uncurry (modLieDeriv doubleIntF (hLower δ rRef q) 1) =
        fun p : ℝ × (Fin 6 → ℝ) ↦ 0 + (-1) * (rRef' p.1 q - p.2 ⟨q.1 + 3, by omega⟩) := by
      ext ⟨s, y⟩
      rw [Function.uncurry_apply_pair, hmod1 s y]
      ring
    have hlg : lieDeriv (doubleIntG q) (modLieDeriv doubleIntF (hLower δ rRef q) 1) t z = 1 := by
      rw [lieDeriv_def, huncurry1]
      have hval := (fderiv_affine_time_coord_doubleInt 0 (-1) ⟨q.1 + 3, by omega⟩ t z
        (hasDerivAt_vec3_coord (hr2 t) q)).2 (doubleIntG q t z)
      rw [hval, show doubleIntG q t z = doubleIntG q 0 0 from rfl, doubleIntG_apply_vel]
      ring
    have hmod2 : modLieDeriv doubleIntF (hLower δ rRef q) 2 t z = -rRef'' t q := by
      rw [modLieDeriv_succ, modLieDerivStep_def, huncurry1]
      have hval := (fderiv_affine_time_coord_doubleInt 0 (-1) ⟨q.1 + 3, by omega⟩ t z
        (hasDerivAt_vec3_coord (hr2 t) q)).1 (doubleIntF t z)
      rw [hval, show doubleIntF t z = doubleIntF 0 z from rfl, doubleIntF_apply_vel]
      ring
    rw [cbfConditionVal_def, Fin.sum_univ_two, hlg, hmod2, hc0, hc1]
    simp only [cbfEta_def, Nat.reduceSub, Fin.val_zero, Fin.val_one, Nat.sub_zero,
      modLieDeriv_zero, hmod1, hLower_def, reducedPos_eq_coord, reducedVel_eq_coord]
    ring
  rw [mem_cbfFeasibleSet_iff]
  refine forall_congr' fun q ↦ ?_
  rw [mem_cbfAdmissibleSet_iff, mem_cbfAdmissibleSet_iff, hu_val q, hl_val q, mem_Icc,
    cbfLow_def, cbfHigh_def]
  constructor
  · intro ⟨hlo, hhi⟩
    exact ⟨⟨trivial, by linarith⟩, ⟨trivial, by linarith⟩⟩
  · intro ⟨⟨_, hhi⟩, ⟨_, hlo⟩⟩
    exact ⟨by linarith, by linarith⟩

/-- Non-degenerate time-varying order-2 witness jointly inhabiting `IsHighOrderCBF`,
`mem_cbfFeasibleSet_iff_admissibleSets`, and `highOrderCBF_invariant` along the accelerating
trajectory `rRef(t) = (t^2 / 2, 0, 0)` with `a₁ = 6, a₂ = 8, λ₁ = 2, λ₂ = 4, δ = 0.1`. -/
theorem highOrderCBF_doubleInt_witness :
    let δ : ℝ := 0.1
    let lam₁ : ℝ := 2
    let lam₂ : ℝ := 4
    let rRef : ℝ → Vec3 := fun t ↦ (t ^ 2 / 2) • xW
    let rRef' : ℝ → Vec3 := fun t ↦ t • xW
    let rRef'' : ℝ → Vec3 := fun _ ↦ xW
    let x : ℝ → Fin 6 → ℝ := fun t ↦ mkReducedState (rRef t) (rRef' t)
    IsHighOrderCBF doubleIntF (doubleIntG 0) (hUpper δ rRef 0) Set.univ 2 ![lam₁, lam₂] ∧
      IsHighOrderCBF doubleIntF (doubleIntG 0) (hLower δ rRef 0) Set.univ 2 ![lam₁, lam₂] ∧
      (∀ t : ℝ,
        rRef'' t ∈ cbfFeasibleSet (lam₁ + lam₂) (lam₁ * lam₂) δ rRef rRef' rRef'' t (x t)) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ hUpper δ rRef 0 t (x t) ∧ 0 ≤ hLower δ rRef 0 t (x t)) := by
  intro δ lam₁ lam₂ rRef rRef' rRef'' x
  have hr1 : ∀ t : ℝ, HasDerivAt rRef (rRef' t) t := fun t ↦ by
    have ht : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      simpa using ((hasDerivAt_pow 2 t).div_const 2)
    exact ht.smul_const xW
  have hr2 : ∀ t : ℝ, HasDerivAt rRef' (rRef'' t) t := fun t ↦ by
    simpa [rRef', rRef''] using (hasDerivAt_id' t).smul_const xW
  have hcbfU := hUpper_isHighOrderCBF (δ := δ) hr1 hr2 0 (by norm_num : (0 : ℝ) < lam₁)
    (by norm_num : (0 : ℝ) < lam₂)
  have hcbfL := hLower_isHighOrderCBF (δ := δ) hr1 hr2 0 (by norm_num : (0 : ℝ) < lam₁)
    (by norm_num : (0 : ℝ) < lam₂)
  have hx_c : ContinuousOn x (Set.Ici 0) := by
    refine continuousOn_pi.mpr fun i ↦ ?_
    fin_cases i
    · change ContinuousOn (fun t ↦ x t 0) (Set.Ici 0)
      have hf : (fun t ↦ x t 0) = fun t ↦ t ^ 2 / 2 := funext fun t ↦ by
        change rRef t 0 = _; simp [rRef]
      rw [hf]; exact ((continuous_pow 2).div_const 2).continuousOn
    · change ContinuousOn (fun t ↦ x t 1) (Set.Ici 0)
      have hf : (fun t ↦ x t 1) = fun _ ↦ 0 := funext fun t ↦ by
        change rRef t 1 = 0; simp [rRef]
      rw [hf]; exact continuousOn_const
    · change ContinuousOn (fun t ↦ x t 2) (Set.Ici 0)
      have hf : (fun t ↦ x t 2) = fun _ ↦ 0 := funext fun t ↦ by
        change rRef t 2 = 0; simp [rRef]
      rw [hf]; exact continuousOn_const
    · change ContinuousOn (fun t ↦ x t 3) (Set.Ici 0)
      have hf : (fun t ↦ x t 3) = fun t ↦ t := funext fun t ↦ by
        change rRef' t 0 = t; simp [rRef']
      rw [hf]; exact continuousOn_id
    · change ContinuousOn (fun t ↦ x t 4) (Set.Ici 0)
      have hf : (fun t ↦ x t 4) = fun _ ↦ 0 := funext fun t ↦ by
        change rRef' t 1 = 0; simp [rRef']
      rw [hf]; exact continuousOn_const
    · change ContinuousOn (fun t ↦ x t 5) (Set.Ici 0)
      have hf : (fun t ↦ x t 5) = fun _ ↦ 0 := funext fun t ↦ by
        change rRef' t 2 = 0; simp [rRef']
      rw [hf]; exact continuousOn_const
  have hx_d : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt x (doubleIntF t (x t) + rRef'' t 0 • doubleIntG 0 t (x t)) (Set.Ici t) t :=
    fun t _ ↦ by
      have hpi : HasDerivAt x (doubleIntF t (x t) + rRef'' t 0 • doubleIntG 0 t (x t)) t := by
        rw [hasDerivAt_pi]
        intro i
        have hcomp : HasDerivAt (fun s : ℝ ↦ rRef s 0) (rRef' t 0) t :=
          hasDerivAt_vec3_coord (hr1 t) 0
        have hcomp' : HasDerivAt (fun s : ℝ ↦ rRef' s 0) (rRef'' t 0) t :=
          hasDerivAt_vec3_coord (hr2 t) 0
        fin_cases i
        · change HasDerivAt (fun s ↦ x s 0)
            ((doubleIntF t (x t) + rRef'' t 0 • doubleIntG 0 t (x t)) 0) t
          have hfx : (fun s ↦ x s 0) = fun s ↦ rRef s 0 := rfl
          have hval : (doubleIntF t (x t) + rRef'' t 0 • doubleIntG 0 t (x t)) 0 = rRef' t 0 := by
            dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            rw [show doubleIntF t (x t) 0 = x t 3 from doubleIntF_apply_lt (x t) 0,
              show doubleIntG 0 t (x t) 0 = 0 from doubleIntG_apply_pos 0,
              show x t 3 = rRef' t 0 from rfl]
            ring
          rw [hfx, hval]; exact hcomp
        · change HasDerivAt (fun s ↦ x s 1)
            ((doubleIntF t (x t) + rRef'' t 0 • doubleIntG 0 t (x t)) 1) t
          have hfx : (fun s ↦ x s 1) = fun _ ↦ 0 := funext fun s ↦ by
            change rRef s 1 = 0; simp [rRef]
          have hval : (doubleIntF t (x t) + rRef'' t 0 • doubleIntG 0 t (x t)) 1 = 0 := by
            dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            rw [show doubleIntF t (x t) 1 = x t 4 from doubleIntF_apply_lt (x t) 1,
              show x t 4 = 0 by change rRef' t 1 = 0; simp [rRef'],
              show doubleIntG 0 t (x t) 1 = 0 by simp [doubleIntG, doubleIntB_apply]]
            ring
          rw [hfx, hval]; exact hasDerivAt_const t (0 : ℝ)
        · change HasDerivAt (fun s ↦ x s 2)
            ((doubleIntF t (x t) + rRef'' t 0 • doubleIntG 0 t (x t)) 2) t
          have hfx : (fun s ↦ x s 2) = fun _ ↦ 0 := funext fun s ↦ by
            change rRef s 2 = 0; simp [rRef]
          have hval : (doubleIntF t (x t) + rRef'' t 0 • doubleIntG 0 t (x t)) 2 = 0 := by
            dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            rw [show doubleIntF t (x t) 2 = x t 5 from doubleIntF_apply_lt (x t) 2,
              show x t 5 = 0 by change rRef' t 2 = 0; simp [rRef'],
              show doubleIntG 0 t (x t) 2 = 0 by simp [doubleIntG, doubleIntB_apply]]
            ring
          rw [hfx, hval]; exact hasDerivAt_const t (0 : ℝ)
        · change HasDerivAt (fun s ↦ x s 3)
            ((doubleIntF t (x t) + rRef'' t 0 • doubleIntG 0 t (x t)) 3) t
          have hfx : (fun s ↦ x s 3) = fun s ↦ rRef' s 0 := rfl
          have hval : (doubleIntF t (x t) + rRef'' t 0 • doubleIntG 0 t (x t)) 3 = rRef'' t 0 := by
            dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            rw [show doubleIntF t (x t) 3 = 0 from doubleIntF_apply_vel (x t) 0,
              show doubleIntG 0 t (x t) 3 = 1 from doubleIntG_apply_vel 0]
            ring
          rw [hfx, hval]; exact hcomp'
        · change HasDerivAt (fun s ↦ x s 4)
            ((doubleIntF t (x t) + rRef'' t 0 • doubleIntG 0 t (x t)) 4) t
          have hfx : (fun s ↦ x s 4) = fun _ ↦ 0 := funext fun s ↦ by
            change rRef' s 1 = 0; simp [rRef']
          have hval : (doubleIntF t (x t) + rRef'' t 0 • doubleIntG 0 t (x t)) 4 = 0 := by
            dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            rw [show doubleIntF t (x t) 4 = 0 from doubleIntF_apply_vel (x t) 1]
            simp [doubleIntG, doubleIntB_apply]
          rw [hfx, hval]; exact hasDerivAt_const t (0 : ℝ)
        · change HasDerivAt (fun s ↦ x s 5)
            ((doubleIntF t (x t) + rRef'' t 0 • doubleIntG 0 t (x t)) 5) t
          have hfx : (fun s ↦ x s 5) = fun _ ↦ 0 := funext fun s ↦ by
            change rRef' s 2 = 0; simp [rRef']
          have hval : (doubleIntF t (x t) + rRef'' t 0 • doubleIntG 0 t (x t)) 5 = 0 := by
            dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            rw [show doubleIntF t (x t) 5 = 0 from doubleIntF_apply_vel (x t) 2]
            simp [doubleIntG, doubleIntB_apply]
          rw [hfx, hval]; exact hasDerivAt_const t (0 : ℝ)
      exact hpi.hasDerivWithinAt
  have hfeas : ∀ t : ℝ, rRef'' t ∈ cbfFeasibleSet (lam₁ + lam₂) (lam₁ * lam₂) δ rRef rRef' rRef''
      t (x t) := fun t ↦ by
    rw [mem_cbfFeasibleSet_iff]
    intro q
    simp only [x, cbfLow_def, cbfHigh_def, reducedPos_mkReducedState, reducedVel_mkReducedState,
      sub_self, mul_zero, add_zero, zero_sub, mem_Icc]
    constructor <;> dsimp [lam₁, lam₂, δ] <;> norm_num
  have hmem := fun t : ℝ ↦
    (mem_cbfFeasibleSet_iff_admissibleSets (a₁ := lam₁ + lam₂) (a₂ := lam₁ * lam₂) rfl rfl
      hr1 hr2 t (x t) (rRef'' t)).mp (hfeas t) 0
  have hlam0 : (![lam₁, lam₂] : Fin 2 → ℝ) ⟨0, by decide⟩ = lam₁ := rfl
  have hnuU_1 : ∀ t z, nuFunc doubleIntF (hUpper δ rRef 0) 2 ![lam₁, lam₂] 1 t z =
      rRef' t 0 - z 3 + lam₁ * (δ + rRef t 0 - reducedPos z 0) := fun t z ↦ by
    rw [nuFunc_eq_sum hcbfU.hrel ![lam₁, lam₂] 1 (by decide) t z, Finset.sum_range_succ,
      Finset.sum_range_one]
    rw [prefixPoly_succ, prefixPoly_zero, one_mul]
    simp only [Nat.zero_lt_succ, ↓reduceDIte, Polynomial.coeff_add, Polynomial.coeff_X,
      Polynomial.coeff_C, Fin.isValue, ↓reduceIte, one_ne_zero, modLieDeriv_zero]
    have huncurry0 : Function.uncurry (modLieDeriv doubleIntF (hUpper δ rRef 0) 0) =
        fun p : ℝ × (Fin 6 → ℝ) ↦ δ + 1 * (rRef p.1 0 - p.2 0) := by
      ext ⟨s, y⟩
      rw [modLieDeriv_zero, Function.uncurry_apply_pair, hUpper_def, reducedPos_eq_coord]
      change δ + rRef s 0 - y 0 = δ + 1 * (rRef s 0 - y 0)
      ring
    rw [modLieDeriv_succ, modLieDerivStep_def, huncurry0]
    have hval := (fderiv_affine_time_coord_doubleInt δ 1 0 t z
      (hasDerivAt_vec3_coord (hr1 t) 0)).1 (doubleIntF t z)
    rw [hval, show doubleIntF t z 0 = z 3 from doubleIntF_apply_lt z 0, hlam0]
    simp only [hUpper_def]
    ring
  have hnuL_1 : ∀ t z, nuFunc doubleIntF (hLower δ rRef 0) 2 ![lam₁, lam₂] 1 t z =
      z 3 - rRef' t 0 + lam₁ * (δ + reducedPos z 0 - rRef t 0) := fun t z ↦ by
    rw [nuFunc_eq_sum hcbfL.hrel ![lam₁, lam₂] 1 (by decide) t z, Finset.sum_range_succ,
      Finset.sum_range_one]
    rw [prefixPoly_succ, prefixPoly_zero, one_mul]
    simp only [Nat.zero_lt_succ, ↓reduceDIte, Polynomial.coeff_add, Polynomial.coeff_X,
      Polynomial.coeff_C, Fin.isValue, ↓reduceIte, one_ne_zero, modLieDeriv_zero]
    have huncurry0 : Function.uncurry (modLieDeriv doubleIntF (hLower δ rRef 0) 0) =
        fun p : ℝ × (Fin 6 → ℝ) ↦ δ + (-1) * (rRef p.1 0 - p.2 0) := by
      ext ⟨s, y⟩
      rw [modLieDeriv_zero, Function.uncurry_apply_pair, hLower_def, reducedPos_eq_coord]
      change δ + y 0 - rRef s 0 = δ + (-1) * (rRef s 0 - y 0)
      ring
    rw [modLieDeriv_succ, modLieDerivStep_def, huncurry0]
    have hval := (fderiv_affine_time_coord_doubleInt δ (-1) 0 t z
      (hasDerivAt_vec3_coord (hr1 t) 0)).1 (doubleIntF t z)
    rw [hval, show doubleIntF t z 0 = z 3 from doubleIntF_apply_lt z 0, hlam0]
    simp only [hLower_def]
    ring
  have hinitU : ∀ k : Fin 2, 0 ≤ nuFunc doubleIntF (hUpper δ rRef 0) 2 ![lam₁, lam₂] k.1 0 (x 0) :=
    fun k ↦ by
      fin_cases k
      · dsimp only [x]
        rw [nuFunc_zero, hUpper_def, reducedPos_mkReducedState]
        simp [rRef, δ]; norm_num
      · dsimp only; rw [hnuU_1]
        dsimp only [x]
        rw [reducedPos_mkReducedState,
          show mkReducedState (rRef 0) (rRef' 0) 3 = rRef' 0 0 from rfl]
        simp [rRef, rRef']
        norm_num [δ, lam₁]
  have hinitL : ∀ k : Fin 2, 0 ≤ nuFunc doubleIntF (hLower δ rRef 0) 2 ![lam₁, lam₂] k.1 0 (x 0) :=
    fun k ↦ by
      fin_cases k
      · dsimp only [x]
        rw [nuFunc_zero, hLower_def, reducedPos_mkReducedState]
        simp [rRef, δ]; norm_num
      · dsimp only; rw [hnuL_1]
        dsimp only [x]
        rw [reducedPos_mkReducedState,
          show mkReducedState (rRef 0) (rRef' 0) 3 = rRef' 0 0 from rfl]
        simp [rRef, rRef']
        norm_num [δ, lam₁]
  have hinvU := (highOrderCBF_invariant (u := fun t _ ↦ rRef'' t 0) hcbfU hx_c hx_d
    (fun t _ ↦ (hmem t).1) hinitU).2
  have hinvL := (highOrderCBF_invariant (u := fun t _ ↦ rRef'' t 0) hcbfL hx_c hx_d
    (fun t _ ↦ (hmem t).2) hinitL).2
  exact ⟨hcbfU, hcbfL, hfeas, fun t ht ↦ ⟨hinvU t ht, hinvL t ht⟩⟩

end Papers.arxiv_2111_00951
