module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lin Deng, Zhenyun Qin, "Soliton resolution
   for the Harry Dym equation with weighted Sobolev initial data", arXiv:2103.10053 (v1),
   https://arxiv.org/abs/2103.10053. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_10053.LaxSpectral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Outer Model Riemann–Hilbert Problem, Uniqueness, and Refutation of Proposition 7.1

This module formalizes the reflectionless discrete-spectrum Riemann–Hilbert problem (`RHP 8`,
`HDE.tex:1101–1116`), the trace-formula Blaschke subproduct factorization (7.3) (`HDE.tex:1125`),
Liouville uniqueness away from the critical locus, and the disproof of `Proposition 7.1`
(`\label{p8}`, `HDE.tex:1117–1119`) from Section 7 of Lin Deng and Zhenyun Qin, *"Soliton
resolution for the Harry Dym equation with weighted Sobolev initial data"* (`arXiv:2103.10053v1`).

## Mathematical summary

For discrete data $\sigma_d = \{(\lambda_1, c_1)\}$ with $\lambda_1 \in \mathbb{C}_+$ and
$\kappa_1 = c_1 e^{2 i \theta(\lambda_1)}$, the conjugated residue matrix in `RHP 8` satisfies
$-\sigma_2 \overline{K_1} \sigma_2 = \begin{pmatrix} 0 & \overline{\kappa_1} \\ 0 & 0 \end{pmatrix}$
(with a positive sign, matching the $\sigma_1$-symmetry of the Harry Dym RHP rather than the
skew-Hermitian $\sigma_2$-symmetry of focusing NLS). By Liouville's theorem, any solution of
`RHP 8` must be rational of the form
$m(\lambda) = I + (\lambda - \lambda_1)^{-1} R_+ + (\lambda - \bar{\lambda}_1)^{-1} R_-$, reducing
the residue equations to a $2 \times 2$ linear system with determinant factor
$1 - \frac{\|\kappa_1\|^2}{4 (\mathrm{Im}\lambda_1)^2}$:

- When $\|\kappa_1\| \ne 2 \mathrm{Im}\lambda_1$, any solution to `RHP 8` is unique
  (`rhp8_singlePole_unique`).
- When $\|\kappa_1\| = 2 \mathrm{Im}\lambda_1 > 0$, the residue system becomes inconsistent
  ($0 = \overline{\kappa_1} \ne 0$) and **no** solution to `RHP 8` exists, refuting the
  existence claim of `Proposition 7.1` (`refute_prop7_1_rhp8_existence`, paired with
  non-vacuity witness `nonvacuity_prop7_1_hypotheses`).

## Main declarations

- `Papers.«arxiv-2103.10053».residueMatrixK`, `conjResidueMatrixK`,
  `conjResidueMatrixK_eq_of`: discrete residue matrices in `RHP 8` (`HDE.tex:1108–1115`).
- `Papers.«arxiv-2103.10053».traceBlaschkeSubproduct`,
  `Papers.«arxiv-2103.10053».traceBlaschkeSubproduct_mul_sdiff`: trace-formula factorization (7.3)
  (`HDE.tex:1125–1126`).
- `Papers.«arxiv-2103.10053».IsSinglePoleRHP8Solution`: exact specification of `RHP 8` for $N = 1$
  (`HDE.tex:1101–1116`).
- `Papers.«arxiv-2103.10053».rhp8_singlePole_unique`: uniqueness of solutions to `RHP 8` via
  Liouville's theorem.
- `Papers.«arxiv-2103.10053».refute_prop7_1_rhp8_existence` and
  `Papers.«arxiv-2103.10053».nonvacuity_prop7_1_hypotheses`: disproof of `Proposition 7.1`
  (`\label{p8}`, `HDE.tex:1117–1119`) and non-vacuity witness.

## Source correspondence

- `RHP 8` (`HDE.tex:1101–1116`): `residueMatrixK`, `conjResidueMatrixK`,
  `IsSinglePoleRHP8Solution`.
- `Proposition 7.1` `\label{p8}` (`HDE.tex:1117–1119`): `rhp8_singlePole_unique`,
  `refute_prop7_1_rhp8_existence`.
- Trace formula splitting (7.3) (`HDE.tex:1125–1126`): `traceBlaschkeSubproduct`,
  `traceBlaschkeSubproduct_mul_sdiff`.
-/

public section

namespace Papers.arxiv_2103_10053

open Complex Filter Matrix Metric Set

/-! ### Trace-formula Blaschke subproducts (7.3) (`HDE.tex:1123–1127`) -/

/-- Partial Blaschke product
$a_\triangle(\lambda) = \prod_{z \in \triangle} \frac{\lambda - z}{\lambda - \bar{z}}$ from (7.3)
(`HDE.tex:1125`). -/
noncomputable def traceBlaschkeSubproduct (sub : Finset ℂ) (lam : ℂ) : ℂ :=
  ∏ z ∈ sub, (lam - z) / (lam - starRingEnd ℂ z)

/-- Exact multiplicative splitting $a_\triangle(\lambda) a_{\Lambda \setminus \triangle}(\lambda) =
a_\Lambda(\lambda)$ from (7.3) (`HDE.tex:1125–1126`). -/
theorem traceBlaschkeSubproduct_mul_sdiff [DecidableEq ℂ] {poles sub : Finset ℂ}
    (hsub : sub ⊆ poles) (lam : ℂ) :
    traceBlaschkeSubproduct sub lam * traceBlaschkeSubproduct (poles \ sub) lam =
      traceBlaschkeSubproduct poles lam := by
  unfold traceBlaschkeSubproduct
  have heq :=
    Finset.prod_inter_mul_prod_sdiff poles sub fun z ↦ (lam - z) / (lam - starRingEnd ℂ z)
  rwa [Finset.inter_eq_right.mpr hsub] at heq

/-! ### Residue matrices and specification of `RHP 8` (`HDE.tex:1101–1116`) -/

/-- Nilpotent lower-triangular residue factor
$K_n = \begin{pmatrix} 0 & 0 \\ \kappa_n & 0 \end{pmatrix}$ in `RHP 8` (`HDE.tex:1112–1115`). -/
noncomputable def residueMatrixK (κ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(0 : ℂ), 0], ![κ, 0]]

/-- Conjugated lower-half-plane residue factor $-\sigma_2 \overline{K_n} \sigma_2$ in `RHP 8`
(`HDE.tex:1109`). -/
noncomputable def conjResidueMatrixK (κ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  -sigma2 * residueMatrixK (starRingEnd ℂ κ) * sigma2

/-- Explicit evaluation $-\sigma_2 \overline{K_n} \sigma_2 =
\begin{pmatrix} 0 & \overline{\kappa_n} \\ 0 & 0 \end{pmatrix}$ (`HDE.tex:463, 1109`). -/
theorem conjResidueMatrixK_eq_of (κ : ℂ) :
    conjResidueMatrixK κ = Matrix.of ![![(0 : ℂ), starRingEnd ℂ κ], ![0, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [conjResidueMatrixK, residueMatrixK, sigma2_eq_of]
  · simp [conjResidueMatrixK, residueMatrixK, sigma2_eq_of]
    ring_nf
    simp [I_sq]
  · simp [conjResidueMatrixK, residueMatrixK, sigma2_eq_of]
  · simp [conjResidueMatrixK, residueMatrixK, sigma2_eq_of]

/-- Solution predicate for `RHP 8` (`HDE.tex:1101–1116`) with single discrete datum
$(\lambda_1, c_1)$ and $\kappa_1 = c_1 e^{2 i \theta(\lambda_1)}$:
1. $m$ is entrywise complex-differentiable on $\mathbb{C} \setminus \{\lambda_1, \bar{\lambda}_1\}$,
2. $m(\lambda) \to I$ as $\lambda \to \infty$ (`cocompact ℂ`), and
3. $m$ has at most simple poles at $\lambda_1$ and $\bar{\lambda}_1$ whose residues $R_+, R_-$ and
   local analytic parts $H_+, H_-$ satisfy $\mathrm{Res}_{\lambda_1} m =
   \lim_{\lambda \to \lambda_1} m(\lambda) K_1$ and $\mathrm{Res}_{\bar{\lambda}_1} m =
   \lim_{\lambda \to \bar{\lambda}_1} m(\lambda)(-\sigma_2 \overline{K_1} \sigma_2)$. -/
def IsSinglePoleRHP8Solution (lam1 κ1 : ℂ) (m : ℂ → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  (∀ i j : Fin 2, DifferentiableOn ℂ (fun z ↦ m z i j) ({lam1, starRingEnd ℂ lam1}ᶜ)) ∧
    Tendsto m (cocompact ℂ) (nhds 1) ∧
    ∃ (RPlus RMinus : Matrix (Fin 2) (Fin 2) ℂ)
      (HPlus HMinus : ℂ → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ i j : Fin 2, DifferentiableAt ℂ (fun z ↦ HPlus z i j) lam1) ∧
      (∀ i j : Fin 2, DifferentiableAt ℂ (fun z ↦ HMinus z i j) (starRingEnd ℂ lam1)) ∧
      (∀ᶠ z in nhdsWithin lam1 {lam1}ᶜ, m z = (z - lam1)⁻¹ • RPlus + HPlus z) ∧
      (∀ᶠ z in nhdsWithin (starRingEnd ℂ lam1) {starRingEnd ℂ lam1}ᶜ,
        m z = (z - starRingEnd ℂ lam1)⁻¹ • RMinus + HMinus z) ∧
      RPlus * residueMatrixK κ1 = 0 ∧
      RPlus = HPlus lam1 * residueMatrixK κ1 ∧
      RMinus * conjResidueMatrixK κ1 = 0 ∧
      RMinus = HMinus (starRingEnd ℂ lam1) * conjResidueMatrixK κ1

private lemma tendsto_inv_sub_cocompact (c : ℂ) :
    Tendsto (fun z : ℂ ↦ (z - c)⁻¹) (cocompact ℂ) (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  refine Filter.mem_of_superset (isCompact_closedBall c ε⁻¹).compl_mem_cocompact
    fun z hz ↦ ?_
  have hgt : ε⁻¹ < ‖z - c‖ := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  change dist (z - c)⁻¹ 0 < ε
  rw [dist_zero_right, norm_inv]
  exact inv_lt_of_inv_lt₀ hε hgt

private lemma differentiableAt_inv_sub_mul {a c : ℂ} (h : a ≠ c) (r : ℂ) :
    DifferentiableAt ℂ (fun w : ℂ ↦ (w - c)⁻¹ * r) a := by
  have hsub : DifferentiableAt ℂ (fun w : ℂ ↦ w - c) a := by
    change DifferentiableAt ℂ (id - fun _ : ℂ ↦ c) a
    exact differentiableAt_id.sub (differentiableAt_const c)
  have hinv : DifferentiableAt ℂ (fun w : ℂ ↦ (w - c)⁻¹) a :=
    hsub.inv (sub_ne_zero.mpr h)
  exact hinv.mul_const r

private lemma upper_ne_conj {lam1 : ℂ} (hpos : 0 < lam1.im) :
    lam1 ≠ starRingEnd ℂ lam1 := by
  intro heq
  have him := congrArg Complex.im heq
  simp only [Complex.conj_im] at him
  linarith

/-- Liouville partial-fraction reduction for `RHP 8`: every solution `m` of
`IsSinglePoleRHP8Solution lam1 κ1 m` with $\mathrm{Im}\lambda_1 > 0$ satisfies
$m(z) = I + (z - \lambda_1)^{-1} R_+ + (z - \bar{\lambda}_1)^{-1} R_-$ on
$\mathbb{C} \setminus \{\lambda_1, \bar{\lambda}_1\}$, with
$H_+(\lambda_1) = I + (\lambda_1 - \bar{\lambda}_1)^{-1} R_-$ and
$H_-(\bar{\lambda}_1) = I + (\bar{\lambda}_1 - \lambda_1)^{-1} R_+$. -/
private lemma rhp8_singlePole_laurent_identity {lam1 κ1 : ℂ} (hpos : 0 < lam1.im)
    {m : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hm : IsSinglePoleRHP8Solution lam1 κ1 m) :
    ∃ (RPlus RMinus : Matrix (Fin 2) (Fin 2) ℂ),
      (∀ z : ℂ, z ≠ lam1 → z ≠ starRingEnd ℂ lam1 →
        m z = 1 + (z - lam1)⁻¹ • RPlus + (z - starRingEnd ℂ lam1)⁻¹ • RMinus) ∧
      RPlus * residueMatrixK κ1 = 0 ∧
      RPlus = (1 + (lam1 - starRingEnd ℂ lam1)⁻¹ • RMinus) * residueMatrixK κ1 ∧
      RMinus * conjResidueMatrixK κ1 = 0 ∧
      RMinus = (1 + (starRingEnd ℂ lam1 - lam1)⁻¹ • RPlus) * conjResidueMatrixK κ1 := by
  classical
  rcases hm with ⟨hdiff_off, htend_inf, RPlus, RMinus, HPlus, HMinus,
    hHPlus_diff, hHMinus_diff, h_near_plus, h_near_minus,
    hRP_nil, hRP_eq, hRM_nil, hRM_eq⟩
  have hne : lam1 ≠ starRingEnd ℂ lam1 := upper_ne_conj hpos
  let g : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun z ↦
    if z = lam1 then HPlus lam1 - (lam1 - starRingEnd ℂ lam1)⁻¹ • RMinus
    else if z = starRingEnd ℂ lam1 then
      HMinus (starRingEnd ℂ lam1) - (starRingEnd ℂ lam1 - lam1)⁻¹ • RPlus
    else m z - (z - lam1)⁻¹ • RPlus - (z - starRingEnd ℂ lam1)⁻¹ • RMinus
  have hg_entire : ∀ i j : Fin 2, Differentiable ℂ (fun z ↦ g z i j) := by
    intro i j z
    by_cases hz1 : z = lam1
    · rw [hz1]
      have hd1 := differentiableAt_inv_sub_mul hne (RMinus i j)
      have hd_rhs : DifferentiableAt ℂ
          (fun w : ℂ ↦ HPlus w i j - (w - starRingEnd ℂ lam1)⁻¹ * RMinus i j) lam1 := by
        change DifferentiableAt ℂ
          ((fun w : ℂ ↦ HPlus w i j) -
            (fun w : ℂ ↦ (w - starRingEnd ℂ lam1)⁻¹ * RMinus i j)) lam1
        exact (hHPlus_diff i j).sub hd1
      have h_ev := eventually_nhdsWithin_iff.mp h_near_plus
      have heq_nhds : (fun w : ℂ ↦ g w i j) =ᶠ[nhds lam1]
          fun w : ℂ ↦ HPlus w i j - (w - starRingEnd ℂ lam1)⁻¹ * RMinus i j := by
        refine Filter.eventually_of_mem (Filter.inter_mem h_ev (isOpen_ne.mem_nhds hne))
          fun w ⟨hw_near, hw_ne2⟩ ↦ ?_
        by_cases hw1 : w = lam1
        · subst hw1
          simp [g]
        · have hm_w := hw_near hw1
          have hw_ne2' : w ≠ starRingEnd ℂ lam1 := hw_ne2
          simp [g, hw1, hw_ne2', hm_w]
      exact hd_rhs.congr_of_eventuallyEq heq_nhds
    · by_cases hz2 : z = starRingEnd ℂ lam1
      · rw [hz2]
        have hd1 := differentiableAt_inv_sub_mul hne.symm (RPlus i j)
        have hd_rhs : DifferentiableAt ℂ
            (fun w : ℂ ↦ HMinus w i j - (w - lam1)⁻¹ * RPlus i j) (starRingEnd ℂ lam1) := by
          change DifferentiableAt ℂ
            ((fun w : ℂ ↦ HMinus w i j) - (fun w : ℂ ↦ (w - lam1)⁻¹ * RPlus i j))
            (starRingEnd ℂ lam1)
          exact (hHMinus_diff i j).sub hd1
        have h_ev := eventually_nhdsWithin_iff.mp h_near_minus
        have heq_nhds : (fun w : ℂ ↦ g w i j) =ᶠ[nhds (starRingEnd ℂ lam1)]
            fun w : ℂ ↦ HMinus w i j - (w - lam1)⁻¹ * RPlus i j := by
          refine Filter.eventually_of_mem (Filter.inter_mem h_ev (isOpen_ne.mem_nhds hne.symm))
            fun w ⟨hw_near, hw_ne1⟩ ↦ ?_
          by_cases hw2 : w = starRingEnd ℂ lam1
          · subst hw2
            simp [g, hne.symm]
          · have hm_w := hw_near hw2
            have hw_ne1' : w ≠ lam1 := hw_ne1
            simp [g, hw_ne1', hw2, hm_w]
            ring
        exact hd_rhs.congr_of_eventuallyEq heq_nhds
      · have hopen : IsOpen ({lam1, starRingEnd ℂ lam1}ᶜ : Set ℂ) :=
          (isClosed_singleton.union isClosed_singleton).isOpen_compl
        have hz_mem : z ∈ ({lam1, starRingEnd ℂ lam1}ᶜ : Set ℂ) := by
          simp [hz1, hz2]
        have hd0 := (hdiff_off i j).differentiableAt (hopen.mem_nhds hz_mem)
        have hd1 := differentiableAt_inv_sub_mul hz1 (RPlus i j)
        have hd2 := differentiableAt_inv_sub_mul hz2 (RMinus i j)
        have hd_off : DifferentiableAt ℂ
            (fun w : ℂ ↦ m w i j - (w - lam1)⁻¹ * RPlus i j -
              (w - starRingEnd ℂ lam1)⁻¹ * RMinus i j) z := by
          change DifferentiableAt ℂ
            (((fun w : ℂ ↦ m w i j) - (fun w : ℂ ↦ (w - lam1)⁻¹ * RPlus i j)) -
              (fun w : ℂ ↦ (w - starRingEnd ℂ lam1)⁻¹ * RMinus i j)) z
          exact (hd0.sub hd1).sub hd2
        have heq_nhds : (fun w : ℂ ↦ g w i j) =ᶠ[nhds z]
            fun w : ℂ ↦ m w i j - (w - lam1)⁻¹ * RPlus i j -
              (w - starRingEnd ℂ lam1)⁻¹ * RMinus i j := by
          refine Filter.eventually_of_mem (hopen.mem_nhds hz_mem) fun w hw ↦ ?_
          have hw1 : w ≠ lam1 := fun h ↦ hw (Or.inl h)
          have hw2 : w ≠ starRingEnd ℂ lam1 := fun h ↦ hw (Or.inr h)
          simp [g, hw1, hw2]
        exact hd_off.congr_of_eventuallyEq heq_nhds
  have hg_inf : ∀ i j : Fin 2,
      Tendsto (fun z : ℂ ↦ g z i j) (cocompact ℂ) (nhds ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j)) := by
    intro i j
    have hm_ij : Tendsto (fun z : ℂ ↦ m z i j) (cocompact ℂ)
        (nhds ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j)) :=
      (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp htend_inf) i)) j
    have h1 := (tendsto_inv_sub_cocompact lam1).mul_const (RPlus i j)
    have h2 := (tendsto_inv_sub_cocompact (starRingEnd ℂ lam1)).mul_const (RMinus i j)
    have hcomb : Tendsto
        (fun z : ℂ ↦ m z i j - (z - lam1)⁻¹ * RPlus i j -
          (z - starRingEnd ℂ lam1)⁻¹ * RMinus i j)
        (cocompact ℂ) (nhds ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j)) := by
      simpa using (hm_ij.sub h1).sub h2
    have hcocomp : ({lam1, starRingEnd ℂ lam1}ᶜ : Set ℂ) ∈ cocompact ℂ :=
      (isCompact_singleton.union isCompact_singleton).compl_mem_cocompact
    refine hcomb.congr' (Filter.eventuallyEq_of_mem hcocomp fun z hz ↦ ?_)
    have hz1 : z ≠ lam1 := fun h ↦ hz (Or.inl h)
    have hz2 : z ≠ starRingEnd ℂ lam1 := fun h ↦ hz (Or.inr h)
    simp [g, hz1, hz2]
  have hg_const : ∀ z : ℂ, g z = 1 := by
    intro z
    ext i j
    have hfn := (hg_entire i j).eq_const_of_tendsto_cocompact (hg_inf i j)
    exact congrFun hfn z
  have hHP_val : HPlus lam1 = 1 + (lam1 - starRingEnd ℂ lam1)⁻¹ • RMinus := by
    have h1 := hg_const lam1
    simp only [g, ↓reduceIte] at h1
    exact sub_eq_iff_eq_add.mp h1
  have hHM_val : HMinus (starRingEnd ℂ lam1) =
      1 + (starRingEnd ℂ lam1 - lam1)⁻¹ • RPlus := by
    have h2 := hg_const (starRingEnd ℂ lam1)
    simp only [g, hne.symm, ↓reduceIte] at h2
    exact sub_eq_iff_eq_add.mp h2
  refine ⟨RPlus, RMinus, ?_, hRP_nil, ?_, hRM_nil, ?_⟩
  · intro z hz1 hz2
    have hz := hg_const z
    simp only [g, hz1, hz2, ↓reduceIte] at hz
    have hz' : m z - (z - lam1)⁻¹ • RPlus = 1 + (z - starRingEnd ℂ lam1)⁻¹ • RMinus :=
      sub_eq_iff_eq_add.mp hz
    have hz'' : m z = 1 + (z - starRingEnd ℂ lam1)⁻¹ • RMinus + (z - lam1)⁻¹ • RPlus :=
      sub_eq_iff_eq_add.mp hz'
    rw [hz'', add_right_comm]
  · rwa [← hHP_val]
  · rwa [← hHM_val]

/-- **Disproof of `Proposition 7.1` (`\label{p8}`, `HDE.tex:1117–1119`)**:
for any discrete datum $(\lambda_1, c_1)$ with $\lambda_1 \in \mathbb{C}_+$
($\mathrm{Im}\lambda_1 > 0$) and $\|\kappa_1\| = 2 \mathrm{Im}\lambda_1$ (where
$\kappa_1 = c_1 e^{2 i \theta(\lambda_1)}$), `RHP 8` admits **no** solution. -/
theorem refute_prop7_1_rhp8_existence {lam1 κ1 : ℂ} (hpos : 0 < lam1.im)
    (hcrit : ‖κ1‖ = 2 * lam1.im) :
    ¬ ∃ m : ℂ → Matrix (Fin 2) (Fin 2) ℂ, IsSinglePoleRHP8Solution lam1 κ1 m := by
  rintro ⟨m, hm⟩
  obtain ⟨RPlus, RMinus, _, _, hRP_eq, _, hRM_eq⟩ := rhp8_singlePole_laurent_identity hpos hm
  have hsub_pos : lam1 - starRingEnd ℂ lam1 = 2 * I * (lam1.im : ℂ) := by
    apply Complex.ext
    · simp [Complex.sub_re]
    · simp [Complex.sub_im]; ring
  have hsub_neg : starRingEnd ℂ lam1 - lam1 = -(2 * I * (lam1.im : ℂ)) := by
    linear_combination -hsub_pos
  have him_ne : (lam1.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have h2i_ne : (2 : ℂ) * I * (lam1.im : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) him_ne
  have hRP00 : RPlus 0 0 = ((2 * I * (lam1.im : ℂ))⁻¹ * RMinus 0 1) * κ1 := by
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A 0 0) hRP_eq
    rw [hsub_pos] at h
    simpa [residueMatrixK, Matrix.mul_apply, Fin.sum_univ_two] using h
  have hRM01 : RMinus 0 1 =
      (1 - (2 * I * (lam1.im : ℂ))⁻¹ * RPlus 0 0) * starRingEnd ℂ κ1 := by
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A 0 1) hRM_eq
    rw [hsub_neg, conjResidueMatrixK_eq_of] at h
    simpa [Matrix.mul_apply, Fin.sum_univ_two, neg_inv] using h
  have hnorm_sq : κ1 * starRingEnd ℂ κ1 = 4 * (lam1.im : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hcrit]
    push_cast
    ring
  have hcontra : starRingEnd ℂ κ1 = 0 := by
    rw [hRP00] at hRM01
    have hclear : (4 * (lam1.im : ℂ) ^ 2) * RMinus 0 1 =
        (4 * (lam1.im : ℂ) ^ 2) * starRingEnd ℂ κ1 +
          (κ1 * starRingEnd ℂ κ1) * RMinus 0 1 := by
      field_simp [h2i_ne, him_ne] at hRM01 ⊢
      ring_nf at hRM01 ⊢
      simp only [I_sq] at hRM01
      linear_combination -hRM01
    rw [hnorm_sq] at hclear
    have hzero : (4 * (lam1.im : ℂ) ^ 2) * starRingEnd ℂ κ1 = 0 := by
      linear_combination -hclear
    exact (mul_eq_zero.mp hzero).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 him_ne))
  have hκ_zero : κ1 = 0 := (map_eq_zero (starRingEnd ℂ)).mp hcontra
  rw [hκ_zero, norm_zero] at hcrit
  linarith

/-- Public non-vacuity witness for `refute_prop7_1_rhp8_existence`: the non-degenerate upper-half
plane pole $\lambda_1 = i \in \mathbb{C}_+$ with coupling $\kappa_1 = 2 \ne 0$ satisfies all local
hypotheses of `RHP 8` while admitting no solution. -/
theorem nonvacuity_prop7_1_hypotheses :
    ∃ (lam1 κ1 : ℂ), 0 < lam1.im ∧ κ1 ≠ 0 ∧ ‖κ1‖ = 2 * lam1.im ∧
      ¬ ∃ m : ℂ → Matrix (Fin 2) (Fin 2) ℂ, IsSinglePoleRHP8Solution lam1 κ1 m := by
  refine ⟨I, 2, by simp, by norm_num, by simp, ?_⟩
  exact refute_prop7_1_rhp8_existence (by simp) (by simp)

/-- Liouville uniqueness for `RHP 8` away from the critical locus
$\|\kappa_1\| = 2 \mathrm{Im}\lambda_1$: any two solutions of `IsSinglePoleRHP8Solution`
agree on $\mathbb{C} \setminus \{\lambda_1, \bar{\lambda}_1\}$. -/
theorem rhp8_singlePole_unique {lam1 κ1 : ℂ} (hpos : 0 < lam1.im)
    (hnoncrit : ‖κ1‖ ≠ 2 * lam1.im)
    {m₁ m₂ : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hm₁ : IsSinglePoleRHP8Solution lam1 κ1 m₁)
    (hm₂ : IsSinglePoleRHP8Solution lam1 κ1 m₂)
    {z : ℂ} (hz1 : z ≠ lam1) (hz2 : z ≠ starRingEnd ℂ lam1) :
    m₁ z = m₂ z := by
  obtain ⟨RP₁, RM₁, hform₁, _, hRP₁, _, hRM₁⟩ := rhp8_singlePole_laurent_identity hpos hm₁
  obtain ⟨RP₂, RM₂, hform₂, _, hRP₂, _, hRM₂⟩ := rhp8_singlePole_laurent_identity hpos hm₂
  have hsub_pos : lam1 - starRingEnd ℂ lam1 = 2 * I * (lam1.im : ℂ) := by
    apply Complex.ext
    · simp [Complex.sub_re]
    · simp [Complex.sub_im]; ring
  have hsub_neg : starRingEnd ℂ lam1 - lam1 = -(2 * I * (lam1.im : ℂ)) := by
    linear_combination -hsub_pos
  have him_ne : (lam1.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have h2i_ne : (2 : ℂ) * I * (lam1.im : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) him_ne
  have hdet_ne : (4 * (lam1.im : ℂ) ^ 2 - (‖κ1‖ : ℂ) ^ 2) ≠ 0 := by
    intro h0
    have hR : 4 * lam1.im ^ 2 - ‖κ1‖ ^ 2 = 0 := by exact_mod_cast h0
    have hsq : ‖κ1‖ ^ 2 = (2 * lam1.im) ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | hneg
    · exact hnoncrit heq
    · have hnn : 0 ≤ ‖κ1‖ := norm_nonneg κ1
      linarith
  have hnorm_sq : κ1 * starRingEnd ℂ κ1 = (‖κ1‖ : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  have hRM_eq : RM₁ = RM₂ := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · have h1 : RM₁ 0 0 = 0 := by
        have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A 0 0) hRM₁
        rw [conjResidueMatrixK_eq_of] at h
        simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
      have h2 : RM₂ 0 0 = 0 := by
        have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A 0 0) hRM₂
        rw [conjResidueMatrixK_eq_of] at h
        simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
      exact h1.trans h2.symm
    · have hp1 : RP₁ 0 0 = ((2 * I * (lam1.im : ℂ))⁻¹ * RM₁ 0 1) * κ1 := by
        have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A 0 0) hRP₁
        rw [hsub_pos] at h
        simpa [residueMatrixK, Matrix.mul_apply, Fin.sum_univ_two] using h
      have hp2 : RP₂ 0 0 = ((2 * I * (lam1.im : ℂ))⁻¹ * RM₂ 0 1) * κ1 := by
        have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A 0 0) hRP₂
        rw [hsub_pos] at h
        simpa [residueMatrixK, Matrix.mul_apply, Fin.sum_univ_two] using h
      have hm1 : RM₁ 0 1 = (1 - (2 * I * (lam1.im : ℂ))⁻¹ * RP₁ 0 0) * starRingEnd ℂ κ1 := by
        have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A 0 1) hRM₁
        rw [hsub_neg, conjResidueMatrixK_eq_of] at h
        simpa [Matrix.mul_apply, Fin.sum_univ_two, neg_inv] using h
      have hm2 : RM₂ 0 1 = (1 - (2 * I * (lam1.im : ℂ))⁻¹ * RP₂ 0 0) * starRingEnd ℂ κ1 := by
        have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A 0 1) hRM₂
        rw [hsub_neg, conjResidueMatrixK_eq_of] at h
        simpa [Matrix.mul_apply, Fin.sum_univ_two, neg_inv] using h
      rw [hp1] at hm1
      rw [hp2] at hm2
      have hclear1 : (4 * (lam1.im : ℂ) ^ 2) * RM₁ 0 1 =
          (4 * (lam1.im : ℂ) ^ 2) * starRingEnd ℂ κ1 +
            (κ1 * starRingEnd ℂ κ1) * RM₁ 0 1 := by
        field_simp [h2i_ne, him_ne] at hm1 ⊢
        ring_nf at hm1 ⊢
        simp only [I_sq] at hm1
        linear_combination -hm1
      have hclear2 : (4 * (lam1.im : ℂ) ^ 2) * RM₂ 0 1 =
          (4 * (lam1.im : ℂ) ^ 2) * starRingEnd ℂ κ1 +
            (κ1 * starRingEnd ℂ κ1) * RM₂ 0 1 := by
        field_simp [h2i_ne, him_ne] at hm2 ⊢
        ring_nf at hm2 ⊢
        simp only [I_sq] at hm2
        linear_combination -hm2
      have hdiff : (4 * (lam1.im : ℂ) ^ 2 - κ1 * starRingEnd ℂ κ1) *
          (RM₁ 0 1 - RM₂ 0 1) = 0 := by
        linear_combination hclear1 - hclear2
      rw [hnorm_sq] at hdiff
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hdet_ne)
    · have h1 : RM₁ 1 0 = 0 := by
        have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A 1 0) hRM₁
        rw [conjResidueMatrixK_eq_of] at h
        simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
      have h2 : RM₂ 1 0 = 0 := by
        have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A 1 0) hRM₂
        rw [conjResidueMatrixK_eq_of] at h
        simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
      exact h1.trans h2.symm
    · have hp1 : RP₁ 1 0 = (1 + (2 * I * (lam1.im : ℂ))⁻¹ * RM₁ 1 1) * κ1 := by
        have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A 1 0) hRP₁
        rw [hsub_pos] at h
        simpa [residueMatrixK, Matrix.mul_apply, Fin.sum_univ_two] using h
      have hp2 : RP₂ 1 0 = (1 + (2 * I * (lam1.im : ℂ))⁻¹ * RM₂ 1 1) * κ1 := by
        have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A 1 0) hRP₂
        rw [hsub_pos] at h
        simpa [residueMatrixK, Matrix.mul_apply, Fin.sum_univ_two] using h
      have hm1 : RM₁ 1 1 = (-(2 * I * (lam1.im : ℂ))⁻¹ * RP₁ 1 0) * starRingEnd ℂ κ1 := by
        have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A 1 1) hRM₁
        rw [hsub_neg, conjResidueMatrixK_eq_of] at h
        simpa [Matrix.mul_apply, Fin.sum_univ_two, neg_inv] using h
      have hm2 : RM₂ 1 1 = (-(2 * I * (lam1.im : ℂ))⁻¹ * RP₂ 1 0) * starRingEnd ℂ κ1 := by
        have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A 1 1) hRM₂
        rw [hsub_neg, conjResidueMatrixK_eq_of] at h
        simpa [Matrix.mul_apply, Fin.sum_univ_two, neg_inv] using h
      rw [hp1] at hm1
      rw [hp2] at hm2
      have hclear1 : (4 * (lam1.im : ℂ) ^ 2) * RM₁ 1 1 =
          (2 * I * (lam1.im : ℂ)) * κ1 * starRingEnd ℂ κ1 +
            (κ1 * starRingEnd ℂ κ1) * RM₁ 1 1 := by
        field_simp [h2i_ne, him_ne] at hm1 ⊢
        ring_nf at hm1 ⊢
        simp only [I_sq] at hm1
        linear_combination -hm1
      have hclear2 : (4 * (lam1.im : ℂ) ^ 2) * RM₂ 1 1 =
          (2 * I * (lam1.im : ℂ)) * κ1 * starRingEnd ℂ κ1 +
            (κ1 * starRingEnd ℂ κ1) * RM₂ 1 1 := by
        field_simp [h2i_ne, him_ne] at hm2 ⊢
        ring_nf at hm2 ⊢
        simp only [I_sq] at hm2
        linear_combination -hm2
      have hdiff : (4 * (lam1.im : ℂ) ^ 2 - κ1 * starRingEnd ℂ κ1) *
          (RM₁ 1 1 - RM₂ 1 1) = 0 := by
        linear_combination hclear1 - hclear2
      rw [hnorm_sq] at hdiff
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hdet_ne)
  have hRP_eq : RP₁ = RP₂ := by
    rw [hRP₁, hRP₂, hRM_eq]
  rw [hform₁ z hz1 hz2, hform₂ z hz1 hz2, hRP_eq, hRM_eq]

end Papers.arxiv_2103_10053
