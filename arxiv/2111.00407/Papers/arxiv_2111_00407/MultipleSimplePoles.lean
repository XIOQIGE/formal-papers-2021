module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Khosravi, Roy S. Smith,
   "Regularized Identification with Internal Positivity Side-Information", arXiv:2111.00407
   (v1), https://arxiv.org/abs/2111.00407. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_00407.RepresenterBridge
public import PaperLib.Optimization.Control.PositiveSystem.ModalDominantPole

/-!
# Cyclotomic Modes and Dominant-Pole Positivity Cones

Cyclotomic dominant-mode sequences, periodic equivalence, $n = 1$ reduction, and internal
positivity inclusions for Section 7.2 (multiple simple dominant poles on the cyclotomic circle
$\rho \zeta_n^k$) of M. Khosravi and R. S. Smith, *Regularized Identification with Internal
Positivity Side-Information*, `arXiv:2111.00407v1`, proved under standard Lean axioms (see
`MultipleSimplePolesDFT` and `MultipleSimplePolesQP` for the DFT matrix parametrization and QP
stabilization theorem).

## Main declarations

- **Cyclotomic modes and dominant-pole sets**: `snpModeRe`, `snpModeIm`, `snpDominantMode`,
  `snpImagMode`, `memℓp_snpModeRe`, `memℓp_snpModeIm`, `memℓp_snpDominantMode`,
  `cyclicDomModeSet`, `cyclicDomPoleSetVerbatim`, `cyclicDomPoleSet`, `unionCyclicDomPoleSet`,
  `cyclicDomPoleSet_subset_verbatim`.
- **Periodic characterization and internal positivity**: `mem_cyclicDomModeSet_iff_periodic`,
  `cyclicDomPoleSet_one_eq_simpleDomPoleSet`, `cyclicDomPoleSet_subset_intPosSet`,
  `unionCyclicDomPoleSet_subset_intPosSet`.

## Source correspondence

Anchored to `sec_007_Extentions.tex` (`arXiv:2111.00407v1`,
lines 153--190):
- Dominant-mode sets `\label{eqn:Pscrna}` and internal positivity discussion.

## Formalization notes

In Eq. (93) (`sec_007_Extentions.tex`, line 171), $\mathscr{P}_\rho^{(n)}$ writes
$\liminf_{t \to \infty} \rho^{-t} |h_t| = 0$ rather than $\lim_{t \to \infty} \rho^{-t} h_t = 0$.
Both `cyclicDomPoleSetVerbatim` and `cyclicDomPoleSet` are formalized; see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2111_00407

open scoped BigOperators ENNReal InnerProductSpace Matrix

/-! ### 1. Cyclotomic Modes and Dominant-Pole Sets -/

/-- Real cyclotomic basis sequence $f_{\rho, k}^{\mathrm{r}}(t) = \rho^t \cos(2\pi k t / n)$. -/
noncomputable def snpModeRe (ρ : ℝ) (n k t : ℕ) : ℝ :=
  ρ ^ t * Real.cos (2 * Real.pi * (k : ℝ) * (t : ℝ) / (n : ℝ))

theorem snpModeRe_def (ρ : ℝ) (n k : ℕ) :
    snpModeRe ρ n k = fun t : ℕ ↦ ρ ^ t * Real.cos (2 * Real.pi * (k : ℝ) * (t : ℝ) / (n : ℝ)) := by
  rfl

@[simp]
lemma snpModeRe_apply (ρ : ℝ) (n k t : ℕ) :
    snpModeRe ρ n k t = ρ ^ t * Real.cos (2 * Real.pi * (k : ℝ) * (t : ℝ) / (n : ℝ)) := by rfl

@[simp]
theorem snpModeRe_zero (ρ : ℝ) (n : ℕ) : snpModeRe ρ n 0 = geomMode ρ := by
  ext t; simp [snpModeRe_apply, geomMode_apply]

/-- Imaginary cyclotomic basis sequence $f_{\rho, k}^{\mathrm{i}}(t) =
\rho^t \sin(2\pi k t / n)$. -/
noncomputable def snpModeIm (ρ : ℝ) (n k t : ℕ) : ℝ :=
  ρ ^ t * Real.sin (2 * Real.pi * (k : ℝ) * (t : ℝ) / (n : ℝ))

theorem snpModeIm_def (ρ : ℝ) (n k : ℕ) :
    snpModeIm ρ n k = fun t : ℕ ↦ ρ ^ t * Real.sin (2 * Real.pi * (k : ℝ) * (t : ℝ) / (n : ℝ)) := by
  rfl

@[simp]
lemma snpModeIm_apply (ρ : ℝ) (n k t : ℕ) :
    snpModeIm ρ n k t = ρ ^ t * Real.sin (2 * Real.pi * (k : ℝ) * (t : ℝ) / (n : ℝ)) := by rfl

@[simp]
theorem snpModeIm_zero (ρ : ℝ) (n : ℕ) : snpModeIm ρ n 0 = 0 := by
  ext t; simp [snpModeIm_apply]

/-- Real part $\sum_{k=0}^{n-1} (a_k^{\mathrm{r}} f_{\rho,k}^{\mathrm{r}}(t) -
a_k^{\mathrm{i}} f_{\rho,k}^{\mathrm{i}}(t))$ of the cyclotomic dominant mode. -/
noncomputable def snpDominantMode (ρ : ℝ) (n : ℕ) (aRe aIm : Fin n → ℝ) (t : ℕ) : ℝ :=
  ∑ k : Fin n, (aRe k * snpModeRe ρ n k.1 t - aIm k * snpModeIm ρ n k.1 t)

theorem snpDominantMode_def (ρ : ℝ) (n : ℕ) (aRe aIm : Fin n → ℝ) :
    snpDominantMode ρ n aRe aIm =
      fun t : ℕ ↦ ∑ k : Fin n, (aRe k * snpModeRe ρ n k.1 t - aIm k * snpModeIm ρ n k.1 t) := by
  rfl

@[simp]
lemma snpDominantMode_apply (ρ : ℝ) (n : ℕ) (aRe aIm : Fin n → ℝ) (t : ℕ) :
    snpDominantMode ρ n aRe aIm t =
      ∑ k : Fin n, (aRe k * snpModeRe ρ n k.1 t - aIm k * snpModeIm ρ n k.1 t) := by rfl

/-- Imaginary part $\sum_{k=0}^{n-1} (a_k^{\mathrm{i}} f_{\rho,k}^{\mathrm{r}}(t) +
a_k^{\mathrm{r}} f_{\rho,k}^{\mathrm{i}}(t))$ of the cyclotomic dominant mode. -/
noncomputable def snpImagMode (ρ : ℝ) (n : ℕ) (aRe aIm : Fin n → ℝ) (t : ℕ) : ℝ :=
  ∑ k : Fin n, (aIm k * snpModeRe ρ n k.1 t + aRe k * snpModeIm ρ n k.1 t)

theorem snpImagMode_def (ρ : ℝ) (n : ℕ) (aRe aIm : Fin n → ℝ) :
    snpImagMode ρ n aRe aIm =
      fun t : ℕ ↦ ∑ k : Fin n, (aIm k * snpModeRe ρ n k.1 t + aRe k * snpModeIm ρ n k.1 t) := by
  rfl

@[simp]
lemma snpImagMode_apply (ρ : ℝ) (n : ℕ) (aRe aIm : Fin n → ℝ) (t : ℕ) :
    snpImagMode ρ n aRe aIm t =
      ∑ k : Fin n, (aIm k * snpModeRe ρ n k.1 t + aRe k * snpModeIm ρ n k.1 t) := by rfl

/-- Cyclotomic dominant-mode $\ell^1$ summability for $|\rho| < 1$. -/
theorem memℓp_snpModeRe {ρ : ℝ} (hρ : |ρ| < 1) (n k : ℕ) : Memℓp (snpModeRe ρ n k) 1 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  refine (summable_geometric_of_lt_one (abs_nonneg ρ) hρ).of_nonneg_of_le
    (fun _ ↦ by positivity) fun t ↦ ?_
  rw [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs, snpModeRe_apply, abs_mul, abs_pow]
  exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg ρ) t) (Real.abs_cos_le_one _)

/-- Cyclotomic imaginary-mode $\ell^1$ summability for $|\rho| < 1$. -/
theorem memℓp_snpModeIm {ρ : ℝ} (hρ : |ρ| < 1) (n k : ℕ) : Memℓp (snpModeIm ρ n k) 1 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  refine (summable_geometric_of_lt_one (abs_nonneg ρ) hρ).of_nonneg_of_le
    (fun _ ↦ by positivity) fun t ↦ ?_
  rw [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs, snpModeIm_apply, abs_mul, abs_pow]
  exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg ρ) t) (Real.abs_sin_le_one _)

/-- Cyclotomic dominant-mode superposition belongs to $\ell^1$ whenever $|\rho| < 1$. -/
theorem memℓp_snpDominantMode {ρ : ℝ} (hρ : |ρ| < 1) (n : ℕ) (aRe aIm : Fin n → ℝ) :
    Memℓp (snpDominantMode ρ n aRe aIm) 1 := by
  have hsum : ∀ s : Finset (Fin n),
      Memℓp (fun t : ℕ ↦ ∑ k ∈ s, (aRe k * snpModeRe ρ n k.1 t - aIm k * snpModeIm ρ n k.1 t))
        1 := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty =>
      exact (zero_memℓp (α := ℕ) (E := fun _ ↦ ℝ) (p := 1)).mono fun _ ↦ by simp
    | insert k s hk ih =>
      have heq : (fun t : ℕ ↦
            ∑ j ∈ insert k s, (aRe j * snpModeRe ρ n j.1 t - aIm j * snpModeIm ρ n j.1 t)) =
          (aRe k • snpModeRe ρ n k.1 - aIm k • snpModeIm ρ n k.1) +
            (fun t : ℕ ↦
              ∑ j ∈ s, (aRe j * snpModeRe ρ n j.1 t - aIm j * snpModeIm ρ n j.1 t)) := by
        ext t; rw [Finset.sum_insert hk]; simp [smul_eq_mul]
      rw [heq]
      exact (((memℓp_snpModeRe hρ n k.1).const_smul (aRe k)).sub
        ((memℓp_snpModeIm hρ n k.1).const_smul (aIm k))).add ih
  simpa [snpDominantMode_def] using hsum Finset.univ

/-- Dominant-mode sequence set $\mathscr{F}_\rho^{(n)}$ of externally positive finite-Hankel-rank
sequences satisfying $(1 - \rho^n z^{-n}) F(z) \in \mathbb{R}_{n-1}[z^{-1}]$ and
$\liminf_{t \to \infty} \rho^{-t} f_t > 0$. -/
def cyclicDomModeSet (ρ : ℝ) (n : ℕ) : Set (ℕ → ℝ) :=
  {f | f ∈ extPosFiniteRankSet ∧
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ t in Filter.atTop, c ≤ f t / ρ ^ t) ∧
    ∃ P : Polynomial ℝ, (∀ k ≥ n, P.coeff k = 0) ∧
      ((1 - Polynomial.C (ρ ^ n) * Polynomial.X ^ n : Polynomial ℝ) : PowerSeries ℝ) *
        PositiveSystem.generatingSeries f = (P : PowerSeries ℝ)}

theorem cyclicDomModeSet_def (ρ : ℝ) (n : ℕ) :
    cyclicDomModeSet ρ n =
      {f | f ∈ extPosFiniteRankSet ∧
        (∃ c : ℝ, 0 < c ∧ ∀ᶠ t in Filter.atTop, c ≤ f t / ρ ^ t) ∧
        ∃ P : Polynomial ℝ, (∀ k ≥ n, P.coeff k = 0) ∧
          ((1 - Polynomial.C (ρ ^ n) * Polynomial.X ^ n : Polynomial ℝ) : PowerSeries ℝ) *
            PositiveSystem.generatingSeries f = (P : PowerSeries ℝ)} := by rfl

@[simp]
lemma mem_cyclicDomModeSet_iff {ρ : ℝ} {n : ℕ} {f : ℕ → ℝ} :
    f ∈ cyclicDomModeSet ρ n ↔
      f ∈ extPosFiniteRankSet ∧
        (∃ c : ℝ, 0 < c ∧ ∀ᶠ t in Filter.atTop, c ≤ f t / ρ ^ t) ∧
        ∃ P : Polynomial ℝ, (∀ k ≥ n, P.coeff k = 0) ∧
          ((1 - Polynomial.C (ρ ^ n) * Polynomial.X ^ n : Polynomial ℝ) : PowerSeries ℝ) *
            PositiveSystem.generatingSeries f = (P : PowerSeries ℝ) := by rfl

/-- Verbatim dominant-pole set $\mathscr{P}_\rho^{(n)}$ from `\label{eqn:Pscrna}` using
$\liminf_{t \to \infty} \rho^{-t} |h_t| = 0$ on `EReal`. -/
def cyclicDomPoleSetVerbatim (ρ : ℝ) (n : ℕ) : Set (ℕ → ℝ) :=
  {g | g ∈ extPosFiniteRankSet ∧
    ∃ f ∈ cyclicDomModeSet ρ n, ∃ h : ℕ → ℝ,
      Memℓp h 1 ∧
      Filter.liminf (fun t : ℕ ↦ ((|h t| / ρ ^ t : ℝ) : EReal)) Filter.atTop = 0 ∧
      g = f + h}

theorem cyclicDomPoleSetVerbatim_def (ρ : ℝ) (n : ℕ) :
    cyclicDomPoleSetVerbatim ρ n =
      {g | g ∈ extPosFiniteRankSet ∧
        ∃ f ∈ cyclicDomModeSet ρ n, ∃ h : ℕ → ℝ,
          Memℓp h 1 ∧
          Filter.liminf (fun t : ℕ ↦ ((|h t| / ρ ^ t : ℝ) : EReal)) Filter.atTop = 0 ∧
          g = f + h} := by rfl

@[simp]
lemma mem_cyclicDomPoleSetVerbatim_iff {ρ : ℝ} {n : ℕ} {g : ℕ → ℝ} :
    g ∈ cyclicDomPoleSetVerbatim ρ n ↔
      g ∈ extPosFiniteRankSet ∧
        ∃ f ∈ cyclicDomModeSet ρ n, ∃ h : ℕ → ℝ,
          Memℓp h 1 ∧
          Filter.liminf (fun t : ℕ ↦ ((|h t| / ρ ^ t : ℝ) : EReal)) Filter.atTop = 0 ∧
          g = f + h := by rfl

/-- Repaired dominant-pole set $\mathscr{P}_\rho^{(n)}$ requiring $\lim_{t \to \infty}
\rho^{-t} h_t = 0$. -/
def cyclicDomPoleSet (ρ : ℝ) (n : ℕ) : Set (ℕ → ℝ) :=
  {g | g ∈ extPosFiniteRankSet ∧
    ∃ f ∈ cyclicDomModeSet ρ n, ∃ h : ℕ → ℝ,
      Memℓp h 1 ∧
      Filter.Tendsto (fun t : ℕ ↦ h t / ρ ^ t) Filter.atTop (nhds 0) ∧
      g = f + h}

theorem cyclicDomPoleSet_def (ρ : ℝ) (n : ℕ) :
    cyclicDomPoleSet ρ n =
      {g | g ∈ extPosFiniteRankSet ∧
        ∃ f ∈ cyclicDomModeSet ρ n, ∃ h : ℕ → ℝ,
          Memℓp h 1 ∧
          Filter.Tendsto (fun t : ℕ ↦ h t / ρ ^ t) Filter.atTop (nhds 0) ∧
          g = f + h} := by rfl

@[simp]
lemma mem_cyclicDomPoleSet_iff {ρ : ℝ} {n : ℕ} {g : ℕ → ℝ} :
    g ∈ cyclicDomPoleSet ρ n ↔
      g ∈ extPosFiniteRankSet ∧
        ∃ f ∈ cyclicDomModeSet ρ n, ∃ h : ℕ → ℝ,
          Memℓp h 1 ∧
          Filter.Tendsto (fun t : ℕ ↦ h t / ρ ^ t) Filter.atTop (nhds 0) ∧
          g = f + h := by rfl

/-- Union $\mathscr{P}_{(0,1)}^{(n)} = \bigcup_{\rho \in (0, 1)} \mathscr{P}_\rho^{(n)}$. -/
def unionCyclicDomPoleSet (n : ℕ) : Set (ℕ → ℝ) :=
  ⋃ ρ ∈ Set.Ioo (0 : ℝ) 1, cyclicDomPoleSet ρ n

theorem unionCyclicDomPoleSet_def (n : ℕ) :
    unionCyclicDomPoleSet n = ⋃ ρ ∈ Set.Ioo (0 : ℝ) 1, cyclicDomPoleSet ρ n := by rfl

@[simp]
lemma mem_unionCyclicDomPoleSet_iff {n : ℕ} {g : ℕ → ℝ} :
    g ∈ unionCyclicDomPoleSet n ↔ ∃ ρ : ℝ, (0 < ρ ∧ ρ < 1) ∧ g ∈ cyclicDomPoleSet ρ n := by
  rw [unionCyclicDomPoleSet_def, Set.mem_iUnion₂]
  simp only [Set.mem_Ioo, exists_prop]

/-- Every impulse response in the repaired set $\mathscr{P}_\rho^{(n)}$ belongs to the verbatim
$\liminf$ set for $\rho > 0$. -/
theorem cyclicDomPoleSet_subset_verbatim {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) :
    cyclicDomPoleSet ρ n ⊆ cyclicDomPoleSetVerbatim ρ n := by
  intro g hg
  obtain ⟨hg_ext, f, hf_mem, h, hh_l1, hh_lim, rfl⟩ := mem_cyclicDomPoleSet_iff.mp hg
  refine mem_cyclicDomPoleSetVerbatim_iff.mpr ⟨hg_ext, f, hf_mem, h, hh_l1, ?_, rfl⟩
  have habs : Filter.Tendsto (fun t : ℕ ↦ (|h t| / ρ ^ t : ℝ)) Filter.atTop (nhds 0) := by
    have h1 := hh_lim.abs; rw [abs_zero] at h1
    exact h1.congr fun t ↦ by rw [abs_div, abs_of_pos (pow_pos hρ t)]
  have hereal : Filter.Tendsto (fun t : ℕ ↦ ((|h t| / ρ ^ t : ℝ) : EReal))
      Filter.atTop (nhds (0 : EReal)) := by
    simpa only [EReal.coe_zero] using EReal.tendsto_coe.mpr habs
  exact hereal.liminf_eq

/-! ### 2. Periodic Characterization and $n = 1$ / Internal-Positivity Properties -/

private lemma coeff_one_sub_C_mul_X_pow_mul (ρ : ℝ) (n : ℕ) (f : ℕ → ℝ) (t : ℕ) :
    PowerSeries.coeff (t + n)
      (((1 - Polynomial.C (ρ ^ n) * Polynomial.X ^ n : Polynomial ℝ) : PowerSeries ℝ) *
        PositiveSystem.generatingSeries f) = f (t + n) - ρ ^ n * f t := by
  rw [Polynomial.coe_sub, Polynomial.coe_one, sub_mul, one_mul, map_sub,
    PositiveSystem.coeff_generatingSeries, Polynomial.coe_mul, Polynomial.coe_C,
    Polynomial.coe_pow, Polynomial.coe_X, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul']
  simp [Nat.le_add_left n t, PositiveSystem.coeff_generatingSeries]

private lemma cyclic_recurrence_coeff_eq_zero {ρ : ℝ} {n : ℕ} (f : ℕ → ℝ)
    (P : Polynomial ℝ) (hP : ∀ k ≥ n, P.coeff k = 0)
    (hgen : ((1 - Polynomial.C (ρ ^ n) * Polynomial.X ^ n : Polynomial ℝ) : PowerSeries ℝ) *
      PositiveSystem.generatingSeries f = (P : PowerSeries ℝ)) :
    ∀ t : ℕ, f (t + n) = ρ ^ n * f t := fun t ↦ by
  have hcoef := congrArg (PowerSeries.coeff (t + n)) hgen
  rw [coeff_one_sub_C_mul_X_pow_mul ρ n f t, Polynomial.coeff_coe,
    hP (t + n) (Nat.le_add_left n t), sub_eq_zero] at hcoef
  exact hcoef

private lemma div_eq_mod_of_cyclic {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ} (f : ℕ → ℝ)
    (hf_per : ∀ t : ℕ, f (t + n) = ρ ^ n * f t) (t : ℕ) :
    f t / ρ ^ t = f (t % n) / ρ ^ (t % n) := by
  have hstep : ∀ u : ℕ, f (u + n) / ρ ^ (u + n) = f u / ρ ^ u := fun u ↦ by
    rw [hf_per, pow_add, mul_comm (ρ ^ u) (ρ ^ n), mul_div_mul_left _ _ (pow_ne_zero n hρ.ne')]
  have hiter : ∀ q r : ℕ, f (r + n * q) / ρ ^ (r + n * q) = f r / ρ ^ r := fun q r ↦ by
    induction q with
    | zero => simp
    | succ q ih => rw [show r + n * (q + 1) = (r + n * q) + n by ring, hstep, ih]
  conv_lhs => rw [← Nat.mod_add_div t n]
  exact hiter (t / n) (t % n)

private lemma cyclic_gen_series_of_periodic {ρ : ℝ} {n : ℕ} (f : ℕ → ℝ)
    (hf_per : ∀ t : ℕ, f (t + n) = ρ ^ n * f t) :
    ∃ P : Polynomial ℝ, (∀ k ≥ n, P.coeff k = 0) ∧
      ((1 - Polynomial.C (ρ ^ n) * Polynomial.X ^ n : Polynomial ℝ) : PowerSeries ℝ) *
        PositiveSystem.generatingSeries f = (P : PowerSeries ℝ) := by
  let P : Polynomial ℝ := ∑ k ∈ Finset.range n, Polynomial.C (f k) * Polynomial.X ^ k
  refine ⟨P, fun k hk ↦ ?_, ?_⟩
  · dsimp only [P]; rw [← Polynomial.lcoeff_apply, map_sum]; simp only [Polynomial.lcoeff_apply]
    exact Finset.sum_eq_zero fun m hm ↦ by
      have hm_lt := Finset.mem_range.mp hm
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ite_eq_right_iff.mpr (fun hkm ↦ absurd hkm (by omega)), mul_zero]
  · ext t; rw [Polynomial.coeff_coe]; dsimp only [P]
    rw [← Polynomial.lcoeff_apply, map_sum]; simp only [Polynomial.lcoeff_apply]
    rcases lt_or_ge t n with htn | hnt
    · rw [Polynomial.coe_sub, Polynomial.coe_one, sub_mul, one_mul, map_sub,
        PositiveSystem.coeff_generatingSeries, Polynomial.coe_mul, Polynomial.coe_C,
        Polynomial.coe_pow, Polynomial.coe_X, mul_assoc, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X_pow_mul']
      simp only [not_le.mpr htn, ↓reduceIte, mul_zero, sub_zero]; symm
      rw [Finset.sum_eq_single t]
      · simp
      · intro m _ hmt; rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hmt.symm), mul_zero]
      · exact fun hmem ↦ absurd (Finset.mem_range.mpr htn) hmem
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hnt
      rw [coeff_one_sub_C_mul_X_pow_mul ρ n f s, hf_per s, sub_self]; symm
      exact Finset.sum_eq_zero fun m hm ↦ by
        have hm_lt := Finset.mem_range.mp hm
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), mul_zero]

/-- **Periodic Equivalence for $\mathscr{F}_\rho^{(n)}$**: for $0 < n$ and $0 < \rho < 1$,
$f \in \mathscr{F}_\rho^{(n)}$ if and only if there exists a strictly positive $n$-tuple
$c : \mathrm{Fin}\;n \to (0, \infty)$ such that $f_t = c_{t \bmod n} \rho^t$ for all
$t \in \mathbb{N}$ (equivalently $f_{t+n} = \rho^n f_t$ and $0 < f_r$ for all $r < n$). -/
theorem mem_cyclicDomModeSet_iff_periodic {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {n : ℕ}
    (hn : 0 < n) {f : ℕ → ℝ} :
    f ∈ cyclicDomModeSet ρ n ↔
      ∃ c : Fin n → ℝ, (∀ r : Fin n, 0 < c r) ∧
        ∀ t : ℕ, f t = c ⟨t % n, Nat.mod_lt t hn⟩ * ρ ^ t := by
  rw [mem_cyclicDomModeSet_iff]
  have _hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  constructor
  · rintro ⟨_, ⟨c₀, hc₀, hev⟩, P, hP_deg, hP_eq⟩
    have hf_per := cyclic_recurrence_coeff_eq_zero f P hP_deg hP_eq
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp hev
    let c : Fin n → ℝ := fun r ↦ f r.1 / ρ ^ r.1
    have hc_pos : ∀ r : Fin n, 0 < c r := fun r ↦ by
      let t := T * n + r.1
      have ht_ge : T ≤ t :=
        le_trans (by simpa using Nat.mul_le_mul_left T hn) (Nat.le_add_right _ _)
      have hdiv := div_eq_mod_of_cyclic hρ0 f hf_per t
      rw [Nat.mul_add_mod_of_lt r.2] at hdiv
      exact hc₀.trans_le ((hT t ht_ge).trans_eq hdiv)
    refine ⟨c, hc_pos, fun t ↦ ?_⟩
    have hdiv := div_eq_mod_of_cyclic hρ0 f hf_per t
    have hmul : (f t / ρ ^ t) * ρ ^ t = (f (t % n) / ρ ^ (t % n)) * ρ ^ t :=
      congrArg (· * ρ ^ t) hdiv
    rwa [div_mul_cancel₀ _ (pow_ne_zero t hρ0.ne')] at hmul
  · rintro ⟨c, hc_pos, hf_eq⟩
    have hf_per : ∀ t : ℕ, f (t + n) = ρ ^ n * f t := fun t ↦ by
      rw [hf_eq (t + n), hf_eq t]
      have hmod : (⟨(t + n) % n, Nat.mod_lt (t + n) hn⟩ : Fin n) =
          ⟨t % n, Nat.mod_lt t hn⟩ := Fin.ext (Nat.add_mod_right t n)
      rw [hmod, pow_add]; ring
    let c_max : ℝ := ∑ r : Fin n, c r
    have hf_l1 : Memℓp f 1 := by
      have hρ_abs : |ρ| < 1 := by rwa [abs_of_pos hρ0]
      refine ((memℓp_geomMode hρ_abs).const_smul c_max).mono fun t ↦ ?_
      have hft_nn : 0 ≤ f t := by rw [hf_eq t]; exact mul_nonneg (hc_pos _).le (pow_nonneg hρ0.le t)
      rw [Real.norm_eq_abs, abs_of_nonneg hft_nn, Pi.smul_apply, geomMode_apply, smul_eq_mul,
        hf_eq t]
      exact mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun s _ ↦ (hc_pos s).le) (Finset.mem_univ _)) (pow_nonneg hρ0.le t)
    have hf_nonneg : ∀ t : ℕ, 0 ≤ f t := fun t ↦ by
      rw [hf_eq t]; exact mul_nonneg (hc_pos _).le (pow_nonneg hρ0.le t)
    obtain ⟨P, hP_deg, hP_eq⟩ := cyclic_gen_series_of_periodic f hf_per
    have hf_fhr : PositiveSystem.HasFiniteHankelRank f := by
      rw [PositiveSystem.hasFiniteHankelRank_iff_isRationalGeneratingSeries,
        PositiveSystem.isRationalGeneratingSeries_iff]
      refine ⟨P, 1 - Polynomial.C (ρ ^ n) * Polynomial.X ^ n, ?_, hP_eq⟩
      rw [Polynomial.coeff_sub, AddMonoidAlgebra.coeff_one_zero, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ absurd h hn.ne), mul_zero, sub_zero]
    let c_min : ℝ := Finset.univ.inf' Finset.univ_nonempty c
    have hev : ∀ᶠ t in Filter.atTop, c_min ≤ f t / ρ ^ t := Filter.Eventually.of_forall fun t ↦ by
      rw [hf_eq t, mul_div_cancel_right₀ _ (pow_ne_zero t hρ0.ne')]
      exact Finset.inf'_le c (Finset.mem_univ _)
    exact ⟨mem_extPosFiniteRankSet_iff.mpr
      ⟨mem_extPosSet_iff_nonneg.mpr ⟨hf_l1, hf_nonneg⟩, hf_fhr⟩,
      ⟨c_min, (Finset.lt_inf'_iff _).mpr fun r _ ↦ hc_pos r, hev⟩, P, hP_deg, hP_eq⟩

/-- For $n = 1$ and $0 < \rho < 1$, `cyclicDomPoleSet ρ 1` coincides with `simpleDomPoleSet ρ`. -/
theorem cyclicDomPoleSet_one_eq_simpleDomPoleSet {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    cyclicDomPoleSet ρ 1 = simpleDomPoleSet ρ := by
  ext g; rw [mem_cyclicDomPoleSet_iff, mem_simpleDomPoleSet_iff]; constructor
  · rintro ⟨hg_ext_fhr, f, hf_mem, h, _, hh_lim, rfl⟩
    obtain ⟨hg_ext, hg_fhr⟩ := mem_extPosFiniteRankSet_iff.mp hg_ext_fhr
    obtain ⟨hg_l1, hg_nn⟩ := mem_extPosSet_iff_nonneg.mp hg_ext
    obtain ⟨c, hc_pos, hf_eq⟩ := (mem_cyclicDomModeSet_iff_periodic hρ0 hρ1 zero_lt_one).mp hf_mem
    have hlim : Filter.Tendsto (fun t : ℕ ↦ (f + h) t / ρ ^ t) Filter.atTop (nhds (c 0)) := by
      have hadd := (tendsto_const_nhds (x := c 0)).add hh_lim
      rw [add_zero] at hadd
      refine hadd.congr fun t ↦ ?_
      rw [Pi.add_apply, hf_eq t]
      have hidx : (⟨t % 1, Nat.mod_lt t zero_lt_one⟩ : Fin 1) = 0 := Fin.ext (Nat.mod_one t)
      have hpow_ne : ρ ^ t ≠ 0 := pow_ne_zero t hρ0.ne'
      rw [hidx]; field_simp
    exact ⟨hg_l1, hg_nn, hg_fhr, c 0, hc_pos 0, hlim⟩
  · rintro ⟨hg_l1, hg_nn, hg_fhr, a, ha, hg_lim⟩
    let f : ℕ → ℝ := fun t ↦ a * ρ ^ t
    let h : ℕ → ℝ := g - f
    have hf_mem : f ∈ cyclicDomModeSet ρ 1 :=
      (mem_cyclicDomModeSet_iff_periodic hρ0 hρ1 zero_lt_one).mpr
        ⟨fun _ ↦ a, fun _ ↦ ha, fun t ↦ rfl⟩
    have hf_l1 : Memℓp f 1 :=
      (mem_extPosSet_iff_nonneg.mp (mem_extPosFiniteRankSet_iff.mp
        (mem_cyclicDomModeSet_iff.mp hf_mem).1).1).1
    have hh_lim : Filter.Tendsto (fun t : ℕ ↦ h t / ρ ^ t) Filter.atTop (nhds 0) := by
      have hsub := hg_lim.sub (tendsto_const_nhds (x := a))
      rw [sub_self] at hsub
      exact hsub.congr fun t ↦ by
        dsimp [h, f]; have hpow_ne : ρ ^ t ≠ 0 := pow_ne_zero t hρ0.ne'; field_simp
    exact ⟨mem_extPosFiniteRankSet_iff.mpr ⟨mem_extPosSet_iff_nonneg.mpr ⟨hg_l1, hg_nn⟩, hg_fhr⟩,
      f, hf_mem, h, hg_l1.sub hf_l1, hh_lim, by ext t; simp [h]⟩

/-- Every impulse response in $\mathscr{P}_\rho^{(n)}$ ($n \ge 1$, $\rho \in (0, 1)$) is internally
positive ($\mathscr{P}_\rho^{(n)} \subseteq \mathscr{P}$). -/
theorem cyclicDomPoleSet_subset_intPosSet {n : ℕ} (hn : 0 < n) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) : cyclicDomPoleSet ρ n ⊆ intPosSet := by
  intro g hg
  obtain ⟨hg_ext_fhr, f, hf_mem, h, _, hh_lim, rfl⟩ := mem_cyclicDomPoleSet_iff.mp hg
  obtain ⟨hg_ext, hg_fhr⟩ := mem_extPosFiniteRankSet_iff.mp hg_ext_fhr
  have hgnonneg : ∀ t : ℕ, 0 ≤ (f + h) t := (mem_extPosSet_iff_nonneg.mp hg_ext).2
  have hf_fhr : PositiveSystem.HasFiniteHankelRank f :=
    (mem_extPosFiniteRankSet_iff.mp (mem_cyclicDomModeSet_iff.mp hf_mem).1).2
  have hh_fhr : PositiveSystem.HasFiniteHankelRank h := by
    rw [show h = (f + h) - f by ext t; simp]; exact hg_fhr.sub hf_fhr
  obtain ⟨c, hc_pos, hf_eq⟩ := (mem_cyclicDomModeSet_iff_periodic hρ0 hρ1 hn).mp hf_mem
  have hf_per : ∀ t : ℕ, f (t + n) = ρ ^ n * f t := fun t ↦ by
    rw [hf_eq (t + n), hf_eq t]
    have hmod : (⟨(t + n) % n, Nat.mod_lt (t + n) hn⟩ : Fin n) =
        ⟨t % n, Nat.mod_lt t hn⟩ := Fin.ext (Nat.add_mod_right t n)
    rw [hmod, pow_add]; ring
  have hf_pos : ∀ r : Fin n, 0 < f r.1 := fun r ↦ by
    rw [hf_eq r.1]
    have hmod : (⟨r.1 % n, Nat.mod_lt r.1 hn⟩ : Fin n) = r := Fin.ext (Nat.mod_eq_of_lt r.2)
    rw [hmod]; exact mul_pos (hc_pos r) (pow_pos hρ0 r.1)
  obtain ⟨m, B, b, cvec, hB, hh_succ⟩ := exists_scaled_decay_realization hh_fhr hρ0 hh_lim
  rw [mem_intPosSet_iff]
  exact PositiveSystem.isInternallyPositive_of_cyclicDominantPole hn hρ0 hρ1 f hf_per hf_pos
    B b cvec hB hgnonneg fun t ↦ by rw [Pi.add_apply, hh_succ t]

/-- Every impulse response in $\mathscr{P}_{(0,1)}^{(n)}$ ($n \ge 1$) is internally positive. -/
theorem unionCyclicDomPoleSet_subset_intPosSet {n : ℕ} (hn : 0 < n) :
    unionCyclicDomPoleSet n ⊆ intPosSet := by
  intro g hg
  obtain ⟨ρ, ⟨hρ0, hρ1⟩, hgρ⟩ := mem_unionCyclicDomPoleSet_iff.mp hg
  exact cyclicDomPoleSet_subset_intPosSet hn hρ0 hρ1 hgρ

end Papers.arxiv_2111_00407
