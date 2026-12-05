module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. G. Amosov, A. S. Mokeev, A. N. Pechen,
   "Non-commutative graphs based on finite-infinite system couplings: quantum error correction
   for a qubit coupled to a coherent field", arXiv:2104.11937 (v1),
   https://arxiv.org/abs/2104.11937, DOI: https://doi.org/10.1103/PhysRevA.103.042407. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11937.JaynesCummings

/-!
# Error-Correcting Subspace Dimension Analysis and Errata

Formalization of Section 6 (L344–378) of Amosov, Mokeev, and Pechen (`arXiv:2104.11937v1`) under
standard Lean axioms: coding thresholds, coupling-rate reformulation of the minimal-threshold
inequality (`mindim`), resonant step thresholds (`2(2 + √3)`), rotating wave approximation (RWA)
regime, non-symmetry in `(γ_f, γ_s)`, Haroche cavity-QED parameters (`mindim1`), arbitrarily large
coding-subspace dimension, and statement errata with sharp repairs for the dimension count of `ℋ₃`,
the `|1, -⟩` expression, non-resonant `γ_s`-monotonicity, resonant extremality, and the numerical
plot endpoint discrepancy.
-/

public section
noncomputable section

namespace Papers.arxiv_2104_11937

open Complex Submodule
open scoped InnerProduct

/-! ### Coding thresholds and coupling-rate inequality -/

/-- Repaired coding threshold `max 2 M₀` ensuring `dim ℋ₃(K₀) ≥ 2` for `K₀ ≥ max 2 M₀`. -/
def repairedCodingThreshold (ωf ωs κ : ℝ) : ℕ := max 2 (jcMinThreshold ωf ωs κ)

/-- Coding threshold `K₀^* = max 3 M₀` stated in the source paper. -/
def paperCodingThreshold (ωf ωs κ : ℝ) : ℕ := max 3 (jcMinThreshold ωf ωs κ)

/-- Field coupling rate `γ_f = κ / ω_f`. -/
def couplingRateF (ωf κ : ℝ) : ℝ := κ / ωf

/-- Qubit-system coupling rate `γ_s = κ / ω_s`. -/
def couplingRateS (ωs κ : ℝ) : ℝ := κ / ωs

/-- Coupling-rate inequality governing the minimal threshold `M₀` for a positive integer `m`. -/
def mindimIneq (γf γs : ℝ) (m : ℕ) : Prop :=
  Real.sqrt ((γf⁻¹ - γs⁻¹) ^ 2 + m + 1) + Real.sqrt ((γf⁻¹ - γs⁻¹) ^ 2 + m) > γf / 2

theorem repairedCodingThreshold_def (ωf ωs κ : ℝ) :
    repairedCodingThreshold ωf ωs κ = max 2 (jcMinThreshold ωf ωs κ) := by rfl

theorem paperCodingThreshold_def (ωf ωs κ : ℝ) :
    paperCodingThreshold ωf ωs κ = max 3 (jcMinThreshold ωf ωs κ) := by rfl

theorem couplingRateF_def (ωf κ : ℝ) : couplingRateF ωf κ = κ / ωf := by rfl

theorem couplingRateS_def (ωs κ : ℝ) : couplingRateS ωs κ = κ / ωs := by rfl

theorem mindimIneq_def (γf γs : ℝ) (m : ℕ) :
    mindimIneq γf γs m =
      (Real.sqrt ((γf⁻¹ - γs⁻¹) ^ 2 + m + 1) + Real.sqrt ((γf⁻¹ - γs⁻¹) ^ 2 + m) > γf / 2) := by
  rfl

/-- Lower bound `2 ≤ repairedCodingThreshold ωf ωs κ`. -/
theorem two_le_repairedCodingThreshold (ωf ωs κ : ℝ) :
    2 ≤ repairedCodingThreshold ωf ωs κ := by
  rw [repairedCodingThreshold_def]; exact le_max_left _ _

/-- Lower bound `jcMinThreshold ωf ωs κ ≤ repairedCodingThreshold ωf ωs κ`. -/
theorem jcMinThreshold_le_repairedCodingThreshold (ωf ωs κ : ℝ) :
    jcMinThreshold ωf ωs κ ≤ repairedCodingThreshold ωf ωs κ := by
  rw [repairedCodingThreshold_def]; exact le_max_right _ _

/-- Lower bound `3 ≤ paperCodingThreshold ωf ωs κ`. -/
theorem three_le_paperCodingThreshold (ωf ωs κ : ℝ) :
    3 ≤ paperCodingThreshold ωf ωs κ := by
  rw [paperCodingThreshold_def]; exact le_max_left _ _

/-- Lower bound `jcMinThreshold ωf ωs κ ≤ paperCodingThreshold ωf ωs κ`. -/
theorem jcMinThreshold_le_paperCodingThreshold (ωf ωs κ : ℝ) :
    jcMinThreshold ωf ωs κ ≤ paperCodingThreshold ωf ωs κ := by
  rw [paperCodingThreshold_def]; exact le_max_right _ _

/-- Comparison `repairedCodingThreshold ≤ paperCodingThreshold`. -/
theorem repairedCodingThreshold_le_paperCodingThreshold (ωf ωs κ : ℝ) :
    repairedCodingThreshold ωf ωs κ ≤ paperCodingThreshold ωf ωs κ := by
  rw [repairedCodingThreshold_def, paperCodingThreshold_def]
  exact max_le_max_right _ (by decide)

/-- Every `K₀ ≥ repairedCodingThreshold ωf ωs κ` yields a coding subspace of dimension `≥ 2`. -/
theorem two_le_finrank_jcSubspace3_of_repairedCodingThreshold_le (ωf ωs κ : ℝ) {K₀ : ℕ}
    (hK₀ : repairedCodingThreshold ωf ωs κ ≤ K₀) :
    2 ≤ Module.finrank ℂ (jcSubspace3 ωf ωs κ K₀) := by
  have h2 : 2 ≤ K₀ := (two_le_repairedCodingThreshold ωf ωs κ).trans hK₀
  rw [finrank_jcSubspace3 ωf ωs κ (by omega)]
  exact h2

/-- Monotonicity of `mindimIneq` in the natural-number argument `m`. -/
theorem mindimIneq_mono_nat {γf γs : ℝ} {m n : ℕ} (hmn : m ≤ n) (hm : mindimIneq γf γs m) :
    mindimIneq γf γs n := by
  rw [mindimIneq_def] at hm ⊢
  have hmn' : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
  have hle : Real.sqrt ((γf⁻¹ - γs⁻¹) ^ 2 + m + 1) + Real.sqrt ((γf⁻¹ - γs⁻¹) ^ 2 + m) ≤
      Real.sqrt ((γf⁻¹ - γs⁻¹) ^ 2 + n + 1) + Real.sqrt ((γf⁻¹ - γs⁻¹) ^ 2 + n) := by
    gcongr
  exact lt_of_lt_of_le hm hle

private lemma sqrt_detuning_factor {ωf ωs κ : ℝ} (hκ : 0 < κ) (c : ℝ) :
    Real.sqrt (jcDetuning ωf ωs ^ 2 + κ ^ 2 * c) =
      κ * Real.sqrt (((couplingRateF ωf κ)⁻¹ - (couplingRateS ωs κ)⁻¹) ^ 2 + c) := by
  have hrad : jcDetuning ωf ωs ^ 2 + κ ^ 2 * c =
      κ ^ 2 * (((couplingRateF ωf κ)⁻¹ - (couplingRateS ωs κ)⁻¹) ^ 2 + c) := by
    rw [jcDetuning_def, couplingRateF_def, couplingRateS_def, inv_div, inv_div]
    field_simp [hκ.ne']
  rw [hrad, Real.sqrt_mul (sq_nonneg κ), Real.sqrt_sq hκ.le]

/-- Equivalence between `jcMinThreshold ωf ωs κ ≤ m` and `mindimIneq` in coupling rates
`(γ_f, γ_s)` for positive field frequency, positive coupling, and `m ≥ 1`. -/
theorem jcMinThreshold_le_iff_mindimIneq {ωf κ : ℝ} (hωf : 0 < ωf) (hκ : 0 < κ) (ωs : ℝ)
    {m : ℕ} (hm : 1 ≤ m) :
    jcMinThreshold ωf ωs κ ≤ m ↔
      mindimIneq (couplingRateF ωf κ) (couplingRateS ωs κ) m := by
  rw [jcMinThreshold_le_iff_of_pos hωf hκ ωs hm, mindimIneq_def, couplingRateF_def]
  set S := Real.sqrt (((κ / ωf)⁻¹ - (couplingRateS ωs κ)⁻¹) ^ 2 + m + 1) +
    Real.sqrt (((κ / ωf)⁻¹ - (couplingRateS ωs κ)⁻¹) ^ 2 + m)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hS_pos : 0 < S := by positivity
  have hsum : Real.sqrt (jcDetuning ωf ωs ^ 2 + κ ^ 2 * (m + 1)) +
      Real.sqrt (jcDetuning ωf ωs ^ 2 + κ ^ 2 * m) = κ * S := by
    rw [sqrt_detuning_factor hκ ((m : ℝ) + 1), sqrt_detuning_factor hκ (m : ℝ), ← mul_add]
    simp only [S, couplingRateF_def, add_assoc]
  rw [hsum, show (2 * ωf / κ ^ 2 : ℝ) = (κ ^ 2 / (2 * ωf))⁻¹ by rw [inv_div],
    inv_lt_inv₀ (mul_pos hκ hS_pos) (by positivity)]
  constructor
  · intro h
    have hmul : κ * (κ / ωf / 2) < κ * S := by
      have heq : κ * (κ / ωf / 2) = κ ^ 2 / (2 * ωf) := by field_simp [hωf.ne']
      linarith
    exact lt_of_mul_lt_mul_left hmul hκ.le
  · intro h
    have heq : κ ^ 2 / (2 * ωf) = κ * (κ / ωf / 2) := by field_simp [hωf.ne']
    rw [heq]
    exact mul_lt_mul_of_pos_left h hκ

/-! ### Resonant case, RWA regime, and non-symmetry -/

/-- At resonance (`γ_f = γ_s`), `mindimIneq γ_f γ_f m` reduces to
`γ_f < 2 (√(m + 1) + √m)`. -/
theorem resonant_mindimIneq_iff (γf : ℝ) (m : ℕ) :
    mindimIneq γf γf m ↔ γf < 2 * (Real.sqrt (m + 1) + Real.sqrt m) := by
  rw [mindimIneq_def]
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  constructor <;> intro h <;> linarith

/-- Resonant step characterization: `k + 1 ≤ jcMinThreshold ωf ωf κ` if and only if
`2 (√(k + 1) + √k) ≤ γ_f`, for `1 ≤ k`, `0 < ωf`, and `0 < κ`. -/
theorem resonant_threshold_le_jcMinThreshold {ωf κ : ℝ} (hωf : 0 < ωf) (hκ : 0 < κ)
    {k : ℕ} (hk : 1 ≤ k) :
    k + 1 ≤ jcMinThreshold ωf ωf κ ↔
      2 * (Real.sqrt (k + 1) + Real.sqrt k) ≤ couplingRateF ωf κ := by
  have hnot : k + 1 ≤ jcMinThreshold ωf ωf κ ↔ ¬ jcMinThreshold ωf ωf κ ≤ k := by omega
  rw [hnot, jcMinThreshold_le_iff_mindimIneq hωf hκ ωf hk]
  have hcs : couplingRateS ωf κ = couplingRateF ωf κ := by
    rw [couplingRateS_def, couplingRateF_def]
  rw [hcs, resonant_mindimIneq_iff, not_lt]

/-- At resonance, `4 ≤ jcMinThreshold ωf ωf κ` if and only if `2 (2 + √3) ≤ γ_f`. -/
theorem resonant_four_le_jcMinThreshold_iff {ωf κ : ℝ} (hωf : 0 < ωf) (hκ : 0 < κ) :
    4 ≤ jcMinThreshold ωf ωf κ ↔ 2 * (2 + Real.sqrt 3) ≤ couplingRateF ωf κ := by
  have h := resonant_threshold_le_jcMinThreshold hωf hκ (k := 3) (by decide)
  have h4 : Real.sqrt ((3 : ℝ) + 1) = 2 := by
    rw [show (3 : ℝ) + 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [Nat.cast_ofNat, h4] at h
  exact h

/-- Numerical enclosure `7.46 < 2 (2 + √3) < 7.5` for the resonant threshold at `M₀ ≥ 4`. -/
theorem resonant_four_threshold_bounds :
    (7.46 : ℝ) < 2 * (2 + Real.sqrt 3) ∧ 2 * (2 + Real.sqrt 3) < 7.5 := by
  have hlo : (1.73 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.73)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hhi : Real.sqrt 3 < 1.75 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.75)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  constructor <;> linarith

/-- Whenever `γ_f < 2`, the minimal threshold collapses to `jcMinThreshold ωf ωs κ = 1` for every
qubit frequency `ω_s`. -/
theorem jcMinThreshold_eq_one_of_couplingRateF_lt_two {ωf κ : ℝ} (hωf : 0 < ωf) (hκ : 0 ≤ κ)
    (ωs : ℝ) (hγf : couplingRateF ωf κ < 2) :
    jcMinThreshold ωf ωs κ = 1 := by
  by_cases hκ0 : κ = 0
  · subst hκ0; exact jcMinThreshold_eq_one_of_kappa_eq_zero hωf ωs
  have hκpos : 0 < κ := lt_of_le_of_ne hκ (Ne.symm hκ0)
  refine le_antisymm ?_ (one_le_jcMinThreshold ωf ωs κ)
  rw [jcMinThreshold_le_iff_mindimIneq hωf hκpos ωs le_rfl, mindimIneq_def, Nat.cast_one]
  set d := (couplingRateF ωf κ)⁻¹ - (couplingRateS ωs κ)⁻¹
  have h1 : (1 : ℝ) ≤ Real.sqrt (d ^ 2 + 1) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (d ^ 2 + 1) := Real.sqrt_le_sqrt (by linarith [sq_nonneg d])
  have h2 : (0 : ℝ) ≤ Real.sqrt (d ^ 2 + 1 + 1) := Real.sqrt_nonneg _
  linarith

/-- In the rotating wave approximation regime (`γ_f < 0.1`), `M₀ = 1`, the repaired coding
threshold is `2`, and the paper coding threshold is `3`. -/
theorem rwa_thresholds_eq {ωf κ : ℝ} (hωf : 0 < ωf) (hκ : 0 ≤ κ) (ωs : ℝ)
    (hγf : couplingRateF ωf κ < 1 / 10) :
    jcMinThreshold ωf ωs κ = 1 ∧
      repairedCodingThreshold ωf ωs κ = 2 ∧
      paperCodingThreshold ωf ωs κ = 3 := by
  have hm : jcMinThreshold ωf ωs κ = 1 :=
    jcMinThreshold_eq_one_of_couplingRateF_lt_two hωf hκ ωs (by linarith)
  refine ⟨hm, ?_, ?_⟩
  · rw [repairedCodingThreshold_def, hm]; decide
  · rw [paperCodingThreshold_def, hm]; decide

/-- `mindimIneq` is not symmetric under swapping `(γ_f, γ_s)`: at `(1, 10)` and `m = 1` it holds,
whereas at `(10, 1)` and `m = 1` it fails. -/
theorem mindimIneq_nonsymmetric :
    mindimIneq 1 10 1 ∧ ¬ mindimIneq 10 1 1 := by
  constructor
  · rw [mindimIneq_def]
    have h1 : (1 : ℝ) ≤ Real.sqrt (((1 : ℝ)⁻¹ - (10 : ℝ)⁻¹) ^ 2 + (1 : ℕ)) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    have h2 : (0 : ℝ) ≤ Real.sqrt (((1 : ℝ)⁻¹ - (10 : ℝ)⁻¹) ^ 2 + (1 : ℕ) + 1) :=
      Real.sqrt_nonneg _
    linarith
  · rw [mindimIneq_def]
    have h1 : Real.sqrt (((10 : ℝ)⁻¹ - (1 : ℝ)⁻¹) ^ 2 + (1 : ℕ) + 1) < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h2 : Real.sqrt (((10 : ℝ)⁻¹ - (1 : ℝ)⁻¹) ^ 2 + (1 : ℕ)) < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith

/-- `jcMinThreshold` is not symmetric under swapping `(ω_f, ω_s)`: for `κ = 10`,
`jcMinThreshold 10 1 10 = 1` whereas `2 ≤ jcMinThreshold 1 10 10`. -/
theorem jcMinThreshold_nonsymmetric :
    jcMinThreshold 10 1 10 ≠ jcMinThreshold 1 10 10 := by
  have h1 : jcMinThreshold 10 1 10 = 1 :=
    jcMinThreshold_eq_one_of_couplingRateF_lt_two (by norm_num) (by norm_num) 1
      (by rw [couplingRateF_def]; norm_num)
  have h2 : ¬ jcMinThreshold 1 10 10 ≤ 1 := by
    rw [jcMinThreshold_le_iff_mindimIneq (by norm_num) (by norm_num) 10 le_rfl]
    have hf : couplingRateF 1 10 = 10 := by rw [couplingRateF_def]; norm_num
    have hs : couplingRateS 10 10 = 1 := by rw [couplingRateS_def]; norm_num
    rw [hf, hs]
    exact mindimIneq_nonsymmetric.2
  omega

/-! ### Haroche cavity-QED parameters and unbounded coding dimension -/

/-- Coupling constant `κ = 2π · 47 kHz` from the Haroche cavity-QED experiment. -/
def harocheKappa : ℝ := 2 * Real.pi * 47000

/-- Resonant cavity and atom frequency `ω_f = ω_s = 2π · 51.1 GHz` from the Haroche experiment. -/
def harocheOmega : ℝ := 2 * Real.pi * 51100000000

theorem harocheKappa_def : harocheKappa = 2 * Real.pi * 47000 := by rfl

theorem harocheOmega_def : harocheOmega = 2 * Real.pi * 51100000000 := by rfl

/-- Positivity of `harocheKappa`. -/
theorem harocheKappa_pos : 0 < harocheKappa := by
  rw [harocheKappa_def]; positivity

/-- Positivity of `harocheOmega`. -/
theorem harocheOmega_pos : 0 < harocheOmega := by
  rw [harocheOmega_def]; positivity

/-- Exact field coupling rate `γ_f = 47 / 51100000` for the Haroche parameters. -/
theorem haroche_couplingRateF_eq :
    couplingRateF harocheOmega harocheKappa = 47 / 51100000 := by
  rw [couplingRateF_def, harocheKappa_def, harocheOmega_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  norm_num

/-- Minimal threshold `M₀ = 1` for the Haroche cavity-QED parameters. -/
theorem haroche_jcMinThreshold_eq_one :
    jcMinThreshold harocheOmega harocheOmega harocheKappa = 1 :=
  jcMinThreshold_eq_one_of_couplingRateF_lt_two harocheOmega_pos harocheKappa_pos.le
    harocheOmega (by rw [haroche_couplingRateF_eq]; norm_num)

/-- Paper coding threshold `K₀^* = 3` for the Haroche parameters. -/
theorem haroche_paperCodingThreshold_eq_three :
    paperCodingThreshold harocheOmega harocheOmega harocheKappa = 3 := by
  rw [paperCodingThreshold_def, haroche_jcMinThreshold_eq_one]; decide

/-- Repaired coding threshold `max 2 M₀ = 2` for the Haroche parameters. -/
theorem haroche_repairedCodingThreshold_eq_two :
    repairedCodingThreshold harocheOmega harocheOmega harocheKappa = 2 := by
  rw [repairedCodingThreshold_def, haroche_jcMinThreshold_eq_one]; decide

/-- At `K₀ = 3` for the Haroche parameters, the coding subspace `ℋ₃(3)` has dimension `3`
(repaired from the paper's stated `2`). -/
theorem haroche_finrank_jcSubspace3 :
    Module.finrank ℂ (jcSubspace3 harocheOmega harocheOmega harocheKappa 3) = 3 :=
  finrank_jcSubspace3 harocheOmega harocheOmega harocheKappa (by decide)

/-- At the repaired threshold `K₀ = 2` for the Haroche parameters, `ℋ₃(2)` has minimal
non-trivial coding dimension `2`. -/
theorem haroche_repaired_finrank_eq_two :
    Module.finrank ℂ (jcSubspace3 harocheOmega harocheOmega harocheKappa 2) = 2 :=
  finrank_jcSubspace3 harocheOmega harocheOmega harocheKappa (by decide)

/-- Arbitrarily large coding-subspace dimension: for any `0 < ωf`, `0 ≤ κ`, `ωs`, and target
dimension `N`, there exists `K₀ ≥ paperCodingThreshold ωf ωs κ` with strictly increasing tail
eigenenergies and `N ≤ dim ℋ₃(K₀)`. -/
theorem exists_jcSubspace3_finrank_ge {ωf κ : ℝ} (hωf : 0 < ωf) (hκ : 0 ≤ κ) (ωs : ℝ)
    (N : ℕ) :
    ∃ K₀ : ℕ, paperCodingThreshold ωf ωs κ ≤ K₀ ∧
      StrictMono (fun k : ℕ ↦ jcSeqS ωf ωs κ (k + K₀)) ∧
      N ≤ Module.finrank ℂ (jcSubspace3 ωf ωs κ K₀) := by
  refine ⟨max N (paperCodingThreshold ωf ωs κ), le_max_right _ _, ?_, ?_⟩
  · exact jcSeqS_strictMono_ge hωf hκ ωs
      ((jcMinThreshold_le_paperCodingThreshold ωf ωs κ).trans (le_max_right _ _))
  · have h3 : 3 ≤ max N (paperCodingThreshold ωf ωs κ) :=
      (three_le_paperCodingThreshold ωf ωs κ).trans (le_max_right _ _)
    rw [finrank_jcSubspace3 ωf ωs κ (by omega)]
    exact le_max_left _ _

/-! ### Statement errata and sharp repairs -/

/-- Statement erratum witness (dimension miscount): for every `1 ≤ K₀`, the exact dimension of
`ℋ₃(K₀)` is `K₀` and never `K₀ - 1`. -/
theorem erratum_jcSubspace3_finrank_ne_pred (ωf ωs κ : ℝ) {K₀ : ℕ} (hK₀ : 1 ≤ K₀) :
    Module.finrank ℂ (jcSubspace3 ωf ωs κ K₀) ≠ K₀ - 1 := by
  rw [finrank_jcSubspace3 ωf ωs κ hK₀]
  omega

/-- Concrete witness at `K₀ = 1`: `ℋ₃(1)` has dimension `1` (not `0`) and is non-empty,
containing the unit ground vector `|0, g⟩`. -/
theorem erratum_jcSubspace3_one_nonempty (ωf ωs κ : ℝ) :
    Module.finrank ℂ (jcSubspace3 ωf ωs κ 1) = 1 ∧
      jcKetG 0 ∈ jcSubspace3 ωf ωs κ 1 ∧ jcKetG 0 ≠ 0 := by
  refine ⟨finrank_jcSubspace3 ωf ωs κ le_rfl, jcKetG_zero_mem_jcSubspace3 ωf ωs κ 1, ?_⟩
  intro h0
  have h1 : inner ℂ (jcKetG 0) (jcKetG 0) = (1 : ℂ) := by rw [inner_jcKetG_jcKetG]; simp
  rw [h0, inner_zero_left] at h1
  exact zero_ne_one h1

/-- Explicit spanning set of `ℋ₃(3)` as `{|0, g⟩, |1, -⟩, |2, -⟩}`. -/
theorem jcSubspace3_three_eq_span (ωf ωs κ : ℝ) :
    jcSubspace3 ωf ωs κ 3 =
      Submodule.span ℂ {jcKetG 0, jcDressedMinus ωf ωs κ 1, jcDressedMinus ωf ωs κ 2} := by
  rw [jcSubspace3_def]
  congr 1
  ext v
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.mem_insert_iff]
  constructor
  · rintro (rfl | ⟨n, hn1, hn2, rfl⟩)
    · exact Or.inl rfl
    · have : n = 1 ∨ n = 2 := by omega
      rcases this with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr ⟨1, by decide, by decide, rfl⟩
    · exact Or.inr ⟨2, by decide, by decide, rfl⟩

/-- Concrete Haroche witness at `K₀ = 3`: `ℋ₃(3)` is spanned by `|0, g⟩, |1, -⟩, |2, -⟩` and has
dimension `3 ≠ 2`. -/
theorem erratum_haroche_jcSubspace3_three :
    Module.finrank ℂ (jcSubspace3 harocheOmega harocheOmega harocheKappa 3) ≠ 2 ∧
      jcSubspace3 harocheOmega harocheOmega harocheKappa 3 =
        Submodule.span ℂ {jcKetG 0,
          jcDressedMinus harocheOmega harocheOmega harocheKappa 1,
          jcDressedMinus harocheOmega harocheOmega harocheKappa 2} :=
  ⟨by rw [haroche_finrank_jcSubspace3]; decide,
    jcSubspace3_three_eq_span harocheOmega harocheOmega harocheKappa⟩

/-- Statement erratum witness (unnormalized `|1, -⟩` expression): `|1, g⟩ - |0, e⟩` does not have
unit norm. -/
theorem erratum_haroche_dressedMinus_one : ‖jcKetG 1 - jcKetE 0‖ ≠ 1 := by
  have hsq : ‖jcKetG 1 - jcKetE 0‖ ^ 2 = 2 := by
    rw [sub_eq_add_neg, sq,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ)] <;>
      simp [jcKetG_def, jcKetE_def]
    norm_num
  intro h
  rw [h] at hsq
  norm_num at hsq

/-- Exact normalized lower dressed eigenstate `|1, -⟩` at the resonant Haroche parameters. -/
theorem haroche_dressedMinus_one_eq :
    jcDressedMinus harocheOmega harocheOmega harocheKappa 1 =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) • jcKetE 0 - ((Real.sqrt 2 / 2 : ℝ) : ℂ) • jcKetG 1 := by
  have hθ : jcMixingAngle harocheOmega harocheOmega harocheKappa 1 = Real.pi / 2 := by
    rw [jcMixingAngle_def, jcDetuning_def, sub_self]
    simp
  rw [jcDressedMinus_succ, hθ]
  have hdiv : Real.pi / 2 / 2 = Real.pi / 4 := by ring
  rw [hdiv, Real.sin_pi_div_four, Real.cos_pi_div_four]

/-- Antitonicity of `jcMinThreshold` in squared detuning `Δ² = (ω_f - ω_s)²`. -/
private theorem jcMinThreshold_anti_of_detuning_sq_le {ωf ωs₁ ωs₂ κ : ℝ} (hωf : 0 < ωf)
    (hκ : 0 ≤ κ) (hΔ : jcDetuning ωf ωs₂ ^ 2 ≤ jcDetuning ωf ωs₁ ^ 2) :
    jcMinThreshold ωf ωs₁ κ ≤ jcMinThreshold ωf ωs₂ κ := by
  by_cases hκ0 : κ = 0
  · subst hκ0
    rw [jcMinThreshold_eq_one_of_kappa_eq_zero hωf, jcMinThreshold_eq_one_of_kappa_eq_zero hωf]
  have hκpos : 0 < κ := lt_of_le_of_ne hκ (Ne.symm hκ0)
  set m := jcMinThreshold ωf ωs₂ κ
  have hm1 : 1 ≤ m := one_le_jcMinThreshold ωf ωs₂ κ
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hspec := (jcMinThreshold_le_iff_of_pos hωf hκpos ωs₂ hm1).mp le_rfl
  rw [jcMinThreshold_le_iff_of_pos hωf hκpos ωs₁ hm1]
  have hsum_le : Real.sqrt (jcDetuning ωf ωs₂ ^ 2 + κ ^ 2 * (m + 1)) +
      Real.sqrt (jcDetuning ωf ωs₂ ^ 2 + κ ^ 2 * m) ≤
      Real.sqrt (jcDetuning ωf ωs₁ ^ 2 + κ ^ 2 * (m + 1)) +
        Real.sqrt (jcDetuning ωf ωs₁ ^ 2 + κ ^ 2 * m) := by
    gcongr
  exact (inv_anti₀ (by positivity) hsum_le).trans_lt hspec

/-- Sharp repair of resonant extremality for `mindimIneq`: if `m` satisfies the resonant
inequality at `γ_f`, then `m` satisfies the non-resonant inequality for every `γ_s`. -/
theorem mindimIneq_of_resonant {γf γs : ℝ} {m : ℕ} (hres : mindimIneq γf γf m) :
    mindimIneq γf γs m := by
  rw [mindimIneq_def] at hres ⊢
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at hres
  have hle : Real.sqrt ((m : ℝ) + 1) + Real.sqrt (m : ℝ) ≤
      Real.sqrt ((γf⁻¹ - γs⁻¹) ^ 2 + m + 1) + Real.sqrt ((γf⁻¹ - γs⁻¹) ^ 2 + m) := by
    gcongr <;> linarith [sq_nonneg (γf⁻¹ - γs⁻¹)]
  exact lt_of_lt_of_le hres hle

/-- Sharp repair of resonant extremality for `jcMinThreshold`: for every `0 < ωf`, `0 ≤ κ`, and
`ωs : ℝ`, the resonant minimal threshold is maximal, `M₀(ω_f, ω_s, κ) ≤ M₀(ω_f, ω_f, κ)`. -/
theorem jcMinThreshold_le_resonant {ωf κ : ℝ} (hωf : 0 < ωf) (hκ : 0 ≤ κ) (ωs : ℝ) :
    jcMinThreshold ωf ωs κ ≤ jcMinThreshold ωf ωf κ := by
  refine jcMinThreshold_anti_of_detuning_sq_le hωf hκ ?_
  rw [jcDetuning_def, sub_self, zero_pow (by decide)]
  exact sq_nonneg _

private lemma counterexample_nonres_mindimIneq :
    mindimIneq (couplingRateF 200 1493) (couplingRateS 10 1493) 3 := by
  rw [mindimIneq_def, couplingRateF_def, couplingRateS_def, inv_div, inv_div]
  have h1 : (2 : ℝ) ≤ Real.sqrt ((200 / 1493 - 10 / 1493) ^ 2 + (3 : ℕ) + 1) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h2 : (693 / 400 : ℝ) < Real.sqrt ((200 / 1493 - 10 / 1493) ^ 2 + (3 : ℕ)) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 693 / 400)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

private lemma counterexample_res_not_mindimIneq :
    ¬ mindimIneq (couplingRateF 200 1493) (couplingRateF 200 1493) 3 := by
  rw [resonant_mindimIneq_iff, couplingRateF_def, not_lt]
  have h4 : Real.sqrt ((3 : ℕ) + 1 : ℝ) = 2 := by
    norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h3 : Real.sqrt (3 : ℕ) < 693 / 400 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 693 / 400)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [h4]
  linarith

/-- Statement erratum witness (resonant extremality direction): at
`(ω_f, ω_s, κ) = (200, 10, 1493)`, `m = 3` satisfies the non-resonant inequality `mindimIneq` yet
fails the resonant inequality at the same `γ_f`. -/
theorem erratum_resonant_extremal_counterexample :
    mindimIneq (couplingRateF 200 1493) (couplingRateS 10 1493) 3 ∧
      ¬ mindimIneq (couplingRateF 200 1493) (couplingRateF 200 1493) 3 :=
  ⟨counterexample_nonres_mindimIneq, counterexample_res_not_mindimIneq⟩

/-- Statement erratum witness (decreasing `γ_s` monotonicity): at `ω_f = 200, ω_s = 10, ω_s' = 200`,
and `κ = 1493`, decreasing `γ_s` from `149.3` to `7.465` strictly increases `M₀` from `≤ 3` to
`≥ 4`. -/
theorem erratum_decreasing_gammaS_counterexample :
    couplingRateS 200 1493 < couplingRateS 10 1493 ∧
      jcMinThreshold 200 10 1493 ≤ 3 ∧
      4 ≤ jcMinThreshold 200 200 1493 := by
  refine ⟨by rw [couplingRateS_def, couplingRateS_def]; norm_num, ?_, ?_⟩
  · rw [jcMinThreshold_le_iff_mindimIneq (by norm_num) (by norm_num) 10 (by decide)]
    exact counterexample_nonres_mindimIneq
  · have hnot : ¬ jcMinThreshold 200 200 1493 ≤ 3 := by
      rw [jcMinThreshold_le_iff_mindimIneq (by norm_num) (by norm_num) 200 (by decide)]
      have hcs : couplingRateS 200 1493 = couplingRateF 200 1493 := by
        rw [couplingRateS_def, couplingRateF_def]
      rw [hcs]
      exact counterexample_res_not_mindimIneq
    omega

/-- Sharp repair of `γ_s`-monotonicity in the regime `γ_s₁ ≤ γ_s₂ ≤ γ_f`
(`0 < ω_f ≤ ω_s₂ ≤ ω_s₁`): decreasing `γ_s` away from resonance decreases `M₀`. -/
theorem jcMinThreshold_mono_gammaS_le_gammaF {ωf ωs₁ ωs₂ κ : ℝ} (hωf : 0 < ωf)
    (h1 : ωf ≤ ωs₂) (h2 : ωs₂ ≤ ωs₁) (hκ : 0 ≤ κ) :
    couplingRateS ωs₁ κ ≤ couplingRateS ωs₂ κ ∧
      couplingRateS ωs₂ κ ≤ couplingRateF ωf κ ∧
      jcMinThreshold ωf ωs₁ κ ≤ jcMinThreshold ωf ωs₂ κ := by
  have hωs₂ : 0 < ωs₂ := lt_of_lt_of_le hωf h1
  refine ⟨?_, ?_, jcMinThreshold_anti_of_detuning_sq_le hωf hκ ?_⟩
  · rw [couplingRateS_def, couplingRateS_def]
    exact div_le_div_of_nonneg_left hκ hωs₂ h2
  · rw [couplingRateS_def, couplingRateF_def]
    exact div_le_div_of_nonneg_left hκ hωf h1
  · rw [jcDetuning_def, jcDetuning_def]
    nlinarith

/-- Sharp repair of `γ_s`-monotonicity in the regime `γ_f ≤ γ_s₁ ≤ γ_s₂`
(`0 < ω_s₂ ≤ ω_s₁ ≤ ω_f`): decreasing `γ_s` toward resonance increases `M₀`. -/
theorem jcMinThreshold_mono_gammaF_le_gammaS {ωf ωs₁ ωs₂ κ : ℝ} (hωs₂ : 0 < ωs₂)
    (h1 : ωs₂ ≤ ωs₁) (h2 : ωs₁ ≤ ωf) (hκ : 0 ≤ κ) :
    couplingRateF ωf κ ≤ couplingRateS ωs₁ κ ∧
      couplingRateS ωs₁ κ ≤ couplingRateS ωs₂ κ ∧
      jcMinThreshold ωf ωs₂ κ ≤ jcMinThreshold ωf ωs₁ κ := by
  have hωs₁ : 0 < ωs₁ := lt_of_lt_of_le hωs₂ h1
  have hωf : 0 < ωf := lt_of_lt_of_le hωs₁ h2
  refine ⟨?_, ?_, jcMinThreshold_anti_of_detuning_sq_le hωf hκ ?_⟩
  · rw [couplingRateF_def, couplingRateS_def]
    exact div_le_div_of_nonneg_left hκ hωs₁ h2
  · rw [couplingRateS_def, couplingRateS_def]
    exact div_le_div_of_nonneg_left hκ hωs₂ h1
  · rw [jcDetuning_def, jcDetuning_def]
    nlinarith

/-- Statement erratum witness (numerical plot discrepancy): at `(γ_f, γ_s) = (1/5, 140)`
(`ω_f = 5, ω_s = 1/140, κ = 1`), the exact minimal threshold is `M₀ = 1` (with repaired threshold
`2` and paper threshold `3`). -/
theorem erratum_fig2_endpoint :
    couplingRateF 5 1 = 1 / 5 ∧
      couplingRateS (1 / 140) 1 = 140 ∧
      jcMinThreshold 5 (1 / 140) 1 = 1 ∧
      repairedCodingThreshold 5 (1 / 140) 1 = 2 ∧
      paperCodingThreshold 5 (1 / 140) 1 = 3 := by
  have hf : couplingRateF 5 1 = 1 / 5 := by rw [couplingRateF_def]
  have hs : couplingRateS (1 / 140) 1 = 140 := by rw [couplingRateS_def]; norm_num
  have hm : jcMinThreshold 5 (1 / 140) 1 = 1 :=
    jcMinThreshold_eq_one_of_couplingRateF_lt_two (by norm_num) (by norm_num) (1 / 140)
      (by rw [hf]; norm_num)
  refine ⟨hf, hs, hm, ?_, ?_⟩
  · rw [repairedCodingThreshold_def, hm]; decide
  · rw [paperCodingThreshold_def, hm]; decide

end Papers.arxiv_2104_11937
